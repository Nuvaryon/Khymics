using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 方法初始化块同一性：直接调用的目标不在方法指针表里，指令流也和表里的方法不同，但它是同一个 C# 方法的另一份代码。
/// il2cpp 2022.2 起给 <c>[MethodImpl(AggressiveInlining)]</c> 的方法另外生成 C++ <c>inline</c> 的 <c>_inline</c> 版本；编译器没内联时，
/// 链接器在某个编译单元里留下一份本地副本。它的寄存器分配、内联决策、usage 槽的取法（经 GOT 还是 adrp+add）都和表里那份不同
/// （Vector3.ToString(string, IFormatProvider)：表里 177 条指令，副本 256 条），机器码同一性认不出。
///
/// 两份代码共同的是方法体决定的东西：开头
/// <c>if (!s_Il2CppMethodInitialized) { il2cpp_codegen_initialize_runtime_metadata(&amp;X_var); …; s_Il2CppMethodInitialized = true; }</c>
/// 依次初始化的那组 usage 槽（GOT 项按重定位展开成槽地址），以及进入初始化块之前存起来的实参寄存器（块里有调用，之后要用的实参都得先存）。
/// 两样都相同、表里只有一个方法身份对得上，才认作那个方法；两份各有各的标志字节，不参与比较。
///
/// 只认没有任何表知道的代码：目标本身有 script / 合成的记录（共享泛型实例 <c>SetUpdate&lt;object&gt;</c> 在 genericMethodPointers 里，
/// 只是 FactDb 的方法指针表不收泛型实例）时它就是记录说的那个方法。候选只在 FactDb 的方法里，真身不在候选里，「唯一」就成了误认
/// （g4 的 SetUpdate&lt;object&gt; 被认成了 Kill，返回值成了 int）。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    private const int InitializationScanLimit = 96;

    private sealed record InitializationSnapshot(
        int Version,
        IReadOnlyDictionary<MethodInitialization, ImmutableArray<ulong>> Map);

    private readonly ConcurrentDictionary<ulong, ProvenFact<MethodDefinition>[]> _sameInitialization = new();
    private InitializationSnapshot? _methodsByInitialization;

    /// <summary>
    /// 方法初始化块的指纹。<paramref name="Helper"/> 是块里调用的初始化函数，<paramref name="Slots"/> 是依次传给它的 usage 槽地址，
    /// <paramref name="Arguments"/> 是块之前读过的实参寄存器（位 0–7 为 x0–x7，位 8–15 为 v0–v7）。
    /// </summary>
    internal readonly record struct MethodInitialization(ulong Helper, string Slots, int Arguments);

    private ProvenFact<MethodDefinition>[] MethodsWithSameInitialization(ulong target)
    {
        if (_abiDescriptor.Architecture != TargetArchitecture.Arm64)
        {
            return [];
        }

        if (_sameInitialization.TryGetValue(target, out var cached))
        {
            return cached;
        }

        ProvenFact<MethodDefinition>[] result = [];
        if (_scriptTargets?.Invoke(target) is null
            && _readCode is { } read
            && InitializationOf(target, read, _gotTargets, IsUsageSlot) is { } key
            && MethodsByInitialization(read).TryGetValue(key, out var addresses))
        {
            var matches = addresses
                .Where(address => address != target)
                .SelectMany(MethodsAtAddress)
                .ToArray();
            // 初始化块相同的几个方法（sanandreas 里 Mirror 的 GeneratedSyncVarDeserialize_GameObject / _NetworkIdentity 两个重载
            // 初始化同一组 usage、读同样几个实参）：再比方法体里直接调用的目标。几个候选共有的调用（运行时 helper）分不出谁；
            // 每个候选自己才调的那几个，副本得全都调到——副本可以多调（GeneratedSyncVarSetter 的副本没内联 Get/SetSyncVarHookGuard），
            // 不会少调别人才调的东西。这样的候选恰好一个才认。
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INITIDENTITY") == "1")
            {
                Console.Error.WriteLine($"[initidentity] 0x{target:X} 候选（{key.Slots} / {key.Arguments:x}）：{string.Join(" ", matches.Select(match => match.Value.Name + "@" + match.Value.NativeAddress?.ToString("X")).Distinct().Take(16))}");
            }

            if (matches.Select(match => (match.Value.DeclaringTypeIndex, match.Value.Name, match.Value.Token, match.Value.GenericArity)).Distinct().Count() > 1
                && DirectCallTargets(target, read, _functionEnd?.Invoke(target)) is { } calls)
            {
                var candidates = addresses
                    .Where(address => address != target)
                    .Select(address => (Address: address, Calls: DirectCallTargets(address, read, _functionEnd?.Invoke(address))))
                    .ToList();
                if (candidates.All(candidate => candidate.Calls is not null))
                {
                    var shared = new HashSet<ulong>(candidates[0].Calls!);
                    foreach (var candidate in candidates.Skip(1))
                    {
                        shared.IntersectWith(candidate.Calls!);
                    }

                    matches = candidates
                        .Where(candidate => candidate.Calls!.Except(shared).ToList() is { Count: > 0 } own && own.All(calls.Contains))
                        .SelectMany(candidate => MethodsAtAddress(candidate.Address))
                        .ToArray();

                    // 还不止一个（ReadBytes 的调用是 ReadGuid 的子集）：调用集合完全相同的那一个才是。
                    if (matches.Select(match => (match.Value.DeclaringTypeIndex, match.Value.Name, match.Value.Token, match.Value.GenericArity)).Distinct().Count() > 1
                        && candidates
                            .Where(candidate => candidate.Calls!.ToHashSet().SetEquals(calls))
                            .SelectMany(candidate => MethodsAtAddress(candidate.Address))
                            .ToArray() is { Length: > 0 } same
                        && same.Select(match => (match.Value.DeclaringTypeIndex, match.Value.Name, match.Value.Token, match.Value.GenericArity)).Distinct().Count() == 1)
                    {
                        matches = same;
                    }
                }
            }

            // 初始化块与直接调用都分不出（同一个类的几个静态属性 getter）：再比初始化之后读进返回寄存器的是类静态存储的哪几格。
            if (matches.Select(match => (match.Value.DeclaringTypeIndex, match.Value.Name, match.Value.Token, match.Value.GenericArity)).Distinct().Count() != 1
                && StaticResultSignatureForTarget(target, read, _gotTargets, IsUsageSlot) is { } signature)
            {
                matches = addresses
                    .Where(address => address != target && StaticResultSignatureForTarget(address, read, _gotTargets, IsUsageSlot) == signature)
                    .SelectMany(MethodsAtAddress)
                    .ToArray();
                // 返回值只取自类静态存储、不读实参也不写别处：这几个方法对调用方来说可以互换（TMPro ShaderUtilities.GetFontExtent(material)
                // 整个就是 `return Vector4.zero`，与 Vector4.get_zero 指纹一样）。只有一个无参的就是它——写成别的得凭空造实参。
                var parameterless = matches.Where(match => match.Value.ParameterTypeIndices.IsDefaultOrEmpty).ToArray();
                if (matches.Select(match => (match.Value.DeclaringTypeIndex, match.Value.Name, match.Value.Token, match.Value.GenericArity)).Distinct().Count() > 1
                    && parameterless.Select(match => (match.Value.DeclaringTypeIndex, match.Value.Name, match.Value.Token, match.Value.GenericArity)).Distinct().Count() == 1)
                {
                    matches = parameterless;
                }
            }

            // 剩下一个候选也要核对直接调用：候选自己调的每个目标，副本都得调到——或者是副本多调的某个被调方自己调的（副本没内联那个小方法，
            // 候选内联了：Awaitable.FromAsyncOperation 的本地副本调 FromAsyncOperationInternal，原体把它内联、直接调 icall 解析 helper）。
            // 两份是同一个 C# 方法在不同编译单元里的产物，差别只在 clang 的内联决定：内联一个被调方就是把那次调用换成它自己的那些调用。
            // 初始化块碰巧一样的两个无关方法（都只初始化 UnityEngine.Object 的 usage、都在块前存了五个实参）只凭指纹就成了一个：
            // UIElements Image.ReadCustomProperties 里 SetProperty<…> 的本地副本被认成了 PhysicsRaycaster.ComputeRayAndDistance（错码）。
            // 调用集合取不出来时不认。
            if (matches.Length > 0)
            {
                var targetCalls = DirectCallTargets(target, read, _functionEnd?.Invoke(target));
                var agreeing = addresses
                    .Where(address => address != target
                        && targetCalls is not null
                        && DirectCallTargets(address, read, _functionEnd?.Invoke(address)) is { } own
                        && CallsExplainedByOneLevelOfInlining(own, targetCalls, callee => DirectCallTargets(callee, read, _functionEnd?.Invoke(callee))))
                    .SelectMany(MethodsAtAddress)
                    .ToHashSet();
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INITIDENTITY") == "1" && matches.Any(match => !agreeing.Contains(match)))
                {
                    Console.Error.WriteLine($"[initidentity] 0x{target:X} 调用集合对不上，不认：{string.Join(" ", matches.Where(match => !agreeing.Contains(match)).Select(match => match.Value.Name).Distinct())}");
                }

                matches = [.. matches.Where(agreeing.Contains)];
            }

            if (matches.Length > 0
                && matches.Select(match => (match.Value.DeclaringTypeIndex, match.Value.Name, match.Value.Token, match.Value.GenericArity)).Distinct().Count() == 1)
            {
                result = matches;
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INITIDENTITY") == "1")
                {
                    Console.Error.WriteLine($"[initidentity] 0x{target:X} = {matches[0].Value.Name}@0x{matches[0].Value.NativeAddress:X}（{key.Slots}）");
                }
            }
        }

        _sameInitialization.TryAdd(target, result);
        return result;
    }

    private bool IsUsageSlot(ulong address) => _facts.MetadataUsages.ContainsKey(address);

    /// <summary>方法指针表里每个入口的初始化块指纹，按指纹分桶；没有初始化块的不进表。</summary>
    private IReadOnlyDictionary<MethodInitialization, ImmutableArray<ulong>> MethodsByInitialization(Func<ulong, uint?> read)
    {
        var methodsSnapshot = AllMethodsByAddressSnapshot();
        var current = Volatile.Read(ref _methodsByInitialization);
        if (current is not null && current.Version == methodsSnapshot.Version)
        {
            return current.Map;
        }

        var index = new Dictionary<MethodInitialization, List<ulong>>();
        foreach (var address in methodsSnapshot.Map.Keys)
        {
            if (InitializationOf(address, read, _gotTargets, IsUsageSlot) is not { } key)
            {
                continue;
            }

            if (!index.TryGetValue(key, out var bucket))
            {
                index[key] = bucket = [];
            }

            bucket.Add(address);
        }

        var map = (IReadOnlyDictionary<MethodInitialization, ImmutableArray<ulong>>)index.ToDictionary(
            pair => pair.Key,
            pair => pair.Value.ToImmutableArray());
        Volatile.Write(ref _methodsByInitialization, new InitializationSnapshot(methodsSnapshot.Version, map));
        return map;
    }

    /// <summary>
    /// 从入口线性往后读出方法初始化块：<c>ldrb wF, [标志]</c> 之后 <c>tbnz wF, #0</c> / <c>cbnz wF</c> 跳过块，块里每次调用的 x0 都是 usage 槽，
    /// 以同一标志上的 <c>strb</c> 收尾。块前出现别的跳转、块里出现不以 usage 槽为实参的调用、或读不完整时返回 null。
    /// </summary>
    internal static MethodInitialization? InitializationOf(
        ulong start,
        Func<ulong, uint?> read,
        Func<ulong, ulong?>? gotTarget,
        Func<ulong, bool> isUsageSlot)
    {
        var pages = new ulong?[32];
        var addresses = new ulong?[32];
        var written = 0;
        var arguments = 0;
        ulong? flag = null;
        var flagRegister = -1;
        var inBlock = false;
        ulong helper = 0;
        var slots = new List<ulong>();

        void Forget(int register, bool vector = false)
        {
            if (!vector)
            {
                pages[register] = null;
                addresses[register] = null;
            }

            if (!inBlock && register < 8)
            {
                written |= 1 << (register + (vector ? 8 : 0));
            }
        }

        void ReadArgument(int register, bool vector)
        {
            var bit = register + (vector ? 8 : 0);
            if (!inBlock && register < 8 && (written & (1 << bit)) == 0)
            {
                arguments |= 1 << bit;
            }
        }

        for (var index = 0; index < InitializationScanLimit; index++)
        {
            var address = start + (ulong)index * 4;
            if (read(address) is not { } word)
            {
                return null;
            }

            var rd = (int)(word & 31);
            var rn = (int)((word >> 5) & 31);
            if ((word & 0x9F000000u) == 0x90000000u)
            {
                // ADRP
                var immediate = (long)((((word >> 5) & 0x7FFFFu) << 2) | ((word >> 29) & 3u));
                immediate = immediate << 43 >> 43;
                Forget(rd);
                pages[rd] = (address & ~0xFFFUL) + (ulong)(immediate << 12);
                continue;
            }

            if ((word & 0xFF800000u) == 0x91000000u)
            {
                // ADD (immediate, 64 位)
                ReadArgument(rn, vector: false);
                var page = pages[rn];
                var shift = (word & 0x00400000u) != 0 ? 12 : 0;
                Forget(rd);
                if (page is { } basePage)
                {
                    addresses[rd] = basePage + ((ulong)((word >> 10) & 0xFFFu) << shift);
                }

                continue;
            }

            if ((word & 0xFFC00000u) == 0xF9400000u)
            {
                // LDR Xt, [Xn, #imm]：页上的一格是 GOT 项，值是重定位目标
                ReadArgument(rn, vector: false);
                var page = pages[rn];
                Forget(rd);
                if (page is { } basePage && gotTarget?.Invoke(basePage + ((word >> 10) & 0xFFFu) * 8) is { } relocated)
                {
                    addresses[rd] = relocated;
                }

                continue;
            }

            if ((word & 0xFFC00000u) == 0x39400000u && flag is null && pages[rn] is { } flagPage)
            {
                // LDRB Wt, [Xn, #imm]：s_Il2CppMethodInitialized
                flag = flagPage + ((word >> 10) & 0xFFFu);
                flagRegister = rd;
                Forget(rd);
                continue;
            }

            if (!inBlock
                && flag is not null
                && rd == flagRegister
                && ((word & 0x7F000000u) == 0x35000000u
                    || (word & 0x7F000000u) == 0x37000000u && ((word >> 19) & 31u) == 0 && (word & 0x80000000u) == 0))
            {
                // CBNZ wF / TBNZ wF, #0：已初始化就跳过块
                inBlock = true;
                continue;
            }

            if ((word & 0xFC000000u) == 0x94000000u)
            {
                // BL
                if (!inBlock || addresses[0] is not { } slot || !isUsageSlot(slot))
                {
                    return null;
                }

                var offset = (long)((ulong)(word & 0x3FFFFFFu) << 38) >> 36;
                var callee = unchecked(address + (ulong)offset);
                if (helper != 0 && callee != helper)
                {
                    return null;
                }

                helper = callee;
                slots.Add(slot);
                for (var register = 0; register <= 18; register++)
                {
                    pages[register] = null;
                    addresses[register] = null;
                }

                continue;
            }

            if ((word & 0xFFC00000u) == 0x39000000u
                && inBlock
                && pages[rn] is { } storePage
                && storePage + ((word >> 10) & 0xFFFu) == flag)
            {
                // STRB wN, [标志]：块结束
                return slots.Count == 0
                    ? null
                    : new MethodInitialization(helper, string.Join(",", slots.Select(item => item.ToString("X"))), arguments);
            }

            if ((word & 0xFC000000u) == 0x14000000u
                || (word & 0xFF000010u) == 0x54000000u
                || (word & 0x7E000000u) == 0x34000000u
                || (word & 0x7E000000u) == 0x36000000u
                || (word & 0xFFFFFC1Fu) is 0xD65F0000u or 0xD61F0000u or 0xD63F0000u)
            {
                // 别的跳转 / 返回：不是这种开头
                return null;
            }

            if ((word & 0x7FE0FFE0u) == 0x2A0003E0u)
            {
                // MOV Rd, Rm（ORR 移位寄存器，32 / 64 位）
                ReadArgument((int)((word >> 16) & 31), vector: false);
                Forget(rd);
                continue;
            }

            if ((word & 0xFFBFFC00u) == 0x1E204000u)
            {
                // FMOV Sd / Dd, Sn / Dn
                ReadArgument(rn, vector: true);
                Forget(rd, vector: true);
                continue;
            }

            if ((word & 0xBFC00000u) == 0xB9000000u || (word & 0xBFE00C00u) == 0xB8000000u)
            {
                // STR / STUR Wt / Xt
                ReadArgument(rd, vector: false);
                continue;
            }

            if ((word & 0x7E400000u) == 0x28000000u && (word & 0x04000000u) == 0)
            {
                // STP Wt / Xt（偏移 / 前变址 / 后变址）
                ReadArgument(rd, vector: false);
                ReadArgument((int)((word >> 10) & 31), vector: false);
                continue;
            }

            if ((word & 0x3F400000u) == 0x2D000000u || (word & 0x3F400000u) == 0x2C000000u)
            {
                // STP St / Dt / Qt
                ReadArgument(rd, vector: true);
                ReadArgument((int)((word >> 10) & 31), vector: true);
                continue;
            }

            if ((word & 0x3F400000u) == 0x3D000000u)
            {
                // STR Bt / Ht / St / Dt / Qt（无符号偏移）
                ReadArgument(rd, vector: true);
                continue;
            }

            Forget(rd, vector: (word & 0x0C000000u) == 0x0C000000u);
        }

        return null;
    }
}
