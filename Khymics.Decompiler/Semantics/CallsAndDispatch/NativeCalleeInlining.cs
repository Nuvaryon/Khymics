using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record NativeCalleeInliningResult(SemanticMethod Method, int Folded)
{
    /// <summary>
    /// 并进来的被调函数体所在的块 → 宿主方法里那条调用指令（嵌套并入的沿用最外层那条）。并进来的语句读写的是宿主的帧，
    /// 「执行到这里时帧上是什么」按那条调用指令的位置问帧模型（<see cref="OriginFrameReadLanding"/>）。认不出调用指令的不在表里。
    /// </summary>
    public IReadOnlyDictionary<int, SsaOperation> InlinedAt { get; init; } = new Dictionary<int, SsaOperation>();
}

/// <summary>
/// 把调用点上不在 metadata 里的小原生函数内联进来。il2cpp 2021+ 的 <c>try/finally</c> 编成 <c>FinallyHelper</c>：
/// finally 体是按引用捕获局部的 lambda，析构 <c>F(); if (m_Exception) RethrowException(m_Exception)</c>；
/// clang 常把这个析构描成一个独立函数，正常出口和落地点都 <c>bl</c> 过去（<c>x0 = &amp;helper</c>）。
/// 调用点只剩 <c>call.unknown(&amp;helper)</c>：F 和再抛都看不见，落地点被当成 personality 摘掉，异常就被吞了。
///
/// 这里按被调函数自己的机器码提升出语义 IR（边界取 <c>.eh_frame</c>），把入口参数换成调用点的实参后整段并进来：
/// F 经帧上捕获的指针读写的局部、<c>m_Exception</c> 那一格，随后由帧变量恢复和相关分支穿线照常处理。
/// 只收「实参是调用方帧上一个对象的地址（x0 = sp + k，且只用这一个实参）、体小、无环、不碰自己的栈帧、没有自己的落地点」
/// 的被调函数：它读写的正是调用方的帧变量，不并进来帧变量恢复就看不见那些读写。堆上对象 / 数组上的原生 helper
/// （数组写入检查之类）不碰——那些有自己的语义折叠。判据只看调用点实参和被调函数的 IR，不看它是哪个 helper。
///
/// 另一种：调用点读返回值、被调函数提升后只剩「读一次、返回」（没有写、没有调用）。il2cpp 给跨编译单元内联准备的
/// <c>_inline</c> 小方法在调用方单元里留下的本地副本就是这样——不在方法指针表里，又因为各带一个
/// <c>s_Il2CppMethodInitialized</c> 标志而和表里的原方法逐字不同（Trench Warfare 里静态属性 getter 的副本被调了上百次，
/// 每次都成了 <c>call.unknown()</c> 再接 <c>load.unknown(x, 24)</c>）。并进来就是那次读，结果赋给调用点的结果局部。
/// </summary>
public static class NativeCalleeInlining
{
    private const int MaximumBlocks = 12;
    private const int MaximumStatements = 64;
    private const int MaximumFrameHelperBlocks = 160;
    private const int MaximumFrameHelperStatements = 512;
    private const int MaximumInlines = 64;
    private const string LiveInPrefix = "未绑定的 SSA live-in ";
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_NATIVE") == "1";

    public static NativeCalleeInliningResult Apply(SemanticMethod method, IClosureMethodResolver? natives, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (natives is null)
        {
            return new NativeCalleeInliningResult(method, 0);
        }

        var folded = 0;
        var rejected = new HashSet<ulong>();
        // 按块记录当前调用栈上的祖先被调地址：防止直接递归（A -> A）或互相递归（A -> B -> A），
        // 同时允许同一宿主方法中的多个兄弟调用点各自内联同一小 helper（如 FinallyHelper 析构、get_static_field_data_pointer）。
        var blockAncestors = new Dictionary<int, ImmutableHashSet<ulong>>();
        var regions = new Dictionary<int, SsaOperation>();
        for (var round = 0; round < MaximumInlines; round++)
        {
            if (InlineOnce(method, natives, lookup, rejected, blockAncestors, regions, round) is not { } next)
            {
                break;
            }

            method = next;
            folded++;
        }

        return new NativeCalleeInliningResult(method, folded) { InlinedAt = regions };
    }

    private static SemanticMethod? InlineOnce(
        SemanticMethod method,
        IClosureMethodResolver natives,
        IInstanceFieldLookup? lookup,
        HashSet<ulong> rejected,
        Dictionary<int, ImmutableHashSet<ulong>> blockAncestors,
        Dictionary<int, SsaOperation> regions,
        int round)
    {
        var reads = ReadLocals(method);
        var definitions = SemanticDefinitions.Collect(method);
        // 结果寄存器在调用之后被读到的调用（来源引擎按身份答）：这些调用的返回值有人要，哪怕调用语句上没有结果局部。
        var readResultRegisters = CallResultRegisterBinding.ReadResultRegisters(method);
        foreach (var block in method.Blocks)
        {
            var ancestors = blockAncestors.TryGetValue(block.Id, out var existingAncestors)
                ? existingAncestors
                : ImmutableHashSet<ulong>.Empty;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (!TryCallSite(block.Statements[index], reads, out var call, out var target, out var result)
                    || rejected.Contains(target)
                    || ancestors.Contains(target)
                    || IsClassHelperCall(call.Arguments))
                {
                    continue;
                }

                var arguments = call.Arguments;
                var registerMap = BuildRegisterMap(call, method.Abi);
                if (registerMap is null)
                {
                    continue;
                }
                // 调用语句上没有结果局部、结果寄存器却被读了（v0–v3 / x0、x1 降成了占位值）：返回值得留下来。
                // 1) 每个出口返回的都是一次已解析调用的结果（尾调用转发）；
                // 2) 仅读取浮点结果寄存器 v0（纯标量浮点读者，如 Vector3.Angle 的本地 _inline 副本）；
                // 3) 读取连续浮点结果寄存器 v0..v(k-1)（纯多浮点叶子函数，如 Hamilton 积）。
                var siteEvidence = SiteEvidence(block.Statements[index]);
                var siteOperation = Analysis.Origins.OriginScope.Current is { } originFacts
                    && originFacts.CallsIn(siteEvidence) is [var op]
                        ? op
                        : null;
                HashSet<string>? readRegs = null;
                if (siteOperation is not null)
                {
                    readResultRegisters.TryGetValue(siteOperation, out readRegs);
                }
                var registerRead = result is null && siteOperation is not null && readRegs is { Count: > 0 };
                var multiFloatLanes = siteOperation is not null
                    && readRegs is { Count: > 0 }
                    && readRegs.All(reg => reg is "v0" or "v1" or "v2" or "v3")
                    && readRegs.Any(reg => reg is "v1" or "v2" or "v3")
                    && (result is null || RegisterClass(result) is true or null)
                        ? readRegs.Max(reg => reg[1] - '0') + 1
                        : 0;
                if (multiFloatLanes is >= 2 and <= 4 && siteOperation is not null)
                {
                    if (natives.ResolveNativeFloatLanes(target, multiFloatLanes) is { } multiBody
                        && !CallsTarget(multiBody, target)
                        && Eligible(multiBody, registerMap)
                        && IsPureMultiFloatLeaf(multiBody, multiFloatLanes))
                    {
                        var inlinedMulti = InlineMultiFloat(
                            method,
                            block,
                            index,
                            multiBody,
                            registerMap,
                            lookup,
                            multiFloatLanes,
                            result,
                            siteOperation,
                            siteEvidence,
                            out var multiBlocks,
                            out var multiTail);
                        return Track(inlinedMulti, block, target, siteEvidence, multiBlocks, multiTail, blockAncestors, regions);
                    }

                    if (registerRead)
                    {
                        if (s_trace)
                        {
                            Console.Error.WriteLine($"[native] 0x{target:X} 多浮点叶子 ({multiFloatLanes} lanes) 不并");
                        }

                        rejected.Add(target);
                        continue;
                    }
                }

                if (registerRead && siteOperation is not null)
                {
                    if (natives.ResolveNativeFunction(target) is { } forwarded
                        && !CallsTarget(forwarded, target)
                        && Eligible(forwarded, registerMap)
                        && ForwardedReturnType(forwarded) is { } returnType)
                    {
                        return Track(Inline(method, block, index, forwarded, registerMap, lookup, out var forwardedBlocks, out var forwardedTail, null, (returnType, siteEvidence)), block, target, siteEvidence, forwardedBlocks, forwardedTail, blockAncestors, regions);
                    }

                    // 仅读 x0 占位（例如未在 .eh_frame 登记的 2 指令 Object::Unbox `add x0, x0, #0x10; ret` 或纯标量/指针 getter 本地副本）：
                    if (readRegs is { Count: 1 } && readRegs.Contains("x0")
                        && natives.ResolveNativeFunction(target) is { } gpBody
                        && !CallsTarget(gpBody, target)
                        && Eligible(gpBody, registerMap)
                        && IsPureReader(gpBody)
                        && ReturnFitsResult(gpBody, new SemanticExpression.Local(0, "x0", new TypeConstraint.Unknown(siteEvidence), siteEvidence)))
                    {
                        var gpInlined = InlineSingleGpRegisterRead(
                            method,
                            block,
                            index,
                            gpBody,
                            registerMap,
                            lookup,
                            siteOperation,
                            siteEvidence,
                            out var gpBlocks,
                            out var gpTail);
                        return Track(gpInlined, block, target, siteEvidence, gpBlocks, gpTail, blockAncestors, regions);
                    }

                    // 仅读 v0 占位（例如 Vector3.Angle 的本地 _inline 副本，以及返回 double 的 _inline 副本）：
                    // 先探实际返回浮点宽度（32 或 64），避免将 double 返回静默窄化为 float。
                    var probedWidth = InferNativeFloatReturnWidth(natives, target, siteEvidence);
                    var fpType = new TypeConstraint.Float(probedWidth, siteEvidence);
                    if (readRegs is { Count: 1 } && readRegs.Contains("v0")
                        && natives.ResolveNativeFunction(target, fpType) is { } fpBody
                        && !CallsTarget(fpBody, target)
                        && Eligible(fpBody, registerMap)
                        && IsPureReader(fpBody)
                        && ReturnFitsResult(fpBody, new SemanticExpression.Local(0, "v0", fpType, siteEvidence)))
                    {
                        var fpInlined = InlineSingleFloatRegisterRead(
                            method,
                            block,
                            index,
                            fpBody,
                            registerMap,
                            lookup,
                            siteOperation,
                            siteEvidence,
                            out var fpBlocks,
                            out var fpTail);
                        return Track(fpInlined, block, target, siteEvidence, fpBlocks, fpTail, blockAncestors, regions);
                    }

                    rejected.Add(target);
                    continue;
                }

                var resultUnread = result is null || !IsLocalReadAnywhere(method, result.Id);
                var frameHelper = resultUnread && !registerRead && !arguments.IsDefaultOrEmpty && IsFrameObject(arguments[0], definitions, 0);
                // 数组的 C++ 模板 helper（<c>T[]::SetAt(i, v)</c> / <c>GetAt(i)</c>：查界、读写元素、写屏障）：不在方法表里，体就是那次元素读写。
                // RuntimeHelperCallFolding 晚于本趟运行，刚经 il2cpp_array_new 分配出的局部此时类型还是 Unknown，顺定义认出它也是数组。
                var elementHelper = !arguments.IsDefaultOrEmpty
                    && (ManagedArrayType.IsArray(arguments[0].Type)
                        || IsArrayNewResult(arguments[0], definitions));
                if (!frameHelper && !elementHelper && result is null)
                {
                    if (s_trace && natives.ResolveNativeFunction(target) is { } unused)
                    {
                        Console.Error.WriteLine($"[native] 0x{target:X} 结果没人读：{string.Join(" | ", unused.Blocks.SelectMany(item => item.Statements).Select(SemanticDump.Statement))}");
                    }

                    continue;
                }

                var body = natives.ResolveNativeFunction(target);
                // 调用点读的是 v0（浮点结果）：没有签名时按 x0 提升出来的 return 是 x0 里剩下的东西（见 ReturnFitsResult），
                // 按浮点返回再提升一遍，ret 取的就是 s0 / d0。
                if (!frameHelper
                    && result is not null
                    && body is not null
                    && !ReturnFitsResult(body, result)
                    && RegisterClass(result) is true
                    && !ReadsLaterFloatLanes(method, block, index))
                {
                    body = natives.ResolveNativeFunction(
                        target,
                        new TypeConstraint.Float(result.Type is TypeConstraint.Float { Width: 64 } ? 64 : 32, result.Evidence));
                }

                if (body is null
                    || CallsTarget(body, target)
                    || !Eligible(body, registerMap, frameHelper)
                    || !frameHelper && (!(elementHelper || IsPureReader(body)) || !ReturnFitsResult(body, result)))
                {
                    if (s_trace)
                    {
                        Console.Error.WriteLine($"[native] 0x{target:X} 不并：{(body is null ? "没有体" : string.Join(" | ", body.Blocks.SelectMany(item => item.Statements).Select(SemanticDump.Statement)))}");
                    }

                    rejected.Add(target);
                    continue;
                }

                var effectiveResult = frameHelper ? null : result;
                return Track(Inline(method, block, index, body, registerMap, lookup, out var bodyBlocks, out var tail, effectiveResult, frameHelperSubFrameIndex: frameHelper ? round + 1 : 0), block, target, siteEvidence, bodyBlocks, tail, blockAncestors, regions);
            }
        }

        return null;
    }

    private static bool IsLocalReadAnywhere(SemanticMethod method, int localId)
    {
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            var roots = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.All(stmt);
            foreach (var expr in roots)
            {
                if (expr is SemanticExpression.Local loc && loc.Id == localId)
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool IsArrayNewResult(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.NewArray
            or SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ArrayNew };

    /// <summary>
    /// 记下这次并进来的块属于哪条宿主调用指令与祖先调用栈：调用点本身在并进来的块里（嵌套）的沿用那一条，续流块保留调用点祖先；
    /// 新并入的被调体块把 <paramref name="target"/> 压入祖先集，防止循环递归但不阻碍兄弟调用点复用同一 helper。
    /// </summary>
    private static SemanticMethod Track(
        SemanticMethod inlined,
        SemanticBlock site,
        ulong target,
        EvidenceSet siteEvidence,
        IReadOnlyList<int> bodyBlocks,
        int continuation,
        Dictionary<int, ImmutableHashSet<ulong>> blockAncestors,
        Dictionary<int, SsaOperation> regions)
    {
        var parentAncestors = blockAncestors.TryGetValue(site.Id, out var existing)
            ? existing
            : ImmutableHashSet<ulong>.Empty;
        if (!parentAncestors.IsEmpty)
        {
            blockAncestors[continuation] = parentAncestors;
        }

        var childAncestors = parentAncestors.Add(target);
        foreach (var bodyBlock in bodyBlocks)
        {
            blockAncestors[bodyBlock] = childAncestors;
        }

        SsaOperation? host = null;
        if (regions.TryGetValue(site.Id, out var outer))
        {
            host = outer;
            regions[continuation] = outer;
        }
        else if (Analysis.Origins.OriginScope.Current is { } facts && facts.CallsIn(siteEvidence) is [var operation])
        {
            host = operation;
        }

        if (host is not null)
        {
            foreach (var block in bodyBlocks)
            {
                regions[block] = host;
            }
        }

        return inlined;
    }

    /// <summary>
    /// <c>call.unknown(实参…)</c>（或结果没人读的 <c>x = call.unknown(…)</c>），证据里带着直接调用目标地址。
    /// </summary>
    private static bool TryCallSite(
        SemanticStatement statement,
        HashSet<int> reads,
        out SemanticExpression.RuntimeIntrinsic call,
        out ulong target,
        out SemanticExpression.Local? result)
    {
        call = null!;
        target = 0;
        result = null;
        var found = statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Operation: null } direct } => direct,
            SemanticStatement.Assign { Target: SemanticExpression.Local assignedTo, Value: SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Operation: null } assigned } =>
                assigned,
            _ => null
        };
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local readResult } && reads.Contains(readResult.Id))
        {
            result = readResult;
        }
        if (found is null || TargetAddress(found.Evidence) is not { } address)
        {
            return false;
        }

        call = found;
        target = address;
        return true;
    }

    private static Dictionary<string, SemanticExpression>? BuildRegisterMap(SemanticExpression.RuntimeIntrinsic call, TargetAbi? methodAbi = null)
    {
        var map = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        var intRegCount = TargetAbiDescriptor.For(methodAbi ?? TargetAbi.Aapcs64).Abi.ToSpec().IntArgumentRegisters.Count;
        var maxRegs = intRegCount > 0 ? intRegCount : 8;
        if (!call.ArgumentRegisters.IsDefaultOrEmpty)
        {
            // 若前序趟增删了 call.Arguments 导致与 ArgumentRegisters 长度不再对齐，
            // 绝不能盲目按位置硬绑到 x0..x7（会把 SIMD 或错位实参填进错误寄存器）。
            if (call.ArgumentRegisters.Length != call.Arguments.Length)
            {
                return null;
            }

            for (var i = 0; i < call.Arguments.Length; i++)
            {
                var reg = call.ArgumentRegisters[i];
                if (reg is ['x' or 'w' or 'v' or 's' or 'd' or 'q', >= '0' and <= '7'])
                {
                    var key = reg[0] is 'x' or 'w' ? $"x{reg[1]}" : $"v{reg[1]}";
                    map.TryAdd(key, call.Arguments[i]);
                }
            }
        }
        else
        {
            for (var i = 0; i < call.Arguments.Length && i < maxRegs; i++)
            {
                map.TryAdd($"x{i}", call.Arguments[i]);
            }
        }

        if (!call.FloatRegisters.IsDefaultOrEmpty)
        {
            for (var i = 0; i < call.FloatRegisters.Length && i < 8; i++)
            {
                if (!SemanticExpression.Unknown.IsFloatRegisterHole(call.FloatRegisters[i]))
                {
                    map.TryAdd($"v{i}", call.FloatRegisters[i]);
                }
            }
        }

        return map;
    }

    private static bool CallsTarget(SemanticMethod body, ulong target)
    {
        foreach (var statement in body.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } intrinsic
                    && TargetAddress(intrinsic.Evidence) == target)
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static int InferNativeFloatReturnWidth(
        IClosureMethodResolver natives,
        ulong target,
        EvidenceSet siteEvidence)
    {
        if (natives.ResolveNativeFunction(target, new TypeConstraint.Float(64, siteEvidence)) is { } body64)
        {
            var returns = body64.Blocks
                .SelectMany(b => b.Statements)
                .OfType<SemanticStatement.Return>()
                .Select(r => r.Value)
                .Where(v => v is not null)
                .ToArray();
            if (returns.Length > 0
                && returns.All(v => UnwrapReturnCast(v!).Type is TypeConstraint.Float { Width: 64 }))
            {
                return 64;
            }
        }

        return 32;
    }

    private static SemanticExpression UnwrapReturnCast(SemanticExpression expr) =>
        expr is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } ? inner : expr;

    private static EvidenceSet SiteEvidence(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: var value } => value.Evidence,
            SemanticStatement.Assign { Value: var value } => value.Evidence,
            _ => statement.Evidence
        };

    /// <summary>
    /// 被调函数每个出口返回的都是一次已解析调用的结果、类型相同：那就是它的返回类型（没有签名时唯一可靠的来源）。别的情况为空。
    /// </summary>
    private static TypeConstraint? ForwardedReturnType(SemanticMethod body)
    {
        TypeConstraint? type = null;
        foreach (var block in body.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.Return returned)
            {
                continue;
            }

            var value = returned.Value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } ? inner : returned.Value;
            if (value is not SemanticExpression.Call { Method: not null, Type: var returnedType }
                || returnedType is TypeConstraint.Unknown or TypeConstraint.Conflict
                || type is not null && !TypeConstraintShape.Same(type, returnedType))
            {
                return null;
            }

            type = returnedType;
        }

        return type;
    }

    /// <summary>求值有没有副作用要留：调用、分配、未解开的运行时指令。</summary>
    private static bool HasEffects(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).Any(expression => expression is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
            or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] });

    /// <summary>
    /// 第一实参是类型令牌（TypeInfo）：这是没绑上名字的、作用在某个类上的运行时 helper（<c>il2cpp_codegen_would_box_to_non_null(klass, buf)</c>
    /// 一类），不是用户方法的本地副本。并进来只会露出 Il2CppClass 的内部位（<c>byval_arg</c> 的值类型位、<c>generic_class</c>、
    /// <c>nullabletype</c>），后面没有哪趟认得；留着调用，交给按实参形状认 helper 的那些折叠（ValueBoxFolding 的空检查探测）。
    /// </summary>
    private static bool IsClassHelperCall(ImmutableArray<SemanticExpression> arguments) =>
        !arguments.IsDefaultOrEmpty
        && arguments[0] is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && name.StartsWith("metadata.type", StringComparison.Ordinal);

    /// <summary>调用方帧上的地址：入口 sp（或叫 sp 的局部、它的单一定义）加减常量。</summary>
    private static bool IsFrameObject(SemanticExpression expression, Dictionary<int, SemanticExpression> definitions, int depth) =>
        depth < 8
        && expression switch
        {
            SemanticExpression.Binary { Operator: "+" or "-" } binary when binary.Left is SemanticExpression.Constant =>
                IsFrameObject(binary.Right, definitions, depth + 1),
            SemanticExpression.Binary { Operator: "+" or "-" } binary when binary.Right is SemanticExpression.Constant =>
                IsFrameObject(binary.Left, definitions, depth + 1),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var a, var b] } when a is SemanticExpression.Constant =>
                IsFrameObject(b, definitions, depth + 1),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var a, var b] } when b is SemanticExpression.Constant =>
                IsFrameObject(a, definitions, depth + 1),
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback", Arguments: [var baseAddr, ..] } =>
                IsFrameObject(baseAddr, definitions, depth + 1),
            SemanticExpression.Local { PreferredName: "sp" } => true,
            SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var definition) =>
                IsFrameObject(definition, definitions, depth + 1),
            _ => FramePointerAddressFolding.IsFrameAddress(expression)
                || FramePointerAddressFolding.IsLostStackAllocation(expression)
        };

    private static ulong? TargetAddress(EvidenceSet evidence)
    {
        foreach (var item in evidence.Items)
        {
            if (item.RuleId == "call.target" && item.AddressStart is { } address)
            {
                return address;
            }
        }

        return null;
    }

    /// <summary>被调函数的体：小、无环、出口只有 return / throw，入参只用到调用点给得出的那几个，不碰栈帧、没有落地点。</summary>
    private static bool Eligible(SemanticMethod body, IReadOnlyDictionary<string, SemanticExpression> registerMap, bool frameHelper = false)
    {
        var maxBlocks = frameHelper ? MaximumFrameHelperBlocks : MaximumBlocks;
        var maxStatements = frameHelper ? MaximumFrameHelperStatements : MaximumStatements;
        if (body.Blocks.Count == 0
            || body.Blocks.Count > maxBlocks
            || body.Blocks.Sum(block => block.Statements.Length) > maxStatements)
        {
            return false;
        }

        HashSet<int>? bodyBlockIds = null;
        foreach (var block in body.Blocks)
        {
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                if (!frameHelper)
                {
                    return false;
                }

                bodyBlockIds ??= [.. body.Blocks.Select(b => b.Id)];
                if (block.ExceptionSuccessors.Any(eh => !bodyBlockIds.Contains(eh)))
                {
                    return false;
                }
            }

            if (block.Statements.LastOrDefault() is not (SemanticStatement.Return or SemanticStatement.Throw
                or SemanticStatement.Branch or SemanticStatement.ConditionalBranch))
            {
                return false;
            }

            foreach (var expression in block.Statements.SelectMany(SemanticExpressionWalk.All))
            {
                switch (expression)
                {
                    case SemanticExpression.Parameter parameter when Register(body, parameter) is var reg && (reg < 0 || !registerMap.ContainsKey($"x{reg}")):
                        return false;
                    case SemanticExpression.Unknown unknown when unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal)
                        && !(frameHelper && IsCalleePrivateAbiLiveIn(unknown.Reason) && (!IsCalleeSpLiveIn(unknown.Reason) || CalleeOnlyUsesSpForOwnSubFrame(body)))
                        && (LiveInArgumentRegister(unknown.Reason) is not { } liveReg || !registerMap.ContainsKey(liveReg)):
                        // 用到调用点没给的寄存器，或者触碰调用方栈帧：并不进来。
                        return false;
                    case SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" } when !registerMap.ContainsKey($"x{MethodInfoRegister(body)}"):
                        return false;
                    case SemanticExpression.Lambda:
                        return false;
                }
            }
        }

        return frameHelper || IsAcyclic(body);
    }

    /// <summary>
    /// 取值函数：每个出口都返回一个值；没有写内存（字段 / 元素 / 未知存储）、没有未解析的调用、没有异常对象构造。
    /// 可以转发一次已解析的托管调用（静态属性 getter 的副本，管道已经把它折成 <c>return get_UnitsKilled()</c>）。
    /// 并进调用点后读与调用都只求值一次，与原来调一次这个函数相同。
    /// </summary>
    private static bool IsPureReader(SemanticMethod body)
    {
        foreach (var statement in body.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Return { Value: null }:
                case SemanticStatement.StoreIntrinsic:
                case SemanticStatement.Assign { Target: not SemanticExpression.Local }:
                case SemanticStatement.Throw:
                    return false;
            }

            if (SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).Any(expression => expression is
                SemanticExpression.Call { Method: null } or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or ['s', 't', 'o', 'r', 'e', '.', ..] }))
            {
                return false;
            }
        }

        return body.Blocks.Any(block => block.Statements.LastOrDefault() is SemanticStatement.Return);
    }

    /// <summary>
    /// 被调函数没有签名，提升出来的 <c>return</c> 按 x0 取值；调用点读的却可能是 v0（浮点结果）。g2 Car.FixedUpdate 里
    /// <c>v0 = call.unknown(&amp;linearVelocity)</c> 调的是 <c>Vector3.magnitude</c> 的本地副本：返回 s0 里的 <c>sqrt</c>，x0 里剩的是
    /// <c>Math.Sqrt</c> 前类初始化用过的 Math TypeInfo——并进来就成了 <c>Type type = typeof(Math); … (float)ToPointer(type)</c>（错码）。
    /// 两边能看出寄存器类别（浮点类型或 v 寄存器 / 整数、引用类型或 x、w 寄存器）时必须一致。
    /// </summary>
    private static bool ReturnFitsResult(SemanticMethod body, SemanticExpression.Local? result)
    {
        if (result is null || RegisterClass(result) is not { } expected)
        {
            return true;
        }

        foreach (var block in body.Blocks)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.Return { Value: { } returned }
                && RegisterClass(returned) is { } actual
                && actual != expected)
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 调用之后（本块余下的语句、以及一路无条件跳过去的后继块）还读 v1–v3：被调方以同构浮点聚合返回（Vector2 / Vector3 在 s0–s2，
    /// trench CameraController.LateUpdate 里 <c>Vector3.zero</c> 的本地副本），只按 s0 收成一个 float，后几条 lane 照旧是没定义的 live-in
    /// （发射成 <c>default(float)</c>），残留的标记却没了。这种不收。
    /// </summary>
    private static bool ReadsLaterFloatLanes(SemanticMethod method, SemanticBlock block, int index)
    {
        var blocks = method.Blocks.ToDictionary(item => item.Id);
        var statements = block.Statements.Skip(index + 1).ToList();
        var current = block;
        for (var hop = 0; hop < 4 && current.Statements.LastOrDefault() is SemanticStatement.Branch { TargetBlock: var next } && blocks.TryGetValue(next, out var successor); hop++)
        {
            statements.AddRange(successor.Statements);
            current = successor;
        }

        return statements
            .SelectMany(SemanticExpressionWalk.Roots)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(expression => expression is SemanticExpression.Unknown { Reason: var reason } && IsLaterFloatLane(reason));
    }

    private static bool IsLaterFloatLane(string reason)
    {
        const string clobbered = "调用破坏了 caller-saved 寄存器 ";
        var register = reason.StartsWith(LiveInPrefix, StringComparison.Ordinal)
            ? reason[LiveInPrefix.Length..]
            : reason.StartsWith(clobbered, StringComparison.Ordinal)
                ? reason[clobbered.Length..]
                : null;
        if (register is null)
        {
            return false;
        }

        var hash = register.IndexOf('#');
        return (hash >= 0 ? register[..hash] : register) is "v1" or "v2" or "v3";
    }

    /// <summary>值落在哪类寄存器：true 是 SIMD / 浮点，false 是通用寄存器；说不清为 null。返回处的 <c>abi.return_cast(x)</c> 看里面的 x。</summary>
    private static bool? RegisterClass(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned] }
            ? RegisterClass(returned)
            : value.Type switch
        {
            TypeConstraint.Float => true,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => false,
            TypeConstraint.Integer => false,
            _ => value is SemanticExpression.Local { PreferredName: [var bank, >= '0' and <= '9', ..] }
                ? bank switch
                {
                    'v' or 's' or 'd' or 'q' => true,
                    'x' or 'w' => false,
                    _ => null
                }
                : null
        };

    /// <summary>
    /// 降层按 il2cpp 方法的约定，把声明形参之后的那个寄存器记成隐藏的 <c>MethodInfo*</c>（<c>runtime.methodinfo()</c>）。
    /// 并进调用方之后它就是调用点在那个寄存器里给的实参，不是调用方自己的 MethodInfo：原生函数根本没有这条约定
    /// （g3 ObjectSequence.GetFirst 内联的 <c>il2cpp_codegen_would_box_to_non_null(klass, objBuffer)</c>，objBuffer 在 x1，
    /// 留成调用方的 <c>runtime.methodinfo()</c> 就成了读 MethodInfo），托管方法的本地副本收到的也是调用点传的那一个。
    /// </summary>
    private static int MethodInfoRegister(SemanticMethod body) =>
        (body.IsStatic ? 0 : 1) + body.Parameters.Count(parameter => parameter.Index >= 0);

    /// <summary>形参所在的实参寄存器：实例方法的 this（下标 -1）在 x0，第 i 个形参在 x(i+1)；静态方法第 i 个在 xi。</summary>
    private static int Register(SemanticMethod body, SemanticExpression.Parameter parameter) =>
        body.IsStatic ? parameter.Index : parameter.Index + 1;

    /// <summary><c>未绑定的 SSA live-in x3#0</c> → <c>"x3"</c>、<c>v0#0</c> / <c>s0#0</c> / <c>d0#0</c> → <c>"v0"</c>；非实参寄存器返回 null。</summary>
    private static bool IsCalleeSpLiveIn(string reason)
    {
        var name = reason[LiveInPrefix.Length..];
        var hash = name.IndexOf('#');
        if (hash >= 0)
        {
            name = name[..hash];
        }

        return name is "sp" or "wsp";
    }

    private static bool CalleeOnlyUsesSpForOwnSubFrame(SemanticMethod body)
    {
        static bool CheckTree(SemanticExpression expr, bool allowedSpChild)
        {
            if (expr is SemanticExpression.Unknown { Reason: var r }
                && r.StartsWith(LiveInPrefix, StringComparison.Ordinal)
                && IsCalleeSpLiveIn(r))
            {
                return allowedSpChild;
            }

            return expr switch
            {
                SemanticExpression.Binary { Operator: "-", Left: var l, Right: var rOff }
                    when SemanticConstants.TryInt64(rOff, out var sub) && sub > 0 =>
                    CheckTree(l, allowedSpChild: true) && CheckTree(rOff, allowedSpChild: false),
                SemanticExpression.Binary { Operator: "+", Left: var l2, Right: var r2 } =>
                    CheckTree(l2, allowedSpChild: SemanticConstants.TryInt64(r2, out var addR) && addR < 0)
                    && CheckTree(r2, allowedSpChild: SemanticConstants.TryInt64(l2, out var addL) && addL < 0),
                SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback", Arguments: var wbArgs }
                    when wbArgs.Length >= 2 && SemanticConstants.TryInt64(wbArgs[^1], out var wbOff) && wbOff < 0 =>
                    wbArgs.Take(wbArgs.Length - 2).All(arg => CheckTree(arg, allowedSpChild: false))
                    && CheckTree(wbArgs[^2], allowedSpChild: true)
                    && CheckTree(wbArgs[^1], allowedSpChild: false),
                _ => SemanticExpressionWalk.Children(expr).All(child => CheckTree(child, allowedSpChild: false))
            };
        }

        foreach (var root in body.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.Roots))
        {
            if (!CheckTree(root, allowedSpChild: false))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsCalleePrivateAbiLiveIn(string reason)
    {
        var name = reason[LiveInPrefix.Length..];
        var hash = name.IndexOf('#');
        if (hash >= 0)
        {
            name = name[..hash];
        }

        if (name is "sp" or "wsp" or "fp" or "lr")
        {
            return true;
        }

        if (name.Length >= 2 && int.TryParse(name.AsSpan(1), out var num))
        {
            return name[0] switch
            {
                'x' or 'w' => num is >= 19 and <= 30,
                'v' or 'd' or 's' or 'q' => num is >= 8 and <= 15,
                _ => false
            };
        }

        return false;
    }

    private static string? LiveInArgumentRegister(string reason)
    {
        var name = reason[LiveInPrefix.Length..];
        var hash = name.IndexOf('#');
        if (hash >= 0)
        {
            name = name[..hash];
        }

        if (name.Length != 2 || name[1] is < '0' or > '7')
        {
            return null;
        }

        return name[0] switch
        {
            'x' or 'w' => $"x{name[1]}",
            'v' or 's' or 'd' or 'q' => $"v{name[1]}",
            _ => null
        };
    }

    private static bool IsPureMultiFloatLeaf(SemanticMethod body, int laneCount)
    {
        if (!IsPureReader(body))
        {
            return false;
        }

        var hasReturn = false;
        foreach (var block in body.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.Return returned)
            {
                continue;
            }

            if (returned.Value is not SemanticExpression.RuntimeIntrinsic { Name: "abi.return_lanes", Arguments: var lanes }
                || lanes.Length != laneCount)
            {
                return false;
            }

            foreach (var lane in lanes)
            {
                if (RegisterClass(lane) is false)
                {
                    return false;
                }
            }

            hasReturn = true;
        }

        return hasReturn;
    }

    private static SemanticExpression ProjectFloatLaneZero(
        SemanticExpression mapped,
        IInstanceFieldLookup? lookup,
        Model.TypeKey context)
    {
        if (lookup is not null
            && mapped.Type is TypeConstraint.ManagedValue { Type: var mv }
            && lookup.FindInstanceField(mv, 0, context) is { Type: TypeConstraint.Float } firstFloat)
        {
            return new SemanticExpression.Field(firstFloat.Key, mapped, false, firstFloat.Type, mapped.Evidence);
        }

        return mapped;
    }

    private static SemanticMethod InlineSingleFloatRegisterRead(
        SemanticMethod method,
        SemanticBlock site,
        int index,
        SemanticMethod body,
        IReadOnlyDictionary<string, SemanticExpression> registerMap,
        IInstanceFieldLookup? lookup,
        SsaOperation siteOperation,
        EvidenceSet siteEvidence,
        out IReadOnlyList<int> bodyBlocks,
        out int continuation)
    {
        var localBase = MaxRegularLocalId(method) + 1;
        var bodyMaxLocal = body.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max();
        var returnedType = body.Blocks
            .Select(b => b.Statements.LastOrDefault())
            .OfType<SemanticStatement.Return>()
            .Select(r => r.Value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } ? inner.Type : r.Value?.Type)
            .FirstOrDefault(t => t is TypeConstraint.Float)
            ?? new TypeConstraint.Float(32, siteEvidence);
        var resultLocal = new SemanticExpression.Local(localBase + bodyMaxLocal + 1, null, returnedType, siteEvidence);
        var inlined = Inline(method, site, index, body, registerMap, lookup, out bodyBlocks, out continuation, resultLocal);
        return CallResultRegisterBinding.BindNativeResultRegisters(
            inlined,
            siteOperation,
            new Dictionary<string, SemanticExpression.Local>(StringComparer.Ordinal) { ["v0"] = resultLocal });
    }

    private static SemanticMethod InlineSingleGpRegisterRead(
        SemanticMethod method,
        SemanticBlock site,
        int index,
        SemanticMethod body,
        IReadOnlyDictionary<string, SemanticExpression> registerMap,
        IInstanceFieldLookup? lookup,
        SsaOperation siteOperation,
        EvidenceSet siteEvidence,
        out IReadOnlyList<int> bodyBlocks,
        out int continuation)
    {
        var localBase = MaxRegularLocalId(method) + 1;
        var bodyMaxLocal = body.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max();
        var returnedType = body.Blocks
            .Select(b => b.Statements.LastOrDefault())
            .OfType<SemanticStatement.Return>()
            .Select(r => r.Value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } ? inner.Type : r.Value?.Type)
            .FirstOrDefault(t => t is not null and not TypeConstraint.Unknown)
            ?? new TypeConstraint.Unknown(siteEvidence);
        var resultLocal = new SemanticExpression.Local(localBase + bodyMaxLocal + 1, "x0", returnedType, siteEvidence);
        var inlined = Inline(method, site, index, body, registerMap, lookup, out bodyBlocks, out continuation, resultLocal);
        return CallResultRegisterBinding.BindNativeResultRegisters(
            inlined,
            siteOperation,
            new Dictionary<string, SemanticExpression.Local>(StringComparer.Ordinal) { ["x0"] = resultLocal });
    }

    private static SemanticMethod InlineMultiFloat(
        SemanticMethod method,
        SemanticBlock site,
        int index,
        SemanticMethod body,
        IReadOnlyDictionary<string, SemanticExpression> registerMap,
        IInstanceFieldLookup? lookup,
        int laneCount,
        SemanticExpression.Local? existingLane0,
        SsaOperation siteOperation,
        EvidenceSet siteEvidence,
        out IReadOnlyList<int> bodyBlocks,
        out int continuation)
    {
        var nextBlock = method.Blocks.Max(block => block.Id) + 1;
        continuation = nextBlock++;
        var tail = continuation;
        var blockMap = body.Blocks.ToDictionary(block => block.Id, _ => nextBlock++);
        bodyBlocks = [.. blockMap.Values];
        var localBase = MaxRegularLocalId(method) + 1;
        var bodyMaxLocal = body.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max();
        var nextFresh = localBase + bodyMaxLocal + 1;
        var laneWidth = body.Blocks
            .SelectMany(b => b.Statements)
            .OfType<SemanticStatement.Return>()
            .Select(r => r.Value)
            .OfType<SemanticExpression.RuntimeIntrinsic>()
            .Where(i => i.Name == "abi.return_lanes")
            .SelectMany(i => i.Arguments)
            .Any(a => a.Type is TypeConstraint.Float { Width: 64 })
            ? 64
            : 32;
        var laneFloatType = new TypeConstraint.Float(laneWidth, siteEvidence);
        var laneLocals = new SemanticExpression.Local[laneCount];
        var regMap = new Dictionary<string, SemanticExpression.Local>(StringComparer.Ordinal);
        for (var lane = 0; lane < laneCount; lane++)
        {
            laneLocals[lane] = lane == 0 && existingLane0 is not null
                ? existingLane0 with { Type = existingLane0.Type is TypeConstraint.Float ? existingLane0.Type : laneFloatType }
                : new SemanticExpression.Local(nextFresh++, null, laneFloatType, siteEvidence);
            regMap[$"v{lane}"] = laneLocals[lane];
        }

        var context = method.Method.DeclaringType;
        SemanticExpression Substitute(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Parameter parameter => registerMap[$"x{Register(body, parameter)}"],
            SemanticExpression.Unknown unknown when unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal)
                && LiveInArgumentRegister(unknown.Reason) is { } liveReg
                && registerMap.TryGetValue(liveReg, out var mapped) =>
                    liveReg[0] == 'v' ? ProjectFloatLaneZero(mapped, lookup, context) : mapped,
            SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" } => registerMap[$"x{MethodInfoRegister(body)}"],
            SemanticExpression.Local local => local with { Id = local.Id + localBase },
            _ => expression
        };

        var exceptions = site.ExceptionSuccessors;
        var inlined = new List<SemanticBlock>();
        foreach (var block in body.Blocks)
        {
            var statements = block.Statements
                .SelectMany(statement => statement switch
                {
                    SemanticStatement.Return { Value: SemanticExpression.RuntimeIntrinsic { Name: "abi.return_lanes", Arguments: var lanes } } returned =>
                        lanes
                            .Select((laneExpr, i) => (SemanticStatement)new SemanticStatement.Assign(
                                laneLocals[i],
                                SemanticExpressionMap.Map(laneExpr, Substitute),
                                returned.Evidence))
                            .Append(new SemanticStatement.Branch(tail, returned.Evidence)),
                    SemanticStatement.Return returned =>
                        [new SemanticStatement.Branch(tail, returned.Evidence)],
                    SemanticStatement.Branch branch => [branch with { TargetBlock = blockMap[branch.TargetBlock] }],
                    SemanticStatement.ConditionalBranch conditional => [(SemanticStatement)(conditional with
                    {
                        Condition = SemanticExpressionMap.Map(conditional.Condition, Substitute),
                        TrueBlock = blockMap[conditional.TrueBlock],
                        FalseBlock = blockMap[conditional.FalseBlock]
                    })],
                    _ => (IEnumerable<SemanticStatement>)[SemanticExpressionMap.Map(statement, Substitute)]
                })
                .ToImmutableArray();
            inlined.Add(new SemanticBlock(blockMap[block.Id], statements, exceptions));
        }

        var head = new SemanticBlock(
            site.Id,
            [.. site.Statements.Take(index), new SemanticStatement.Branch(blockMap[body.EntryBlockId], site.Statements[index].Evidence)],
            exceptions);
        var rest = new SemanticBlock(tail, [.. site.Statements.Skip(index + 1)], exceptions);
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(block.Id == site.Id ? head : block);
        }

        result.AddBlock(rest);
        foreach (var block in inlined)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return CallResultRegisterBinding.BindNativeResultRegisters(result, siteOperation, regMap);
    }

    private static int MaxRegularLocalId(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .Where(id => id < SemanticLocalRenumbering.NestedBase)
            .DefaultIfEmpty(0)
            .Max();

    private static SemanticMethod Inline(
        SemanticMethod method,
        SemanticBlock site,
        int index,
        SemanticMethod body,
        IReadOnlyDictionary<string, SemanticExpression> registerMap,
        IInstanceFieldLookup? lookup,
        out IReadOnlyList<int> bodyBlocks,
        out int continuation,
        SemanticExpression.Local? resultLocal = null,
        (TypeConstraint Type, EvidenceSet Site)? carried = null,
        int frameHelperSubFrameIndex = 0)
    {
        var nextBlock = method.Blocks.Max(block => block.Id) + 1;
        continuation = nextBlock++;
        var tail = continuation;
        var blockMap = body.Blocks.ToDictionary(block => block.Id, _ => nextBlock++);
        bodyBlocks = [.. blockMap.Values];
        var localBase = MaxRegularLocalId(method) + 1;
        var bodyLocals = body.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max();
        var nextFresh = localBase + bodyLocals + 1;
        var context = method.Method.DeclaringType;

        // 若被调体会写内存（如 frameHelper）或同一形参被读多次，且实参是非平凡表达式（含字段读/数组读/调用/内存读），
        // 在跳转进内联体之前先落入临时局部拍快照，防止副作用重复求值或读到内联体写入后的脏值。
        var bodyHasWrites = body.Blocks
            .SelectMany(b => b.Statements)
            .Any(s => s is SemanticStatement.StoreIntrinsic
                || s is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference }
                || HasEffects(s));
        var argSnapshots = new List<SemanticStatement>();
        var effectiveMap = new Dictionary<string, SemanticExpression>(registerMap, StringComparer.Ordinal);
        if (bodyHasWrites)
        {
            var siteEv = site.Statements[index].Evidence;
            foreach (var (regKey, argExpr) in registerMap)
            {
                if (!IsSnapshotSafeArg(argExpr))
                {
                    var snap = new SemanticExpression.Local(nextFresh++, null, argExpr.Type, siteEv);
                    argSnapshots.Add(new SemanticStatement.Assign(snap, argExpr, siteEv));
                    effectiveMap[regKey] = snap;
                }
            }
        }

        SemanticExpression MakeDisjointSubFrameSp(EvidenceSet ev)
        {
            var subFrameEv = ev.Add(new EvidenceRef(
                EvidenceSourceKind.Derived,
                EvidenceConfidence.Fact,
                "inline.subframe",
                "inlined callee disjoint subframe"));
            var ptrBits = TargetAbiDescriptor.For(method.Abi).PointerBits;
            var i64 = new TypeConstraint.Integer(ptrBits, Signedness.Signed, subFrameEv);
            return new SemanticExpression.Binary(
                "-",
                new SemanticExpression.RuntimeIntrinsic("Default", [], i64, subFrameEv),
                new SemanticExpression.Constant(65536L + frameHelperSubFrameIndex * 4096L, i64, subFrameEv),
                i64,
                subFrameEv);
        }

        SemanticExpression Substitute(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Parameter parameter => effectiveMap[$"x{Register(body, parameter)}"],
            SemanticExpression.Unknown unknown when frameHelperSubFrameIndex > 0
                && unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal)
                && IsCalleeSpLiveIn(unknown.Reason) => MakeDisjointSubFrameSp(unknown.Evidence),
            SemanticExpression.Unknown unknown when unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal)
                && LiveInArgumentRegister(unknown.Reason) is { } liveReg
                && effectiveMap.TryGetValue(liveReg, out var mapped) =>
                    liveReg[0] == 'v' ? ProjectFloatLaneZero(mapped, lookup, context) : mapped,
            SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" } => effectiveMap[$"x{MethodInfoRegister(body)}"],
            SemanticExpression.Local local => local with { Id = local.Id + localBase },
            _ => expression
        };

        // 结果寄存器被读的调用：返回值交给一颗新局部（号排在并进来的局部之后），返回的那次调用带上调用点的证据——
        // 它就是「这条调用指令的结果」，占位值按身份接到这颗局部上（CallResultRegisterBinding）。
        if (carried is var (carriedType, carriedSite))
        {
            resultLocal = new SemanticExpression.Local(nextFresh++, null, carriedType, carriedSite);
        }

        SemanticExpression Returned(SemanticExpression value)
        {
            // 原生函数没有 metadata 签名，返回值外面那层 abi.return_cast 只是转成它的「未知」返回类型。
            var mapped = SemanticExpressionMap.Map(
                value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returnedValue] } ? returnedValue : value,
                Substitute);
            return carried is var (_, identity) && mapped is SemanticExpression.Call call
                ? call with { Evidence = call.Evidence.Union(identity) }
                : mapped;
        }

        var exceptions = site.ExceptionSuccessors;
        var inlined = new List<SemanticBlock>();
        foreach (var block in body.Blocks)
        {
            var statements = block.Statements
                .SelectMany(statement => statement switch
                {
                    // 被调函数的返回值调用点不读：回到续流；返回的式子里有调用（尾调用转发）时那次调用照样要执行，留成一句。
                    SemanticStatement.Return { Value: { } unread } returned when resultLocal is null && HasEffects(unread) =>
                        [
                            new SemanticStatement.Expression(Returned(unread), returned.Evidence),
                            new SemanticStatement.Branch(tail, returned.Evidence)
                        ],
                    SemanticStatement.Return returned when resultLocal is null || returned.Value is null =>
                        [new SemanticStatement.Branch(tail, returned.Evidence)],
                    // 读返回值：返回的那个值赋给调用点的结果局部，再回到续流。
                    SemanticStatement.Return returned =>
                        [
                            new SemanticStatement.Assign(resultLocal, Returned(returned.Value!), returned.Evidence),
                            new SemanticStatement.Branch(tail, returned.Evidence)
                        ],
                    SemanticStatement.Branch branch => [branch with { TargetBlock = blockMap[branch.TargetBlock] }],
                    SemanticStatement.ConditionalBranch conditional => [(SemanticStatement)(conditional with
                    {
                        Condition = SemanticExpressionMap.Map(conditional.Condition, Substitute),
                        TrueBlock = blockMap[conditional.TrueBlock],
                        FalseBlock = blockMap[conditional.FalseBlock]
                    })],
                    _ => (IEnumerable<SemanticStatement>)[SemanticExpressionMap.Map(statement, Substitute)]
                })
                .ToImmutableArray();
            // 被调函数自身的内部受保护区间（如 finally 内嵌 try/catch）映射到新块号并排在内层，未捕获异常再落向调用点外层受保护区间。
            var blockExceptions = block.ExceptionSuccessors.IsDefaultOrEmpty
                ? exceptions
                : [.. block.ExceptionSuccessors.Select(eh => blockMap[eh]).Concat(exceptions).Distinct()];
            inlined.Add(new SemanticBlock(blockMap[block.Id], statements, blockExceptions));
        }

        var head = new SemanticBlock(
            site.Id,
            [.. site.Statements.Take(index), .. argSnapshots, new SemanticStatement.Branch(blockMap[body.EntryBlockId], site.Statements[index].Evidence)],
            exceptions);
        var rest = new SemanticBlock(tail, [.. site.Statements.Skip(index + 1)], exceptions);
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(block.Id == site.Id ? head : block);
        }

        result.AddBlock(rest);
        foreach (var block in inlined)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    private static bool IsSnapshotSafeArg(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
        SemanticExpression.AddressOf { Target: SemanticExpression.Local or SemanticExpression.Parameter } => true,
        SemanticExpression.RuntimeIntrinsic { Name: var name }
            when name.StartsWith("metadata.", StringComparison.Ordinal) => true,
        _ => false
    };

    private static bool HasEffects(SemanticStatement statement) =>
        SemanticExpressionWalk.Roots(statement).Any(HasEffects);

    private static HashSet<int> ReadLocals(SemanticMethod method)
    {
        var reads = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? [assign.Value]
                : SemanticExpressionWalk.Roots(statement);
            foreach (var local in roots.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                reads.Add(local.Id);
            }
        }

        return reads;
    }

    private static bool IsAcyclic(SemanticMethod body)
    {
        var blocks = body.Blocks.ToDictionary(block => block.Id);
        var state = new Dictionary<int, int>();
        return Visit(body.EntryBlockId);

        bool Visit(int id)
        {
            switch (state.GetValueOrDefault(id))
            {
                case 1:
                    return false;
                case 2:
                    return true;
            }

            if (!blocks.TryGetValue(id, out var block))
            {
                return false;
            }

            state[id] = 1;
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!Visit(successor))
                {
                    return false;
                }
            }

            state[id] = 2;
            return true;
        }
    }
}
