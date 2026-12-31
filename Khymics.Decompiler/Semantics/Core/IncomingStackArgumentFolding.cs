using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record IncomingStackArgumentFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 AAPCS64 溢出到入口栈上的入参从丢失的帧基址读回收成形参。
///
/// 超过 <c>x0–x7</c> / <c>v0–v7</c> 的整数、指针、间接大结构体落在调用方
/// <c>sp</c> 上。被调开帧 <c>sub sp, sp, #N</c> / <c>str xzr, [sp, #-N]!</c>
/// 之后，第 <c>k</c> 个栈槽在 <c>[new_sp + N + 8k]</c>，相对入口
/// <c>sp</c> 就是 <c>+8k</c>。live-in <c>sp</c> 丢失时，开帧会变成
/// <c>store_writeback(default, -N)</c> 或 <c>default - N</c>，随后
/// <c>load.unknown(wb, N+off)</c> 看起来像随便读一格，其实是第
/// <c>off</c> 个入栈实参。槽位由 <see cref="Aapcs64Abi"/> 按形参类型排，
/// 不绑 Unity / metadata 版本，也不写死某个方法的参数个数。
/// </summary>
public static class IncomingStackArgumentFolding
{
    private const string LiveInPrefix = "未绑定的 SSA live-in ";

    public static IncomingStackArgumentFoldingResult Apply(
        SemanticMethod method,
        IAbiLayoutClassifier? abi = null,
        IInstanceFieldLookup? fields = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var descriptor = abi?.AbiDescriptor ?? TargetAbiDescriptor.For(method.Abi);
        if (!TryStackParameters(method, abi, fields, descriptor, out var stackSlots, out var held, out var laneSlots, out var highWords, out var splitTails))
        {
            return new IncomingStackArgumentFoldingResult(method, 0);
        }

        var assignments = SemanticDefinitions.Collect(method);
        var declaringType = method.Method.DeclaringType;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = SemanticExpressionRewrite.Statement(
                    statements[index],
                    expression =>
                    {
                        if (!TryRewritePairLane(expression, assignments, stackSlots, held, laneSlots, highWords, descriptor, out var parameter)
                            && !TryRewriteLoad(expression, assignments, stackSlots, held, laneSlots, highWords, splitTails, fields, declaringType, descriptor, out parameter))
                        {
                            return expression;
                        }

                        folded++;
                        return parameter;
                    });
                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                statements[index] = next;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        if (folded == 0)
        {
            return new IncomingStackArgumentFoldingResult(method, 0);
        }

        var recovered = SemanticReachability.KeepReachable(method, rewritten);
        var cleaned = SubstituteByRefParameterAliases(DropUnusedLostFrameOpens(recovered));
        return new IncomingStackArgumentFoldingResult(cleaned, folded);
    }

    /// <summary>
    /// 入栈传递的 <c>ref</c> / <c>out</c> 形参从入口栈格读入寄存器后，语义 IR 会落成 <c>assign xK = param</c>；
    /// 该局部只是指向调用方存储的指针别名，若留作普通值类型局部会被后续 <see cref="ValueSlotWebSplitting"/> 当成局部栈槽切开，
    /// 令写进 <c>out</c> 形参的清零与 <c>memcpy</c> 断链消失。将全部单定义别名直接代回 <paramref name="method"/> 的形参节点本身，
    /// 与寄存器传入的 <c>ref</c>/<c>out</c> 形参保持完全一致的 IR 语义。
    /// </summary>
    private static SemanticMethod SubstituteByRefParameterAliases(SemanticMethod method)
    {
        var assignCounts = new Dictionary<int, int>();
        var candidateAliases = new Dictionary<int, SemanticExpression.Parameter>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
            {
                assignCounts[target.Id] = assignCounts.GetValueOrDefault(target.Id) + 1;
                if (rhs is SemanticExpression.Parameter param && ByRefParameterAccessFolding.IsByRef(param))
                {
                    candidateAliases[target.Id] = param;
                }
            }
        }

        if (candidateAliases.Count == 0)
        {
            return method;
        }

        var aliases = new Dictionary<int, SemanticExpression.Parameter>();
        foreach (var (localId, param) in candidateAliases)
        {
            if (assignCounts.GetValueOrDefault(localId) == 1)
            {
                aliases[localId] = param;
            }
        }

        if (aliases.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && aliases.ContainsKey(target.Id))
                {
                    changed = true;
                    continue;
                }

                var mapped = SemanticExpressionRewrite.Statement(statement, expression =>
                    expression is SemanticExpression.Local local && aliases.TryGetValue(local.Id, out var param)
                        ? param
                        : expression);
                changed |= !ReferenceEquals(mapped, statement);
                statements.Add(mapped);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 隐藏实参也会落在入口栈上：用户实参把 x0–x7 占满之后，末尾的 <c>const MethodInfo* method</c>（和它前面完全共享的
    /// <c>il2cppRetVal</c>）在入口 sp 的固定位移上。读那一格读到的就是 <c>runtime.methodinfo</c> / <c>runtime.shared_return</c>。
    /// 不认的话 <c>method-&gt;klass-&gt;rgctx_data</c> 这条链没有根：完全共享的方法里 sizeof(T)、类型令牌、按它们开的栈块全都认不出来
    /// （UniTask <c>WhenAllPromise&lt;T1…T11&gt;</c> 的构造：this 加十一个 <c>UniTask&lt;Ti&gt;</c> 是十二个指针，MethodInfo* 在入口 sp + 32，
    /// 296 处残留，RGCTX 表的读最后被按位移猜成 SchemaNames 的字段）。在降层收尾时做：后面认运行时结构的各趟一开始就要这个根。
    /// </summary>
    private static readonly bool TraceHidden = Environment.GetEnvironmentVariable("IL2CPP_TRACE_HIDDENARGS") == "1";

    internal static SemanticMethod BindHiddenArguments(
        SemanticMethod method,
        long? runtimeMethod,
        long? sharedReturn,
        string? coreLibAssembly = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var descriptor = TargetAbiDescriptor.For(method.Abi);
        var pointerSize = descriptor.PointerSize;
        var coreLib = string.IsNullOrWhiteSpace(coreLibAssembly) ? ResolveCoreLibAssembly(method) : coreLibAssembly;
        if (TraceHidden)
        {
            Console.Error.WriteLine($"[hidden-args] {method.Method} methodinfo@{runtimeMethod?.ToString() ?? "-"} retval@{sharedReturn?.ToString() ?? "-"}");
        }

        if (runtimeMethod is null && sharedReturn is null)
        {
            return method;
        }

        var assignments = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                var next = SemanticExpressionRewrite.Statement(statements[index], Hidden);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements = statements.SetItem(index, next);
                }
            }

            if (!statements.Equals(block.Statements))
            {
                rewritten[block.Id] = block with { Statements = statements };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);

        SemanticExpression Hidden(SemanticExpression expression)
        {
            long offset;
            switch (expression)
            {
                // 一次指针宽的读正好落在那一格上。
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", AccessWidth: var width } load
                    when (width == 0 || width == pointerSize)
                        && TryLoadEntryOffset(load, assignments, descriptor, out offset):
                    break;
                // 成对读（ldp）的第 k 路：指令上记着这一路是一个指针宽寄存器的才按 +ptrSize*k 算（向量里取分量的那种 lane 不是）。
                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", AccessWidth: var laneWidth, Arguments: [var token, var lane] }
                    when laneWidth == pointerSize
                        && SemanticConstants.TryInt64(lane, out var k)
                        && k is >= 0 and <= 1
                        && SemanticDefinitions.Deref(token, assignments) is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: var pairWidth } pair
                        && (pairWidth == 0 || pairWidth == pointerSize * 2)
                        && TryLoadEntryOffset(pair, assignments, descriptor, out var start):
                    offset = start + k * pointerSize;
                    break;
                default:
                    return expression;
            }

            if (TraceHidden)
            {
                Console.Error.WriteLine($"[hidden-args]   入口栈 +{offset}：{SemanticDump.Expression(expression)}");
            }

            if (offset == runtimeMethod)
            {
                return new SemanticExpression.RuntimeIntrinsic(
                    "runtime.methodinfo",
                    [],
                    new TypeConstraint.ManagedReference(new TypeKey(coreLib, "System.Reflection", "MethodInfo"), expression.Evidence),
                    expression.Evidence);
            }

            return offset == sharedReturn
                ? new SemanticExpression.RuntimeIntrinsic(
                    "runtime.shared_return",
                    [],
                    new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, expression.Evidence),
                    expression.Evidence)
                : expression;
        }
    }

    private static string ResolveCoreLibAssembly(SemanticMethod method)
    {
        foreach (var candidate in EnumerateCoreLibCandidates(method.Method.DeclaringType))
        {
            return candidate;
        }

        foreach (var parameter in method.Parameters)
        {
            if (parameter.Type is TypeConstraint.ManagedReference { Type: { } r })
            {
                foreach (var candidate in EnumerateCoreLibCandidates(r))
                {
                    return candidate;
                }
            }
            else if (parameter.Type is TypeConstraint.ManagedValue { Type: var v })
            {
                foreach (var candidate in EnumerateCoreLibCandidates(v))
                {
                    return candidate;
                }
            }
        }

        return "mscorlib";

        static IEnumerable<string> EnumerateCoreLibCandidates(TypeKey type)
        {
            if (TypeKey.IsCoreLibAssembly(type.Assembly))
            {
                yield return type.Assembly;
            }

            foreach (var arg in type.Arguments)
            {
                foreach (var nested in EnumerateCoreLibCandidates(arg))
                {
                    yield return nested;
                }
            }
        }
    }

    /// <summary>按值落在入口栈上的一颗 HFA 形参：起点、每路宽、路数。</summary>
    private readonly record struct StackHfa(long Start, int Width, int Count, SemanticExpression.Parameter Parameter)
    {
        /// <summary>入口偏移 <paramref name="offset"/> 落在第几路上；不在这颗形参里、或不在路的起点上为 null。</summary>
        public int? LaneAt(long offset) =>
            offset >= Start && offset < Start + (long)Width * Count && (offset - Start) % Width == 0
                ? (int)((offset - Start) / Width)
                : null;
    }

    /// <param name="lanes">
    /// 按值落在栈上的 HFA 形参：<c>(Vector3 a, b, c, d, …)</c> 里 c 放不进剩下的 v 寄存器，整颗在入口栈上，
    /// 读 c.y 是 <c>[entry + off(c) + 4]</c>，不在任何形参的起点上。
    /// </param>
    private readonly record struct SplitStackTail(long Start, int HeadBytes, int TailSize, SemanticExpression.Parameter Parameter);

    /// <summary>本方法经栈传进来的形参：相对入口 sp 的位移 → 形参（与 <see cref="Apply"/> 同一套 ABI 排布）。算不出时为空。</summary>
    internal static IReadOnlyDictionary<long, SemanticExpression.Parameter>? StackParameters(SemanticMethod method, IAbiLayoutClassifier? abi) =>
        TryStackParameters(method, abi, null, abi?.AbiDescriptor ?? TargetAbiDescriptor.For(method.Abi), out var slots, out _, out _, out _, out _) ? slots : null;

    /// <param name="highWords">
    /// 不是 HFA 的 9–16 字节值类型整颗落在入口栈上（x0–x7 用完了）：键是它第 1 个 8 字节寄存器字的入口偏移（起点 + 8）。
    /// </param>
    /// <summary>
    /// 落在入口栈上的形参：相对入口 sp 的位移 → 形参（调用方按目标 ABI 摆放，排法同 <see cref="TryStackParameters"/>）。交回的是方法体里的那颗形参。
    /// </summary>
    internal static IReadOnlyDictionary<long, SemanticExpression.Parameter> StackParameterSlots(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? fields)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!TryStackParameters(method, abi, fields, abi?.AbiDescriptor ?? TargetAbiDescriptor.For(method.Abi), out var slots, out _, out _, out _, out _))
        {
            return new Dictionary<long, SemanticExpression.Parameter>();
        }

        var declared = method.Parameters.ToDictionary(parameter => parameter.Index);
        return slots
            .Where(pair => declared.ContainsKey(pair.Value.Index))
            .ToDictionary(pair => pair.Key, pair => declared[pair.Value.Index]);
    }

    /// <summary>
    /// 只按签名排出落在入口栈上的形参（来源引擎用：不要语义方法，只要类型）：形参下标、相对入口 sp 的位移、调用方在那里放了几个字节、
    /// 是不是只放了一枚副本地址（间接传）。排法同 <see cref="TryStackParameters"/>；ARM32 寄存器/栈分裂聚合的栈尾不按整颗偏移 0 写入本表。排不出为空表。
    /// </summary>
    internal static IReadOnlyList<(int Index, long Offset, int Size, bool Indirect)> StackLocations(
        bool isStatic,
        TypeConstraint returnType,
        IReadOnlyList<(int Index, string Name, TypeConstraint Type)> parameters,
        IAbiLayoutClassifier? abi,
        TargetAbiDescriptor? descriptor = null)
    {
        var effectiveDescriptor = abi?.AbiDescriptor ?? descriptor ?? TargetAbiDescriptor.Aapcs64;
        if (parameters.Count == 0
            || abi is null && parameters.Any(parameter => !CanFallbackClassify(parameter.Type)))
        {
            return [];
        }

        var pointerSize = effectiveDescriptor.PointerSize;
        var classifier = ResolveClassifier(abi, effectiveDescriptor);
        var returnAddressBias = ReturnAddressBias(classifier, pointerSize);
        var signature = new Aapcs64MethodSignature(
            Classify(returnType, abi, pointerSize),
            parameters.Select(parameter => new Aapcs64Parameter(parameter.Name, ClassifyParameter(parameter.Type, abi, pointerSize))),
            hasThis: !isStatic);
        var users = classifier.Classify(signature).Parameters
            .Where(entry => entry.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.None)
            .ToArray();
        if (users.Length != parameters.Count)
        {
            return [];
        }

        var homes = new List<(int Index, long Offset, int Size, bool Indirect)>();
        for (var index = 0; index < users.Length; index++)
        {
            var location = users[index].Location;
            if (location.Kind is Aapcs64LocationKind.Stack or Aapcs64LocationKind.IndirectStack && location.StackOffset is { } offset)
            {
                var indirect = location.Kind == Aapcs64LocationKind.IndirectStack;
                homes.Add((parameters[index].Index, offset + returnAddressBias, indirect ? pointerSize : location.Size, indirect));
            }
        }

        return homes;
    }

    /// <summary>
    /// 只按签名排出每个形参交在哪里（来源引擎用）：寄存器名或入口栈上的位移，按目标 ABI 的指派（与 <see cref="StackLocations"/> 同一张表）。
    /// 排不出（没有布局分类、形参个数对不上）为空表。
    /// </summary>
    internal static IReadOnlyList<(int Index, Disassembly.Aapcs64Location Location)> ParameterLocations(
        bool isStatic,
        TypeConstraint returnType,
        IReadOnlyList<(int Index, string Name, TypeConstraint Type)> parameters,
        IAbiLayoutClassifier? abi,
        TargetAbiDescriptor? descriptor = null)
    {
        var effectiveDescriptor = abi?.AbiDescriptor ?? descriptor ?? TargetAbiDescriptor.Aapcs64;
        if (parameters.Count == 0
            || abi is null && parameters.Any(parameter => !CanFallbackClassify(parameter.Type)))
        {
            return [];
        }

        var pointerSize = effectiveDescriptor.PointerSize;
        var classifier = ResolveClassifier(abi, effectiveDescriptor);
        var returnAddressBias = ReturnAddressBias(classifier, pointerSize);
        var signature = new Aapcs64MethodSignature(
            Classify(returnType, abi, pointerSize),
            parameters.Select(parameter => new Aapcs64Parameter(parameter.Name, ClassifyParameter(parameter.Type, abi, pointerSize))),
            hasThis: !isStatic);
        var users = classifier.Classify(signature).Parameters
            .Where(entry => entry.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.None)
            .ToArray();
        if (users.Length != parameters.Count)
        {
            return [];
        }

        return
        [
            .. users.Select((entry, index) =>
            {
                var loc = entry.Location;
                if (returnAddressBias != 0 && loc.StackOffset is { } stackOff)
                {
                    loc = loc with { StackOffset = stackOff + returnAddressBias };
                }

                return (parameters[index].Index, loc);
            })
        ];
    }

    /// <summary>入口栈传实参布局：偏移 → 形参与该槽占位字节数。</summary>
    internal readonly record struct IncomingStackLayout(
        IReadOnlyDictionary<long, SemanticExpression.Parameter> Slots,
        IReadOnlyDictionary<long, int> Held);

    /// <summary>计算当前方法的入栈实参字节布局；无栈传实参或无法分类时返回 null。</summary>
    internal static IncomingStackLayout? TryIncomingStackLayout(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? fields) =>
        TryStackParameters(method, abi, fields, abi?.AbiDescriptor ?? TargetAbiDescriptor.For(method.Abi), out var slots, out var held, out _, out _, out _)
            ? new IncomingStackLayout(slots, held)
            : null;

    /// <summary>宽读指令指向当前方法入口栈传实参区时，算出相对入口 <c>sp</c> 的偏移。</summary>
    internal static bool TryIncomingLoadOffset(
        SemanticExpression.RuntimeIntrinsic load,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out long offset,
        TargetAbiDescriptor? descriptor = null)
    {
        offset = 0;
        return IsIncomingLoad(load.Name)
            && TryLoadEntryOffset(load, assignments, descriptor ?? TargetAbiDescriptor.Aapcs64, out offset);
    }

    private static IAbiClassifier ResolveClassifier(IAbiLayoutClassifier? abi, TargetAbiDescriptor descriptor) =>
        abi?.AbiClassifier ?? descriptor.Architecture switch
        {
            TargetArchitecture.Arm32 => Arm32AbiClassifier.For(descriptor.Abi),
            TargetArchitecture.X64 => X64AbiClassifier.For(descriptor.Abi),
            _ => Aapcs64Abi.For(descriptor.Abi)
        };

    private static int ReturnAddressBias(IAbiClassifier classifier, int pointerSize) =>
        classifier.ReturnAddressRegisterName is null ? pointerSize : 0;

    /// <param name="held">
    /// 每一格里调用方放了几个字节：按值传的是值的大小，间接传的（大于直接聚合上限的值类型、完全共享泛型的值）只是一枚指针宽度的副本地址。
    /// 读宽超过它就跨到了下一个形参（<c>ldp x11, x10, [entry, #0x28]</c> 一次读进 UniTask WhenAny 的 task14、task15 两个副本地址）。
    /// </param>
    private static bool TryStackParameters(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? fields,
        TargetAbiDescriptor descriptor,
        out Dictionary<long, SemanticExpression.Parameter> slots,
        out Dictionary<long, int> held,
        out List<StackHfa> lanes,
        out Dictionary<long, SemanticExpression.Parameter> highWords,
        out List<SplitStackTail> splitTails)
    {
        slots = [];
        held = [];
        lanes = [];
        highWords = [];
        splitTails = [];
        if (method.Parameters.IsDefaultOrEmpty)
        {
            return false;
        }

        if (abi is null && method.Parameters.Any(parameter => !CanFallbackClassify(parameter.Type)))
        {
            return false;
        }

        var pointerSize = descriptor.PointerSize;
        var classifier = ResolveClassifier(abi, descriptor);
        var returnAddressBias = ReturnAddressBias(classifier, pointerSize);
        var signature = new Aapcs64MethodSignature(
            Classify(method.ReturnType, abi, pointerSize),
            method.Parameters.Select(parameter =>
                new Aapcs64Parameter(parameter.Name, ClassifyParameter(parameter.Type, abi, pointerSize))),
            hasThis: !method.IsStatic);
        var layout = classifier.Classify(signature);
        var users = layout.Parameters
            .Where(entry => entry.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.None)
            .ToArray();
        if (users.Length != method.Parameters.Length)
        {
            return false;
        }

        for (var index = 0; index < users.Length; index++)
        {
            var location = users[index].Location;
            // AAPCS32 Stage C.12：非基本聚合拆进剩余核心寄存器与栈（StackOffset 为栈尾起点，结构体内起始偏移为 Registers.Length * pointerSize）。
            if (location.Kind == Aapcs64LocationKind.GeneralRegisters && location.StackOffset is { } splitStackOffset)
            {
                var headBytes = location.Registers.Length * pointerSize;
                var tailSize = Math.Max(0, location.Size - headBytes);
                if (tailSize > 0)
                {
                    splitTails.Add(new SplitStackTail(
                        splitStackOffset + returnAddressBias,
                        headBytes,
                        tailSize,
                        BodyParameter(method.Parameters[index], fields, method.Method.DeclaringType)));
                }

                continue;
            }

            if (location.Kind is not (Aapcs64LocationKind.Stack or Aapcs64LocationKind.IndirectStack)
                || location.StackOffset is not { } rawOffset)
            {
                continue;
            }

            var offset = rawOffset + returnAddressBias;
            if (!slots.TryAdd(offset, BodyParameter(method.Parameters[index], fields, method.Method.DeclaringType)))
            {
                return false;
            }

            held[offset] = location.Kind == Aapcs64LocationKind.IndirectStack ? pointerSize : location.Size;

            var type = users[index].Parameter.Type;
            if (location.Kind == Aapcs64LocationKind.Stack && Metadata.ValueTypeAbiLayout.For(descriptor.Abi).IsTwoRegisterAggregate(type))
            {
                highWords[offset + pointerSize] = method.Parameters[index];
            }

            if (location.Kind == Aapcs64LocationKind.Stack && type.IsHomogeneousAggregate)
            {
                var laneWidth = type.HomogeneousElementKind switch
                {
                    Aapcs64TypeKind.Float16 => 2,
                    Aapcs64TypeKind.Float32 => 4,
                    Aapcs64TypeKind.Float64 or Aapcs64TypeKind.Vector64 => 8,
                    Aapcs64TypeKind.Vector128 => 16,
                    _ => 4
                };
                lanes.Add(new StackHfa(
                    offset,
                    laneWidth,
                    type.HomogeneousElementCount,
                    method.Parameters[index]));
            }
        }

        return slots.Count > 0 || splitTails.Count > 0;
    }

    private static bool TryRewriteLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<long, SemanticExpression.Parameter> slots,
        IReadOnlyDictionary<long, int> held,
        IReadOnlyList<StackHfa> lanes,
        IReadOnlyDictionary<long, SemanticExpression.Parameter> highWords,
        IReadOnlyList<SplitStackTail> splitTails,
        IInstanceFieldLookup? fields,
        TypeKey? declaringType,
        TargetAbiDescriptor descriptor,
        out SemanticExpression parameter)
    {
        parameter = null!;
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !IsIncomingLoad(intrinsic.Name)
            || intrinsic.Arguments.Length < 1)
        {
            return false;
        }

        if (!TryLoadEntryOffset(intrinsic, assignments, descriptor, out var offset))
        {
            return false;
        }

        var pointerSize = descriptor.PointerSize;

        // HFA/HVA 的第 k 路（含 k == 0！）：必须在 whole 匹配之前先拦截，否则 `ldr s0, [entry, #off]`（4B 读 Vector3.x）
        // 因 4 <= 12 会被错误改写成整颗 Vector3 而非 lane 0（c.x）！
        foreach (var hfa in lanes)
        {
            if (hfa.LaneAt(offset) is >= 0 and var lane && intrinsic.AccessWidth == hfa.Width)
            {
                parameter = Lane(hfa, lane, intrinsic.Evidence);
                return true;
            }
        }

        // 读宽超过这个形参的值（`ldp x20, x26, [entry]` 一次读两个指针宽的形参）：整颗换成第一个形参会把第二路丢掉，
        // 按路拆的归 TryRewritePairLane（Newtonsoft JsonSerializerInternalReader.ReadMetadataPropertiesToken 的 out newValue、out id）。
        // 值类型形参看不出值宽时按这一格里放了几个字节判：间接传的只有指针宽度的副本地址。
        if (slots.TryGetValue(offset, out var whole)
            && !(intrinsic.AccessWidth > 0 && ValueBytes(whole.Type, pointerSize) is > 0 and var bytes && intrinsic.AccessWidth > bytes)
            && !(intrinsic.AccessWidth > 0 && held.TryGetValue(offset, out var stored) && stored > 0 && intrinsic.AccessWidth > stored))
        {
            // 非 HFA 按值栈传结构体（如 Vector3Int / RectInt / Decimal）在 +0 处的窄子字段读（如 4B `ldr w8, [entry, #off]`）：
            // 若读宽严格小于结构体尺寸，应解析为偏移 0 处的子字段而非整颗结构体。
            if (whole.Type is TypeConstraint.ManagedValue { Type: var structType }
                && intrinsic.AccessWidth > 0
                && held.TryGetValue(offset, out var structBytes)
                && structBytes > intrinsic.AccessWidth
                && fields?.FindInstanceField(structType, 0, declaringType) is { } firstField
                && FieldWidthMatches(firstField, intrinsic.AccessWidth, fields, declaringType, pointerSize))
            {
                parameter = new SemanticExpression.Field(firstField.Key, whole, false, firstField.Type, intrinsic.Evidence);
                return true;
            }

            parameter = whole;
            return true;
        }

        // 栈上两寄存器值类型的后半个寄存器字（`ldr x23, [entry, #off+ptrSize]`，g2 GlbBuilder.AccessorDef 构造的第 7 个实参 Vector3? max）：
        // 和寄存器里传进来的一样，是它的第 1 个寄存器字。
        if (intrinsic.AccessWidth == pointerSize && highWords.TryGetValue(offset, out var pair))
        {
            parameter = RegisterLanes.LoadLane(pair, 1, intrinsic.Evidence);
            return true;
        }

        // 非 HFA 按值栈传结构体的非零偏移子字段读（如 Vector3Int.y @+4、Vector3Int.z @+8 4B、RectInt.height @+12），
        // 以及 AAPCS32 寄存器/栈分裂聚合落在栈尾上的子字段读。
        if (fields is not null && intrinsic.AccessWidth > 0)
        {
            foreach (var tail in splitTails)
            {
                if (tail.Parameter.Type is TypeConstraint.ManagedValue { Type: var ownerKey }
                    && offset >= tail.Start
                    && offset + intrinsic.AccessWidth <= tail.Start + tail.TailSize
                    && fields.FindInstanceField(ownerKey, tail.HeadBytes + (offset - tail.Start), declaringType) is { } tailField
                    && FieldWidthMatches(tailField, intrinsic.AccessWidth, fields, declaringType, pointerSize))
                {
                    parameter = new SemanticExpression.Field(tailField.Key, tail.Parameter, false, tailField.Type, intrinsic.Evidence);
                    return true;
                }
            }

            foreach (var (slotOffset, slotParam) in slots)
            {
                if (slotParam.Type is TypeConstraint.ManagedValue { Type: var ownerKey }
                    && held.TryGetValue(slotOffset, out var slotSize)
                    && slotSize > intrinsic.AccessWidth
                    && offset > slotOffset
                    && offset + intrinsic.AccessWidth <= slotOffset + slotSize
                    && fields.FindInstanceField(ownerKey, offset - slotOffset, declaringType) is { } subField
                    && FieldWidthMatches(subField, intrinsic.AccessWidth, fields, declaringType, pointerSize))
                {
                    parameter = new SemanticExpression.Field(subField.Key, slotParam, false, subField.Type, intrinsic.Evidence);
                    return true;
                }
            }
        }

        return false;
    }

    private static bool FieldWidthMatches(
        InstanceFieldBinding field,
        int accessWidth,
        IInstanceFieldLookup? fields,
        TypeKey? declaringType,
        int pointerSize)
    {
        var width = ValueBytes(field.Type, pointerSize);
        if (width <= 0 && field.Type is TypeConstraint.ManagedValue { Type: var nested } && fields is not null)
        {
            width = fields.UnboxedInstanceSize(nested, declaringType) ?? 0;
        }

        if (width > 0)
        {
            return width == accessWidth;
        }

        // 未解析宽度的枚举/标量回退，绝不让未定出宽度的嵌套聚合结构体吞掉窄标量读。
        return field.Type is not TypeConstraint.ManagedValue;
    }

    /// <summary>
    /// 成对读的一路：<c>ldp s1, s14, [entry, #off]</c> 降成 <c>p = load.compound(entry, off)</c> 再取 <c>compound_part(p, k)</c>，
    /// 第 k 路在入口偏移 <c>off + k × 路宽</c> 上（<c>(Vector3 a, b, c, d)</c> 的 c.y、c.z 一次读进来）。
    /// </summary>
    private static bool TryRewritePairLane(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<long, SemanticExpression.Parameter> slots,
        IReadOnlyDictionary<long, int> held,
        IReadOnlyList<StackHfa> lanes,
        IReadOnlyDictionary<long, SemanticExpression.Parameter> highWords,
        TargetAbiDescriptor descriptor,
        out SemanticExpression parameter)
    {
        parameter = null!;
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var token, var index] } part
            || !SemanticConstants.TryInt64(index, out var k)
            || k is < 0 or > 3
            || SemanticDefinitions.Deref(token, assignments) is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } pair
            || !TryLoadEntryOffset(pair, assignments, descriptor, out var offset))
        {
            return false;
        }

        var pointerSize = descriptor.PointerSize;
        var pointerBits = descriptor.PointerBits;

        foreach (var hfa in lanes)
        {
            if (hfa.LaneAt(offset) is not null
                && (pair.AccessWidth == 0 || pair.AccessWidth % hfa.Width == 0)
                && hfa.LaneAt(offset + k * hfa.Width) is { } lane)
            {
                parameter = Lane(hfa, lane, part.Evidence);
                return true;
            }
        }

        // 成对读跨过两个形参（DOTween RectPlugin.EvaluateAndApply：`ldp s12, s1, [entry, #0xc]` 一路是整颗走栈的 Rect changeValue 的 height，
        // 一路是紧跟着的 float duration）：第 k 路按路宽落在哪个形参上就是哪个——HFA 形参的分量，或宽度对得上的标量形参。
        var laneBytes = part.AccessWidth > 0 ? part.AccessWidth : pair.AccessWidth > 0 ? pair.AccessWidth / 2 : 0;
        if (laneBytes is 4 or 8)
        {
            var at = offset + k * laneBytes;
            foreach (var hfa in lanes)
            {
                if (hfa.Width == laneBytes && hfa.LaneAt(at) is { } covering)
                {
                    parameter = Lane(hfa, covering, part.Evidence);
                    return true;
                }
            }

            if (slots.TryGetValue(at, out var scalar)
                && scalar.Type switch
                {
                    TypeConstraint.Float { Width: var bits } => bits / 8,
                    TypeConstraint.Integer { Width: var bits } when bits is 32 or 64 => bits / 8,
                    _ => 0
                } == laneBytes)
            {
                parameter = scalar;
                return true;
            }
        }

        // 两个指针宽的栈传形参一次读进来（`ldp x29, x8, [entry, #8]`，g3 PrivacyUIManager.OpenSettingsScreen 的 tryOpenDebugger / closeSettingsScreen）：
        // 第 k 路是入口偏移 off + ptrSize*k 上的那个形参。间接传的值类型形参那一格也正好是指针宽（副本地址，方法体里就是这个形参）。
        if ((part.AccessWidth == 0 || part.AccessWidth == pointerSize)
            && (pair.AccessWidth == 0 || pair.AccessWidth == pointerSize * 2)
            && slots.TryGetValue(offset + k * pointerSize, out var neighbour)
            && (neighbour.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef
                || neighbour.Type is TypeConstraint.Integer { Width: var intBits } && intBits == pointerBits
                || held.TryGetValue(offset + k * pointerSize, out var stored) && stored == pointerSize))
        {
            parameter = neighbour;
            return true;
        }

        // 成对读的另一路正好是栈上两寄存器值类型（9–16B 非 HFA，如 Nullable<Vector3>）的高字（`ldp x27, x8, [entry, #off]`）：
        // 第 1 路返回该形参的 register_lane 1。
        if ((part.AccessWidth == 0 || part.AccessWidth == pointerSize)
            && (pair.AccessWidth == 0 || pair.AccessWidth == pointerSize * 2)
            && highWords.TryGetValue(offset + k * pointerSize, out var highPair))
        {
            parameter = RegisterLanes.LoadLane(highPair, 1, part.Evidence);
            return true;
        }

        return false;
    }

    /// <summary>
    /// 方法体里用的形参节点：签名上的 <c>out T x</c> / <c>ref T x</c> 在体内就是被引用的那个变量（与降层 <c>CreateParameter</c> 同一约定）——
    /// 引用类型是 <c>ref T</c>、值类型是 <c>val T</c>，判不出是不是值类型时照旧当值。<see cref="SemanticMethod.Parameters"/> 留着 byref 只为签名，
    /// 直接替进体内的话写进去的值都被当成往指针里写（Newtonsoft ReadMetadataPropertiesToken 的 <c>id = (nint)…</c>）。
    /// </summary>
    private static SemanticExpression.Parameter BodyParameter(SemanticExpression.Parameter parameter, IInstanceFieldLookup? fields, TypeKey context) =>
        fields is not null && parameter.Type is TypeConstraint.ManagedByRef { Type: { } key } byRef
            ? parameter with
            {
                Type = ManagedArrayType.IsArray(key) || fields.IsValueType(key, context) is false
                    ? new TypeConstraint.ManagedReference(key, byRef.Evidence)
                    : new TypeConstraint.ManagedValue(key, byRef.Evidence)
            }
            : parameter;

    /// <summary>标量形参的值宽：引用、指针、按引用按目标指针字节数，整数 / 浮点按位宽；值类型说不清（0）。</summary>
    private static int ValueBytes(TypeConstraint type, int pointerSize = 8) =>
        type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerSize,
            TypeConstraint.Integer { Width: var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Float { Width: var bits } => bits / 8,
            _ => 0
        };

    private static SemanticExpression Lane(StackHfa hfa, int lane, Evidence.EvidenceSet evidence) =>
        new SemanticExpression.RuntimeIntrinsic(
            "load.compound_part",
            [hfa.Parameter, new SemanticExpression.Constant(lane, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
            new TypeConstraint.Float(hfa.Width * 8, evidence),
            evidence);

    private static bool TryLoadEntryOffset(
        SemanticExpression.RuntimeIntrinsic load,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        TargetAbiDescriptor descriptor,
        out long offset)
    {
        offset = 0;
        var displacement = 0L;
        if (load.Arguments.Length >= 2
            && !SemanticConstants.TryInt64(load.Arguments[1], out displacement))
        {
            return false;
        }

        if (!TryEntryPointerOffset(load.Arguments[0], assignments, descriptor, out offset))
        {
            return false;
        }

        offset += displacement;
        return true;
    }

    private static bool TryEntryPointerOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        TargetAbiDescriptor descriptor,
        out long offset)
    {
        if (FramePointerAddressFolding.TryOffsetFromLostFrame(expression, assignments, out offset))
        {
            return true;
        }

        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            break;
        }

        if (IsEntryStackPointer(current, descriptor))
        {
            offset = 0;
            return true;
        }

        return false;
    }

    private static SemanticMethod DropUnusedLostFrameOpens(SemanticMethod method)
    {
        var uses = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in Uses(statement))
            {
                if (expression is SemanticExpression.Local local)
                {
                    uses.Add(local.Id);
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: var value
                    }
                    && !uses.Contains(local.Id)
                    && FramePointerAddressFolding.IsLostStackAllocation(value))
                {
                    changed = true;
                    continue;
                }

                kept.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    kept.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static IEnumerable<SemanticExpression> Uses(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign)
        {
            return SemanticExpressionWalk.All(assign.Value);
        }

        return SemanticExpressionWalk.All(statement);
    }

    private static bool IsIncomingLoad(string name) =>
        name is "load.unknown" or "load.compound";

    private static bool IsEntryStackPointer(SemanticExpression expression, TargetAbiDescriptor descriptor)
    {
        if (expression is not SemanticExpression.Unknown { Reason: { } reason }
            || !reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        var variable = reason[LiveInPrefix.Length..];
        var hash = variable.IndexOf('#');
        var register = hash >= 0 ? variable[..hash] : variable;
        return descriptor.IsStackPointerRegister(register);
    }

    private static Aapcs64Type Classify(TypeConstraint type, IAbiLayoutClassifier? abi, int pointerSize) =>
        abi is not null ? abi.Classify(type) : FallbackClassify(type, pointerSize);

    /// <summary>
    /// 形参按值传的形状：不是 HFA 的 9–16 字节值类型占两个通用寄存器（<see cref="IAbiLayoutClassifier.ClassifyParameter"/>）。
    /// 按 <see cref="Classify"/> 算成一枚指针时，后面的栈传形参整排错一格（g3 PrivacyUIManager.OpenSettingsScreen 的 DataScreenInfo 两个字符串在 x4:x5，
    /// 入口 sp + 8 上的 tryOpenDebugger 被当成 closeSettingsScreen）。
    /// </summary>
    private static Aapcs64Type ClassifyParameter(TypeConstraint type, IAbiLayoutClassifier? abi, int pointerSize) =>
        abi is not null ? abi.ClassifyParameter(type) : FallbackClassify(type, pointerSize);

    /// <summary>
    /// 没有画像分类器时，只认约束自己就能定寄存器族的类型。值类型 /
    /// HFA 必须走 <see cref="IAbiLayoutClassifier"/>，否则会把本该进
    /// <c>v</c> 寄存器的实参错算进 GPR，把后面的栈槽挤歪。
    /// </summary>
    private static bool CanFallbackClassify(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
            or TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef
            or TypeConstraint.NativePointer => true,
        TypeConstraint.ManagedValue managed => IsSystemNumericPrimitive(managed.Type),
        _ => false
    };

    private static Aapcs64Type FallbackClassify(TypeConstraint type, int pointerSize) => type switch
    {
        TypeConstraint.Float { Width: 32 } => Aapcs64Type.Float32,
        TypeConstraint.Float => Aapcs64Type.Float64,
        TypeConstraint.Integer integer when integer.Width <= 32 => Aapcs64Type.Int32,
        TypeConstraint.Integer => Aapcs64Type.Int64,
        TypeConstraint.Enum { Underlying.Width: <= 32 } => Aapcs64Type.Int32,
        TypeConstraint.Enum => Aapcs64Type.Int64,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Single"
        } => Aapcs64Type.Float32,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Double"
        } => Aapcs64Type.Float64,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Boolean" or "SByte" or "Byte" or "Int16" or "UInt16"
                or "Int32" or "UInt32"
        } => Aapcs64Type.Int32,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Int64" or "UInt64"
        } => Aapcs64Type.Int64,
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "IntPtr" or "UIntPtr"
        } => pointerSize == 4 ? Aapcs64Type.Int32 : Aapcs64Type.Int64,
        _ => Aapcs64Type.PointerFor(pointerSize)
    };

    private static bool IsSystemNumericPrimitive(TypeKey type) =>
        type.Namespace == "System"
        && type.Name is "Boolean" or "SByte" or "Byte" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr"
            or "Single" or "Double" or "Char";
}
