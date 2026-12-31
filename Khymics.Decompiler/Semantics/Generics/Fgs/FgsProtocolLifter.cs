using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics.Fgs;

public readonly record struct FgsProtocolLifterResult(SemanticMethod Method, int Folded);

/// <summary>
/// 前置封闭完全共享泛型（FGS）协议层（Track A）：
/// 在 <see cref="ValueBoxFolding"/> 剥壳和帧恢复打散栈地址之前，基于画像驱动的 <c>Il2CppClass</c> 布局偏移
/// （<c>byval_arg.valuetype</c> 字位移、<c>stack_slot_size</c> 位移，支持 Unity 2021.1–6000.6 全版本），
/// 从帧槽事实还原共享参数的数据指针。分支复制在类型化槽与控制流证据齐备后统一处理。
/// </summary>
public static class FgsProtocolLifter
{
    public static FgsProtocolLifterResult Apply(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IAbiLayoutClassifier? abi = null,
        IReadOnlyDictionary<long, SemanticExpression.Parameter>? stackParameters = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!FullySharedGenericAbi.IsFullySharedGeneric(method)
            || layout?.ClassValueTypeWordDisplacement is not { } valueTypeWordOffset
            || valueTypeWordOffset <= 0)
        {
            return new FgsProtocolLifterResult(method, 0);
        }

        var pointerSize = (int)(layout.PointerSize ?? abi?.PointerSize ?? TargetAbiDescriptor.For(method.Abi).PointerSize);
        var (forwarded, spills) = ForwardSpilledMethodInfo(method, pointerSize);
        var result = Lift(forwarded, layout, pointerSize, stackParameters, typedContext: true);
        return result with { Folded = result.Folded + spills };
    }

    internal static FgsProtocolLifterResult Lift(SemanticMethod method, IStaticFieldLookup? layout, int pointerSize,
        IReadOnlyDictionary<long, SemanticExpression.Parameter>? stackParameters, bool typedContext = false)
    {
        if (layout?.ClassValueTypeWordDisplacement is not > 0)
            return new(method, 0);
        var offset = layout.ClassValueTypeWordDisplacement.Value;
        var (selected, selects) = FoldSpilledParameterSelects(method, offset, pointerSize, stackParameters,
            layout.ClassStackSlotSizeDisplacement, typedContext);
        return new(selected, selects);
    }

    /// <summary>
    /// 转发在 FGS 动态 alloca 栈帧中被单次溢出保存的不可变 <c>runtime.methodinfo()</c>（例如 <c>[fp - 24]</c>），
    /// 让正常出口与 <c>catch`/`finally</c> 中的 <c>MethodInfo-&gt;rgctx_data</c> 读取和 <c>il2cpp.constrained_call</c>
    /// 均能立即穿透回 <c>runtime.methodinfo()</c> 供 <see cref="RgctxTypeFolding"/> 与 <see cref="MethodInfoCallFolding"/> 折叠。
    /// </summary>
    public static (SemanticMethod Method, int Folded) ForwardSpilledMethodInfo(SemanticMethod method, int pointerSize = 8)
    {
        var incoming = JointSolver.FrameSpillForwarding.ForwardIncoming(method, pointerSize, includeReceiver: false);
        if (incoming.Folded > 0)
        {
            method = incoming.Method;
        }

        var isolated = ForwardIsolatedMethodInfoSpill(method, pointerSize);
        return isolated.Folded == 0
            ? incoming
            : (isolated.Method, incoming.Folded + isolated.Folded);
    }

    private static (SemanticMethod Method, int Folded) ForwardIsolatedMethodInfoSpill(
        SemanticMethod method,
        int pointerSize)
    {
        if (pointerSize != 8)
        {
            return (method, 0);
        }

        SemanticBlock? entry = null;
        foreach (var b in method.Blocks)
        {
            if (b.Id == method.EntryBlockId)
            {
                entry = b;
                break;
            }
        }

        if (entry is null
            || !entry.Statements.Any(s => s is SemanticStatement.StoreIntrinsic)
            || !entry.Statements.SelectMany(SemanticExpressionWalk.All)
                .Any(e => e is SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo", Arguments.IsDefaultOrEmpty: true }))
        {
            return (method, 0);
        }

        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            return (method, 0);
        }

        var reachable = cfg.ReachableFrom(method.EntryBlockId);
        var defs = SemanticDefinitions.Collect(method);
        var expanded = new Dictionary<int, Analyst.AddressForm>();

        Analyst.AddressForm FormOf(SemanticExpression expr) =>
            Analyst.AddressForm.Of(expr, defs, expanded, pointerSize);

        bool TryFrameOffset(SemanticExpression baseExpr, SemanticExpression? dispExpr, out long offset)
        {
            offset = 0;
            var form = FormOf(baseExpr);
            if (!form.IsFrame)
            {
                return false;
            }

            long disp = 0;
            if (dispExpr is not null && !SemanticConstants.TryInt64(dispExpr, out disp))
            {
                return false;
            }

            offset = form.Constant + disp;
            return true;
        }

        bool IsMethodInfoValue(SemanticExpression expr, out SemanticExpression.RuntimeIntrinsic mi)
        {
            mi = default!;
            var peeled = SemanticDefinitions.Deref(expr, defs);
            while (peeled is SemanticExpression.Unary { Operator: "cast" or "bit_cast" or "copy", Operand: var inner })
            {
                peeled = SemanticDefinitions.Deref(inner, defs);
            }

            if (peeled is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "runtime.methodinfo",
                    Arguments.IsDefaultOrEmpty: true,
                    MarksReference: false,
                    AccessWidth: 0
                } info
                && IsPlain(info))
            {
                mi = info;
                return true;
            }

            return false;
        }

        int entryStoreIdx = -1;
        long miOffset = 0;
        SemanticExpression.RuntimeIntrinsic? methodInfoNode = null;

        for (var i = 0; i < entry.Statements.Length; i++)
        {
            if (entry.Statements[i] is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } st)
            {
                continue;
            }

            var count = st.KnownAddressStart ?? (st.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(st));
            var width = FrameByteIntervals.ConservativeStoreWidth(st, pointerSize: pointerSize);
            if (count <= 0 || count >= st.Arguments.Length || st.ZeroFrom != 0 || width != count * pointerSize || count > 2)
            {
                continue;
            }

            var dispArg = st.Arguments.Length > count + 1 ? st.Arguments[count + 1] : null;
            if (st.Arguments.Length > count + 2 || !TryFrameOffset(st.Arguments[count], dispArg, out var baseOff))
            {
                continue;
            }

            for (var lane = 0; lane < count; lane++)
            {
                if (IsMethodInfoValue(st.Arguments[lane], out var foundMi))
                {
                    if (methodInfoNode is not null)
                    {
                        return (method, 0);
                    }

                    entryStoreIdx = i;
                    miOffset = baseOff + lane * pointerSize;
                    methodInfoNode = foundMi;
                }
            }
        }

        if (methodInfoNode is null)
        {
            return (method, 0);
        }

        // Optional C++ FinallyGuard capture slot in entry block: `store.unknown(fp + miOffset, fp, capOffset)`.
        int capStoreIdx = -1;
        long? capOffset = null;
        for (var i = entryStoreIdx + 1; i < entry.Statements.Length; i++)
        {
            if (entry.Statements[i] is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } st)
            {
                continue;
            }

            var count = st.KnownAddressStart ?? (st.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(st));
            var width = FrameByteIntervals.ConservativeStoreWidth(st, pointerSize: pointerSize);
            if (count <= 0 || count >= st.Arguments.Length || st.ZeroFrom != 0 || width != count * pointerSize || count > 2)
            {
                continue;
            }

            var dispArg = st.Arguments.Length > count + 1 ? st.Arguments[count + 1] : null;
            if (st.Arguments.Length > count + 2 || !TryFrameOffset(st.Arguments[count], dispArg, out var baseOff))
            {
                continue;
            }

            for (var lane = 0; lane < count; lane++)
            {
                if (FormOf(st.Arguments[lane]) is { IsFrame: true, Constant: var ptrOff } && ptrOff == miOffset)
                {
                    if (capOffset is not null)
                    {
                        capOffset = null;
                        capStoreIdx = -1;
                        goto DoneCapScan;
                    }

                    capStoreIdx = i;
                    capOffset = baseOff + lane * pointerSize;
                }
            }
        }
    DoneCapScan:

        static bool Overlaps(long aStart, long aEnd, long bStart, long bEnd) =>
            aStart < bEnd && bStart < aEnd;

        bool MayTouchFrame(SemanticExpression expr) =>
            FormOf(expr).Terms.ContainsKey(Analyst.AddressForm.FrameAtom);

        // Verify `[miOffset, miOffset + 8)` (and optional `capOffset`) is never overwritten or passed by address to any call.
        foreach (var blk in method.Blocks)
        {
            if (!reachable.Contains(blk.Id))
            {
                continue;
            }

            for (var i = 0; i < blk.Statements.Length; i++)
            {
                var stmt = blk.Statements[i];
                if (stmt is SemanticStatement.StoreIntrinsic st)
                {
                    var count = st.KnownAddressStart ?? (st.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(st));
                    var width = FrameByteIntervals.ConservativeStoreWidth(st, pointerSize: pointerSize);
                    for (var lane = 0; lane < Math.Min(count, st.Arguments.Length); lane++)
                    {
                        if (FormOf(st.Arguments[lane]) is { IsFrame: true, Constant: var storedOff })
                        {
                            if (Overlaps(storedOff, storedOff + 1, miOffset, miOffset + pointerSize)
                                && !(blk.Id == entry.Id && i == capStoreIdx && capOffset is not null && storedOff == miOffset))
                            {
                                return (method, 0);
                            }

                            if (capOffset is { } co && Overlaps(storedOff, storedOff + 1, co, co + pointerSize))
                            {
                                capOffset = null;
                                capStoreIdx = -1;
                            }
                        }
                    }

                    var addrArgs = count >= 0 && count < st.Arguments.Length ? st.Arguments[count..] : st.Arguments;
                    if (!addrArgs.Any(MayTouchFrame))
                    {
                        continue;
                    }

                    if (addrArgs.Length is 1 or 2
                        && TryFrameOffset(addrArgs[0], addrArgs.Length == 2 ? addrArgs[1] : null, out var writeStart))
                    {
                        var writeEnd = writeStart + width;
                        if (Overlaps(writeStart, writeEnd, miOffset, miOffset + pointerSize)
                            && !(blk.Id == entry.Id && i == entryStoreIdx))
                        {
                            return (method, 0);
                        }

                        if (capOffset is { } co
                            && Overlaps(writeStart, writeEnd, co, co + pointerSize)
                            && !(blk.Id == entry.Id && i == capStoreIdx))
                        {
                            capOffset = null;
                            capStoreIdx = -1;
                        }

                        continue;
                    }

                    if (addrArgs.Length >= 1 && JointSolver.FrameSlotFacts.IsDynamicStackAllocation(addrArgs[0], defs))
                    {
                        continue;
                    }

                    return (method, 0);
                }

                foreach (var node in SemanticExpressionWalk.Evaluated(stmt))
                {
                    if (JointSolver.FrameSlotFacts.TryRawBlockTransfer(node, out var dst, out _, out var len, out _))
                    {
                        if (!MayTouchFrame(dst) || JointSolver.FrameSlotFacts.IsDynamicStackAllocation(dst, defs))
                        {
                            continue;
                        }

                        if (FormOf(dst) is { IsFrame: true, Constant: var dstOff }
                            && SemanticConstants.TryInt64(len, out var copyLen) && copyLen >= 0)
                        {
                            if (Overlaps(dstOff, dstOff + copyLen, miOffset, miOffset + pointerSize))
                            {
                                return (method, 0);
                            }

                            if (capOffset is { } co && Overlaps(dstOff, dstOff + copyLen, co, co + pointerSize))
                            {
                                capOffset = null;
                                capStoreIdx = -1;
                            }

                            continue;
                        }

                        return (method, 0);
                    }

                    var callArgs = node switch
                    {
                        SemanticExpression.Call call => call.StructureReturn is { } sret ? call.Arguments.Add(sret) : call.Arguments,
                        SemanticExpression.NewObject nw => nw.Arguments,
                        SemanticExpression.RuntimeIntrinsic intr when intr.Operation is not null
                            || intr.StructureReturn is not null
                            || intr.Name.StartsWith("call.", StringComparison.Ordinal) =>
                            intr.StructureReturn is { } isret ? intr.Arguments.Add(isret) : intr.Arguments,
                        _ => default
                    };
                    if (callArgs.IsDefaultOrEmpty)
                    {
                        continue;
                    }

                    foreach (var arg in callArgs)
                    {
                        if (FormOf(arg) is { IsFrame: true, Constant: var argOff })
                        {
                            if (Overlaps(argOff, argOff + 1, miOffset, miOffset + pointerSize))
                            {
                                return (method, 0);
                            }

                            if (capOffset is { } co && Overlaps(argOff, argOff + 1, co, co + pointerSize))
                            {
                                capOffset = null;
                                capStoreIdx = -1;
                            }
                        }
                    }
                }
            }
        }

        // Collect locals holding `&methodInfo` loaded from `capOffset` (`ptrLocal = load.unknown(fp, capOffset)`).
        var miAddressLocals = new HashSet<int>();
        if (capOffset is { } validCap)
        {
            foreach (var (locId, defExpr) in defs)
            {
                if (defExpr is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments.Length: 1 or 2,
                        AccessWidth: 0 or 8,
                        FloatRegisters.IsDefaultOrEmpty: true
                    } capLoad
                    && IsPlain(capLoad)
                    && !FrameByteIntervals.IsVolatileOrAcquireLoad(capLoad)
                    && TryFrameOffset(capLoad.Arguments[0], capLoad.Arguments.Length == 2 ? capLoad.Arguments[1] : null, out var lo)
                    && lo == validCap)
                {
                    miAddressLocals.Add(locId);
                }
            }
        }

        bool IsDirectOrCapturedMethodInfoRead(SemanticExpression expr, int blockId, int stmtIdx)
        {
            if (expr is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments.Length: 1 or 2,
                    AccessWidth: 0 or 8,
                    FloatRegisters.IsDefaultOrEmpty: true
                } load
                || !IsPlain(load)
                || FrameByteIntervals.IsVolatileOrAcquireLoad(load))
            {
                return false;
            }

            if (TryFrameOffset(load.Arguments[0], load.Arguments.Length == 2 ? load.Arguments[1] : null, out var readOff)
                && readOff == miOffset)
            {
                return blockId != entry.Id || stmtIdx > entryStoreIdx;
            }

            if (miAddressLocals.Count > 0
                && load.Arguments[0] is SemanticExpression.Local ptrLoc
                && miAddressLocals.Contains(ptrLoc.Id)
                && (load.Arguments.Length == 1 || (SemanticConstants.TryInt64(load.Arguments[1], out var d) && d == 0)))
            {
                return blockId != entry.Id || stmtIdx > capStoreIdx;
            }

            return false;
        }

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var blk in method.Blocks)
        {
            if (!reachable.Contains(blk.Id))
            {
                continue;
            }

            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                var orig = blk.Statements[i];
                var currentIdx = i;
                var currentBlkId = blk.Id;
                var nextStmt = SemanticExpressionRewrite.StatementReads(orig, node =>
                {
                    if (IsDirectOrCapturedMethodInfoRead(node, currentBlkId, currentIdx))
                    {
                        folded++;
                        return methodInfoNode! with { Evidence = node.Evidence };
                    }

                    return node;
                });

                if (!ReferenceEquals(nextStmt, orig) && builder is null)
                {
                    builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
                    for (var k = 0; k < i; k++)
                    {
                        builder.Add(blk.Statements[k]);
                    }
                }

                builder?.Add(nextStmt);
            }

            if (builder is not null)
            {
                rewritten[blk.Id] = blk with { Statements = builder.MoveToImmutable() };
            }
        }

        if (folded == 0)
        {
            return (method, 0);
        }

        var candidate = JointSolver.IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewritten);
        var guarded = SemanticDefUse.Guard(method, candidate, nameof(ForwardIsolatedMethodInfoSpill));
        return ReferenceEquals(guarded, method) ? (method, 0) : (guarded, folded);
    }

    /// <summary>
    /// 判定条件表达式是否为画像驱动的 <c>il2cpp_codegen_class_is_value_type(T)</c> 检测：
    /// <c>(int32)load(typeof(T), valueTypeWordOffset) &lt; 0</c> / <c>&gt;= 0</c> 或
    /// <c>(load(typeof(T), valueTypeWordOffset) &amp; 0x80000000) != 0</c> / <c>== 0</c>。
    /// </summary>
    internal static bool IsValueTypeTestCondition(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long valueTypeWordOffset,
        out bool positive) =>
        TryValueTypeTest(condition, definitions, valueTypeWordOffset, out positive, out _);

    internal static bool TryValueTypeTest(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long valueTypeWordOffset,
        out bool positive,
        out SemanticExpression.RuntimeIntrinsic token, bool typedContext = false)
    {
        token = default!;
        positive = false;
        if (valueTypeWordOffset <= 0) return false;
        var peeled = SemanticDefinitions.Deref(condition, definitions);
        if (peeled is SemanticExpression.Binary { Operator: "!=" or "==" } bit
            && SemanticConstants.TryInt64(bit.Right, out var zeroBit)
            && zeroBit == 0
            && SemanticDefinitions.Deref(bit.Left, definitions) is SemanticExpression.Binary { Operator: "&" or "and" } masked
            && (SemanticConstants.TryInt64(masked.Right, out var mask) ? masked.Left
                : SemanticConstants.TryInt64(masked.Left, out mask) ? masked.Right : null) is { } tested
            && mask is 0x8000_0000L or int.MinValue
            && IsValueTypeWordLoad(tested, definitions, valueTypeWordOffset, typedContext, out token))
        {
            positive = bit.Operator == "!=";
            return true;
        }

        if (peeled is SemanticExpression.Binary { Operator: "<" or ">=" } compare
            && SemanticConstants.TryInt64(compare.Right, out var zero)
            && zero == 0
            && (compare.Left.Type is TypeConstraint.Integer { Width: 32, Signedness: not Signedness.Unsigned }
                || typedContext && compare.Left.Type is TypeConstraint.Unknown
                    or TypeConstraint.Integer { Width: 32 or 64, Signedness: not Signedness.Unsigned })
            && IsValueTypeWordLoad(compare.Left, definitions, valueTypeWordOffset, typedContext, out token)
            && SemanticDefinitions.Deref(compare.Left, definitions).Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned })
        {
            positive = compare.Operator == "<";
            return true;
        }

        return false;
    }

    private static bool IsValueTypeWordLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long valueTypeWordOffset,
        bool typedContext, out SemanticExpression.RuntimeIntrinsic token)
    {
        token = default!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        var sawSigned32Cast = false;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "truncate" or "int_convert" or "copy",
                Type: TypeConstraint.Integer { Width: 32, Signedness: not Signedness.Unsigned }
            } cast)
        {
            sawSigned32Cast = true;
            current = SemanticDefinitions.Deref(cast.Operand, definitions);
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown", Arguments: [var address, var delta],
                AccessWidth: 0 or 4, FloatRegisters.IsDefaultOrEmpty: true,
                Operation: null, StructureReturn: null
            } load
            || !IsPlain(load)
            || (load.Type is not TypeConstraint.Integer { Width: 32 }
                && !(typedContext && (load.Type is TypeConstraint.Unknown
                    or TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unsigned }
                    || sawSigned32Cast && load.Type is TypeConstraint.ManagedReference)))
            || FrameByteIntervals.IsVolatileOrAcquireLoad(load)
            || !SemanticConstants.TryInt64(delta, out var offset) || offset != valueTypeWordOffset
            || TryTypeToken(address, definitions) is not { } type
            || load.Type is TypeConstraint.Unknown && type.Type is not (TypeConstraint.ManagedValue or TypeConstraint.ManagedReference { Type: not null })) return false;
        token = type;
        return true;
    }

    internal static bool IsPlain(SemanticExpression.RuntimeIntrinsic node) =>
        node is { IsSlotAddress: false, Operation: null, Access: null, StructureReturn: null,
            FloatRegisters.IsDefaultOrEmpty: true, CallsResolvedMethod: false, IsTailCall: false,
            UsageMethod: null, UsageField: null, DirectCallSite: null }
        && (node.UsageType is null || FactDbVirtualDispatchResolver.TryParseTypeUsageName(node.Name, out _, out _));

    internal static SemanticExpression.RuntimeIntrinsic? TryTypeToken(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.RuntimeIntrinsic token
            || JointSolver.BoxingFacts.TypeOf(token) is not { } identity) return null;
        // Local protocol facts describe the referenced class. A runtime System.Type
        // expression or untyped machine class word can carry the actual instantiation only in its usage.
        return token.Type switch
        {
            TypeConstraint.ManagedReference r when r.Type != identity => token with { Type = r with { Type = identity } },
            TypeConstraint.ManagedValue v when v.Type != identity => token with { Type = v with { Type = identity } },
            TypeConstraint.ManagedReference or TypeConstraint.ManagedValue => token,
            _ => token with { Type = new TypeConstraint.ManagedReference(identity, token.Evidence) }
        };
    }

    internal static SemanticExpression.RuntimeIntrinsic? SizeToken(SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions, long sizeOffset)
    {
        HashSet<int>? seen = null;
        while (true)
        {
            switch (expression)
            {
                case SemanticExpression.Local local when (seen ??= []).Add(local.Id)
                    && definitions.TryGetValue(local.Id, out var value):
                    expression = value;
                    continue;
                case SemanticExpression.Unary { Operator: "copy" or "cast" or "truncate" or "zero_extend" or "zext" or "sign_extend" or "sext" or "int_convert" or "uint_convert",
                        Type: TypeConstraint.Unknown or TypeConstraint.Integer { Width: >= 32 } } widening:
                    expression = widening.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "sizeof", Arguments: [var type] } size when IsPlain(size):
                    return TryTypeToken(type, definitions);
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var klass, var at],
                        AccessWidth: 0 or 4, Type: TypeConstraint.Unknown or TypeConstraint.Integer { Width: 32 or 64 } } load
                    when IsPlain(load) && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                        && sizeOffset > 0 && SemanticConstants.TryInt64(at, out var offset) && offset == sizeOffset:
                    return TryTypeToken(klass, definitions);
                default:
                    return null;
            }
        }
    }

    private readonly record struct ParameterSelection(SemanticExpression.Parameter Parameter,
        SemanticExpression.RuntimeIntrinsic Token, long Offset);

    private static (SemanticMethod Method, int Folded) FoldSpilledParameterSelects(
        SemanticMethod method, long valueTypeWordOffset, int pointerSize,
        IReadOnlyDictionary<long, SemanticExpression.Parameter>? stackParameters, long? sizeOffset, bool typedContext)
    {
        var hasSelection = false;
        var protectedReceivers = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        // Keep the ordinary value rewrite out of receivers. Walk each subtree once,
        // even when multiple calls are nested inside each other's receiver.
        var pending = new Stack<(SemanticExpression Node, bool InReceiver)>();
        foreach (var root in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.Roots))
        {
            pending.Push((root, false));
            while (pending.TryPop(out var item))
            {
                if (item.Node is SemanticExpression.Lambda) continue;
                if (item.Node is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" })
                {
                    hasSelection = true;
                    if (item.InReceiver) protectedReceivers.Add(item.Node);
                }
                foreach (var child in SemanticExpressionWalk.Children(item.Node))
                    pending.Push((child, item.InReceiver || item.Node is SemanticExpression.Call call
                        && ReferenceEquals(call.Receiver, child)));
            }
        }
        if (!hasSelection) return (method, 0);

        var facts = new JointSolver.FrameSlotFacts(method, pointerSize, sizeOffset);
        var consumed = new HashSet<long>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;

        ParameterSelection? Selection(SemanticExpression value)
        {
            var defs = facts.Definitions;
            if (value is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect",
                    Arguments: [var condition, var yes, var no] } select
                || !IsPlain(select)
                || !TryValueTypeTest(condition, defs, valueTypeWordOffset, out var positive, out var token, typedContext)
                || SemanticDefinitions.Deref(positive ? yes : no, defs) is not SemanticExpression.Parameter param
                || !MatchesParameter(token, param)
                || facts.Form(positive ? no : yes) is not { IsFrame: true } location
                || SemanticExpressionWalk.Evaluated(select).Any(n => n is SemanticExpression.Call
                    or SemanticExpression.Field or SemanticExpression.ArrayElement || EvaluationEffects.IsObservable(n)))
                return null;
            return new(param, token, location.Constant);
        }

        bool Available(ParameterSelection selection, int block, int index)
        {
            var (param, token, offset) = selection;
            if (!facts.StableParameter(param.Index)) return false;
            if (!facts.TryWord(offset, block, index, out var word))
                return stackParameters is not null && facts.Unwritten(offset)
                    && stackParameters.TryGetValue(offset, out var incoming) && incoming.Index == param.Index
                    && MatchesParameter(token, incoming);
            if (SemanticDefinitions.Deref(word.Value, facts.Definitions) is not SemanticExpression.Parameter saved
                || saved.Index != param.Index || !MatchesParameter(token, saved)) return false;
            consumed.Add(offset);
            return true;
        }

        // A constrained receiver reads a reference from the spill on the reference-type
        // path. On the value-type path the callee can mutate the parameter, not the spill.
        // Check that assumption jointly for all uses, keeping every other operand visible.
        var receivers = new List<(ParameterSelection Selection, int Block, int Index)>();
        foreach (var block in method.Blocks.Where(b => protectedReceivers.Count > 0 && facts.Reachable(b.Id)))
        {
            var statements = block.Statements.ToBuilder();
            var before = receivers.Count;
            for (var i = 0; i < statements.Count; ++i)
                statements[i] = SemanticExpressionRewrite.StatementReads(statements[i], node =>
                {
                    if (node is not SemanticExpression.Call { Dispatch: CallDispatch.Virtual, Method: not null,
                            ConstrainedType: { } key, Receiver: { } receiver, ReceiverRead: not false } call
                        || !FactDbSemanticAdapters.IsBareTypeParameter(key)
                        || StackArgumentBinding.HasPendingStackArguments(call)) return node;
                    if (receiver is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var source],
                            AccessWidth: 0, Type: TypeConstraint.ManagedValue value } load
                        && value.Type == key && IsPlain(load)) receiver = source;
                    if (Selection(receiver) is not { } selection
                        || ManagedArrayType.KeyOf(selection.Parameter.Type) != key
                        || facts.AddressSaved(selection.Offset)) return node;
                    receivers.Add((selection, block.Id, i));
                    return call with { Receiver = selection.Parameter };
                });
            if (before != receivers.Count) rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
        }
        if (receivers.Count > 0)
        {
            var candidate = SemanticReachability.KeepReachable(method, rewritten);
            facts = new JointSolver.FrameSlotFacts(candidate, pointerSize, sizeOffset);
            if (receivers.Any(use => !Available(use.Selection, use.Block, use.Index))) return (method, 0);
            method = candidate;
            folded = receivers.Count;
            rewritten.Clear();
        }

        foreach (var block in method.Blocks.Where(b => facts.Reachable(b.Id)))
        {
            var statements = block.Statements.ToBuilder();
            var before = folded;
            for (var i = 0; i < statements.Count; ++i)
                statements[i] = SemanticExpressionRewrite.StatementReads(statements[i], node =>
                {
                    if (protectedReceivers.Contains(node) || Selection(node) is not { } selection
                        || !Available(selection, block.Id, i)) return node;
                    folded++;
                    return selection.Parameter;
                });
            if (before != folded) rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
        }
        if (folded == 0) return (method, 0);
        var updated = SemanticReachability.KeepReachable(method, rewritten);
        if (consumed.Count == 0) return (updated, folded);

        var remaining = new JointSolver.FrameSlotFacts(updated, pointerSize, sizeOffset);
        var dead = remaining.Words.Where(w => consumed.Contains(w.Offset)
                && w.Value is SemanticExpression.Parameter or SemanticExpression.Local
                && remaining.Unobserved(updated, w))
            .Select(w => (w.Block, w.Index)).ToHashSet();
        if (dead.Count == 0) return (updated, folded);
        return (SemanticReachability.WithBlocks(updated, updated.Blocks.Select(b =>
            b with { Statements = [.. b.Statements.Where((_, index) => !dead.Contains((b.Id, index)))] })), folded);
    }

    private static bool MatchesParameter(SemanticExpression.RuntimeIntrinsic token, SemanticExpression.Parameter parameter) =>
        ManagedArrayType.KeyOf(parameter.Type) is { } expected
        && JointSolver.BoxingFacts.TypeOf(token) is { } identity
        && JointSolver.SharedStorageFacts.Same(identity, expected, null);

}
