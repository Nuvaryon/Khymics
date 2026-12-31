using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.Fgs;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// What an expression reads and what can happen during evaluation. A normal metadata
/// read may be discarded, but its contents may change without a local assignment.
/// </summary>
[Flags]
internal enum ConditionEffects : byte
{
    Registers = 0,
    Instance = 1,
    External = 2,
    ByRef = 4,
    Observable = 8
}

internal static class ConditionEvaluation
{
    public static bool CanDiscard(SemanticExpression expression) =>
        CanDiscard(Analyze(expression, null));

    public static bool CanDiscard(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions) =>
        CanDiscard(Analyze(expression, definitions));

    public static bool CanDiscard(ConditionEffects effects) =>
        (effects & (ConditionEffects.ByRef | ConditionEffects.Observable)) == 0;

    public static bool CanRemember(SemanticExpression expression) => CanRemember(Analyze(expression));

    public static bool CanRemember(ConditionEffects effects) =>
        (effects & (ConditionEffects.External | ConditionEffects.Observable)) == 0;

    public static ConditionEffects Analyze(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        if (expression is SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local)
            return Leaf(expression);

        var result = ConditionEffects.Registers;
        foreach (var node in SemanticExpressionWalk.Evaluated(expression))
        {
            var effect = Node(node, definitions);
            if (effect == ConditionEffects.Observable) return effect;
            result |= effect;
        }

        return result;
    }

    private static ConditionEffects Leaf(SemanticExpression expression) =>
        ByRefParameterAccessFolding.IsByRefExpression(expression) ? ConditionEffects.ByRef : ConditionEffects.Registers;

    internal static bool IsRegisterOperator(SemanticExpression.Unary unary) =>
        !SemanticAliasing.IsMutatingUnary(unary) && !SemanticAliasing.IsAddressTakenUnary(unary)
        && unary.Operator is not ("unbox_any" or "box" or "deref" or "*" or "checked_cast")
        && (!EvaluationEffects.IsObservable(unary)
            || unary.Operator == "cast"
                && unary.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                && unary.Operand.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum);

    private static ConditionEffects Node(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions) => expression switch
    {
        SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => Leaf(expression),
        SemanticExpression.Binary { Operator: "/" or "%" or "div" or "rem", Type: TypeConstraint.Float } =>
            ConditionEffects.Registers,
        SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv"
            or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } => ConditionEffects.Observable,
        SemanticExpression.Binary => ConditionEffects.Registers,
        SemanticExpression.Unary unary when IsRegisterOperator(unary) => ConditionEffects.Registers,
        SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 or 0 } thisParam }
            when !ByRefParameterAccessFolding.IsByRefExpression(thisParam) =>
            ConditionEffects.Instance,
        SemanticExpression.Field { IsStatic: false, Receiver.Type: TypeConstraint.ManagedValue } =>
            ConditionEffects.External,
        SemanticExpression.Call
        {
            InlinedAccessor: InlinedAccessorKind.Getter,
            Arguments.IsEmpty: true,
            Receiver: { Type: TypeConstraint.ManagedValue }
        } => ConditionEffects.External,
        SemanticExpression.NewObject created when KnownPureCalls.IsPureConstructor(created)
            || (created.CollectionItems.IsDefaultOrEmpty
                && (created.Type is TypeConstraint.Enum
                    || created.ObjectType is { Namespace: "System", Name: "Nullable`1" or "Nullable" }
                    || (created.Type is TypeConstraint.ManagedValue
                        && created.Members.IsDefaultOrEmpty
                        && created.ParameterTypes.IsDefaultOrEmpty))) =>
            ConditionEffects.Registers,
        SemanticExpression.RuntimeIntrinsic intrinsic when Plain(intrinsic) => Intrinsic(intrinsic, definitions),
        _ => ConditionEffects.Observable
    };

    private static bool Plain(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        FgsProtocolLifter.IsPlain(intrinsic) && !intrinsic.MarksReference
        && !FrameByteIntervals.IsVolatileOrAcquireLoad(intrinsic);

    private static bool NonNullMetadataDescriptor(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        ((intrinsic.Kind == SemanticIntrinsicKind.MetadataType
                || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal))
            && JointSolver.BoxingFacts.HasPureSlotOperands(intrinsic, expectedBytes: 8, allowRegisterPage: true))
        || (intrinsic.Name == "runtime.methodinfo" && intrinsic.Arguments.IsEmpty);

    private static ConditionEffects Intrinsic(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (NonNullMetadataDescriptor(intrinsic) || intrinsic.Name is "compare" or "compare.f" or "arm64.mrs"
            || intrinsic.Name.StartsWith("arm64.mrs.", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("arm64.condition.", StringComparison.Ordinal))
            return ConditionEffects.External;

        // A class or MethodInfo descriptor is a non-null runtime object. Do not extend that
        // guarantee to the result of another load, a slot address or an index.
        if (intrinsic is { Kind: SemanticIntrinsicKind.LoadUnknown,
                Arguments: [SemanticExpression.RuntimeIntrinsic descriptor, var displacement] }
            && NonNullMetadataDescriptor(descriptor)
            && SemanticConstants.TryInt64(displacement, out var offset) && offset >= 0)
            return ConditionEffects.External;

        // 当前函数已分配栈帧区间 [spAlloc, 0) 内的纯标量/复合读属于已映射栈内存，绝不会产生空指针故障或外部可观测副作用。
        if (definitions is not null
            && intrinsic.Name is "load.unknown" or "load.compound"
            && IsInAllocatedStackFrame(intrinsic, definitions))
            return ConditionEffects.External;

        return ConditionEffects.Observable;
    }

    private static bool IsInAllocatedStackFrame(
        SemanticExpression.RuntimeIntrinsic load,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        SemanticExpression address;
        long displacement = 0;
        if (load.Arguments is [var singleAddr])
        {
            address = singleAddr;
        }
        else if (load.Arguments is [var baseAddr, var dispExpr]
            && SemanticConstants.TryInt64(dispExpr, out displacement))
        {
            address = baseAddr;
        }
        else
        {
            return false;
        }

        if (!FrameAddresses.TryFlatten(address, definitions, null, chaseLoads: false, out var root, out var baseOffset)
            || root is not SemanticExpression.Local spLocal
            || !definitions.TryGetValue(spLocal.Id, out var spDef)
            || !FramePointerAddressFolding.TryLostStackPointer(spDef, out var spAlloc)
            || spAlloc >= 0
            || spAlloc < -65536)
        {
            return false;
        }

        var width = load.AccessWidth > 0 ? load.AccessWidth : (load.Name == "load.compound" ? 16 : 8);
        var relativeToEntrySp = spAlloc + baseOffset + displacement;
        return relativeToEntrySp >= spAlloc && relativeToEntrySp + width <= 0;
    }
}
