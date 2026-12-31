using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static class RuntimeOperandFacts
{
    internal static bool TryBufferedUnbox(SemanticExpression.RuntimeIntrinsic call,
        out SemanticExpression obj, out SemanticExpression type, out SemanticExpression.Local scratch,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        obj = type = scratch = default!;
        if (call.Operation == RuntimeOperation.BoxUnbox)
        {
            if (call.Arguments.Length < 3
                || call.StructureReturn is not null
                || call.Arguments[2] is not SemanticExpression.Local boundStorage
                || (definitions is not null
                    ? SemanticDefinitions.Deref(call.Arguments[0], definitions)
                    : call.Arguments[0]) is SemanticExpression.Unknown)
            {
                return false;
            }

            for (var i = 3; i < call.Arguments.Length; i++)
            {
                if (EvaluationEffects.AnyObservable(call.Arguments[i]))
                {
                    return false;
                }
            }

            obj = call.Arguments[0];
            type = call.Arguments[1];
            scratch = boundStorage;
            return true;
        }

        if (call.Name != "call.unknown" || call.Operation is not null
            || call.Arguments.Length < 3 || call.StructureReturn is not null || call.CallsResolvedMethod
            || call.UsageMethod is not null || call.UsageField is not null || call.UsageType is not null || call.IsSlotAddress
            || call.MarksReference || call.AccessWidth != 0 || call.Access is not null
            || (definitions is not null
                ? SemanticDefinitions.Deref(call.Arguments[0], definitions)
                : call.Arguments[0]) is SemanticExpression.Unknown
            || call.Arguments[2] is not SemanticExpression.Local storage)
            return false;
        if (call.ArgumentRegisters.IsDefaultOrEmpty
            || call.ArgumentRegisters.Length != call.Arguments.Length
            || call.ArgumentRegisters is not ["x0", "x1", "x2", ..])
            return false;
        if (call.Arguments.Length > 3)
        {
            if (definitions is null) return false;
            for (var i = 3; i < call.Arguments.Length; i++)
                if (!IsPadding(call.Arguments[i], definitions)) return false;
        }
        if (!call.FloatRegisters.IsDefaultOrEmpty)
        {
            if (definitions is null) return false;
            foreach (var value in call.FloatRegisters)
                if (!IsPadding(value, definitions)) return false;
        }
        obj = call.Arguments[0];
        type = call.Arguments[1];
        scratch = storage;
        return true;
    }

    internal static bool TryTypeTest(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression source,
        out SemanticExpression target,
        bool ignoreLiveFloatRegisters = false)
    {
        source = target = default!;
        if (call.Operation is not (null or RuntimeOperation.IsInst or RuntimeOperation.CastClass
                or RuntimeOperation.IsAssignableFrom)
            || call.Arguments.Length < 2 || call.StructureReturn is not null || call.CallsResolvedMethod
            || call.UsageMethod is not null || call.UsageField is not null || call.UsageType is not null || call.IsSlotAddress
            || call.MarksReference || call.AccessWidth != 0 || call.Access is not null)
            return false;

        // Lowering can omit undefined registers. The first two surviving
        // arguments then need not hold the two operands of the helper.
        if (!call.ArgumentRegisters.IsDefaultOrEmpty
            && (call.ArgumentRegisters.Length != call.Arguments.Length
                || call.ArgumentRegisters is not ["x0", "x1", ..])) return false;

        // ABI padding can follow the operands. It cannot fill a hole in them.
        // 已绑定为 IsInst / CastClass / IsAssignableFrom 的 helper（或控制流已独立证明其失败分支必抛
        // InvalidCastException / ArrayTypeMismatchException 的类型测试调用）在 libil2cpp 中签名固定为双指针 GPR (x0, x1)，
        // 从不读取 SIMD/FP 寄存器 v0..v7（其中仅可能残留前序调用或循环存活的浮点寄存器值）。
        for (var i = 2; i < call.Arguments.Length; i++)
        {
            if (EvaluationEffects.AnyObservable(call.Arguments[i]))
                return false;
            if (call.Operation is null && !IsPadding(call.Arguments[i], definitions))
                return false;
        }
        if (!ignoreLiveFloatRegisters && call.Operation is null && !call.FloatRegisters.IsDefaultOrEmpty)
            foreach (var value in call.FloatRegisters)
                if (!IsPadding(value, definitions)) return false;

        int index = call.Operation == RuntimeOperation.IsAssignableFrom ? 1 : 0;
        source = call.Arguments[index];
        target = call.Arguments[1 - index];
        return SemanticDefinitions.Deref(source, definitions) is not SemanticExpression.Unknown;
    }

    private static bool IsPadding(
        SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(value, definitions) is SemanticExpression.Unknown
        || ((value is SemanticExpression.Local
                || value is SemanticExpression.RuntimeIntrinsic intrinsic
                    && BoxingFacts.HasPureSlotOperands(intrinsic, expectedBytes: 8, allowRegisterPage: false))
            && MethodInfoCallFolding.IsCompilerHiddenMethodInfo(value, definitions));
}
