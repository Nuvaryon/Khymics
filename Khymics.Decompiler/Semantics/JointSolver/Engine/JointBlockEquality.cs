using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using E = Khymics.Decompiler.Ir.SemanticExpression;
using S = Khymics.Decompiler.Ir.SemanticStatement;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 判定重建的块是否保留了全部求解事实。语义表达式的常规相等会忽略部分来源，
/// 且默认浮点相等无法区分符号零和 NaN 载荷。未知节点和已结构化的闭包仅按引用复用。
/// </summary>
internal struct JointBlockEquality
{
    private Stack<(E Left, E Right)>? _pending;
    private HashSet<(SemanticMethod, SemanticMethod)>? _graphs;
    private bool _operationsOnly;

    internal static bool Same(SemanticBlock left, SemanticBlock right)
    {
        if (ReferenceEquals(left, right))
        {
            return true;
        }

        if (left.Id != right.Id || !SameValues(left.ExceptionSuccessors, right.ExceptionSuccessors))
        {
            return false;
        }

        if (left.Statements == right.Statements)
        {
            return true;
        }

        if (left.Statements.IsDefault || right.Statements.IsDefault || left.Statements.Length != right.Statements.Length)
        {
            return false;
        }

        return new JointBlockEquality().CompareStatements(left.Statements, right.Statements);
    }

    // 仅用于比较已按定义顺序重命名的两条直线路径。求解器收敛仍用 Same 比对完整证据。
    internal static bool SameOperations(ImmutableArray<S> left, ImmutableArray<S> right) =>
        !left.IsDefault && !right.IsDefault && left.Length == right.Length
        && new JointBlockEquality { _operationsOnly = true }.CompareStatements(left, right);

    internal static bool SameOperations(E left, E right)
    {
        if (ReferenceEquals(left, right)) return true;
        var comparer = new JointBlockEquality { _operationsOnly = true };
        return comparer.SameExpression(left, right) && comparer.DrainExpressions();
    }

    private bool CompareStatements(ImmutableArray<S> left, ImmutableArray<S> right)
    {
        for (var i = 0; i < left.Length; i++)
        {
            if (!SameStatement(left[i], right[i]) || !DrainExpressions())
            {
                return false;
            }
        }

        return true;
    }

    private bool DrainExpressions()
    {
        while (_pending?.TryPop(out var pair) == true)
        {
            if (!SameExpression(pair.Left, pair.Right))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameValues<T>(ImmutableArray<T> left, ImmutableArray<T> right) =>
        left == right || (!left.IsDefault && !right.IsDefault && left.AsSpan().SequenceEqual(right.AsSpan()));

    private bool CompareLater(E? left, E? right)
    {
        if (ReferenceEquals(left, right))
        {
            return true;
        }

        if (left is null || right is null || left.GetType() != right.GetType())
        {
            return false;
        }

        (_pending ??= new()).Push((left, right));
        return true;
    }

    private bool CompareLater(ImmutableArray<E> left, ImmutableArray<E> right)
    {
        if (left == right)
        {
            return true;
        }

        if (left.IsDefault || right.IsDefault || left.Length != right.Length)
        {
            return false;
        }

        for (var i = 0; i < left.Length; i++)
        {
            if (!CompareLater(left[i], right[i]))
            {
                return false;
            }
        }

        return true;
    }

    private bool SameStatement(S left, S right) =>
        ReferenceEquals(left, right) || (_operationsOnly || left.Evidence == right.Evidence) && (left, right) switch
        {
            (S.MemoryFence a, S.MemoryFence b) => a.Kind == b.Kind,
            (S.Assign a, S.Assign b) => CompareLater(a.Target, b.Target) && CompareLater(a.Value, b.Value),
            (S.Expression a, S.Expression b) => CompareLater(a.Value, b.Value),
            (S.Return a, S.Return b) => CompareLater(a.Value, b.Value),
            (S.Throw a, S.Throw b) => a.RuntimeRaised == b.RuntimeRaised && a.IsRethrow == b.IsRethrow
                && a.IsSyntheticNoreturn == b.IsSyntheticNoreturn && CompareLater(a.Value, b.Value),
            (S.StoreIntrinsic a, S.StoreIntrinsic b) => a.Name == b.Name && a.AccessWidth == b.AccessWidth
                && a.ValueCount == b.ValueCount && a.ZeroFrom == b.ZeroFrom && CompareLater(a.Arguments, b.Arguments),
            (S.Branch a, S.Branch b) => a.TargetBlock == b.TargetBlock,
            (S.ConditionalBranch a, S.ConditionalBranch b) => a.TrueBlock == b.TrueBlock
                && a.FalseBlock == b.FalseBlock && CompareLater(a.Condition, b.Condition),
            (S.IndirectBranch a, S.IndirectBranch b) => CompareLater(a.Target, b.Target),
            _ => false
        };

    private bool CompareType(TypeConstraint? left, TypeConstraint? right) =>
        _operationsOnly ? TypeConstraintShape.Same(left, right) : SameType(left, right);

    private bool SameExpression(E left, E right) =>
        (_operationsOnly || left.Evidence == right.Evidence) && CompareType(left.Type, right.Type) && (left, right) switch
        {
            (E.Local a, E.Local b) => a.Id == b.Id && a.PreferredName == b.PreferredName && a.SsaIdentity == b.SsaIdentity
                && (a.Refinement is null) == (b.Refinement is null) && CompareType(a.StorageType, b.StorageType),
            (E.Constant a, E.Constant b) => a.WrittenToRegister == b.WrittenToRegister && SameConstant(a.Value, b.Value),
            (E.Parameter a, E.Parameter b) => a.Index == b.Index && a.Name == b.Name,
            (E.Unknown a, E.Unknown b) => !E.Unknown.IsFloatRegisterHole(a) && !E.Unknown.IsFloatRegisterHole(b)
                && a.Address == b.Address && a.Reason == b.Reason && a.Kind == b.Kind && a.Register == b.Register
                && a.LiveInVersion == b.LiveInVersion && a.PendingReturnWordOf == b.PendingReturnWordOf,
            (E.Binary a, E.Binary b) => a.Operator == b.Operator && CompareLater(a.Left, b.Left) && CompareLater(a.Right, b.Right),
            (E.Unary a, E.Unary b) => a.Operator == b.Operator && CompareLater(a.Operand, b.Operand),
            (E.Lambda a, E.Lambda b) => SameLambda(a, b),
            (E.Await a, E.Await b) => CompareLater(a.Expression, b.Expression),
            (E.Dereference a, E.Dereference b) => CompareLater(a.Pointer, b.Pointer),
            (E.AddressOf a, E.AddressOf b) => CompareLater(a.Target, b.Target),
            (E.StackAlloc a, E.StackAlloc b) => CompareType(a.ElementType, b.ElementType) && CompareLater(a.Count, b.Count),
            (E.Field a, E.Field b) => a.Key == b.Key && a.IsStatic == b.IsStatic && CompareLater(a.Receiver, b.Receiver),
            (E.ArrayElement a, E.ArrayElement b) => CompareLater(a.Array, b.Array) && CompareLater(a.Index, b.Index)
                && CompareLater(a.Second, b.Second) && CompareLater(a.ExtraIndices, b.ExtraIndices),
            (E.NewArray a, E.NewArray b) => a.ElementType == b.ElementType && CompareLater(a.Length, b.Length)
                && CompareLater(a.ExtraLengths, b.ExtraLengths) && CompareLater(a.Elements, b.Elements)
                && SameValues(a.RawByteElements, b.RawByteElements),
            (E.NewObject a, E.NewObject b) => a.ObjectType == b.ObjectType && SameValues(a.Members, b.Members)
                && a.StackArgumentsBound == b.StackArgumentsBound
                && SameValues(a.CollectionItems, b.CollectionItems) && SameTypes(a.ParameterTypes, b.ParameterTypes)
                && CompareLater(a.Arguments, b.Arguments),
            (E.Call a, E.Call b) => a.Method == b.Method && a.DisplayName == b.DisplayName && a.Dispatch == b.Dispatch
                && a.StackArgumentsBound == b.StackArgumentsBound
                && a.InlinedAccessor == b.InlinedAccessor && a.InlinedField == b.InlinedField
                && a.RuntimeMethodStackOffset == b.RuntimeMethodStackOffset && a.GenericArgumentsProven == b.GenericArgumentsProven
                && a.InstanceValueReturn == b.InstanceValueReturn && a.UsageInstance == b.UsageInstance
                && a.ReceiverRead == b.ReceiverRead && a.LimitedArgument == b.LimitedArgument
                && a.IsFullySharedCallee == b.IsFullySharedCallee && a.SharedGenericPointerParamBits == b.SharedGenericPointerParamBits
                && SameTypes(a.ParameterTypes, b.ParameterTypes) && CompareLater(a.Receiver, b.Receiver)
                && CompareLater(a.StructureReturn, b.StructureReturn) && CompareLater(a.HiddenMethodInfo, b.HiddenMethodInfo)
                && CompareLater(a.Arguments, b.Arguments),
            (E.RuntimeIntrinsic a, E.RuntimeIntrinsic b) => a.Name == b.Name && a.Operation == b.Operation && a.Access == b.Access
                && a.DirectCallSite == b.DirectCallSite
                && a.IsSlotAddress == b.IsSlotAddress && a.AccessWidth == b.AccessWidth
                && a.CallsResolvedMethod == b.CallsResolvedMethod && a.IsTailCall == b.IsTailCall
                && a.UsageMethod == b.UsageMethod && a.UsageField == b.UsageField && a.UsageType == b.UsageType
                && SameValues(a.ArgumentRegisters, b.ArgumentRegisters)
                && CompareLater(a.FloatRegisters, b.FloatRegisters) && CompareLater(a.StructureReturn, b.StructureReturn)
                && CompareLater(a.Arguments, b.Arguments),
            _ => false
        };

    private bool SameLambda(E.Lambda a, E.Lambda b)
    {
        if (a.DelegateType != b.DelegateType || !SameValues(a.TypeParameters, b.TypeParameters)
            || !SameGraph(a.Graph, b.Graph) || !ReferenceEquals(a.StructuredBody, b.StructuredBody)
            || a.Parameters.IsDefault != b.Parameters.IsDefault || a.Body.IsDefault != b.Body.IsDefault)
            return false;
        if (a.Parameters != b.Parameters)
        {
            if (a.Parameters.Length != b.Parameters.Length)
                return false;
            for (var i = 0; i < a.Parameters.Length; i++)
                if (!CompareLater(a.Parameters[i], b.Parameters[i]))
                    return false;
        }
        if (a.Body == b.Body)
            return true;
        if (a.Body.Length != b.Body.Length)
            return false;
        for (var i = 0; i < a.Body.Length; i++)
            if (!SameStatement(a.Body[i], b.Body[i]))
                return false;
        return true;
    }

    private bool SameGraph(SemanticMethod? left, SemanticMethod? right)
    {
        if (ReferenceEquals(left, right))
            return true;
        if (left is null || right is null || left.Blocks.Count != right.Blocks.Count)
            return false;
        if (!(_graphs ??= new()).Add((left, right)))
            return true;
        if (!IncrementalJointWorklist.SameMethodFacts(left, right)
            || !left.Diagnostics.Items.SequenceEqual(right.Diagnostics.Items))
            return false;

        for (var i = 0; i < left.Blocks.Count; i++)
        {
            var a = left.Blocks[i];
            var b = right.Blocks[i];
            if (ReferenceEquals(a, b))
                continue;
            if (a.Id != b.Id || !SameValues(a.ExceptionSuccessors, b.ExceptionSuccessors)
                || a.Statements.IsDefault || b.Statements.IsDefault || a.Statements.Length != b.Statements.Length)
                return false;
            for (var j = 0; j < a.Statements.Length; j++)
                if (!SameStatement(a.Statements[j], b.Statements[j]))
                    return false;
        }
        return true;
    }

    // 复合类型可能包含按形状判等的函数指针，其中嵌套的证据不能被丢弃。
    internal static bool SameType(TypeConstraint? left, TypeConstraint? right)
    {
        Stack<(TypeConstraint? Left, TypeConstraint? Right)>? pending = null;
        while (true)
        {
            if (!ReferenceEquals(left, right))
            {
                if (left is null || right is null || left.Evidence != right.Evidence)
                {
                    return false;
                }

                switch (left, right)
                {
                    case (TypeConstraint.NativePointer a, TypeConstraint.NativePointer b) when a.AddressSpace == b.AddressSpace:
                        (left, right) = (a.Pointee, b.Pointee);
                        continue;
                    case (TypeConstraint.Conflict a, TypeConstraint.Conflict b):
                        (pending ??= new()).Push((a.Right, b.Right));
                        (left, right) = (a.Left, b.Left);
                        continue;
                    case (TypeConstraint.FunctionPointer a, TypeConstraint.FunctionPointer b)
                        when a.CallingConvention == b.CallingConvention && a.IsUnmanaged == b.IsUnmanaged
                        && a.ParameterTypes.IsDefault == b.ParameterTypes.IsDefault && a.Parameters.Length == b.Parameters.Length:
                        for (var i = 0; i < a.Parameters.Length; i++)
                        {
                            (pending ??= new()).Push((a.Parameters[i], b.Parameters[i]));
                        }
                        (left, right) = (a.ReturnType, b.ReturnType);
                        continue;
                    case (TypeConstraint.Unknown or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                        or TypeConstraint.ManagedByRef or TypeConstraint.ManagedValue or TypeConstraint.ManagedReference, _)
                        when left == right:
                        break;
                    default:
                        return false;
                }
            }

            if (pending is null || !pending.TryPop(out var next))
            {
                return true;
            }

            (left, right) = next;
        }
    }

    private bool SameTypes(ImmutableArray<TypeConstraint> left, ImmutableArray<TypeConstraint> right)
    {
        if (left == right)
        {
            return true;
        }

        if (left.IsDefault || right.IsDefault || left.Length != right.Length)
        {
            return false;
        }

        for (var i = 0; i < left.Length; i++)
        {
            if (!CompareType(left[i], right[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameConstant(object? left, object? right) =>
        ReferenceEquals(left, right) || (left, right) switch
        {
            (float a, float b) => BitConverter.SingleToUInt32Bits(a) == BitConverter.SingleToUInt32Bits(b),
            (double a, double b) => BitConverter.DoubleToUInt64Bits(a) == BitConverter.DoubleToUInt64Bits(b),
            (Half a, Half b) => BitConverter.HalfToUInt16Bits(a) == BitConverter.HalfToUInt16Bits(b),
            (bool or char or string or sbyte or byte or short or ushort or int or uint or long or ulong or nint or nuint, _) =>
                left.Equals(right),
            _ => false
        };
}
