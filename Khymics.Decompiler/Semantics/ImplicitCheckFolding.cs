using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record ImplicitCheckFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 删掉 il2cpp 内联出来的空引用检查与数组越界检查——这两件事 C# 的 <c>a.b</c> 与
/// <c>arr[i]</c> 本身就会做。
///
/// il2cpp 的 codegen 在每次解引用前显式发一条检查，跳去一个只调用运行时抛出助手的死胡同块
/// （<c>il2cpp_codegen_raise_null_reference_exception</c> 一类，已被 no-return 分析证实不返回）。
/// 照实翻译出来，源码里一行 <c>arr[i].DORestart()</c> 会变成"判空 + 抛、判越界 + 抛、再取
/// 下标"三段十来行；一个五行的 <c>for</c> 循环因此膨胀到四十行，这是产物与源码结构差距最大
/// 的一处。把检查折进下标/成员访问后，异常仍会在同一位置抛出，只是由 C# 语言而非显式分支
/// 负责——这与 Ghidra 折叠编译器插入的检查是同一种取舍。
///
/// 判据要足够窄，才不会把用户自己写的 <c>if (x == null) throw ...</c> 一起删掉：
/// 一是条件必须正好是运行时检查的形状（与 null 比较，或与数组 <c>Length</c> 比较）；
/// 二是被检查的值必须在本方法里真的被解引用过（否则删掉检查就是真的丢了异常）；
/// 三是死胡同块里只许有一次调用，且不含新建对象或元数据取用——用户抛异常要先构造异常对象，
/// 那条路上必然出现第二次调用与类型/字符串取用。
/// </summary>
public static partial class ImplicitCheckFolding
{
    public static ImplicitCheckFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var singleAssignments = SingleAssignments(method);
        var lengthLocals = LengthLocals(method, singleAssignments);
        var dereferenced = Dereferences.Collect(method);
        var definitions = LocalDefinitions(method);
        var casts = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Value is SemanticExpression.Unary { Operator: "cast" or "as" })
            .Select(assign => (Target: assign.Target, Cast: assign.Value))
            .ToArray();
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault()
                is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            var kept = RaisedBoundsCheck(branch, blocks)
                ?? Safe(branch, blocks, singleAssignments, lengthLocals, dereferenced, casts)
                ?? GuardedAccess(branch, blocks, singleAssignments, definitions);
            if (kept is null)
            {
                continue;
            }

            folded++;
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                [
                    .. block.Statements[..^1],
                    new SemanticStatement.Branch(kept.Value, branch.Evidence)
                ],
                block.ExceptionSuccessors);
        }

        if (folded == 0)
        {
            return new ImplicitCheckFoldingResult(method, 0);
        }

        return new ImplicitCheckFoldingResult(
            Rebuild(method, rewritten),
            folded);
    }

    /// <summary>
    /// 一条出边只到运行时抛出的 <c>IndexOutOfRangeException</c>：这就是 il2cpp 插入的越界检查，不用再解析条件长什么样
    /// （多维数组的 <c>length == 1</c>、循环外提的 <c>(uint)n &gt;= len</c>、并起来的几次比较都是）。用户写的 throw 要先分配、构造再 raise，
    /// 抛的是局部，不会撞上。被保护的下标访问还在，C# 语言照样在同一处抛；条件有副作用时留着。
    /// </summary>
    private static int? RaisedBoundsCheck(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (!AsyncStateMachineGraph.IsSideEffectFree(branch.Condition))
        {
            return null;
        }

        return (RaisesBoundsException(branch.TrueBlock, blocks), RaisesBoundsException(branch.FalseBlock, blocks)) switch
        {
            (true, false) => branch.FalseBlock,
            (false, true) => branch.TrueBlock,
            _ => null
        };
    }

    private static bool RaisesBoundsException(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = blockId;
        for (var hop = 0; hop < 4 && blocks.TryGetValue(current, out var block) && !block.Statements.IsDefaultOrEmpty; hop++)
        {
            if (block.Statements[..^1].Any(statement => statement is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                || !AsyncStateMachineGraph.IsSideEffectFree(value)))
            {
                return false;
            }

            switch (block.Statements[^1])
            {
                case SemanticStatement.Throw { RuntimeRaised: true, Value: SemanticExpression.NewObject { ObjectType.Name: "IndexOutOfRangeException", Arguments.Length: 0 } }:
                    return true;
                case SemanticStatement.Branch next:
                    current = next.TargetBlock;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>
    /// 该保留的那条后继；此处不是隐式检查时返回 <c>null</c>。
    /// </summary>
    private static int? Safe(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> lengthLocals,
        Dereferences dereferenced,
        IReadOnlyList<(SemanticExpression Target, SemanticExpression Cast)> casts)
    {
        var condition = Unwrap(
            Resolve(branch.Condition, assignments),
            out var negated);
        while (condition is SemanticExpression.Unary { Operator: "!" or "not" } nested)
        {
            negated = !negated;
            condition = Resolve(nested.Operand, assignments);
        }

        if (condition is not SemanticExpression.Binary binary)
        {
            return null;
        }

        // 条件为真走 TrueBlock；取反的 `!` 只是把两条边换个位置。
        var (whenTrue, whenFalse) = negated
            ? (branch.FalseBlock, branch.TrueBlock)
            : (branch.TrueBlock, branch.FalseBlock);
        // `new T[4]` 之后的 `(uint)arr.Length < 2` 恒为假。越界块即使是
        // `throw new IndexOutOfRangeException()` 也到不了，和用户写的死分支一样删。
        if (TryConstantLengthCompare(binary, assignments, out var lengthHolds))
        {
            return lengthHolds ? whenTrue : whenFalse;
        }

        var failing = FailingBranch(binary, assignments, lengthLocals, dereferenced, out var expected);
        var leftover = LeftoverDispatchThrow(
            binary,
            assignments,
            whenTrue,
            whenFalse,
            blocks)
            ?? ArrayStoreTypeCheck(binary, assignments, whenTrue, whenFalse, blocks)
            ?? LeftoverSealedCastThrow(binary, assignments, whenTrue, whenFalse, blocks)
            ?? LeftoverCastclassThrow(binary, assignments, whenTrue, whenFalse, blocks, casts);
        // 失败边抛的若是认得出的别种异常（`x = IsInst(o, T); if (x == null) throw new InvalidCastException()` 是 castclass），
        // 这就不是空引用 / 越界检查：删掉它，转换失败时就不抛了。
        return leftover
            ?? failing switch
            {
                true when IsRuntimeThrow(whenTrue, blocks) && MayThrow(whenTrue, expected, blocks)
                    || IsFallthroughHelper(whenTrue, whenFalse, blocks) => whenFalse,
                false when IsRuntimeThrow(whenFalse, blocks) && MayThrow(whenFalse, expected, blocks)
                    || IsFallthroughHelper(whenFalse, whenTrue, blocks) => whenTrue,
                _ => null
            };
    }

    /// <summary>失败边抛的异常认不出种类，或者正是这种检查该抛的那种。</summary>
    private static bool MayThrow(int failing, string expected, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        RaisedExceptionName(failing, blocks) is not { } name || name == expected;

    /// <summary>
    /// 失败边（可经几跳 goto）终点是认出了异常类型的运行时抛出（helper 自己造异常：<c>Throw { RuntimeRaised, new T() }</c>）时的 T。
    /// 路上还有没认出的 helper 调用、或终点只是「以已证不返回的调用收尾」那类占位 throw 时说不清，为 null。
    /// </summary>
    private static string? RaisedExceptionName(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = blockId;
        for (var hop = 0; hop < 4 && blocks.TryGetValue(current, out var block) && !block.Statements.IsDefaultOrEmpty; hop++)
        {
            if (block.Statements[..^1].Any(IsThrowHelperStatement))
            {
                return null;
            }

            switch (block.Statements[^1])
            {
                case SemanticStatement.Throw { RuntimeRaised: true, Value: SemanticExpression.NewObject { ObjectType.Name: var name } } thrown
                    when !SyntheticNoreturn.IsTerminator(thrown):
                    return name;
                case SemanticStatement.Branch branch:
                    current = branch.TargetBlock;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    /// <summary>
    /// <c>stelem</c> 的协变检查 <c>ArrayElementTypeCheck(array, value)</c>（各版本 il2cpp-codegen 一致）：
    /// <c>if (value != null &amp;&amp; IsInst(value, array-&gt;klass-&gt;element_class) == null) throw ArrayTypeMismatchException</c>。
    /// 源码里没有这句；抛出是 helper（RuntimeRaised）而且异常类型就是 ArrayTypeMismatchException 时才认，
    /// 用户写的 <c>if (!(x is T)) throw …</c> 不会撞上。
    /// </summary>
    private static int? ArrayStoreTypeCheck(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        int whenTrue,
        int whenFalse,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (binary.Operator is not ("==" or "!="))
        {
            return null;
        }

        var (value, other) = IsNull(binary.Right) ? (binary.Left, binary.Right) : (binary.Right, binary.Left);
        if (!IsNull(other)
            || Resolve(value, assignments) is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Operation: RuntimeOperation.IsInst, Arguments.Length: 2 })
        {
            return null;
        }

        var failing = binary.Operator == "==" ? whenTrue : whenFalse;
        var kept = binary.Operator == "==" ? whenFalse : whenTrue;
        return ThrowsRuntimeException(failing, "ArrayTypeMismatchException", blocks) ? kept : null;
    }

    /// <summary>
    /// 目标块（可经几跳 goto）以抛出指定异常收尾：<c>throw new T()</c>，或先 <c>x = new T()</c>（异常构造 helper）再 <c>throw x</c>。
    /// </summary>
    private static bool ThrowsRuntimeException(int blockId, string exceptionName, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        ThrownExceptionName(blockId, blocks) == exceptionName;

    /// <summary>目标块（可经几跳 goto）抛出的异常类型名；认不出时为 null。</summary>
    private static string? ThrownExceptionName(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var constructed = new Dictionary<int, string>();
        var current = blockId;
        for (var hop = 0; hop < 4 && blocks.TryGetValue(current, out var block) && !block.Statements.IsDefaultOrEmpty; hop++)
        {
            foreach (var statement in block.Statements[..^1])
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: SemanticExpression.NewObject { ObjectType.Name: var created } })
                {
                    constructed[local.Id] = created;
                }
            }

            switch (block.Statements[^1])
            {
                case SemanticStatement.Throw { Value: SemanticExpression.NewObject { ObjectType.Name: var name } }:
                    return name;
                case SemanticStatement.Throw { Value: SemanticExpression.Local thrown }:
                    return constructed.GetValueOrDefault(thrown.Id);
                case SemanticStatement.Branch branch:
                    current = branch.TargetBlock;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    /// <summary>
    /// castclass 的失败检查：o 非空的那条路上 <c>IsInst(o) == null</c> 就走运行时抛出（InvalidCastException）。
    /// 源码里只有 <c>(T)o</c>：方法里另有同一个转换写进了值时，C# 的转换自己会在那里抛，这次检查删掉。
    /// 只剩检查用到的转换不删——删了就真丢了那个异常。
    /// </summary>
    private static int? LeftoverCastclassThrow(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        int whenTrue,
        int whenFalse,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyList<(SemanticExpression Target, SemanticExpression Cast)> casts)
    {
        if (binary.Operator is not ("==" or "!="))
        {
            return null;
        }

        var (tested, other) = IsNullConstant(binary.Right) ? (binary.Left, binary.Right) : (binary.Right, binary.Left);
        if (!IsNullConstant(other)
            || Resolve(tested, assignments) is not SemanticExpression.Unary { Operator: "cast" or "as" } cast)
        {
            return null;
        }

        // 另一处是 `(T)o` 还是 `o as T` 不论：前面已认定为 Castclass 的那次写成了 `(T)o`，写屏障重算的这次还是 IsInst 的样子。
        var checkLocal = tested is SemanticExpression.Local local ? local.Id : (int?)null;
        if (!casts.Any(item => !(item.Target is SemanticExpression.Local target && target.Id == checkLocal)
                && item.Cast is SemanticExpression.Unary { Operator: "cast" or "as" } twin
                && SemanticDefinitions.StructurallyEqual(twin with { Operator = cast.Operator }, cast)
                && SameConvertedType(twin.Type, cast.Type)))
        {
            return null;
        }

        // `== null` 为真走失败；`!= null` 为假走失败。
        var failing = binary.Operator == "==" ? whenTrue : whenFalse;
        var kept = binary.Operator == "==" ? whenFalse : whenTrue;
        return IsRuntimeThrow(failing, blocks) || ThrowsRuntimeException(failing, "InvalidCastException", blocks)
            ? kept
            : null;
    }

    private static bool IsNullConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var value) && value == 0;

    /// <summary>两次转换的目标类型（结构相等不比类型）：两边都定了型时得是同一个定义；有一边没定型不拦。</summary>
    private static bool SameConvertedType(TypeConstraint left, TypeConstraint right) =>
        left is not TypeConstraint.ManagedReference { Type: { } first }
        || right is not TypeConstraint.ManagedReference { Type: { } second }
        || Model.TypeKey.SameDefinition(first, second);

    /// <summary>
    /// 内联的 <c>IsInstSealed</c> / <c>CastclassSealed</c>：<c>obj-&gt;klass != typeof(T)</c>
    /// 然后走运行时抛出。libil2cpp 2020–6000 的密封快路径就是这次指针比较；
    /// 源码没有这句。用户写的 <c>GetType() != typeof(T)</c> 是调用，对不上。
    /// </summary>
    private static int? LeftoverSealedCastThrow(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        int whenTrue,
        int whenFalse,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (binary.Operator is not ("==" or "!=")
            || !IsKlassVersusTypeof(binary, assignments))
        {
            return null;
        }

        var failing = binary.Operator == "==" ? whenFalse : whenTrue;
        var kept = binary.Operator == "==" ? whenTrue : whenFalse;
        // CastclassSealed 走 InvalidCast；IsInstSealed 失败后立刻用结果则是 NRE。
        // helper 识别之后常已写成 `throw new …`，不能只认未具名的 runtime throw。
        return IsRuntimeThrow(failing, blocks)
            || ThrowsRuntimeException(failing, "InvalidCastException", blocks)
            || ThrowsRuntimeException(failing, "NullReferenceException", blocks)
            ? kept
            : null;
    }

    private static bool IsKlassVersusTypeof(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var left = PeelConversions(Resolve(binary.Left, assignments));
        var right = PeelConversions(Resolve(binary.Right, assignments));
        return IsObjectKlassLoad(left) && IsTypeofUsage(right)
            || IsObjectKlassLoad(right) && IsTypeofUsage(left);
    }

    private static SemanticExpression PeelConversions(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: not ("!" or "not") } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static bool IsObjectKlassLoad(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments: [_]
        };

    private static bool IsTypeofUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: { } name }
        && (name.StartsWith("metadata.type:", StringComparison.Ordinal)
            || name.StartsWith("typeof:", StringComparison.Ordinal));

    /// <summary>
    /// 接口/虚调用已经折成具名调用之后，失败那条边上还留着 <c>call.indirect</c>。
    /// 条件经常是从未赋值的寄存器与 0 比——检查主体在 lowering 里丢了，不是用户写的
    /// <c>if (x == null)</c>。
    /// </summary>
    private static int? LeftoverDispatchThrow(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        int whenTrue,
        int whenFalse,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (binary.Operator is not ("==" or "!=" ) || !UnassignedComparedToNull(binary, assignments))
        {
            return null;
        }

        var failingIsTrue = binary.Operator == "==";
        var failing = failingIsTrue ? whenTrue : whenFalse;
        var kept = failingIsTrue ? whenFalse : whenTrue;
        return IsLeftoverDispatchThrow(failing, blocks) ? kept : null;
    }

    private static bool UnassignedComparedToNull(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var (value, other) = IsNull(binary.Right)
            ? (binary.Left, binary.Right)
            : (binary.Right, binary.Left);
        return IsNull(other)
            && value is SemanticExpression.Local local
            && !assignments.ContainsKey(local.Id);
    }

    private static bool IsLeftoverDispatchThrow(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var sawIndirect = false;
        var current = blockId;
        for (var hop = 0; hop < 4; hop++)
        {
            if (!blocks.TryGetValue(current, out var block)
                || block.Statements.IsDefaultOrEmpty)
            {
                return false;
            }

            foreach (var expression in block.Statements[..^1].SelectMany(Expressions))
            {
                switch (expression)
                {
                    case SemanticExpression.NewObject:
                        return false;
                    case SemanticExpression.Call call when IsUnresolvedCall(call):
                        break;
                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        if (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal))
                        {
                            return false;
                        }

                        if (intrinsic.Name == "call.indirect")
                        {
                            sawIndirect = true;
                        }

                        break;
                }
            }

            switch (block.Statements[^1])
            {
                case SemanticStatement.Throw:
                    return sawIndirect;
                case SemanticStatement.Expression expression
                    when IsThrowHelper(expression.Value):
                    return sawIndirect;
                case SemanticStatement.Assign assign
                    when IsThrowHelper(assign.Value):
                    return sawIndirect;
                case SemanticStatement.Branch branch:
                    current = branch.TargetBlock;
                    break;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>
    /// 检查失败（该抛异常）对应条件的哪个取值：<c>x == null</c> 为真时失败，
    /// <c>x != null</c> 为假时失败，<c>i &gt;= arr.Length</c> 为真时失败。
    /// 不是这两类形状就返回 <c>null</c>。
    /// </summary>
    private static bool? FailingBranch(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> lengthLocals,
        Dereferences dereferenced,
        out string expected)
    {
        expected = "IndexOutOfRangeException";
        if (binary.Operator is "==" or "!="
            && NullChecked(binary, assignments, dereferenced))
        {
            expected = "NullReferenceException";
            return binary.Operator == "==";
        }

        if (binary.Operator is "==" or "!="
            && MaskedLengthIsZero(binary, assignments, lengthLocals))
        {
            return binary.Operator == "==";
        }

        if (binary.Operator is ">=" or "<"
            && IsArrayLength(Resolve(binary.Right, assignments), assignments, lengthLocals)
            && IsIndex(binary.Left, assignments, dereferenced))
        {
            return binary.Operator == ">=";
        }

        if (binary.Operator is "<=" or ">"
            && IsArrayLength(Resolve(binary.Left, assignments), assignments, lengthLocals)
            && IsIndex(binary.Right, assignments, dereferenced))
        {
            return binary.Operator == "<=";
        }

        // `cmp i, length` + `b.eq` 也是越界：下标等于长度就是刚好越界。
        if (binary.Operator is "==" or "!="
            && ((IsArrayLength(Resolve(binary.Right, assignments), assignments, lengthLocals)
                    && IsIndex(binary.Left, assignments, dereferenced))
                || (IsArrayLength(Resolve(binary.Left, assignments), assignments, lengthLocals)
                    && IsIndex(binary.Right, assignments, dereferenced))))
        {
            return binary.Operator == "==";
        }

        return null;
    }

    /// <summary>
    /// 越界检查的下标：确实用来取过下标（<see cref="IsDereferencedIndex(SemanticExpression, IReadOnlyDictionary{int, SemanticExpression}, Dereferences)"/>），
    /// 或者还没折成 <c>arr[i]</c> 的整数局部 / 形参 / 常量（<see cref="IsIndexLike"/>）。clang 把 int 下标提升成 64 位归纳变量时，
    /// 和 32 位长度比较之前先截断（<c>(uint)truncate(i) &gt;= (uint)length</c>，循环里的越界检查都是这样）：宽度转换不改变它是不是那个下标。
    /// </summary>
    private static bool IsIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        Dereferences dereferenced)
    {
        while (expression is SemanticExpression.Unary { Operator: "truncate" or "sign_extend" or "zero_extend" } conversion)
        {
            expression = conversion.Operand;
        }

        return IsDereferencedIndex(expression, assignments, dereferenced) || IsIndexLike(expression);
    }

    private static bool NullChecked(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        Dereferences dereferenced)
    {
        var (value, other) = IsNull(binary.Right)
            ? (binary.Left, binary.Right)
            : (binary.Right, binary.Left);
        return IsNull(other)
            && !IsNull(value)
            && (dereferenced.Contains(value)
                || Resolve(value, assignments) is SemanticExpression.Field
                    or SemanticExpression.ArrayElement
                    or SemanticExpression.Call { Receiver: not null });
    }

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: 0L or 0UL or 0 or null };

    /// <summary>
    /// 越界检查里的下标必须确实用于取下标，否则这只是一次普通的大小比较。
    /// 下标常被编译器折过（<c>i + 4</c> 之类），所以连它的定义式一起看。
    /// </summary>
    private static bool IsDereferencedIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        Dereferences indices) =>
        IsDereferencedIndex(expression, assignments, indices, []);

    private static bool IsDereferencedIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        Dereferences indices,
        HashSet<int> visited,
        int depth = 0)
    {
        if (depth >= 32)
        {
            return false;
        }

        if (expression is SemanticExpression.Local local)
        {
            if (indices.Locals.Contains(local.Id))
            {
                return true;
            }

            // 单调可达性查询：已探索过且返回 false 的局部不必回溯重探，O(2^N) DAG 退化为严格 O(V+E)。
            if (!visited.Add(local.Id)
                || !assignments.TryGetValue(local.Id, out var definition))
            {
                return false;
            }

            return IsDereferencedIndex(definition, assignments, indices, visited, depth + 1);
        }

        return expression is SemanticExpression.Binary binary
            && (IsDereferencedIndex(binary.Left, assignments, indices, visited, depth + 1)
                || IsDereferencedIndex(binary.Right, assignments, indices, visited, depth + 1));
    }

    /// <summary>
    /// 越界检查的下标在没折成 <c>arr[i]</c> 之前只是一颗整数局部，随后用
    /// <c>load.unknown</c> 算元素地址。失败边仍是运行时抛出助手时，这个形状
    /// 和已经折成 ArrayElement 的检查是同一件事。
    /// </summary>
    private static bool IsIndexLike(SemanticExpression expression) =>
        expression is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant;

    /// <summary>
    /// 局部只被赋过一次 <c>new T[N]</c> 时，<c>arr.Length</c> 与常量的比较可以求值。
    /// 宽度转换（<c>(uint)arr.Length</c>）不改变非负长度。多维数组的 Length 只是第一维，这里不猜。
    /// </summary>
    private static bool TryConstantLengthCompare(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out bool holds)
    {
        holds = false;
        if (binary.Operator is not ("<" or "<=" or ">" or ">=" or "==" or "!="))
        {
            return false;
        }

        long length;
        long bound;
        string comparison;
        if (TryAllocatedLength(binary.Left, assignments, out length)
            && TryNonNegative(binary.Right, assignments, out bound))
        {
            comparison = binary.Operator;
        }
        else if (TryAllocatedLength(binary.Right, assignments, out length)
            && TryNonNegative(binary.Left, assignments, out bound))
        {
            comparison = binary.Operator switch
            {
                "<" => ">",
                "<=" => ">=",
                ">" => "<",
                ">=" => "<=",
                _ => binary.Operator
            };
        }
        else
        {
            return false;
        }

        holds = comparison switch
        {
            "<" => length < bound,
            "<=" => length <= bound,
            ">" => length > bound,
            ">=" => length >= bound,
            "==" => length == bound,
            "!=" => length != bound,
            _ => false
        };
        return true;
    }

    private static bool TryNonNegative(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out long value)
    {
        value = 0;
        return SemanticConstants.TryInt64(PeelWidth(expression, assignments), out value) && value >= 0;
    }

    private static bool TryAllocatedLength(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out long length)
    {
        length = 0;
        var peeled = PeelWidth(expression, assignments);
        if (peeled is not SemanticExpression.Field { Key.Name: "Length", Receiver: { } receiver })
        {
            return false;
        }

        // 不要 Resolve：单赋值局部会直接被代成 new T[N]，这里要的是局部编号。
        if (receiver is not SemanticExpression.Local local
            || !assignments.TryGetValue(local.Id, out var definition)
            || definition is not SemanticExpression.NewArray created
            || !created.ExtraLengths.IsDefaultOrEmpty)
        {
            return false;
        }

        return SemanticConstants.TryInt64(Resolve(created.Length, assignments), out length) && length >= 0;
    }

    private static SemanticExpression PeelWidth(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Resolve(expression, assignments);
        while (current is SemanticExpression.Unary
        {
            Operator: "uint_convert" or "int_convert" or "truncate" or "zero_extend" or "sign_extend" or "cast"
        } unary)
        {
            current = Resolve(unary.Operand, assignments);
        }

        return PeelZeroExtend(current, assignments);
    }

    private static bool IsArrayLength(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> lengthLocals)
    {
        if (expression is SemanticExpression.Local local && lengthLocals.Contains(local.Id))
        {
            return true;
        }

        var value = PeelZeroExtend(Resolve(expression, assignments), assignments);
        return value is SemanticExpression.Local resolved && lengthLocals.Contains(resolved.Id)
            || IsArrayLengthForm(value, assignments);
    }

    /// <summary>
    /// 64 位循环常把 32 位 <c>max_length</c> 收成 <c>length &amp; 0xFFFFFFFF</c>。
    /// 这不是越界用的位掩码，只是零扩展。
    /// </summary>
    private static SemanticExpression PeelZeroExtend(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Resolve(expression, assignments);
        while (current is SemanticExpression.Binary { Operator: "&" or "and" } conjunction)
        {
            if (IsZeroExtendMask(conjunction.Right))
            {
                current = Resolve(conjunction.Left, assignments);
                continue;
            }

            if (IsZeroExtendMask(conjunction.Left))
            {
                current = Resolve(conjunction.Right, assignments);
                continue;
            }

            break;
        }

        return current;
    }

    private static bool IsZeroExtendMask(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var mask)
        && unchecked((ulong)mask) is 0xFFul or 0xFFFFul or 0xFFFFFFFFul;

    private static bool IsArrayLengthForm(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (expression is SemanticExpression.Field access
            && access.Key.Name == "Length"
            && access.Receiver is { } fieldReceiver
            && IsArrayValue(fieldReceiver, assignments))
        {
            return true;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var receiver, var offset]
            }
            && IsArrayLengthOffset(offset)
            && IsArrayValue(receiver, assignments))
        {
            return true;
        }

        if (IsDimensionLengthForm(expression, assignments)
            || IsExtentCall(expression, assignments))
        {
            return true;
        }

        // store_writeback(arr, k) 之后 load(wb, 24-k) 仍是 max_length：
        // 元素区第 i 槽的写回指针往回指到数组头的 Length。
        return expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var writeback, var displacement]
            }
            && SemanticConstants.TryInt64(displacement, out var delta)
            && Resolve(writeback, assignments) is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.store_writeback",
                Arguments: [var array, var vector]
            }
            && SemanticConstants.TryInt64(vector, out var baked)
            && baked >= ManagedArrayType.VectorOffset
            && baked + delta == ManagedArrayType.LengthOffset
            && IsArrayValue(array, assignments);
    }

    /// <summary>
    /// 多维数组每一维的长度：<c>bounds[k].length</c>。
    ///
    /// il2cpp 的 <c>Il2CppArray</c> 里 <c>bounds</c> 在 <see cref="ManagedArrayType.BoundsOffset"/>，
    /// 指向一串 <c>Il2CppArrayBounds{ length; lower_bound; }</c>（
    /// <see cref="ManagedArrayType.BoundsStride"/> 字节一项，<c>length</c> 在首位）。
    /// 于是第 k 维的长度是 <c>load(load(arr, 16), k * 16)</c>。
    /// <c>arr[i, j]</c> 每一维都有一次这样的越界检查，源码里没有。
    /// </summary>
    private static bool IsDimensionLengthForm(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: var arguments
            }
            || arguments.Length is < 1 or > 2)
        {
            return false;
        }

        // bounds[0].length 没有位移；bounds[k].length 的位移必须是整数个 bounds。
        if (arguments.Length == 2)
        {
            if (!SemanticConstants.TryInt64(arguments[1], out var displacement)
                || displacement < 0
                || displacement % ManagedArrayType.BoundsStride != 0)
            {
                return false;
            }
        }

        return IsBoundsPointer(arguments[0], assignments);
    }

    /// <summary>
    /// <c>load(arr, 16)</c> 且 <c>arr</c> 是维数 ≥ 2 的数组——一维数组的
    /// <c>bounds</c> 是 NULL（il2cpp <c>il2cpp-object-internals.h</c> 明写
    /// "bounds is NULL for szarrays"），不会有人去解引用它。
    /// </summary>
    private static bool IsBoundsPointer(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Resolve(expression, assignments);
        return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var array, var offset]
            }
            && SemanticConstants.TryInt64(offset, out var displacement)
            && displacement == ManagedArrayType.BoundsOffset
            && IsMultiDimensionalArray(array, assignments);
    }

    private static bool IsExtentCall(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Resolve(expression, assignments);
        return current is SemanticExpression.Call
            {
                DisplayName: "GetLength" or "GetUpperBound" or "GetLowerBound",
                Receiver: { } receiver
            }
            && IsArrayValue(receiver, assignments);
    }

    private static bool IsMultiDimensionalArray(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        ManagedArrayType.RankOf(expression.Type) >= 2
        || ManagedArrayType.RankOf(Resolve(expression, assignments).Type) >= 2;

    /// <summary>
    /// 使用点上的局部经常还是 <c>object</c>；定义式已经是 <c>new T[n]</c>
    /// 或 <c>il2cpp_array_new</c> 时，<c>max_length@24</c> 就是 Length。
    /// </summary>
    private static bool IsArrayValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (ManagedArrayType.IsArray(expression.Type))
        {
            return true;
        }

        var current = Resolve(expression, assignments);
        if (ManagedArrayType.IsArray(current.Type) || current is SemanticExpression.NewArray)
        {
            return true;
        }

        return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect",
                Arguments.Length: >= 2
            } call
            && IsTypeInfoOperand(call.Arguments[0], assignments);
    }

    private static bool IsTypeInfoOperand(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Resolve(expression, assignments);
        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("metadata.candidate:", StringComparison.Ordinal));
    }

    /// <summary>
    /// 循环里 Length 会先抄进局部、再和 <c>0xFFFFFFFF</c> 与一下，φ 把几次定义汇合。
    /// 单赋值代换看不见它，所以把「所有定义都是 Length」的局部单独收进来。
    /// </summary>
    private static HashSet<int> LengthLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!definitions.TryGetValue(local.Id, out var values))
            {
                values = [];
                definitions[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var length = new HashSet<int>();
        bool changed;
        do
        {
            changed = false;
            foreach (var (id, values) in definitions)
            {
                if (values.Count == 0
                    || !values.All(value => IsLengthValue(value, assignments, length)))
                {
                    continue;
                }

                changed |= length.Add(id);
            }
        }
        while (changed);

        return length;
    }

    private static bool IsLengthValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> lengthLocals)
    {
        if (expression is SemanticExpression.Local local && lengthLocals.Contains(local.Id))
        {
            return true;
        }

        var value = PeelZeroExtend(Resolve(expression, assignments), assignments);
        return value is SemanticExpression.Local resolved && lengthLocals.Contains(resolved.Id)
            || IsArrayLengthForm(value, assignments);
    }

    private static bool IsArrayLengthOffset(SemanticExpression offset) =>
        offset is SemanticExpression.Constant { Value: { } raw }
        && raw switch
        {
            int value => value == ManagedArrayType.LengthOffset,
            long value => value == ManagedArrayType.LengthOffset,
            uint value => value == ManagedArrayType.LengthOffset,
            ulong value => value == (ulong)ManagedArrayType.LengthOffset,
            _ => false
        };

    /// <summary>
    /// 常量下标的越界检查常被收成 <c>(length &amp; ~((1&lt;&lt;n)-1)) == 0</c>，
    /// 等价于 <c>length &lt;= 2^n - 1</c>。C# 的 <c>arr[i]</c> 自己会做这件事。
    /// </summary>
    private static bool MaskedLengthIsZero(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> lengthLocals)
    {
        var (value, other) = IsNull(binary.Right)
            ? (binary.Left, binary.Right)
            : (binary.Right, binary.Left);
        if (!IsNull(other))
        {
            return false;
        }

        var masked = Resolve(value, assignments);
        while (masked is SemanticExpression.Unary unary)
        {
            masked = Resolve(unary.Operand, assignments);
        }

        return masked is SemanticExpression.Binary { Operator: "&" or "and" } conjunction
            && (IsArrayLength(Resolve(conjunction.Left, assignments), assignments, lengthLocals)
                    && IsLowBitClearMask(conjunction.Right)
                || IsArrayLength(Resolve(conjunction.Right, assignments), assignments, lengthLocals)
                    && IsLowBitClearMask(conjunction.Left));
    }

    private static bool IsLowBitClearMask(SemanticExpression expression)
    {
        if (!SemanticConstants.TryInt64(expression, out var mask))
        {
            return false;
        }

        // 32 位上 ~((1<<n)-1)：~1 = 0xFFFFFFFE，~3 = 0xFFFFFFFC。低 n 位为 0。
        var bits = (uint)mask;
        if (bits is 0 or uint.MaxValue)
        {
            return false;
        }

        var cleared = ~bits;
        return cleared != 0 && (cleared & (cleared + 1u)) == 0;
    }

    /// <summary>
    /// 抛出助手没标成 noreturn 时，失败块会 <c>call.unknown(...); goto 成功边</c>。
    /// 源码里没有这条边；助手一旦真的返回，随后的 <c>arr[i] = v</c> 就会对越界下标写。
    /// 只认「只有未解析调用、然后跳回成功边」——用户自己的 <c>if (i >= len) Log()</c>
    /// 一旦有了方法名就不会走这条。
    /// </summary>
    private static bool IsFallthroughHelper(
        int failId,
        int successId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (failId == successId
            || !blocks.TryGetValue(failId, out var block)
            || block.Statements.IsDefaultOrEmpty
            || block.Statements[^1] is not SemanticStatement.Branch { TargetBlock: var target }
            || target != successId)
        {
            return false;
        }

        var calls = 0;
        foreach (var statement in block.Statements[..^1])
        {
            foreach (var expression in Expressions(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.NewObject:
                        return false;
                    case SemanticExpression.RuntimeIntrinsic intrinsic
                        when intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal):
                        return false;
                    case SemanticExpression.Call call when !IsUnresolvedCall(call):
                        return false;
                }
            }

            if (!IsThrowHelperStatement(statement))
            {
                return false;
            }

            calls++;
        }

        return calls is >= 1 and <= 2;
    }

    /// <summary>il2cpp <c>NullCheck</c> 失败的那条边：运行时抛出助手，或 helper 识别已经写成的 <c>throw new NullReferenceException()</c>。</summary>
    internal static bool FailsWithNullReference(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        IsRuntimeThrow(blockId, blocks) || ThrowsRuntimeException(blockId, "NullReferenceException", blocks);

    /// <summary>失败边是 helper 识别已经写成的 <c>throw new NullReferenceException()</c>（不认别的运行时抛出助手）。</summary>
    internal static bool ThrowsNullReference(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        ThrowsRuntimeException(blockId, "NullReferenceException", blocks);

    /// <summary>
    /// 死胡同块：以抛出收尾，且里面只有一次调用、没有新建对象、没有元数据取用。
    /// 这正是运行时抛出助手的样子；用户自己抛异常要先构造对象，形状对不上。
    ///
    /// il2cpp 的 <c>NullCheck</c> / <c>IL2CPP_RAISE_NULL_REFERENCE_EXCEPTION</c>
    /// 是 <c>NORETURN</c> 的 <c>il2cpp_codegen_raise_null_reference_exception</c>。
    /// lowering 看见 noreturn 会写成 <c>assign x0 = call.unknown(…); throw 合成异常</c>
    /// （调用总有目标寄存器，所以是赋值而不是裸表达式）。LSDA 仍可能挂在这块上，
    /// 和 <c>Class::Init</c> 一样，那不是用户写的 try。
    /// </summary>
    private static bool IsRuntimeThrow(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        // 检查失败的那条边上常先落一个 φ 拷贝块，抛出在下一跳；顺着无条件跳转往下看几步。
        var calls = 0;
        var current = blockId;
        for (var hop = 0; hop < 4; hop++)
        {
            if (!blocks.TryGetValue(current, out var block)
                || block.Statements.IsDefaultOrEmpty)
            {
                return false;
            }

            foreach (var statement in block.Statements[..^1])
            {
                foreach (var expression in Expressions(statement))
                {
                    switch (expression)
                    {
                        case SemanticExpression.NewObject when statement is not SemanticStatement.Throw { RuntimeRaised: true }:
                            return false;
                        case SemanticExpression.RuntimeIntrinsic intrinsic
                            when intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal):
                            return false;
                    }
                }

                // 助手本身常是 assign（x0 接返回值，即使它不返回）。
                // 用户构造异常对象之后的第二次调用才是 Expression；那种已经在
                // 上面被 NewObject 挡掉。这里只数未解析的调用。
                if (IsThrowHelperStatement(statement))
                {
                    calls++;
                }
            }

            switch (block.Statements[^1])
            {
                // 合成 noreturn 终结符本身就是「以已证不返回的调用收尾」的凭证：助手那句
                // 的实参全是占位时会被占位清理删掉，块里只剩这句 throw，仍是运行时抛出。
                // 不返回的那次调用（终结符前面那一句）是一个托管方法时不算（`Error.ThrowArgumentNullExceptionCore("asyncOperation")`、
                // `ThrowHelper.Throw…()`）：那是源码里写的抛出。运行时的隐式检查失败调的是 libil2cpp 自己的 raise helper（原生函数）；
                // 「不返回」只说明这块是死胡同。当成隐式检查的话，`Error.ThrowArgumentNullException(x, nameof(x))` 内联进来的
                // `if (x == null) ThrowArgumentNullExceptionCore("x")` 只要后面还解引用 x 就整句删掉（UniTask 的入口校验几十处）。
                case SemanticStatement.Throw thrown when SyntheticNoreturn.IsTerminator(thrown):
                    return calls <= 1 && !EndsWithManagedCall(block);
                // 全程序 helper 识别把 raise_null_reference_exception 直接写成了 `throw new NullReferenceException()`：
                // 这是运行时抛出，不是用户构造的异常。把程序里已有的异常对象交给 Raise（il2cpp_codegen_raise_exception(ex)：
                // finally 之后的 RETHROW_IF_UNHANDLED、catch 里的 throw）不标运行时抛出，那是源码的 throw，照一般的 throw 数调用——
                // 否则 finally 异常路那份 `if (d != null) d.Dispose()` 的判空被当成隐式检查删掉（NewManifestUtilsImpl.AddPermission）。
                case SemanticStatement.Throw { RuntimeRaised: true, Value: SemanticExpression.NewObject }:
                    return calls <= 1;
                case SemanticStatement.Throw:
                    return calls == 1;
                case SemanticStatement.Expression expression
                    when IsThrowHelper(expression.Value):
                    return calls == 0;
                case SemanticStatement.Assign assign
                    when IsThrowHelper(assign.Value):
                    return calls == 0;
                case SemanticStatement.Branch branch:
                    current = branch.TargetBlock;
                    break;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>终结符前面那一句是一次解析出来的托管调用（不返回的就是它）。</summary>
    private static bool EndsWithManagedCall(SemanticBlock block) =>
        block.Statements.Length >= 2
        && (block.Statements[^2] switch
        {
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Assign assign => assign.Value,
            _ => null
        }) is SemanticExpression.Call call
        && !IsUnresolvedCall(call);

    private static bool IsThrowHelperStatement(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression expression => IsThrowHelper(expression.Value),
            SemanticStatement.Assign assign => IsThrowHelper(assign.Value),
            _ => false
        };

    private static SemanticExpression Unwrap(
        SemanticExpression condition,
        out bool negated)
    {
        negated = false;
        while (condition is SemanticExpression.Unary { Operator: "!" or "not" } unary)
        {
            negated = !negated;
            condition = unary.Operand;
        }

        return condition;
    }

    private static SemanticExpression Resolve(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var seen = new HashSet<int>();
        while (expression is SemanticExpression.Local local
               && seen.Add(local.Id)
               && assignments.TryGetValue(local.Id, out var value))
        {
            expression = value;
        }

        return expression;
    }

    /// <summary>只被赋值一次的局部才可以代回它的定义式。</summary>
    private static Dictionary<int, SemanticExpression> SingleAssignments(
        SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
            values[local.Id] = assign.Value;
        }

        return values
            .Where(entry => counts[entry.Key] == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }

    /// <summary>
    /// 被当作接收者、下标或实例调用 this 用过的值。形参上的判空和局部一样常见——
    /// 闭包 <c>action =&gt; action.Foo()</c> 的入口就是 <c>if (action == null) throw</c>。
    /// </summary>
    private sealed record Dereferences(HashSet<int> Locals, HashSet<int> Parameters)
    {
        public bool Contains(SemanticExpression value) => value switch
        {
            SemanticExpression.Local local => Locals.Contains(local.Id),
            SemanticExpression.Parameter parameter => Parameters.Contains(parameter.Index),
            _ => false
        };

        public static Dereferences Collect(SemanticMethod method)
        {
            var locals = new HashSet<int>();
            var parameters = new HashSet<int>();
            foreach (var store in method.Blocks
                .SelectMany(block => block.Statements)
                .OfType<SemanticStatement.StoreIntrinsic>()
                .Where(store => IsMemoryAccess(store.Name)))
            {
                Mark(store.Arguments.SelectMany(Expressions), locals, parameters);
            }

            foreach (var expression in method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(Expressions))
            {
                switch (expression)
                {
                    case SemanticExpression.Field { Receiver: { } receiver }:
                        Mark(receiver, locals, parameters);
                        break;
                    case SemanticExpression.Call { Receiver: { } target }:
                        Mark(target, locals, parameters);
                        break;
                    case SemanticExpression.ArrayElement element:
                        Mark(
                            (element.Second is { } trailing ? new[] { element.Array, element.Index, trailing } : [element.Array, element.Index]).SelectMany(Expressions),
                            locals,
                            parameters);
                        break;
                    case SemanticExpression.RuntimeIntrinsic intrinsic
                        when IsMemoryAccess(intrinsic.Name):
                        Mark(intrinsic.Arguments.SelectMany(Expressions), locals, parameters);
                        break;
                    // 实例方法的 this 在没折成 Call 之前是 call.unknown 的第一个实参。
                    // List.Find / Remove 的判空保护的就是它；不算进来，检查会整段留下。
                    case SemanticExpression.RuntimeIntrinsic intrinsic
                        when IsCall(intrinsic.Name) && !intrinsic.Arguments.IsDefaultOrEmpty:
                        Mark(intrinsic.Arguments[0], locals, parameters);
                        break;
                }
            }

            // 抄过去的值被解引用，源也算；`y = (T)x` 同样（CastclassCheckFolding 把 x 上的读都换到了 y 上，x 的判空还在）。
            var copies = method.Blocks
                .SelectMany(block => block.Statements)
                .OfType<SemanticStatement.Assign>()
                .Where(assign => assign is
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.Local or SemanticExpression.Unary { Operator: "cast" or "as", Operand: SemanticExpression.Local or SemanticExpression.Parameter }
                })
                .Select(assign => (
                    Target: ((SemanticExpression.Local)assign.Target).Id,
                    Source: assign.Value is SemanticExpression.Unary cast ? cast.Operand : assign.Value))
                .ToArray();
            for (var round = 0; round < 8; round++)
            {
                var changed = false;
                foreach (var copy in copies)
                {
                    if (locals.Contains(copy.Target)
                        && (copy.Source is SemanticExpression.Local source ? locals.Add(source.Id) : parameters.Add(((SemanticExpression.Parameter)copy.Source).Index)))
                    {
                        changed = true;
                    }
                }

                if (!changed)
                {
                    break;
                }
            }

            return new Dereferences(locals, parameters);
        }

        private static void Mark(
            SemanticExpression expression,
            HashSet<int> locals,
            HashSet<int> parameters) =>
            Mark([expression], locals, parameters);

        private static void Mark(
            IEnumerable<SemanticExpression> expressions,
            HashSet<int> locals,
            HashSet<int> parameters)
        {
            foreach (var expression in expressions)
            {
                switch (expression)
                {
                    case SemanticExpression.Local local:
                        locals.Add(local.Id);
                        break;
                    case SemanticExpression.Parameter parameter:
                        parameters.Add(parameter.Index);
                        break;
                }
            }
        }
    }

    private static bool IsThrowHelper(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Call call => IsUnresolvedCall(call),
            SemanticExpression.RuntimeIntrinsic intrinsic
                when intrinsic.Name.StartsWith("call.", StringComparison.Ordinal) => true,
            _ => false
        };

    private static bool IsUnresolvedCall(SemanticExpression.Call call) =>
        call.Method is null
        || call.DisplayName.Contains("unknown", StringComparison.OrdinalIgnoreCase)
        || call.DisplayName.StartsWith("call.", StringComparison.Ordinal);

    private static bool IsCall(string name) =>
        name.StartsWith("call.", StringComparison.Ordinal);

    /// <summary>
    /// 这个 intrinsic 是不是一次内存访问。名字形如 <c>load.unknown</c>、<c>store.unknown</c>，
    /// 以及带未建模寻址模式时留下的 <c>arm64.ldr</c> 一类。
    /// </summary>
    private static bool IsMemoryAccess(string name) =>
        name.StartsWith("load.", StringComparison.Ordinal)
        || name.StartsWith("store.", StringComparison.Ordinal)
        || name.StartsWith("arm64.ld", StringComparison.Ordinal)
        || name.StartsWith("arm64.st", StringComparison.Ordinal);

    private static IEnumerable<SemanticExpression> Expressions(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                Expressions(assign.Target).Concat(Expressions(assign.Value)),
            SemanticStatement.Expression expression => Expressions(expression.Value),
            SemanticStatement.Return { Value: { } value } => Expressions(value),
            SemanticStatement.Throw thrown => Expressions(thrown.Value),
            SemanticStatement.ConditionalBranch branch => Expressions(branch.Condition),
            SemanticStatement.IndirectBranch branch => Expressions(branch.Target),
            SemanticStatement.StoreIntrinsic store => store.Arguments.SelectMany(Expressions),
            _ => []
        };

    private static IEnumerable<SemanticExpression> Expressions(SemanticExpression expression)
    {
        yield return expression;
        switch (expression)
        {
            case SemanticExpression.Binary binary:
                foreach (var part in Expressions(binary.Left).Concat(Expressions(binary.Right)))
                {
                    yield return part;
                }

                break;
            case SemanticExpression.Unary unary:
                foreach (var part in Expressions(unary.Operand))
                {
                    yield return part;
                }

                break;
            case SemanticExpression.Call call:
                foreach (var part in (call.Receiver is null
                        ? call.Arguments.AsEnumerable()
                        : [call.Receiver, .. call.Arguments])
                    .SelectMany(Expressions))
                {
                    yield return part;
                }

                break;
            case SemanticExpression.NewObject created:
                foreach (var part in created.Arguments.SelectMany(Expressions))
                {
                    yield return part;
                }

                break;
            case SemanticExpression.NewArray created:
                foreach (var part in created.Operands.SelectMany(Expressions))
                {
                    yield return part;
                }

                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var part in intrinsic.Arguments.SelectMany(Expressions))
                {
                    yield return part;
                }

                break;
            case SemanticExpression.Field { Receiver: { } receiver }:
                foreach (var part in Expressions(receiver))
                {
                    yield return part;
                }

                break;
            case SemanticExpression.ArrayElement element:
                foreach (var part in Expressions(element.Array)
                    .Concat(Expressions(element.Index))
                    .Concat(element.Second is { } trailing ? Expressions(trailing) : []))
                {
                    yield return part;
                }

                break;
        }
    }

    private static SemanticMethod Rebuild(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> rewritten) =>
        SemanticReachability.KeepReachable(method, rewritten);

    private static IEnumerable<int> Successors(SemanticBlock block) =>
        SemanticReachability.Successors(block);
}
