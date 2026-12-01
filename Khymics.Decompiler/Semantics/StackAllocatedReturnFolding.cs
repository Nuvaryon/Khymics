using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record StackAllocatedReturnFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「在栈上构造值类型再返回 default」收成 <c>return new T(arg)</c>。
///
/// 源码 <c>return new PlayerActions(this)</c> 在 il2cpp 里是：往 <c>sp-N</c> 写入
/// <c>this</c>、再调 .ctor、返回值却落在被破坏的寄存器上。发射端只能写出
/// <c>return (T)default</c>。写入栈槽的那个实参就是构造函数的实参。
/// </summary>
public static class StackAllocatedReturnFolding
{
    public static StackAllocatedReturnFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (method.ReturnType is not TypeConstraint.ManagedValue { Type: { } returned }
            || IsVoid(returned))
        {
            return new StackAllocatedReturnFoldingResult(method, 0);
        }

        if (!TryFindCtorArgument(method, out var argument, out var matchedStores))
        {
            return new StackAllocatedReturnFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is not SemanticStatement.Return { Value: { } value }
                    || !IsBrokenReturnPlaceholder(value))
                {
                    continue;
                }

                statements[index] = new SemanticStatement.Return(
                    new SemanticExpression.NewObject(
                        returned,
                        [argument],
                        method.ReturnType,
                        statements[index].Evidence),
                    statements[index].Evidence);
                changed = true;
                folded++;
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
            return new StackAllocatedReturnFoldingResult(method, 0);
        }

        var cleaned = DropMatchedStackCtorStores(
            rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten),
            matchedStores);
        return new StackAllocatedReturnFoldingResult(cleaned, folded);
    }

    /// <summary>
    /// 仅删除本次实际匹配并折入 <c>new T(arg)</c> 的负偏移 <c>sp</c> 构造存储；绝不误删堆上的
    /// <c>store.compound</c> 或任意 <c>call.unknown</c>。
    /// </summary>
    private static SemanticMethod DropMatchedStackCtorStores(
        SemanticMethod method,
        HashSet<SemanticStatement> matchedStores)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements
                .Where(statement => !matchedStores.Contains(statement))
                .ToImmutableArray();
            if (kept.Length != block.Statements.Length)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, kept, block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool TryFindCtorArgument(
        SemanticMethod method,
        out SemanticExpression argument,
        out HashSet<SemanticStatement> matchedStores)
    {
        argument = null!;
        matchedStores = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        SemanticExpression? found = null;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.StoreIntrinsic store
                || !IsNegativeSpStackStore(store, out var value)
                || IsZeroOrBrokenPlaceholder(value))
            {
                continue;
            }

            if (found is not null && !FloatToIntSentinel.SameValue(found, value))
            {
                matchedStores.Clear();
                return false;
            }

            found = value;
            matchedStores.Add(statement);
        }

        if (found is SemanticExpression.Parameter or SemanticExpression.Local)
        {
            argument = found;
            return true;
        }

        matchedStores.Clear();
        return false;
    }

    /// <summary>
    /// 严格限定基址显式源于 <c>sp</c>（<see cref="IsExplicitStackPointer"/>）且偏移为负的栈存储；
    /// 绝不把任意局部或堆指针上的 3 实参 <c>store.compound</c> 错当栈构造溢出。
    /// </summary>
    private static bool IsNegativeSpStackStore(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression value)
    {
        value = null!;
        switch (store.Name, store.Arguments.Length)
        {
            case ("store.unknown", 3)
                when IsExplicitStackPointer(store.Arguments[1])
                    && TryConstant(store.Arguments[2], out var offset)
                    && offset < 0:
                value = store.Arguments[0];
                return true;
            case ("store.compound", 4)
                when IsExplicitStackPointer(store.Arguments[2])
                    && TryConstant(store.Arguments[3], out var offset)
                    && offset < 0:
                value = MeaningfulLane(store.Arguments[0], store.Arguments[1]);
                return value is not null;
            default:
                return false;
        }
    }

    private static SemanticExpression? MeaningfulLane(
        SemanticExpression first,
        SemanticExpression second)
    {
        if (!IsZeroOrBrokenPlaceholder(first))
        {
            return first;
        }

        return IsZeroOrBrokenPlaceholder(second) ? null : second;
    }

    private static bool IsExplicitStackPointer(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Unknown unknown =>
                unknown.Reason.Contains("sp", StringComparison.Ordinal),
            SemanticExpression.Binary { Operator: "+" or "-" } binary =>
                IsExplicitStackPointer(binary.Left) || IsExplicitStackPointer(binary.Right),
            _ => false
        };

    /// <summary>
    /// 只有无法还原的 <see cref="SemanticExpression.Unknown"/>（或外包 <c>abi.return_cast</c>）才是被破坏的占位返回值；
    /// 真正的 <c>return default(T)</c>（<c>Constant(0)</c> / <c>Default</c>）绝不可改写为 <c>return new T(arg)</c>。
    /// </summary>
    private static bool IsBrokenReturnPlaceholder(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Unknown => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "abi.return_cast",
                Arguments: [var inner]
            } => IsBrokenReturnPlaceholder(inner),
            _ => false
        };

    private static bool IsZeroOrBrokenPlaceholder(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Unknown => true,
            SemanticExpression.Constant { Value: null or 0 or 0L or 0UL } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" } => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "abi.return_cast",
                Arguments: [var inner]
            } => IsZeroOrBrokenPlaceholder(inner),
            _ => false
        };

    private static bool IsVoid(TypeKey type) =>
        type.Namespace == "System" && type.Name == "Void";

    private static bool TryConstant(SemanticExpression expression, out long value) =>
        SemanticConstants.TryInt64(expression, out value);
}
