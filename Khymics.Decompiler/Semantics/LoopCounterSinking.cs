using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record LoopCounterSinkingResult(SemanticMethod Method, int Moved);

/// <summary>
/// clang 常把循环计数的 <c>i = i + 1</c> 提到循环体中间：后面还有经游标的读写和游标自己的前进。
/// 夹在中间的访问看到的已经是 i+1，按计数器配下标就会差一。
/// 自增后面紧跟的经游标的写和游标簿记都不读不写计数器：把自增挪到它们后面，语义不变，
/// 访问和游标前进都落到自增之前。块有异常后继时不动（落地块可能读到计数器）。
/// 按元素体积走的字节游标同理（<c>p = arr + off; …; off += 12; str s, [p, #52]</c>：那次写用的还是这一圈的元素）。
/// </summary>
public static class LoopCounterSinking
{
    public static LoopCounterSinkingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var moved = 0;
        // 条件已经折进分支之后还留着的标志局部（`nzcv = i compare n`）没人读，不算用了计数器。
        var read = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.All(statement))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        foreach (var block in method.Blocks)
        {
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                continue;
            }

            var statements = block.Statements.ToList();
            var changed = false;
            // 每句自增最多挪一次；只有步长 1 的计数器才越过别的步进（游标前进），游标前进之间不换先后。
            var settled = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
            for (var index = 0; index < statements.Count; index++)
            {
                if (settled.Contains(statements[index]) || !IsCounterStep(statements[index], out var counter))
                {
                    continue;
                }

                var step = statements[index];
                settled.Add(step);
                var target = index;
                while (target + 1 < statements.Count
                    && (IsUnreadFlags(statements[target + 1], read)
                        || IsCursorTraffic(statements[target + 1])
                        && (!IsCounterStep(statements[target + 1], out _) || IsUnitStep(step) && !IsUnitStep(statements[target + 1]))
                        && !Mentions(statements[target + 1], counter)))
                {
                    target++;
                }

                if (target == index)
                {
                    continue;
                }

                statements.RemoveAt(index);
                statements.Insert(target, step);
                index--;
                changed = true;
                moved++;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutableArray(), block.ExceptionSuccessors);
            }
        }

        return moved == 0
            ? new LoopCounterSinkingResult(method, 0)
            : new LoopCounterSinkingResult(SemanticReachability.KeepReachable(method, rewritten), moved);
    }

    private static bool IsUnreadFlags(SemanticStatement statement, HashSet<int> read) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local { PreferredName: "nzcv", Id: var flags } } && !read.Contains(flags);

    /// <summary>
    /// <c>i = i + k</c> / <c>i = k + i</c> / <c>i = i - k</c>，k 是非零常数：往下数的计数器也是计数器
    /// （trench LTUtility.reverse 两端对换，右端下标 <c>sub x8, x8, #1</c> 夹在右端那两次经游标的写前面）。
    /// </summary>
    private static bool IsCounterStep(SemanticStatement statement, out int counter)
    {
        counter = 0;
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: SemanticExpression.Binary { Operator: "+" or "-" } step
            })
        {
            return false;
        }

        var stepsItself = step.Left is SemanticExpression.Local left && left.Id == target.Id && IsStep(step.Right)
            || step.Operator == "+" && step.Right is SemanticExpression.Local right && right.Id == target.Id && IsStep(step.Left);
        counter = target.Id;
        return stepsItself;
    }

    private static bool IsStep(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value != 0;

    /// <summary>循环计数器（步长 ±1）。</summary>
    private static bool IsUnitStep(SemanticStatement statement) =>
        IsCounterStep(statement, out _)
        && statement is SemanticStatement.Assign { Value: SemanticExpression.Binary step }
        && (SemanticConstants.TryInt64(step.Left, out var left) && Math.Abs(left) == 1
            || SemanticConstants.TryInt64(step.Right, out var right) && Math.Abs(right) == 1);

    /// <summary>
    /// 只越过经游标的写和游标簿记（地址加减、回写）：别的语句（调用、浮点运算、上界重读）留在原位，
    /// 不改动循环轮转后的形状。
    /// </summary>
    private static bool IsCursorTraffic(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.StoreIntrinsic store => !store.Arguments.SelectMany(SemanticExpressionWalk.All).Any(IsCall),
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } => IsAddressArithmetic(value),
            _ => false
        };

    private static bool IsAddressArithmetic(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback } intrinsic =>
                intrinsic.Arguments.All(argument => argument is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant or SemanticExpression.Field),
            SemanticExpression.Binary { Operator: "+" or "-" } binary =>
                binary.Left is SemanticExpression.Local or SemanticExpression.Constant
                && binary.Right is SemanticExpression.Local or SemanticExpression.Constant,
            _ => false
        };

    private static bool IsCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call or SemanticExpression.NewObject
        || expression is SemanticExpression.RuntimeIntrinsic intrinsic && intrinsic.Name.StartsWith("call.", StringComparison.Ordinal);

    private static bool Mentions(SemanticStatement statement, int local) =>
        SemanticExpressionWalk.All(statement).Any(expression => expression is SemanticExpression.Local candidate && candidate.Id == local);
}
