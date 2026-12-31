using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

internal static class StructuredStatementFactory
{
    public static ImmutableArray<StructuredStatement> Payload(ControlFlowNode node)
    {
        var terminator = node.Block.Statements
            .Select((statement, index) => (statement, index))
            .FirstOrDefault(item => IsTerminator(item.statement));
        IEnumerable<SemanticStatement> reachable = terminator.statement is null
            ? node.Block.Statements
            : node.Block.Statements.Take(terminator.index + 1);
        return reachable
            .Where(statement => statement is not SemanticStatement.Branch
                and not SemanticStatement.ConditionalBranch
                and not SemanticStatement.IndirectBranch)
            .Select(statement =>
                (StructuredStatement)new StructuredStatement.Semantic(
                    statement,
                    statement.Evidence))
            .ToImmutableArray();
    }

    public static SemanticStatement? Terminator(SemanticBlock block) =>
        block.Statements.FirstOrDefault(IsTerminator);

    public static bool IsTerminator(SemanticStatement statement) =>
        statement is SemanticStatement.Branch
            or SemanticStatement.ConditionalBranch
            or SemanticStatement.IndirectBranch
            or SemanticStatement.Return
            or SemanticStatement.Throw;

    /// <summary>
    /// 循环体里有没有离开循环的手段（break / goto / return / throw），各种嵌套语句里都算：try 体和 catch 体、foreach、using 也在内。
    /// 归约器拿它挡住「出口被吞掉的 while (true)」。以前循环结构化器和 ControlFlowStructurer 各有一份，都不进 try：
    /// `while (true) { try { …; return list; } catch { … } }` 被当成没有出口的死循环打回（Newtonsoft PopulateList）。
    /// </summary>
    public static bool HasLoopExit(StructuredStatement statement) =>
        HasLoopExit(statement, allowBreak: true);

    private static bool HasLoopExit(StructuredStatement statement, bool allowBreak) =>
        statement switch
        {
            StructuredStatement.Break => allowBreak,
            StructuredStatement.Goto => true,
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => true,
            StructuredStatement.Block block => block.Statements.Any(item => HasLoopExit(item, allowBreak)),
            StructuredStatement.If conditional =>
                HasLoopExit(conditional.Then, allowBreak)
                || (conditional.Else is { } otherwise && HasLoopExit(otherwise, allowBreak)),
            // 嵌套循环和 switch 内部的 break 只跳出内层结构，绝不视为外层循环的出口；
            // 仅其中的 goto / return / throw 才能跳出外层循环。
            StructuredStatement.While loop => HasLoopExit(loop.Body, allowBreak: false),
            StructuredStatement.DoWhile loop => HasLoopExit(loop.Body, allowBreak: false),
            StructuredStatement.For loop => HasLoopExit(loop.Body, allowBreak: false),
            StructuredStatement.ForEach loop => HasLoopExit(loop.Body, allowBreak: false),
            StructuredStatement.Using resource => HasLoopExit(resource.Body, allowBreak),
            StructuredStatement.Switch selection =>
                selection.Cases.Any(item => HasLoopExit(item.Body, allowBreak: false))
                || (selection.Default is { } fallback && HasLoopExit(fallback, allowBreak: false)),
            StructuredStatement.Try guarded =>
                StructuredBlocks.Children(guarded).Any(child => HasLoopExit(child, allowBreak)),
            _ => false
        };

    /// <summary>
    /// 改名拷贝：局部 / 形参原样搬进局部（φ 消解、寄存器搬运）。抄进各臂之后随拷贝合并消失，
    /// 写出来不是一句源码——出口 / 尾巴的抄写预算不算它。
    /// </summary>
    public static bool IsRenamingCopy(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local,
            Value: SemanticExpression.Local or SemanticExpression.Parameter
        };

    public static bool IsVoid(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Void"
        };

    public static StructuredStatement.Block Block(
        IEnumerable<StructuredStatement> statements)
    {
        var items = statements.ToImmutableArray();
        return new StructuredStatement.Block(
            items,
            Union(items.Select(item => item.Evidence)));
    }

    /// <summary>关系运算取反后的运算符。</summary>
    private static readonly Dictionary<string, string> InverseComparisons = new()
    {
        ["=="] = "!=",
        ["!="] = "==",
        ["<"] = ">=",
        [">="] = "<",
        [">"] = "<=",
        ["<="] = ">"
    };

    /// <summary>
    /// 不只是往局部里读值：调用、分配、写字段、写元素、通过按引用变量间接写或读。只读的收尾（<c>ldr x8, [klass, #184]; ldr x0, [x8]</c>）抄进各臂才折得成静态字段，也算不上一段正文。
    /// </summary>
    public static bool HasEffect(SemanticStatement statement)
    {
        if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
        {
            return true;
        }

        if (target.Type is TypeConstraint.ManagedByRef)
        {
            return value is not (SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef });
        }

        return Semantics.EvaluationEffects.AnyObservable(value)
            || HasEvaluatedByRefRead(value)
            || SemanticExpressionWalk.All(value).Any(node =>
                node is SemanticExpression.Field
                    or SemanticExpression.ArrayElement
                    or SemanticExpression.Unary { Operator: "box" or "unbox_any" or "checked_cast" or "*" or "deref" }
                || (node is SemanticExpression.Unary unary && SemanticAliasing.IsMutatingUnary(unary))
                || (node is SemanticExpression.Binary { Operator: "sdiv" or "srem" or "div.un" or "rem.un", Type: not TypeConstraint.Float } binary
                    && binary.Left.Type is not TypeConstraint.Float
                    && binary.Right.Type is not TypeConstraint.Float));
    }

    private static bool HasEvaluatedByRefRead(SemanticExpression expression)
    {
        var stack = new Stack<SemanticExpression>();
        var children = new List<SemanticExpression>(4);
        stack.Push(expression);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            if (current is SemanticExpression.Lambda
                or SemanticExpression.RuntimeIntrinsic { Name: "address_of" })
            {
                continue;
            }

            if (current is SemanticExpression.AddressOf { Target: var addrTarget })
            {
                if (addrTarget is not (SemanticExpression.Local
                    or SemanticExpression.Parameter
                    or SemanticExpression.Field { Receiver: SemanticExpression.Local or SemanticExpression.Parameter }))
                {
                    stack.Push(addrTarget);
                }

                continue;
            }

            if (current is SemanticExpression.Unary unary && SemanticAliasing.IsAddressTakenUnary(unary))
            {
                if (unary.Operand is not (SemanticExpression.Local
                    or SemanticExpression.Parameter
                    or SemanticExpression.Field { Receiver: SemanticExpression.Local or SemanticExpression.Parameter }))
                {
                    stack.Push(unary.Operand);
                }

                continue;
            }

            if (current is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef })
            {
                return true;
            }

            children.Clear();
            children.AddRange(SemanticExpressionWalk.Children(current));
            for (var i = children.Count - 1; i >= 0; i--)
            {
                stack.Push(children[i]);
            }
        }

        return false;
    }

    public static SemanticExpression Negate(SemanticExpression expression) => Negate(expression, distribute: true);

    /// <summary>
    /// <paramref name="distribute"/> 为假时 <c>&amp;&amp;</c> / <c>||</c> 整个包一层 <c>!</c>、不走 De Morgan：要按 <c>!</c> 的多少
    /// 挑极性的调用方（<see cref="IfJoinResugarPass"/> 合并条件后的正条件优先）先这样取反，挑定之后再用
    /// <see cref="DistributeNegations"/> 摊开——先摊开的话，<c>!(a &gt; 0 || b)</c> 成了 <c>a &lt;= 0 &amp;&amp; !b</c>，
    /// 看不出这一侧是被取反过的。
    /// </summary>
    public static SemanticExpression Negate(SemanticExpression expression, bool distribute)
    {
        ArgumentNullException.ThrowIfNull(expression);
        if (expression is SemanticExpression.Unary { Operator: "!" } unary)
        {
            return unary.Operand;
        }

        // 关系运算直接换成相反的运算符：源码里写的是 `i < n`，套一层 `!` 只是把
        // 编译器选择的分支极性摊给读者。浮点（NaN）、Nullable<T>（null 序比较恒为 false）与未知/冲突类型不能反转序比较，
        // 否则 `!(a < b)` 与 `a >= b` 不等价。
        if (expression is SemanticExpression.Binary binary
            && InverseComparisons.TryGetValue(binary.Operator, out var inverted)
            && binary.Left.Type is not TypeConstraint.Float
            && binary.Right.Type is not TypeConstraint.Float
            && (binary.Operator is "==" or "!="
                || CanInvertOrderComparison(binary.Left.Type, binary.Right.Type)))
        {
            return binary with { Operator = inverted };
        }

        if (expression is SemanticExpression.Call call
            && HasComplementaryEqualityOperators(call.Method?.DeclaringType)
            && CSharpOperators.InvertEquality(call) is { } equality)
        {
            return equality;
        }

        var wrapped = new SemanticExpression.Unary(
            "!",
            expression,
            expression.Type,
            expression.Evidence);

        // De Morgan：`!(a || b)` 就是 `!a && !b`，求值次序与短路处都不变。两侧各自按上面的规则取反之后 `!` 不比包一层多时才换，
        // 读出来是源码里的 `x != null && y`，而不是 `!(x == null || !y)`。
        if (distribute && expression is SemanticExpression.Binary { Operator: "&&" or "||" } logical)
        {
            var distributed = logical with
            {
                Operator = logical.Operator == "&&" ? "||" : "&&",
                Left = Negate(logical.Left),
                Right = Negate(logical.Right)
            };
            return Negations(distributed) <= Negations(wrapped) ? distributed : wrapped;
        }

        return wrapped;
    }

    /// <summary>
    /// 表达式里剩下的 <c>!(a || b)</c> / <c>!(a &amp;&amp; b)</c> 按 <see cref="Negate(SemanticExpression)"/> 的 De Morgan 规则摊开
    /// （<c>!</c> 不比包一层多时才摊）。求值次序与短路处不变。
    /// </summary>
    public static SemanticExpression DistributeNegations(SemanticExpression expression) =>
        SemanticExpressionRewrite.Expression(
            expression,
            node => node is SemanticExpression.Unary { Operator: "!", Operand: SemanticExpression.Binary { Operator: "&&" or "||" } logical }
                && Negate(logical) is var distributed
                && distributed is not SemanticExpression.Unary { Operator: "!" }
                    ? distributed
                    : node);

    private static bool CanInvertOrderComparison(TypeConstraint left, TypeConstraint right)
    {
        if (IsForbiddenOrderType(left) || IsForbiddenOrderType(right))
        {
            return false;
        }

        // 至少一侧已证明是整数/指针/非浮点非可空枚举值类型；双侧均为 Unknown 时可能是未定型浮点或 Nullable，绝不翻转。
        return IsOrderedScalar(left) && IsOrderedScalar(right)
            || (left is TypeConstraint.Integer or TypeConstraint.NativePointer && right is TypeConstraint.Unknown)
            || (right is TypeConstraint.Integer or TypeConstraint.NativePointer && left is TypeConstraint.Unknown);
    }

    private static bool IsForbiddenOrderType(TypeConstraint type) =>
        type is TypeConstraint.Float or TypeConstraint.Conflict
        || IsNullableValue(type)
        || (type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" or "Double" or "Half" or "NFloat" } });

    private static bool IsOrderedScalar(TypeConstraint type) =>
        type is TypeConstraint.Integer or TypeConstraint.NativePointer or TypeConstraint.Enum
        || (type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "Char" or "IntPtr" or "UIntPtr" or "Decimal" or "DateTime" or "TimeSpan" or "DateTimeOffset" } });

    private static bool HasComplementaryEqualityOperators(Model.TypeKey? owner) =>
        owner is null
        || owner.Value.Namespace == "System"
            && owner.Value.Name is "String" or "Type" or "Guid" or "Decimal" or "DateTime" or "TimeSpan" or "DateTimeOffset" or "IntPtr" or "UIntPtr"
        || owner.Value.Namespace == "UnityEngine"
            && owner.Value.Name is "Object" or "Vector2" or "Vector3" or "Vector4" or "Quaternion"
                or "Color" or "Color32" or "Vector2Int" or "Vector3Int" or "Rect" or "RectInt" or "Bounds" or "BoundsInt";

    private static bool IsNullableValue(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Nullable`1" or "Nullable" } };

    private static int Negations(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Count(node => node is SemanticExpression.Unary { Operator: "!" });

    public static StructuredStatement SwitchTransfer(
        SwitchStructure jumpTable,
        Func<int, EvidenceSet, StructuredStatement> transfer)
    {
        var attachedDefault = false;
        var cases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>();
        foreach (var (target, items) in GroupCasesByTarget(jumpTable.Cases))
        {
            var evidence = jumpTable.Evidence;
            var matches = ImmutableArray.CreateBuilder<SemanticExpression>(items.Count);
            foreach (var item in items)
            {
                evidence = evidence.Union(item.Evidence).Union(item.Match.Evidence);
                matches.Add(item.Match);
            }

            var includesDefault = jumpTable.DefaultBlock == target;
            attachedDefault |= includesDefault;
            cases.Add(new StructuredStatement.SwitchCase(
                matches.ToImmutable(),
                Block([transfer(target, items[0].Evidence)]),
                evidence,
                includesDefault));
        }

        return new StructuredStatement.Switch(
            jumpTable.Selector,
            cases.ToImmutable(),
            attachedDefault
                ? Block([])
                : Block([transfer(jumpTable.DefaultBlock, jumpTable.Evidence)]),
            jumpTable.Evidence);
    }

    /// <summary>
    /// 同一目标块的 case 合成一组，保持首次出现顺序。C# 里这就是
    /// <c>case 0: case 1: 体</c>，不是每人一条 <c>goto</c>。
    /// </summary>
    public static List<(int Target, List<SwitchCaseStructure> Items)> GroupCasesByTarget(
        ImmutableArray<SwitchCaseStructure> cases)
    {
        var order = new List<int>();
        var groups = new Dictionary<int, List<SwitchCaseStructure>>();
        foreach (var item in cases)
        {
            if (!groups.ContainsKey(item.TargetBlock))
            {
                order.Add(item.TargetBlock);
                groups[item.TargetBlock] = [];
            }

            groups[item.TargetBlock].Add(item);
        }

        return [.. order.Select(target => (target, groups[target]))];
    }

    public static StructuredStatement.Semantic Failure(string reason, EvidenceSet evidence)
    {
        var exceptionType = new TypeKey(
            "System.Private.CoreLib",
            "System",
            "InvalidOperationException");
        var type = new TypeConstraint.ManagedReference(exceptionType, evidence);
        var messageType = new TypeConstraint.ManagedReference(
            new TypeKey("System.Private.CoreLib", "System", "String"),
            evidence);
        var value = new SemanticExpression.NewObject(
            exceptionType,
            [
                new SemanticExpression.Constant(
                    reason,
                    messageType,
                    evidence)
            ],
            type,
            evidence);
        var statement = new SemanticStatement.Throw(value, evidence);
        return new StructuredStatement.Semantic(statement, evidence);
    }

    public static EvidenceSet NodeEvidence(ControlFlowNode node) =>
        Union(node.Block.Statements.Select(statement => statement.Evidence)
            .Append(node.Switch?.Evidence ?? EvidenceSet.Empty));

    /// <summary>
    /// 一次把所有证据收齐再建集合。逐个 <c>Union</c> 每步都要去重 + 九键排序，几千条语句的直线块
    /// （几百个内联的 <c>List.Add</c>）每建一次 Block 就是二次方，几十趟 resugaring 反复重建就跑不完。
    /// </summary>
    private static EvidenceSet Union(IEnumerable<EvidenceSet> sets)
    {
        EvidenceSet? single = null;
        List<EvidenceRef>? items = null;
        foreach (var set in sets)
        {
            if (set.Items.Length == 0)
            {
                continue;
            }

            if (items is null)
            {
                if (single is null)
                {
                    single = set;
                    continue;
                }

                items = new List<EvidenceRef>(single.Items);
            }

            items.AddRange(set.Items);
        }

        if (items is null)
        {
            return single ?? EvidenceSet.Empty;
        }

        return new EvidenceSet(items);
    }
}
