using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 值是枚举、局部却按寄存器定成整数的写回枚举。AdsRewardsManager.GetAdsItemState 反编译成
/// <c>int num; if (…) num = 2; else num = (GetAdsValue(id) &lt;= total) ? 1 : 0; return (TaskState)num;</c>，源码按 TaskState 写。
///
/// 整数局部每次出现都在下面这些位置上、流进的枚举位置都是同一个枚举 E（有 metadata 枚举表时以它为准）时定成 E：
/// <list type="bullet">
/// <item>定义（整颗赋值的目标）：值是整数常数、布尔值（发射成 <c>c ? E.a : E.b</c>）、零值 / 占位、本身就是 E 的值、同组的另一个局部；</item>
/// <item>流进 E 的位置：E 返回（含 <c>abi.return_cast</c>）、E 类型目标的整颗赋值、E 形参、到 E 的转换；</item>
/// <item>与整数常数的 <c>==</c> / <c>!=</c>（常数一并定成 E）；整颗赋给同组的另一个局部。</item>
/// </list>
/// 别的出现（运算、下标、整数形参、switch、lambda 里……）都不认。最大不动点：先全收，不满足的逐组剔除；互相赋值的局部一组定，
/// 一组里流进的枚举必须只有一个且至少有一处。定成 E 之后每次读到的位型与原来相同，只是写法换成了枚举。
/// </summary>
public sealed class StructuredEnumLocalTypingPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var returned = EnumOf(context.Semantic.ReturnType, context.Enums);
        var counts = StructuredExpressionWalk.CountLocals(body);
        var candidates = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .Where(group => group.Key < SemanticLocalRenumbering.NestedBase
                && group.All(local => local.Type is TypeConstraint.Integer { Width: > 1, IsCharacter: false }))
            .Select(group => group.Key)
            .ToHashSet();
        Dictionary<int, TypeConstraint.Enum> typed = [];
        while (candidates.Count > 0)
        {
            var checker = new Checker(candidates, returned, context.Enums);
            checker.Block(body);
            typed = [];
            var rejected = new HashSet<int>();
            foreach (var group in checker.Groups())
            {
                var sinks = group.SelectMany(id => checker.Sinks.GetValueOrDefault(id) ?? []).ToList();
                if (sinks.Count == 0
                    || sinks.Select(sink => sink.Type).Distinct().Count() != 1
                    || group.Any(id => checker.Rejected.Contains(id)
                        || !checker.Defined.Contains(id)
                        || checker.Accounted.GetValueOrDefault(id) != counts.GetValueOrDefault(id)))
                {
                    rejected.UnionWith(group);
                    continue;
                }

                foreach (var id in group)
                {
                    typed[id] = sinks[0];
                }
            }

            if (rejected.Count == 0)
            {
                break;
            }

            candidates.ExceptWith(rejected);
            typed = [];
        }

        return typed.Count == 0 ? body : Apply(body, typed);
    }

    /// <summary>枚举类型：<c>Enum</c> 约束（有枚举表时须经它确认，约束上的标记错过：Nullable`1）或枚举表认得的值类型。</summary>
    private static TypeConstraint.Enum? EnumOf(TypeConstraint? type, IEnumMemberNamer? enums) =>
        type switch
        {
            TypeConstraint.Enum { Type: var key } typed when enums is null || enums.IsEnum(key) => typed,
            TypeConstraint.ManagedValue { Type: var key } value when enums?.IsEnum(key) == true =>
                new TypeConstraint.Enum(key, new TypeConstraint.Integer(32, Signedness.Signed, value.Evidence), value.Evidence),
            _ => null
        };

    private static StructuredStatement.Block Apply(StructuredStatement.Block body, IReadOnlyDictionary<int, TypeConstraint.Enum> typed) =>
        StructuredExpressionMap.Map(body, expression => expression switch
        {
            SemanticExpression.Local local when typed.TryGetValue(local.Id, out var type) => local with { Type = type },
            SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Local { Type: TypeConstraint.Enum type } left, Right: SemanticExpression.Constant constant } binary
                when typed.ContainsKey(left.Id) => binary with { Right = constant with { Type = type } },
            SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Constant constant, Right: SemanticExpression.Local { Type: TypeConstraint.Enum type } right } binary
                when typed.ContainsKey(right.Id) => binary with { Left = constant with { Type = type } },
            _ => expression
        });

    /// <summary>
    /// 数候选局部的出现：认得的位置计入 <see cref="Accounted"/>，流进的枚举记进 <see cref="Sinks"/>，同组关系记成边；
    /// 定义的值不认得的记为拒绝。别的出现不计数——与总数对不上就整组剔除。
    /// </summary>
    private sealed class Checker(IReadOnlySet<int> candidates, TypeConstraint.Enum? returned, IEnumMemberNamer? enums)
    {
        private readonly Dictionary<int, List<int>> _links = [];

        public Dictionary<int, int> Accounted { get; } = [];

        public Dictionary<int, List<TypeConstraint.Enum>> Sinks { get; } = [];

        public HashSet<int> Defined { get; } = [];

        public HashSet<int> Rejected { get; } = [];

        /// <summary>互相赋值连起来的候选局部（连通分量）。</summary>
        public IEnumerable<List<int>> Groups()
        {
            var seen = new HashSet<int>();
            foreach (var id in candidates)
            {
                if (!seen.Add(id))
                {
                    continue;
                }

                var group = new List<int>();
                var pending = new Stack<int>([id]);
                while (pending.Count > 0)
                {
                    var current = pending.Pop();
                    group.Add(current);
                    foreach (var next in _links.GetValueOrDefault(current) ?? [])
                    {
                        if (seen.Add(next))
                        {
                            pending.Push(next);
                        }
                    }
                }

                yield return group;
            }
        }

        public void Block(StructuredStatement.Block block)
        {
            foreach (var statement in block.Statements)
            {
                Statement(statement);
            }
        }

        private void Statement(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    Semantic(semantic.Statement);
                    break;
                case StructuredStatement.Block block:
                    Block(block);
                    break;
                case StructuredStatement.If conditional:
                    Scan(conditional.Condition);
                    Block(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Block(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Scan(loop.Condition);
                    Block(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Block(loop.Body);
                    Scan(loop.Condition);
                    break;
                case StructuredStatement.For loop:
                    Semantic(loop.Initializer);
                    Scan(loop.Condition);
                    Semantic(loop.Iterator);
                    Block(loop.Body);
                    break;
                case StructuredStatement.Switch selection:
                    Scan(selection.Selector);
                    foreach (var item in selection.Cases)
                    {
                        Block(item.Body);
                    }

                    Block(selection.Default);
                    break;
                case StructuredStatement.Try guarded:
                    Block(guarded.Body);
                    Block(guarded.Handler);
                    break;
                case StructuredStatement.ForEach loop:
                    Block(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    Block(scope.Body);
                    break;
            }
        }

        private void Semantic(SemanticStatement? statement)
        {
            switch (statement)
            {
                case null:
                    return;
                case SemanticStatement.Assign { Target: SemanticExpression.Local target } assign when candidates.Contains(target.Id):
                    Count(target.Id);
                    Defined.Add(target.Id);
                    Definition(target.Id, assign.Value);
                    return;
                case SemanticStatement.Assign { Value: SemanticExpression.Local source } assign when candidates.Contains(source.Id):
                    foreach (var child in SemanticExpressionWalk.Children(assign.Target))
                    {
                        Scan(child);
                    }

                    if (EnumOf(assign.Target.Type, enums) is { } sink)
                    {
                        Count(source.Id);
                        Sink(source.Id, sink);
                    }

                    return;
                case SemanticStatement.Return { Value: { } value } when returned is not null && Peel(value) is SemanticExpression.Local local && candidates.Contains(local.Id):
                    Count(local.Id);
                    Sink(local.Id, returned);
                    return;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Scan(root);
                    }

                    return;
            }
        }

        /// <summary>定义的值：整数常数、布尔值、零值 / 占位、本身就是枚举的值、同组的局部；别的拒绝。</summary>
        private void Definition(int id, SemanticExpression value)
        {
            var peeled = Peel(value);
            switch (peeled)
            {
                case SemanticExpression.Constant { Value: not (float or double or string or null) }:
                case SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }:
                    return;
                // 两臂都是整数常数的选择（csel 两个立即数）：选出来的是其中一个常数，发射时两臂各按枚举写。
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments:
                    [
                        var condition,
                        SemanticExpression.Constant { Value: not (float or double or string or null or bool) },
                        SemanticExpression.Constant { Value: not (float or double or string or null or bool) }
                    ]
                }:
                    Scan(condition);
                    return;
                case SemanticExpression.Local other when candidates.Contains(other.Id):
                    Count(other.Id);
                    Link(id, other.Id);
                    return;
            }

            if (EnumOf(peeled.Type, enums) is { } source)
            {
                Sink(id, source);
                Scan(peeled);
                return;
            }

            if (IsBoolean(peeled))
            {
                Scan(peeled);
                return;
            }

            Rejected.Add(id);
            Scan(value);
        }

        /// <summary>值位置：往里找候选局部认得的出现（到枚举的转换、枚举形参、与常数的相等比较）。</summary>
        private void Scan(SemanticExpression? expression)
        {
            switch (expression)
            {
                case null:
                    return;
                case SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Local local } cast
                    when candidates.Contains(local.Id) && EnumOf(cast.Type, enums) is { } sink:
                    Count(local.Id);
                    Sink(local.Id, sink);
                    return;
                case SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Local local, Right: SemanticExpression.Constant { Value: not (float or double or string or null) } }
                    when candidates.Contains(local.Id):
                    Count(local.Id);
                    return;
                case SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Constant { Value: not (float or double or string or null) }, Right: SemanticExpression.Local local }
                    when candidates.Contains(local.Id):
                    Count(local.Id);
                    return;
                case SemanticExpression.Call call:
                    Scan(call.Receiver);
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (call.Arguments[index] is SemanticExpression.Local local
                            && candidates.Contains(local.Id)
                            && !call.ParameterTypes.IsDefault
                            && index < call.ParameterTypes.Length
                            && EnumOf(call.ParameterTypes[index], enums) is { } sink)
                        {
                            Count(local.Id);
                            Sink(local.Id, sink);
                        }
                        else
                        {
                            Scan(call.Arguments[index]);
                        }
                    }

                    Scan(call.StructureReturn);
                    return;
                case SemanticExpression.Lambda:
                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        Scan(child);
                    }

                    return;
            }
        }

        private void Count(int id) => Accounted[id] = Accounted.GetValueOrDefault(id) + 1;

        private void Sink(int id, TypeConstraint.Enum type)
        {
            if (!Sinks.TryGetValue(id, out var list))
            {
                Sinks[id] = list = [];
            }

            list.Add(type);
        }

        private void Link(int left, int right)
        {
            foreach (var (from, to) in new[] { (left, right), (right, left) })
            {
                if (!_links.TryGetValue(from, out var list))
                {
                    _links[from] = list = [];
                }

                list.Add(to);
            }
        }

        /// <summary>返回位上的 <c>abi.return_cast</c> 与宽度转换不改变是哪个值。</summary>
        private static SemanticExpression Peel(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } => Peel(inner),
                SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert" } unary => Peel(unary.Operand),
                _ => expression
            };

        private static bool IsBoolean(SemanticExpression expression) =>
            expression.Type is TypeConstraint.Integer { Width: 1 }
            || expression is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "&&" or "||" }
            || expression is SemanticExpression.Unary { Operator: "!" };
    }
}
