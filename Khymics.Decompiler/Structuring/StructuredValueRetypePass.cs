using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 值类型局部按用法定型。栈着色共用的栈槽被帧变量恢复按其中一种结构体定型：PathfindingArrowHandler 拆出来的那张网装的是方向
/// （x / y / z 三个字段写，当 LookRotation 的 Vector3 实参），局部却是 Quaternion，发射成
/// <c>quaternion.x = …; LookRotation(in (Vector3)quaternion, …)</c>。
/// <para>
/// 一个值类型局部（拆网之后的每一张）若：整值只当同一个值类型 U 的形参用（按值或按引用）；整颗赋给它的只有零值；
/// 读写的每个字段按布局（相对值起点的位移、类型）都对得上 U 的一个字段——它就是 U：同一块存储、同样的位，只是换个类型读。
/// 字段对应按 metadata 布局（<see cref="IInstanceFieldLookup.ValueTypeInstanceFields"/>），不按名字。别的用法（返回、赋给别处、
/// 当接收者调用 T 的方法、比较……）一处就不动。
/// </para>
/// </summary>
public sealed class StructuredValueRetypePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.FieldLookup is not { } lookup)
        {
            return body;
        }

        var locals = Locals(body);
        if (locals.Count == 0)
        {
            return body;
        }

        // 每次出现一个独立对象，才能按出现处核对「这一处是哪种用法」。
        body = StructuredExpressionMap.Map(body, expression =>
            expression is SemanticExpression.Local local && locals.ContainsKey(local.Id) ? local with { } : expression);
        var usages = new Dictionary<int, Usage>();
        foreach (var id in locals.Keys)
        {
            usages[id] = new Usage();
        }

        foreach (var expression in StructuredExpressionWalk.All(body))
        {
            Classify(expression, usages);
        }

        foreach (var statement in Assignments(body))
        {
            if (statement.Target is SemanticExpression.Local target && usages.TryGetValue(target.Id, out var usage))
            {
                usage.Accounted.Add(target);
                usage.ZeroOnly &= statement.Value is SemanticExpression.RuntimeIntrinsic { Name: "Default" };
            }
        }

        var plans = new Dictionary<int, Plan>();
        foreach (var (id, type) in locals)
        {
            var usage = usages[id];
            var occurrences = StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>().Where(local => local.Id == id);
            // 用法就是它自己的类型：不用换。换了只是把类型键换一种拼法（形参上的嵌套类型写全了外层），后面按类型认对象初始化的趟就认不出了。
            if (!usage.ZeroOnly
                || usage.Target is not { } target
                || SameInstantiation(target, type.Type)
                || occurrences.Any(local => !usage.Accounted.Contains(local))
                || Map(type.Type, target, usage.Fields, lookup) is not { } fields)
            {
                continue;
            }

            plans[id] = new Plan(new TypeConstraint.ManagedValue(target, type.Evidence), fields);
        }

        return plans.Count == 0 ? body : Apply(body, plans);
    }

    private sealed class Usage
    {
        public HashSet<SemanticExpression.Local> Accounted { get; } = new(ReferenceEqualityComparer.Instance);

        public HashSet<FieldKey> Fields { get; } = new(FieldKey.ByDeclaringAndName);

        /// <summary>整值当实参时形参的值类型；对不上同一个时为 null 且 <see cref="Conflicted"/>。</summary>
        public TypeKey? Target { get; private set; }

        public bool Conflicted { get; private set; }

        public bool ZeroOnly { get; set; } = true;

        public void Argument(TypeKey? parameter)
        {
            if (Conflicted)
            {
                return;
            }

            if (parameter is not { } key || Target is { } known && !SameInstantiation(known, key))
            {
                Conflicted = true;
                Target = null;
                ZeroOnly = false;
                return;
            }

            Target = key;
        }
    }

    private static bool SameInstantiation(TypeKey left, TypeKey right)
    {
        if (!TypeKey.SameDefinition(left, right))
        {
            return false;
        }

        if (left.Arguments.IsDefaultOrEmpty || right.Arguments.IsDefaultOrEmpty)
        {
            return true;
        }

        if (left.Arguments.Length != right.Arguments.Length)
        {
            return false;
        }

        for (var i = 0; i < left.Arguments.Length; i++)
        {
            if (!SameInstantiation(left.Arguments[i], right.Arguments[i]))
            {
                return false;
            }
        }

        return true;
    }

    private sealed record Plan(TypeConstraint.ManagedValue Type, IReadOnlyDictionary<FieldKey, ValueTypeField> Fields);

    /// <summary>出现处都是同一个 ManagedValue 的局部（不在 foreach / using / catch 的声明里、不被 lambda 捕获）。</summary>
    private static Dictionary<int, TypeConstraint.ManagedValue> Locals(StructuredStatement.Block body)
    {
        var types = new Dictionary<int, TypeConstraint.ManagedValue?>();
        foreach (var local in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>())
        {
            var type = local.Type as TypeConstraint.ManagedValue;
            types[local.Id] = types.TryGetValue(local.Id, out var seen)
                ? seen is not null && type is not null && SameInstantiation(seen.Type, type.Type) ? seen : null
                : type;
        }

        var excluded = new HashSet<int>();
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            excluded.UnionWith(SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Select(local => local.Id));
        }

        foreach (var statement in Statements(body))
        {
            switch (statement)
            {
                case StructuredStatement.ForEach { Item: { } item }:
                    excluded.Add(item.Id);
                    break;
                case StructuredStatement.Using scope:
                    excluded.Add(scope.Resource.Id);
                    break;
                case StructuredStatement.Try { Exception: { } exception }:
                    excluded.Add(exception.Id);
                    break;
            }
        }

        return types
            .Where(pair => pair.Value is not null && !excluded.Contains(pair.Key))
            .ToDictionary(pair => pair.Key, pair => pair.Value!);
    }

    /// <summary>一处出现的用法：字段的接收者、实参（按形参的值类型）；其余由调用方核对「没被认领」。</summary>
    private static void Classify(SemanticExpression expression, Dictionary<int, Usage> usages)
    {
        switch (expression)
        {
            case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local receiver } field
                when usages.TryGetValue(receiver.Id, out var usage):
                usage.Accounted.Add(receiver);
                usage.Fields.Add(field.Key);
                break;
            case SemanticExpression.Call call:
                Arguments(call.Arguments, call.ParameterTypes, usages);
                break;
            case SemanticExpression.NewObject created:
                Arguments(created.Arguments, created.ParameterTypes, usages);
                break;
        }
    }

    private static void Arguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameters,
        Dictionary<int, Usage> usages)
    {
        for (var index = 0; index < arguments.Length; index++)
        {
            if (arguments[index] is not SemanticExpression.Local local || !usages.TryGetValue(local.Id, out var usage))
            {
                continue;
            }

            usage.Accounted.Add(local);
            var parameter = !parameters.IsDefaultOrEmpty && index < parameters.Length ? parameters[index] : null;
            usage.Argument(parameter switch
            {
                TypeConstraint.ManagedValue value => value.Type,
                TypeConstraint.ManagedByRef { Type: { } referenced, Direction: not ByRefDirection.Out } => referenced,
                _ => null
            });
        }
    }

    /// <summary>T 上读写过的每个字段，在 U 里找相对位移相同、类型相同的那个。</summary>
    private static IReadOnlyDictionary<FieldKey, ValueTypeField>? Map(
        TypeKey from,
        TypeKey to,
        IReadOnlySet<FieldKey> used,
        IInstanceFieldLookup lookup)
    {
        if (lookup.ValueTypeInstanceFields(from) is not { } source || lookup.ValueTypeInstanceFields(to) is not { } target)
        {
            return null;
        }

        var map = new Dictionary<FieldKey, ValueTypeField>(FieldKey.ByDeclaringAndName);
        foreach (var key in used)
        {
            if (source.FirstOrDefault(field => string.Equals(field.Key.Name, key.Name, StringComparison.Ordinal)) is not { } own
                || target.FirstOrDefault(field => field.Offset == own.Offset && TypeConstraintShape.Same(field.Type, own.Type)) is not { } counterpart)
            {
                return null;
            }

            map[key] = counterpart;
        }

        return map;
    }

    private static StructuredStatement.Block Apply(StructuredStatement.Block body, IReadOnlyDictionary<int, Plan> plans)
    {
        var mapped = StructuredExpressionMap.Map(body, expression =>
            expression switch
            {
                SemanticExpression.Local local when plans.TryGetValue(local.Id, out var plan) => local with { Type = plan.Type },
                SemanticExpression.Field { Receiver: SemanticExpression.Local receiver } field
                    when plans.TryGetValue(receiver.Id, out var plan) && plan.Fields.TryGetValue(field.Key, out var counterpart) =>
                    field with { Key = counterpart.Key, Type = counterpart.Type },
                _ => expression
            });

        // 赋给它的零值跟着换类型。
        return new ZeroRetyper(plans).Block(mapped);
    }

    private sealed class ZeroRetyper(IReadOnlyDictionary<int, Plan> plans)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block) =>
            block with { Statements = [.. block.Statements.Select(Statement)] };

        private StructuredStatement Statement(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } semantic => semantic with { Statement = Assign(assign) },
                StructuredStatement.Block block => Block(block),
                StructuredStatement.If conditional => conditional with
                {
                    Then = Block(conditional.Then),
                    Else = conditional.Else is { } otherwise ? Block(otherwise) : null
                },
                StructuredStatement.While loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.For loop => loop with { Initializer = Assign(loop.Initializer), Iterator = Assign(loop.Iterator), Body = Block(loop.Body) },
                StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.Using scope => scope with { Body = Block(scope.Body) },
                StructuredStatement.Switch selection => selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body) })],
                    Default = Block(selection.Default)
                },
                StructuredStatement.Try guarded => guarded with { Body = Block(guarded.Body), Handler = Block(guarded.Handler) },
                _ => statement
            };

        private SemanticStatement.Assign Assign(SemanticStatement.Assign assign) =>
            assign is { Target: SemanticExpression.Local target, Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" } zero }
            && plans.TryGetValue(target.Id, out var plan)
                ? assign with { Value = zero with { Type = plan.Type } }
                : assign;
    }

    private static IEnumerable<SemanticStatement.Assign> Assignments(StructuredStatement statement) =>
        Statements(statement).SelectMany(item => item switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } => [assign],
            StructuredStatement.For loop => new[] { loop.Initializer, loop.Iterator },
            _ => []
        });

    private static IEnumerable<StructuredStatement> Statements(StructuredStatement statement)
    {
        yield return statement;
        IEnumerable<StructuredStatement> children = statement switch
        {
            StructuredStatement.Block block => block.Statements,
            StructuredStatement.If conditional => conditional.Else is { } otherwise ? [conditional.Then, otherwise] : [conditional.Then],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Using scope => [scope.Body],
            StructuredStatement.Switch selection => selection.Cases.Select(item => (StructuredStatement)item.Body).Append(selection.Default),
            StructuredStatement.Try guarded => [guarded.Body, guarded.Handler],
            _ => []
        };
        foreach (var child in children.SelectMany(Statements))
        {
            yield return child;
        }
    }
}
