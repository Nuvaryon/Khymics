using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 纯值函数的模板：被调方自己的体只有一块，单赋值局部代进 return 的值之后，值只读形参（及其逐层字段）与常量、做浮点算术和纯数学函数（<c>Mathf.Min</c>）。
/// 返回值是向量（<see cref="Names"/> 是它的布局字段，按偏移排）时各分量一式，平凡构造的实参、对象初始化器的成员（缺的是 0）、
/// 声明的逐分量运算符（<c>op_Addition</c> 等）都按分量展开；返回值是标量时只有一式，<see cref="Names"/> 为空。
/// </summary>
public sealed record ValueFunctionTemplate(
    MethodKey Method,
    ImmutableArray<SemanticExpression.Parameter> Parameters,
    TypeConstraint Returns,
    ImmutableArray<string> Names,
    ImmutableArray<SemanticExpression> Components);

/// <summary>调用方可以写回的纯值函数模板：声明在 <c>owner</c> 上的静态方法（按元数据界定，不按名字）。</summary>
public interface IValueFunctionTemplates
{
    IReadOnlyList<ValueFunctionTemplate> Functions(MethodKey caller, TypeKey owner);
}

/// <summary>
/// 由反内联的事实给出模板：候选是 <see cref="ICalleeOutliningFacts.StaticFunctions"/>，体是同一会话按地址缓存的提升结果，
/// 每个方法只抽一次。抽不出模板（多块、有调用 / 存储、读形参以外的东西）的方法不出现。
/// </summary>
public sealed class ValueFunctionTemplates(
    ICalleeOutliningFacts facts,
    IInstanceFieldLookup fields,
    ITrivialConstructorLookup constructors,
    ConcurrentDictionary<ulong, ValueFunctionTemplate?>? sharedTemplates = null) : IValueFunctionTemplates
{
    private readonly ConcurrentDictionary<ulong, ValueFunctionTemplate?> _templates = sharedTemplates ?? new();

    public IReadOnlyList<ValueFunctionTemplate> Functions(MethodKey caller, TypeKey owner)
    {
        var result = new List<ValueFunctionTemplate>();
        foreach (var candidate in facts.StaticFunctions(caller, owner).Concat(facts.ValueMethods(caller, owner)))
        {
            if (!_templates.TryGetValue(candidate.Address, out var template))
            {
                template = facts.MayBeValueFunctionTemplate(candidate) && facts.Body(candidate) is { } body
                    ? Extract(body, candidate.Method, fields, constructors)
                    : null;
                _templates[candidate.Address] = template;
            }

            if (template is not null)
            {
                result.Add(template);
            }
        }

        return result;
    }

    /// <summary>从静态方法的提升体抽模板；抽不出时为 null。<paramref name="method"/> 是写回调用用的方法键。</summary>
    public static ValueFunctionTemplate? Extract(
        SemanticMethod body,
        MethodKey method,
        IInstanceFieldLookup fields,
        ITrivialConstructorLookup constructors)
    {
        ArgumentNullException.ThrowIfNull(body);
        if (body.Blocks.Count != 1)
        {
            return null;
        }

        var definitions = new Dictionary<int, SemanticExpression>();
        SemanticExpression Substitute(SemanticExpression expression) =>
            SemanticExpressionMap.Map(expression, node =>
                node is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var value) ? value : node);

        SemanticExpression? returned = null;
        // 逐字段写一颗局部再返回（`m.m00 = …; … return m;`：Matrix4x4.Rotate 这种没有逐字段构造器的类型）。
        var fieldWrites = new Dictionary<int, Dictionary<string, SemanticExpression>>();
        foreach (var statement in body.Blocks[0].Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } when !definitions.ContainsKey(local.Id):
                    definitions[local.Id] = Substitute(value);
                    continue;
                case SemanticStatement.Assign { Target: SemanticExpression.Field { IsStatic: false, Key: var written, Receiver: SemanticExpression.Local { Id: var owner } }, Value: var value }:
                    if (!fieldWrites.TryGetValue(owner, out var writes))
                    {
                        fieldWrites[owner] = writes = [];
                    }

                    writes[written.Name] = Substitute(value);
                    continue;
                case SemanticStatement.Return { Value: SemanticExpression.Local { Id: var result } } when fieldWrites.TryGetValue(result, out var members):
                    return FieldwiseTemplate(body, method, members, fields);
                case SemanticStatement.Return { Value: { } value }:
                    returned = Substitute(value);
                    break;
                default:
                    return null;
            }

            break;
        }

        if (returned is null)
        {
            return null;
        }

        // 标量模板要有向量结构才有区分度：根是一次运算、读到向量形参的字段（Vector3.SqrMagnitude 一类）。
        // 恒等（Linear(t) => t）、只对标量做一两次运算的小函数（Square(x) => x * x）会套住调用方里随手写的同形式子，不当模板。
        if (body.ReturnType is TypeConstraint.Float)
        {
            return Arithmetic(returned)
                && returned is SemanticExpression.Binary or SemanticExpression.Unary
                && SemanticExpressionWalk.All(returned).Any(node => node is SemanticExpression.Field
                {
                    Receiver: SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedReference }
                })
                    ? new ValueFunctionTemplate(method, ParametersOf(body), body.ReturnType, [], [returned])
                    : null;
        }

        if (body.ReturnType is not TypeConstraint.ManagedValue { Type: var type }
            || Layout(type, fields, constructors) is not var (names, scalar))
        {
            return null;
        }

        // 至少一个分量里有运算：只是搬字段 / 实参的（恒等、工厂、Flatten 一类）会套住调用方里随手写的构造。
        var components = names.Select(name => Component(returned, type, names, scalar, name)).ToArray();
        return components.All(component => component is not null && Arithmetic(component))
            && components.Any(component => component is SemanticExpression.Binary or SemanticExpression.Unary or SemanticExpression.Call)
            ? new ValueFunctionTemplate(method, ParametersOf(body), body.ReturnType, names, [.. components.Select(component => component!)])
            : null;
    }

    /// <summary>形参表；实例方法的接收者排在最前（序号 -1，写回时是调用的接收者）。</summary>
    private static ImmutableArray<SemanticExpression.Parameter> ParametersOf(SemanticMethod body) =>
        body.IsStatic
            ? body.Parameters
            : body.Parameters.Insert(
                0,
                new SemanticExpression.Parameter(
                    -1,
                    "this",
                    new TypeConstraint.ManagedValue(body.Method.DeclaringType, body.Blocks[0].Statements[0].Evidence),
                    body.Blocks[0].Statements[0].Evidence));

    /// <summary>逐字段写出的返回值：字段全是同宽浮点，没写的是 0，至少一个字段是算出来的。</summary>
    private static ValueFunctionTemplate? FieldwiseTemplate(
        SemanticMethod body,
        MethodKey method,
        Dictionary<string, SemanticExpression> members,
        IInstanceFieldLookup fields)
    {
        if (body.ReturnType is not TypeConstraint.ManagedValue { Type: var type }
            || FloatFields(type, fields) is not var (names, scalar))
        {
            return null;
        }

        var components = names
            .Select(name => members.TryGetValue(name, out var value) ? value : new SemanticExpression.Constant(0f, scalar, body.Blocks[0].Statements[0].Evidence))
            .ToImmutableArray();
        return components.All(Arithmetic)
            && components.Any(component => component is SemanticExpression.Binary or SemanticExpression.Unary or SemanticExpression.Call)
                ? new ValueFunctionTemplate(method, ParametersOf(body), body.ReturnType, names, components)
                : null;
    }

    /// <summary>值类型的实例字段全是同宽浮点时，按偏移排的字段名与分量类型。</summary>
    internal static (ImmutableArray<string> Names, TypeConstraint.Float Scalar)? FloatFields(TypeKey type, IInstanceFieldLookup fields) =>
        fields.ValueTypeInstanceFields(type, type) is { Length: >= 2 } layout
        && layout.All(field => field.Type is TypeConstraint.Float)
        && layout.Select(field => ((TypeConstraint.Float)field.Type).Width).Distinct().Count() == 1
            ? (layout.OrderBy(field => field.Offset).Select(field => field.Key.Name).ToImmutableArray(), (TypeConstraint.Float)layout[0].Type)
            : null;

    /// <summary>值类型、实例字段全是同宽浮点、有按布局顺序逐个写它们的平凡构造器时，按偏移排的字段名与分量类型。</summary>
    internal static (ImmutableArray<string> Names, TypeConstraint.Float Scalar)? Layout(
        TypeKey type,
        IInstanceFieldLookup fields,
        ITrivialConstructorLookup constructors)
    {
        if (fields.ValueTypeInstanceFields(type, type) is not { Length: >= 2 } layout
            || !layout.All(field => field.Type is TypeConstraint.Float)
            || layout.Select(field => ((TypeConstraint.Float)field.Type).Width).Distinct().Count() != 1)
        {
            return null;
        }

        var ordered = layout.OrderBy(field => field.Offset).Select(field => field.Key.Name).ToImmutableArray();
        return constructors.TrivialConstructorFields(type, layout.Length) is { } assigned
            && assigned.Select(field => field.Name).SequenceEqual(ordered)
                ? (ordered, (TypeConstraint.Float)layout[0].Type)
                : null;
    }

    /// <summary>向量值 <paramref name="value"/> 的 <paramref name="name"/> 分量；不认得的形状为 null。</summary>
    private static SemanticExpression? Component(
        SemanticExpression value,
        TypeKey type,
        ImmutableArray<string> names,
        TypeConstraint.Float scalar,
        string name)
    {
        SemanticExpression Read(SemanticExpression owner) =>
            new SemanticExpression.Field(new FieldKey(type, name), owner, false, scalar, owner.Evidence);

        SemanticExpression? Of(SemanticExpression operand) => Component(operand, type, names, scalar, name);

        // 对象初始化器没写到的成员是 0（值类型从零开始）。
        SemanticExpression Member(ImmutableArray<FieldKey> members, ImmutableArray<SemanticExpression> arguments)
        {
            for (var at = 0; at < members.Length; at++)
            {
                if (members[at].Name == name)
                {
                    return arguments[at];
                }
            }

            return new SemanticExpression.Constant(0f, scalar, value.Evidence);
        }

        SemanticExpression? Binary(string op, SemanticExpression? left, SemanticExpression? right) =>
            left is null || right is null ? null : new SemanticExpression.Binary(op, left, right, left.Type, value.Evidence);

        bool Vector(SemanticExpression operand) => operand.Type is TypeConstraint.ManagedValue { Type: var owner } && TypeKey.SameDefinition(owner, type);

        return value switch
        {
            SemanticExpression.NewObject { Members.IsDefault: true, Arguments: var arguments } created
                when TypeKey.SameDefinition(created.ObjectType, type) && arguments.Length == names.Length => arguments[names.IndexOf(name)],
            SemanticExpression.NewObject { Members: { IsDefault: false } members, Arguments: var arguments } created
                when TypeKey.SameDefinition(created.ObjectType, type) => Member(members, arguments),
            SemanticExpression.Parameter or SemanticExpression.Field when Vector(value) => Read(value),
            SemanticExpression.Call { Method.Name: "op_Addition", Arguments: [var left, var right] } when Vector(value) => Binary("+f", Of(left), Of(right)),
            SemanticExpression.Call { Method.Name: "op_Subtraction", Arguments: [var left, var right] } when Vector(value) => Binary("-f", Of(left), Of(right)),
            SemanticExpression.Call { Method.Name: "op_UnaryNegation", Arguments: [var operand] } when Vector(value) && Of(operand) is { } negated =>
                new SemanticExpression.Unary("-", negated, negated.Type, value.Evidence),
            SemanticExpression.Call { Method.Name: "op_Multiply", Arguments: [var left, var right] } when Vector(value) =>
                Vector(left) ? Binary("*f", Of(left), right) : Binary("*f", left, Of(right)),
            SemanticExpression.Call { Method.Name: "op_Division", Arguments: [var left, var right] } when Vector(value) && Vector(left) =>
                Binary("/f", Of(left), right),
            _ => null
        };
    }

    /// <summary>只读形参（逐层字段）与常量、做浮点四则与取负。</summary>
    private static bool Arithmetic(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Parameter => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => receiver is SemanticExpression.Parameter
                || receiver is SemanticExpression.Field && Arithmetic(receiver),
            SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } binary => Arithmetic(binary.Left) && Arithmetic(binary.Right),
            SemanticExpression.Unary { Operator: "-" } unary => Arithmetic(unary.Operand),
            SemanticExpression.Call math when IsMath(math) => math.Arguments.All(Arithmetic),
            _ => false
        };

    /// <summary>纯数学函数（<c>Vector3.Min</c> 的体就是三次 <c>Mathf.Min</c>）：只看实参、没有副作用。</summary>
    internal static bool IsMath(SemanticExpression.Call call) =>
        call is { Receiver: null, Method: { DeclaringType: { Name: "Mathf" or "Math" or "MathF" } owner, Name: "Min" or "Max" or "Abs" or "Sqrt" or "Sign" or "Clamp" or "Clamp01" } }
        && owner.Namespace is "UnityEngine" or "System";
}
