using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record ConstantReferenceRetypingResult(SemanticMethod Method, int Retyped);

/// <summary>
/// 托管引用只能是 null 或堆上的对象指针（ECMA-335 的 O 类型，il2cpp 里是 <c>Il2CppObject*</c>）：
/// 只装得到非零整数常量的局部不可能是引用，标成引用的那些出现处降回整数。
///
/// 出 SSA 时合并进同一个局部的几段寿命按 web 拆开以后，各段沿用的是合并时的标注：寄存器 x0 先当
/// 迭代器的 this、后装元素体积 12，拆出来那段只剩 <c>= 12</c> 和在两个局部之间来回的拷贝，
/// 却还标着 <c>ref &lt;AnimateVertexColors&gt;d__11</c>，写出来是 <c>FromPointer&lt;d__11&gt;(12L)</c>。
///
/// 「只装得到非零常量」按拷贝闭包求最大不动点：每次赋值要么是非零整数常量，要么拷自同样只装非零常量的局部。
/// 值类型不动（寄存器里打包的小结构体本来就是整数常量），赋过 0 的不动（那可能是 null）。
///
/// 同理，拷贝闭包里有一次赋值是整数运算的结果（<c>i = i + 1</c>，运算数里没有别的引用）的局部也不可能是引用，
/// 这时赋的 0 就是整数 0：sa Vehicle.GetListOfComponentsNotUsedByRules 的循环计数器 x8 与之前 <c>array[k] = 15</c> 的元素地址
/// 在尾声的 φ 里连成一个 web，拆开后计数器那段还标着 <c>ref Int32[]</c>，写成 <c>for (int[] i = 0L; (int)ToPointer(i) &lt; numExtras; …)</c>。
/// 每次赋值都得是整数常量、整数运算或拷自同类局部（最大不动点），再要求闭包里真有一次整数运算（最小不动点）。
/// </summary>
public static class ConstantReferenceRetyping
{
    public static ConstantReferenceRetypingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        var referenced = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!definitions.TryGetValue(target.Id, out var list))
                {
                    definitions[target.Id] = list = [];
                }

                list.Add(value);
            }

            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                if (local.Type is TypeConstraint.ManagedReference)
                {
                    referenced.Add(local.Id);
                }
            }
        }

        var constant = definitions.Keys.ToHashSet();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var local in constant.ToList())
            {
                var holds = definitions[local].All(value =>
                    SemanticConstants.TryInt64(value, out var bits) ? bits != 0 : value is SemanticExpression.Local { Id: var source } && constant.Contains(source));
                if (!holds)
                {
                    constant.Remove(local);
                    changed = true;
                }
            }
        }

        // 只装得到整数的局部：每次赋值是整数常量、整数运算、返回整数的已解析调用，或拷自同类局部（最大不动点）。
        var integral = definitions.Keys.ToHashSet();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var local in integral.ToList())
            {
                if (!definitions[local].All(value => SemanticConstants.TryInt64(value, out _)
                        || value is SemanticExpression.Local { Id: var source } && integral.Contains(source)
                        || IntegerLeaf(value)
                        || IntegerArithmetic(value, integral)
                        || IntegerCall(value)))
                {
                    integral.Remove(local);
                    changed = true;
                }
            }
        }

        // 其中拷贝闭包里真有一次整数运算的（最小不动点）：只有常量与拷贝的那些仍按上面的规矩，赋过 0 的可能是 null。
        var computed = new HashSet<int>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var local in integral)
            {
                if (!computed.Contains(local)
                    && definitions[local].Any(value => IntegerArithmetic(value, integral)
                        || IntegerCall(value)
                        || value is SemanticExpression.Local { Id: var source } && computed.Contains(source)))
                {
                    computed.Add(local);
                    changed = true;
                }
            }
        }

        // 拷贝两头一起算：`x8#1320 = x8#1354`、`x8#1354 = 1 + x8#1320` 里只要一头有整数运算，另一头也是同一个变量。
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var local in integral)
            {
                if (computed.Contains(local)
                    && definitions[local].OfType<SemanticExpression.Local>().FirstOrDefault(source => integral.Contains(source.Id) && !computed.Contains(source.Id)) is { } copied)
                {
                    computed.Add(copied.Id);
                    changed = true;
                }
            }
        }

        constant.UnionWith(computed);
        constant.IntersectWith(referenced);
        if (constant.Count == 0)
        {
            return new ConstantReferenceRetypingResult(method, 0);
        }

        // 自底向上：局部先降回整数，接着它们的指针加法（运算数里已没有引用）也是整数加法。
        var result = SemanticExpressionMap.Map(method, expression =>
            expression switch
            {
                SemanticExpression.Local { Type: TypeConstraint.ManagedReference } local when constant.Contains(local.Id) =>
                    local with { Type = new TypeConstraint.Integer(64, Signedness.Unknown, local.Type.Evidence) },
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Type: TypeConstraint.ManagedReference, Arguments.Length: 2 } add
                    when add.Arguments.Any(argument => argument is SemanticExpression.Local { Id: var id } && constant.Contains(id))
                        && add.Arguments.SelectMany(SemanticExpressionWalk.All).All(item => item is not { Type: TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef }) =>
                    add with { Type = new TypeConstraint.Integer(64, Signedness.Unknown, add.Type.Evidence) },
                _ => expression
            });
        return new ConstantReferenceRetypingResult(result, constant.Count);
    }

    /// <summary>
    /// 已解析的调用、元数据说它返回整数：调用出来的就是一个整数（AnyRPG AbilityProperties.GetResourceCost 的 <c>AbilityManager.Level</c>，
    /// 接它的局部与 this 并过 web、拆开后还标着 <c>ref AbilityProperties</c>，写成 <c>(int)ToPointer(level)</c>）。
    /// 调用要等虚分派之后才有名字，所以这一趟在虚分派之后再跑一次。
    /// </summary>
    private static bool IntegerCall(SemanticExpression value) =>
        value is SemanticExpression.Call { Method: not null, Type: TypeConstraint.Integer };

    /// <summary>元数据说是整数的形参、字段读：值就是整数（接收者是引用不要紧，读出来的是那个整数字段）。</summary>
    private static bool IntegerLeaf(SemanticExpression value) =>
        value is SemanticExpression.Parameter { Type: TypeConstraint.Integer } or SemanticExpression.Field { Type: TypeConstraint.Integer };

    /// <summary>
    /// 结果标成整数的一元 / 二元运算，运算数里没有标成引用 / byref 的东西——同样只装整数的候选局部除外（它们的引用标注正是要撤的）。
    /// 引用加上偏移（<c>obj + 16</c>）的运算数是真引用，不算。
    /// 降层的指针加法（<c>ptr.add</c>）结果的标注取自运算数：运算数里没有真引用时它就是整数加法，自己身上沿用的引用标注不算数
    /// （DOTween UlongPlugin.SetFrom 的 `fromValue + t.getter()`，getter 的结果与 this 并过 web）。
    /// </summary>
    private static bool IntegerArithmetic(SemanticExpression value, HashSet<int> integral) =>
        (value is SemanticExpression.Binary { Type: TypeConstraint.Integer } or SemanticExpression.Unary { Type: TypeConstraint.Integer }
            && SemanticExpressionWalk.All(value).All(item => NotReference(item, integral))
            || value is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments.Length: 2 } add
            && add.Arguments.SelectMany(SemanticExpressionWalk.All).All(item => NotReference(item, integral)));

    private static bool NotReference(SemanticExpression item, HashSet<int> integral) =>
        item is not { Type: TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef }
        || item is SemanticExpression.Local { Id: var id } && integral.Contains(id);
}
