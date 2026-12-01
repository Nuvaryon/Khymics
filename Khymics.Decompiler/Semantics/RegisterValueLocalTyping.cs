using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RegisterValueLocalTypingResult(SemanticMethod Method, int Retyped);

/// <summary>
/// 通用寄存器里整颗装着的小值类型。AAPCS64 把不超过 8 字节的复合类型按内存布局装进一个 x / w 寄存器（C.12），
/// 承接它的局部按寄存器定成了整数：<c>x21 = new int?(adNetworks.Count)</c> 是一条路，<c>x21 = 0</c>（null 的全零字节像）是另一条，
/// 合起来是 <c>adNetworks?.Count</c>；用到的地方只按字节切它（<c>x21 &gt;&gt;u 32</c> 是 value，<c>x21 &amp; 255</c> 是 hasValue）。
/// 整颗值进了整数局部只能写成 <c>(long)ToPointer(…)</c>，切片也落不到字段上
/// （g3 MediationSDK.Equals 的 <c>adNetworks?.Count != obj2.adNetworks?.Count</c>）。
///
/// 局部的每次赋值都是同一个按字段组成的值类型 T（体积不超过寄存器宽）的一颗值、0（default(T)）或同型候选的拷贝，
/// 每次使用都是对它的切片（整字节右移、截断 / 零扩展、与常数按位与；与常数比较只对 Nullable——它的全零像是 null），
/// 或者整颗交给 / 存进 / 返回成声明为 T 的地方、在它上面调 T 的方法时，定成 T，0 写成 default(T)。
/// 切片随后由 <see cref="RegisterWordFieldFolding"/> 按布局落到字段，Nullable 的 hasValue 测试由结构化阶段收成 HasValue。
/// 有一次赋值或使用认不出就不动；非严格 SSA、入口处可能未定义的局部不按定义定型。判据只用 ABI 与 metadata 布局。
/// </summary>
public static class RegisterValueLocalTyping
{
    public static RegisterValueLocalTypingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new RegisterValueLocalTypingResult(method, 0);
        }

        var definitions = new Dictionary<int, List<SemanticExpression>>();
        var widths = new Dictionary<int, int>();
        var mixed = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            if (target.Type is not TypeConstraint.Integer { Width: 32 or 64 } integer)
            {
                mixed.Add(target.Id);
                continue;
            }

            if (!definitions.TryGetValue(target.Id, out var list))
            {
                definitions[target.Id] = list = [];
            }

            list.Add(value);
            widths[target.Id] = Math.Min(widths.GetValueOrDefault(target.Id, integer.Width), integer.Width);
        }

        if (definitions.Count == 0)
        {
            return new RegisterValueLocalTypingResult(method, 0);
        }

        // 乐观起点：每次赋值都是 0、某个值类型 T 的一颗值，或别的局部的拷贝（T 沿拷贝传过来）。之后只删不加。
        var context = method.Method.DeclaringType;
        var uncovered = DefinitionCoverage.Uncovered(method);
        var candidates = new Dictionary<int, TypeConstraint.ManagedValue?>();
        foreach (var (id, values) in definitions)
        {
            if (mixed.Contains(id) || uncovered.Contains(id))
            {
                continue;
            }

            TypeConstraint.ManagedValue? type = null;
            var held = true;
            foreach (var value in values)
            {
                // 整数局部之间的拷贝等 T 沿拷贝传过来；已定成值类型的局部（`t = new int?(…)`）就是一颗 T。
                if (IsZero(value) || value is SemanticExpression.Local { Id: var source } && definitions.ContainsKey(source))
                {
                    continue;
                }

                if (Image(value.Type, widths[id], lookup, context) is not { } image
                    || type is not null && !TypeConstraintShape.Same(type, image))
                {
                    held = false;
                    break;
                }

                type = image;
            }

            if (held)
            {
                candidates[id] = type;
            }
        }

        while (candidates.Count > 0)
        {
            var changed = PropagateCopies(definitions, candidates);
            foreach (var stray in Strays(method, candidates))
            {
                changed |= candidates.Remove(stray);
            }

            if (changed)
            {
                continue;
            }

            var untyped = candidates.Where(pair => pair.Value is null).Select(pair => pair.Key).ToList();
            if (untyped.Count == 0)
            {
                break;
            }

            foreach (var id in untyped)
            {
                candidates.Remove(id);
            }
        }

        if (candidates.Count == 0)
        {
            return new RegisterValueLocalTypingResult(method, 0);
        }

        var types = candidates.ToDictionary(pair => pair.Key, pair => pair.Value!);
        var retyped = 0;
        SemanticExpression Retype(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.Local local when types.TryGetValue(local.Id, out var type):
                    retyped++;
                    return local with { Type = type };
                // Nullable 的全零像是 null：与 0 比就是与 null 比（常数按 T 定型，发射成 null）。
                case SemanticExpression.Binary { Operator: "==" or "!=" } compare
                    when Held(compare.Left, types) is { } left && IsZero(compare.Right):
                    return compare with { Right = Zero(compare.Right, left) };
                case SemanticExpression.Binary { Operator: "==" or "!=" } compare
                    when Held(compare.Right, types) is { } right && IsZero(compare.Left):
                    return compare with { Left = Zero(compare.Left, right) };
                default:
                    return expression;
            }
        }

        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
                && types.TryGetValue(target.Id, out var type)
                && IsZero(value)
                    ? assign with
                    {
                        Target = target with { Type = type },
                        Value = new SemanticExpression.RuntimeIntrinsic("Default", [], type, value.Evidence)
                    }
                    : SemanticExpressionRewrite.Statement(statement, Retype))]
        }).ToList();
        return new RegisterValueLocalTypingResult(AccessPathFolding.WithBlocks(method, blocks), retyped);
    }

    /// <summary>值类型 T 的一颗值能整颗装进这个宽度的通用寄存器：T 是按字段组成的结构体，体积不超过寄存器。</summary>
    private static TypeConstraint.ManagedValue? Image(TypeConstraint type, int width, IInstanceFieldLookup lookup, TypeKey context) =>
        type is TypeConstraint.ManagedValue { Type: var key } managed
        && ValueImageDecoding.IsAggregate(key, lookup, context)
        && lookup.UnboxedInstanceSize(key, context) is int size
        && size * 8 <= width
            ? managed
            : null;

    /// <summary>拷贝的源头也得是候选、T 一致；T 沿拷贝传给还没定型的候选。</summary>
    private static bool PropagateCopies(
        Dictionary<int, List<SemanticExpression>> definitions,
        Dictionary<int, TypeConstraint.ManagedValue?> candidates)
    {
        var changed = false;
        foreach (var (id, values) in definitions)
        {
            foreach (var value in values)
            {
                if (!candidates.TryGetValue(id, out var type))
                {
                    break;
                }

                if (value is not SemanticExpression.Local { Id: var source } || !definitions.ContainsKey(source))
                {
                    continue;
                }

                if (!candidates.TryGetValue(source, out var copied)
                    || type is not null && copied is not null && !TypeConstraintShape.Same(type, copied))
                {
                    candidates.Remove(id);
                    changed = true;
                    break;
                }

                if (type is null && copied is not null)
                {
                    candidates[id] = copied;
                    changed = true;
                }
            }
        }

        return changed;
    }

    /// <summary>以认不出的方式用到的候选。</summary>
    private static HashSet<int> Strays(SemanticMethod method, IReadOnlyDictionary<int, TypeConstraint.ManagedValue?> candidates)
    {
        var strays = new HashSet<int>();
        void Visit(SemanticExpression expression, SemanticExpression? parent)
        {
            if (expression is SemanticExpression.Local { Id: var id } && candidates.TryGetValue(id, out var type))
            {
                if (parent is null || !Sliced(parent, id, type))
                {
                    strays.Add(id);
                }

                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child, expression);
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                // 拷进同型的候选，或已定成 T 的局部。
                case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local { Id: var copied } }
                    when candidates.TryGetValue(copied, out var type):
                    if (candidates.TryGetValue(target.Id, out var into)
                            ? type is not null && into is not null && !TypeConstraintShape.Same(type, into)
                            : !Declared(target.Type, type))
                    {
                        strays.Add(copied);
                    }

                    continue;
                // 定义的目标位置不是使用。
                case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                    Visit(value, null);
                    continue;
                // 整颗存进声明为 T 的地方（字段、元素）。
                case SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Local { Id: var stored } }
                    when candidates.TryGetValue(stored, out var type):
                    if (!Declared(target.Type, type))
                    {
                        strays.Add(stored);
                    }

                    Visit(target, null);
                    continue;
                case SemanticStatement.Return { Value: SemanticExpression.Local { Id: var returned } }
                    when candidates.TryGetValue(returned, out var type):
                    if (!Declared(method.ReturnType, type))
                    {
                        strays.Add(returned);
                    }

                    continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                Visit(root, null);
            }
        }

        return strays;
    }

    /// <summary>
    /// 候选在 <paramref name="parent"/> 里的这次出现是切片，或整颗交给声明为 T 的形参、当 T 的方法的接收者。
    /// </summary>
    private static bool Sliced(SemanticExpression parent, int id, TypeConstraint.ManagedValue? type) =>
        parent switch
        {
            SemanticExpression.Binary { Operator: ">>u" or ">>", Left: SemanticExpression.Local { Id: var shifted }, Right: var amount } =>
                shifted == id && SemanticConstants.TryInt64(amount, out var bits) && bits is > 0 and < 64 && bits % 8 == 0,
            SemanticExpression.Unary { Operator: "truncate" or "zero_extend" } => true,
            SemanticExpression.Binary { Operator: "&" } mask =>
                IsConstant(mask.Left) != IsConstant(mask.Right),
            // 只有 Nullable 能跟常数比（全零是 null，Nullable<bool> 的 value 是第二个字节）；结构化阶段按 il2cpp 的 NullableHasValue 收。
            SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" } compare =>
                type is { Type: var key }
                && Emit.CSharpTypeRenderer.IsNullable(key)
                && IsConstant(compare.Left) != IsConstant(compare.Right),
            SemanticExpression.Call call =>
                type is not null
                && (call.Receiver is SemanticExpression.Local { Id: var receiver } && receiver == id
                        ? call.Method is { DeclaringType: var owner } && TypeKey.SameDefinition(owner, type.Type)
                        : PassedAsDeclared(call, id, type)),
            _ => false
        };

    private static bool PassedAsDeclared(SemanticExpression.Call call, int id, TypeConstraint.ManagedValue type)
    {
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (call.Arguments[index] is SemanticExpression.Local { Id: var passed }
                && passed == id
                && (index >= call.ParameterTypes.Length || !Declared(call.ParameterTypes[index], type)))
            {
                return false;
            }
        }

        return call.Arguments.Any(argument => argument is SemanticExpression.Local { Id: var passed } && passed == id);
    }

    private static bool Declared(TypeConstraint declared, TypeConstraint.ManagedValue? type) =>
        type is not null && declared is TypeConstraint.ManagedValue managed && TypeConstraintShape.Same(managed, type);

    private static TypeConstraint.ManagedValue? Held(SemanticExpression expression, IReadOnlyDictionary<int, TypeConstraint.ManagedValue> types) =>
        expression is SemanticExpression.Local { Id: var id }
        && types.TryGetValue(id, out var type)
        && Emit.CSharpTypeRenderer.IsNullable(type.Type)
            ? type
            : null;

    private static SemanticExpression Zero(SemanticExpression constant, TypeConstraint.ManagedValue type) =>
        new SemanticExpression.Constant(0L, type, constant.Evidence);

    private static bool IsConstant(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out _);

    private static bool IsZero(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0;
}
