using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 寄存器局部的几路定义要么是同一种小值类型的一颗值，要么是 0：<c>x1 = t（Nullable&lt;bool&gt;）</c> / <c>x1 = 0</c>（<c>mov w1, wzr</c>）。
/// 这个局部就是那种值类型，0 那一路是 <c>default</c>。按寄存器宽定成整数的话，用它的地方（形参 <c>bool?</c>）就只能写成指针转换。
/// 某一路是另一颗寄存器局部、而那颗的每一路也都是这种值或 0（φ 消解在汇合处放的拷贝，`w20 = t; …; w20' = w20`）时同样算：
/// 按不动点求，链上整串一起定型。以前只看直接的值，跳转表 case 边进了语义层之后两条路真的在共享尾巴汇合（Newtonsoft JsonTextReader
/// 的 DoReadAsBooleanAsync：`SetResult(65535 &amp; x20)`，x20 的一路是 `x20' = t（bool?）`），整串留成 int，十几处 <c>FromPointer&lt;bool?&gt;</c>。
/// 单一定义的拷贝只在它流进被定型的汇合局部时一起定型（它自己的整数用法不归这里管）。
/// </summary>
public static class RegisterValuePhiTyping
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = IntegerConflictWebs(method);
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        foreach (var assign in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.Assign>())
        {
            if (assign.Target is SemanticExpression.Local { Type: TypeConstraint.Integer or TypeConstraint.Unknown } target)
            {
                (definitions.TryGetValue(target.Id, out var list) ? list : definitions[target.Id] = []).Add(assign.Value);
            }
        }

        // 每颗候选局部（寄存器宽的整数 / 未定型）定成哪种值类型：直接的值给出类型，经别的候选局部的那几路等那颗定下来再看（不动点）。
        var valueType = new Dictionary<int, TypeConstraint.ManagedValue>();
        var rejected = new HashSet<int>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (id, values) in definitions)
            {
                if (rejected.Contains(id))
                {
                    continue;
                }

                TypeConstraint.ManagedValue? found = valueType.GetValueOrDefault(id);
                var consistent = true;
                foreach (var value in values)
                {
                    if (IsZero(value))
                    {
                        continue;
                    }

                    TypeConstraint.ManagedValue? candidate = value switch
                    {
                        SemanticExpression.Local { Id: var source } when definitions.ContainsKey(source) =>
                            rejected.Contains(source) ? null : valueType.GetValueOrDefault(source),
                        _ => value.Type as TypeConstraint.ManagedValue
                    };
                    if (candidate is null)
                    {
                        // 经还没定下来的候选局部：先跳过这一路（乐观），那颗被否决时这里跟着否决。
                        if (value is SemanticExpression.Local { Id: var pending } && definitions.ContainsKey(pending) && !rejected.Contains(pending))
                        {
                            continue;
                        }

                        consistent = false;
                        break;
                    }

                    if (IndirectResultAbi.IsPrimitive(candidate)
                        || found is not null && !TypeKey.SameDefinition(found.Type, candidate.Type))
                    {
                        consistent = false;
                        break;
                    }

                    found ??= candidate;
                }

                if (!consistent)
                {
                    rejected.Add(id);
                    valueType.Remove(id);
                    changed = true;
                }
                else if (found is not null && !valueType.ContainsKey(id))
                {
                    valueType[id] = found;
                    changed = true;
                }
            }
        }

        // 定型：几路汇合的局部（≥ 2 次赋值），以及作为它们某一路流进去的单一定义拷贝。
        var retyped = new Dictionary<int, TypeConstraint>();
        var pendingRoots = new Stack<int>(valueType.Keys.Where(id => definitions[id].Count >= 2));
        while (pendingRoots.TryPop(out var id))
        {
            if (!retyped.TryAdd(id, valueType[id]))
            {
                continue;
            }

            foreach (var value in definitions[id])
            {
                if (value is SemanticExpression.Local { Id: var source } && valueType.ContainsKey(source))
                {
                    pendingRoots.Push(source);
                }
            }
        }

        if (retyped.Count == 0)
        {
            return method;
        }

        var zeroed = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters) { EntryBlockId = method.EntryBlockId };
        foreach (var block in method.Blocks)
        {
            zeroed.AddBlock(block with
            {
                Statements = [.. block.Statements.Select(statement =>
                    statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
                    && retyped.TryGetValue(target.Id, out var type)
                    && IsZero(value)
                        ? assign with { Value = new SemanticExpression.RuntimeIntrinsic("Default", [], type, assign.Evidence) }
                        : statement)]
            });
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            zeroed.Diagnostics.Add(diagnostic);
        }

        return SemanticExpressionMap.Map(zeroed, expression =>
            expression is SemanticExpression.Local local && retyped.TryGetValue(local.Id, out var type)
                ? local with { Type = type }
                : expression);
    }

    /// <summary>
    /// 类型推断互相打架（<c>Conflict</c>）的寄存器局部，定义却全是整数：常量、整数算术、选择、彼此互抄（<c>i = 0</c>、<c>r = (i == 4 &amp; f) ? 8 : i</c>、<c>i = r + 1</c>，x 寄存器里的计数器）。
    /// 它们就是 64 位整数，后面的加宽计数器收窄才认得出；留着 Conflict 写出来是 <c>object i = 0UL</c>，比较成了装箱的引用相等。
    /// </summary>
    private static SemanticMethod IntegerConflictWebs(SemanticMethod method)
    {
        var values = new Dictionary<int, List<SemanticExpression>>();
        foreach (var assign in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.Assign>())
        {
            if (assign.Target is SemanticExpression.Local { Type: TypeConstraint.Conflict } target)
            {
                (values.TryGetValue(target.Id, out var list) ? list : values[target.Id] = []).Add(assign.Value);
            }
        }

        if (values.Count == 0)
        {
            return method;
        }

        var web = values.Keys.ToHashSet();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var id in web.ToList())
            {
                if (!values[id].All(value => IsIntegerValued(value, web)))
                {
                    web.Remove(id);
                    changed = true;
                }
            }
        }

        // 全是常量的不算：常量说明不了它是整数还是空引用。
        web.RemoveWhere(id => values[id].All(value => value is SemanticExpression.Constant));
        if (web.Count == 0)
        {
            return method;
        }

        var integer = new TypeConstraint.Integer(64, Signedness.Unknown, method.ReturnType.Evidence);
        return SemanticExpressionMap.Map(method, expression => expression switch
        {
            SemanticExpression.Local local when web.Contains(local.Id) => local with { Type = integer },
            SemanticExpression.Constant { Type: TypeConstraint.Conflict } constant => constant with { Type = integer },
            _ => expression
        });
    }

    private static bool IsIntegerValued(SemanticExpression value, HashSet<int> web) =>
        value switch
        {
            SemanticExpression.Constant { Value: long or ulong or int or uint } => true,
            SemanticExpression.Local { Id: var id } => web.Contains(id),
            SemanticExpression.Binary { Operator: "+" or "-" or "*" or "&" or "|" or "^" or "<<" or ">>" or ">>u", Left: var left, Right: var right } =>
                IsIntegerOperand(left, web) && IsIntegerOperand(right, web),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] } =>
                IsIntegerOperand(whenTrue, web) && IsIntegerOperand(whenFalse, web),
            _ => false
        };

    private static bool IsIntegerOperand(SemanticExpression operand, HashSet<int> web) =>
        operand.Type is TypeConstraint.Integer || IsIntegerValued(operand, web);

    private static bool IsZero(SemanticExpression value) => SemanticConstants.TryInt64(value, out var bits) && bits == 0;
}
