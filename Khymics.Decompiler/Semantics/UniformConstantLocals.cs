using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record UniformConstantLocalsResult(SemanticMethod Method, int Replaced);

/// <summary>
/// 每次赋值都是同一个整数常量的局部（沿局部之间的拷贝闭包求）：任何一个读点到达的定义都只能是这个常量，
/// 读就是这个常量。这是常量传播在一个变量的全部定义上的最简情形，与形状无关。
///
/// 循环里反复物化的立即数（<c>mov w0, #12</c> 在循环前和回边上各一次）出 SSA 后是一个有两次赋值的局部，
/// 只认「只赋值一次」的常量代换够不着它，元素地址 <c>arr + 32 + i·w0</c> 就认不出体积，写成 <c>arr[i * num]</c>。
///
/// 只代换整数或类型未定的读点：寄存器里的浮点位型、打包的小结构体不按整数常量改写。
/// 有一次赋值不是常量也不是这类局部（实参、调用结果、live-in 占位……）的就不动。
/// </summary>
public static class UniformConstantLocals
{
    public static UniformConstantLocalsResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        var conflict = new HashSet<int>();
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

            CollectEscapedWrites(statement, conflict);
        }

        // 格：没有值（只见过拷贝）→ 一个常量 → 冲突。从乐观的「没有值」开始迭代到不动点。
        var value_ = new Dictionary<int, long?>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (local, values) in definitions)
            {
                if (conflict.Contains(local))
                {
                    continue;
                }

                long? met = null;
                var bad = false;
                foreach (var value in values)
                {
                    long? next;
                    if (value is SemanticExpression.Constant && SemanticConstants.TryInt64(value, out var bits))
                    {
                        next = bits;
                    }
                    else if (value is SemanticExpression.Local { Id: var source } && definitions.ContainsKey(source) && !conflict.Contains(source))
                    {
                        next = value_.GetValueOrDefault(source);
                    }
                    else
                    {
                        bad = true;
                        break;
                    }

                    if (next is { } known)
                    {
                        if (met is { } previous && previous != known)
                        {
                            bad = true;
                            break;
                        }

                        met = known;
                    }
                }

                if (bad)
                {
                    conflict.Add(local);
                    changed = true;
                }
                else if (met != value_.GetValueOrDefault(local))
                {
                    value_[local] = met;
                    changed = true;
                }
            }
        }

        var constants = value_
            .Where(pair => pair.Value is not null && !conflict.Contains(pair.Key) && definitions[pair.Key].Count >= 2)
            .ToDictionary(pair => pair.Key, pair => pair.Value!.Value);
        if (constants.Count == 0)
        {
            return new UniformConstantLocalsResult(method, 0);
        }

        var replaced = 0;
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters);
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.Select(statement =>
            {
                SemanticExpression Read(SemanticExpression expression)
                {
                    if (expression is SemanticExpression.Local { Type: TypeConstraint.Integer or TypeConstraint.Unknown } local
                        && constants.TryGetValue(local.Id, out var bits))
                    {
                        replaced++;
                        return new SemanticExpression.Constant(bits, local.Type, local.Evidence);
                    }

                    return expression;
                }

                return SemanticExpressionMap.MapReads(statement, Read);
            });
            result.AddBlock(new SemanticBlock(block.Id, [.. statements], block.ExceptionSuccessors));
        }

        result.EntryBlockId = method.EntryBlockId;
        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return new UniformConstantLocalsResult(result, replaced);
    }

    private static void CollectEscapedWrites(SemanticStatement statement, HashSet<int> escaped)
    {
        if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } assign)
        {
            SemanticExpression current = assign.Target;
            while (current is SemanticExpression.Field { Receiver: { } receiver })
            {
                current = receiver;
            }

            if (current is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } root)
            {
                escaped.Add(root.Id);
            }
        }

        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            switch (expr)
            {
                case SemanticExpression.AddressOf addressOf:
                    foreach (var loc in SemanticExpressionWalk.All(addressOf.Target).OfType<SemanticExpression.Local>())
                    {
                        escaped.Add(loc.Id);
                    }

                    break;
                case SemanticExpression.Unary { Operator: "&" or "ref" or "out" or "addr", Operand: SemanticExpression.Local taken }:
                    escaped.Add(taken.Id);
                    break;
                case SemanticExpression.Call call:
                    if (call.StructureReturn is SemanticExpression.Local sret)
                    {
                        escaped.Add(sret.Id);
                    }

                    for (var i = 0; !call.ParameterTypes.IsDefault && i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                    {
                        if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                            && call.Arguments[i] is SemanticExpression.Local byRefArg)
                        {
                            escaped.Add(byRefArg.Id);
                        }
                    }

                    break;
                case SemanticExpression.NewObject newObj:
                    for (var i = 0; !newObj.ParameterTypes.IsDefault && i < newObj.Arguments.Length && i < newObj.ParameterTypes.Length; i++)
                    {
                        if (newObj.ParameterTypes[i] is TypeConstraint.ManagedByRef
                            && newObj.Arguments[i] is SemanticExpression.Local byRefArg)
                        {
                            escaped.Add(byRefArg.Id);
                        }
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic { StructureReturn: SemanticExpression.Local sretIntrinsic }:
                    escaped.Add(sretIntrinsic.Id);
                    break;
                case SemanticExpression.Lambda lambda:
                    foreach (var inner in lambda.BodyStatements)
                    {
                        if (inner is SemanticStatement.Assign { Target: SemanticExpression.Local capturedWrite })
                        {
                            escaped.Add(capturedWrite.Id);
                        }

                        CollectEscapedWrites(inner, escaped);
                    }

                    break;
            }
        }
    }
}
