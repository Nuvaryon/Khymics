using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record QuaternionMultiplyFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 Hamilton 积的标量展开、以及 ARM64 NEON 洗牌积，收回 <c>a * b</c>。
///
/// Unity 的 <c>Quaternion.operator *(lhs, rhs)</c> 就是
/// <c>new Quaternion(lhs.w*rhs.x + lhs.x*rhs.w + lhs.y*rhs.z - lhs.z*rhs.y, …)</c>。
/// ARM64 常拆成一串 fmul/fadd/fsub，或 zip1/ext/uzp 的 SIMD 图，再
/// <c>new Quaternion</c>。分量名必须是 <c>x</c>/<c>y</c>/<c>z</c>/<c>w</c>——这是
/// Quaternion 的布局约定，不是某个游戏的字段。对不上就不动。
/// </summary>
public static class QuaternionMultiplyFolding
{
    private static readonly TypeKey Quaternion =
        new("UnityEngine.CoreModule.dll", "UnityEngine", "Quaternion");

    // 每一行是 lhs*rhs 对应分量的四个有符号乘积，顺序无关。
    private static readonly string[][] Expected =
    [
        ["+wx", "+xw", "+yz", "-zy"],
        ["+wy", "+yw", "+zx", "-xz"],
        ["+wz", "+zw", "+xy", "-yx"],
        ["+ww", "-xx", "-yy", "-zz"]
    ];

    public static QuaternionMultiplyFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        // 运算符自己的体就是这个式子：收了就成了调自己，模板也抽不出来。
        if (method.Method is { Name: "op_Multiply" } self && TypeKey.SameDefinition(self.DeclaringType, Quaternion))
        {
            return new QuaternionMultiplyFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var rewrittenLocals = new Dictionary<int, SemanticExpression>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(statements[index], definitions, rewrittenLocals, ref folded);
                if (IsUnusedProduct(next))
                {
                    statements.RemoveAt(index);
                    index--;
                    folded++;
                    changed = true;
                    continue;
                }

                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                statements[index] = next;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var current = folded == 0
            ? method
            : RetypeQuaternionLocals(SemanticReachability.KeepReachable(method, rewritten));
        var componentFolded = 0;
        current = FoldComponentWrites(current, ref componentFolded);
        folded += componentFolded;
        return folded == 0
            ? new QuaternionMultiplyFoldingResult(method, 0)
            : new QuaternionMultiplyFoldingResult(
                componentFolded > 0 ? RetypeQuaternionLocals(current) : current,
                folded);
    }

    /// <summary>
    /// 把同一颗 <c>Quaternion</c> 四个字段（<c>x/y/z/w</c>，顺序无关）的连续四句赋值收成一次 <c>target = lhs * rhs</c>。
    /// NEON lane 标量化 + 宽写按叶子重切之后，Hamilton 积的四个分量常直接落成四条字段写，
    /// 不经过 <c>new Quaternion(…)</c>。借助 <see cref="SemanticValueStability"/> 校验四条右值在写串起点处的定义稳定，
    /// 且组内后面的右值不直接读取前面已覆盖的字段，确保语义等价。
    /// </summary>
    private static SemanticMethod FoldComponentWrites(SemanticMethod method, ref int folded)
    {
        var hasCandidate = false;
        foreach (var block in method.Blocks)
        {
            var run = 0;
            foreach (var statement in block.Statements)
            {
                if (IsQuaternionFieldAssign(statement, out _, out _))
                {
                    if (++run >= 4)
                    {
                        hasCandidate = true;
                        break;
                    }
                }
                else
                {
                    run = 0;
                }
            }

            if (hasCandidate)
            {
                break;
            }
        }

        if (!hasCandidate)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var stability = new SemanticValueStability(method);
        var localAssignPositions = CollectLocalAssignPositions(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (index + 3 < block.Statements.Length
                    && TryFoldFourComponentWrites(block, index, definitions, stability, localAssignPositions) is { } assignment)
                {
                    statements.Add(assignment);
                    index += 3;
                    folded++;
                    changed = true;
                    continue;
                }

                statements.Add(block.Statements[index]);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement.Assign? TryFoldFourComponentWrites(
        SemanticBlock block,
        int start,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SemanticValueStability stability,
        IReadOnlyDictionary<int, Dictionary<int, List<int>>> localAssignPositions)
    {
        SemanticExpression? target = null;
        var bySlot = new SemanticExpression?[4];
        var writtenFields = new HashSet<string>(StringComparer.Ordinal);
        for (var offset = 0; offset < 4; offset++)
        {
            if (!IsQuaternionFieldAssign(block.Statements[start + offset], out var field, out var value)
                || field.Receiver is not { } receiver)
            {
                return null;
            }

            var slot = ComponentSlot(field.Key.Name);
            if (slot < 0 || bySlot[slot] is not null)
            {
                return null;
            }

            if (target is null)
            {
                if (!IsPureTarget(receiver))
                {
                    return null;
                }

                target = receiver;
            }
            else if (!Same(target, receiver))
            {
                return null;
            }

            if (writtenFields.Count > 0 && ReadsWrittenComponentDirectly(value, target, writtenFields, definitions, block.Id, start, localAssignPositions))
            {
                return null;
            }

            bySlot[slot] = value;
            writtenFields.Add(field.Key.Name);
        }

        if (target is null || bySlot.Any(item => item is null))
        {
            return null;
        }

        var stableAtStart = stability.DefinitionsAt(definitions, block.Id, start);
        var components = new List<Term>[4];
        for (var slot = 0; slot < 4; slot++)
        {
            var terms = new List<Term>();
            if (!TryTerms(bySlot[slot]!, stableAtStart, 1, terms) || terms.Count != 4)
            {
                return null;
            }

            components[slot] = terms;
        }

        if (!TryReceivers(components, out var left, out var right))
        {
            return null;
        }

        return new SemanticStatement.Assign(
            target,
            Multiply(left, right, target),
            block.Statements[start].Evidence);
    }

    private static bool IsQuaternionFieldAssign(
        SemanticStatement statement,
        out SemanticExpression.Field field,
        out SemanticExpression value)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: not null, Key.Name: "x" or "y" or "z" or "w" } candidate,
                Value: var rhs
            }
            && IsQuaternionComponent(candidate))
        {
            field = candidate;
            value = rhs;
            return true;
        }

        field = null!;
        value = null!;
        return false;
    }

    private static int ComponentSlot(string name) => name switch
    {
        "x" => 0,
        "y" => 1,
        "z" => 2,
        "w" => 3,
        _ => -1
    };

    private static bool IsPureTarget(SemanticExpression target) =>
        SemanticExpressionWalk.All(target).All(node => node is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement
            or SemanticExpression.Constant
            or SemanticExpression.Binary
            or SemanticExpression.Unary);

    private static Dictionary<int, Dictionary<int, List<int>>> CollectLocalAssignPositions(SemanticMethod method)
    {
        var positions = new Dictionary<int, Dictionary<int, List<int>>>();

        static void Record(Dictionary<int, Dictionary<int, List<int>>> map, int localId, int blockId, int index)
        {
            if (!map.TryGetValue(localId, out var byBlock))
            {
                byBlock = new Dictionary<int, List<int>>();
                map[localId] = byBlock;
            }

            if (!byBlock.TryGetValue(blockId, out var list))
            {
                list = new List<int>();
                byBlock[blockId] = list;
            }

            list.Add(index);
        }

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    && !(value is SemanticExpression.Local self && self.Id == target.Id))
                {
                    Record(positions, target.Id, block.Id, index);
                }

                foreach (var expr in SemanticExpressionWalk.All(statement))
                {
                    if (expr is SemanticExpression.Lambda lambda)
                    {
                        foreach (var lambdaStmt in lambda.BodyStatements)
                        {
                            if (lambdaStmt is SemanticStatement.Assign { Target: SemanticExpression.Local lambdaTarget })
                            {
                                Record(positions, lambdaTarget.Id, int.MinValue, 0);
                            }
                        }
                    }
                }
            }
        }

        return positions;
    }

    private static bool IsPreStartBlockLocal(
        SemanticExpression.Local local,
        int blockId,
        int start,
        IReadOnlyDictionary<int, Dictionary<int, List<int>>> localAssignPositions,
        SemanticExpression localDef)
    {
        if (local.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer
            || localDef is SemanticExpression.AddressOf)
        {
            return false;
        }

        if (!localAssignPositions.TryGetValue(local.Id, out var byBlock)
            || byBlock.Count != 1
            || !byBlock.TryGetValue(blockId, out var indices)
            || indices.Count == 0)
        {
            return false;
        }

        return indices[^1] < start;
    }

    private static SemanticExpression UnwrapTarget(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        for (var hops = 0; hops < 8; hops++)
        {
            if (current is SemanticExpression.Dereference deref)
            {
                var pointer = SemanticDefinitions.Deref(deref.Pointer, definitions);
                if (pointer is SemanticExpression.AddressOf addr)
                {
                    current = SemanticDefinitions.Deref(addr.Target, definitions);
                    continue;
                }
            }

            break;
        }

        return current;
    }

    private static bool ReadsWrittenComponentDirectly(
        SemanticExpression expression,
        SemanticExpression target,
        IReadOnlySet<string> writtenFields,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int blockId,
        int start,
        IReadOnlyDictionary<int, Dictionary<int, List<int>>> localAssignPositions,
        int depth = 0)
    {
        if (depth > 8)
        {
            return true;
        }

        if (expression is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.Name: var name }
            && (Same(receiver, target) || Same(UnwrapTarget(receiver, definitions), target)))
        {
            return writtenFields.Contains(name);
        }

        if (Same(expression, target) || Same(UnwrapTarget(expression, definitions), target))
        {
            return true;
        }

        if (expression is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var localDef)
            && !ReferenceEquals(localDef, expression)
            && !IsPreStartBlockLocal(local, blockId, start, localAssignPositions, localDef)
            && ReadsWrittenComponentDirectly(localDef, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1))
        {
            return true;
        }

        return expression switch
        {
            SemanticExpression.Field { Receiver: { } inner } =>
                ReadsWrittenComponentDirectly(inner, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1),
            SemanticExpression.Dereference deref =>
                SemanticDefinitions.Deref(deref.Pointer, definitions) is SemanticExpression.AddressOf addr
                    ? ReadsWrittenComponentDirectly(addr.Target, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1)
                    : ReadsWrittenComponentDirectly(deref.Pointer, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1),
            SemanticExpression.AddressOf addr =>
                ReadsWrittenComponentDirectly(addr.Target, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1),
            SemanticExpression.Binary binary =>
                ReadsWrittenComponentDirectly(binary.Left, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1)
                || ReadsWrittenComponentDirectly(binary.Right, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1),
            SemanticExpression.Unary unary =>
                ReadsWrittenComponentDirectly(unary.Operand, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1),
            SemanticExpression.Call call =>
                (call.Receiver is { } callReceiver && ReadsWrittenComponentDirectly(callReceiver, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1))
                || call.Arguments.Any(arg => ReadsWrittenComponentDirectly(arg, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1)),
            SemanticExpression.NewObject created =>
                created.Arguments.Any(arg => ReadsWrittenComponentDirectly(arg, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1)),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(arg => ReadsWrittenComponentDirectly(arg, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1)),
            SemanticExpression.ArrayElement element =>
                ReadsWrittenComponentDirectly(element.Array, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1)
                || ReadsWrittenComponentDirectly(element.Index, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1)
                || (element.Second is { } second && ReadsWrittenComponentDirectly(second, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1))
                || (!element.ExtraIndices.IsDefaultOrEmpty
                    && element.ExtraIndices.Any(extra => ReadsWrittenComponentDirectly(extra, target, writtenFields, definitions, blockId, start, localAssignPositions, depth + 1))),
            _ => false
        };
    }

    /// <summary>
    /// 积收成 <c>a * b</c> 之后，承接它的 SIMD 局部还停在 <c>f128</c>。发射会把
    /// 四元数积先收成 <c>double</c> 再 <c>FromPointer&lt;Quaternion&gt;</c>。
    /// </summary>
    private static SemanticMethod RetypeQuaternionLocals(SemanticMethod method)
    {
        var types = new Dictionary<int, TypeConstraint>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value.Type: TypeConstraint.ManagedValue { Type.Name: "Quaternion" } type
                })
            {
                types[local.Id] = type;
            }
        }

        if (types.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Retype(statement, types);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement Retype(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeConstraint> types) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Retype(assign.Target, types),
                Value = Retype(assign.Value, types)
            },
            SemanticStatement.Expression expression =>
                expression with { Value = Retype(expression.Value, types) },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Retype(value, types) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Retype(thrown.Value, types) },
            SemanticStatement.ConditionalBranch branch =>
                branch with { Condition = Retype(branch.Condition, types) },
            SemanticStatement.StoreIntrinsic store =>
                store with { Arguments = Retype(store.Arguments, types) },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Retype(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, TypeConstraint> types)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var next = Retype(builder[index], types);
            if (ReferenceEquals(next, builder[index]))
            {
                continue;
            }

            builder[index] = next;
            changed = true;
        }

        return changed ? builder.ToImmutable() : expressions;
    }

    private static SemanticExpression Retype(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> types) =>
        expression switch
        {
            SemanticExpression.Local local
                when types.TryGetValue(local.Id, out var type)
                    && !TypeConstraintShape.Same(type, local.Type) =>
                local with { Type = type },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver ? Retype(receiver, types) : null,
                Arguments = Retype(call.Arguments, types)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver ? Retype(receiver, types) : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Retype(binary.Left, types),
                Right = Retype(binary.Right, types)
            },
            SemanticExpression.Unary unary => unary with { Operand = Retype(unary.Operand, types) },
            SemanticExpression.NewObject created =>
                created with { Arguments = Retype(created.Arguments, types) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Retype(intrinsic.Arguments, types) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Retype(element.Array, types),
                Index = Retype(element.Index, types),
                Second = element.Second is { } trailing ? Retype(trailing, types) : null,
                ExtraIndices = Retype(element.ExtraIndices, types)
            },
            _ => expression
        };

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, SemanticExpression> rewrittenLocals,
        ref int folded)
    {
        var next = statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, definitions, rewrittenLocals, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, rewrittenLocals, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, definitions, rewrittenLocals, ref folded) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, definitions, rewrittenLocals, ref folded) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, definitions, rewrittenLocals, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, definitions, rewrittenLocals, ref folded)
            },
            _ => statement
        };

        if (next is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            } assigned)
        {
            rewrittenLocals[local.Id] = assigned.Value;
        }

        return next;
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, SemanticExpression> rewrittenLocals,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, rewrittenLocals, ref folded);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, SemanticExpression> rewrittenLocals,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, rewrittenLocals, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, SemanticExpression> rewrittenLocals,
        ref int folded)
    {
        if (TryFold(expression, definitions, rewrittenLocals) is { } product)
        {
            folded++;
            return product;
        }

        var rewritten = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, rewrittenLocals, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, rewrittenLocals, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, rewrittenLocals, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, rewrittenLocals, ref folded),
                Right = Rewrite(binary.Right, definitions, rewrittenLocals, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, definitions, rewrittenLocals, ref folded) },
            SemanticExpression.NewObject created =>
                created with { Arguments = Rewrite(created.Arguments, definitions, rewrittenLocals, ref folded) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, definitions, rewrittenLocals, ref folded) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, rewrittenLocals, ref folded),
                Index = Rewrite(element.Index, definitions, rewrittenLocals, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, rewrittenLocals, ref folded) : null,
                ExtraIndices = Rewrite(element.ExtraIndices, definitions, rewrittenLocals, ref folded)
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambda(lambda.Body, definitions, rewrittenLocals, ref folded)
            },
            _ => expression
        };

        if (!ReferenceEquals(rewritten, expression)
            && TryFold(rewritten, definitions, rewrittenLocals) is { } after)
        {
            folded++;
            return after;
        }

        return rewritten;
    }

    private static SemanticExpression? TryFold(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals)
    {
        if (expression is SemanticExpression.Call
            {
                DisplayName: "op_Multiply",
                Arguments.Length: 2,
                Type: not TypeConstraint.ManagedValue { Type.Name: not "Quaternion" }
            } multiply)
        {
            var strippedLeft = StripLaneNoise(
                multiply.Arguments[0],
                definitions,
                rewrittenLocals);
            var strippedRight = StripLaneNoise(
                multiply.Arguments[1],
                definitions,
                rewrittenLocals);
            if (IsQuaternionValue(strippedLeft) && IsLaneNoise(strippedRight))
            {
                return strippedLeft;
            }

            if (IsLaneNoise(strippedLeft) && IsQuaternionValue(strippedRight))
            {
                return strippedRight;
            }

            if ((!Same(strippedLeft, multiply.Arguments[0]) || !Same(strippedRight, multiply.Arguments[1]))
                && IsQuaternionValue(strippedLeft)
                && IsQuaternionValue(strippedRight))
            {
                return Multiply(strippedLeft, strippedRight, multiply);
            }

            if (TryCommutingProduct(
                    Peel(strippedLeft, definitions, rewrittenLocals),
                    Peel(strippedRight, definitions, rewrittenLocals)) is { } commuting)
            {
                return commuting;
            }
        }

        if (TryScalarOverlay(expression, definitions, rewrittenLocals) is { } overlay)
        {
            return overlay;
        }

        if (TryPackedProduct(expression, definitions, rewrittenLocals) is { } packed)
        {
            return packed;
        }

        if (TryNeonProduct(expression, definitions, rewrittenLocals) is { } neon)
        {
            return neon;
        }

        if (expression is not SemanticExpression.NewObject
            {
                ObjectType.Name: "Quaternion",
                Arguments.Length: 4
            } created)
        {
            return null;
        }

        var components = new List<Term>[4];
        for (var index = 0; index < 4; index++)
        {
            var terms = new List<Term>();
            if (!TryTerms(created.Arguments[index], definitions, 1, terms)
                || terms.Count != 4)
            {
                return null;
            }

            components[index] = terms;
        }

        if (!TryReceivers(components, out var left, out var right))
        {
            return null;
        }

        return Multiply(left, right, created);
    }

    /// <summary>
    /// <c>new Quaternion(p, p.y, p.z, p.w)</c> 在 p 已经是一次乘法时收成 p。
    /// NEON 积先落成一个 SIMD 值，再按 lane 拆开构造。
    /// </summary>
    private static SemanticExpression? TryPackedProduct(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals)
    {
        if (expression is not SemanticExpression.NewObject
            {
                ObjectType.Name: "Quaternion",
                Arguments.Length: 4
            } created)
        {
            return null;
        }

        var inner = Peel(created.Arguments[0], definitions, rewrittenLocals);
        var packed = inner;
        if (!IsQuaternionValue(packed) && TryNeonProduct(packed, definitions, rewrittenLocals) is { } neon)
        {
            packed = neon;
        }

        if (!IsQuaternionValue(packed))
        {
            return null;
        }

        for (var index = 1; index < 4; index++)
        {
            if (!IsLaneOf(created.Arguments[index], packed, index, definitions, rewrittenLocals)
                && !IsLaneOf(created.Arguments[index], inner, index, definitions, rewrittenLocals))
            {
                return null;
            }
        }

        return packed;
    }

    private static SemanticExpression? TryNeonProduct(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals)
    {
        var root = Peel(expression, definitions, rewrittenLocals);
        if (root is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part" or "load.compound" or "load.unknown"
            }
            || root is SemanticExpression.Field)
        {
            return null;
        }

        // 整颗积是两条向量寄存器的 shuffle/mul。标量 Hamilton 单项
        // （q.x * p.x，或 ww−xx−yy−zz）不是那次乘法；收成 a*b 再取 .x 会把单项写坏。
        if (!IsVectorProductRoot(root))
        {
            return null;
        }

        var leaves = new List<SemanticExpression>();
        var shuffled = false;
        var multiplied = false;
        var seen = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        if (!WalkNeon(
                expression,
                definitions,
                rewrittenLocals,
                leaves,
                seen,
                ref shuffled,
                ref multiplied)
            || !shuffled
            || !multiplied)
        {
            return null;
        }

        SubsumeProductOperands(leaves);
        if (leaves.Count == 1 && IsQuaternionValue(leaves[0]))
        {
            return leaves[0];
        }

        if (leaves.Count != 2
            || !IsQuaternionValue(leaves[0])
            || !IsQuaternionValue(leaves[1]))
        {
            return null;
        }

        OrderOperands(expression, definitions, rewrittenLocals, leaves[0], leaves[1], out var left, out var right);
        return Multiply(left, right, expression);
    }

    private static bool WalkNeon(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals,
        List<SemanticExpression> leaves,
        HashSet<SemanticExpression> seen,
        ref bool shuffled,
        ref bool multiplied)
    {
        var current = Peel(expression, definitions, rewrittenLocals);
        if (!seen.Add(current))
        {
            return true;
        }

        if (IsQuaternionValue(current))
        {
            AddLeaf(leaves, current);
            return true;
        }

        if (current is SemanticExpression.Field { Key.Name: "x" or "y" or "z" or "w" } field
            && field.Receiver is { } receiver
            && IsQuaternionComponent(field))
        {
            AddLeaf(leaves, Peel(receiver, definitions, rewrittenLocals));
            return true;
        }

        switch (current)
        {
            case SemanticExpression.RuntimeIntrinsic intrinsic
                when IsNeonPermute(intrinsic.Name) || IsNeonArith(intrinsic.Name):
                shuffled |= IsShuffleMnemonic(intrinsic.Name);
                multiplied |= IsNeonArith(intrinsic.Name) && intrinsic.Name.Contains("mul", StringComparison.Ordinal);
                foreach (var argument in intrinsic.Arguments)
                {
                    if (SemanticConstants.TryInt64(argument, out _))
                    {
                        continue;
                    }

                    if (!WalkNeon(
                            argument,
                            definitions,
                            rewrittenLocals,
                            leaves,
                            seen,
                            ref shuffled,
                            ref multiplied))
                    {
                        return false;
                    }
                }

                return true;
            case SemanticExpression.Binary binary
                when binary.Operator is "*" or "mul" or "fmul" or "*f"
                    or "+" or "add" or "fadd" or "+f"
                    or "-" or "sub" or "fsub" or "-f":
                multiplied |= binary.Operator is "*" or "mul" or "fmul" or "*f";
                return WalkNeon(binary.Left, definitions, rewrittenLocals, leaves, seen, ref shuffled, ref multiplied)
                    && WalkNeon(binary.Right, definitions, rewrittenLocals, leaves, seen, ref shuffled, ref multiplied);
            case SemanticExpression.Unary unary
                when unary.Operator is "-" or "neg" or "fneg":
                return WalkNeon(unary.Operand, definitions, rewrittenLocals, leaves, seen, ref shuffled, ref multiplied);
            case SemanticExpression.Constant:
            case SemanticExpression.Unknown:
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 标量 Hamilton 积已经收成 <c>a * b</c> 之后，NEON 图里还会再出现 a、b
    /// 的 insert/lane。它们不是第三颗四元数，是同一次乘法的操作数。
    /// </summary>
    private static void SubsumeProductOperands(List<SemanticExpression> leaves)
    {
        var products = leaves
            .OfType<SemanticExpression.Call>()
            .Where(call => call.DisplayName == "op_Multiply" && call.Arguments.Length == 2)
            .ToArray();
        if (products.Length == 0)
        {
            return;
        }

        leaves.RemoveAll(leaf =>
            products.Any(product =>
                !ReferenceEquals(leaf, product)
                && (Same(leaf, product.Arguments[0])
                    || Same(leaf, product.Arguments[1])
                    || InsertMentions(leaf, product.Arguments[0])
                    || InsertMentions(leaf, product.Arguments[1]))));
    }

    /// <summary>
    /// insert/lane 只是把已经在积里的那颗四元数再写进 SIMD 寄存器，不是第三颗操作数。
    /// </summary>
    private static bool InsertMentions(SemanticExpression leaf, SemanticExpression operand)
    {
        if (leaf is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.compound_part" or "load.compound_part",
                Arguments.Length: >= 1
            } intrinsic)
        {
            return false;
        }

        return intrinsic.Arguments.Any(argument => Same(argument, operand));
    }

    private static void OrderOperands(
        SemanticExpression graph,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals,
        SemanticExpression first,
        SemanticExpression second,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        // Unity.Mathematics：a.wwww * b，被整段 ext(q,q,imm) 的是 b（rhs）。
        if (HasSelfExt(graph, second, definitions, rewrittenLocals)
            && !HasSelfExt(graph, first, definitions, rewrittenLocals))
        {
            left = first;
            right = second;
            return;
        }

        if (HasSelfExt(graph, first, definitions, rewrittenLocals)
            && !HasSelfExt(graph, second, definitions, rewrittenLocals))
        {
            left = second;
            right = first;
            return;
        }

        left = first;
        right = second;
    }

    private static bool HasSelfExt(
        SemanticExpression expression,
        SemanticExpression leaf,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals,
        HashSet<SemanticExpression>? seen = null)
    {
        seen ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        var current = Peel(expression, definitions, rewrittenLocals);
        if (!seen.Add(current))
        {
            return false;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.ext",
                Arguments.Length: >= 2
            } ext
            && Same(Peel(ext.Arguments[0], definitions, rewrittenLocals), leaf)
            && Same(Peel(ext.Arguments[1], definitions, rewrittenLocals), leaf))
        {
            return true;
        }

        return current switch
        {
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(argument =>
                    HasSelfExt(argument, leaf, definitions, rewrittenLocals, seen)),
            SemanticExpression.Binary binary =>
                HasSelfExt(binary.Left, leaf, definitions, rewrittenLocals, seen)
                || HasSelfExt(binary.Right, leaf, definitions, rewrittenLocals, seen),
            SemanticExpression.Unary unary =>
                HasSelfExt(unary.Operand, leaf, definitions, rewrittenLocals, seen),
            SemanticExpression.NewObject created =>
                created.Arguments.Any(argument =>
                    HasSelfExt(argument, leaf, definitions, rewrittenLocals, seen)),
            _ => false
        };
    }

    private static SemanticExpression Peel(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && rewrittenLocals.TryGetValue(local.Id, out var rewritten))
            {
                current = rewritten;
                continue;
            }

            var dereferenced = SemanticDefinitions.Deref(current, definitions);
            if (ReferenceEquals(dereferenced, current))
            {
                return current;
            }

            current = dereferenced;
        }

        return current;
    }

    private static void AddLeaf(List<SemanticExpression> leaves, SemanticExpression leaf)
    {
        if (leaves.Any(existing => Same(existing, leaf)))
        {
            return;
        }

        leaves.Add(leaf);
    }

    private static bool IsLaneOf(
        SemanticExpression expression,
        SemanticExpression inner,
        int index,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals)
    {
        var current = Peel(expression, definitions, rewrittenLocals);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: 2
            } part
            && SemanticConstants.TryInt64(part.Arguments[1], out var lane)
            && lane == index
            && Same(Peel(part.Arguments[0], definitions, rewrittenLocals), inner))
        {
            return true;
        }

        var name = index switch { 0 => "x", 1 => "y", 2 => "z", _ => "w" };
        return current is SemanticExpression.Field field
            && field.Key.Name == name
            && field.Receiver is { } receiver
            && Same(Peel(receiver, definitions, rewrittenLocals), inner);
    }

    private static bool IsQuaternionValue(SemanticExpression expression)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.compound_part" or "load.compound_part"
            })
        {
            return false;
        }

        return expression is SemanticExpression.NewObject { ObjectType.Name: "Quaternion" }
            || expression is SemanticExpression.Call { DisplayName: "op_Multiply", Type: TypeConstraint.Unknown, Method.DeclaringType.Name: "Quaternion" }
            || expression.Type is TypeConstraint.ManagedValue { Type.Name: "Quaternion" };
    }

    private static bool IsLaneNoise(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "insert.compound_part" or "load.compound_part"
        };

    /// <summary>
    /// NEON 积会同时长出 <c>a*b</c> 和 <c>b*a</c>，再把两路乘在一起。源码只有一次
    /// <c>a * b</c>；<c>(a*b)*(b*a)</c> 是同一对操作数的 leftover。
    /// </summary>
    private static SemanticExpression? TryCommutingProduct(
        SemanticExpression left,
        SemanticExpression right)
    {
        if (left is not SemanticExpression.Call
            {
                DisplayName: "op_Multiply",
                Arguments: [var leftFirst, var leftSecond]
            }
            || right is not SemanticExpression.Call
            {
                DisplayName: "op_Multiply",
                Arguments: [var rightFirst, var rightSecond]
            }
            || !IsQuaternionValue(leftFirst)
            || !IsQuaternionValue(leftSecond)
            || !Same(leftFirst, rightSecond)
            || !Same(leftSecond, rightFirst))
        {
            return null;
        }

        return left;
    }

    /// <summary>
    /// ARM64 把整颗四元数和它的 <c>.x</c> 叠在同一枚标量视图上：
    /// <c>insert(q.x+q.x+q.x, 3, w)</c>、<c>q - q.x</c>、<c>(a*b).x - (b*a).x</c>
    /// 都还是那颗四元数，不是一次减法。
    /// </summary>
    private static SemanticExpression? TryScalarOverlay(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals,
        int depth = 0)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.compound_part",
                Arguments: [var aggregate, var lane, _]
            }
            && SemanticConstants.TryInt64(lane, out var index)
            && index == 3
            && QuaternionOfRepeatedX(aggregate, definitions, rewrittenLocals) is { } inserted)
        {
            return inserted;
        }

        if (expression is not SemanticExpression.Binary
            {
                Operator: "-" or "-f" or "fsub" or "sub"
            } binary)
        {
            return null;
        }

        var left = Peel(binary.Left, definitions, rewrittenLocals);
        var right = Peel(binary.Right, definitions, rewrittenLocals);
        if (IsXOf(right, definitions, rewrittenLocals, out var rightQuaternion)
            && IsQuaternionValue(rightQuaternion)
            && Same(left, rightQuaternion))
        {
            return rightQuaternion;
        }

        if (IsXOf(left, definitions, rewrittenLocals, out var leftQuaternion)
            && IsXOf(right, definitions, rewrittenLocals, out var other)
            && TryCommutingProduct(leftQuaternion, other) is { } commuting)
        {
            return commuting;
        }

        if (depth < 8
            && TryScalarOverlay(left, definitions, rewrittenLocals, depth + 1) is { } overlay
            && IsXOf(right, definitions, rewrittenLocals, out var overlayX)
            && Same(overlay, overlayX))
        {
            return overlay;
        }

        return null;
    }

    private static SemanticExpression? QuaternionOfRepeatedX(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals)
    {
        SemanticExpression? found = null;
        return WalkRepeatedX(expression, definitions, rewrittenLocals, ref found)
            ? found
            : null;
    }

    private static bool WalkRepeatedX(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals,
        ref SemanticExpression? found)
    {
        var current = Peel(expression, definitions, rewrittenLocals);
        if (IsXOf(current, definitions, rewrittenLocals, out var quaternion))
        {
            if (found is null)
            {
                found = quaternion;
                return true;
            }

            return Same(found, quaternion);
        }

        return current is SemanticExpression.Binary
            {
                Operator: "+" or "+f" or "fadd" or "add"
            } binary
            && WalkRepeatedX(binary.Left, definitions, rewrittenLocals, ref found)
            && WalkRepeatedX(binary.Right, definitions, rewrittenLocals, ref found);
    }

    private static bool IsXOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals,
        out SemanticExpression quaternion)
    {
        quaternion = null!;
        var current = Peel(expression, definitions, rewrittenLocals);
        if (current is SemanticExpression.Field { Key.Name: "x", Receiver: { } owner }
            && IsQuaternionValue(Peel(owner, definitions, rewrittenLocals)))
        {
            quaternion = Peel(owner, definitions, rewrittenLocals);
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var lane]
            }
            && SemanticConstants.TryInt64(lane, out var index)
            && index == 0)
        {
            var inner = Peel(aggregate, definitions, rewrittenLocals);
            if (IsQuaternionValue(inner))
            {
                quaternion = inner;
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 源码不会把四元数乘法写成一条丢掉结果的语句。NEON 图收成 <c>a * b</c>
    /// 之后，多出来的那几路就是 leftover。
    /// </summary>
    private static bool IsUnusedProduct(SemanticStatement statement) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.Call
            {
                DisplayName: "op_Multiply",
                Receiver: null,
                Method: { DeclaringType: var declaring },
                Arguments: { Length: 2 } args
            }
        }
        && TypeKey.SameDefinition(declaring, Quaternion)
        && args.All(arg => arg.ArgumentsSafeToDrop());

    private static bool ArgumentsSafeToDrop(this SemanticExpression expr) =>
        SemanticExpressionWalk.All(expr).All(node => node is
            SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Unary { Operator: not ("*" or "deref") }
            or SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u") }
            or SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "load.compound_part" });

    /// <summary>
    /// NEON 积收成 <c>a * b</c> 之后，操作数上还会挂着 insert/lane。那是同一颗四元数，
    /// 不是又一次乘法。
    /// </summary>
    private static SemanticExpression StripLaneNoise(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> rewrittenLocals)
    {
        var current = Peel(expression, definitions, rewrittenLocals);
        var stripped = false;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part",
                    Arguments.Length: >= 1
                } insert)
            {
                return stripped || IsLaneNoise(current) ? current : expression;
            }

            SemanticExpression? found = null;
            foreach (var argument in insert.Arguments)
            {
                if (SemanticConstants.TryInt64(argument, out _))
                {
                    continue;
                }

                var peeled = Peel(argument, definitions, rewrittenLocals);
                if (!IsQuaternionValue(peeled))
                {
                    continue;
                }

                found = peeled;
                break;
            }

            if (found is null)
            {
                return current;
            }

            current = found;
            stripped = true;
        }

        return stripped || IsLaneNoise(current) ? current : expression;
    }

    /// <summary>
    /// 向量积的根是 shuffle / 向量算术，或两侧都已经是向量的加减乘。
    /// 分量字段和标量 <c>*f</c> 是 Hamilton 的一项，留在构造器匹配里。
    /// </summary>
    private static bool IsVectorProductRoot(SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic intrinsic
                when IsShuffleMnemonic(intrinsic.Name) || IsNeonArith(intrinsic.Name):
                return true;
            case SemanticExpression.Binary binary
                when binary.Operator is "*" or "mul" or "fmul" or "*f"
                    or "+" or "add" or "fadd" or "+f"
                    or "-" or "sub" or "fsub" or "-f":
                return IsVectorProductRoot(binary.Left) && IsVectorProductRoot(binary.Right);
            case SemanticExpression.Unary unary
                when unary.Operator is "-" or "neg" or "fneg":
                return IsVectorProductRoot(unary.Operand);
            case SemanticExpression.Call { DisplayName: "op_Multiply" }:
                return true;
            default:
                return IsQuaternionValue(expression);
        }
    }

    private static bool IsNeonPermute(string name) =>
        name is "insert.compound_part" or "load.compound_part" or "load.compound"
        || IsShuffleMnemonic(name);

    private static bool IsNeonArith(string name) =>
        name is "arm64.fmul" or "arm64.fadd" or "arm64.fsub" or "arm64.fmla" or "arm64.fmls"
            or "arm64.mul" or "arm64.add" or "arm64.sub";

    private static bool IsShuffleMnemonic(string name) =>
        name is "arm64.zip1" or "arm64.zip2" or "arm64.uzp1" or "arm64.uzp2"
            or "arm64.ext" or "arm64.trn1" or "arm64.trn2" or "arm64.rev64"
            or "arm64.dup" or "arm64.ins";

    private static SemanticExpression Multiply(
        SemanticExpression left,
        SemanticExpression right,
        SemanticExpression template) =>
        new SemanticExpression.Call(
            new MethodKey(Quaternion, "op_Multiply"),
            "op_Multiply",
            null,
            [left, right],
            CallDispatch.Direct,
            template.Type is TypeConstraint.ManagedValue { Type.Name: "Quaternion" }
                ? template.Type
                : new TypeConstraint.ManagedValue(Quaternion, template.Evidence),
            template.Evidence,
            [left.Type, right.Type]);

    private static bool TryReceivers(
        IReadOnlyList<List<Term>> components,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        left = null!;
        right = null!;
        var receivers = new List<SemanticExpression>();
        foreach (var terms in components)
        {
            foreach (var term in terms)
            {
                AddReceiver(receivers, term.LeftReceiver);
                AddReceiver(receivers, term.RightReceiver);
            }
        }

        if (receivers.Count != 2)
        {
            return false;
        }

        if (Matches(components, receivers[0], receivers[1]))
        {
            left = receivers[0];
            right = receivers[1];
            return true;
        }

        if (Matches(components, receivers[1], receivers[0]))
        {
            left = receivers[1];
            right = receivers[0];
            return true;
        }

        return false;
    }

    private static void AddReceiver(List<SemanticExpression> receivers, SemanticExpression receiver)
    {
        if (receivers.Any(existing => Same(existing, receiver)))
        {
            return;
        }

        receivers.Add(receiver);
    }

    private static bool Matches(
        IReadOnlyList<List<Term>> components,
        SemanticExpression left,
        SemanticExpression right)
    {
        for (var index = 0; index < 4; index++)
        {
            var seen = new HashSet<string>(StringComparer.Ordinal);
            foreach (var term in components[index])
            {
                if (!TryEncode(term, left, right, out var code) || !seen.Add(code))
                {
                    return false;
                }
            }

            if (seen.Count != 4 || !seen.SetEquals(Expected[index]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool TryEncode(
        Term term,
        SemanticExpression left,
        SemanticExpression right,
        out string code)
    {
        code = "";
        var sign = term.Sign > 0 ? '+' : '-';
        if (Same(term.LeftReceiver, left) && Same(term.RightReceiver, right))
        {
            code = $"{sign}{term.LeftComponent}{term.RightComponent}";
            return true;
        }

        if (Same(term.LeftReceiver, right) && Same(term.RightReceiver, left))
        {
            code = $"{sign}{term.RightComponent}{term.LeftComponent}";
            return true;
        }

        return false;
    }

    private static bool TryTerms(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int sign,
        List<Term> terms)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (IsAdd(current, out var left, out var right))
        {
            return TryTerms(left, definitions, sign, terms)
                && TryTerms(right, definitions, sign, terms);
        }

        if (IsSub(current, out left, out right))
        {
            return TryTerms(left, definitions, sign, terms)
                && TryTerms(right, definitions, -sign, terms);
        }

        if (IsNeg(current, out var operand))
        {
            return TryTerms(operand, definitions, -sign, terms);
        }

        if (IsMul(current, out left, out right)
            && TryComponent(left, definitions, out var leftName, out var leftReceiver)
            && TryComponent(right, definitions, out var rightName, out var rightReceiver))
        {
            terms.Add(new Term(sign, leftName, leftReceiver, rightName, rightReceiver));
            return true;
        }

        return false;
    }

    private static bool TryComponent(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out string name,
        out SemanticExpression receiver)
    {
        name = "";
        receiver = expression;
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Field
            {
                Key.Name: "x" or "y" or "z" or "w"
            } field
            || field.Receiver is null
            || !IsQuaternionComponent(field))
        {
            return false;
        }

        name = field.Key.Name;
        receiver = field.Receiver;
        return true;
    }

    private static bool IsQuaternionComponent(SemanticExpression.Field field) =>
        field.Key.DeclaringType.Name is "Quaternion"
        || field.Receiver?.Type is TypeConstraint.ManagedValue { Type.Name: "Quaternion" };

    private readonly record struct Term(
        int Sign,
        string LeftComponent,
        SemanticExpression LeftReceiver,
        string RightComponent,
        SemanticExpression RightReceiver);

    private static bool Same(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && Same(leftReceiver, rightReceiver))),
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                Same(first.Array, second.Array)
                && Same(first.Index, second.Index)
                && (first.Second is null ? second.Second is null : second.Second is not null && Same(first.Second, second.Second))
                && SameSequence(first.ExtraIndices, second.ExtraIndices),
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator
                && Same(first.Left, second.Left)
                && Same(first.Right, second.Right),
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                Equals(first.Value, second.Value),
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && first.Arguments.Length == second.Arguments.Length
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftCall
                        && second.Receiver is { } rightCall
                        && Same(leftCall, rightCall)))
                && first.Arguments
                    .Zip(second.Arguments, Same)
                    .All(equal => equal),
            (SemanticExpression.RuntimeIntrinsic first, SemanticExpression.RuntimeIntrinsic second) =>
                first.Name == second.Name
                && first.Arguments.Length == second.Arguments.Length
                && first.Arguments
                    .Zip(second.Arguments, Same)
                    .All(equal => equal),
            (SemanticExpression.Dereference first, SemanticExpression.Dereference second) =>
                Same(first.Pointer, second.Pointer),
            (SemanticExpression.AddressOf first, SemanticExpression.AddressOf second) =>
                Same(first.Target, second.Target),
            _ => false
        };

    private static bool SameSequence(
        ImmutableArray<SemanticExpression> left,
        ImmutableArray<SemanticExpression> right)
    {
        if (left.IsDefaultOrEmpty || right.IsDefaultOrEmpty)
        {
            return left.IsDefaultOrEmpty && right.IsDefaultOrEmpty;
        }

        if (left.Length != right.Length)
        {
            return false;
        }

        for (var index = 0; index < left.Length; index++)
        {
            if (!Same(left[index], right[index]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsAdd(
        SemanticExpression expression,
        out SemanticExpression left,
        out SemanticExpression right) =>
        IsBinary(expression, ["+", "add", "fadd", "+f"], out left, out right);

    private static bool IsSub(
        SemanticExpression expression,
        out SemanticExpression left,
        out SemanticExpression right) =>
        IsBinary(expression, ["-", "sub", "fsub", "-f"], out left, out right);

    private static bool IsMul(
        SemanticExpression expression,
        out SemanticExpression left,
        out SemanticExpression right) =>
        IsBinary(expression, ["*", "mul", "fmul", "*f"], out left, out right);

    private static bool IsNeg(SemanticExpression expression, out SemanticExpression operand)
    {
        if (expression is SemanticExpression.Unary { Operator: "-" or "neg" or "fneg" } unary)
        {
            operand = unary.Operand;
            return true;
        }

        operand = expression;
        return false;
    }

    private static bool IsBinary(
        SemanticExpression expression,
        string[] operators,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        if (expression is SemanticExpression.Binary binary
            && operators.Contains(binary.Operator, StringComparer.Ordinal))
        {
            left = binary.Left;
            right = binary.Right;
            return true;
        }

        left = expression;
        right = expression;
        return false;
    }
}
