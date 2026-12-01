using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record Vector3NormalizedFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 <c>magnitude &gt; 1e-5 ? v / mag : 0</c> 的三分量菱形收成 <c>v.normalized</c>。
///
/// Unity 的 <c>Vector3.Normalize</c> / <c>normalized</c> 就是这个阈值
/// （<c>Vector3.kEpsilon</c>）。il2cpp 拆成三个标量局部，使用点仍按 .x/.y/.z 读。
/// </summary>
public static class Vector3NormalizedFolding
{
    public static Vector3NormalizedFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = method.Blocks
            .SelectMany(block => SemanticReachability.Successors(block))
            .GroupBy(id => id)
            .ToDictionary(group => group.Key, group => group.Count());
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var replacements = new List<(SemanticExpression.Local Normalized, Dictionary<int, string> Components)>();
        var nextLocal = NextLocalId(method);
        foreach (var block in method.Blocks)
        {
            var current = rewritten.GetValueOrDefault(block.Id, block);
            if (!TryFold(
                    current,
                    blocks,
                    predecessors,
                    definitions,
                    nextLocal,
                    out var next,
                    out var vector,
                    out var components))
            {
                continue;
            }

            rewritten[block.Id] = next;
            replacements.Add((vector, components));
            nextLocal++;
        }

        if (replacements.Count == 0)
        {
            return new Vector3NormalizedFoldingResult(method, 0);
        }

        foreach (var (normalized, components) in replacements)
        {
            foreach (var block in method.Blocks)
            {
                var current = rewritten.GetValueOrDefault(block.Id, block);
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(current.Statements.Length);
                var changed = false;
                foreach (var statement in current.Statements)
                {
                    var next = Rewrite(statement, components, normalized);
                    changed |= !ReferenceEquals(next, statement);
                    statements.Add(next);
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(
                        current.Id,
                        statements.ToImmutable(),
                        current.ExceptionSuccessors);
                }
            }
        }

        return new Vector3NormalizedFoldingResult(
            SemanticReachability.KeepReachable(method, rewritten),
            replacements.Count);
    }

    private static bool TryFold(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int nextLocal,
        out SemanticBlock rewritten,
        out SemanticExpression.Local normalized,
        out Dictionary<int, string> components)
    {
        rewritten = block;
        normalized = null!;
        components = [];
        if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
            || !TryMagnitudeCompare(
                branch.Condition,
                definitions,
                out var vector,
                out var zeroOnTrue))
        {
            return false;
        }

        var type = vector.Type is TypeConstraint.ManagedValue managed
            ? managed.Type
            : new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", "Vector3");
        var zeroBlock = SkipEmpty(blocks, zeroOnTrue ? branch.TrueBlock : branch.FalseBlock);
        var divBlock = SkipEmpty(blocks, zeroOnTrue ? branch.FalseBlock : branch.TrueBlock);
        if (Arm(zeroBlock, blocks, predecessors) is not { } zeros
            || Arm(divBlock, blocks, predecessors) is not { } divided
            || !TryDivideArm(divided, vector, definitions, out components)
            || !TryZeroArm(zeros, components, type)
            || JoinOf(divided, blocks) != JoinOf(zeros, blocks)
            || JoinOf(divided, blocks) is not { } join)
        {
            components = [];
            return false;
        }

        var evidence = branch.Evidence.Union(vector.Evidence);
        var vectorType = new TypeConstraint.ManagedValue(type, evidence);
        normalized = new SemanticExpression.Local(nextLocal, "normalized", vectorType, evidence);
        var statements = block.Statements[..^1]
            .Add(
                new SemanticStatement.Assign(
                    normalized,
                    new SemanticExpression.Call(
                        new MethodKey(type, "get_normalized"),
                        "get_normalized",
                        vector,
                        [],
                        CallDispatch.Direct,
                        vectorType,
                        evidence),
                    evidence))
            .Add(new SemanticStatement.Branch(join, branch.Evidence));
        rewritten = new SemanticBlock(block.Id, statements, block.ExceptionSuccessors);
        return true;
    }

    /// <summary>
    /// 一臂：从 <paramref name="start"/> 起沿无条件跳转走，后继只有这一个前驱、异常后继相同时并进来——降层给 φ 拷贝建的边块会把一臂拆成几段
    /// （Car.FixedUpdate：<c>B94: y, z → B275: x → 汇合</c>）。返回并好的语句（末句是跳出这串的 Branch），走不通为 null。
    /// </summary>
    private static SemanticBlock? Arm(int start, IReadOnlyDictionary<int, SemanticBlock> blocks, IReadOnlyDictionary<int, int> predecessors)
    {
        if (!blocks.TryGetValue(start, out var first))
        {
            return null;
        }

        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        var seen = new HashSet<int>();
        var current = first;
        while (seen.Add(current.Id) && current.Statements.LastOrDefault() is SemanticStatement.Branch jump)
        {
            statements.AddRange(current.Statements[..^1]);
            if (predecessors.GetValueOrDefault(jump.TargetBlock) != 1
                || !blocks.TryGetValue(jump.TargetBlock, out var next)
                || !next.ExceptionSuccessors.SequenceEqual(first.ExceptionSuccessors))
            {
                statements.Add(jump);
                return new SemanticBlock(first.Id, statements.ToImmutable(), first.ExceptionSuccessors);
            }

            current = next;
        }

        return null;
    }

    private static bool TryMagnitudeCompare(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression vector,
        out bool zeroOnTrue)
    {
        vector = default!;
        zeroOnTrue = false;
        // 条件折叠常把分支写成 `!(mag > eps)`（AimInputPanel.GetPos、Car、DynamicShadowMap）：取反只是换了哪一臂是零。
        if (SemanticDefinitions.Deref(condition, definitions) is SemanticExpression.Unary { Operator: "!", Operand: var negated })
        {
            if (!TryMagnitudeCompare(negated, definitions, out vector, out var zeroOnFalse))
            {
                return false;
            }

            zeroOnTrue = !zeroOnFalse;
            return true;
        }

        if (SemanticDefinitions.Deref(condition, definitions) is not SemanticExpression.Binary
            {
                Operator: "<" or "<=" or ">" or ">="
            } compare)
        {
            return false;
        }

        if (TryMagnitude(compare.Left, definitions, out vector)
            && IsKEpsilon(compare.Right, definitions))
        {
            zeroOnTrue = compare.Operator is "<" or "<=";
            return true;
        }

        if (TryMagnitude(compare.Right, definitions, out vector)
            && IsKEpsilon(compare.Left, definitions))
        {
            zeroOnTrue = compare.Operator is ">" or ">=";
            return true;
        }

        return false;
    }

    private static bool TryMagnitude(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression vector)
    {
        vector = default!;
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Call call
            || !IsName(call.Method?.Name ?? call.DisplayName, "magnitude")
            || call.Receiver is null)
        {
            return false;
        }

        vector = call.Receiver;
        return true;
    }

    private static bool TryDivideArm(
        SemanticBlock block,
        SemanticExpression vector,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out Dictionary<int, string> components)
    {
        components = new Dictionary<int, string>();
        if (block.Statements.Length < 4
            || block.Statements[^1] is not SemanticStatement.Branch)
        {
            return false;
        }

        foreach (var statement in block.Statements[..^1])
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                }
                || !TryScaledComponent(value, vector, definitions, out var name))
            {
                return false;
            }

            if (!components.TryAdd(local.Id, name))
            {
                return false;
            }
        }

        return components.Count == 3
            && components.Values.ToHashSet(StringComparer.Ordinal).SetEquals(["x", "y", "z"]);
    }

    /// <summary>
    /// 零臂：每个分量局部各赋一次 0，或赋同一类型 <c>zero</c> 的同名分量——<c>Normalize</c> 的体是 <c>return zero;</c>，
    /// 取值器 <c>zero</c> 读的是静态只读字段，内联之后就是按分量读那个静态块（RFShard.GetSlicePlane、Car.ClampContactNormalSpeeds）。
    /// </summary>
    private static bool TryZeroArm(
        SemanticBlock block,
        IReadOnlyDictionary<int, string> components,
        TypeKey type)
    {
        if (block.Statements.Length != components.Count + 1
            || block.Statements[^1] is not SemanticStatement.Branch)
        {
            return false;
        }

        var seen = new HashSet<int>();
        foreach (var statement in block.Statements[..^1])
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                }
                || !components.TryGetValue(local.Id, out var component)
                || !seen.Add(local.Id)
                || !(IsZero(value) || IsZeroVectorComponent(value, type, component)))
            {
                return false;
            }
        }

        return seen.Count == components.Count;
    }

    private static bool TryScaledComponent(
        SemanticExpression expression,
        SemanticExpression vector,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out string component)
    {
        component = "";
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Binary
            {
                Operator: "/" or "/f"
            } binary)
        {
            return false;
        }

        SemanticExpression field;
        if (IsMagnitudeOf(binary.Right, vector, definitions))
        {
            field = binary.Left;
        }
        else if (IsMagnitudeOf(binary.Left, vector, definitions))
        {
            field = binary.Right;
        }
        else
        {
            return false;
        }

        if (SemanticDefinitions.Deref(field, definitions) is not SemanticExpression.Field
            {
                Receiver: { } receiver,
                Key.Name: var name
            }
            || name is not ("x" or "y" or "z")
            || !Same(receiver, vector, definitions))
        {
            return false;
        }

        component = name;
        return true;
    }

    private static bool IsMagnitudeOf(
        SemanticExpression expression,
        SemanticExpression vector,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        TryMagnitude(expression, definitions, out var receiver)
        && Same(receiver, vector, definitions);

    private static int? JoinOf(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        block.Statements.LastOrDefault() is SemanticStatement.Branch branch
            ? SkipEmpty(blocks, branch.TargetBlock)
            : null;

    private static int SkipEmpty(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int id)
    {
        var seen = new HashSet<int>();
        var current = id;
        while (seen.Add(current)
            && blocks.TryGetValue(current, out var block)
            && block.Statements.Length == 1
            && block.Statements[0] is SemanticStatement.Branch jump)
        {
            current = jump.TargetBlock;
        }

        return current;
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, string> components,
        SemanticExpression.Local normalized) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, components, normalized)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, components, normalized)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, components, normalized) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, components, normalized)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, components, normalized)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, components, normalized)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, string> components,
        SemanticExpression.Local normalized)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], components, normalized);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, string> components,
        SemanticExpression.Local normalized)
    {
        if (expression is SemanticExpression.Local local
            && components.TryGetValue(local.Id, out var name))
        {
            return new SemanticExpression.Field(
                new FieldKey(
                    normalized.Type is TypeConstraint.ManagedValue managed
                        ? managed.Type
                        : new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", "Vector3"),
                    name),
                normalized,
                false,
                local.Type,
                local.Evidence);
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, components, normalized)
                    : null,
                Arguments = Rewrite(call.Arguments, components, normalized)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, components, normalized)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, components, normalized),
                Right = Rewrite(binary.Right, components, normalized)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, components, normalized) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, components, normalized) },
            SemanticExpression.NewObject created =>
                created with { Arguments = Rewrite(created.Arguments, components, normalized) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, components, normalized),
                Index = Rewrite(element.Index, components, normalized),
                Second = element.Second is { } trailing ? Rewrite(trailing, components, normalized) : null
            },
            _ => expression
        };
    }

    private static bool IsKEpsilon(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.Constant
        {
            Value: { } value
        }
        && value switch
        {
            float real => MathF.Abs(real - 1e-5f) <= 1e-8f,
            double real => Math.Abs(real - 1e-5) <= 1e-8,
            _ => false
        };

    private static bool IsZeroVectorComponent(SemanticExpression expression, TypeKey type, string component) =>
        expression is SemanticExpression.Field
        {
            Key.Name: var name,
            Receiver: SemanticExpression.Field { Key: { Name: "zero", DeclaringType: var owner }, Receiver: null, IsStatic: true }
        }
        && string.Equals(name, component, StringComparison.Ordinal)
        && TypeKey.SameDefinition(owner, type);

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && value is 0 or 0L or 0UL or 0f or 0d or 0u;

    private static bool IsName(string actual, string expected) =>
        actual.Equals(expected, StringComparison.Ordinal)
        || actual.Equals("get_" + expected, StringComparison.Ordinal);

    private static bool Same(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var first = SemanticDefinitions.Deref(left, definitions);
        var second = SemanticDefinitions.Deref(right, definitions);
        return first is SemanticExpression.Local leftLocal
            && second is SemanticExpression.Local rightLocal
                ? leftLocal.Id == rightLocal.Id
                : first.Equals(second);
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        return max + 1;
    }
}
