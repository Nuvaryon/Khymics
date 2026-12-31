using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record Vector3ArithmeticFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把按分量写回的 <c>v.x = a.x + b.x * t</c> / <c>v.y = …</c> / <c>v.z = …</c>
/// 收成一次 <c>v = a + b * t</c>。
///
/// Unity 的 <c>Ray.GetPoint</c> 就是 <c>origin + direction * distance</c>，il2cpp
/// 拆成 NEON 的 xy 打包加减再补标量 z。字段名必须是 <c>x</c>/<c>y</c>/<c>z</c>——
/// 这是 Vector3 的布局约定，不是某个游戏的字段。
/// </summary>
public static class Vector3ArithmeticFolding
{
    public static Vector3ArithmeticFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var next = RewriteBlock(block, definitions, ref folded);
            if (!ReferenceEquals(next, block))
            {
                rewritten[block.Id] = next;
            }
        }

        if (folded > 0)
        {
            return new Vector3ArithmeticFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
        }

        return FoldRayGetPoints(method);
    }

    public static Vector3ArithmeticFoldingResult FoldRayGetPoints(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var rayFolded = 0;
        var withRayPoints = SemanticExpressionMap.Map(method, expression =>
        {
            if (TryRayGetPoint(expression) is not { } point)
            {
                return expression;
            }

            rayFolded++;
            return point;
        });
        return rayFolded == 0
            ? new Vector3ArithmeticFoldingResult(method, 0)
            : new Vector3ArithmeticFoldingResult(withRayPoints, rayFolded);
    }

    private static SemanticBlock RewriteBlock(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var reachable = definitions.ToDictionary(entry => entry.Key, entry => entry.Value);
        var groups = new List<(SemanticExpression Receiver, ComponentWrites Group)>();
        var invalidatedGroups = new HashSet<ComponentWrites>();
        var redundant = new HashSet<int>();
        var wholes = new List<(SemanticExpression Target, int Index, SemanticExpression Value)>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];

            foreach (var (groupRecv, group) in groups)
            {
                if (!invalidatedGroups.Contains(group) && GroupClobberedOrRead(statement, groupRecv, group, reachable))
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: { } writeRecv, Key.Name: var comp } }
                        && comp is "x" or "y" or "z"
                        && Same(writeRecv, groupRecv))
                    {
                        // Own component write in the group does not invalidate unless RHS aliases written component
                    }
                    else
                    {
                        invalidatedGroups.Add(group);
                    }
                }
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: { } stored,
                        Key: { DeclaringType: var fieldOwner, Name: var copiedField }
                    },
                    Value: { } copiedValue
                }
                && TryGetWhole(wholes, stored, out var prior)
                && IsVector3Owner(stored, fieldOwner)
                && TryComponent(copiedValue, copiedField, reachable, out var source)
                && Same(
                    SemanticDefinitions.Deref(prior.Value, reachable),
                    source))
            {
                redundant.Add(index);
                continue;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                reachable[local.Id] = assign.Value;
                RemoveWhole(wholes, local);
            }
            else if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { Receiver: var writeReceiver } writeField
                })
            {
                RemoveWhole(wholes, writeField);
                if (writeReceiver is not null)
                {
                    RemoveWhole(wholes, writeReceiver);
                }
            }
            else if (statement is SemanticStatement.StoreIntrinsic
                or SemanticStatement.Assign { Target: SemanticExpression.ArrayElement or SemanticExpression.Dereference })
            {
                wholes.Clear();
            }

            if (SemanticExpressionWalk.All(statement).Any(expr =>
                expr is SemanticExpression.Call call && !KnownPureCalls.IsPure(call)
                || expr is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect" }
                || expr is SemanticExpression.AddressOf
                || expr is SemanticExpression.Unary { Operator: "addressof" or "&" or "ref" or "out" }))
            {
                wholes.Clear();
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: { } copied,
                    Value: { } whole
                }
                && copied is not SemanticExpression.Field)
            {
                SetWhole(wholes, copied, index, whole);
            }

            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: { } receiver,
                        Key: { DeclaringType: var declType, Name: var component }
                    } field
                } written
                || component is not ("x" or "y" or "z")
                || !IsVector3Owner(receiver, declType)
                || !TryScaleAdd(
                    written.Value,
                    component,
                    reachable,
                    out var left,
                    out var right,
                    out var scale))
            {
                continue;
            }

            if (!TryGetGroup(groups, receiver, out var targetGroup))
            {
                targetGroup = new ComponentWrites(receiver, field.Key.DeclaringType, written.Evidence);
                groups.Add((receiver, targetGroup));
            }

            if (!invalidatedGroups.Contains(targetGroup)
                && !targetGroup.TryAdd(component, index, left, right, scale))
            {
                invalidatedGroups.Add(targetGroup);
            }
        }

        var replacements = new List<(int First, HashSet<int> Drop, SemanticStatement Assign)>();
        foreach (var (_, group) in groups)
        {
            if (invalidatedGroups.Contains(group) || !group.TryBuild(out var target, out var value, out var drop))
            {
                continue;
            }

            replacements.Add(
                (drop.Min(),
                    drop,
                    new SemanticStatement.Assign(target, value, group.Evidence)));
        }

        if (replacements.Count == 0 && redundant.Count == 0)
        {
            return block;
        }

        var dropped = replacements.SelectMany(item => item.Drop).ToHashSet();
        dropped.UnionWith(redundant);
        var byFirst = replacements.ToDictionary(item => item.First);
        var rebuilt = ImmutableArray.CreateBuilder<SemanticStatement>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (byFirst.TryGetValue(index, out var replacement))
            {
                rebuilt.Add(replacement.Assign);
                folded++;
                continue;
            }

            if (dropped.Contains(index))
            {
                if (redundant.Contains(index) && !byFirst.ContainsKey(index))
                {
                    folded++;
                }

                continue;
            }

            rebuilt.Add(block.Statements[index]);
        }

        return new SemanticBlock(block.Id, rebuilt.ToImmutable(), block.ExceptionSuccessors);
    }

    private static bool TryScaleAdd(
        SemanticExpression expression,
        string component,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out SemanticExpression right,
        out SemanticExpression scale)
    {
        left = default!;
        right = default!;
        scale = default!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.Binary { Operator: "+" or "+f" } add)
        {
            return false;
        }

        if (TryComponent(add.Left, component, definitions, out left)
            && TryScaledComponent(add.Right, component, definitions, out right, out scale))
        {
            return true;
        }

        if (TryComponent(add.Right, component, definitions, out left)
            && TryScaledComponent(add.Left, component, definitions, out right, out scale))
        {
            return true;
        }

        return false;
    }

    private static bool TryScaledComponent(
        SemanticExpression expression,
        string component,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression vector,
        out SemanticExpression scale)
    {
        vector = default!;
        scale = default!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.Binary { Operator: "*" or "*f" } mul)
        {
            return false;
        }

        if (TryComponent(mul.Left, component, definitions, out vector)
            && IsScalar(mul.Right, definitions))
        {
            // 不要 Deref 成定义式：enter 常常是多块共用的局部，Deref 会变成
            // `(dotP - dotO) / vdot`，Same() 对不上另一条仍拿局部的分量。
            scale = mul.Right;
            return true;
        }

        if (TryComponent(mul.Right, component, definitions, out vector)
            && IsScalar(mul.Left, definitions))
        {
            scale = mul.Left;
            return true;
        }

        return false;
    }

    private static bool TryComponent(
        SemanticExpression expression,
        string component,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression receiver)
    {
        receiver = default!;
        if (SemanticDefinitions.Deref(expression, definitions) is not SemanticExpression.Field
            {
                Receiver: { } value,
                Key.Name: { } name
            }
            || name != component)
        {
            return false;
        }

        receiver = SemanticDefinitions.Deref(value, definitions);
        return true;
    }

    private static bool IsScalar(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current.Type is TypeConstraint.Float or TypeConstraint.Integer
            || current is SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Constant;
    }

    private static bool IsVector3Owner(SemanticExpression receiver, TypeKey declaringType)
    {
        if (receiver.Type is TypeConstraint.ManagedValue managed && managed.Type.Name is not ("Vector3" or ""))
        {
            return managed.Type.Name == "Vector3" && managed.Type.Namespace == "UnityEngine";
        }

        return declaringType.Name == "Vector3" && declaringType.Namespace == "UnityEngine";
    }

    private static bool TryGetWhole(
        List<(SemanticExpression Target, int Index, SemanticExpression Value)> wholes,
        SemanticExpression target,
        out (int Index, SemanticExpression Value) found)
    {
        foreach (var entry in wholes)
        {
            if (Same(entry.Target, target))
            {
                found = (entry.Index, entry.Value);
                return true;
            }
        }

        found = default;
        return false;
    }

    private static void SetWhole(
        List<(SemanticExpression Target, int Index, SemanticExpression Value)> wholes,
        SemanticExpression target,
        int index,
        SemanticExpression value)
    {
        for (var i = 0; i < wholes.Count; i++)
        {
            if (Same(wholes[i].Target, target))
            {
                wholes[i] = (target, index, value);
                return;
            }
        }

        wholes.Add((target, index, value));
    }

    private static void RemoveWhole(
        List<(SemanticExpression Target, int Index, SemanticExpression Value)> wholes,
        SemanticExpression target)
    {
        for (var i = wholes.Count - 1; i >= 0; i--)
        {
            if (Same(wholes[i].Target, target)
                || ReferencesReceiver(wholes[i].Target, target)
                || ReferencesReceiver(wholes[i].Value, target))
            {
                wholes.RemoveAt(i);
            }
        }
    }

    private static bool TryGetGroup(
        List<(SemanticExpression Receiver, ComponentWrites Group)> groups,
        SemanticExpression receiver,
        out ComponentWrites group)
    {
        foreach (var entry in groups)
        {
            if (Same(entry.Receiver, receiver))
            {
                group = entry.Group;
                return true;
            }
        }

        group = null!;
        return false;
    }

    private static bool GroupClobberedOrRead(
        SemanticStatement statement,
        SemanticExpression groupReceiver,
        ComponentWrites group,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!group.HasWrites)
        {
            return false;
        }

        if (statement is SemanticStatement.Assign assign)
        {
            if (ReferencesReceiver(assign.Value, groupReceiver))
            {
                return true;
            }

            if (assign.Target is SemanticExpression.Local targetLocal)
            {
                return group.UsesExpression(targetLocal) || ReferencesReceiver(groupReceiver, targetLocal);
            }

            if (assign.Target is SemanticExpression.Field targetField && targetField.Receiver is { } tfRecv)
            {
                if (Same(tfRecv, groupReceiver))
                {
                    return targetField.Key.Name is not ("x" or "y" or "z")
                        || group.HasWritten(targetField.Key.Name);
                }

                return group.UsesReceiver(tfRecv);
            }

            return true;
        }

        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            if (expr is SemanticExpression.Call call && !KnownPureCalls.IsPure(call))
            {
                return true;
            }

            if (Same(expr, groupReceiver))
            {
                return true;
            }
        }

        return false;
    }

    private static bool ReferencesReceiver(SemanticExpression expression, SemanticExpression target) =>
        SemanticExpressionWalk.All(expression).Any(node => Same(node, target));

    private static bool Same(
        SemanticExpression left,
        SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && (first.Receiver is null && second.Receiver is null
                    || first.Receiver is { } leftReceiver
                    && second.Receiver is { } rightReceiver
                    && Same(leftReceiver, rightReceiver)),
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                Equals(first.Value, second.Value),
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && CallArguments(first).Length == CallArguments(second).Length
                && (first.Receiver is null && second.Receiver is null
                    || first.Receiver is { } leftReceiver
                    && second.Receiver is { } rightReceiver
                    && Same(leftReceiver, rightReceiver))
                && CallArguments(first).Zip(CallArguments(second), Same).All(same => same),
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator
                && Same(first.Left, second.Left)
                && Same(first.Right, second.Right),
            (SemanticExpression.Unary first, SemanticExpression.Unary second) =>
                first.Operator == second.Operator
                && Same(first.Operand, second.Operand),
            (SemanticExpression.Call getter, SemanticExpression.Field field)
                when IsGetter(getter.DisplayName, field.Key.Name) =>
                getter.Receiver is { } getReceiver
                && field.Receiver is { } fieldReceiver
                && Same(getReceiver, fieldReceiver)
                || getter.Receiver is null && field.Receiver is null && field.IsStatic,
            (SemanticExpression.Field field, SemanticExpression.Call getter)
                when IsGetter(getter.DisplayName, field.Key.Name) =>
                getter.Receiver is { } getReceiver
                && field.Receiver is { } fieldReceiver
                && Same(getReceiver, fieldReceiver)
                || getter.Receiver is null && field.Receiver is null && field.IsStatic,
            _ => false
        };

    private static ImmutableArray<SemanticExpression> CallArguments(SemanticExpression.Call call) =>
        call.Arguments.IsDefault ? [] : call.Arguments;

    private static bool IsGetter(string displayName, string field) =>
        displayName.Equals(field, StringComparison.Ordinal)
        || displayName.Equals("get_" + field, StringComparison.Ordinal);

    private sealed class ComponentWrites(
        SemanticExpression receiver,
        TypeKey type,
        EvidenceSet evidence)
    {
        private readonly Dictionary<string, Write> _writes = new(StringComparer.Ordinal);

        public EvidenceSet Evidence { get; } = evidence;

        public bool HasWrites => _writes.Count > 0;

        public bool HasWritten(string component) => _writes.ContainsKey(component);

        public bool UsesExpression(SemanticExpression expr) =>
            _writes.Values.Any(w =>
                ReferencesReceiver(w.Left, expr)
                || ReferencesReceiver(w.Right, expr)
                || ReferencesReceiver(w.Scale, expr));

        public bool UsesReceiver(SemanticExpression recv) =>
            UsesExpression(recv);

        public bool TryAdd(
            string component,
            int index,
            SemanticExpression left,
            SemanticExpression right,
            SemanticExpression scale)
        {
            if (_writes.ContainsKey(component)
                || _writes.Count > 0
                    && _writes.Values.Any(write =>
                        !Same(write.Left, left)
                        || !Same(write.Right, right)
                        || !Same(write.Scale, scale)))
            {
                return false;
            }

            _writes[component] = new Write(index, left, right, scale);
            return true;
        }

        public bool TryBuild(
            out SemanticExpression target,
            out SemanticExpression value,
            out HashSet<int> drop)
        {
            target = default!;
            value = default!;
            drop = [];
            if (!_writes.ContainsKey("x")
                || !_writes.ContainsKey("y")
                || !_writes.ContainsKey("z"))
            {
                return false;
            }

            var sample = _writes["x"];
            if (_writes.Values.Any(write =>
                    !Same(write.Left, sample.Left)
                    || !Same(write.Right, sample.Right)
                    || !Same(write.Scale, sample.Scale)))
            {
                return false;
            }

            var vector = new TypeConstraint.ManagedValue(type, Evidence);
            target = receiver;
            value = new SemanticExpression.Binary(
                "+f",
                sample.Left,
                new SemanticExpression.Binary(
                    "*f",
                    sample.Right,
                    sample.Scale,
                    vector,
                    Evidence),
                vector,
                Evidence);
            drop = _writes.Values.Select(write => write.Index).ToHashSet();
            return true;
        }

        private sealed record Write(
            int Index,
            SemanticExpression Left,
            SemanticExpression Right,
            SemanticExpression Scale);
    }

    private static SemanticExpression? TryRayGetPoint(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" or "+f" } add)
        {
            return null;
        }

        if (TryRayOrigin(add.Left, out var ray, out var origin)
            && TryRayScaledDirection(add.Right, ray, out var distance))
        {
            return BuildRayGetPoint(origin, ray, distance, expression);
        }

        if (TryRayOrigin(add.Right, out ray, out origin)
            && TryRayScaledDirection(add.Left, ray, out distance))
        {
            return BuildRayGetPoint(origin, ray, distance, expression);
        }

        return null;
    }

    private static bool TryRayScaledDirection(
        SemanticExpression expression,
        SemanticExpression ray,
        out SemanticExpression distance)
    {
        distance = default!;
        if (expression is not SemanticExpression.Binary { Operator: "*" or "*f" } mul)
        {
            return false;
        }

        if (TryRayDirection(mul.Left, ray) && IsRayDistanceScale(mul.Right))
        {
            distance = mul.Right;
            return true;
        }

        if (TryRayDirection(mul.Right, ray) && IsRayDistanceScale(mul.Left))
        {
            distance = mul.Left;
            return true;
        }

        return false;
    }

    private static bool TryRayOrigin(
        SemanticExpression expression,
        out SemanticExpression ray,
        out SemanticExpression origin)
    {
        origin = expression;
        return TryNamedRayAccess(expression, "origin", out ray);
    }

    private static bool TryRayDirection(SemanticExpression expression, SemanticExpression ray) =>
        TryNamedRayAccess(expression, "direction", out var other) && SameRayReceiver(ray, other);

    private static bool TryNamedRayAccess(
        SemanticExpression expression,
        string name,
        out SemanticExpression receiver)
    {
        receiver = default!;
        switch (expression)
        {
            case SemanticExpression.Call call
                when IsGetter(call.Method?.Name ?? call.DisplayName, name)
                    && call.Receiver is { } fromCall
                    && (call.Arguments.IsDefaultOrEmpty || call.Arguments.Length == 0):
                receiver = fromCall;
                return true;
            case SemanticExpression.Field { Receiver: { } fromField } field
                when IsGetter(field.Key.Name, name):
                receiver = fromField;
                return true;
            default:
                return false;
        }
    }

    private static bool IsRayDistanceScale(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float or TypeConstraint.Integer
        || expression is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant;

    private static SemanticExpression BuildRayGetPoint(
        SemanticExpression origin,
        SemanticExpression ray,
        SemanticExpression distance,
        SemanticExpression expression)
    {
        TypeKey? declared = ray.Type is TypeConstraint.ManagedValue managed ? managed.Type : null;
        var originOwner = origin is SemanticExpression.Call { Method: { } method } ? method.DeclaringType
            : origin is SemanticExpression.Field field ? field.Key.DeclaringType
            : (TypeKey?)null;
        var type = originOwner
            ?? declared
            ?? new TypeKey(
                origin is SemanticExpression.Field { Key.DeclaringType.Assembly: "UnityEngine.dll" }
                    || declared is { Assembly: "UnityEngine.dll" }
                    ? "UnityEngine.dll"
                    : "UnityEngine.CoreModule.dll",
                "UnityEngine",
                "Ray");
        return new SemanticExpression.Call(
            new MethodKey(type, "GetPoint"),
            "GetPoint",
            ray,
            [distance],
            CallDispatch.Direct,
            expression.Type,
            expression.Evidence);
    }

    private static bool SameRayReceiver(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) => first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) => first.Index == second.Index,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) => Equals(first.Value, second.Value),
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && (KnownPureCalls.IsPure(first) || KnownPureCalls.IsPureValueQuery(first) || KnownPureCalls.IsReadOnly(first))
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftReceiver && second.Receiver is { } rightReceiver && SameRayReceiver(leftReceiver, rightReceiver)))
                && CallArguments(first).Length == CallArguments(second).Length
                && CallArguments(first).Zip(CallArguments(second), SameRayReceiver).All(match => match),
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftField && second.Receiver is { } rightField && SameRayReceiver(leftField, rightField))),
            _ => false
        };
}
