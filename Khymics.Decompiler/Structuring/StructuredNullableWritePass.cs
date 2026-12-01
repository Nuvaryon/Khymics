using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// <c>Nullable&lt;T&gt;</c> 的 <c>hasValue</c> / <c>value</c> 是私有字段，源码写不到（CS0122）；写它们的只能是内联进来的构造和清零：
/// <list type="bullet">
/// <item><c>n.hasValue = 1; n.value = v</c>（紧挨着，先后不论）是 <c>n = v</c>。</item>
/// <item><c>n.hasValue = 0</c> 是 <c>n = null</c>。</item>
/// <item>单独写 0 到 <c>n.value</c> 或它的分量：<c>hasValue</c> 决定有没有值，这几个字节读不出来（清零新对象时按布局写的，<c>item.Min.value.x = 0f</c>）。</item>
/// <item><c>n.hasValue = h; n.value = v</c>（h 不是常量）：整颗拷贝拆开了。两边都从同一个可空值 r 来时是 <c>n = r</c>，否则是 <c>n = h ? v : null</c>。</item>
/// <item>只写了 <c>n.hasValue = r.HasValue</c>：<c>ldrh</c> 连值一起搬（<c>bool?</c> 就两个字节），读收窄成了首字段。源码写不到这个字段，写的只能是整颗。</item>
/// </list>
/// </summary>
public sealed class StructuredNullableWritePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return StructuredExpressionWalk.All(body).Any(node => node is SemanticExpression.Field { Key.Name: "hasValue" or "value", Key.DeclaringType: var owner } && CSharpTypeRenderer.IsNullable(owner))
            ? Block(body)
            : body;
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = StructuredRewrite.MapChildren(block.Statements[index], JumpScope.Root(null), (child, _) => Block(child));
            changed |= !ReferenceEquals(statement, block.Statements[index]);
            if (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target, Value: var value } assign } semantic)
            {
                output.Add(statement);
                continue;
            }

            if (HasValueOf(target) is { } flagged && IsConstant(value, out var flag))
            {
                if (flag == 0)
                {
                    output.Add(semantic with { Statement = assign with { Target = flagged, Value = new SemanticExpression.RuntimeIntrinsic("Default", [], flagged.Type, value.Evidence) } });
                    changed = true;
                    continue;
                }

                // n.hasValue = 1 紧跟 n.value = v。
                if (index + 1 < block.Statements.Length
                    && block.Statements[index + 1] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var next, Value: var stored } }
                    && WholeValueOf(next) is { } same
                    && StructuralEquality.Equal(same, flagged))
                {
                    output.Add(semantic with { Statement = assign with { Target = flagged, Value = stored } });
                    index++;
                    changed = true;
                    continue;
                }
            }

            if (HasValueOf(target) is { } tested && !IsConstant(value, out _))
            {
                // 两句之间可以夹几句给局部的纯读（g2 TerrainGLBExporter：`n.hasValue = r.HasValue; v = r.GetValueOrDefault(); n.value = new Vector3(v.x, v.y, v.z)`）：
                // 它们不读 n、不写 h 读的局部，h 挪到后面求值读到的还是同一个值。
                var gap = index + 1;
                while (gap < block.Statements.Length && gap <= index + 4 && IsGapRead(block.Statements[gap], tested, value))
                {
                    gap++;
                }

                if (gap < block.Statements.Length
                    && block.Statements[gap] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var payloadTarget, Value: var payload } }
                    && WholeValueOf(payloadTarget) is { } payloadOwner
                    && StructuralEquality.Equal(payloadOwner, tested))
                {
                    var whole = SourceOf(value) is { } from && StructuralEquality.Equal(from, SourceOf(payload) ?? tested)
                        ? from
                        : new SemanticExpression.RuntimeIntrinsic(
                            "ssa.select",
                            [value, new SemanticExpression.Unary("cast", payload, tested.Type, payload.Evidence), new SemanticExpression.RuntimeIntrinsic("Default", [], tested.Type, payload.Evidence)],
                            tested.Type,
                            payload.Evidence);
                    for (var kept = index + 1; kept < gap; kept++)
                    {
                        output.Add(block.Statements[kept]);
                    }

                    output.Add(semantic with { Statement = assign with { Target = tested, Value = whole } });
                    index = gap;
                    changed = true;
                    continue;
                }

                if (SourceOf(value) is { } alone)
                {
                    output.Add(semantic with { Statement = assign with { Target = tested, Value = alone } });
                    changed = true;
                    continue;
                }
            }

            if (WholeValueOf(target) is { } written)
            {
                // n.value = v 紧跟 n.hasValue = 1。
                if (index + 1 < block.Statements.Length
                    && block.Statements[index + 1] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var after, Value: var set } }
                    && HasValueOf(after) is { } other
                    && StructuralEquality.Equal(other, written)
                    && IsConstant(set, out var on)
                    && on != 0)
                {
                    output.Add(semantic with { Statement = assign with { Target = written } });
                    index++;
                    changed = true;
                    continue;
                }
            }

            if (ThroughValue(target) && IsZero(value))
            {
                changed = true;
                continue;
            }

            output.Add(statement);
        }

        return changed ? block with { Statements = [.. output] } : block;
    }

    /// <summary>夹在 hasValue 与 value 两句写之间、可以让 h 越过的一句：给局部赋一个只读局部 / 字段 / 内联取值器的值，不提到 n，h 不读这个局部。</summary>
    private static bool IsGapRead(StructuredStatement statement, SemanticExpression nullable, SemanticExpression flag) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var read } }
        && SemanticExpressionWalk.All(read).All(node => node is not (SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Lambda)
            && (node is not SemanticExpression.Call call || call.InlinedAccessor == InlinedAccessorKind.Getter || Semantics.KnownPureCalls.IsPure(call)))
        && !SemanticExpressionWalk.All(read).Any(node => StructuralEquality.Equal(node, nullable))
        && !SemanticExpressionWalk.All(flag).Any(node => node is SemanticExpression.Local { Id: var id } && id == local.Id);

    /// <summary>读 <c>r.HasValue</c> / <c>r.GetValueOrDefault()</c> / <c>r.hasValue</c> / <c>r.value</c> 的那个可空值 r。</summary>
    private static SemanticExpression? SourceOf(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Field { IsStatic: false, Key.Name: "hasValue" or "value", Key.DeclaringType: var owner, Receiver: { } receiver } when CSharpTypeRenderer.IsNullable(owner) => receiver,
            SemanticExpression.Call { Method: { Name: "get_HasValue" or "GetValueOrDefault" or "get_Value", DeclaringType: var owner }, Receiver: { } receiver, Arguments.IsDefaultOrEmpty: true } when CSharpTypeRenderer.IsNullable(owner) => receiver,
            _ => null
        };

    private static SemanticExpression? HasValueOf(SemanticExpression target) =>
        target is SemanticExpression.Field { IsStatic: false, Key.Name: "hasValue", Key.DeclaringType: var owner, Receiver: { } receiver } && CSharpTypeRenderer.IsNullable(owner)
            ? receiver
            : null;

    private static SemanticExpression? WholeValueOf(SemanticExpression target) =>
        target is SemanticExpression.Field { IsStatic: false, Key.Name: "value", Key.DeclaringType: var owner, Receiver: { } receiver } && CSharpTypeRenderer.IsNullable(owner)
            ? receiver
            : null;

    /// <summary><c>n.value</c> 本身或它里面的分量。</summary>
    private static bool ThroughValue(SemanticExpression target) =>
        WholeValueOf(target) is not null
        || target is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } && ThroughValue(receiver);

    /// <summary>hasValue 是 bool：写进去的常量可能已经定型成 <c>false</c> / <c>true</c>（g3 LoadingTimer.Unpause 的 <c>_startPause = null</c>）。</summary>
    private static bool IsConstant(SemanticExpression value, out long bits)
    {
        bits = 0;
        if (value is SemanticExpression.Constant { Value: bool flag })
        {
            bits = flag ? 1 : 0;
            return true;
        }

        return value is SemanticExpression.Constant && SemanticConstants.TryInt64(value, out bits);
    }

    private static bool IsZero(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
        || value is SemanticExpression.NewObject { Arguments: { IsDefaultOrEmpty: false } lanes } && lanes.All(IsZero)
        || value is SemanticExpression.Constant constant
            && (constant.Value is 0f or 0d || SemanticConstants.TryInt64(constant, out var bits) && bits == 0);
}
