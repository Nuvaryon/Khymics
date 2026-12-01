using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 紧接着就被整颗盖掉的字段写：<c>keys[0].m_OutWeight = keyframe.m_OutWeight; keys[0] = keyframe;</c>、<c>slotPos.z = pos.z; slotPos = pos;</c>。
/// clang 用两次重叠的写拷贝值类型（28 字节的 Keyframe 是两次 16 字节，Vector3 是 8 + 4 字节），语义层把其中一次认成整颗拷贝、
/// 另一次落成单个字段写并排在前面——这一句读不到：下一句把包含它的值类型存储整颗重写了。留着不光多一句，
/// 写的是私有字段时（Keyframe.m_OutWeight）还编不过（CS0122；trench、colordots 的 LeanTween / Tween 曲线表一处几十句）。
/// <para>
/// 判据全按 C# 语义：后一句的目标是前一句的目标本身或它的某个外层，中间每一层都是值类型（引用类型的话前一句改的是旧对象，不能删），
/// 目标的地址里没有调用；后一句的值不读这条访问链上的任何字段（C# 的字段互不重叠）、不读目标所在的局部，
/// 也没有调用（Unity 数学类型的纯函数与构造除外）；前一句的值不会抛；后一句的值不会抛，或者目标的地址本身不会抛——
/// 异常只可能出在两句共用的那个地址上，删掉前一句看不出差别。
/// </para>
/// </summary>
public sealed class StructuredOverwrittenStorePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, context.FieldLookup);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, IInstanceFieldLookup? lookup)
    {
        var statements = block.Statements
            .Select(statement => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => RewriteBlock(child, lookup)))
            .ToList();
        // 从后往前：删掉一句之后再前一句就紧挨着整颗写了（<c>keys[2].a = …; keys[2].b = …; keys[2] = k;</c>），
        // 且允许跨过同一值类型根上纯且不相交的兄弟字段写（如 <c>b.extents = default; b.center = c; b.extents = e;</c>）。
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = statements.Count - 1; index >= 0; index--)
        {
            var dropped = false;
            for (var later = output.Count - 1; later >= 0; later--)
            {
                if (Overwritten(statements[index], output[later]))
                {
                    dropped = true;
                    break;
                }

                if (!CanScanPast(statements[index], output[later], lookup))
                {
                    break;
                }
            }

            if (dropped)
            {
                continue;
            }

            output.Add(statements[index]);
        }

        output.Reverse();
        return output.Count == block.Statements.Length
            && output.Zip(block.Statements).All(pair => ReferenceEquals(pair.First, pair.Second))
                ? block
                : StructuredStatementFactory.Block(output);
    }

    private static bool TryStore(StructuredStatement statement, out SemanticExpression target, out SemanticExpression value)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: var assignedTarget, Value: var assignedValue }
            }:
                target = UnwrapBacking(assignedTarget);
                value = assignedValue;
                return true;
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        InlinedAccessor: InlinedAccessorKind.Setter,
                        InlinedField: { } setterField,
                        Receiver: { } setterReceiver,
                        Arguments: [var setterValue]
                    } call
                }
            }:
                target = new SemanticExpression.Field(setterField, UnwrapBacking(setterReceiver), false, setterValue.Type, call.Evidence);
                value = setterValue;
                return true;
            default:
                target = null!;
                value = null!;
                return false;
        }
    }

    private static SemanticExpression UnwrapBacking(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            InlinedAccessor: InlinedAccessorKind.Getter,
            InlinedField: { } field,
            Receiver: { } receiver,
            Type: var type,
            Evidence: var evidence
        }
            ? new SemanticExpression.Field(field, UnwrapBacking(receiver), false, type, evidence)
            : expression;

    private static bool Overwritten(StructuredStatement first, StructuredStatement second) =>
        TryStore(first, out var written, out var stored)
        && TryStore(second, out var whole, out var value)
        && Path(written, whole, value) is { } path
        && SemanticSubstitution.CannotThrow(stored)
        && (SemanticSubstitution.CannotThrow(value) || SemanticSubstitution.CannotThrow(whole))
        && Independent(value, path, whole);

    /// <summary>
    /// 夹在前后两次同位写之间的语句不会观测前一次写、不会改写目标地址、也不会抛异常时，可安全跨过它继续向前找覆写。
    /// 仅放行：向同一值类型接收者的不相交兄弟字段写入（且非显式布局同偏移联合字段），或向目标地址无关的局部写入。
    /// </summary>
    private static bool CanScanPast(StructuredStatement first, StructuredStatement between, IInstanceFieldLookup? lookup)
    {
        if (!TryStore(first, out var written, out var stored)
            || !SemanticSubstitution.CannotThrow(stored)
            || !TryStore(between, out var midTarget, out var midValue)
            || !SemanticSubstitution.CannotThrow(midValue)
            || !SemanticSubstitution.CannotThrow(midTarget))
        {
            return false;
        }

        // 中间语句的值绝不能读到前一次写的位置，也不能触发有副作用的调用。
        var writtenFields = new List<FieldKey>();
        for (var cursor = written; cursor is SemanticExpression.Field f; cursor = f.Receiver!)
        {
            writtenFields.Add(f.Key);
            if (f.Receiver is null)
            {
                break;
            }
        }

        if (!Independent(midValue, writtenFields, written))
        {
            return false;
        }

        if (midTarget is SemanticExpression.Local midLocal)
        {
            return !SemanticExpressionWalk.All(written).OfType<SemanticExpression.Local>().Any(loc => loc.Id == midLocal.Id);
        }

        if (midTarget is SemanticExpression.Parameter midParam)
        {
            return !SemanticExpressionWalk.All(written).OfType<SemanticExpression.Parameter>().Any(p => p.Index == midParam.Index);
        }

        if (written is SemanticExpression.Field { IsStatic: false, Receiver: { } wRec } wField
            && midTarget is SemanticExpression.Field { IsStatic: false, Receiver: { } mRec } mField
            && SameLocation(wRec, mRec)
            && wField.Key.Name != mField.Key.Name)
        {
            // 显式布局联合体（任意字节区间重叠的不同字段，如 offset 0 的 int 与 offset 2 的 short）不得视作不相交。
            if (lookup is not null
                && wRec.Type is TypeConstraint.ManagedValue { Type: var ownerType }
                && SemanticValueStability.FieldsOverlapExplicitly(wField.Key, mField.Key, lookup, ownerType))
            {
                return false;
            }

            return true;
        }

        return false;
    }

    /// <summary>
    /// 前一句的目标顺着值类型字段往外走到后一句的目标，这一段上的字段键（目标相同就是空的一段）。
    /// 后一句的目标不是它本身或外层、或中间某一层不是值类型时为 null。被整颗写的那一层（后一句的目标本身）
    /// 定型不全时（数组元素 <c>keys[0]</c> 常停在 Unknown）看写进去的值：值是值类型，那处存储就是值类型。
    /// </summary>
    private static List<FieldKey>? Path(SemanticExpression written, SemanticExpression whole, SemanticExpression value)
    {
        var path = new List<FieldKey>();
        for (var current = written; ;)
        {
            if (SameLocation(current, whole))
            {
                return path;
            }

            if (current is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field
                || !(receiver.Type is TypeConstraint.ManagedValue
                    || value.Type is TypeConstraint.ManagedValue && SameLocation(receiver, whole)))
            {
                return null;
            }

            path.Add(field.Key);
            current = receiver;
        }
    }

    /// <summary>
    /// 两个地址是不是同一处存储：局部 / 形参按编号，字段按名字与接收者，数组元素按数组与各维下标，下标运算按运算符与两侧；整数常量按数值比
    /// （同一个下标 0 一处是 Int32、一处是 Int64——两次存储各自的立即数）。地址里有调用（两句各调一次）就不认。
    /// </summary>
    private static bool SameLocation(SemanticExpression left, SemanticExpression right) =>
        (UnwrapBacking(left), UnwrapBacking(right)) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) => first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) => first.Index == second.Index,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                SemanticConstants.TryInt64(first, out var a) && SemanticConstants.TryInt64(second, out var b) ? a == b : Equals(first.Value, second.Value),
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && (first.Receiver is null ? second.Receiver is null : second.Receiver is { } other && SameLocation(first.Receiver, other)),
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                SameLocation(first.Array, second.Array)
                && SameLocation(first.Index, second.Index)
                && (first.Second is null ? second.Second is null : second.Second is { } column && SameLocation(first.Second, column))
                && (first.ExtraIndices.IsDefaultOrEmpty ? second.ExtraIndices.IsDefaultOrEmpty
                    : !second.ExtraIndices.IsDefaultOrEmpty
                        && first.ExtraIndices.Length == second.ExtraIndices.Length
                        && first.ExtraIndices.Zip(second.ExtraIndices, SameLocation).All(same => same)),
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator && SameLocation(first.Left, second.Left) && SameLocation(first.Right, second.Right),
            (SemanticExpression.Unary first, SemanticExpression.Unary second) =>
                first.Operator == second.Operator && SameLocation(first.Operand, second.Operand),
            _ => false
        };

    /// <summary>
    /// 后一句的值读不到前一句写的那处：不读访问链上的字段（按字段名比，宁可多拒）、不读目标所在的局部，没有会读内存的调用。
    /// 数组元素的读不用管：它碰不到局部与字段；目标本身是数组元素时地址会抛，后一句的值就得不会抛，读数组元素已经过不了这一关。
    /// </summary>
    private static bool Independent(SemanticExpression value, List<FieldKey> path, SemanticExpression whole)
    {
        var root = Root(whole);
        var written = path.Select(key => key.Name).ToHashSet(StringComparer.Ordinal);
        if (whole is SemanticExpression.Field outer)
        {
            written.Add(outer.Key.Name);
        }

        return SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Field field => !written.Contains(field.Key.Name),
            SemanticExpression.Local local => !(root is SemanticExpression.Local { Id: var id } rootLocal
                && id == local.Id
                && (whole is SemanticExpression.Local || rootLocal.Type is not TypeConstraint.ManagedReference)),
            SemanticExpression.Parameter param => !(root is SemanticExpression.Parameter { Index: var idx } rootParam
                && idx == param.Index
                && (whole is SemanticExpression.Parameter || rootParam.Type is not TypeConstraint.ManagedReference)),
            SemanticExpression.Call call => KnownPureCalls.IsPure(call),
            SemanticExpression.NewObject created => KnownPureCalls.IsPure(created),
            SemanticExpression.RuntimeIntrinsic intrinsic => SemanticSubstitution.IsSelect(intrinsic.Name),
            SemanticExpression.Dereference or SemanticExpression.ArrayElement or SemanticExpression.Await
                or SemanticExpression.Lambda or SemanticExpression.StackAlloc => false,
            _ => true
        });
    }

    /// <summary>字段链底下的那颗（数组元素就是元素本身：读数组引用看不到元素里的写）。</summary>
    private static SemanticExpression Root(SemanticExpression target) =>
        target is SemanticExpression.Field { Receiver: { } receiver } ? Root(receiver) : target;
}
