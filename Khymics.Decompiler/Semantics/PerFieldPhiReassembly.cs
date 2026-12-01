using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public sealed record PerFieldPhiReassemblyResult(SemanticMethod Method, int Folded);

/// <summary>
/// 编译器的标量替换（SROA）把一颗值类型的 φ 拆成每个叶子字段一个 φ：每条来路给一组标量局部赋值——要么都取自同一颗值的叶子，要么全是 0——
/// 汇合之后再一个叶子一个叶子地写满一颗同类型的值类型局部（Newtonsoft JsonWriter.WriteValue：`value == null ? (Guid?)null : (Guid)value`
/// 拆成 hasValue、_a…_k 十二个 φ，输出成十二句私有字段读和 `hasValue ? (Guid?)new Guid(a, …, k) : default`）。
/// 这里做它的逆变换：每条来路上补一句整值局部 <c>w = 那颗值</c> / <c>w = default</c>，汇合处那串逐叶子写换成 <c>目标 = w</c>；
/// 只为这串写服务的分量局部随后没人读，由死局部消除删掉。
/// <para>
/// 判据只用定义—使用与 metadata 布局：逐叶子写正好写满目标类型的全部叶子（值类型字段往下展开，基元 / 枚举 / 引用是叶子）；
/// 每个叶子的值经只赋值一次、只用一次的拷贝回到一个在同几块里各赋值一次的局部；那几块里各叶子的值要么都是 0，要么是同一颗值上读的同一条叶子路径
/// （被收成取值器的读按它读的字段算，<see cref="SemanticExpression.Call.InlinedField"/>）。
/// </para>
/// </summary>
public static class PerFieldPhiReassembly
{
    private const int MaximumDepth = 4;

    public static PerFieldPhiReassemblyResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new PerFieldPhiReassemblyResult(method, 0);
        }

        var definitions = new Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>>();
        var uses = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign ? local : null;
                if (target is not null)
                {
                    if (!definitions.TryGetValue(target.Id, out var list))
                    {
                        definitions[target.Id] = list = [];
                    }

                    list.Add((block.Id, index, ((SemanticStatement.Assign)statement).Value));
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.Local used && !ReferenceEquals(used, target))
                    {
                        uses[used.Id] = uses.GetValueOrDefault(used.Id) + 1;
                    }
                }
            }
        }

        var constructors = lookup as ITrivialConstructorLookup;
        var assignedParameters = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Parameter assignedParam })
                {
                    assignedParameters.Add(assignedParam.Index);
                }
            }
        }

        var context = method.Method.DeclaringType;
        var inserts = new Dictionary<int, List<(int Before, SemanticStatement Statement)>>();
        var replaced = new Dictionary<int, List<(int Start, int Count, SemanticStatement Statement)>>();
        var claimed = new HashSet<int>();
        var packed = new Dictionary<SemanticExpression, SemanticExpression.Local>(ReferenceEqualityComparer.Instance);
        // 两格本来就是同一颗局部的两格（见 CarriedWhole）：直接换成那颗局部，不必每臂补整值赋值。
        var packedCarried = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
        var nextLocal = -1;
        var folded = 0;

        // 计划成了：每条来路补一句整值赋值，返回那颗整值局部。
        SemanticExpression.Local? Reassemble(TypeConstraint wholeType, List<(ImmutableArray<string> Path, SemanticExpression Value)> writes, EvidenceSet evidence)
        {
            if (wholeType is not TypeConstraint.ManagedValue { Type: { } type }
                || !Covers(type, [.. writes.Select(write => write.Path)], lookup, context, 0)
                || Plan(type, writes, definitions, uses, claimed, assignedParameters, lookup, context) is not { } plan)
            {
                return null;
            }

            if (nextLocal < 0)
            {
                nextLocal = method.Blocks
                    .SelectMany(item => item.Statements)
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .DefaultIfEmpty(0)
                    .Max() + 1;
            }

            var whole = new SemanticExpression.Local(nextLocal++, null, wholeType, evidence);
            foreach (var (arm, before, source) in plan)
            {
                if (!inserts.TryGetValue(arm, out var list))
                {
                    inserts[arm] = list = [];
                }

                list.Add((before, new SemanticStatement.Assign(
                    whole,
                    source ?? new SemanticExpression.RuntimeIntrinsic("Default", [], wholeType, evidence),
                    evidence)));
            }

            folded++;
            return whole;
        }

        foreach (var block in method.Blocks)
        {
            for (var start = 0; start < block.Statements.Length; start++)
            {
                // 汇合处逐叶子写满一颗值类型局部。
                if (Run(block.Statements, start, constructors, lookup, context) is var (root, statementCount, writes)
                    && Reassemble(root.Type, writes, block.Statements[start].Evidence) is { } whole)
                {
                    if (!replaced.TryGetValue(block.Id, out var runs))
                    {
                        replaced[block.Id] = runs = [];
                    }

                    runs.Add((start, statementCount, new SemanticStatement.Assign(root, whole, block.Statements[start].Evidence)));
                    start += statementCount - 1;
                    continue;
                }

                // 9–16 字节的 Nullable 经两个通用寄存器汇合，汇合处按两寄存器打包：`hasValue ? new T?(value) : default`。
                foreach (var node in SemanticExpressionWalk.All(block.Statements[start]))
                {
                    if (PackedNullable(node) is not var (hasValue, value))
                    {
                        continue;
                    }

                    if (CarriedWhole(hasValue, value, definitions, lookup, context) is { } carried)
                    {
                        packedCarried[node] = carried;
                        folded++;
                    }
                    else if (Reassemble(node.Type, [([NullableHasValue], hasValue), ([NullableValue], value)], node.Evidence) is { } packedWhole)
                    {
                        packed[node] = packedWhole;
                    }
                }
            }
        }

        if (folded == 0)
        {
            return new PerFieldPhiReassemblyResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (!inserts.ContainsKey(block.Id) && !replaced.ContainsKey(block.Id)
                && (packed.Count + packedCarried.Count == 0
                    || !block.Statements.SelectMany(SemanticExpressionWalk.All).Any(node => packed.ContainsKey(node) || packedCarried.ContainsKey(node))))
            {
                continue;
            }

            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 2);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                foreach (var (_, statement) in inserts.GetValueOrDefault(block.Id)?.Where(item => item.Before == index) ?? [])
                {
                    statements.Add(statement);
                }

                if (replaced.GetValueOrDefault(block.Id)?.FirstOrDefault(run => run.Start == index) is { Statement: { } single } run)
                {
                    statements.Add(single);
                    index += run.Count - 1;
                    continue;
                }

                statements.Add(packed.Count + packedCarried.Count == 0
                    ? block.Statements[index]
                    : SemanticExpressionRewrite.Statement(
                        block.Statements[index],
                        node => packed.TryGetValue(node, out var whole) ? whole : packedCarried.TryGetValue(node, out var carried) ? carried : node));
            }

            rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
        }

        return new PerFieldPhiReassemblyResult(
            DeadLocalElimination.Apply(SemanticReachability.KeepReachable(method, rewritten)).Method,
            folded);
    }

    /// <summary>
    /// 从 <paramref name="start"/> 起连着几句写同一颗值类型局部的字段（含已折回的平凡内联 setter，如 <c>t.set_mode(v)</c>）：
    /// 返回那颗局部、消费的语句条数，以及展开后的叶子路径与右值（右值为平凡值类型构造如 <c>new Color(r, g, b, a)</c> 时按构造字段展开成叶子）。
    /// </summary>
    private static (SemanticExpression.Local Root, int StatementCount, List<(ImmutableArray<string> Path, SemanticExpression Value)> Writes)? Run(
        ImmutableArray<SemanticStatement> statements,
        int start,
        ITrivialConstructorLookup? constructors,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        SemanticExpression.Local? root = null;
        var writes = new List<(ImmutableArray<string> Path, SemanticExpression Value)>();
        var statementCount = 0;
        for (var index = start; index < statements.Length; index++)
        {
            if (!TryFieldWrite(statements[index], out var owner, out var path, out var value)
                || owner is not SemanticExpression.Local local
                || root is not null && local.Id != root.Id)
            {
                break;
            }

            root ??= local;
            statementCount++;
            ExpandWriteValue(path, value, writes, constructors, lookup, context, depth: 0);
        }

        return root is null || statementCount < 2 ? null : (root, statementCount, writes);
    }

    private static bool TryFieldWrite(
        SemanticStatement statement,
        out SemanticExpression owner,
        out ImmutableArray<string> path,
        out SemanticExpression value)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var assigned }
            && FieldPath(target) is var (fieldOwner, fieldPath))
        {
            owner = fieldOwner;
            path = fieldPath;
            value = assigned;
            return true;
        }

        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    InlinedAccessor: InlinedAccessorKind.Setter,
                    InlinedField: { Name: var setterField },
                    Receiver: { } receiver,
                    Arguments: [var setterValue]
                }
            })
        {
            if (FieldPath(receiver) is var (nestedOwner, nestedPath))
            {
                owner = nestedOwner;
                path = nestedPath.Add(setterField);
                value = setterValue;
                return true;
            }

            owner = receiver;
            path = [setterField];
            value = setterValue;
            return true;
        }

        owner = null!;
        path = default;
        value = null!;
        return false;
    }

    private static void ExpandWriteValue(
        ImmutableArray<string> path,
        SemanticExpression value,
        List<(ImmutableArray<string> Path, SemanticExpression Value)> writes,
        ITrivialConstructorLookup? constructors,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int depth)
    {
        if (depth < 2
            && value is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue { Type: var createdType }, Arguments: { IsDefaultOrEmpty: false } args, Members.IsDefaultOrEmpty: true }
            && constructors?.TrivialConstructorFields(createdType, args.Length) is { IsDefaultOrEmpty: false } ctorFields
            && ctorFields.Length == args.Length)
        {
            for (var i = 0; i < args.Length; i++)
            {
                ExpandWriteValue(path.Add(ctorFields[i].Name), args[i], writes, constructors, lookup, context, depth + 1);
            }

            return;
        }

        writes.Add((path, value));
    }

    /// <summary>字段访问链：最里面的接收者和由外到内排好的字段名。被收成取值器的读（<c>s.GetValueOrDefault()</c>）按它读的字段算。</summary>
    private static (SemanticExpression Owner, ImmutableArray<string> Path)? FieldPath(SemanticExpression expression)
    {
        var names = new List<string>();
        var current = expression;
        for (var depth = 0; depth <= MaximumDepth; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.Name: var name }:
                    names.Add(name);
                    current = receiver;
                    continue;
                case SemanticExpression.Call
                {
                    InlinedAccessor: InlinedAccessorKind.Getter,
                    InlinedField: { Name: var read },
                    Receiver: { } owner,
                    Arguments.IsDefaultOrEmpty: true
                }:
                    names.Add(read);
                    current = owner;
                    continue;
            }

            break;
        }

        if (names.Count == 0)
        {
            return null;
        }

        names.Reverse();
        return (current, [.. names]);
    }

    /// <summary>
    /// 寄存器对里的一条 lane（<c>load.compound_part(v, k)</c>，lane 宽取它自己的整数宽度）正好是 v 的类型在 [k·宽, (k+1)·宽) 上的一个同宽字段：
    /// 按那个字段读（Nullable&lt;double&gt; 在 x0:x1 里，lane 1 就是 value）。字节对不上一个字段就不认。
    /// </summary>
    private static (SemanticExpression Owner, ImmutableArray<string> Path)? LanePath(SemanticExpression expression, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [{ Type: TypeConstraint.ManagedValue { Type: { } owner } } value, var lane],
                Type: TypeConstraint.Integer { Width: 64 }
            }
            || !SemanticConstants.TryInt64(lane, out var index)
            || index is < 0 or > 1
            || lookup.ValueTypeInstanceFields(owner, context) is not { IsDefaultOrEmpty: false } fields
            || fields.FirstOrDefault(field => field.Offset == index * 8) is not { } field
            || fields.Any(other => !ReferenceEquals(other, field) && other.Offset == field.Offset)
            || FieldWidth(field.Type, lookup, context) != 8)
        {
            return null;
        }

        return (value, [field.Key.Name]);
    }

    /// <summary>
    /// 这几条访问路径正好盖住这个值类型的全部字段、互不重叠：每个字段要么整颗写（路径到它为止），要么它是结构体、子字段被这几条路径同样盖满。
    /// 量不到布局（字段表不全、枚举）不算。
    /// </summary>
    private static bool Covers(TypeKey type, List<ImmutableArray<string>> paths, IInstanceFieldLookup lookup, TypeKey context, int depth)
    {
        if (depth > MaximumDepth
            || paths.Count == 0
            || paths.Any(path => path.IsEmpty)
            || lookup.ValueTypeInstanceFields(type, context) is not { IsDefaultOrEmpty: false } fields
            || fields.Any(field => field.Key.Name == "value__")
            || paths.Any(path => !fields.Any(field => field.Key.Name == path[0])))
        {
            return false;
        }

        // 显式布局的联合：叠在别的字段上的成员（Decimal 的 ulomidLE 叠在 lo、mid 上）没人写不要紧，它的字节都被写到的字段盖住就行。
        var coveredBytes = new List<(long Start, long End)>();
        var unwritten = new List<ValueTypeField>();
        foreach (var field in fields)
        {
            var group = paths.Where(path => path[0] == field.Key.Name).ToList();
            if (group.Count == 0)
            {
                unwritten.Add(field);
                continue;
            }

            if (group is not [{ Length: 1 }]
                && (group.Any(path => path.Length == 1)
                    || field.Type is not TypeConstraint.ManagedValue { Type: { } nested } managed
                    || IndirectResultAbi.IsPrimitive(managed)
                    || !Covers(nested, [.. group.Select(path => path[1..])], lookup, context, depth + 1)))
            {
                return false;
            }

            if (FieldWidth(field.Type, lookup, context) is not { } width)
            {
                return false;
            }

            coveredBytes.Add((field.Offset, field.Offset + width));
        }

        return unwritten.All(field =>
            FieldWidth(field.Type, lookup, context) is { } width
            && Enumerable.Range(field.Offset, (int)width).All(at => coveredBytes.Exists(range => range.Start <= at && at < range.End)));
    }

    private static long? FieldWidth(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) =>
        type is TypeConstraint.ManagedValue { Type: var key }
            ? lookup.UnboxedInstanceSize(key, context)
            : FrameSlotPromotion.Width(type);

    /// <summary>
    /// 每个叶子写的值回到一个 φ 局部（直接是分量 φ，或经字段/内联取值器读自一个承载整颗结构体的 φ，允许同个结构体 φ 被本串的多个叶子共享）；
    /// 这些 φ 局部在同几块里各赋值一次，每块里的值要么全是 0，要么是同一颗稳定源值（单赋值局部或未被重赋值的形参）上的这条叶子路径。
    /// 给出每块的插入位置（第一处 φ 赋值之前）和那颗值（全 0 时为 null）。
    /// </summary>
    private static List<(int Block, int Before, SemanticExpression? Source)>? Plan(
        TypeKey type,
        List<(ImmutableArray<string> Path, SemanticExpression Value)> writes,
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> definitions,
        Dictionary<int, int> uses,
        HashSet<int> claimed,
        HashSet<int> assignedParameters,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var bindings = new List<(int PhiId, ImmutableArray<string> SuffixPath)>(writes.Count);
        var phiUsesInRun = new Dictionary<int, int>();
        foreach (var (_, value) in writes)
        {
            if (Phi(value, definitions, uses, allowMultiUse: false) is { } directPhi
                && !claimed.Contains(directPhi))
            {
                bindings.Add((directPhi, []));
                phiUsesInRun[directPhi] = phiUsesInRun.GetValueOrDefault(directPhi) + 1;
                continue;
            }

            if (FieldPath(value) is var (ownerExpr, suffixPath)
                && Phi(ownerExpr, definitions, uses, allowMultiUse: true) is { } carrierPhi
                && !claimed.Contains(carrierPhi))
            {
                bindings.Add((carrierPhi, suffixPath));
                phiUsesInRun[carrierPhi] = phiUsesInRun.GetValueOrDefault(carrierPhi) + 1;
                continue;
            }

            return null;
        }

        // 每个非共享分量 φ 不能同时给两个不同字段用；共享的结构体承载 φ 必须所有使用都在当前这串重组里（或者至少能被安全替换）。
        var distinctPhis = bindings.Select(item => item.PhiId).Distinct().ToList();
        foreach (var (phiId, suffix) in bindings)
        {
            if (suffix.IsEmpty && phiUsesInRun[phiId] != 1)
            {
                return null;
            }
        }

        var arms = definitions[distinctPhis[0]].Select(definition => definition.Block).ToList();
        if (arms.Distinct().Count() != arms.Count
            || distinctPhis.Any(phi => !definitions[phi].Select(definition => definition.Block).OrderBy(id => id).SequenceEqual(arms.OrderBy(id => id))))
        {
            return null;
        }

        var plan = new List<(int Block, int Before, SemanticExpression? Source)>();
        foreach (var arm in arms)
        {
            SemanticExpression? source = null;
            var zero = 0;
            var first = int.MaxValue;
            for (var index = 0; index < writes.Count; index++)
            {
                var (phiId, suffixPath) = bindings[index];
                var definition = definitions[phiId].Single(item => item.Block == arm);
                first = Math.Min(first, definition.Index);
                var value = Through(definition.Value, definitions, uses);
                if (IsZero(value))
                {
                    zero++;
                    continue;
                }

                SemanticExpression owner;
                ImmutableArray<string> path;
                if (suffixPath.IsEmpty)
                {
                    if ((FieldPath(value) ?? LanePath(value, lookup, context)) is not var (directOwner, directPath))
                    {
                        return null;
                    }

                    owner = directOwner;
                    path = directPath;
                }
                else
                {
                    if (FieldPath(value) is var (innerOwner, innerPath))
                    {
                        owner = innerOwner;
                        path = innerPath.AddRange(suffixPath);
                    }
                    else
                    {
                        owner = value;
                        path = suffixPath;
                    }
                }

                if (!SoleFieldTrimmed(type, path, lookup, context).SequenceEqual(SoleFieldTrimmed(type, writes[index].Path, lookup, context))
                    || !IsStable(owner, definitions, assignedParameters)
                    || source is not null && !StructuralEquality.Equal(owner, source))
                {
                    return null;
                }

                source = owner;
            }

            if (zero != 0 && zero != writes.Count)
            {
                return null;
            }

            plan.Add((arm, first, zero == writes.Count ? null : source));
        }

        // 至少一路是那颗值本身：全 0 的几路合不成「哪一颗值」。
        if (plan.All(item => item.Source is null))
        {
            return null;
        }

        claimed.UnionWith(distinctPhis);
        return plan;
    }

    private const string NullableHasValue = "hasValue";

    private const string NullableValue = "value";

    /// <summary>
    /// 两寄存器打包的 Nullable：<c>cselect(truncate x1, new T?(truncate x2), default)</c>（9–16 字节的 Nullable 按 AAPCS64 走 x0:x1，低寄存器最低字节是 hasValue、
    /// 高寄存器整格是 value，见 IntegerAggregateArgumentPacking）。给出 hasValue、value 两个分量（窄化去掉：两臂写进寄存器的就是那个字段的值）。
    /// </summary>
    private static (SemanticExpression HasValue, SemanticExpression Value)? PackedNullable(SemanticExpression node) =>
        node is SemanticExpression.RuntimeIntrinsic
        {
            Name: "cselect",
            Arguments: [var present, SemanticExpression.NewObject { Arguments: [var wrapped], Members.IsDefaultOrEmpty: true } created, SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true }],
            Type: TypeConstraint.ManagedValue { Type: { } nullable }
        }
        && TypeKey.SameDefinition(created.ObjectType, nullable)
            ? (Narrowed(present), Narrowed(wrapped))
            : null;

    /// <summary>
    /// 打包的两格本来就是同一颗 Nullable 局部 W 的两格：hasValue 那格是 <c>W.hasValue</c>，值那格是一个汇合局部，它的每处赋值要么是 <c>W</c> 的值字段
    /// （<c>W.GetValueOrDefault().Ticks</c>，独占整颗的唯一字段可以多读一层），要么是 0、且同一块里在它之前 W 被赋成 default。W 自己的每处赋值都与值那格的某处赋值
    /// 同块、在它之前（之后到汇合不再改 W）。那每条路上值那格都等于 W 的值字段，<c>hasValue ? new T?(value) : default</c> 就是 W
    /// （Newtonsoft JValue.WriteToAsync：`(_value != null) ? (TimeSpan?)_value : null` 留成 `value2.HasValue ? truncate(ticks) : default`）。
    /// </summary>
    private static SemanticExpression? CarriedWhole(
        SemanticExpression hasValue,
        SemanticExpression value,
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (FieldPath(hasValue) is not (SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } nullable } } whole, [NullableHasValue])
            || value is not SemanticExpression.Local carrier
            || !definitions.TryGetValue(whole.Id, out var wholeDefinitions)
            || !definitions.TryGetValue(carrier.Id, out var carrierDefinitions)
            || wholeDefinitions.Count != carrierDefinitions.Count)
        {
            return null;
        }

        foreach (var (block, index, assigned) in carrierDefinitions)
        {
            // W 在这一块里、这次赋值之前的最后一处赋值；块里这次赋值之后不能再改 W。
            var before = wholeDefinitions.Where(item => item.Block == block && item.Index < index).OrderBy(item => item.Index).LastOrDefault();
            if (before.Value is null || wholeDefinitions.Any(item => item.Block == block && item.Index > index))
            {
                return null;
            }

            if (SemanticConstants.TryInt64(assigned, out var bits) && bits == 0)
            {
                if (!IsZero(before.Value))
                {
                    return null;
                }

                continue;
            }

            if (FieldPath(assigned) is not (SemanticExpression.Local { Id: var owner }, var path)
                || owner != whole.Id
                || path.IsEmpty
                || path[0] != NullableValue
                || SoleFieldTrimmed(nullable, path, lookup, context) is not [NullableValue])
            {
                return null;
            }
        }

        return whole;
    }

    private static SemanticExpression Narrowed(SemanticExpression value) =>
        value is SemanticExpression.Unary { Operator: "truncate", Operand: var operand } ? operand : value;

    /// <summary>
    /// 去掉路径末尾「独占整颗值的唯一字段」那几步：TimeSpan 只有 _ticks、DateTime 只有 _dateData，它们的字节就是整颗值的字节，
    /// <c>value._ticks</c> 与 <c>value</c> 是同一段。
    /// </summary>
    private static ImmutableArray<string> SoleFieldTrimmed(TypeKey root, ImmutableArray<string> path, IInstanceFieldLookup lookup, TypeKey context)
    {
        var owners = new List<TypeKey?> { root };
        var current = (TypeKey?)root;
        foreach (var name in path)
        {
            current = current is { } owner
                && lookup.ValueTypeInstanceFields(owner, context) is { IsDefaultOrEmpty: false } fields
                && fields.FirstOrDefault(field => field.Key.Name == name) is { Type: TypeConstraint.ManagedValue { Type: var next } }
                    ? next
                    : null;
            owners.Add(current);
        }

        var length = path.Length;
        while (length > 1
            && owners[length - 1] is { } parent
            && lookup.ValueTypeInstanceFields(parent, context) is [{ Offset: 0 } only]
            && only.Key.Name == path[length - 1]
            && FieldWidth(only.Type, lookup, context) is { } width
            && lookup.UnboxedInstanceSize(parent, context) == width)
        {
            length--;
        }

        return path[..length];
    }

    /// <summary>经只赋值一次的局部拷贝往回走，到在好几块里各赋值一次的那个 φ 局部。</summary>
    private static int? Phi(
        SemanticExpression value,
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> definitions,
        Dictionary<int, int> uses,
        bool allowMultiUse = false)
    {
        for (var depth = 0; depth <= MaximumDepth; depth++)
        {
            if (value is not SemanticExpression.Local { Id: var id }
                || !definitions.TryGetValue(id, out var assigned))
            {
                return null;
            }

            if (assigned.Count > 1)
            {
                if (!allowMultiUse && uses.GetValueOrDefault(id) != 1)
                {
                    return null;
                }

                return id;
            }

            if (uses.GetValueOrDefault(id) != 1)
            {
                return null;
            }

            value = assigned[0].Value;
        }

        return null;
    }

    /// <summary>φ 局部在一块里赋的值：经只赋值一次、只用一次的局部往回看穿（分量先读进一个局部再抄进 φ）。</summary>
    private static SemanticExpression Through(
        SemanticExpression value,
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> definitions,
        Dictionary<int, int> uses)
    {
        for (var depth = 0; depth <= MaximumDepth
            && value is SemanticExpression.Local { Id: var id }
            && uses.GetValueOrDefault(id) == 1
            && definitions.TryGetValue(id, out var assigned)
            && assigned.Count == 1; depth++)
        {
            value = assigned[0].Value;
        }

        return value;
    }

    /// <summary>那颗值在补的那句整值赋值处还是读叶子时的值：只赋值一次的局部，或方法体内未被重赋值的形参。</summary>
    private static bool IsStable(
        SemanticExpression owner,
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> definitions,
        HashSet<int> assignedParameters) =>
        owner is SemanticExpression.Local { Id: var id } && definitions.TryGetValue(id, out var assigned) && assigned.Count == 1
        || owner is SemanticExpression.Parameter { Index: >= 0 } parameter && !assignedParameters.Contains(parameter.Index);

    private static bool IsZero(SemanticExpression value) =>
        SemanticConstants.TryInt64(value, out var number) && number == 0
        || value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true };
}
