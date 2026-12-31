using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 逐字段的整颗拷贝写回一次赋值：<c>q.x = r.x; q.y = r.y; q.z = r.z; q.w = r.w;</c> 是 <c>q = r;</c>。
/// il2cpp / LLVM 把结构体赋值拆成按字段（或按寄存器对）的搬运，栈槽和 SSA 收完之后只剩这一串字段写
/// （Quaternion 的 x/y/z/w、Color 的 r/g/b/a、反作弊包装的 hash/hiddenValue/…）。
/// <para>
/// 连续几句写同一目标、读同一来源、两边是同一个字段，抄到的字段正好是这个值类型的全部实例字段（metadata 布局，
/// <see cref="IInstanceFieldLookup.ValueTypeInstanceFields"/>）时，就是整颗赋值——值相同，字段之间的先后无关
/// （来源和目标即使是同一块存储，逐字段抄和整颗抄都是原样）。来源要纯（局部、形参、字段链、内联 getter、下标纯的数组元素，不含别的调用）。
/// 嵌套的结构体字段（Bounds 的 m_Center / m_Extents）一层层收到不动点。判据只看数据流和 metadata 布局，不按类型名。
/// </para>
/// <para>
/// clang 会把不相干的写调度进这一串（sanandreas EscapeState：<c>ped.Movement = dir; ped.IsPanicButtonOn = true;</c> 成了
/// <c>m.x = d.x; m.y = d.y; ped.IsPanicButtonOn = true; m.z = d.z;</c>，逐分量写自动属性的后备字段又被发射成 <c>ped.Movement.x = …</c>，CS1612）。
/// 夹在中间的语句不读写这颗值、不改来源、也抛不了异常（写同一接收者根上的另一个字段，或给无关局部赋值，值只由常量与局部算成）时照样收：
/// 整颗赋值放在串首，夹着的语句按原顺序接在后面。
/// </para>
/// </summary>
public sealed partial class StructuredWholeValueCopyPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        body = FoldProjectedValueCopies(body, context);
        if (context.FieldLookup is not { } lookup)
        {
            return body;
        }

        body = RetypeZeroInitializedStructSlots(body, lookup, context);

        var rewriter = new Rewriter(lookup, context.Semantic.Method.DeclaringType, CollectEscapedLocals(body));
        body = ScalarizedValueMerge.Merge(body, rewriter.Fields);
        body = ScalarizedValueMerge.DropRestoredFields(body, rewriter.Fields);
        body = Deduplicated(body, rewriter);
        for (var round = 0; round < 4; round++)
        {
            rewriter.Changed = false;
            body = rewriter.Block(body);
            if (!rewriter.Changed)
            {
                break;
            }
        }

        return rewriter.Absorbed.Count == 0 ? body : WithoutAbsorbed(body, rewriter.Absorbed, StructuredExpressionWalk.CountLocals(body));
    }

    /// <summary>
    /// 整颗拷贝经「局部即字段」吸收进来的那几次读（<c>L = ((PathNode)o).f; … t.f = L;</c> 收成 <c>t = (PathNode)o</c> 之后的 <c>L = …</c>）：
    /// 除了这次拷贝没人读，读的又是整颗拷贝读过的同一颗值，删掉。拆箱、解引用会抛，通用的死赋值删除不敢动它们，这里是同一次读的一部分。
    /// </summary>
    private static StructuredStatement.Block WithoutAbsorbed(StructuredStatement.Block block, HashSet<int> absorbed, Dictionary<int, int> counts) =>
        Without(block, statement => statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var value } }
            && absorbed.Contains(id)
            && counts.GetValueOrDefault(id) == 1
            && Rewriter.IsFieldRead(value));

    /// <summary>
    /// 同一块里先后把同一颗纯来源整颗拷进两个局部（<c>a = arr[0]; b = arr[0];</c>，之间没有写）：两个局部是同一颗值。
    /// 后面的字段分别从两份里读（g1 ItemToSellElementUI 的 <c>new ObscuredInt { hash = b.ItemId.hash, …, fakeValue = a.ItemId.fakeValue }</c>）时，
    /// 认不出是同一颗就收不成整颗，写的还是私有字段。两个局部在整个方法里都只被这一次赋值写过（字段写也算）时，后一个换成前一个。
    /// </summary>
    private static StructuredStatement.Block Deduplicated(StructuredStatement.Block body, Rewriter rewriter)
    {
        var aliases = rewriter.DuplicateCopies(body);
        if (aliases.Count == 0)
        {
            return body;
        }

        var kept = Without(body, statement => statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } }
            && aliases.ContainsKey(id));
        return StructuredExpressionMap.Map(kept, node => node is SemanticExpression.Local { Id: var id } && aliases.TryGetValue(id, out var first) ? first : node);
    }

    private static StructuredStatement.Block Without(StructuredStatement.Block block, Func<StructuredStatement, bool> drop) =>
        block with { Statements = [.. block.Statements.Where(statement => !drop(statement)).Select(statement => Without(statement, drop))] };

        private static StructuredStatement Without(StructuredStatement statement, Func<StructuredStatement, bool> drop) =>
            statement switch
            {
                StructuredStatement.Semantic semantic => RewriteWithoutLambdas(semantic, drop),
                StructuredStatement.Block block => Without(block, drop),
            StructuredStatement.If conditional => conditional with
            {
                Then = Without(conditional.Then, drop),
                Else = conditional.Else is { } otherwise ? Without(otherwise, drop) : null
            },
            StructuredStatement.While loop => loop with { Body = Without(loop.Body, drop) },
            StructuredStatement.DoWhile loop => loop with { Body = Without(loop.Body, drop) },
            StructuredStatement.For loop => loop with { Body = Without(loop.Body, drop) },
            StructuredStatement.ForEach loop => loop with { Body = Without(loop.Body, drop) },
            StructuredStatement.Using scope => scope with { Body = Without(scope.Body, drop) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Without(item.Body, drop) })],
                Default = Without(selection.Default, drop)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Without(guarded.Body, drop),
                Handler = Without(guarded.Handler, drop),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(catchClause => catchClause with { Body = Without(catchClause.Body, drop) })],
                Finally = guarded.Finally is { } finallyBlock ? Without(finallyBlock, drop) : null
            },
            _ => statement
        };

    private static StructuredStatement.Semantic RewriteWithoutLambdas(StructuredStatement.Semantic semantic, Func<StructuredStatement, bool> drop)
    {
        if (!SemanticExpressionWalk.All(semantic.Statement).OfType<SemanticExpression.Lambda>().Any())
        {
            return semantic;
        }

        var rewritten = SemanticExpressionMap.Map(semantic.Statement, node =>
        {
            if (node is not SemanticExpression.Lambda lambda)
            {
                return node;
            }

            if (lambda.StructuredBody is { } body)
            {
                var updated = Without(body, drop);
                return ReferenceEquals(updated, body) ? node : lambda with { StructuredBody = updated };
            }

            if (!lambda.Body.IsDefaultOrEmpty)
            {
                var kept = lambda.Body
                    .Where(item => !drop(new StructuredStatement.Semantic(item, item.Evidence)))
                    .ToImmutableArray();
                return kept.Length == lambda.Body.Length ? node : lambda with { Body = kept };
            }

            return node;
        });
        return ReferenceEquals(rewritten, semantic.Statement) ? semantic : semantic with { Statement = rewritten };
    }

    private static HashSet<int> CollectEscapedLocals(StructuredStatement.Block body)
    {
        var escaped = new HashSet<int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            switch (node)
            {
                case SemanticExpression.AddressOf addressOf:
                    AddRootLocal(addressOf.Target);
                    break;
                case SemanticExpression.Unary { Operand: var operand } unary
                    when SemanticAliasing.IsAddressTakenUnary(unary):
                    AddRootLocal(operand);
                    break;
                case SemanticExpression.Call call:
                    if (!call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                        for (var i = 0; i < count; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                            {
                                AddRootLocal(call.Arguments[i]);
                            }
                        }
                    }

                    if (call.StructureReturn is { } sret)
                    {
                        AddRootLocal(sret);
                    }

                    break;
                case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                {
                    var count = Math.Min(created.Arguments.Length, created.ParameterTypes.Length);
                    for (var i = 0; i < count; i++)
                    {
                        if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                        {
                            AddRootLocal(created.Arguments[i]);
                        }
                    }

                    break;
                }
                case SemanticExpression.Lambda lambda:
                    foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        escaped.Add(captured.Id);
                    }

                    break;
            }
        }

        foreach (var semantic in StructuredExpressionWalk.Semantics(body))
        {
            if (semantic is SemanticStatement.StoreIntrinsic store)
            {
                foreach (var local in store.Arguments.Skip(1).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    escaped.Add(local.Id);
                }
            }
        }

        return escaped;

        void AddRootLocal(SemanticExpression expr)
        {
            while (true)
            {
                if (expr is SemanticExpression.Field { IsStatic: false, Receiver: { } fieldRec })
                {
                    expr = fieldRec;
                }
                else if (expr is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Receiver: { } getterRec, Arguments.IsEmpty: true })
                {
                    expr = getterRec;
                }
                else
                {
                    break;
                }
            }

            if (expr is SemanticExpression.Local local)
            {
                escaped.Add(local.Id);
            }
        }
    }

    private sealed record FieldCopy(SemanticExpression Target, SemanticExpression Source, FieldKey Field, StructuredStatement Statement);

    private sealed class Rewriter(IInstanceFieldLookup lookup, TypeKey declaring, HashSet<int> escapedLocals)
    {
        private readonly Dictionary<TypeKey, ImmutableArray<ValueTypeField>?> _fields = [];
        private readonly Dictionary<int, SemanticExpression.Local> _copyLocals = [];
        private readonly HashSet<int> _escapedLocals = escapedLocals;

        public bool Changed { get; set; }

        /// <summary>收成整颗拷贝时经「局部即字段」读进来的局部（见 <see cref="WithoutAbsorbed(StructuredStatement.Block, HashSet{int}, Dictionary{int, int})"/>）。</summary>
        public HashSet<int> Absorbed { get; } = [];

        public static bool IsFieldRead(SemanticExpression value) => FieldRead(value) is not null;

        /// <summary>后一个局部 → 前一个装着同一颗值的局部（见 <see cref="Deduplicated"/>）。</summary>
        public Dictionary<int, SemanticExpression.Local> DuplicateCopies(StructuredStatement.Block body)
        {
            var writeCounts = CountLocalWrites(body);
            var aliases = new Dictionary<int, SemanticExpression.Local>();
            void Visit(StructuredStatement statement)
            {
                if (statement is not StructuredStatement.Block block)
                {
                    foreach (var child in StructuredBlocks.Children(statement))
                    {
                        Visit(child);
                    }

                    return;
                }

                var copies = new Dictionary<int, SemanticExpression>();
                foreach (var item in block.Statements)
                {
                    if (item is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local second, Value: var value } }
                        && value.Type is TypeConstraint.ManagedValue
                        && value is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Local or SemanticExpression.Parameter
                        && IsPure(value)
                        && copies.FirstOrDefault(entry => entry.Key != second.Id && SameStorage(entry.Value, value) && _copyLocals.ContainsKey(entry.Key)) is { Value: not null } match
                        && !aliases.ContainsKey(match.Key)
                        && !_escapedLocals.Contains(match.Key)
                        && !_escapedLocals.Contains(second.Id)
                        && writeCounts.GetValueOrDefault(match.Key) == 1
                        && writeCounts.GetValueOrDefault(second.Id) == 1)
                    {
                        aliases[second.Id] = _copyLocals[match.Key];
                        continue;
                    }

                    ForgetCopies(copies, item);
                    HoldCopy(copies, null, item);
                    Visit(item);
                }
            }

            Visit(body);
            return aliases;
        }

        private static Dictionary<int, int> CountLocalWrites(StructuredStatement.Block body)
        {
            var counts = new Dictionary<int, int>();
            void Bump(int id, int delta = 1) => counts[id] = counts.GetValueOrDefault(id) + delta;

            void Walk(StructuredStatement statement)
            {
                switch (statement)
                {
                    case StructuredStatement.Block block:
                        foreach (var inner in block.Statements)
                        {
                            Walk(inner);
                        }

                        return;
                    case StructuredStatement.ForEach forEach when forEach.Item is not null:
                        Bump(forEach.Item.Id, 2);
                        break;
                    case StructuredStatement.Using scoped when scoped.Resource is not null:
                        Bump(scoped.Resource.Id, 2);
                        break;
                    case StructuredStatement.Try guarded:
                        if (guarded.Exception is not null)
                        {
                            Bump(guarded.Exception.Id, 2);
                        }

                        if (!guarded.Catches.IsDefaultOrEmpty)
                        {
                            foreach (var catchClause in guarded.Catches)
                            {
                                if (catchClause.Exception is not null)
                                {
                                    Bump(catchClause.Exception.Id, 2);
                                }
                            }
                        }

                        break;
                }

                foreach (var child in StructuredBlocks.Children(statement))
                {
                    Walk(child);
                }
            }

            Walk(body);
            foreach (var semantic in StructuredExpressionWalk.Semantics(body))
            {
                if (semantic is SemanticStatement.Assign { Target: SemanticExpression.Local assigned })
                {
                    Bump(assigned.Id);
                }

                foreach (var node in SemanticExpressionWalk.All(semantic))
                {
                    if (node is SemanticExpression.Unary { Operand: SemanticExpression.Local mutated } unary
                        && (SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary)))
                    {
                        Bump(mutated.Id, 2);
                    }
                }
            }

            return counts;
        }

        public StructuredStatement.Block Block(StructuredStatement.Block block) =>
            Block(block, initialHeld: null);

        private StructuredStatement.Block Block(
            StructuredStatement.Block block,
            Dictionary<int, (FieldKey Field, SemanticExpression Receiver)>? initialHeld)
        {
            var items = block.Statements;
            var statements = new List<StructuredStatement>(items.Length);
            var held = initialHeld is null
                ? new Dictionary<int, (FieldKey Field, SemanticExpression Receiver)>()
                : new Dictionary<int, (FieldKey Field, SemanticExpression Receiver)>(initialHeld);
            var copies = new Dictionary<int, SemanticExpression>();
            var index = 0;
            (SemanticExpression Target, SemanticExpression Source)? whole = null;
            while (index < items.Length)
            {
                // `t = s;` 已经是整颗：宽读的头一格按整颗定型，后面几格（`t.b = s.b;` 或 `t.n = new V(t.n.x, s.n.y, s.n.z);`）
                // 是同一次拷贝的余下几段或等价的按分量重写（ContactPoint / RaycastHit 比一对 q 寄存器宽）。
                if (whole is var (wholeTarget, wholeSource)
                    && (Copy(items[index], held) is { } member && Within(member.Target, member.Source, wholeTarget, wholeSource)
                        || IsIdentitySubfieldReconstruction(items[index], wholeTarget, wholeSource, held, copies)))
                {
                    index++;
                    Changed = true;
                    continue;
                }

                if (ZeroRun(items, index) is var (cleared, clearedLength))
                {
                    statements.Add(cleared);
                    for (var offset = 0; offset < clearedLength; offset++)
                    {
                        Forget(held, items[index + offset]);
                        ForgetCopies(copies, items[index + offset]);
                    }

                    index += clearedLength;
                    Changed = true;
                    continue;
                }

                if (WholeIntoSoleField(items[index]) is { } assigned)
                {
                    statements.Add(assigned);
                    Forget(held, items[index]);
                    ForgetCopies(copies, items[index]);
                    index++;
                    Changed = true;
                    continue;
                }

                // `t.a = s.a; t = s;`：整颗拷贝之前先抄了首字段（宽寄存器的第一段），下一句盖掉了。
                if (index + 1 < items.Length
                    && Copy(items[index], held) is { } overwritten
                    && WholeAssign(items[index + 1]) is var (nextWhole, nextSource)
                    && !SemanticExpressionWalk.All(nextSource).Any(node => SameStorage(node, overwritten.Target))
                    && Within(overwritten.Target, overwritten.Source, nextWhole, nextSource))
                {
                    index++;
                    Changed = true;
                    continue;
                }

                whole = WholeAssign(items[index])
                    ?? (whole is var (activeTarget, activeSource) && PreservesWholeCopy(items[index], activeTarget, activeSource) ? whole : null);
                if (Run(items, index, held, copies) is { } run)
                {
                    statements.AddRange(run.Copy);
                    for (var offset = 0; offset < run.Length; offset++)
                    {
                        Forget(held, items[index + offset]);
                        ForgetCopies(copies, items[index + offset]);
                    }

                    index += run.Length;
                    Changed = true;
                    continue;
                }

                var currentItem = CollapseIdentityInitializers(items[index], held, copies);
                // 若下一句是条件分支，在当前块已知的「栈值类型局部的快照字段」（如 `bankIndex = snapshot.bankIndex`）可安全带入分支体（除非条件本身改写该局部）。
                var propagatedHeld = currentItem is StructuredStatement.If conditional
                    ? StackHeldAcrossCondition(held, conditional.Condition)
                    : null;
                Forget(held, currentItem);
                ForgetCopies(copies, currentItem);
                Hold(held, currentItem);
                HoldCopy(copies, held, currentItem);
                statements.Add(Statement(currentItem, propagatedHeld));
                index++;
            }

            return block with { Statements = [.. statements] };
        }

        /// <summary>
        /// 结构体对象初始化器（<c>new SoundId { bankIndex = s.bankIndex, … }</c>）或平凡位置构造器（<c>new Vector3(s.x, s.y, s.z)</c>）
        /// 逐字段拷贝同一颗同类型纯来源的全部实例字段时，直接收成 <c>s</c>（消除冗余字段逐个复制与已持有字段临时量）。
        /// </summary>
        private StructuredStatement CollapseIdentityInitializers(
            StructuredStatement statement,
            Dictionary<int, (FieldKey Field, SemanticExpression Receiver)> held,
            Dictionary<int, SemanticExpression> copies)
        {
            if (statement is not StructuredStatement.Semantic { Statement: var semantic } node)
            {
                return statement;
            }

            var assignedTarget = semantic is SemanticStatement.Assign assign ? assign.Target : null;
            var rewritten = SemanticExpressionMap.Map(semantic, expr =>
            {
                if (expr is not SemanticExpression.NewObject
                    {
                        Type: TypeConstraint.ManagedValue { Type: var type },
                        CollectionItems.IsDefaultOrEmpty: true
                    } created
                    || Fields(type) is not { Length: > 0 } fields)
                {
                    return expr;
                }

                ImmutableArray<FieldKey> targetMembers;
                if (!created.Members.IsDefaultOrEmpty)
                {
                    if (created.Members.Length != created.Arguments.Length || created.Members.Length < fields.Length)
                    {
                        return expr;
                    }

                    targetMembers = created.Members;
                }
                else
                {
                    if (created.Arguments.Length != fields.Length)
                    {
                        return expr;
                    }

                    if (lookup is ITrivialConstructorLookup trivial
                        && trivial.TrivialConstructorFields(type, created.Arguments.Length) is { Length: > 0 } verified
                        && verified.Length == fields.Length)
                    {
                        targetMembers = verified;
                    }
                    else
                    {
                        // 无体可验时仅对全部同类型标量字段按布局顺序对应（如 Vector2/3/4、Color、TransformOrigin 等全标量值类型）。
                        var ordered = fields.OrderBy(f => f.Offset).ToArray();
                        if (!ordered.All(f => f.Type is TypeConstraint.Float or TypeConstraint.Integer))
                        {
                            return expr;
                        }

                        targetMembers = [.. ordered.Select(f => f.Key)];
                    }
                }

                SemanticExpression? commonSource = null;
                SemanticExpression? originalSource = null;
                bool sameOriginal = true;
                var seen = new HashSet<string>(StringComparer.Ordinal);
                var usedHeld = new List<int>();
                for (var i = 0; i < targetMembers.Length; i++)
                {
                    var arg = created.Arguments[i];
                    var fieldRead = FieldRead(arg);
                    if (fieldRead is null && arg is SemanticExpression.Local { Id: var lid } && held.TryGetValue(lid, out var heldInfo))
                    {
                        fieldRead = heldInfo;
                        usedHeld.Add(lid);
                    }

                    if (fieldRead is not var (readField, rawSource)
                        || !FieldKey.SameDefinition(targetMembers[i], readField))
                    {
                        return expr;
                    }

                    var source = copies.Count > 0 ? Canonical(rawSource, copies, 0) : rawSource;
                    if (!IsPure(source)
                        || source.Type is not TypeConstraint.ManagedValue { Type: var srcType }
                        || !TypeKey.SameDefinition(srcType, type))
                    {
                        return expr;
                    }

                    if (commonSource is null)
                    {
                        commonSource = source;
                        originalSource = rawSource;
                    }
                    else if (!SameStorage(commonSource, source))
                    {
                        return expr;
                    }
                    else
                    {
                        sameOriginal &= SameStorage(originalSource!, rawSource);
                    }

                    seen.Add(readField.Name);
                }

                if (commonSource is null || !fields.All(f => seen.Contains(f.Key.Name)))
                {
                    return expr;
                }

                Absorbed.UnionWith(usedHeld);
                Changed = true;
                // Canonicalization proves identity. Replaying an expanded receiver can
                // duplicate an earlier cast or load inside the projections' getter.
                if (sameOriginal && originalSource is not null && originalSource is not SemanticExpression.Local
                    && SemanticSubstitution.CannotThrow(originalSource)
                    && !SemanticSubstitution.CannotThrow(commonSource))
                    return originalSource;
                return assignedTarget is not null && Holder(commonSource, assignedTarget, copies) is { } holder
                    ? holder
                    : commonSource;
            });

            return ReferenceEquals(rewritten, semantic) ? statement : node with { Statement = rewritten };
        }

        /// <summary>
        /// 紧挨着的几句把一颗值类型成员的字段都写成 0（<c>stp xzr, xzr</c> 按字段解开之后）：就是把它清零，<c>r.m = default</c>。BCL 结构体的私有字段（<c>m_Array._index = 0</c>）也只能这么写。
        /// 只有一个字段的值类型同理：<c>str xzr, [x2]</c> 清零 <c>out DateTime dt</c> 解成了唯一的私有字段 <c>dt._dateData = 0</c>（Newtonsoft DateTimeUtils 十处 CS1061），
        /// 就是 <c>dt = default</c>。值类型的 ref / out 形参（经它写的是那处存储）一样。
        /// </summary>
        private (StructuredStatement Statement, int Length)? ZeroRun(ImmutableArray<StructuredStatement> items, int start)
        {
            if (ZeroedField(items[start]) is not var (target, first, _)
                || StoredValueType(target.Type) is not { } owner
                || !TypeKey.SameDefinition(first.DeclaringType, owner)
                || Fields(owner) is not { Length: >= 1 } fields)
            {
                return null;
            }

            var seen = new HashSet<string>(StringComparer.Ordinal);
            var end = start;
            while (end < items.Length
                && seen.Count < fields.Length
                && ZeroedField(items[end]) is var (next, field, _)
                && SameStorage(next, target)
                && TypeKey.SameDefinition(field.DeclaringType, owner))
            {
                seen.Add(field.Name);
                end++;
            }

            if (!fields.All(item => seen.Contains(item.Key.Name)) || items[start] is not StructuredStatement.Semantic { Statement: var head } semantic)
            {
                return null;
            }

            return (
                semantic with
                {
                    Statement = new SemanticStatement.Assign(
                        target,
                        new SemanticExpression.RuntimeIntrinsic(
                            "Default",
                            [],
                            target.Type is TypeConstraint.ManagedByRef ? new TypeConstraint.ManagedValue(owner, head.Evidence) : target.Type,
                            head.Evidence),
                        head.Evidence)
                },
                end - start);
        }

        /// <summary>写到这处存储的值类型：值类型的局部 / 字段，或值类型的 ref / out 形参（经它写的是那处存储）。</summary>
        private static TypeKey? StoredValueType(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedValue { Type: var value } => value,
            TypeConstraint.ManagedByRef { Type: { } referenced } => referenced,
            _ => null
        };

        private static (SemanticExpression Target, FieldKey Field, SemanticExpression Value)? ZeroedField(StructuredStatement statement) =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Key: var key, Receiver: { } receiver },
                    Value: var value
                }
            }
            && (value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
                || value is SemanticExpression.Constant constant && (constant.Value is null || SemanticConstants.TryInt64(constant, out var bits) && bits == 0))
                ? (receiver, key, value)
                : null;

        /// <summary>
        /// 只有一个字段的值类型（DateTime 只有 <c>_dateData</c>）按寄存器字搬运：<c>t._dateData = purchase.PurchaseTime</c> 写字段的值就是那颗值类型本身，是 <c>t = purchase.PurchaseTime</c>。
        /// </summary>
        private StructuredStatement? WholeIntoSoleField(StructuredStatement statement)
        {
            if (statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Key: var key, Receiver: { Type: TypeConstraint.ManagedValue { Type: var holder } } receiver },
                        Value: { Type: TypeConstraint.ManagedValue { Type: var value } }
                    } assign
                } semantic
                || !TypeKey.SameDefinition(value, key.DeclaringType)
                || !TypeKey.SameDefinition(holder, key.DeclaringType)
                || Fields(key.DeclaringType) is not { Length: 1 })
            {
                return null;
            }

            return semantic with { Statement = assign with { Target = receiver } };
        }

        private static (SemanticExpression Target, SemanticExpression Source)? WholeAssign(StructuredStatement statement) =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: { Type: TypeConstraint.ManagedValue { Type: var to } } target,
                    Value: { Type: TypeConstraint.ManagedValue { Type: var from } } value
                }
            }
            && value is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement
            && TypeKey.SameDefinition(to, from)
                ? (target, value)
                : InitializedMember(statement);

        /// <summary>
        /// 对象初始化器里整颗赋的那个值类型成员：<c>t = new T { M = s }</c> 之后的 <c>t.M.f = s.f</c> 是同一次拷贝多搬的一段
        /// （g1 PlayerInventory：<c>item = new InventoryItemData { ItemId = oreId }; item.ItemId.currentCryptoKey = oreId.currentCryptoKey;</c>，写的还是私有字段）。
        /// 只认恰有一个值类型成员取自局部 / 形参 / 字段 / 数组元素的初始化器。
        /// </summary>
        private static (SemanticExpression Target, SemanticExpression Source)? InitializedMember(StructuredStatement statement)
        {
            if (statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: var target,
                        Value: SemanticExpression.NewObject { Members.IsDefaultOrEmpty: false } created
                    }
                })
            {
                return null;
            }

            (SemanticExpression Target, SemanticExpression Source)? found = null;
            for (var index = 0; index < created.Members.Length && index < created.Arguments.Length; index++)
            {
                if (created.Arguments[index] is { Type: TypeConstraint.ManagedValue } value
                    and (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement))
                {
                    if (found is not null)
                    {
                        return null;
                    }

                    found = (new SemanticExpression.Field(created.Members[index], target, false, value.Type, value.Evidence), value);
                }
            }

            return found;
        }

        /// <summary><paramref name="target"/> 和 <paramref name="source"/> 是 <c>T = S</c> 两边顺着同一串字段走到的成员。</summary>
        private static bool Within(SemanticExpression target, SemanticExpression source, SemanticExpression whole, SemanticExpression from) =>
            SameStorage(target, whole) && SameStorage(source, from)
            || Backing(target) is SemanticExpression.Field { IsStatic: false, Key: var key, Receiver: { } outer }
                && FieldRead(source) is var (read, receiver)
                && FieldKey.SameDefinition(key, read)
                && Within(outer, receiver, whole, from);

        /// <summary>
        /// 在刚建立 <c>T = S</c> 等价之后，后续若出现 <c>T.p = new V(a0, a1, ...)</c> 或 <c>T.p = new V { f0 = a0, ... }</c>
        /// （如 <c>mState.ColliderHit.normal = new Vector3(mState.ColliderHit.normal.x, mBodyShapeHit.Hit.normal.y, mBodyShapeHit.Hit.normal.z)</c>），
        /// 且 <c>V</c> 的每一个实例字段 <c>fi</c> 赋予的实参都经符号等价证明等于 <c>T.p.fi</c> 或 <c>S.p.fi</c> 时，
        /// 该句对 <c>T</c> 按位恒等（零净效应），可直接消除并保持 <c>T ≡ S</c> 供后续尾段冗余拷贝继续折叠。
        /// </summary>
        private bool IsIdentitySubfieldReconstruction(
            StructuredStatement statement,
            SemanticExpression wholeTarget,
            SemanticExpression wholeSource,
            Dictionary<int, (FieldKey Field, SemanticExpression Receiver)> held,
            Dictionary<int, SemanticExpression> copies)
        {
            var (writtenTarget, assignedValue) = statement switch
            {
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var t, Value: var v } } => (Backing(t), v),
                StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            InlinedAccessor: InlinedAccessorKind.Setter,
                            InlinedField: { } setField,
                            Receiver: { } setReceiver,
                            Arguments: [var v]
                        } call
                    }
                } => (new SemanticExpression.Field(setField, setReceiver, false, v.Type, call.Evidence), v),
                _ => ((SemanticExpression?)null, (SemanticExpression?)null)
            };
            if (writtenTarget is null
                || assignedValue is not SemanticExpression.NewObject
                {
                    Type: TypeConstraint.ManagedValue { Type: var valueType },
                    CollectionItems.IsDefaultOrEmpty: true
                } created
                || Fields(valueType) is not { Length: > 0 } layout
                || !TryProjectCorrespondingSource(writtenTarget, wholeTarget, wholeSource, out var correspondingSource))
            {
                return false;
            }

            List<(FieldKey Field, SemanticExpression Arg)> pairs;
            if (!created.Members.IsDefaultOrEmpty)
            {
                if (created.Members.Length != created.Arguments.Length || created.Members.Length != layout.Length)
                {
                    return false;
                }

                pairs = new List<(FieldKey, SemanticExpression)>(created.Members.Length);
                var seen = new HashSet<string>(StringComparer.Ordinal);
                for (var i = 0; i < created.Members.Length; i++)
                {
                    if (!seen.Add(created.Members[i].Name))
                    {
                        return false;
                    }

                    pairs.Add((created.Members[i], created.Arguments[i]));
                }

                if (!layout.All(f => seen.Contains(f.Key.Name)))
                {
                    return false;
                }
            }
            else
            {
                if (created.Arguments.Length != layout.Length)
                {
                    return false;
                }

                ImmutableArray<FieldKey> ctorFields;
                if (lookup is ITrivialConstructorLookup trivial
                    && trivial.TrivialConstructorFields(valueType, created.Arguments.Length) is { Length: > 0 } verified
                    && verified.Length == layout.Length)
                {
                    ctorFields = verified;
                }
                else
                {
                    // 无体可验时仅对全部同类型标量字段按布局顺序对应（如 Vector2/3/4、Color）且所有实参均严格对应同名字段才放行。
                    var ordered = layout.OrderBy(f => f.Offset).ToArray();
                    ctorFields = [.. ordered.Select(f => f.Key)];
                }

                pairs = new List<(FieldKey, SemanticExpression)>(ctorFields.Length);
                var seen = new HashSet<string>(StringComparer.Ordinal);
                for (var i = 0; i < ctorFields.Length; i++)
                {
                    if (!seen.Add(ctorFields[i].Name))
                    {
                        return false;
                    }

                    pairs.Add((ctorFields[i], created.Arguments[i]));
                }

                if (!layout.All(f => seen.Contains(f.Key.Name)))
                {
                    return false;
                }
            }

            foreach (var (field, rawArg) in pairs)
            {
                var read = FieldRead(rawArg)
                    ?? (rawArg is SemanticExpression.Local { Id: var lid } && held.TryGetValue(lid, out var known) ? known : null);
                if (read is not var (readField, rawOwner))
                {
                    return false;
                }

                if (!FieldKey.SameDefinition(field, readField))
                {
                    return false;
                }

                var owner = copies.Count > 0 ? Canonical(rawOwner, copies, 0) : rawOwner;
                if (!SameStorage(owner, writtenTarget) && !SameStorage(owner, correspondingSource))
                {
                    return false;
                }
            }

            return true;
        }

        private static bool TryProjectCorrespondingSource(
            SemanticExpression target,
            SemanticExpression wholeTarget,
            SemanticExpression wholeSource,
            out SemanticExpression correspondingSource)
        {
            if (SameStorage(target, wholeTarget))
            {
                correspondingSource = wholeSource;
                return true;
            }

            if (Backing(target) is SemanticExpression.Field { IsStatic: false, Key: var key, Receiver: { } outer, Type: var fieldType, Evidence: var ev }
                && outer.Type is TypeConstraint.ManagedValue
                && TryProjectCorrespondingSource(outer, wholeTarget, wholeSource, out var outerSource))
            {
                correspondingSource = new SemanticExpression.Field(key, outerSource, false, fieldType, ev);
                return true;
            }

            correspondingSource = null!;
            return false;
        }

        private static bool PreservesWholeCopy(
            StructuredStatement statement,
            SemanticExpression wholeTarget,
            SemanticExpression wholeSource)
        {
            if (statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                }
                || !IsPureInterleavedValue(value))
            {
                return false;
            }

            return !SemanticExpressionWalk.All(wholeTarget).OfType<SemanticExpression.Local>().Any(l => l.Id == local.Id)
                && !SemanticExpressionWalk.All(wholeSource).OfType<SemanticExpression.Local>().Any(l => l.Id == local.Id);
        }

        private static bool IsPureInterleavedValue(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Unary unary => IsPureInterleavedValue(unary.Operand),
                SemanticExpression.Binary binary => IsPureInterleavedValue(binary.Left) && IsPureInterleavedValue(binary.Right),
                SemanticExpression.Field { Receiver: null } => true,
                SemanticExpression.Field { Receiver: { } r } => IsPureInterleavedValue(r),
                SemanticExpression.Call call => KnownPureCalls.IsPure(call) && call.Arguments.All(IsPureInterleavedValue)
                    || call is { InlinedAccessor: InlinedAccessorKind.Getter, Arguments.IsEmpty: true } && (call.Receiver is null || IsPureInterleavedValue(call.Receiver)),
                SemanticExpression.NewObject created => KnownPureCalls.IsPure(created) && created.Arguments.All(IsPureInterleavedValue),
                _ => IsPure(expression)
            };

        /// <summary>
        /// 记下 <c>L = S.f</c>：在作废之前，读 L 就是读 S.f（RopeVisual 的 <c>float z4 = _pos[i].z; … _prev[i].x = _pos[i].x;
        /// _prev[i].y = _pos[i].y; _prev[i].z = z4;</c> 是 <c>_prev[i] = _pos[i]</c>——z 那一格早先读进了局部）。
        /// S 不纯时 <see cref="Run"/> 本来就收不成，这里不另查。
        /// </summary>
        private static void Hold(Dictionary<int, (FieldKey Field, SemanticExpression Receiver)> held, StructuredStatement statement)
        {
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } }
                && FieldRead(value) is var (field, receiver))
            {
                held[local.Id] = (field, receiver);
            }
        }

        /// <summary>
        /// 这一句之后哪些「局部即字段」不再成立：局部被改写；写了同名字段（不管接收者——别名分析做不到）；写了来源链上的局部 / 形参；
        /// 有调用、分配、未知内建 / 存储，或整颗写了某个值类型（数组元素 / 字段）——来源在堆上时一律作废；
        /// 来源扎根在未取地址的独占栈值类型局部（可嵌套任意层值类型字段/内联 getter）时，外部调用与堆写无法改写该栈局部，仅当该栈局部自身或持有局部被写时作废。
        /// </summary>
        private void Forget(Dictionary<int, (FieldKey Field, SemanticExpression Receiver)> held, StructuredStatement statement)
        {
            if (held.Count == 0)
            {
                return;
            }

            if (statement is not StructuredStatement.Semantic { Statement: var semantic })
            {
                held.Clear();
                return;
            }

            var writesHeap = semantic is SemanticStatement.StoreIntrinsic
                || SemanticExpressionWalk.All(semantic).Any(WritesAnywhere)
                || semantic is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement or SemanticExpression.Field { Type: TypeConstraint.ManagedValue } };
            foreach (var (id, (field, receiver)) in held.ToList())
            {
                var roots = SemanticExpressionWalk.All(receiver).OfType<SemanticExpression.Local>().Select(local => local.Id).Append(id).ToHashSet();
                var receiverIsExclusiveStackValue = NonEscapedStackValueRoot(receiver) is not null
                    && semantic is not SemanticStatement.StoreIntrinsic;
                if ((!receiverIsExclusiveStackValue && writesHeap)
                    || (!receiverIsExclusiveStackValue && semantic is SemanticStatement.Assign { Target: SemanticExpression.Field written } && written.Key.Name == field.Name)
                    || roots.Any(root => StructuredLocalWrites.Writes(semantic, root))
                    || SemanticExpressionWalk.All(receiver).OfType<SemanticExpression.Parameter>().Any(parameter =>
                        StructuredLocalWrites.Writes(semantic, node => node is SemanticExpression.Parameter other && other.Index == parameter.Index)))
                {
                    held.Remove(id);
                }
            }
        }

        private SemanticExpression.Local? NonEscapedStackValueRoot(SemanticExpression expression)
        {
            var current = expression;
            while (true)
            {
                if (current is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } fieldOwner })
                {
                    current = fieldOwner;
                }
                else if (current is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: not null, Arguments.IsEmpty: true, Receiver: { Type: TypeConstraint.ManagedValue } getterOwner })
                {
                    current = getterOwner;
                }
                else
                {
                    break;
                }
            }

            return current is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local
                && !_escapedLocals.Contains(local.Id)
                ? local
                : null;
        }

        private static SemanticExpression? ReanchorPrefix(
            SemanticExpression receiver,
            SemanticExpression source,
            SemanticExpression.Local replacement)
        {
            if (SameStorage(receiver, source))
            {
                return replacement;
            }

            if (receiver is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } fieldOwner } field
                && ReanchorPrefix(fieldOwner, source, replacement) is { } reanchoredFieldOwner)
            {
                return field with { Receiver = reanchoredFieldOwner };
            }

            if (receiver is SemanticExpression.Call
                {
                    InlinedAccessor: InlinedAccessorKind.Getter,
                    InlinedField: not null,
                    Arguments.IsEmpty: true,
                    Receiver: { Type: TypeConstraint.ManagedValue } getterOwner
                } getter
                && ReanchorPrefix(getterOwner, source, replacement) is { } reanchoredGetterOwner)
            {
                return getter with { Receiver = reanchoredGetterOwner };
            }

            return null;
        }

        /// <summary>
        /// 记下 <c>L = S</c>（整颗值类型的拷贝）：在作废之前，读 L 的字段就是读 S 的字段（<c>v = a[i, j]; r.x = a[i, j].x; r.y = v.y;</c> 抄的都是同一颗）。
        /// 同时把此前已持有 <c>S.f</c> 或任意层嵌套值类型子字段 <c>S.a.b.f</c> 的字段局部重锚定到栈局部 <c>L</c>（<c>L.a.b.f</c>）：
        /// 随后若 <c>S</c>（如堆字段/byref）跨调用或被覆写，那些快照字段仍等于 <c>L.a.b.f</c>。
        /// </summary>
        private void HoldCopy(
            Dictionary<int, SemanticExpression> copies,
            Dictionary<int, (FieldKey Field, SemanticExpression Receiver)>? held,
            StructuredStatement statement)
        {
            // 拆箱（<c>t = (PathNode)o</c>）与纯条件选择（<c>t = c ? h2 : h1</c>）也是读一颗值。
            // 条件选择来自地址选值时，表达式本身可能仍标成 Unknown/i64 而目标局部已经定型成 ManagedValue。
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } }
                && (value.Type is TypeConstraint.ManagedValue || local.Type is TypeConstraint.ManagedValue)
                && value is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Local or SemanticExpression.Parameter
                    or SemanticExpression.Unary { Operator: "cast" }
                    or SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments.Length: 3 }
                && IsPure(value))
            {
                copies[local.Id] = value;
                _copyLocals[local.Id] = local;
                if (held is not null && value is not SemanticExpression.Local)
                {
                    foreach (var (heldId, (heldField, heldReceiver)) in held.ToList())
                    {
                        if (ReanchorPrefix(heldReceiver, value, local) is { } reanchored)
                        {
                            held[heldId] = (heldField, reanchored);
                        }
                    }
                }
            }
        }

        /// <summary>这一句之后哪些「局部即那颗值」不再成立：两边的局部 / 形参被写；有调用或说不清的存储；写了不在栈上的字段或数组元素；复合语句全部作废。</summary>
        private static void ForgetCopies(Dictionary<int, SemanticExpression> copies, StructuredStatement statement)
        {
            if (copies.Count == 0)
            {
                return;
            }

            if (statement is not StructuredStatement.Semantic { Statement: var semantic })
            {
                copies.Clear();
                return;
            }

            if (semantic is SemanticStatement.StoreIntrinsic
                || semantic is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement }
                || semantic is SemanticStatement.Assign { Target: SemanticExpression.Field written } && StructuredLocalWrites.StackRoot(written) is null
                || SemanticExpressionWalk.All(semantic).Any(WritesAnywhere))
            {
                copies.Clear();
                return;
            }

            foreach (var (id, value) in copies.ToList())
            {
                if (StructuredLocalWrites.Writes(semantic, id)
                    || SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(local => StructuredLocalWrites.Writes(semantic, local.Id))
                    || SemanticExpressionWalk.All(value).OfType<SemanticExpression.Parameter>().Any(parameter =>
                        StructuredLocalWrites.Writes(semantic, node => node is SemanticExpression.Parameter { Index: var index } && index == parameter.Index)))
                {
                    copies.Remove(id);
                }
            }
        }

        /// <summary>这个节点可能改写任何一处内存：调用（内联 getter 和 setter 只碰自己那个字段，另按字段算）、分配、说不清的内建、等待。<c>default</c> 与纯条件选择什么也不写。</summary>
        private static bool WritesAnywhere(SemanticExpression node) =>
            node is SemanticExpression.Call { InlinedAccessor: not (InlinedAccessorKind.Getter or InlinedAccessorKind.Setter) }
                or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await
            || node is SemanticExpression.RuntimeIntrinsic { Name: not ("Default" or "ssa.select" or "cselect") };

        /// <summary>来源里的「局部即那颗值」换回那颗值。</summary>
        private static FieldCopy? Canonical(FieldCopy? copy, Dictionary<int, SemanticExpression> copies) =>
            copy is null || copies.Count == 0
                ? copy
                : copy with { Source = Canonical(copy.Source, copies, 0) };

        /// <summary>
        /// 换回去的那颗值里还有别的「局部即那颗值」时接着换：<c>k = a[i].type; v = d[k]; t.x = d[k].x; t.y = v.y;</c> 里 v 换成
        /// <c>d[k]</c>，下标 k 也要跟着换成 <c>a[i].type</c>，否则两句的来源一句是 <c>d[a[i].type]</c>、一句是 <c>d[k]</c>，认不出是同一颗。
        /// </summary>
        private static SemanticExpression Canonical(SemanticExpression value, Dictionary<int, SemanticExpression> copies, int depth) =>
            depth > 8
                ? value
                : SemanticExpressionMap.Map(value, node => node is SemanticExpression.Local { Id: var id } && copies.TryGetValue(id, out var held) ? Canonical(held, copies, depth + 1) : node);

        private Dictionary<int, (FieldKey Field, SemanticExpression Receiver)>? StackHeldAcrossCondition(
            Dictionary<int, (FieldKey Field, SemanticExpression Receiver)> held,
            SemanticExpression condition)
        {
            if (held.Count == 0)
            {
                return null;
            }

            Dictionary<int, (FieldKey Field, SemanticExpression Receiver)>? kept = null;
            foreach (var (id, entry) in held)
            {
                if (NonEscapedStackValueRoot(entry.Receiver) is not { } stackLocal)
                {
                    continue;
                }

                var mutatesLocal = SemanticExpressionWalk.All(condition).Any(node =>
                    node is SemanticExpression.Call call
                    && !call.ParameterTypes.IsDefaultOrEmpty
                    && Enumerable.Range(0, Math.Min(call.Arguments.Length, call.ParameterTypes.Length)).Any(i =>
                        call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                        && call.Arguments[i] is SemanticExpression.Local { Id: var argId }
                        && (argId == stackLocal.Id || argId == id)));
                if (mutatesLocal)
                {
                    continue;
                }

                kept ??= new Dictionary<int, (FieldKey Field, SemanticExpression Receiver)>();
                kept[id] = entry;
            }

            return kept;
        }

        private StructuredStatement Statement(
            StructuredStatement statement,
            Dictionary<int, (FieldKey Field, SemanticExpression Receiver)>? propagatedHeld = null) =>
            statement switch
            {
                StructuredStatement.Semantic semantic => RewriteLambdas(semantic),
                StructuredStatement.Block block => Block(block, propagatedHeld),
                StructuredStatement.If conditional => conditional with
                {
                    Condition = RewriteExpressionLambdas(conditional.Condition),
                    Then = Block(conditional.Then, propagatedHeld),
                    Else = conditional.Else is { } otherwise ? Block(otherwise, propagatedHeld) : null
                },
                StructuredStatement.While loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.For loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.Using scoped => scoped with { Body = Block(scoped.Body) },
                StructuredStatement.Switch selection => selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body) })],
                    Default = Block(selection.Default)
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = Block(guarded.Body),
                    Handler = Block(guarded.Handler),
                    Catches = guarded.Catches.IsDefaultOrEmpty
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(catchClause => catchClause with { Body = Block(catchClause.Body) })],
                    Finally = guarded.Finally is { } finallyBlock ? Block(finallyBlock) : null
                },
                _ => statement
            };

        private StructuredStatement.Semantic RewriteLambdas(StructuredStatement.Semantic node)
        {
            if (!SemanticExpressionWalk.All(node.Statement).OfType<SemanticExpression.Lambda>().Any())
            {
                return node;
            }

            var rewritten = SemanticExpressionMap.Map(node.Statement, RewriteExpressionLambdas);
            return ReferenceEquals(rewritten, node.Statement) ? node : node with { Statement = rewritten };
        }

        private SemanticExpression RewriteExpressionLambdas(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.Lambda lambda)
            {
                return expression;
            }

            if (lambda.StructuredBody is { } lambdaBody)
            {
                var updated = Block(lambdaBody);
                return ReferenceEquals(updated, lambdaBody) ? expression : lambda with { StructuredBody = updated };
            }

            if (!lambda.Body.IsDefaultOrEmpty)
            {
                var wrapped = new StructuredStatement.Block(
                    [.. lambda.Body.Select(item => (StructuredStatement)new StructuredStatement.Semantic(item, item.Evidence))],
                    lambda.Evidence);
                var updated = Block(wrapped);
                if (!ReferenceEquals(updated, wrapped)
                    && updated.Statements.All(item => item is StructuredStatement.Semantic))
                {
                    var flat = updated.Statements
                        .Cast<StructuredStatement.Semantic>()
                        .Select(item => item.Statement)
                        .ToImmutableArray();
                    return lambda with { Body = flat };
                }
            }

            return expression;
        }

        /// <summary>
        /// 从 <paramref name="start"/> 起的一串逐字段拷贝正好盖住整个值类型时，返回那一句整颗赋值（后面接着串里夹着的不相干语句）和它替掉的句数。
        /// </summary>
        private (ImmutableArray<StructuredStatement> Copy, int Length)? Run(
            ImmutableArray<StructuredStatement> items,
            int start,
            Dictionary<int, (FieldKey Field, SemanticExpression Receiver)> held,
            Dictionary<int, SemanticExpression> copies)
        {
            if (Canonical(Copy(items[start], held), copies) is not { } first
                || Fields(first.Field.DeclaringType) is not { Length: > 0 } fields
                || !IsPure(first.Source)
                || StructuralEquality.Equal(first.Source, first.Target))
            {
                return null;
            }

            var seen = new HashSet<string>(StringComparer.Ordinal);
            var skipped = new List<StructuredStatement>();
            var through = new List<int>();
            var end = start;
            // 串里前面几句写的是目标的别的字段：持有本句这个字段的局部照样成立，不必逐句作废。
            // 同一字段从同一来源再抄一遍值不变：宽寄存器搬运首尾重叠（44 字节的 RaycastHit 按 ldp q0, q1 + ldur q2, [#28] 抄，
            // m_Distance 抄了两遍，sa Weapon 的 Aggregate lambda），照样算在这一串里。
            while (end < items.Length && seen.Count < fields.Length)
            {
                if (Canonical(Copy(items[end], held), copies) is { } next
                    && TypeKey.SameDefinition(next.Field.DeclaringType, first.Field.DeclaringType)
                    && SameStorage(next.Target, first.Target)
                    && SameStorage(next.Source, first.Source))
                {
                    seen.Add(next.Field.Name);
                    if (HeldRead(items[end], held) is { } read)
                    {
                        through.Add(read);
                    }
                }
                else if (Unrelated(items[end], first, held))
                {
                    skipped.Add(items[end]);
                }
                else
                {
                    break;
                }

                end++;
            }

            if (seen.Count != fields.Length || !fields.All(field => seen.Contains(field.Key.Name)))
            {
                return null;
            }

            Absorbed.UnionWith(through);
            return (
                [
                    new StructuredStatement.Semantic(
                        new SemanticStatement.Assign(first.Target, Holder(first.Source, first.Target, copies) ?? first.Source, first.Statement.Evidence),
                        first.Statement.Evidence),
                    .. skipped
                ],
                end - start);
        }

        /// <summary>这一句抄的值是一颗「局部即字段」的局部时，返回它的编号。</summary>
        private static int? HeldRead(StructuredStatement statement, IReadOnlyDictionary<int, (FieldKey Field, SemanticExpression Receiver)> held) =>
            statement switch
            {
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Value: SemanticExpression.Local { Id: var id } } } when held.ContainsKey(id) => id,
                StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Setter, Arguments: [SemanticExpression.Local { Id: var set }] } } }
                    when held.ContainsKey(set) => set,
                _ => null
            };

        /// <summary>来源这颗值已经整颗装在一个局部里（<c>t = (PathNode)o; … q.f = ((PathNode)o).f; …</c>）：整颗拷贝从那个局部抄，不再把来源写一遍。</summary>
        private SemanticExpression? Holder(SemanticExpression source, SemanticExpression target, Dictionary<int, SemanticExpression> copies) =>
            source is SemanticExpression.Local or SemanticExpression.Parameter
                ? null
                : copies
                    .Where(item => target is not SemanticExpression.Local { Id: var written } || written != item.Key)
                    .Where(item => SameStorage(item.Value, source) && _copyLocals.ContainsKey(item.Key))
                    .Select(item => (SemanticExpression?)_copyLocals[item.Key])
                    .FirstOrDefault();

        /// <summary>
        /// 夹在逐字段拷贝中间、挪到整颗赋值之后也没有区别的语句：写目标所在那颗存储上的另一个字段（存储的接收者是纯的表达式，
        /// 串首那句已经解引用过它，这里不会再抛；来源也挂在这颗存储上时不能是来源那个字段——<c>p.x = q.x; this.q = v; p.y = q.y</c>
        /// 的 y 读的是新 q），
        /// 或给一个与目标、来源、持有字段的局部都无关的局部 / 形参赋值；值只由常量、局部与形参算成（不读内存、不调用，抛不了异常；
        /// sanandreas PedSync 的 <c>ped.IsWalkOn = isWalkOn</c> 写的是形参）。
        /// </summary>
        private bool Unrelated(StructuredStatement statement, FieldCopy copy, IReadOnlyDictionary<int, (FieldKey Field, SemanticExpression Receiver)> held)
        {
            var (target, value) = statement switch
            {
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var assigned, Value: var stored } } => (assigned, stored),
                // 折回成内联 setter 的字段写（二进制里就是一次写，InlinedField 记着那个字段）。
                StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Setter, InlinedField: { } written, Receiver: { } receiver, Arguments: [var stored] }
                    }
                } => (new SemanticExpression.Field(written, receiver, false, stored.Type, stored.Evidence), stored),
                _ => ((SemanticExpression?)null, (SemanticExpression?)null)
            };
            if (target is null
                || value is null
                || !SemanticExpressionWalk.All(value).All(node => node switch
                {
                    SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
                    SemanticExpression.Binary binary => binary.Operator is not ("/" or "%" or "sdiv" or "udiv" or "srem" or "urem"),
                    SemanticExpression.Unary unary => !SemanticAliasing.IsMutatingUnary(unary)
                        && !SemanticAliasing.IsAddressTakenUnary(unary),
                    SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } } => true,
                    SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Arguments.IsEmpty: true, Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } } => true,
                    _ => false
                }))
            {
                return false;
            }

            var copied = SemanticExpressionWalk.All(copy.Target).Concat(SemanticExpressionWalk.All(copy.Source)).ToList();
            var involved = copied.OfType<SemanticExpression.Local>().Select(local => local.Id).Concat(held.Keys).ToHashSet();
            return target switch
            {
                SemanticExpression.Local local => !involved.Contains(local.Id),
                SemanticExpression.Parameter parameter => !copied.OfType<SemanticExpression.Parameter>().Any(item => item.Index == parameter.Index),
                SemanticExpression.Field { Receiver: { } receiver } field =>
                    IsDisjointSiblingField(field, receiver, copy.Target, copy.Source),
                _ => false
            };
        }

        private bool IsDisjointSiblingField(
            SemanticExpression.Field field,
            SemanticExpression receiver,
            SemanticExpression copyTarget,
            SemanticExpression copySource)
        {
            for (var cursor = copyTarget as SemanticExpression.Field; cursor is not null;)
            {
                if (cursor.Receiver is { } cursorRoot
                    && IsPure(cursorRoot)
                    && StructuralEquality.Equal(receiver, cursorRoot)
                    && field.Key.Name != cursor.Key.Name
                    && (!TypeKey.SameDefinition(field.Key.DeclaringType, cursor.Key.DeclaringType)
                        || !SemanticValueStability.FieldsOverlapExplicitly(field.Key, cursor.Key, lookup, declaring))
                    && !OverlapsSource(field, receiver, copySource))
                {
                    return true;
                }

                cursor = cursor.Receiver is SemanticExpression.Field { Type: TypeConstraint.ManagedValue } inner ? inner : null;
            }

            return false;
        }

        private bool OverlapsSource(SemanticExpression.Field field, SemanticExpression receiver, SemanticExpression copySource)
        {
            for (var cursor = Backing(copySource) as SemanticExpression.Field; cursor is not null;)
            {
                if (cursor.Receiver is { } sourceRoot
                    && StructuralEquality.Equal(receiver, sourceRoot)
                    && (field.Key.Name == cursor.Key.Name
                        || TypeKey.SameDefinition(field.Key.DeclaringType, cursor.Key.DeclaringType)
                            && SemanticValueStability.FieldsOverlapExplicitly(field.Key, cursor.Key, lookup, declaring)))
                {
                    return true;
                }

                cursor = Backing(cursor.Receiver!) is SemanticExpression.Field { Type: TypeConstraint.ManagedValue } inner ? inner : null;
            }

            return false;
        }

        /// <summary>
        /// 目标所在的那颗存储上直接挂着的那一层字段：从目标往下剥值类型字段，剥到对象（引用）或局部 / 形参为止
        /// （<c>this.ped.&lt;Movement&gt;k__BackingField</c> 是 this.ped 上的 &lt;Movement&gt;；值类型局部 <c>v.inner.pos</c> 是 v 上的 inner）。
        /// </summary>
        private static SemanticExpression.Field? Outermost(SemanticExpression target)
        {
            var current = target as SemanticExpression.Field;
            while (current is { Receiver: SemanticExpression.Field { Type: TypeConstraint.ManagedValue } inner })
            {
                current = inner;
            }

            return current;
        }

        public ImmutableArray<ValueTypeField>? Fields(TypeKey owner)
        {
            if (!_fields.TryGetValue(owner, out var fields))
            {
                // 嵌套类型的名字不带外层（Settings 到处都有）：按当前方法的声明类型解。
                _fields[owner] = fields = lookup.ValueTypeInstanceFields(owner, declaring);
            }

            return fields;
        }

        /// <summary>
        /// <c>T.f(目标) = T.f(来源)</c>：两边是同一个值类型的同一个实例字段。字段的读写也可能已经折回成内联访问器
        /// （二进制里就是一次字段读 / 写，<c>InlinedField</c> 记着那个字段）：<c>array[4].time = keyframe.time</c> 的两侧是 Keyframe 的 m_Time。
        /// </summary>
        private static FieldCopy? Copy(StructuredStatement statement, IReadOnlyDictionary<int, (FieldKey Field, SemanticExpression Receiver)> held)
        {
            var (written, target, value) = statement switch
            {
                StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field,
                        Value: var assigned
                    }
                } => (field.Key, receiver, assigned),
                // 写折回成属性的（有 setter 的取值器当写目标）：二进制里还是一次字段写。
                StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } property, Receiver: { } receiver },
                        Value: var assigned
                    }
                } => (property, receiver, assigned),
                StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            InlinedAccessor: InlinedAccessorKind.Setter,
                            InlinedField: { } setField,
                            Receiver: { } receiver,
                            Arguments: [var assigned]
                        }
                    }
                } => (setField, receiver, assigned),
                _ => (default(FieldKey?), (SemanticExpression?)null, (SemanticExpression?)null)
            };
            if (written is not { } key
                || target is null
                || (FieldRead(value) ?? (value is SemanticExpression.Local { Id: var id } && held.TryGetValue(id, out var known) ? known : null)) is not var (read, source))
            {
                return null;
            }

            return FieldKey.SameDefinition(key, read)
                ? new FieldCopy(target, source, read, statement)
                : null;
        }

        /// <summary>一次实例字段读：字段本身、折回成 getter 的内联访问器，或值类型条件选择两臂对同一字段的分配读（<c>c ? a.f : b.f ≡ (c ? a : b).f</c>）。</summary>
        private static (FieldKey Field, SemanticExpression Receiver)? FieldRead(SemanticExpression? value) =>
            value switch
            {
                SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field => (field.Key, receiver),
                SemanticExpression.Call
                {
                    InlinedAccessor: InlinedAccessorKind.Getter,
                    InlinedField: { } field,
                    Receiver: { } receiver,
                    Arguments.IsEmpty: true
                } => (field, receiver),
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond, var whenTrue, var whenFalse] } select
                    when FieldRead(whenTrue) is var (tf, tr)
                        && FieldRead(whenFalse) is var (ff, fr)
                        && FieldKey.SameDefinition(tf, ff)
                        && tr.Type is TypeConstraint.ManagedValue { Type: var tt }
                        && fr.Type is TypeConstraint.ManagedValue { Type: var ft }
                        && TypeKey.SameDefinition(tt, ft) =>
                    (tf, new SemanticExpression.RuntimeIntrinsic("ssa.select", [cond, tr, fr], tr.Type, select.Evidence)),
                _ => null
            };

        /// <summary>同一处存储：局部看编号（各趟定的类型可能不一样）；下标外面的位宽转换不算（寻址时符号扩展过的 <c>a[(long)i]</c> 和 <c>a[i]</c> 是同一格）。</summary>
        private static bool SameStorage(SemanticExpression left, SemanticExpression right) =>
            (Backing(WithoutWidening(left)), Backing(WithoutWidening(right))) switch
            {
                (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
                (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
                (SemanticExpression.Field a, SemanticExpression.Field b) =>
                    a.IsStatic == b.IsStatic
                    && FieldKey.SameDefinition(a.Key, b.Key)
                    && (a.Receiver is null ? b.Receiver is null : b.Receiver is not null && SameStorage(a.Receiver, b.Receiver)),
                (SemanticExpression.ArrayElement a, SemanticExpression.ArrayElement b) =>
                    SameStorage(a.Array, b.Array)
                    && SameStorage(a.Index, b.Index)
                    && (a.Second is null ? b.Second is null : b.Second is not null && SameStorage(a.Second, b.Second))
                    && a.ExtraIndices.Length == b.ExtraIndices.Length
                    && a.ExtraIndices.Zip(b.ExtraIndices).All(pair => SameStorage(pair.First, pair.Second)),
                (SemanticExpression.Binary a, SemanticExpression.Binary b) =>
                    a.Operator == b.Operator
                    && (SameStorage(a.Left, b.Left) && SameStorage(a.Right, b.Right)
                        || a.Operator == "+" && SameStorage(a.Left, b.Right) && SameStorage(a.Right, b.Left)),
                (SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var ca, var ta, var fa] },
                 SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cb, var tb, var fb] }) =>
                    StructuralEquality.Equal(ca, cb)
                    && SameStorage(ta, tb)
                    && SameStorage(fa, fb),
                (var a, var b) => StructuralEquality.Equal(a, b)
            };

        /// <summary>折回去的内联取值器（<c>r.Params</c>）就是它的后备字段（<c>r.m_parameters</c>）。</summary>
        private static SemanticExpression Backing(SemanticExpression value) =>
            value is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } field, Receiver: { } receiver, Type: var type, Evidence: var evidence }
                ? new SemanticExpression.Field(field, receiver, false, type, evidence)
                : value;

        private static SemanticExpression WithoutWidening(SemanticExpression index) =>
            index is SemanticExpression.Unary { Operator: "sign_extend" or "int_convert" or "zero_extend", Operand: var inner }
                ? WithoutWidening(inner)
                : index;

        /// <summary>读它不会有副作用、读几次都一样：局部、形参、字段链、下标纯的数组元素。</summary>
        private static bool IsPure(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Local or SemanticExpression.Parameter => true,
                // 拆箱读一个字段：抄的还是那颗装箱的值。
                SemanticExpression.Unary { Operator: "cast", Operand: var inner } => IsPure(inner),
                SemanticExpression.Field { Receiver: null } => true,
                SemanticExpression.Field { Receiver: { } receiver } => IsPure(receiver),
                // 内联的 getter（Vector3.one）二进制里就是一次字段读。
                SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Arguments.IsEmpty: true, Receiver: var owner } => owner is null || IsPure(owner),
                SemanticExpression.ArrayElement element => IsPure(element.Array)
                    && (element.Index is SemanticExpression.Constant || IsPure(element.Index))
                    && (element.Second is null or SemanticExpression.Constant || element.Second is { } second && IsPure(second))
                    && element.ExtraIndices.All(idx => idx is SemanticExpression.Constant || IsPure(idx)),
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond, var t, var f] } =>
                    IsPureCondition(cond) && IsPure(t) && IsPure(f),
                _ => false
            };

        private static bool IsPureCondition(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Unary unary when !SemanticAliasing.IsMutatingUnary(unary)
                    && !SemanticAliasing.IsAddressTakenUnary(unary) => IsPureCondition(unary.Operand),
                SemanticExpression.Binary binary => IsPureCondition(binary.Left) && IsPureCondition(binary.Right),
                SemanticExpression.Field { Receiver: null } => true,
                SemanticExpression.Field { Receiver: { } r } => IsPureCondition(r),
                SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Arguments.IsEmpty: true, Receiver: var owner } => owner is null || IsPureCondition(owner),
                _ => false
            };
    }
}
