using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 内联掉的平凡构造器写回 new：<c>Vector3 v = default; v.x = a; v.y = 0f; v.z = c;</c> → <c>Vector3 v = new Vector3(a, 0f, c);</c>。
/// il2cpp / clang 把 <c>new Vector3(a, b, c)</c> 的构造器内联成三次字段写，值类型局部先清零。
///
/// T 的某个 n 元构造器是平凡的（metadata 里该 arity 唯一，提升出的体只有「第 k 个形参原样写进一个字段」，
/// 见 <see cref="ITrivialConstructorLookup"/>），且形参类型与所写字段的类型写法相同时：清零之后（中间的语句不提 v、没有标签 / goto）
/// 紧接着的一串字段写（值里不读 v、每个字段一次）所写的字段都在这个构造器写的字段里，就写成 <c>v = new T(…)</c>：
/// 写到的字段传写入的值，没写到的传零（清零留下的就是零，构造器把零写回去，结果相同）。优先用写的字段正好对上的那个构造器。
/// 字段写的先后与形参顺序不一致时，只在每个值都没有副作用（字面量、局部、形参、字段读与它们的运算）时才收——构造调用按形参顺序求值。
/// 必须排在值类型局部按用法定型之后：类型定错的局部收成 new 之后就改不回来了。
/// 「每个字段都从同一颗值抄同名字段」（<c>t.x = up.x; t.z = up.z</c>）是值类型拷贝的 ABI 残形，留给投影拷贝那趟收回整颗来源；
/// 只有一部分字段是抄来的（<c>v.x = axis.x; v.y = y; v.z = z;</c>，AsteroidBelt）照样是构造。
/// 清零之后的属性写（<c>v.set_mesh(a)</c>，CombineInstance 这类只有属性可写的类型）一并收进对象初始化器
/// <c>new T { mesh = a, … }</c>：初始化器同样从零开始按书写顺序调 setter；属性不是构造器写的字段（名字对不上），不当零值省掉，也不用于「写满全部字段」。
/// 成员写之间可以夹着不提 v 的普通语句（SSA 临时量：<c>t.x = a; b = …; t.y = b;</c>，CoinsScreen）：构造放在最后一个成员写的位置，
/// 前面成员的值挪到夹着的语句之后求值——值没有副作用、读的局部 / 形参没被夹着的语句写、读堆（字段、静态、会抛的运算）时夹着的语句不碰堆，
/// 才能挪；挪不了就在那句之前收尾。try / using 体里只收连着的：夹着的语句抛异常时，v 的半成品可能被处理块读到。
/// </summary>
public sealed class StructuredTrivialConstructionPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return context.FieldLookup is ITrivialConstructorLookup constructors
            && context.ConstructorLookup is { } signatures
                ? new Rewriter(constructors, signatures, context.FieldLookup, context.FieldLookup as IInlinedAccessorPolicy, context.Semantic.Method.DeclaringType).Block(body, interleave: true)
                : body;
    }

    private sealed class Rewriter(
        ITrivialConstructorLookup constructors,
        IConstructorSignatureLookup signatures,
        IInstanceFieldLookup fields,
        IInlinedAccessorPolicy? access,
        TypeKey context)
    {
        /// <param name="interleave">成员写之间能不能夹别的语句（try / using 体里不能）。</param>
        public StructuredStatement.Block Block(StructuredStatement.Block block, bool interleave)
        {
            var statements = block.Statements.Select(statement => Statement(statement, interleave)).ToList();
            // 第一轮先收嵌套值类型存储位置（如 `exportArea = default; exportArea.WorldBounds.center = ...; exportArea.UvMin.x = ...;`
            // 中的 `exportArea.WorldBounds = new Bounds { ... }`、`exportArea.UvMin = new Vector2(...)`），
            // 再收外层 `exportArea = new ExportArea(...)`，使含 readonly 值类型字段的复合结构体也能完整收成构造调用（避免 CS1648）。
            var zeroedLocals = CollectZeroedLocals(statements);
            CollapseLocations(statements, zeroedLocals);

            for (var index = 0; index < statements.Count; index++)
            {
                // 清零之后接一串字段写：没写到的字段是零。
                if (statements[index] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local local,
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                        }
                    } zero
                    && local.Type is TypeConstraint.ManagedValue { Type: var type })
                {
                    // 第一句提到 v 的语句（标签 / goto 按提到算：别处可能跳进来，清零未必支配后面的字段写，字段写串就接不上）。
                    var first = index + 1;
                    while (first < statements.Count && !Mentions(statements[first], local.Id))
                    {
                        first++;
                    }

                    var run = Run(statements, first, local.Id, setters: true, interleave);
                    if (run.Count == 0
                        || IsProjection(run, type)
                        || (Construct(type, run, zero.Evidence) ?? Initializer(type, run, zero.Evidence)) is not { } created)
                    {
                        continue;
                    }

                    Replace(statements, run, new SemanticStatement.Assign(local, created, zero.Evidence), zero.Evidence);
                    statements.RemoveAt(index);
                    index--;
                    continue;
                }

                // 一串字段写把全部实例字段各写一次：之前的值整个被盖掉，不必先清零（复用的栈槽，GoogleLanguages 的一张大字典）。
                if (statements[index] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local receiver }
                        } store
                    }
                    && receiver.Type is TypeConstraint.ManagedValue { Type: var owner })
                {
                    var run = Run(statements, index, receiver.Id, setters: false, interleave);
                    if (run.Count == 0
                        || IsProjection(run, owner)
                        || !Covers(owner, run)
                        || (Construct(owner, run, store.Evidence) ?? Initializer(owner, run, store.Evidence)) is not { } created)
                    {
                        continue;
                    }

                    Replace(statements, run, new SemanticStatement.Assign(receiver, created, store.Evidence), store.Evidence);
                    continue;
                }
            }

            CollapseLocations(statements, CollectZeroedLocals(statements));
            UpgradeInitializersToConstructors(statements);
            return block with { Statements = [.. statements] };
        }

        /// <summary>
        /// 将全由字段组成的值类型对象初始化器（如常量池解码出的 <c>new Color { r = 1f, g = 1f, b = 1f, a = 0.33f }</c>）
        /// 提升回对应平凡构造函数调用 <c>new Color(1f, 1f, 1f, 0.33f)</c>（成员无副作用且存在精确平凡构造时）。
        /// </summary>
        private void UpgradeInitializersToConstructors(List<StructuredStatement> statements)
        {
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is not StructuredStatement.Semantic semantic)
                {
                    continue;
                }

                var rewritten = SemanticExpressionMap.Map(semantic.Statement, expr =>
                {
                    if (expr is not SemanticExpression.NewObject
                        {
                            Type: TypeConstraint.ManagedValue { Type: var valueType },
                            Members.IsDefaultOrEmpty: false,
                            CollectionItems.IsDefaultOrEmpty: true
                        } init
                        || init.Members.Length != init.Arguments.Length
                        || init.Members.Length < 2
                        || fields.ValueTypeInstanceFields(valueType) is not { Length: >= 2 } layout
                        || layout[0].Type is not TypeConstraint.Float { Width: var floatWidth }
                        || !layout.All(f => f.Type is TypeConstraint.Float { Width: var w } && w == floatWidth))
                    {
                        return expr;
                    }

                    var run = new List<Write>(init.Members.Length);
                    var seen = new HashSet<string>(StringComparer.Ordinal);
                    for (var i = 0; i < init.Members.Length; i++)
                    {
                        if (!seen.Add(init.Members[i].Name) || !IsPure(init.Arguments[i]))
                        {
                            return expr;
                        }

                        var memberType = !init.ParameterTypes.IsDefaultOrEmpty && i < init.ParameterTypes.Length
                            ? init.ParameterTypes[i]
                            : init.Arguments[i].Type;
                        run.Add(new Write(init.Members[i], init.Arguments[i], memberType, Setter: false, Index: i));
                    }

                    return Construct(valueType, run, init.Evidence) ?? expr;
                });
                if (!ReferenceEquals(rewritten, semantic.Statement))
                {
                    statements[index] = semantic with { Statement = rewritten };
                }
            }
        }

        private static Dictionary<int, int> CollectZeroedLocals(List<StructuredStatement> statements)
        {
            var zeroed = new Dictionary<int, int>();
            for (var i = 0; i < statements.Count; i++)
            {
                if (statements[i] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local,
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                        }
                    })
                {
                    zeroed[local.Id] = i;
                }
            }

            return zeroed;
        }

        private void CollapseLocations(List<StructuredStatement> statements, Dictionary<int, int> zeroedLocals)
        {
            // 块内单赋值纯位宽转换别名（如 `x24 = sign_extend(index)`，且后续无改写）：
            // 使 `arr[index].x/.y` 与 `arr[x24].z/.w` 识别为同一数组元素位置。
            var indexAliases = CollectPureIndexAliases(statements);
            for (var index = 0; index < statements.Count; index++)
            {
                if (LocationTargetOf(statements[index], out var location, out var evidence)
                    && location is not SemanticExpression.Local
                    && location.Type is TypeConstraint.ManagedValue { Type: var placedType }
                    && IsStableLocation(location))
                {
                    var fromZeroedLocal = RootLocal(location) is { } rootId
                        && zeroedLocals.TryGetValue(rootId, out var zeroIdx)
                        && zeroIdx < index
                        && !HasJumpBetween(statements, zeroIdx + 1, index)
                        && !HasLocationModificationBetween(statements, zeroIdx + 1, index, location, rootId);
                    var run = LocationRun(statements, index, location, placedType, allowSetters: fromZeroedLocal, indexAliases);
                    if (run.Count == 0
                        || IsProjection(run, placedType)
                        || (!fromZeroedLocal && !Covers(placedType, run))
                        || (Construct(placedType, run, evidence) ?? Initializer(placedType, run, evidence)) is not { } created)
                    {
                        continue;
                    }

                    Replace(statements, run, new SemanticStatement.Assign(location, created, evidence), evidence);
                }
            }
        }

        private static Dictionary<int, SemanticExpression> CollectPureIndexAliases(List<StructuredStatement> statements)
        {
            var writeCounts = new Dictionary<int, int>();
            var candidateDefs = new Dictionary<int, SemanticExpression>();
            foreach (var stmt in statements)
            {
                if (stmt is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } })
                {
                    writeCounts[local.Id] = writeCounts.GetValueOrDefault(local.Id) + 1;
                    var unwrapped = UnwrapWidening(value);
                    if (unwrapped is SemanticExpression.Local or SemanticExpression.Parameter)
                    {
                        candidateDefs[local.Id] = unwrapped;
                    }
                }
            }

            var aliased = new HashSet<int>();
            var aliasedParams = new HashSet<int>();
            SemanticAliasing.CollectAliased(
                StructuredStatementFactory.Block(statements),
                AliasPinOptions.ForStructuringAliasPinning,
                aliased,
                aliasedParams);

            var aliases = new Dictionary<int, SemanticExpression>();
            foreach (var (id, target) in candidateDefs)
            {
                if (writeCounts.GetValueOrDefault(id) != 1 || aliased.Contains(id))
                {
                    continue;
                }

                if (target is SemanticExpression.Local srcLocal
                    && (writeCounts.GetValueOrDefault(srcLocal.Id) > 0 || aliased.Contains(srcLocal.Id)))
                {
                    continue;
                }

                if (target is SemanticExpression.Parameter srcParam && aliasedParams.Contains(srcParam.Index))
                {
                    continue;
                }

                aliases[id] = target;
            }

            return aliases;
        }

        private static SemanticExpression UnwrapWidening(SemanticExpression expr) =>
            expr is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "copy", Operand: var inner }
                ? UnwrapWidening(inner)
                : expr;

        private static bool SameLocation(SemanticExpression left, SemanticExpression right, IReadOnlyDictionary<int, SemanticExpression>? indexAliases)
        {
            if (StructuralEquality.Equal(left, right))
            {
                return true;
            }

            if (left is SemanticExpression.ArrayElement a && right is SemanticExpression.ArrayElement b)
            {
                return SameLocation(a.Array, b.Array, indexAliases)
                    && SameIndex(a.Index, b.Index, indexAliases)
                    && (a.Second is null ? b.Second is null : b.Second is not null && SameIndex(a.Second, b.Second, indexAliases))
                    && SameExtraIndices(a.ExtraIndices, b.ExtraIndices, indexAliases);
            }

            bool SameExtraIndices(ImmutableArray<SemanticExpression> la, ImmutableArray<SemanticExpression> rb, IReadOnlyDictionary<int, SemanticExpression>? aliases)
            {
                var lLen = la.IsDefaultOrEmpty ? 0 : la.Length;
                var rLen = rb.IsDefaultOrEmpty ? 0 : rb.Length;
                if (lLen != rLen)
                {
                    return false;
                }

                for (var i = 0; i < lLen; i++)
                {
                    if (!SameIndex(la[i], rb[i], aliases))
                    {
                        return false;
                    }
                }

                return true;
            }

            if (left is SemanticExpression.Field fa && right is SemanticExpression.Field fb)
            {
                return fa.IsStatic == fb.IsStatic
                    && FieldKey.SameDefinition(fa.Key, fb.Key)
                    && (fa.Receiver is null ? fb.Receiver is null : fb.Receiver is not null && SameLocation(fa.Receiver, fb.Receiver, indexAliases));
            }

            return false;

            static bool SameIndex(SemanticExpression l, SemanticExpression r, IReadOnlyDictionary<int, SemanticExpression>? aliases) =>
                StructuralEquality.Equal(CanonicalIndex(l, aliases), CanonicalIndex(r, aliases));

            static SemanticExpression CanonicalIndex(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression>? aliases)
            {
                var current = UnwrapWidening(expr);
                if (aliases is not null && current is SemanticExpression.Local loc && aliases.TryGetValue(loc.Id, out var resolved))
                {
                    return UnwrapWidening(resolved);
                }

                return current;
            }
        }

        private static bool LocationTargetOf(StructuredStatement statement, out SemanticExpression location, out Evidence.EvidenceSet evidence)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }
                    },
                    Evidence: var assignEv
                }:
                    location = receiver;
                    evidence = assignEv;
                    return true;
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call { Receiver: { } receiver, Method: { } method, Arguments: [_] }
                    },
                    Evidence: var callEv
                } when Property(method.Name) is not null:
                    location = receiver;
                    evidence = callEv;
                    return true;
                default:
                    location = null!;
                    evidence = default!;
                    return false;
            }
        }

        private static int? RootLocal(SemanticExpression expression)
        {
            var current = expression;
            while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } inner })
            {
                current = inner;
            }

            return current is SemanticExpression.Local local ? local.Id : null;
        }

        private static bool HasJumpBetween(List<StructuredStatement> statements, int start, int end)
        {
            for (var i = start; i < end; i++)
            {
                if (ContainsJump(statements[i]))
                {
                    return true;
                }
            }

            return false;
        }

        /// <summary>
        /// 检查从清零局部 <paramref name="rootId"/> 之后到 <paramref name="end"/> 之间，是否已有语句可能修改或取址
        /// <paramref name="location"/>（含其祖先/子字段）。只要已被写过，就不能再把后续部分字段写收成覆盖整颗
        /// <paramref name="location"/> 的 <c>new T { ... }</c>（否则会静默抹零先前写入的字段）。
        /// </summary>
        private bool HasLocationModificationBetween(
            List<StructuredStatement> statements,
            int start,
            int end,
            SemanticExpression location,
            int rootId)
        {
            var locationPath = TryFieldPath(location, rootId);
            for (var i = start; i < end; i++)
            {
                var statement = statements[i];
                if (!Mentions(statement, rootId))
                {
                    continue;
                }

                if (locationPath is null)
                {
                    return true;
                }

                if (statement is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: var target, Value: var value }
                    })
                {
                    if (MayMutateLocal(value, rootId))
                    {
                        return true;
                    }

                    if (RootLocal(target) != rootId)
                    {
                        if (MayMutateLocal(target, rootId))
                        {
                            return true;
                        }

                        continue;
                    }

                    var targetPath = TryFieldPath(target, rootId);
                    if (targetPath is null || !AreDisjointPaths(targetPath, locationPath))
                    {
                        return true;
                    }

                    continue;
                }

                if (statement is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Expression
                        {
                            Value: SemanticExpression.Call
                            {
                                Receiver: { } callReceiver,
                                Method: { } method,
                                Arguments: [var setterVal]
                            }
                        }
                    }
                    && Property(method.Name) is not null)
                {
                    if (MayMutateLocal(setterVal, rootId))
                    {
                        return true;
                    }

                    if (RootLocal(callReceiver) == rootId)
                    {
                        var recPath = TryFieldPath(callReceiver, rootId);
                        if (recPath is null || !AreDisjointPaths(recPath, locationPath))
                        {
                            return true;
                        }

                        continue;
                    }

                    if (!MayMutateLocal(callReceiver, rootId))
                    {
                        continue;
                    }
                }

                return true;
            }

            return false;
        }

        private static List<FieldKey>? TryFieldPath(SemanticExpression expression, int rootId)
        {
            var reversed = new List<FieldKey>();
            var current = expression;
            while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } inner } field)
            {
                reversed.Add(field.Key);
                current = inner;
            }

            if (current is not SemanticExpression.Local local || local.Id != rootId)
            {
                return null;
            }

            reversed.Reverse();
            return reversed;
        }

        private bool AreDisjointPaths(List<FieldKey> left, List<FieldKey> right)
        {
            var limit = Math.Min(left.Count, right.Count);
            for (var k = 0; k < limit; k++)
            {
                if (left[k].Name != right[k].Name)
                {
                    // 显式布局联合体（同偏移的不同字段）视为可能重叠。
                    if (fields.ValueTypeInstanceFields(left[k].DeclaringType) is { } layout)
                    {
                        var lOff = layout.FirstOrDefault(item => item.Key.Name == left[k].Name)?.Offset;
                        var rOff = layout.FirstOrDefault(item => item.Key.Name == right[k].Name)?.Offset;
                        if (lOff is not null && rOff is not null && lOff == rOff)
                        {
                            return false;
                        }
                    }

                    return true;
                }
            }

            return false;
        }

        private static bool MayMutateLocal(SemanticExpression expression, int rootId)
        {
            foreach (var node in SemanticExpressionWalk.All(expression))
            {
                switch (node)
                {
                    case SemanticExpression.AddressOf addr when Reads(addr.Target, rootId):
                        return true;
                    case SemanticExpression.Unary { Operand: var opnd } unary
                        when (SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary))
                            && Reads(opnd, rootId):
                        return true;
                    case SemanticExpression.Lambda lambda when SemanticExpressionWalk.All(lambda).Any(n => n is SemanticExpression.Local l && l.Id == rootId):
                        return true;
                    case SemanticExpression.NewObject created:
                        for (var idx = 0; idx < created.Arguments.Length; idx++)
                        {
                            if (Reads(created.Arguments[idx], rootId)
                                && (created.ParameterTypes.IsDefault
                                    || idx >= created.ParameterTypes.Length
                                    || created.ParameterTypes[idx] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In } or TypeConstraint.Unknown))
                            {
                                return true;
                            }
                        }

                        break;
                    case SemanticExpression.Call call:
                        if (call.Receiver is { } rec
                            && call.InlinedAccessor != InlinedAccessorKind.Getter
                            && RootLocal(rec) == rootId)
                        {
                            return true;
                        }

                        for (var idx = 0; idx < call.Arguments.Length; idx++)
                        {
                            if (Reads(call.Arguments[idx], rootId)
                                && (call.ParameterTypes.IsDefault
                                    || idx >= call.ParameterTypes.Length
                                    || call.ParameterTypes[idx] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In } or TypeConstraint.Unknown))
                            {
                                return true;
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic intrinsic
                        when intrinsic.Name != "Default"
                            && SemanticExpressionWalk.Children(intrinsic).Any(arg => Reads(arg, rootId)):
                        return true;
                }
            }

            return false;
        }

        /// <summary>重复求值不变、没有副作用的存储位置：值类型字段链（根是局部 / 形参 / this / 静态字段）、下标纯的数组元素。</summary>
        private static bool IsStableLocation(SemanticExpression location) =>
            location switch
            {
                SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Field { IsStatic: true } => true,
                SemanticExpression.Field { Receiver: { } receiver } => IsStableLocation(receiver),
                SemanticExpression.ArrayElement element =>
                    IsStableLocation(element.Array)
                    && IsPure(element.Index)
                    && (element.Second is null || IsPure(element.Second))
                    && (element.ExtraIndices.IsDefaultOrEmpty || element.ExtraIndices.All(IsPure)),
                _ => false
            };

        /// <summary>
        /// 从 <paramref name="start"/> 起连着的 <c>location.f = x</c>（不夹别的语句）：值都没有副作用，每个字段一次。
        /// 收成整颗赋值之后所有的值都在写之前求值：值不整颗读 location（写了一半，整颗读到的不是原来那颗），也不读同类型值上
        /// 已经写过的同名字段（location 自己的，或另一处同类型的存储——可能就是它，别名分析做不到）；读 location 还没写到的字段
        /// 前后读到的都是旧值（<c>pos.y = pos.z</c>）。
        /// </summary>
        private static List<Write> LocationRun(List<StructuredStatement> statements, int start, SemanticExpression location, TypeKey type, bool allowSetters = false, IReadOnlyDictionary<int, SemanticExpression>? indexAliases = null)
        {
            var run = new List<Write>();
            for (var cursor = start; cursor < statements.Count; cursor++)
            {
                Write? item = null;
                if (statements[cursor] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field,
                            Value: var value
                        }
                    }
                    && SameLocation(receiver, location, indexAliases))
                {
                    item = new Write(field.Key, value, field.Type, false, cursor);
                }
                else if (allowSetters
                    && statements[cursor] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Expression
                        {
                            Value: SemanticExpression.Call { Receiver: { } callReceiver, Method: { } method, Arguments: [var setterVal] } call
                        }
                    }
                    && SameLocation(callReceiver, location, indexAliases)
                    && Property(method.Name) is { } property)
                {
                    item = new Write(
                        new FieldKey(method.DeclaringType, property),
                        setterVal,
                        !call.ParameterTypes.IsDefault && call.ParameterTypes.Length == 1 ? call.ParameterTypes[0] : setterVal.Type,
                        true,
                        cursor);
                }

                if (item is not { } write
                    || run.Any(existing => existing.Field.Name == write.Field.Name)
                    || !IsPure(write.Value)
                    || ReadsWhole(write.Value, location)
                    || SemanticExpressionWalk.All(write.Value).Any(node =>
                        node is SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue { Type: var owner } } } read
                            && TypeKey.SameDefinition(owner, type)
                            && run.Any(existing => existing.Field.Name == read.Key.Name)))
                {
                    break;
                }

                run.Add(write);
            }

            return run;
        }

        /// <summary>值里出现 location 本身、又不只是作为字段读的接收者：整颗读了它。</summary>
        private static bool ReadsWhole(SemanticExpression value, SemanticExpression location) =>
            SemanticExpressionWalk.All(value).Count(node => StructuralEquality.Equal(node, location))
            > SemanticExpressionWalk.All(value).OfType<SemanticExpression.Field>().Count(read => read.Receiver is { } receiver && StructuralEquality.Equal(receiver, location));

        /// <summary>构造写在最后一个成员写的位置，其余成员写删掉（夹着的语句留在原处，都在构造之前）。</summary>
        private static void Replace(List<StructuredStatement> statements, List<Write> run, SemanticStatement assign, Evidence.EvidenceSet evidence)
        {
            statements[run[^1].Index] = new StructuredStatement.Semantic(assign, evidence);
            foreach (var item in run.Take(run.Count - 1).OrderByDescending(item => item.Index))
            {
                statements.RemoveAt(item.Index);
            }
        }

        /// <summary>一次成员写：字段（<see cref="Setter"/> 为假）或属性 setter；<see cref="Type"/> 是成员的类型，<see cref="Index"/> 是语句在块里的下标。</summary>
        private readonly record struct Write(FieldKey Field, SemanticExpression Value, TypeConstraint Type, bool Setter, int Index = -1);

        /// <summary>
        /// 从 <paramref name="start"/> 起 v 的成员写：值里不读 v、每个成员一次；属性写只在 <paramref name="setters"/> 为真时算。
        /// <paramref name="interleave"/> 为真时可以跨过不提 v 的普通语句，前提是已收的每个值都能挪到它之后（<see cref="Movable"/>）。
        /// </summary>
        private List<Write> Run(
            List<StructuredStatement> statements,
            int start,
            int id,
            bool setters,
            bool interleave)
        {
            var run = new List<Write>();
            for (var cursor = start; cursor < statements.Count; cursor++)
            {
                if (Store(statements[cursor], id, setters) is { } write
                    && run.All(item => item.Field.Name != write.Field.Name))
                {
                    run.Add(write with { Index = cursor });
                    continue;
                }

                if (!interleave
                    || run.Count == 0
                    || !Independent(statements[cursor], id)
                    || !run.All(item => Movable(item.Value, statements[cursor])))
                {
                    break;
                }
            }

            return run;
        }

        /// <summary>能夹在成员写之间的语句：不提 v 的赋值 / 表达式语句（不是 return / throw，没有控制流）。</summary>
        private static bool Independent(StructuredStatement statement, int id) =>
            statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign or SemanticStatement.Expression }
            && !Mentions(statement, id);

        /// <summary>
        /// 值能不能挪到 <paramref name="between"/> 之后求值：值没有副作用；它读的局部 / 形参没被 <paramref name="between"/> 写
        /// （整句写、字段写、ref / out、以它为接收者的调用都算）；值读堆（实例 / 静态字段、会抛的运算）时 <paramref name="between"/> 不写堆。
        /// </summary>
        private bool Movable(SemanticExpression value, StructuredStatement between)
        {
            if (!IsPure(value))
            {
                return false;
            }

            var written = Written(between);
            return !SemanticExpressionWalk.All(value).Any(expression => Name(expression) is { } name && written.Contains(name))
                && (!ReadsHeap(value) || !WritesHeap(between));
        }

        /// <summary>局部 / 形参的名字（局部 L+编号、形参 P+下标），别的表达式为 null。</summary>
        private static string? Name(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Local local => $"L{local.Id}",
                SemanticExpression.Parameter parameter => $"P{parameter.Index}",
                _ => null
            };

        /// <summary>一句里可能被写的局部 / 形参：赋值目标的根、取址 / ref / out、按引用或不明传法传出的实参、调用接收者、内建实参。</summary>
        private static HashSet<string> Written(StructuredStatement statement)
        {
            var written = new HashSet<string>(StringComparer.Ordinal);
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign })
            {
                var target = assign.Target;
                while (target is SemanticExpression.Field { Receiver: { } receiver })
                {
                    target = receiver;
                }

                if (Name(target) is { } root)
                {
                    written.Add(root);
                }
            }

            foreach (var expression in StructuredExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.AddressOf addr when Name(addr.Target) is { } addrTarget:
                        written.Add(addrTarget);
                        break;
                    case SemanticExpression.Unary { Operand: var operand } unary
                        when (SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary))
                            && Name(operand) is { } taken:
                        written.Add(taken);
                        break;
                    case SemanticExpression.NewObject created:
                        for (var index = 0; index < created.Arguments.Length; index++)
                        {
                            if (Name(created.Arguments[index]) is { } passed
                                && (created.ParameterTypes.IsDefault
                                    || index >= created.ParameterTypes.Length
                                    || created.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In } or TypeConstraint.Unknown))
                            {
                                written.Add(passed);
                            }
                        }

                        break;
                    case SemanticExpression.Call call:
                        if (call.Receiver is { } self && Name(self) is { } receiver && call.InlinedAccessor != InlinedAccessorKind.Getter)
                        {
                            written.Add(receiver);
                        }

                        for (var index = 0; index < call.Arguments.Length; index++)
                        {
                            if (Name(call.Arguments[index]) is { } passed
                                && (call.ParameterTypes.IsDefault
                                    || index >= call.ParameterTypes.Length
                                    || call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In } or TypeConstraint.Unknown))
                            {
                                written.Add(passed);
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        foreach (var argument in SemanticExpressionWalk.Children(intrinsic))
                        {
                            if (Name(argument) is { } passed)
                            {
                                written.Add(passed);
                            }
                        }

                        break;
                }
            }

            return written;
        }

        /// <summary>值读堆或可能抛：静态字段、引用上的字段、引用/静态上的内联 getter、数组元素、整数除 / 取余、引用类型强转。</summary>
        private static bool ReadsHeap(SemanticExpression value) =>
            SemanticExpressionWalk.All(value).Any(expression => expression switch
            {
                SemanticExpression.Unary unary => unary.Operator == "cast" && unary.Type is not (TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum),
                SemanticExpression.Binary binary => binary.Operator is "/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" && binary.Type is not TypeConstraint.Float,
                SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local or SemanticExpression.Parameter } field => field.Receiver.Type is not TypeConstraint.ManagedValue,
                SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Receiver: SemanticExpression.Local or SemanticExpression.Parameter } getter => getter.Receiver.Type is not TypeConstraint.ManagedValue,
                SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter } => true,
                SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference => true,
                _ => false
            });

        /// <summary>
        /// 语句可能写堆：调用（内联 getter 除外）、不平凡的 new、内建（清零除外）、await、存储内建，或往静态字段 / 引用上的字段 / 数组元素里写。
        /// 只读堆不算：两次只读交换先后，读到的值一样（都不在 try 里，抛出时局部的半成品没人看得到）。
        /// </summary>
        private bool WritesHeap(StructuredStatement statement)
        {
            if (statement is StructuredStatement.Semantic { Statement: var semantic })
            {
                if (semantic is SemanticStatement.StoreIntrinsic
                    || semantic is SemanticStatement.Assign { Target: var target } && !LocalTarget(target))
                {
                    return true;
                }
            }

            return StructuredExpressionWalk.All(statement).Any(expression => expression switch
            {
                SemanticExpression.Call call => call.InlinedAccessor != InlinedAccessorKind.Getter,
                SemanticExpression.NewObject creation => !PureConstruction(creation),
                SemanticExpression.RuntimeIntrinsic { Name: "Default" } => false,
                SemanticExpression.RuntimeIntrinsic or SemanticExpression.Await => true,
                _ => false
            });
        }

        /// <summary>写目标落在局部 / 形参自身，或值类型局部 / 形参（一路都是值类型字段）里。</summary>
        private static bool LocalTarget(SemanticExpression target) =>
            target switch
            {
                SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => receiver.Type is TypeConstraint.ManagedValue && LocalTarget(receiver),
                _ => false
            };

        /// <summary>值类型的 new：无参（清零）、平凡构造器（只把形参写进字段），或成员都是字段的初始化器——都不碰堆。</summary>
        private bool PureConstruction(SemanticExpression.NewObject creation) =>
            creation.Type is TypeConstraint.ManagedValue
            && (creation.Members.IsDefault
                ? creation.Arguments.Length == 0 || constructors.TrivialConstructorFields(creation.ObjectType, creation.Arguments.Length) is not null
                : fields.ValueTypeInstanceFields(creation.ObjectType) is { } layout
                    && creation.Members.All(member => layout.Any(field => field.Key.Name == member.Name)));

        /// <summary><c>v.f = x</c>，或（<paramref name="setters"/> 为真时）<c>v.set_P(x)</c>；值里不读 v。</summary>
        private static Write? Store(StructuredStatement statement, int id, bool setters)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local receiver } field,
                        Value: var value
                    }
                } when receiver.Id == id && !Reads(value, id):
                    return new Write(field.Key, value, field.Type, false);
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Call
                        {
                            InlinedAccessor: InlinedAccessorKind.Getter,
                            InlinedField: { } backingField,
                            Receiver: SemanticExpression.Local receiver
                        } getter,
                        Value: var value
                    }
                } when receiver.Id == id && !Reads(value, id):
                    return new Write(backingField, value, getter.Type, false);
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call { Receiver: SemanticExpression.Local receiver, Method: { } method, Arguments: [var value] } call
                    }
                } when setters && receiver.Id == id && Property(method.Name) is { } property && !Reads(value, id):
                    return new Write(
                        new FieldKey(method.DeclaringType, property),
                        value,
                        !call.ParameterTypes.IsDefault && call.ParameterTypes.Length == 1 ? call.ParameterTypes[0] : value.Type,
                        true);
                default:
                    return null;
            }
        }

        /// <summary>属性 setter 的方法名 <c>set_P</c> 里的 P（显式接口实现 <c>I.set_P</c> 不算）。</summary>
        private static string? Property(string name) =>
            name.Length > 4 && name.StartsWith("set_", StringComparison.Ordinal) && !name.Contains('.', StringComparison.Ordinal)
                ? name[4..]
                : null;

        /// <summary>
        /// 每个成员都是「从同类型的值抄同名字段」：值类型拷贝的 ABI 残形，由投影拷贝那趟收回整颗来源（抄漏的字段多半是被宽访存一并带走了）。
        /// 只有一部分是抄来的不算（那趟只认全是抄的）。
        /// </summary>
        private static bool IsProjection(List<Write> run, TypeKey type) =>
            run.All(item => !item.Setter
                && item.Value is SemanticExpression.Field { Key: var source }
                && source.Name == item.Field.Name
                && source.DeclaringType.Equals(type));

        private bool Covers(TypeKey type, List<Write> run) =>
            fields.ValueTypeInstanceFields(type) is { } layout
            && layout.Length == run.Count
            && layout.All(field => run.Any(item => item.Field.Name == field.Key.Name));

        /// <summary>
        /// 对象初始化器 <c>new T { a = x, b = y }</c>：从零开始按书写顺序写字段，与清零后逐字段写完全一样（求值次序也一样）。
        /// 零值成员省掉（初始化器本来从零开始）。成员都得在当前类型里可访问（内联进来的构造器可能写的是私有字段）。
        /// </summary>
        private SemanticExpression.NewObject? Initializer(
            TypeKey type,
            List<Write> run,
            Evidence.EvidenceSet evidence)
        {
            if (access is not null && run.Any(item => !item.Setter && !access.CanAccessFieldDirectly(item.Field, context, new TypeConstraint.ManagedValue(type, evidence))))
            {
                return null;
            }

            // 成员得真是这个类型的：字段在它的实例字段里、setter 声明在它身上（局部类型定错时字段写挂的是别的类型，写成初始化器会是 CS0117）。
            if (fields.ValueTypeInstanceFields(type) is not { } layout
                || !run.All(item => item.Setter
                    ? TypeKey.SameDefinition(item.Field.DeclaringType, type)
                    : layout.Any(field => field.Key.Name == item.Field.Name)))
            {
                return null;
            }

            // setter 里可能不止赋值（换算、校验），零值的属性写不能省。
            var kept = run.Where(item => item.Setter || !IsZero(item.Value)).ToList();
            return new SemanticExpression.NewObject(
                type,
                [.. kept.Select(item => item.Value)],
                new TypeConstraint.ManagedValue(type, evidence),
                evidence,
                [.. kept.Select(item => item.Type)])
            {
                Members = [.. kept.Select(item => item.Field)]
            };
        }

        private static bool IsZero(SemanticExpression value) =>
            value is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert" } wrapped
                ? IsZero(wrapped.Operand)
                : value is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
            || value is SemanticExpression.Constant { Value: null or false }
            || value is SemanticExpression.Constant { Value: float single } && single == 0f && !float.IsNegative(single)
            || value is SemanticExpression.Constant { Value: double wide } && wide == 0.0 && !double.IsNegative(wide)
            || value is SemanticExpression.Constant { Value: not (float or double or string) } && SemanticConstants.TryInt64(value, out var bits) && bits == 0;

        /// <summary>
        /// 泛型值类型实例（<c>UniTask&lt;AsyncUnit&gt;</c>）的构造形参是定义上的开放类型（<c>IUniTaskSource&lt;T&gt;</c>），所写字段的类型是按实例代换过的
        /// （<c>IUniTaskSource&lt;AsyncUnit&gt;</c>）。平凡构造把第 k 个形参原样写进这个字段，两边是同一个声明：形参是类型形参本身，或同一个泛型定义、
        /// 实参逐个也是这样对得上时，就是这个实例上的同一个类型。
        /// </summary>
        private static bool InstanceOfParameter(TypeConstraint field, TypeConstraint parameter) =>
            (field, parameter) switch
            {
                (TypeConstraint.ManagedReference { Type: { } closed }, TypeConstraint.ManagedReference { Type: { } open }) => InstanceOf(closed, open, 0),
                (TypeConstraint.ManagedValue { Type: var closed }, TypeConstraint.ManagedValue { Type: var open }) => InstanceOf(closed, open, 0),
                (_, TypeConstraint.ManagedReference { Type: { } bare }) => CSharpCoercion.IsUnboundTypeParameter(bare) && field is not TypeConstraint.Unknown,
                (_, TypeConstraint.ManagedValue { Type: var bareValue }) => CSharpCoercion.IsUnboundTypeParameter(bareValue) && field is not TypeConstraint.Unknown,
                _ => false
            };

        private static bool InstanceOf(TypeKey closed, TypeKey open, int depth) =>
            depth < 8
            && (CSharpCoercion.IsUnboundTypeParameter(open)
                || TypeKey.SameDefinition(closed, open)
                    && closed.Arguments.Length == open.Arguments.Length
                    && closed.Arguments.Zip(open.Arguments).All(pair => InstanceOf(pair.First, pair.Second, depth + 1)));

        private SemanticExpression.NewObject? Construct(
            TypeKey type,
            List<Write> run,
            Evidence.EvidenceSet evidence)
        {
            if (fields.ValueTypeInstanceFields(type) is not { } layout)
            {
                return null;
            }

            // 写的字段正好是某个构造的形参（不用补零）就用它；要补零的，每个字段都有形参的构造优先：元数更少的平凡构造是把其余字段
            // 写零的那种（`Vector3(x, y)` 写 z = 0、`UniTask<T>(source, token)` 写 result = default），只写了 x 时拿它补一个 0f
            // 写成 `new Vector3(a, 0f)`，按三个分量认的折叠（`Internal_FromEulerRad(new Vector3(a, 0f, 0f))` → Quaternion.Euler，
            // Car.FixedUpdate）就认不出。没有全元数的平凡构造才退到最少的那个。
            // 上面都对不上时，写 0 的字段可以不是构造的形参：从全零开始，构造没写的字段本来就是 0（`UniTask<bool>(source, token)` 的 result，
            // 栈上拼的时候还单独 `strb wzr` 写了一次）。只在元数比写的个数少时这样放宽，排在最后，从非零写的个数起试。
            var nonZero = run.Count(item => !IsZero(item.Value));
            foreach (var arity in Enumerable.Range(run.Count, Math.Max(0, layout.Length - run.Count + 1))
                         .OrderBy(arity => arity == run.Count ? 0 : arity == layout.Length ? 1 : 2)
                         .ThenBy(arity => arity)
                         .Concat(Enumerable.Range(Math.Max(1, nonZero), Math.Max(0, run.Count - Math.Max(1, nonZero)))))
            {
                if (constructors.TrivialConstructorFields(type, arity) is not { } assigned
                    || signatures.ConstructorParameterTypes(type, arity) is not { } parameters
                    || parameters.Length != arity
                    || !run.All(item => assigned.Any(field => field.Name == item.Field.Name) || arity < run.Count && IsZero(item.Value)))
                {
                    continue;
                }

                var arguments = new SemanticExpression[arity];
                var closed = new TypeConstraint[arity];
                var valid = true;
                for (var position = 0; position < arity && valid; position++)
                {
                    var name = assigned[position].Name;
                    var declared = layout.FirstOrDefault(field => field.Key.Name == name);
                    if (declared is null
                        || CSharpTypeRenderer.RenderName(declared.Type) != CSharpTypeRenderer.RenderName(parameters[position])
                            && !InstanceOfParameter(declared.Type, parameters[position]))
                    {
                        valid = false;
                        continue;
                    }

                    closed[position] = declared.Type;

                    var written = run.FirstOrDefault(item => item.Field.Name == name);
                    if (written.Value is { } value)
                    {
                        arguments[position] = value;
                    }
                    else if (Zero(parameters[position], evidence) is { } empty)
                    {
                        arguments[position] = empty;
                    }
                    else
                    {
                        valid = false;
                    }
                }

                if (!valid)
                {
                    continue;
                }

                // 构造调用按形参顺序求值：字段写的先后对不上时，只有都没有副作用的值才能挪。
                var order = run.Select(item => assigned.Select(field => field.Name).ToList().IndexOf(item.Field.Name)).Where(position => position >= 0).ToList();
                if (!order.SequenceEqual(order.Order()) && !run.All(item => IsPure(item.Value)))
                {
                    continue;
                }

                return new SemanticExpression.NewObject(
                    type,
                    [.. arguments],
                    new TypeConstraint.ManagedValue(type, evidence),
                    evidence,
                    [.. closed]);
            }

            return null;
        }

        private static SemanticExpression? Zero(TypeConstraint type, Evidence.EvidenceSet evidence) =>
            type switch
            {
                TypeConstraint.Integer { Width: 1 } => new SemanticExpression.Constant(false, type, evidence),
                TypeConstraint.Integer { Width: 64 } => new SemanticExpression.Constant(0L, type, evidence),
                TypeConstraint.Integer => new SemanticExpression.Constant(0, type, evidence),
                TypeConstraint.Float { Width: 32 } => new SemanticExpression.Constant(0f, type, evidence),
                TypeConstraint.Float => new SemanticExpression.Constant(0.0, type, evidence),
                _ => null
            };

        /// <summary>没有副作用、可以挪动求值时刻的值：字面量、局部、形参、字段读、已知纯数学调用与纯值构造及其运算。</summary>
        private static bool IsPure(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Field field => field.Receiver is null || IsPure(field.Receiver),
                SemanticExpression.Unary unary => !SemanticAliasing.IsMutatingUnary(unary) && !SemanticAliasing.IsAddressTakenUnary(unary) && IsPure(unary.Operand),
                SemanticExpression.Binary binary => IsPure(binary.Left) && IsPure(binary.Right),
                SemanticExpression.Call call => KnownPureCalls.IsPure(call) && call.Arguments.All(IsPure),
                SemanticExpression.NewObject created => KnownPureCalls.IsPure(created) && created.Arguments.All(IsPure),
                _ => false
            };

        private StructuredStatement Statement(StructuredStatement statement, bool interleave) =>
            statement switch
            {
                StructuredStatement.Semantic { Statement: var sem } node
                    when SemanticExpressionWalk.All(sem).Any(e => e is SemanticExpression.Lambda { StructuredBody: not null }) =>
                    node with
                    {
                        Statement = SemanticExpressionMap.Map(sem, expr => expr is SemanticExpression.Lambda { StructuredBody: { } lambdaBody } lambda
                            ? lambda with { StructuredBody = Block(lambdaBody, interleave: true) }
                            : expr)
                    },
                StructuredStatement.Block block => Block(block, interleave),
                StructuredStatement.If conditional => conditional with
                {
                    Then = Block(conditional.Then, interleave),
                    Else = conditional.Else is { } otherwise ? Block(otherwise, interleave) : null
                },
                StructuredStatement.While loop => loop with { Body = Block(loop.Body, interleave) },
                StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body, interleave) },
                StructuredStatement.For loop => loop with { Body = Block(loop.Body, interleave) },
                StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body, interleave) },
                StructuredStatement.Using scope => scope with { Body = Block(scope.Body, interleave: false) },
                StructuredStatement.Switch selection => selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, interleave) })],
                    Default = Block(selection.Default, interleave)
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = Block(guarded.Body, interleave: false),
                    Handler = Block(guarded.Handler, interleave),
                    Catches = guarded.Catches.IsDefaultOrEmpty
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(clause => clause with { Body = Block(clause.Body, guarded.EffectiveFinally is null && interleave) })],
                    Finally = guarded.Finally is { } fin ? Block(fin, interleave) : null
                },
                _ => statement
            };

        private static bool Mentions(StructuredStatement statement, int id) =>
            StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(local => local.Id == id)
            || ContainsJump(statement);

        private static bool Reads(SemanticExpression expression, int id) =>
            SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Any(local => local.Id == id);

        /// <summary>标签 / goto / 分派器：别处可能跳进来，清零未必还支配后面的字段写。</summary>
        private static bool ContainsJump(StructuredStatement statement) =>
            StructuredLabels.ContainsJumpOrLabel(statement);
    }
}
