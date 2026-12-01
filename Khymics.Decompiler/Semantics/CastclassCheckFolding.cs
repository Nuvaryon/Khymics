using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record CastclassCheckFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// il2cpp 内联的 <c>CastclassClass</c>（libil2cpp <c>il2cpp-codegen.h</c>）：先比继承深度
/// <c>klass(x)-&gt;typeHierarchyDepth &lt; T-&gt;typeHierarchyDepth</c>，再比槽
/// <c>klass(x)-&gt;typeHierarchy[T-&gt;typeHierarchyDepth - 1] != T</c>，任何一条成立就
/// <c>RaiseInvalidCastException(x, T)</c>——一次已证不返回、头两个实参正是被测对象与被测类的调用。密封类的
/// <c>CastclassSealed</c> 直接比 <c>klass(x) != T</c>，失败一侧相同。
/// 源码里那只是 <c>(T)x</c>：转换本身在失败时抛 InvalidCastException，检查不是用户写的。
/// 检查删掉，转换不能跟着丢：证明类型的那一比（继承槽 == T，或密封类 klass(x) == T）之后写下 <c>y = (T)x</c>，
/// 受它支配的块里对 x 的使用换成 y——<c>foreach (Match m in matches)</c> 之后 <c>m.Groups</c> 才是 Match 上的虚调用。
/// 表与深度的位移来自画像；失败一侧经无条件跳转、只给局部赋无副作用的值（寄存器残值）后到那次调用。
/// <c>(x as T).M()</c>：内联 <c>IsInstClass</c> 的两比失败都给 null，紧跟的 <c>NullCheck</c> 让它们同 x 的判空一起落到
/// <c>throw new NullReferenceException()</c>。检查同样删掉，证明处写 <c>y = x as T</c>（不是 <c>(T)x</c>：失败是空引用，不是转换异常）。
/// 对不上（比的不是同一个对象 / 同一个类、失败一侧还做了别的事）就不动。
/// </summary>
public static class CastclassCheckFolding
{
    public static CastclassCheckFoldingResult Apply(SemanticMethod method, IStaticFieldLookup? layout)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (layout is not { TypeHierarchyDisplacement: { } table, TypeHierarchyDepthDisplacement: { } depth })
        {
            return new CastclassCheckFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var casts = new List<(int Block, SemanticExpression Instance, TypeKey Type, string Conversion)>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            var (instance, klass, failWhenTrue, proves) = Failure(branch.Condition, definitions, table, depth);
            if (instance is null || klass is null)
            {
                continue;
            }

            var failing = failWhenTrue ? branch.TrueBlock : branch.FalseBlock;
            var success = failWhenTrue ? branch.FalseBlock : branch.TrueBlock;
            var conversion = failing == success
                ? null
                : RaisesInvalidCast(failing, instance, klass, blocks, definitions)
                    ? "cast"
                    : ImplicitCheckFolding.ThrowsNullReference(failing, blocks)
                        ? "as"
                        : null;
            if (conversion is null)
            {
                continue;
            }

            rewritten[block.Id] = block with
            {
                Statements = [.. block.Statements[..^1], new SemanticStatement.Branch(success, branch.Evidence)]
            };
            if (proves && TestedType(klass, definitions, method.Method, layout) is { } type)
            {
                casts.Add((block.Id, instance, type, conversion));
            }
        }

        if (rewritten.Count == 0)
        {
            return new CastclassCheckFoldingResult(method, 0);
        }

        var folded = SemanticReachability.KeepReachable(method, rewritten);
        // 证明之后 clang 有时把 IsInstClass 的值再算一遍（`slot == T ? x : null`，深度前面比过了，这次只比槽）：
        // 受那次证明支配的块里它恒为真，就是 x（AnyRPG 的 `(pages[i] as T).f`，Unity 2022.3.62）。
        (SemanticExpression Instance, SemanticExpression Kept, TypeKey Type)? Rechecked(SemanticExpression expression) =>
            expression is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] }
            && Failure(condition, definitions, table, depth) is ({ } instance, { } klass, var failWhenTrue, true)
            && (failWhenTrue ? (whenFalse, whenTrue) : (whenTrue, whenFalse)) is var (kept, dropped)
            && IsNull(dropped)
            && TestedType(klass, definitions, method.Method, layout) is { } type
                ? (instance, kept, type)
                : null;
        // 同一处还有完整的第二次 `x as T`（先比深度、再比槽）时，深度那一比同样恒「通过」（InventoryPanel 的 `oldEquipment as T`）：
        // 只换掉槽那一半，剩下的深度比较凑不成完整检查，就留成了 `load.unknown(klass, 304) < …`。
        (SemanticExpression Instance, TypeKey Type, bool FailWhenTrue)? DepthChecked(SemanticExpression condition) =>
            Failure(condition, definitions, table, depth) is ({ } instance, { } klass, var failWhenTrue, false)
            && TestedType(klass, definitions, method.Method, layout) is { } type
                ? (instance, type, failWhenTrue)
                : null;
        return new CastclassCheckFoldingResult(WriteCasts(folded, casts, Rechecked, DepthChecked), rewritten.Count);
    }

    /// <summary>
    /// 被测类是 <c>metadata.type:T</c>（klass 槽的值，类型上挂着 T）时的 T。共享泛型里被测类是 RGCTX 槽的读
    /// （<c>(value as Registerations&lt;T&gt;).TheObjs</c> 比的是 <c>method-&gt;rgctx_data[1]</c>），本趟跑在 RGCTX 收折之前，按槽查同一张表；
    /// 认不出就只删检查、不写转换，x 上的字段读只能按 x 原来的静态类型解（g4 EventCenterMgr 曾成 <c>((Registerations)value).TheObjs</c>）。
    /// </summary>
    private static TypeKey? TestedType(
        SemanticExpression klass,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MethodKey method,
        IStaticFieldLookup layout) =>
        (Unwrap(klass, definitions) is SemanticExpression.RuntimeIntrinsic { Name: var name } named
                && name.StartsWith("metadata.type:", StringComparison.Ordinal)
            ? named
            : RgctxTypeFolding.TypeSlot(klass, method, definitions, layout)) is
        {
            Type: TypeConstraint.ManagedReference { Type: { } type }
        }
            ? type
            : null;

    /// <summary>
    /// 证明类型的那一比折掉之后写下 <c>y = (T)x</c> / <c>y = x as T</c>（检查块末尾、跳到成功块之前），受检查块支配的后续块里对 x 的使用换成 y。
    /// x 必须只有一次定义（局部）或从不被赋值（形参），或者在证明块支配的区域里不再被赋值（两条臂各给一次、汇合之后才测的局部：
    /// g4 DOTweenAnimation.ReEvaluateRelativeTween 的 `((Tweener)tween).ChangeEndValue`）：证明块支配使用块时，从证明到使用的每条路
    /// 都只经过受它支配的块，那里没有赋值，使用处就是检查时的那颗值。同一个 x 有几次检查时，每个块取支配它的最内层那次。
    /// </summary>
    /// <param name="rechecked">认 <c>slot == T ? x : null</c> 这样的检查值：被测对象、保留的那一臂、被测类。受同一个对象、同一个类的证明支配时换成转换后的 y。</param>
    /// <param name="depthChecked">认深度那一比（<c>depth(klass(x)) &lt; depth(T)</c>）：被测对象、被测类、为真时是不是失败。受同一个对象、同一个类的证明支配时恒通过。</param>
    private static SemanticMethod WriteCasts(
        SemanticMethod method,
        List<(int Block, SemanticExpression Instance, TypeKey Type, string Conversion)> casts,
        Func<SemanticExpression, (SemanticExpression Instance, SemanticExpression Kept, TypeKey Type)?> rechecked,
        Func<SemanticExpression, (SemanticExpression Instance, TypeKey Type, bool FailWhenTrue)?> depthChecked)
    {
        if (casts.Count == 0)
        {
            return method;
        }

        var definingBlocks = new Dictionary<int, List<int>>();
        var mutatedParameters = new HashSet<int>();
        var escapedLocals = new HashSet<int>();
        void NoteLocalMutation(int id, int blockId) =>
            (definingBlocks.TryGetValue(id, out var list) ? list : definingBlocks[id] = []).Add(blockId);
        void NoteByRefArg(SemanticExpression arg, int blockId)
        {
            if (arg is SemanticExpression.Local byRefLocal)
            {
                NoteLocalMutation(byRefLocal.Id, blockId);
            }
            else if (arg is SemanticExpression.Parameter byRefParam)
            {
                mutatedParameters.Add(byRefParam.Index);
            }
        }

        foreach (var definingBlock in method.Blocks)
        {
            foreach (var statement in definingBlock.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var definedId } })
                {
                    NoteLocalMutation(definedId, definingBlock.Id);
                }
                else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter { Index: var definedParam } })
                {
                    mutatedParameters.Add(definedParam);
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    switch (node)
                    {
                        case SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLocal }:
                            escapedLocals.Add(addrLocal.Id);
                            break;
                        case SemanticExpression.AddressOf { Target: SemanticExpression.Parameter addrParam }:
                            mutatedParameters.Add(addrParam.Index);
                            break;
                        case SemanticExpression.Call call:
                            if (call.StructureReturn is SemanticExpression.Local sretLocal)
                            {
                                NoteLocalMutation(sretLocal.Id, definingBlock.Id);
                            }

                            if (!call.ParameterTypes.IsDefaultOrEmpty)
                            {
                                var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                                for (var i = 0; i < count; i++)
                                {
                                    if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In })
                                    {
                                        NoteByRefArg(call.Arguments[i], definingBlock.Id);
                                    }
                                }
                            }

                            break;
                        case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                        {
                            var count = Math.Min(created.Arguments.Length, created.ParameterTypes.Length);
                            for (var i = 0; i < count; i++)
                            {
                                if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In })
                                {
                                    NoteByRefArg(created.Arguments[i], definingBlock.Id);
                                }
                            }

                            break;
                        }
                        case SemanticExpression.RuntimeIntrinsic { StructureReturn: SemanticExpression.Local iSretLocal }:
                            NoteLocalMutation(iSretLocal.Id, definingBlock.Id);
                            break;
                    }
                }
            }
        }

        bool Stable(SemanticExpression instance) => instance switch
        {
            SemanticExpression.Local local => !escapedLocals.Contains(local.Id)
                && definingBlocks.TryGetValue(local.Id, out var defs) && defs.Count == 1,
            SemanticExpression.Parameter parameter => !mutatedParameters.Contains(parameter.Index)
                && !ByRefParameterAccessFolding.IsByRef(parameter),
            _ => false
        };

        var regionDominators = new Lazy<SemanticDominators>(() => SemanticDominators.Compute(method));
        bool NotReassignedBelow(SemanticExpression instance, int proof) =>
            instance is SemanticExpression.Local local
            && !escapedLocals.Contains(local.Id)
            && definingBlocks.TryGetValue(local.Id, out var defined)
            && defined.All(definedIn => definedIn == proof || !regionDominators.Value.Dominates(proof, definedIn));

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var nextLocal = method.Blocks.SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var predecessors = NormalPredecessors(method);
        var written = new List<(int Block, SemanticExpression Instance, SemanticExpression.Local Cast, TypeKey Type)>();
        foreach (var (proving, instance, type, conversion) in casts)
        {
            if (!blocks.ContainsKey(proving))
            {
                continue;
            }

            var block = AboveNullGuard(proving, instance, blocks, predecessors);
            if (!Stable(instance) && !NotReassignedBelow(instance, block))
            {
                continue;
            }

            var evidence = instance.Evidence;
            var cast = new SemanticExpression.Local(nextLocal++, null, new TypeConstraint.ManagedReference(type, evidence), evidence);
            var statements = blocks[block].Statements;
            blocks[block] = blocks[block] with
            {
                Statements = [.. statements[..^1], new SemanticStatement.Assign(cast, new SemanticExpression.Unary(conversion, instance, cast.Type, evidence), evidence), statements[^1]]
            };
            written.Add((block, instance, cast, type));
        }

        if (written.Count == 0)
        {
            return method;
        }

        var withCasts = AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => blocks[block.Id]));
        var dominators = SemanticDominators.Compute(withCasts);
        var result = new List<SemanticBlock>();
        var settled = false;
        foreach (var block in withCasts.Blocks)
        {
            var updated = block;
            foreach (var group in written.GroupBy(item => SemanticDump.Expression(item.Instance)))
            {
                // 支配这个块（且不是它自己）的各次检查里最内层的那次：被其余所有次支配。
                var covering = group.Where(item => item.Block != block.Id && dominators.Dominates(item.Block, block.Id)).ToArray();
                var innermost = covering.FirstOrDefault(item => covering.All(other => dominators.Dominates(other.Block, item.Block)));
                if (innermost.Cast is not { } replacement)
                {
                    continue;
                }

                var instance = innermost.Instance;
                if (updated.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch branch
                    && depthChecked(branch.Condition) is var (checkedInstance, checkedType, failWhenTrue)
                    && SameInstance(checkedInstance, instance)
                    && TypeKey.SameDefinition(checkedType, innermost.Type))
                {
                    updated = updated with
                    {
                        Statements = [.. updated.Statements[..^1], new SemanticStatement.Branch(failWhenTrue ? branch.FalseBlock : branch.TrueBlock, branch.Evidence)]
                    };
                    settled = true;
                }

                updated = updated with
                {
                    Statements = [.. updated.Statements.Select(statement => SemanticExpressionRewrite.Statement(statement, expression =>
                        SameInstance(expression, instance)
                        // 自底向上改写：走到这个 select 时，它保留的那一臂已经换成了 y。
                        || rechecked(expression) is var (again, kept, type)
                            && SameInstance(again, instance)
                            && (SameInstance(kept, instance) || SameInstance(kept, replacement))
                            && TypeKey.SameDefinition(type, innermost.Type)
                            ? replacement
                            : expression))]
                };
            }

            result.Add(updated);
        }

        return settled
            ? SemanticReachability.KeepReachable(withCasts, result.ToDictionary(block => block.Id))
            : AccessPathFolding.WithBlocks(withCasts, result);
    }

    /// <summary>
    /// <c>(T)x</c> 对 null 不抛：il2cpp 先 <c>if (x == null) goto 汇合</c> 再做继承检查，空的那一路绕过检查直接汇合。
    /// 转换写在证明类型的那一比之后，就支配不到汇合之后的使用（<c>(AdsKeys)field.GetValue(o)</c> 之后的字段读都留成
    /// <c>load.unknown(x, 16)</c>）。从证明处顺着唯一前驱往回走（路上只有算 klass / 深度的无副作用读），碰到对同一个对象的
    /// 判空就把转换提到判空之前——两路都是同一个 <c>(T)x</c>。
    /// </summary>
    private static int AboveNullGuard(
        int proving,
        SemanticExpression instance,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var current = proving;
        for (var step = 0; step < 4; step++)
        {
            if (!predecessors.TryGetValue(current, out var above) || above.Count != 1 || !blocks.TryGetValue(above[0], out var previous))
            {
                return proving;
            }

            if (previous.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch guard)
            {
                return NonNullTarget(guard, instance) == current ? previous.Id : proving;
            }

            if (previous.Statements[..^1].Any(statement => statement is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                    || !SideEffectFree(value)))
            {
                return proving;
            }

            current = previous.Id;
        }

        return proving;
    }

    /// <summary>判空分支（<c>x == null</c> / <c>x != null</c>）里 x 非空的那一侧；不是对这个对象判空时为 null。</summary>
    private static int? NonNullTarget(SemanticStatement.ConditionalBranch guard, SemanticExpression instance) =>
        guard.Condition is SemanticExpression.Binary { Operator: "==" or "!=" } test
        && (SameInstance(test.Left, instance) && IsNull(test.Right) || SameInstance(test.Right, instance) && IsNull(test.Left))
            ? test.Operator == "==" ? guard.FalseBlock : guard.TrueBlock
            : null;

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var zero) && zero == 0;

    private static Dictionary<int, List<int>> NormalPredecessors(SemanticMethod method)
    {
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block).Distinct())
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    list = [];
                    predecessors[successor] = list;
                }

                list.Add(block.Id);
            }
        }

        return predecessors;
    }

    private static bool SameInstance(SemanticExpression expression, SemanticExpression instance) => (expression, instance) switch
    {
        (SemanticExpression.Local left, SemanticExpression.Local right) => left.Id == right.Id,
        (SemanticExpression.Parameter left, SemanticExpression.Parameter right) => left.Index == right.Index,
        _ => false
    };

    /// <summary>
    /// 条件是继承深度或继承槽测试时：被测对象、被测类（照条件里的写法）、条件为真是否就是失败，以及这一比是否证明了类型
    /// （继承槽 == T、密封类 klass(x) == T 证明；深度比较只是前置条件）。
    /// </summary>
    private static (SemanticExpression? Instance, SemanticExpression? Klass, bool FailWhenTrue, bool Proves) Failure(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long table,
        long depth)
    {
        var inverted = false;
        while (condition is SemanticExpression.Unary { Operator: "!" } negated)
        {
            inverted = !inverted;
            condition = negated.Operand;
        }

        if (condition is not SemanticExpression.Binary { Left: var left, Right: var right } compare)
        {
            return default;
        }

        // klass(x)->typeHierarchyDepth < T->typeHierarchyDepth：x 的类在继承链上比 T 还浅，不可能是 T 的后代。
        // clang 也会写成反面（`depth(x) >= depth(T)` 时跳到通过那一侧）：>= / <= 是 < / > 的否定。
        if (compare.Operator is "<" or ">" or ">=" or "<=")
        {
            var negated = compare.Operator is ">=" or "<=";
            var (shallow, deep) = compare.Operator is "<" or ">=" ? (left, right) : (right, left);
            return DepthOf(shallow, definitions, depth) is { } instanceKlass
                && Instance(instanceKlass, definitions) is { } instance
                && DepthOf(deep, definitions, depth) is { } tested
                    ? (instance, tested, !inverted != negated, false)
                    : default;
        }

        if (compare.Operator is not ("==" or "!="))
        {
            return default;
        }

        foreach (var (entry, expected) in new[] { (left, right), (right, left) })
        {
            if (Il2CppClassFacts.TryHierarchySlot(entry, definitions, out var tableRead, out var depthRead)
                && Unwrap(tableRead, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var klass, var tableOffset] }
                && SemanticConstants.TryInt64(tableOffset, out var tableDisplacement)
                && tableDisplacement == table
                && DepthOf(depthRead, definitions, depth) is { } tested
                && Same(tested, expected, definitions)
                && Instance(klass, definitions) is { } instance)
            {
                // 槽 == T 是成功；!= 是失败。
                return (instance, expected, (compare.Operator == "!=") != inverted, true);
            }
        }

        // 密封类（CastclassSealed）：klass(x) 直接与 T 比，不走继承表。
        foreach (var (entry, expected) in new[] { (left, right), (right, left) })
        {
            if (Instance(entry, definitions) is { } instance && Instance(expected, definitions) is null)
            {
                return (instance, expected, (compare.Operator == "!=") != inverted, true);
            }
        }

        return default;
    }

    /// <summary><c>load.unknown(k, typeHierarchyDepth)</c> 里的 k（允许外层带无符号比较的 <c>cast</c> / 宽度转换或 <c>&amp; 0xFF</c> 字节掩码）。</summary>
    private static SemanticExpression? DepthOf(SemanticExpression read, IReadOnlyDictionary<int, SemanticExpression> definitions, long depth)
    {
        var peeled = Il2CppClassFacts.Peel(read, definitions);
        if (peeled is SemanticExpression.Binary { Operator: "&" } masked)
        {
            if (SemanticConstants.TryInt64(masked.Right, out var rmask) && rmask == 0xFF)
            {
                peeled = Il2CppClassFacts.Peel(masked.Left, definitions);
            }
            else if (SemanticConstants.TryInt64(masked.Left, out var lmask) && lmask == 0xFF)
            {
                peeled = Il2CppClassFacts.Peel(masked.Right, definitions);
            }
        }

        return peeled is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var klass, var offset] }
            && SemanticConstants.TryInt64(offset, out var displacement)
            && displacement == depth
                ? klass
                : null;
    }

    /// <summary>klass 是 <c>load.unknown(x)</c> / <c>load.unknown(x, 0)</c>（对象头第一个字）时的 x。</summary>
    private static SemanticExpression? Instance(SemanticExpression klass, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        Unwrap(klass, definitions) switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var instance] } => instance,
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var instance, var zero] }
                when SemanticConstants.TryInt64(zero, out var offset) && offset == 0 => instance,
            _ => null
        };

    /// <summary>
    /// 失败一侧：经无条件跳转走到一次以合成 noreturn 终结的调用，头两个实参在那一刻就是 (x, T)。路上只许给局部赋无副作用的值
    /// （记下来，调用实参按它们解）；被测对象与类若是局部，路上不能改它。
    /// </summary>
    private static bool RaisesInvalidCast(
        int start,
        SemanticExpression instance,
        SemanticExpression klass,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var path = new Dictionary<int, SemanticExpression>();
        var current = start;
        var visited = new HashSet<int>();
        while (visited.Add(current) && blocks.TryGetValue(current, out var block) && block.Statements.Length > 0)
        {
            SemanticExpression? raised = null;
            foreach (var statement in block.Statements[..^1])
            {
                if (CallOf(statement) is { } call)
                {
                    if (raised is not null)
                    {
                        return false;
                    }

                    raised = call;
                    continue;
                }

                if (raised is not null
                    || statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                    || !SideEffectFree(value))
                {
                    return false;
                }

                path[local.Id] = value;
            }

            switch (block.Statements[^1])
            {
                case SemanticStatement.Throw thrown when SyntheticNoreturn.IsTerminator(thrown):
                    var arguments = raised switch
                    {
                        SemanticExpression.Call call => call.Arguments,
                        SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments,
                        _ => default
                    };
                    return arguments is [var obj, var target, ..]
                        && Untouched(instance, path)
                        && Untouched(klass, path)
                        && Same(Resolve(obj, path), instance, definitions)
                        && Same(Resolve(target, path), klass, definitions);
                // 抛出 helper 认出之后（先拼消息再 Raise 的那种，见 HelperBodyTrace 的 noReturn）降成了 `throw new InvalidCastException()`，
                // 不再带 (x, T)：失败一侧还是这一处转换，比的是谁由测试那一侧说。
                case SemanticStatement.Throw { RuntimeRaised: true, Value: SemanticExpression.NewObject { ObjectType: { Namespace: "System", Name: "InvalidCastException" } } }
                    when raised is null:
                    return Untouched(instance, path) && Untouched(klass, path);
                case SemanticStatement.Branch next when raised is null:
                    current = next.TargetBlock;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    private static SemanticExpression? CallOf(SemanticStatement statement) =>
        (statement switch
        {
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Assign { Target: SemanticExpression.Local } assign => assign.Value,
            _ => null
        }) switch
        {
            SemanticExpression.Call call => call,
            SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic when name.StartsWith("call.", StringComparison.Ordinal) => intrinsic,
            _ => null
        };

    /// <summary>不读写内存以外状态的值：没有调用、没有引用类型的分配。</summary>
    private static bool SideEffectFree(SemanticExpression value) =>
        !SemanticExpressionWalk.All(value).Any(item =>
            item is SemanticExpression.Call
            || item is SemanticExpression.NewObject { Type: not TypeConstraint.ManagedValue }
            || item is SemanticExpression.NewArray
            || item is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("call.", StringComparison.Ordinal));

    private static bool Untouched(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> path) =>
        !SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Any(local => path.ContainsKey(local.Id));

    private static SemanticExpression Resolve(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> path) =>
        expression is SemanticExpression.Local local && path.TryGetValue(local.Id, out var assigned) ? assigned : expression;

    private static SemanticExpression Unwrap(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        Il2CppClassFacts.Peel(expression, definitions);

    private static bool SameIndex(SemanticExpression left, SemanticExpression right, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        Same(left, right, definitions)
        || SemanticConstants.TryInt64(left, out var first) && SemanticConstants.TryInt64(right, out var second) && first == second;

    /// <summary>同一个值：同号局部 / 同一形参 / 同一字段（接收者也相同）/ 同名运行时用法，单赋值局部按定义看。</summary>
    private static bool Same(SemanticExpression left, SemanticExpression right, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (left is SemanticExpression.Local first && right is SemanticExpression.Local second && first.Id == second.Id)
        {
            return true;
        }

        left = Unwrap(left, definitions);
        right = Unwrap(right, definitions);
        return (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key == b.Key
                && a.IsStatic == b.IsStatic
                && (a.Receiver is null ? b.Receiver is null : b.Receiver is not null && Same(a.Receiver, b.Receiver, definitions)),
            (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b) =>
                a.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                && string.Equals(a.Name, b.Name, StringComparison.Ordinal),
            // 失败一侧把对象又读了一遍交给 raise（`ldr x0, [x19, #32]`，x21 早已被挪作他用）：同一格。
            (SemanticExpression.ArrayElement a, SemanticExpression.ArrayElement b) =>
                Same(a.Array, b.Array, definitions)
                && SameIndex(a.Index, b.Index, definitions)
                && (a.Second is null ? b.Second is null : b.Second is not null && SameIndex(a.Second, b.Second, definitions)),
            _ => false
        };
    }
}
