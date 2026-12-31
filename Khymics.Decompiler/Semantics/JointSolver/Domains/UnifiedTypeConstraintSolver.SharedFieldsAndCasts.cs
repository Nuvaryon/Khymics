using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;
using Khymics.Decompiler.Semantics.Fgs;
using Khymics.Decompiler.Structuring;
using static Khymics.Decompiler.Semantics.SemanticMethodWalk;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class UnifiedTypeConstraintSolver
{
    private static class InlineCastclassSolver
    {
    public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method, IStaticFieldLookup? layout)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (layout is not { TypeHierarchyDisplacement: { } table, TypeHierarchyDepthDisplacement: { } depth })
        {
            return (method, 0);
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

        var isFolded = FoldInlineIsTests(method, layout, table, depth);
        if (isFolded.Folded > 0)
        {
            method = isFolded.Method;
            definitions = SemanticDefinitions.Collect(method);
            blocks = method.Blocks.ToDictionary(block => block.Id);
        }

        if (rewritten.Count == 0)
        {
            return (method, isFolded.Folded);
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
        return (WriteCasts(folded, casts, Rechecked, DepthChecked), rewritten.Count + isFolded.Folded);
    }

    private static (SemanticMethod Method, int Folded) FoldInlineIsTests(
        SemanticMethod method,
        IStaticFieldLookup layout,
        long table,
        long depth)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            return (method, 0);
        }

        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, layout as IInstanceFieldLookup);

        SemanticExpression? MakeIsExpression(SemanticExpression instance, SemanticExpression klass, EvidenceSet ev)
        {
            if (TestedType(klass, definitions, method.Method, layout) is { } targetType)
            {
                var refType = new TypeConstraint.ManagedReference(targetType, ev);
                return new SemanticExpression.Binary(
                    "!=",
                    new SemanticExpression.Unary("as", instance, refType, ev),
                    new SemanticExpression.Constant(null, refType, ev),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, ev),
                    ev);
            }

            var peeledKlass = Il2CppClassFacts.Peel(klass, definitions);
            if (peeledKlass.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Type" } sysTypeKey })
            {
                var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, ev);
                var objType = new TypeConstraint.ManagedReference(new TypeKey(coreLib, "System", "Object"), ev);
                return new SemanticExpression.Call(
                    new MethodKey(sysTypeKey, "IsInstanceOfType"),
                    "IsInstanceOfType",
                    peeledKlass,
                    [instance],
                    CallDispatch.Virtual,
                    boolType,
                    ev,
                    [objType]);
            }

            return null;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;

        foreach (var block in method.Blocks)
        {
            if (rewritten.ContainsKey(block.Id)
                || block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch depthBranch)
            {
                continue;
            }

            var (instance, klass, depthFailWhenTrue, depthProves) = Failure(depthBranch.Condition, definitions, table, depth);
            if (instance is null || klass is null || depthProves)
            {
                continue;
            }

            var depthFailId = depthFailWhenTrue ? depthBranch.TrueBlock : depthBranch.FalseBlock;
            var depthPassId = depthFailWhenTrue ? depthBranch.FalseBlock : depthBranch.TrueBlock;
            if (depthFailId == depthPassId
                || rewritten.ContainsKey(depthPassId)
                || cfg.PredecessorsOf(depthPassId) is not [var solePred] || solePred != block.Id
                || !cfg.Blocks.TryGetValue(depthPassId, out var passBlock)
                || !passBlock.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                continue;
            }

            // Case A: passBlock computes `outLoc = ssa.select(slotCond, vMatch, vMismatch); goto J`
            // while failBlock computes `outLoc = vFail; goto J` with `Deref(vMismatch) == Deref(vFail)`.
            if (passBlock.Statements is [.., SemanticStatement.Assign { Target: SemanticExpression.Local outLoc, Value: var selectCandidate } selectAssign, SemanticStatement.Branch passExit]
                && passBlock.Statements[..^2].All(s => s is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var v } && SideEffectFree(v))
                && selectCandidate is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var slotCond, var whenTrue, var whenFalse] } selectIntr
                && Failure(slotCond, definitions, table, depth) is ({ } sInst, { } sKlass, var slotFailWhenTrue, true)
                && SameInstance(sInst, instance)
                && Same(sKlass, klass, definitions)
                && cfg.Blocks.TryGetValue(depthFailId, out var failBlock)
                && failBlock.ExceptionSuccessors.IsDefaultOrEmpty
                && failBlock.Statements is [.., SemanticStatement.Assign { Target: SemanticExpression.Local failOut, Value: var failVal }, SemanticStatement.Branch failExit]
                && failBlock.Statements[..^2].All(s => s is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var pid }, Value: var v }
                    && pid != outLoc.Id && SideEffectFree(v))
                && failOut.Id == outLoc.Id
                && cfg.SkipEmptyEdges(passExit.TargetBlock) == cfg.SkipEmptyEdges(failExit.TargetBlock))
            {
                var (vMatch, vMismatch) = slotFailWhenTrue ? (whenFalse, whenTrue) : (whenTrue, whenFalse);
                var derefMismatch = SemanticDefinitions.Deref(vMismatch, definitions);
                var derefFail = SemanticDefinitions.Deref(failVal, definitions);
                if ((SemanticDefinitions.StructurallyEqual(vMismatch, failVal) || SemanticDefinitions.StructurallyEqual(derefMismatch, derefFail))
                    && SideEffectFree(vMismatch)
                    && MakeIsExpression(instance, klass, selectIntr.Evidence) is { } isExpr)
                {
                    var newSelect = selectIntr with { Arguments = [isExpr, vMatch, vMismatch] };
                    rewritten[block.Id] = block with
                    {
                        Statements = [.. block.Statements[..^1], new SemanticStatement.Branch(depthPassId, depthBranch.Evidence)]
                    };
                    rewritten[depthPassId] = passBlock with
                    {
                        Statements = [.. passBlock.Statements[..^2], selectAssign with { Value = newSelect }, passExit]
                    };
                    folded++;
                    continue;
                }
            }

            // Case B: short-circuit `if (depth >= targetDepth && slot == target) goto TrueArm else FalseArm`.
            if (passBlock.Statements is [.., SemanticStatement.ConditionalBranch slotBranch]
                && passBlock.Statements[..^1].All(s => s is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var v } && SideEffectFree(v))
                && Failure(slotBranch.Condition, definitions, table, depth) is ({ } bInst, { } bKlass, var bSlotFailWhenTrue, true)
                && SameInstance(bInst, instance)
                && Same(bKlass, klass, definitions))
            {
                var slotFailId = bSlotFailWhenTrue ? slotBranch.TrueBlock : slotBranch.FalseBlock;
                var slotPassId = bSlotFailWhenTrue ? slotBranch.FalseBlock : slotBranch.TrueBlock;
                if (cfg.SkipEmptyEdges(slotFailId) == cfg.SkipEmptyEdges(depthFailId)
                    && MakeIsExpression(instance, klass, slotBranch.Evidence) is { } isBranchExpr)
                {
                    rewritten[block.Id] = block with
                    {
                        Statements = [.. block.Statements[..^1], new SemanticStatement.Branch(depthPassId, depthBranch.Evidence)]
                    };
                    rewritten[depthPassId] = passBlock with
                    {
                        Statements = [.. passBlock.Statements[..^1], new SemanticStatement.ConditionalBranch(isBranchExpr, slotPassId, slotFailId, slotBranch.Evidence)]
                    };
                    folded++;
                }
            }
        }

        if (folded == 0)
        {
            return (method, 0);
        }

        var guarded = SemanticDefUse.Guard(method, SemanticReachability.KeepReachable(method, rewritten), nameof(FoldInlineIsTests));
        return ReferenceEquals(guarded, method) ? (method, 0) : (guarded, folded);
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
        IStaticFieldLookup layout)
    {
        var token = Unwrap(klass, definitions) is SemanticExpression.RuntimeIntrinsic named
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(named.Name, out _, out _)
                ? named
                : RgctxSolver.TypeSlot(klass, method, definitions, layout);
        return token is { Type: TypeConstraint.ManagedReference }
            ? BoxingFacts.MetadataIdentity(token)
            : null;
    }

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
                        case SemanticExpression.Lambda lambda:
                            escapedLocals.UnionWith(SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Select(local => local.Id));
                            if (lambda.Graph is { } graph)
                            {
                                escapedLocals.UnionWith(graph.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id));
                            }

                            break;
                        case SemanticExpression.Unary { Operator: var op, Operand: SemanticExpression.Local unaryLocal }
                            when op is "&" or "ref" or "out" || op.Contains("addr", StringComparison.OrdinalIgnoreCase):
                            escapedLocals.Add(unaryLocal.Id);
                            break;
                        case SemanticExpression.Unary { Operator: var op, Operand: SemanticExpression.Parameter unaryParam }
                            when op is "&" or "ref" or "out" || op.Contains("addr", StringComparison.OrdinalIgnoreCase):
                            mutatedParameters.Add(unaryParam.Index);
                            break;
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

                            for (var i = 0; i < call.Arguments.Length; i++)
                            {
                                var byRef = !call.ParameterTypes.IsDefaultOrEmpty && i < call.ParameterTypes.Length
                                    ? call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                                    : call.Arguments[i].Type is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In };
                                if (byRef)
                                {
                                    NoteByRefArg(call.Arguments[i], definingBlock.Id);
                                }
                            }

                            break;
                        case SemanticExpression.NewObject created:
                        {
                            for (var i = 0; i < created.Arguments.Length; i++)
                            {
                                var byRef = !created.ParameterTypes.IsDefaultOrEmpty && i < created.ParameterTypes.Length
                                    ? created.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                                    : created.Arguments[i].Type is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In };
                                if (byRef)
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

        var withCasts = ReplaceMethodBlocks(method, method.Blocks.Select(block => blocks[block.Id]));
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
            : ReplaceMethodBlocks(withCasts, result);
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
        if (compare.Operator is "<" or ">" or ">=" or "<=" or "<u" or ">u" or ">=u" or "<=u")
        {
            var op = compare.Operator switch
            {
                "<u" => "<",
                ">u" => ">",
                "<=u" => "<=",
                ">=u" => ">=",
                var direct => direct
            };
            var negated = op is ">=" or "<=";
            var (shallow, deep) = op is "<" or ">=" ? (left, right) : (right, left);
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

        // 密封类（CastclassSealed）：klass(x) 直接与已知类型字面量 T 比，不走继承表。
        foreach (var (entry, expected) in new[] { (left, right), (right, left) })
        {
            if (Instance(entry, definitions) is { } instance
                && Instance(expected, definitions) is null
                && IsTypeLiteral(expected, definitions))
            {
                return (instance, expected, (compare.Operator == "!=") != inverted, true);
            }
        }

        return default;

        static bool IsTypeLiteral(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> defs) =>
            Il2CppClassFacts.Peel(expr, defs) is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && (name.StartsWith("metadata.type:", StringComparison.Ordinal) || name.StartsWith("typeof:", StringComparison.Ordinal));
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
                FieldKey.TokenCompatibleEquals(a.Key, b.Key)
                && a.IsStatic == b.IsStatic
                && (a.Receiver is null ? b.Receiver is null : b.Receiver is not null && Same(a.Receiver, b.Receiver, definitions)),
            (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b) =>
                a.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                && string.Equals(a.Name, b.Name, StringComparison.Ordinal),
            // 失败一侧把对象又读了一遍交给 raise（`ldr x0, [x19, #32]`，x21 早已被挪作他用）：同一格。
            (SemanticExpression.ArrayElement a, SemanticExpression.ArrayElement b) =>
                Same(a.Array, b.Array, definitions)
                && SameIndex(a.Index, b.Index, definitions)
                && (a.Second is null ? b.Second is null : b.Second is not null && SameIndex(a.Second, b.Second, definitions))
                && (a.ExtraIndices.IsDefaultOrEmpty ? b.ExtraIndices.IsDefaultOrEmpty
                    : !b.ExtraIndices.IsDefaultOrEmpty
                        && a.ExtraIndices.Length == b.ExtraIndices.Length
                        && a.ExtraIndices.Zip(b.ExtraIndices, (l, r) => SameIndex(l, r, definitions)).All(eq => eq)),
            _ => false
        };
    }

    }

    private static class SharedGenericFieldSolver
    {
    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is not IStaticFieldLookup layout)
        {
            return (method, 0);
        }

        var pointerBytes = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
        var hasFieldTable = layout.ClassFieldsDisplacement is { } fieldsOffset
            && fieldsOffset >= 0
            && layout.FieldInfoSize is { } fieldSize
            && fieldSize > 0;
        var hasRgctxFieldOffset = ContainsRgctxFieldOffset(method);
        if (!hasFieldTable && !hasRgctxFieldOffset)
        {
            return (method, 0);
        }

        var context = Context(method, lookup, layout, pointerBytes);
        var addresses = new FieldAddresses(method, context);
        var pointers = addresses.ResolveAddressSeeds();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var position = 0; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                var use = (block.Id, position);
                if (statement is SemanticStatement.Assign assignment && pointers.TryGetValue(assignment, out var pointer))
                {
                    statements.Add(assignment with { Value = pointer });
                    changed = true;
                    folded++;
                    continue;
                }
                // 局部存的是地址。只有使用点才能判断读写的字段，不能提前把取址改成取值。
                if (addresses.IsAddressDefinition(use))
                {
                    statements.Add(statement);
                    continue;
                }

                if (IsAssert(statement, context))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (ZeroedField(block, position, context, addresses) is var (cleared, run))
                {
                    statements.Add(new SemanticStatement.Assign(
                        cleared,
                        new SemanticExpression.RuntimeIntrinsic("Default", [], cleared.Type, statement.Evidence),
                        statement.Evidence));
                    position += run - 1;
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryWriteCall(statement, use, context, out var written, out var data))
                {
                    statements.Add(new SemanticStatement.Assign(
                        written,
                        data,
                        statement.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryStoreToField(statement, context, addresses, use, out written, out data))
                {
                    // 写满一个结构体字段的零：那是整颗的 default（initobj），不是给它的首字段写 0。
                    statements.Add(new SemanticStatement.Assign(
                        written,
                        IsZero(data) && IsStructure(written.Type, context)
                            ? new SemanticExpression.RuntimeIntrinsic("Default", [], written.Type, statement.Evidence)
                            : data,
                        statement.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                if (IsUnusedGet(statement, context)
                    || IsUnusedSizeof(statement, context))
                {
                    folded++;
                    changed = true;
                    continue;
                }


                var statics = SemanticExpressionRewrite.Statement(statement, expression => TryStaticField(expression, context) ?? expression);
                if (!ReferenceEquals(statics, statement))
                {
                    statements.Add(statics);
                    folded++;
                    changed = true;
                    continue;
                }

                // 地址是否解引用由消费端决定。直接把地址表达式改成值会丢失 ref、偏移及读取宽度。
                var next = SemanticExpressionRewrite.StatementReads(
                    statement, expression => addresses.ResolveAccess(expression, use));

                changed |= !ReferenceEquals(next, statement);
                if (!ReferenceEquals(next, statement)
                    && ContainsFoldedField(next, statement))
                {
                    folded++;
                }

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

        if (rewritten.Count == 0 && !addresses.HasDefinitions)
        {
            return (method, 0);
        }

        var current = rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        current = DropDeadAddressAssigns(current, context, ref folded);
        var guarded = SemanticDefUse.Guard(method, current, "UnifiedSharedGenericFields");
        return ReferenceEquals(guarded, method) && !ReferenceEquals(current, method)
            ? (method, 0)
            : (guarded, folded);
    }

    private static FoldContext Context(SemanticMethod method, IInstanceFieldLookup lookup,
        IStaticFieldLookup layout, int pointerBytes)
    {
        var table = layout.ClassFieldsDisplacement is >= 0 && layout.FieldInfoSize is > 0;
        return new(method, lookup, layout, SemanticDefinitions.CollectSeeingThroughCopies(method),
            table ? layout.ClassFieldsDisplacement!.Value : -1, table ? layout.FieldInfoSize!.Value : 0, pointerBytes);
    }

    internal static Func<SemanticExpression, SemanticExpression.Field?> JoinedFieldAddress(
        SemanticMethod method, IInstanceFieldLookup fields, IStaticFieldLookup layout, int pointerBytes)
    {
        var context = Context(method, fields, layout, pointerBytes);
        return expression => expression is SemanticExpression.RuntimeIntrinsic
            {
                StructureReturn: null,
                FloatRegisters.IsDefaultOrEmpty: true
            } helper
            && (helper.Operation is RuntimeOperation.FieldData
                || (helper.Operation is null && helper.Name is "call.unknown" or "call.indirect"))
            && TryGetField(helper, context, out var field)
            && field.Receiver is SemanticExpression.Parameter { Index: -1 }
            && !helper.Arguments.Any(EvaluationEffects.AnyObservable)
            ? field : null;
    }

    private sealed class FieldAddresses
    {
        private readonly FoldContext _context;
        private readonly HashSet<int> _locals = [];
        private readonly HashSet<(int Block, int Index)> _definitions = [];
        private readonly HashSet<int> _escaped;
        private ReachingDefinitions? _reaching;

        public FieldAddresses(SemanticMethod method, FoldContext context)
        {
            _context = context;
            _escaped = context.Escaped;
            foreach (var block in method.Blocks)
            {
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                        && TryGetField(assign.Value, context, out _))
                    {
                        _locals.Add(target.Id);
                        _definitions.Add((block.Id, i));
                    }
                }
            }
        }

        public bool HasDefinitions => _definitions.Count != 0;

        public bool IsAddressDefinition((int Block, int Index) site) => _definitions.Contains(site);

        // 保留寄存器中的字节地址，访存宽度由实际读写指令决定。递推式、冲突定义和未覆盖路径
        // 交给统一指针类型求解器验证，不能把字段的首字节读当成整个泛型值。
        public Dictionary<SemanticStatement.Assign, SemanticExpression> ResolveAddressSeeds()
        {
            var seeds = new Dictionary<SemanticStatement.Assign, SemanticExpression>(ReferenceEqualityComparer.Instance);
            if (!HasDefinitions) return seeds;
            var consumers = new HashSet<int>();
            foreach (var block in _context.Method.Blocks)
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic
                    { KnownAddressParts: [SemanticExpression.Local destination, ..], AccessWidth: > 0 })
                    consumers.Add(destination.Id);
                foreach (var node in SemanticExpressionWalk.All(statement))
                    if (node is SemanticExpression.RuntimeIntrinsic
                        { Name: "load.unknown", Arguments: [SemanticExpression.Local source, ..], AccessWidth: > 0 })
                        consumers.Add(source.Id);
            }
            if (consumers.Count == 0) return seeds;
            foreach (var block in _context.Method.Blocks)
            for (var index = 0; index < block.Statements.Length; ++index)
            {
                if (block.Statements[index] is SemanticStatement.Assign
                    { Target: SemanticExpression.Local target, Value: SemanticExpression.Binary offset } assign
                    && consumers.Contains(target.Id) && !_locals.Contains(target.Id)
                    && target.Type is TypeConstraint.Integer targetType && targetType.Width == _context.PointerBytes * 8
                    && offset.Type is TypeConstraint.Integer arithmetic && arithmetic.Width == targetType.Width
                    && ByteAddress(offset, (block.Id, index)) is { } pointer)
                    seeds.Add(assign, pointer);
            }
            UnmanagedPointerTyping.ValidateAddressSeeds(_context.Method, _context.Fields, _context.PointerBytes, seeds);
            return seeds;
        }

        public bool TryResolve(SemanticExpression address, (int Block, int Index) use, out SemanticExpression.Field field)
        {
            if (address is not SemanticExpression.Local local)
            {
                return TryGetField(address, _context, out field);
            }

            field = null!;
            if (!_locals.Contains(local.Id) || _escaped.Contains(local.Id)
                || !(_reaching ??= new ReachingDefinitions(_context.Method)).TryResolveAll(local.Id, use, out var definitions)
                || !TryGetField(definitions[0], _context, out field)
                || field.Receiver is not (SemanticExpression.Local or SemanticExpression.Parameter))
            {
                return false;
            }

            for (var i = 1; i < definitions.Count; i++)
            {
                if (!TryGetField(definitions[i], _context, out var other)
                    || field.Key != other.Key || field.IsStatic != other.IsStatic
                    || other.Receiver is null || !StructuralEquality.Equal(field.Receiver, other.Receiver))
                {
                    return false;
                }

                field = field with { Evidence = field.Evidence.Union(other.Evidence) };
            }
            return true;
        }

        public SemanticExpression ResolveAccess(SemanticExpression expression, (int Block, int Index) use)
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2, MarksReference: false } load
                && (load.Arguments.Length == 1 || IsZero(load.Arguments[1]))
                && FgsProtocolLifter.IsPlain(load) && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
                && TryResolve(load.Arguments[0], use, out var value)
                && CoversField(load.AccessWidth, value, _context))
            {
                return value;
            }

            // 值类型实例方法的 this 本身就是存储地址。引用类型要先从槽里读出对象，不能代成同一种访问。
            if (expression is SemanticExpression.Call { Method: { } method } call)
            {
                if (call.Receiver is { } receiver && TryResolve(receiver, use, out var target)
                    && target.Type is TypeConstraint.ManagedValue { Type: { } owner }
                    && SameOwner(owner, method.DeclaringType))
                    call = call with { Receiver = target };

                var args = ResolveArguments(call.Arguments, call.ParameterTypes, use);
                return args == call.Arguments ? call : call with { Arguments = args };
            }
            if (expression is SemanticExpression.NewObject created)
            {
                var args = ResolveArguments(created.Arguments, created.ParameterTypes, use);
                return args == created.Arguments ? created : created with { Arguments = args };
            }

            // 只在块操作的地址实参上解析局部。填充值和字节数仍是普通值。
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Kind: SemanticIntrinsicKind.CallMemcpy or SemanticIntrinsicKind.CallMemmove or SemanticIntrinsicKind.CallMemset,
                    Arguments.Length: >= 3
                } memory)
            {
                return expression;
            }

            var arguments = memory.Arguments;
            var count = memory.Kind == SemanticIntrinsicKind.CallMemset ? 1 : 2;
            for (var i = 0; i < count; i++)
            {
                if (TryResolve(arguments[i], use, out var storage))
                {
                    arguments = arguments.SetItem(i, storage);
                }
            }
            return arguments == memory.Arguments ? memory : memory with { Arguments = arguments };
        }

        private static bool SameOwner(TypeKey owner, TypeKey instance) =>
            TypeKey.SameAssemblyOrCoreLib(owner.Assembly, instance.Assembly)
            && TypeKey.SameDefinition(owner, instance)
            && (!owner.IsConstructed || !instance.IsConstructed || owner.Arguments.SequenceEqual(instance.Arguments));

        private ImmutableArray<SemanticExpression> ResolveArguments(
            ImmutableArray<SemanticExpression> args, ImmutableArray<TypeConstraint> types, (int Block, int Index) use)
        {
            if (types.IsDefaultOrEmpty || types.Length != args.Length) return args;
            for (var i = 0; i < args.Length; ++i)
            {
                if (types[i] is TypeConstraint.ManagedByRef { Type: { } referent }
                    && TryStorage(args[i], use, out var storage)
                    && storage.Type is not TypeConstraint.Integer { Signedness: Signedness.Unknown }
                    && ManagedArrayType.KeyOf(storage.Type) is { } element
                    && element.IsConstructed == referent.IsConstructed && SameOwner(element, referent))
                {
                    args = args.SetItem(i, storage);
                    continue;
                }
                if (types[i] is not (TypeConstraint.NativePointer
                    or TypeConstraint.Integer { IsNativeInteger: true }
                    or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } }))
                    continue;
                if (ByteAddress(args[i], use) is { } pointer)
                    args = args.SetItem(i, pointer);
            }
            return args;
        }

        private bool TryStorage(SemanticExpression expression, (int Block, int Index) use, out SemanticExpression.Field field)
        {
            if (!TryResolve(expression, use, out field)
                || field.Receiver is not (SemanticExpression.Parameter or SemanticExpression.Local)) return false;
            var receiverType = field.Receiver.Type switch
            {
                TypeConstraint.ManagedReference reference => reference.Type,
                TypeConstraint.ManagedValue value => value.Type,
                TypeConstraint.ManagedByRef byRef => byRef.Type,
                _ => null
            };
            if (receiverType is null && FrameSlotFacts.TryDynamicSlot(_context.Frame, field.Receiver,
                    _context.Layout.ClassStackSlotSizeDisplacement ?? 0,
                    TargetAbiSpec.From(_context.Method.Abi).StackAlignmentBytes, out var token, out _))
                receiverType = ManagedArrayType.KeyOf(token.Type);
            return receiverType is { } instance && SameOwner(field.Key.DeclaringType, instance);
        }

        // 只在签名证明确实传指针时取字段地址。原表达式以字节为单位，不能在 T* 上再缩放一次。
        private SemanticExpression? ByteAddress(SemanticExpression expression, (int Block, int Index) use)
        {
            if (TryStorage(expression, use, out var field))
            {
                var core = SemanticLayoutHelper.CoreLibAssembly(_context.Method, _context.Fields);
                if (ManagedArrayType.KeyOf(field.Type) is not { } element) return null;
                var evidence = field.Evidence.Union(expression.Evidence);
                // AsPointer<T>(ref T) 的 T 始终由实际字段推断，接收者重新实例化后不能沿用声明中的类型形参。
                var storageType = new TypeConstraint.ManagedByRef(
                    SharedGenericUseFolding.IsTypeParameter(element) ? null : element, evidence);
                var asPointer = new SemanticExpression.Call(
                    new MethodKey(new TypeKey(core, "System.Runtime.CompilerServices", "Unsafe"), "AsPointer",
                        GenericArity: 1, GenericArguments: [element]),
                    "Unsafe.AsPointer", null, [field], CallDispatch.Direct,
                    new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence), evidence,
                    [storageType]);
                return new SemanticExpression.Unary("cast", asPointer, new TypeConstraint.NativePointer(
                    new TypeConstraint.Integer(8, Signedness.Unsigned, evidence), MemoryRegion.UnknownHeap, evidence), evidence);
            }
            if (expression is not SemanticExpression.Binary { Operator: "+" or "-" } offset) return null;
            var left = ByteAddress(offset.Left, use);
            var right = ByteAddress(offset.Right, use);
            if (left is not null && right is null && offset.Right.Type is TypeConstraint.Integer)
                return offset with { Left = left, Type = left.Type };
            if (right is not null && left is null && offset.Operator == "+" && offset.Left.Type is TypeConstraint.Integer)
                return offset with { Right = right, Type = right.Type };
            return null;
        }
    }

    private static bool TryStoreToField(
        SemanticStatement statement,
        FoldContext context,
        FieldAddresses addresses,
        (int Block, int Index) use,
        out SemanticExpression.Field field,
        out SemanticExpression data)
    {
        field = null!;
        data = default!;
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown" or "store.compound",
                Arguments: { Length: >= 2 } arguments
            })
        {
            return false;
        }

        var store = (SemanticStatement.StoreIntrinsic)statement;
        if (store.ValueCount <= 1
            && (arguments.Length == 2 || arguments.Length == 3 && IsZero(arguments[2]))
            && addresses.TryResolve(arguments[1], use, out field))
        {
            data = arguments[0];
            return CoversField(store.AccessWidth, field, context);
        }

        var pairCount = store.KnownAddressStart ?? (store.Name == "store.compound" ? FrameByteIntervals.ValueOperandCount(store) : store.ValueCount);
        if (store.Name == "store.compound"
            && pairCount == 2
            && (arguments.Length == 3 || arguments.Length == 4 && IsZero(arguments[3]))
            && addresses.TryResolve(arguments[2], use, out field)
            && field.Type is TypeConstraint.ManagedValue { Type: var pairVt }
            && context.Fields.UnboxedInstanceSize(pairVt, context.Method.Method.DeclaringType) is > 8 and <= 16 and var pairFieldSize
            && (store.AccessWidth == 0 || store.AccessWidth == context.PointerBytes * 2 || store.AccessWidth == pairFieldSize))
        {
            var lo = SemanticDefinitions.Deref(arguments[0], context.Definitions);
            var hi = SemanticDefinitions.Deref(arguments[1], context.Definitions);
            if (RegisterLanes.TryLoadLane(lo, out var loAgg, out var loLane) && loLane == 0
                && RegisterLanes.TryLoadLane(hi, out var hiAgg, out var hiLane) && hiLane == 1
                && SemanticDefinitions.StructurallyEqual(loAgg, hiAgg)
                && loAgg.Type is TypeConstraint.ManagedValue { Type: var aggVt }
                && TypeKey.SameDefinition(aggVt, pairVt))
            {
                data = loAgg;
                return true;
            }

            var blank = new SemanticExpression.RuntimeIntrinsic("Default", [], field.Type, store.Evidence);
            var withLow = RegisterLanes.InsertLane(blank, 0, arguments[0], store.Evidence);
            data = RegisterLanes.InsertLane(withLow, 1, arguments[1], store.Evidence);
            return true;
        }

        return false;
    }

    /// <summary>结构体（不是基元、不是枚举）的值类型。</summary>
    private static bool IsStructure(TypeConstraint type, FoldContext context) =>
        type is TypeConstraint.ManagedValue { Type: { } key } managed
        && !IndirectResultAbi.IsPrimitive(managed)
        && context.Fields.FindInstanceFieldByName(key, "value__", context.Method.Method.DeclaringType) is null;

    // 窄访问只覆盖字段的一部分，宽访问还会越过它。两者都不能替换成单字段读写。
    private static bool CoversField(int width, SemanticExpression.Field field, FoldContext context) =>
        width == 0
        || RuntimeStructureQueries.ValueByteSize(field.Type, context.Fields, context.Method.Method.DeclaringType, context.PointerBytes) == width;

    /// <summary>
    /// 从 <paramref name="start"/> 起相邻的几次零值写都经同一个值类型字段的地址、合起来正好盖住它的全部字节：这就是 <c>字段 = default</c>
    /// （源码的 <c>cancellationTokenRegistration = default;</c>，clang 把那次 initobj 摊成了 <c>stp xzr, xzr, [p, #8]; str xzr, [p]</c>）。
    /// 给出字段和这几句的句数；盖不满就不认，留给按字节切叶子的那几趟。
    /// </summary>
    private static (SemanticExpression.Field Field, int Count)? ZeroedField(
        SemanticBlock block,
        int start,
        FoldContext context,
        FieldAddresses addresses)
    {
        var statements = block.Statements;
        SemanticExpression.Field? field = null;
        long size = 0;
        var covered = new List<(long Start, long End)>();
        for (var index = start; index < statements.Length; index++)
        {
            if (ZeroSpan(statements[index], (block.Id, index), addresses) is not var (target, from, to)
                || field is not null && !StructuralEquality.Equal(target, field))
            {
                break;
            }

            if (field is null)
            {
                if (target.Type is not TypeConstraint.ManagedValue { Type: { } key }
                    || context.Fields.UnboxedInstanceSize(key, context.Method.Method.DeclaringType) is not ({ } known and > 0))
                {
                    return null;
                }

                field = target;
                size = known;
            }

            if (to > size)
            {
                return null;
            }
            covered.Add((from, to));
            if (Covers(covered, size))
            {
                // 一次成对存储也能覆盖整个结构体，单值赋值才归 TryStoreToField。
                return index == start && statements[index] is SemanticStatement.StoreIntrinsic { ValueCount: <= 1 }
                    ? null
                    : (field, index - start + 1);
            }
        }

        return null;
    }

    private static bool Covers(List<(long Start, long End)> spans, long size)
    {
        var reached = 0L;
        foreach (var (from, to) in spans.OrderBy(span => span.Start))
        {
            if (from > reached)
            {
                return false;
            }

            reached = Math.Max(reached, to);
        }

        return reached == size;
    }

    /// <summary>一次零值写（store.unknown / store.compound，所有值都是 0、写宽已知）经字段地址写到的字段与字节区间。</summary>
    private static (SemanticExpression.Field Field, long Start, long End)? ZeroSpan(
        SemanticStatement statement,
        (int Block, int Index) use,
        FieldAddresses addresses)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", AccessWidth: > 0 and var width, Arguments.Length: >= 2 } store)
        {
            return null;
        }

        var arguments = store.Arguments;
        var count = store.KnownAddressStart
            ?? (arguments.Length >= 3 && SemanticConstants.TryInt64(arguments[^1], out _) ? arguments.Length - 2 : arguments.Length - 1);
        var offset = 0L;
        if (arguments.Length != count + 1
            && (arguments.Length != count + 2 || !SemanticConstants.TryInt64(arguments[^1], out offset)))
        {
            return null;
        }

        return count > 0
            && arguments[..count].All(IsZero)
            && addresses.TryResolve(arguments[count], use, out var field)
            && offset >= 0 && offset <= long.MaxValue - width
                ? (field, offset, offset + width)
                : null;
    }

    private static bool TryWriteCall(
        SemanticStatement statement,
        (int Block, int Index) use,
        FoldContext context,
        out SemanticExpression.Field field,
        out SemanticExpression data)
    {
        field = null!;
        data = default!;
        var call = statement switch
        {
            SemanticStatement.Expression e => e.Value,
            SemanticStatement.Assign { Target: SemanticExpression.Local } a => a.Value,
            _ => null
        };
        if (call is null || !TryFieldArguments(call, context, out var args, out var fpValueCount)) return false;

        // 静态写的首参为 FieldInfo，实例写的首参为对象。
        if (fpValueCount == 0 && args is [var handle, var source, var size] && TryFieldIndex(handle, context, out var slot, out var owner))
        {
            if (context.Fields.FindClassStaticFieldByIndex(owner, slot, context.Method.Method.DeclaringType)
                is not { } binding || statement is SemanticStatement.Assign && !context.DeadStores.Contains(use)) return false;
            field = new SemanticExpression.Field(binding.Key, null, true, binding.Type, call.Evidence);
            return TryCopiedValue(source, size, field, context, out data);
        }

        if (args.Length < 3 || !TryFieldIndex(args[1], context, out var index, out owner)
            || !TryBind(context, args[0], owner, index, call.Evidence, out field)
            || statement is SemanticStatement.Assign && !context.DeadStores.Contains(use)) return false;
        var start = 2;
        if (start < args.Length - fpValueCount && TryRgctxFieldOffset(args[start], context, out var rgctx))
        {
            if (rgctx != field.Key) return false;
            ++start;
        }
        if (args.Length - start is not (1 or 2)) return false;
        if (fpValueCount > 0 && fpValueCount != args.Length - start) return false;
        data = args[start];
        if (args.Length == start + 1)
        {
            if (fpValueCount == 1 && !AcceptsSingleFpRegisterField(field.Type, context)) return false;
            return true;
        }

        var last = args[start + 1];
        if (fpValueCount == 2)
        {
            if (field.Type is not TypeConstraint.ManagedValue { Type: var hfaKey }
                || context.Fields.UnboxedInstanceSize(hfaKey, context.Method.Method.DeclaringType) is not (8 or 16))
                return false;
            var hfaBlank = new SemanticExpression.RuntimeIntrinsic("Default", [], field.Type, call.Evidence);
            var hfaLow = RegisterLanes.InsertLane(hfaBlank, 0, data, call.Evidence);
            data = RegisterLanes.InsertLane(hfaLow, 1, last, call.Evidence);
            return true;
        }

        if (field.Type is not TypeConstraint.ManagedValue { Type: var valueKey }
            || context.Fields.UnboxedInstanceSize(valueKey, context.Method.Method.DeclaringType) is not (> 8 and <= 16)
            || IsComputedSizeExpression(last, context)
            || IsStackOrAddressPointer(data, context.Definitions)
            || data.Type is TypeConstraint.NativePointer or TypeConstraint.ManagedByRef)
            return TryCopiedValue(data, last, field, context, out data);

        // AAPCS64 的双寄存器按值传参。此分支的第二个字不能被吞成隐藏长度。
        if (data.Type is TypeConstraint.ManagedValue { Type: var dataKey })
            return dataKey == valueKey && IsSecondWordOf(last, data, context.Definitions);
        var blank = new SemanticExpression.RuntimeIntrinsic("Default", [], field.Type, call.Evidence);
        var withLow = RegisterLanes.InsertLane(blank, 0, data, call.Evidence);
        data = RegisterLanes.InsertLane(withLow, 1, last, call.Evidence);
        return true;
    }

    private static bool IsAssert(SemanticStatement statement, FoldContext context) =>
        statement is SemanticStatement.Expression e && TryFieldArguments(e.Value, context, out var args)
        && args is [var handle, var size] && TryFieldIndex(handle, context, out var index, out var owner)
        && context.Fields.FindClassStaticFieldByIndex(owner, index, context.Method.Method.DeclaringType) is null
        && context.Fields.FindClassFieldByIndex(owner, index, context.Method.Method.DeclaringType) is { } field
        && TryLength(size, field.Type, context, out _, out _);

    private static bool IsUnusedGet(SemanticStatement statement, FoldContext context) =>
        statement is SemanticStatement.Expression { Value: { } value }
        && CanDiscardGet(value, context);

    private static bool CanDiscardGet(SemanticExpression expression, FoldContext context) =>
        TryGetField(expression, context, out var field)
        && field.Receiver is not null
        && ConditionEvaluation.CanDiscard(field.Receiver);

    /// <summary>
    /// 共享泛型的静态字段：<c>field-&gt;parent-&gt;static_fields + field-&gt;offset</c>（<c>il2cpp_codegen_get_static_field_data_pointer</c> 并进来之后的样子；FieldInfo 的布局 2021.2+ 不变）。
    /// 完全共享的值用指针代表，这个地址就是那颗值。
    /// </summary>
    private static SemanticExpression.Field? TryStaticField(SemanticExpression expression, FoldContext context) =>
        TryFieldAddress(expression, context, statics: true, out var field) ? field : null;


    private const long DefaultFieldInfoParent = 16;
    private const long DefaultFieldInfoOffset = 24;

    private static bool ContainsRgctxFieldOffset(SemanticMethod method) =>
        method.Blocks.SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(IsRgctxFieldOffset);

    private static bool IsRgctxFieldOffset(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: var name, UsageField: not null }
        && name.StartsWith("metadata.field_offset:", StringComparison.Ordinal);

    private static bool TryRgctxFieldOffset(
        SemanticExpression expression,
        FoldContext context,
        out FieldKey field)
    {
        if (SemanticDefinitions.Deref(expression, context.Definitions) is SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                UsageField: { } key
            } offset && BoxingFacts.HasPureSlotOperands(offset, expectedBytes: 4, allowRegisterPage: true)
            && name.StartsWith("metadata.field_offset:", StringComparison.Ordinal))
        {
            field = key;
            return true;
        }

        field = default!;
        return false;
    }

    private static bool TryBindRgctxField(
        FoldContext context,
        SemanticExpression instance,
        FieldKey rgctxField,
        EvidenceSet evidence,
        out SemanticExpression.Field field)
    {
        var binding = context.Fields.FindInstanceFieldByName(
            rgctxField.DeclaringType,
            rgctxField.Name,
            context.Method.Method.DeclaringType);
        var key = binding?.Key ?? rgctxField;
        var type = binding?.Type ?? new TypeConstraint.Unknown(evidence);
        field = new SemanticExpression.Field(key, instance, false, type, evidence);
        return true;
    }

    /// <summary><c>load(基址, 位移)</c> 的基址（顺着单定义局部）。</summary>
    private static SemanticExpression? LoadAt(SemanticExpression expression, long displacement, FoldContext context) =>
        SemanticDefinitions.Deref(expression, context.Definitions) is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments: [var basis, var at]
        } load && IsMetadataRead(load, displacement == context.FieldInfoOffset ? 4 : context.PointerBytes)
        && SemanticConstants.TryInt64(at, out var known)
        && known == displacement
            ? basis
            : null;

    private static bool TryGetField(
        SemanticExpression expression,
        FoldContext context,
        out SemanticExpression.Field field)
    {
        field = null!;
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        if (TryFieldArguments(current, context, out var args))
        {
            if (args is [var instance, var handle])
            {
                return TryFieldIndex(handle, context, out var index, out var owner)
                    ? TryBind(context, instance, owner, index, expression.Evidence, out field)
                    : TryRgctxFieldOffset(handle, context, out var offset)
                        && TryBindRgctxField(context, instance, offset, expression.Evidence, out field);
            }

            if (args is [var staticHandle]
                && current is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.FieldData }
                && TryFieldIndex(staticHandle, context, out var staticIndex, out var staticOwner)
                && context.Fields.FindClassStaticFieldByIndex(staticOwner, staticIndex, context.Method.Method.DeclaringType) is { } staticBinding)
            {
                field = new SemanticExpression.Field(staticBinding.Key, null, true, staticBinding.Type, expression.Evidence);
                return true;
            }
        }
        return TryFieldAddress(current, context, statics: false, out field);
    }

    // 地址只有两个非恒定项：存储基址与字段偏移。位移可分布在两项及整个和式上。
    private static bool TryFieldAddress(SemanticExpression expression, FoldContext context, bool statics,
        out SemanticExpression.Field field)
    {
        field = null!;
        if (statics && context.Layout.StaticFieldsDisplacement is null
            || !TryAddressOp(expression, context, out _, out _, out _)
            || !TryTranslate(expression, context, out var sum, out var delta)
            || !TryAddressOp(sum, context, out var x, out var y, out var subtract) || subtract
            || !TryTranslate(x, context, out var left, out var a)
            || !TryTranslate(y, context, out var right, out var b)
            || TryAddressOp(left, context, out _, out _, out _) || TryAddressOp(right, context, out _, out _, out _)
            || !AddChecked(ref a, b) || !AddChecked(ref delta, a)) return false;

        var first = TryOffset(left, context, out var handle, out var rgctx);
        var second = TryOffset(right, context, out var other, out var otherRgctx);
        if (first == second) return false;
        var storage = first ? right : left;
        if (!first) (handle, rgctx) = (other, otherRgctx);
        var owner = rgctx?.DeclaringType ?? default;
        var index = -1;
        if (handle is not null && !TryFieldIndex(handle, context, out index, out owner)) return false;

        if (statics)
        {
            if (delta != 0 || handle is null || context.Layout.StaticFieldsDisplacement is not { } displacement
                || LoadAt(storage, displacement, context) is not { } parent
                || LoadAt(parent, context.FieldInfoParent, context) is not { } pointer
                || !TryFieldIndex(pointer, context, out var again, out var host)
                || index != again || !SameKey(owner, host)
                || context.Fields.FindClassStaticFieldByIndex(owner, index, context.Method.Method.DeclaringType) is not { } binding)
                return false;
            field = new(binding.Key, null, true, binding.Type, expression.Evidence);
            return true;
        }

        // 即便 static_fields 读取本身宽度错误或带副作用，也不能把静态存储改绑到实例上。
        if (context.Layout.StaticFieldsDisplacement is { } staticsOffset
            && SemanticDefinitions.Deref(storage, context.Definitions) is SemanticExpression.RuntimeIntrinsic
               { Name: "load.unknown" or "load.compound", Arguments: [_, var at, ..] }
            && SemanticConstants.TryInt64(at, out var seen) && seen == staticsOffset) return false;
        if (delta != 0 && (context.Layout.ObjectHeaderSize is not > 0 || delta != -context.Layout.ObjectHeaderSize
            || context.Fields.IsValueType(owner, context.Method.Method.DeclaringType) != true)) return false;
        var receiver = storage.Type switch
        {
            TypeConstraint.ManagedReference r => r.Type,
            TypeConstraint.ManagedValue v => v.Type,
            TypeConstraint.ManagedByRef bRef => bRef.Type,
            _ => null
        };
        if (receiver is { } actual && BoxingFacts.Reconcile(actual, owner) is null
            && context.Fields.IsAssignableTo(actual, owner, context.Method.Method.DeclaringType) == false) return false;
        return rgctx is { } key
            ? TryBindRgctxField(context, storage, key, expression.Evidence, out field)
            : TryBind(context, storage, owner, index, expression.Evidence, out field);
    }

    private static bool TryOffset(SemanticExpression value, FoldContext context,
        out SemanticExpression? handle, out FieldKey? rgctx)
    {
        handle = LoadAt(value, context.FieldInfoOffset, context);
        rgctx = TryRgctxFieldOffset(value, context, out var key) ? key : null;
        return handle is not null || rgctx is not null;
    }

    private static bool AcceptsSingleFpRegisterField(TypeConstraint fieldType, FoldContext context) =>
        fieldType is TypeConstraint.Float
        || fieldType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" or "Double" } }
        || fieldType is TypeConstraint.ManagedValue { Type: var vt }
            && context.Fields.ValueTypeInstanceFields(vt, context.Method.Method.DeclaringType) is [{ } single]
            && single.Offset == 0
            && (single.Type is TypeConstraint.Float
                || single.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" or "Double" } });

    private static bool IsSequentialFpArgumentRegister(string reg, int fpIndex) =>
        reg == $"v{fpIndex}" || reg == $"s{fpIndex}" || reg == $"d{fpIndex}" || reg == $"q{fpIndex}";

    private static bool TryFieldArguments(SemanticExpression expression, FoldContext context,
        out ImmutableArray<SemanticExpression> args)
        => TryFieldArguments(expression, context, out args, out var fpCount) && fpCount == 0;

    // 降层时未定义的寄存器可能被去掉。绝不能按剩下的实参数量猜测原调用的 ABI。
    // AAPCS64 下 write_instance_field_data<float/double/HFA> 的对象与 FieldInfo* 走 x0/x1（及可选 x2 RGCTX 偏移），值走 v0/s0/d0（及 v1）。
    private static bool TryFieldArguments(SemanticExpression expression, FoldContext context,
        out ImmutableArray<SemanticExpression> args, out int fpValueCount)
    {
        args = default;
        fpValueCount = 0;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Arguments.Length: >= 1 and <= 6,
                MarksReference: false, AccessWidth: 0
            } call
            || !(call.Operation == RuntimeOperation.FieldData
                || (call.Operation is null && call.Name is "call.unknown" or "call.indirect" && call.Arguments.Length >= 2)))
            return false;
        var sanitized = call with { Operation = null, DirectCallSite = null, FloatRegisters = default };
        if (!FgsProtocolLifter.IsPlain(sanitized))
            return false;
        var rawArgs = call.Arguments;
        var registers = call.ArgumentRegisters;
        var gprCount = rawArgs.Length;
        var inlineFpCount = 0;
        if (!registers.IsDefaultOrEmpty)
        {
            if (registers.Length != rawArgs.Length) return false;
            gprCount = 0;
            while (gprCount < registers.Length && registers[gprCount] == $"x{gprCount}")
                gprCount++;
            if (gprCount < 2) return false;
            inlineFpCount = registers.Length - gprCount;
            if (inlineFpCount > 2) return false;
            for (var f = 0; f < inlineFpCount; ++f)
                if (!IsSequentialFpArgumentRegister(registers[gprCount + f], f)) return false;
        }

        var gprArgs = rawArgs[..gprCount];
        for (var i = 0; i < gprArgs.Length; ++i)
        {
            var operand = SemanticDefinitions.Deref(gprArgs[i], context.Definitions);
            if (operand is SemanticExpression.Unknown unknown && !FramePointerAddressFolding.IsFrameAddress(unknown))
                return false;
            if (!MethodInfoCallFolding.IsCompilerHiddenMethodInfo(operand)) continue;
            if (i != gprArgs.Length - 1 || !IsOwnMethodInfo(operand)) return false;
            gprArgs = gprArgs[..^1];
        }

        if (inlineFpCount > 0)
        {
            var fpSlice = rawArgs[gprCount..];
            foreach (var fpArg in fpSlice)
            {
                if (SemanticDefinitions.Deref(fpArg, context.Definitions) is SemanticExpression.Unknown)
                    return false;
            }
            if (!call.FloatRegisters.IsDefaultOrEmpty && call.FloatRegisters.Length != inlineFpCount)
                return false;
            fpValueCount = inlineFpCount;
            args = gprArgs.AddRange(fpSlice);
            return true;
        }

        if (!call.FloatRegisters.IsDefaultOrEmpty)
        {
            if (call.FloatRegisters.Length > 2) return false;
            foreach (var fpRegVal in call.FloatRegisters)
            {
                if (SemanticDefinitions.Deref(fpRegVal, context.Definitions) is SemanticExpression.Unknown)
                    return false;
            }
            fpValueCount = call.FloatRegisters.Length;
            args = gprArgs.AddRange(call.FloatRegisters);
            return true;
        }

        args = gprArgs;
        return true;
    }

    // 源地址的定义可以复用，地址里的值必须在本次拷贝处读。别名上的中途写入由栈槽求解器处理。
    private static bool TryCopiedValue(
        SemanticExpression source, SemanticExpression size, SemanticExpression.Field field, FoldContext context,
        out SemanticExpression value)
    {
        value = source;
        if (ManagedArrayType.KeyOf(field.Type) is not { } key) return false;
        var definitions = context.Frame.Definitions;
        var origin = SemanticDefinitions.Deref(source, definitions);
        var sameValue = TypeConstraintShape.Same(source.Type, field.Type)
            && source is SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Field
            && origin is not (SemanticExpression.Unknown or SemanticExpression.AddressOf or SemanticExpression.Binary);
        if (!TryLength(size, field.Type, context, out var width, out var copied))
        {
            // 早期 IR 对已还原的定型参数保留了声明类的未定型 klass 读取。
            // 仅接受元数据一致的声明类，不能用无类型标注覆盖显式的异类令牌。
            return sameValue && source is SemanticExpression.Parameter
                && field.Type is TypeConstraint.Integer or TypeConstraint.Float
                && SemanticDefinitions.Deref(size, definitions) is SemanticExpression.RuntimeIntrinsic
                   { Name: "load.unknown", Arguments: [SemanticExpression.RuntimeIntrinsic { Type: TypeConstraint.Unknown } klass, _] } load
                && BoxingFacts.TypeOf(klass) is { } declaring
                && BoxingFacts.Reconcile(field.Key.DeclaringType, declaring) is not null
                && IsCodegenSizeof(load, context);
        }

        var offset = context.Layout.ClassStackSlotSizeDisplacement ?? 0;
        var current = source;
        while (current is SemanticExpression.Local local)
        {
            if (context.Escaped.Contains(local.Id)
                || !definitions.TryGetValue(local.Id, out var next)
                || !CompatiblePointer(local.Type, key)) return false;
            current = next;
        }
        if (FrameSlotFacts.IsDynamicStackAllocation(source, definitions))
        {
            if (copied is null || !FrameSlotFacts.TryDynamicSlot(context.Frame, source, offset,
                TargetAbiSpec.From(context.Method.Abi).StackAlignmentBytes, out var allocated, out _)
                || !FrameSlotFacts.SameToken(copied, allocated)) return false;
        }
        else if (source is SemanticExpression.Local && origin is SemanticExpression.RuntimeIntrinsic producer
            && RuntimeOperandFacts.TryBufferedUnbox(producer, out _, out var type, out _))
        {
            if (copied is null || FgsProtocolLifter.TryTypeToken(type, definitions) is not { } produced
                || !FrameSlotFacts.SameToken(copied, produced)) return false;
        }
        else if (origin is SemanticExpression.AddressOf or SemanticExpression.Unary { Operator: "&" or "addr" or "address_of" or "byref" })
        {
            var target = origin is SemanticExpression.AddressOf address
                ? address.Target : ((SemanticExpression.Unary)origin).Operand;
            if (!CompatiblePointer(origin.Type, key) || !TypeConstraintShape.Same(target.Type, field.Type)) return false;
        }
        else if (context.Frame.Form(source).IsFrame)
        {
            if (width <= 0) return false;
        }
        else if (origin is SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef or TypeConstraint.NativePointer })
        {
            if (!CompatiblePointer(origin.Type, key) || origin.Type is TypeConstraint.ManagedByRef { Type: null }
                or TypeConstraint.NativePointer { Pointee: null }) return false;
        }
        else return sameValue && !context.Frame.MayReferToFrame(source);

        value = new SemanticExpression.RuntimeIntrinsic("load.unknown", [source], field.Type, field.Evidence)
            { AccessWidth = width };
        return true;
    }

    private static bool CompatiblePointer(TypeConstraint type, TypeKey key) => type switch
    {
        TypeConstraint.NativePointer { Pointee: { } pointed } => ManagedArrayType.KeyOf(pointed) is { } element && SameKey(element, key),
        TypeConstraint.ManagedByRef { Type: { } target } => SameKey(target, key),
        _ => true
    };

    private static bool SameKey(TypeKey left, TypeKey right) =>
        left == right || left.IsConstructed == right.IsConstructed && BoxingFacts.Reconcile(left, right) is not null;

    private static bool TryLength(SemanticExpression size, TypeConstraint field, FoldContext context,
        out int width, out SemanticExpression.RuntimeIntrinsic? token)
    {
        width = 0;
        token = null;
        if (ManagedArrayType.KeyOf(field) is not { } key) return false;
        var definitions = context.Frame.Definitions;
        var actual = SemanticDefinitions.Deref(size, definitions);
        if (actual is SemanticExpression.Constant && SemanticConstants.TryInt64(actual, out var bytes))
        {
            if (bytes is <= 0 or > int.MaxValue || FactDbSemanticAdapters.IsBareTypeParameter(key)
                || FullySharedGenericAbi.IsFullySharedGenericType(key)
                || RuntimeStructureQueries.ValueByteSize(field, context.Fields, context.Method.Method.DeclaringType,
                    context.PointerBytes) != bytes) return false;
            width = (int)bytes;
            return true;
        }

        token = FgsProtocolLifter.SizeToken(size, definitions, context.Layout.ClassStackSlotSizeDisplacement ?? 0);
        return token is not null && BoxingFacts.TypeOf(token) is { } copied && SameKey(copied, key);
    }

    private static bool IsStackOrAddressPointer(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is SemanticExpression.AddressOf
            or SemanticExpression.Unary { Operator: "&" or "addr" or "address_of" or "byref" })
        {
            return true;
        }

        var deref = SemanticDefinitions.Deref(expression, definitions);
        return deref is SemanticExpression.AddressOf
            or SemanticExpression.Unary { Operator: "&" or "addr" or "address_of" or "byref" }
            || FramePointerAddressFolding.TryFrameOffset(expression, definitions, out _)
            || FramePointerAddressFolding.IsFrameAddress(deref);
    }

    private static bool IsSecondWordOf(
        SemanticExpression secondWord,
        SemanticExpression whole,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var unwrapped = SemanticDefinitions.Deref(secondWord, definitions);
        var root = SemanticDefinitions.Deref(whole, definitions);
        if (RegisterLanes.TryLoadLane(unwrapped, out var aggregate, out var lane) && lane == 1)
        {
            return SemanticDefinitions.StructurallyEqual(SemanticDefinitions.Deref(aggregate, definitions), root);
        }

        if (unwrapped is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
        {
            return SemanticDefinitions.StructurallyEqual(SemanticDefinitions.Deref(receiver, definitions), root);
        }

        return false;
    }


    private static bool TryFieldIndex(
        SemanticExpression expression,
        FoldContext context,
        out int index,
        out TypeKey owner)
    {
        index = -1;
        owner = default!;
        if (context.FieldInfoSize <= 0 || context.FieldsOffset < 0)
        {
            return false;
        }

        if (!TryTranslate(expression, context, out var current, out var extra)
            || !TryFieldsBase(current, context, out owner))
        {
            return false;
        }

        if (extra < 0 || extra % context.FieldInfoSize != 0 || extra / context.FieldInfoSize > int.MaxValue)
        {
            return false;
        }

        index = (int)(extra / context.FieldInfoSize);
        return true;
    }

    private static bool IsMetadataRead(SemanticExpression.RuntimeIntrinsic load, long width) =>
        load.Arguments.Length is 1 or 2 && !load.MarksReference
        && (load.AccessWidth == 0 || load.AccessWidth == width)
        && FgsProtocolLifter.IsPlain(load) && !FrameByteIntervals.IsVolatileOrAcquireLoad(load);

    private static bool TryFieldsBase(
        SemanticExpression expression,
        FoldContext context,
        out TypeKey owner)
    {
        owner = default!;
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part",
                Arguments.Length: 1 or 2
            } load && IsMetadataRead(load, context.PointerBytes))
        {
            if (load.Arguments.Length >= 2
                && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
                && offset == context.FieldsOffset
                && TryOwner(load.Arguments[0], context, out owner))
            {
                return true;
            }

            if (load.Arguments.Length == 1
                && TryAddressedFields(load.Arguments[0], context, out owner))
            {
                return true;
            }

            if (load.Arguments.Length >= 2
                && IsZero(load.Arguments[1])
                && TryAddressedFields(load.Arguments[0], context, out owner))
            {
                return true;
            }
        }

        return TryAddressedFields(current, context, out owner);
    }

    private static bool TryAddressedFields(
        SemanticExpression expression,
        FoldContext context,
        out TypeKey owner)
    {
        owner = default!;
        return TryTranslate(expression, context, out var current, out var extra)
            && extra == context.FieldsOffset && TryOwner(current, context, out owner);
    }

    private static bool TryTranslate(SemanticExpression expression, FoldContext context,
        out SemanticExpression basis, out long extra)
    {
        basis = expression;
        extra = 0;
        HashSet<int>? visited = null;
        while (true)
        {
            if (basis is SemanticExpression.Local local && !(visited ??= []).Add(local.Id)) return false;
            var current = SemanticDefinitions.Deref(basis, context.Definitions);
            if (!TryAddressOp(current, context, out var left, out var right, out var subtract))
                return current is not SemanticExpression.RuntimeIntrinsic
                    { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" }
                    and not SemanticExpression.Binary { Operator: "+" or "-" };
            if (SemanticConstants.TryInt64(right, out var delta))
            {
                if (subtract && delta == long.MinValue || !AddChecked(ref extra, subtract ? -delta : delta)) return false;
                basis = left;
            }
            else if (!subtract && SemanticConstants.TryInt64(left, out delta))
            {
                if (!AddChecked(ref extra, delta)) return false;
                basis = right;
            }
            else
            {
                basis = current;
                return !subtract;
            }
        }
    }

    private static bool AddChecked(ref long sum, long delta)
    {
        if (delta > 0 && sum > long.MaxValue - delta || delta < 0 && sum < long.MinValue - delta) return false;
        sum += delta;
        return true;
    }

    private static bool TryAddressOp(SemanticExpression expression, FoldContext context,
        out SemanticExpression left, out SemanticExpression right, out bool subtract)
    {
        (left, right, subtract) = (null!, null!, false);
        if (expression.Type is TypeConstraint.Integer i && i.Width != context.PointerBytes * 8) return false;
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "+" or "-" } binary:
                (left, right, subtract) = (binary.Left, binary.Right, binary.Operator == "-");
                return true;
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub",
                    Arguments: [var x, var y], MarksReference: false, AccessWidth: 0
                } op when FgsProtocolLifter.IsPlain(op):
                (left, right, subtract) = (x, y, op.Name is "ptr.subtract" or "arm64.sub");
                return true;
            default:
                return false;
        }
    }

    private static bool TryOwner(
        SemanticExpression expression,
        FoldContext context,
        out TypeKey owner)
    {
        owner = default!;
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        var parentSteps = 0;
        // CollectSeeingThroughCopies 已移除循环定义。链长由实际元数据结构决定。
        while (true)
        {
            if (TryTypeUsage(current, out owner))
            {
                return StepToParents(ref owner, parentSteps, context);
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Operation: RuntimeOperation.Rgctx,
                    Arguments: [var lazyTable, var lazyIdx, ..]
                }
                && SemanticConstants.TryInt64(PeelSizeCasts(lazyIdx, context.Definitions), out var lazySlot)
                && lazySlot >= 0
                && lazySlot <= long.MaxValue / Math.Max(1, context.PointerBytes)
                && TryRgctxSlotOwner(
                    SemanticDefinitions.Deref(lazyTable, context.Definitions),
                    lazySlot * context.PointerBytes,
                    context,
                    out var lazyOwner))
            {
                owner = lazyOwner;
                return StepToParents(ref owner, parentSteps, context);
            }

            if (TryMetadataMethodOwner(current, context, out var calleeOwner))
            {
                owner = calleeOwner;
                return StepToParents(ref owner, parentSteps, context);
            }

            if (IsOwnMethodInfo(current))
            {
                owner = context.Method.Method.DeclaringType;
                return owner.Name is { Length: > 0 } && StepToParents(ref owner, parentSteps, context);
            }

            if (current is SemanticExpression.Parameter { Name: "this" or "this_" }
                || IsThisParameter(current, context.Method))
            {
                owner = context.Method.Method.DeclaringType;
                return owner.Name is { Length: > 0 } && StepToParents(ref owner, parentSteps, context);
            }

            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: 1 or 2
                } load || !IsMetadataRead(load, context.PointerBytes))
            {
                return false;
            }

            if (load.Arguments.Length < 2
                || IsZero(load.Arguments[1])
                || load.Name == "load.compound_part"
                    && SemanticConstants.TryInt64(load.Arguments[1], out var lane)
                    && lane is 0 or 1)
            {
                var inner = SemanticDefinitions.Deref(load.Arguments[0], context.Definitions);
                if (TryRgctxSlotOwner(inner, slotOffset: 0, context, out var rgctxOwner))
                {
                    owner = rgctxOwner;
                    return StepToParents(ref owner, parentSteps, context);
                }

                // 若 inner 明确是从 rgctx_data 读出的表指针，但 RGCTX 表不存在或槽位不是当前类：
                // 仅当 RGCTX 表未绑定（极简 mock）且槽位为 0 时才回退到方法所属类；若 RGCTX 表有条目却不是类型/不是当前类则绝不乱绑。
                if (IsRgctxTableLoad(inner, context, out var isClassTable, out var tableBase))
                {
                    if (HasBoundRgctxSlot(tableBase, isClassTable, slot: 0, context))
                    {
                        return false;
                    }

                    current = tableBase;
                    continue;
                }

                current = inner;
                continue;
            }

            if (!SemanticConstants.TryInt64(load.Arguments[1], out var offset))
            {
                return false;
            }

            // 支持任意非零槽位的 rgctx_data[k]->fields[i]（先查真实 RGCTX 表项）。
            if (TryRgctxSlotOwner(SemanticDefinitions.Deref(load.Arguments[0], context.Definitions), offset, context, out var indexedRgctxOwner))
            {
                owner = indexedRgctxOwner;
                return StepToParents(ref owner, parentSteps, context);
            }

            if (offset == context.Layout.MethodInfoKlassDisplacement)
            {
                current = SemanticDefinitions.Deref(load.Arguments[0], context.Definitions);
                continue;
            }

            if (context.Layout.ClassParentDisplacement is { } parentOff
                && parentOff > 0
                && offset == parentOff)
            {
                parentSteps++;
                current = SemanticDefinitions.Deref(load.Arguments[0], context.Definitions);
                continue;
            }

            return false;
        }
    }

    private static bool TryRgctxSlotOwner(
        SemanticExpression tableExpr,
        long slotOffset,
        FoldContext context,
        out TypeKey owner)
    {
        owner = default!;
        if (slotOffset < 0
            || !IsRgctxTableLoad(tableExpr, context, out var isClassTable, out var tableBase))
        {
            return false;
        }

        var pointer = context.PointerBytes > 0 ? context.PointerBytes : (context.Layout.PointerSize is { } ptr && ptr > 0 ? ptr : 8L);
        if (slotOffset % pointer != 0 || slotOffset / pointer > int.MaxValue)
        {
            return false;
        }

        var slot = (int)(slotOffset / pointer);
        MetadataUsageBinding? binding = null;
        if (isClassTable)
        {
            if (TryOwner(tableBase, context, out var hostType))
            {
                binding = context.Layout.FindClassRgctxSlot(hostType, slot);
            }
        }
        else if (IsOwnMethodInfo(tableBase))
        {
            binding = context.Layout.FindRgctxSlot(context.Method.Method, slot);
        }

        if (binding?.Type is { Name.Length: > 0 } resolved)
        {
            owner = resolved;
            return true;
        }

        return false;
    }

    private static bool HasBoundRgctxSlot(
        SemanticExpression tableBase,
        bool isClassTable,
        int slot,
        FoldContext context)
    {
        if (isClassTable)
        {
            return TryOwner(tableBase, context, out var hostType)
                && context.Layout.FindClassRgctxSlot(hostType, slot) is not null;
        }

        return IsOwnMethodInfo(tableBase)
            && context.Layout.FindRgctxSlot(context.Method.Method, slot) is not null;
    }

    private static bool StepToParents(ref TypeKey owner, int parentSteps, FoldContext context)
    {
        for (var i = 0; i < parentSteps; i++)
        {
            if (context.Fields.DirectBaseType(owner) is not { } baseType)
            {
                return false;
            }

            owner = baseType;
        }

        return owner.Name is { Length: > 0 };
    }

    private static bool IsRgctxTableLoad(
        SemanticExpression expression,
        FoldContext context,
        out bool isClassTable,
        out SemanticExpression tableBase)
    {
        isClassTable = false;
        tableBase = default!;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: { Length: 2 } args
            } load && IsMetadataRead(load, context.PointerBytes)
            && SemanticConstants.TryInt64(args[1], out var offset))
        {
            if (context.Layout.ClassRgctxDataDisplacement is { } cOff && offset == cOff)
            {
                isClassTable = true;
                tableBase = SemanticDefinitions.Deref(args[0], context.Definitions);
                return true;
            }

            if (context.Layout.MethodInfoRgctxDataDisplacement is { } mOff && offset == mOff)
            {
                isClassTable = false;
                tableBase = SemanticDefinitions.Deref(args[0], context.Definitions);
                return true;
            }
        }

        return false;
    }

    private static bool TryMetadataMethodOwner(SemanticExpression expression, FoldContext context, out TypeKey owner)
    {
        owner = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return false;
        }

        var validOperands = BoxingFacts.HasPureSlotOperands(intrinsic, expectedBytes: 8, allowRegisterPage: false)
            || (BoxingFacts.HasPureSlotOperands(intrinsic, expectedBytes: 8, allowRegisterPage: true)
                && intrinsic.Arguments is [var tableOperand, var slotDisp]
                && SemanticConstants.TryInt64(slotDisp, out _)
                && IsRgctxTableLoad(SemanticDefinitions.Deref(tableOperand, context.Definitions), context, out _, out _));
        if (!validOperands
            || !FactDbVirtualDispatchResolver.TryParseUsageName(intrinsic.Name, out var assembly, out var fullName, out _)
            || FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is not { } parsed)
        {
            return false;
        }

        if (intrinsic.UsageMethod is { } key)
        {
            if (BoxingFacts.Reconcile(key.DeclaringType, parsed) is not { } agreed) return false;
            parsed = agreed;
        }
        owner = parsed;
        return true;
    }

    private static bool IsComputedSizeExpression(SemanticExpression expression, FoldContext context)
    {
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        return !SemanticConstants.TryInt64(current, out _) && IsHiddenSize(expression, context);
    }

    private static bool TryTypeUsage(SemanticExpression expression, out TypeKey owner)
    {
        owner = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !BoxingFacts.HasPureSlotOperands(intrinsic, expectedBytes: 8, allowRegisterPage: true))
        {
            return false;
        }

        if (BoxingFacts.TypeOf(intrinsic) is { } parsed)
        {
            owner = parsed;
            return true;
        }

        const string typeofPrefix = "typeof:";
        if (!intrinsic.Name.StartsWith(typeofPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        if (FactDbVirtualDispatchResolver.TypeKeyFromFullName(
                "",
                intrinsic.Name[typeofPrefix.Length..]) is not { } fromTypeof)
        {
            return false;
        }

        owner = fromTypeof;
        return true;
    }

    private static bool IsOwnMethodInfo(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
            { Name: "runtime.methodinfo", Arguments.IsDefaultOrEmpty: true, MarksReference: false, AccessWidth: 0 } info
        && FgsProtocolLifter.IsPlain(info);

    private static bool IsThisParameter(SemanticExpression expression, SemanticMethod method) =>
        expression is SemanticExpression.Parameter parameter
        && !method.IsStatic
        && parameter.Index == -1;

    private static bool TryBind(
        FoldContext context,
        SemanticExpression instance,
        TypeKey owner,
        int index,
        EvidenceSet evidence,
        out SemanticExpression.Field field)
    {
        field = null!;
        if (owner.Name is not { Length: > 0 })
        {
            owner = context.Method.Method.DeclaringType;
        }

        if (context.Fields.FindClassFieldByIndex(
                owner,
                index,
                context.Method.Method.DeclaringType) is not { } binding)
        {
            return false;
        }

        field = new SemanticExpression.Field(
            binding.Key,
            instance,
            false,
            binding.Type,
            evidence.Union(instance.Evidence));
        return true;
    }

    private static bool IsUnusedSizeof(SemanticStatement statement, FoldContext context) =>
        statement is SemanticStatement.Expression { Value: { } value }
        && IsHiddenSize(value, context);

    /// <summary>
    /// <c>write_instance_field_data(obj, field, data, size)</c> 和
    /// <c>assert_field_size(field, sizeof(T))</c> 都会把
    /// <c>il2cpp_codegen_sizeof</c> 夹在 helper 实参里。源码没有这次按字节量。
    /// 2022+ 是 <c>klass-&gt;stack_slot_size</c>；2021 是
    /// <c>instance_size - sizeof(Il2CppObject)</c>。位移来自画像，量不到只认立即数。
    /// </summary>
    private static bool IsHiddenSize(SemanticExpression expression, FoldContext context)
    {
        var current = PeelSizeCasts(SemanticDefinitions.Deref(expression, context.Definitions), context.Definitions);
        if (IsSizeConstant(current) || IsCodegenSizeof(current, context))
        {
            return true;
        }

        return current is SemanticExpression.Binary { Operator: "&" } mask
            && (IsAlignmentMask(mask.Right)
                && IsSizePlusPadding(mask.Left, context)
                || IsAlignmentMask(mask.Left)
                && IsSizePlusPadding(mask.Right, context));
    }

    private static SemanticExpression PeelSizeCasts(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
             {
                 Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert",
                 Operand: var operand
             })
        {
            current = SemanticDefinitions.Deref(operand, definitions);
        }

        return current;
    }

    private static bool IsSizePlusPadding(SemanticExpression expression, FoldContext context)
    {
        var current = PeelSizeCasts(SemanticDefinitions.Deref(expression, context.Definitions), context.Definitions);
        if (IsHiddenSizeLeaf(current, context))
        {
            return true;
        }

        return current is SemanticExpression.Binary { Operator: "+" } add
            && (IsHiddenSizeLeaf(add.Left, context)
                && IsSizePadding(add.Right)
                || IsHiddenSizeLeaf(add.Right, context)
                && IsSizePadding(add.Left));
    }

    private static bool IsHiddenSizeLeaf(SemanticExpression expression, FoldContext context)
    {
        var current = PeelSizeCasts(SemanticDefinitions.Deref(expression, context.Definitions), context.Definitions);
        return IsSizeConstant(current) || IsCodegenSizeof(current, context);
    }

    private static bool IsSizePadding(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var pad) && pad is 7 or 15;

    private static bool IsAlignmentMask(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var mask)
        && mask != 0
        && (mask & 0xF) == 0;

    private static bool IsCodegenSizeof(SemanticExpression expression, FoldContext context)
    {
        var peeled = PeelSizeCasts(expression, context.Definitions);
        if (peeled is SemanticExpression.RuntimeIntrinsic { Name: "sizeof" })
        {
            return FgsProtocolLifter.SizeToken(peeled, context.Definitions,
                context.Layout.ClassStackSlotSizeDisplacement ?? 0) is not null;
        }

        if (peeled is SemanticExpression.Binary { Operator: "-" } subtract
            && context.Layout.ObjectHeaderSize is { } header
            && header > 0
            && SemanticConstants.TryInt64(subtract.Right, out var right)
            && right == header
            && IsClassWord(subtract.Left, context, context.Layout.ClassInstanceSizeDisplacement))
        {
            return true;
        }

        return IsClassWord(peeled, context, context.Layout.ClassStackSlotSizeDisplacement);
    }

    private static bool IsClassWord(
        SemanticExpression expression,
        FoldContext context,
        long? offset)
    {
        if (offset is not { } displacement || displacement <= 0)
        {
            return false;
        }

        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: 2, AccessWidth: 0 or 4, MarksReference: false
            } load
            && FgsProtocolLifter.IsPlain(load) && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
            && SemanticConstants.TryInt64(load.Arguments[1], out var seen)
            && seen == displacement
            && IsTypeInfoRoot(load.Arguments[0], context);
    }

    private static bool IsTypeInfoRoot(SemanticExpression expression, FoldContext context)
    {
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        while (true)
        {
            if (TryTypeUsage(current, out _) || IsOwnMethodInfo(current) || TryMetadataMethodOwner(current, context, out _))
            {
                return true;
            }

            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: 1 or 2, MarksReference: false
                } load || !IsMetadataRead(load, context.PointerBytes))
            {
                return false;
            }

            if (load.Arguments.Length < 2
                || IsZero(load.Arguments[1])
                || load.Name == "load.compound_part"
                    && SemanticConstants.TryInt64(load.Arguments[1], out var lane)
                    && lane is 0 or 1)
            {
                current = SemanticDefinitions.Deref(load.Arguments[0], context.Definitions);
                continue;
            }

            if (!SemanticConstants.TryInt64(load.Arguments[1], out var offset))
            {
                return false;
            }

            if (offset == context.Layout.MethodInfoKlassDisplacement
                || offset == context.Layout.ClassRgctxDataDisplacement
                || offset == context.Layout.MethodInfoRgctxDataDisplacement
                || offset == 0)
            {
                current = SemanticDefinitions.Deref(load.Arguments[0], context.Definitions);
                continue;
            }

            return false;
        }
    }

    private static bool IsSizeConstant(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value)
        && value > 0
        && value <= 4096;

    private static bool IsZero(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0;

    private static bool ContainsFoldedField(SemanticStatement next, SemanticStatement previous) =>
        SemanticExpressionWalk.All(next).Any(item => item is SemanticExpression.Field)
        && SemanticExpressionWalk.All(previous).All(item => item is not SemanticExpression.Field);

    private static SemanticMethod DropDeadAddressAssigns(
        SemanticMethod method,
        FoldContext context,
        ref int folded)
    {
        var used = CollectUsedLocals(method);

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: { } value
                    }
                    && !used.Contains(local.Id)
                    && (CanDiscardGet(value, context)
                        || IsHiddenSize(value, context)))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                statements.Add(statement);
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


    private sealed class FoldContext(
        SemanticMethod method,
        IInstanceFieldLookup fields,
        IStaticFieldLookup layout,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long fieldsOffset,
        long fieldInfoSize,
        int pointerBytes = 8)
    {
        public SemanticMethod Method { get; } = method;

        public IInstanceFieldLookup Fields { get; } = fields;

        public IStaticFieldLookup Layout { get; } = layout;

        public IReadOnlyDictionary<int, SemanticExpression> Definitions { get; } = definitions;

        public long FieldsOffset { get; } = fieldsOffset;

        public long FieldInfoSize { get; } = fieldInfoSize;

        public int PointerBytes { get; } = pointerBytes;

        private HashSet<(int Block, int Index)>? _deadStores;
        public HashSet<(int Block, int Index)> DeadStores => _deadStores ??= DeadLocalElimination.DeadStores(Method);
        public HashSet<int> Escaped { get; } = SemanticMethodWalk.CollectAddressTakenLocals(method);

        private FrameSlotFacts? _frame;
        public FrameSlotFacts Frame => _frame ??= new(Method, PointerBytes, Layout.ClassStackSlotSizeDisplacement);

        public long FieldInfoOffset => Layout.FieldInfoOffsetDisplacement ?? DefaultFieldInfoOffset;

        public long FieldInfoParent => Layout.FieldInfoParentDisplacement ?? DefaultFieldInfoParent;
    }

    private static HashSet<int> CollectUsedLocals(SemanticMethod method)
    {
        var used = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            CollectStatementUsedLocals(statement, used);
        }

        return used;
    }

    private static void CollectStatementUsedLocals(SemanticStatement statement, HashSet<int> used)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local
            } assign)
        {
            MarkLocals(assign.Value, used);
            return;
        }

        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            MarkLocals(expression, used);
        }
    }

    private static void MarkLocals(SemanticExpression expression, HashSet<int> used)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is SemanticExpression.Local local)
            {
                used.Add(local.Id);
            }
            else if (item is SemanticExpression.Lambda lambda)
            {
                foreach (var bodyStmt in lambda.BodyStatements)
                {
                    CollectStatementUsedLocals(bodyStmt, used);
                }
            }
        }
    }

    }
}
