using System.Collections.Immutable;
using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 第二域：栈帧规范坐标系、异常辅助双栈（<c>Il2CppLeaveTargetStack</c> / <c>ActiveExceptionStack</c>）、
/// 基于到达存储生命周期网（<c>LifetimeWeb</c>）隔离的字节精确帧槽恢复/提升、栈保护金丝雀消融、
/// 完整 ARM64 标量/SIMD/条件码/<c>modf</c> 代数降层以及透明单字段值类型同构投影（<c>SPEC.md §3.4</c>）。
/// </summary>
public static partial class FrameAndByteIntervalLattice
{
    /// <summary>
    /// 识别本方法在每个帧基址局部上直接读取过的最低常量偏移（出参区上界，必须在帧读被前递改写前采样）。
    /// </summary>
    public static IReadOnlyDictionary<int, long> CaptureOwnFrameReadFloors(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = new Dictionary<int, SemanticExpression>();
        var rawCounts = new Dictionary<int, int>();
        var byRefWritten = SemanticDefinitions.ByRefArguments(method);
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var val })
            {
                rawCounts[tgt.Id] = rawCounts.GetValueOrDefault(tgt.Id) + 1;
                definitions[tgt.Id] = val;
            }
        }

        foreach (var id in definitions.Keys.ToArray())
        {
            if (rawCounts.GetValueOrDefault(id) != 1 || byRefWritten.Contains(id))
            {
                definitions.Remove(id);
            }
        }

        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method);
        var floors = new Dictionary<int, long>();

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments.Length: 1 or 2
                        } load)
                    {
                        continue;
                    }

                    long extra = 0;
                    if (load.Arguments.Length == 2
                        && !SymbolicAddressLattice.TryEvaluateConstantInt64(load.Arguments[1], definitions, out extra))
                    {
                        continue;
                    }

                    if (FrameAddresses.TryFlatten(load.Arguments[0], definitions, null, chaseLoads: false, out var root, out var baseOff)
                        && root is SemanticExpression.Local rootLoc)
                    {
                        var total = baseOff + extra;
                        if (!floors.TryGetValue(rootLoc.Id, out var existing) || total < existing)
                        {
                            floors[rootLoc.Id] = total;
                        }
                    }
                    else
                    {
                        _ = pointerSize;
                    }
                }
            }
        }

        return floors;
    }

    /// <summary>
    /// 消融 AArch64 / Clang 栈保护金丝雀（<c>mrs(tpidr_el0) + 0x28</c> 序言存帧 + 尾声比对 + <c>__stack_chk_fail</c> 陷阱块，<c>RC-G32-1</c>）。
    /// </summary>
    public static SemanticMethod RemoveStackProtector(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = new Dictionary<int, SemanticExpression>();
        var rawCounts = new Dictionary<int, int>();
        var byRefWritten = SemanticDefinitions.ByRefArguments(method);
        foreach (var st in method.Blocks.SelectMany(b => b.Statements))
        {
            if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var val })
            {
                rawCounts[tgt.Id] = rawCounts.GetValueOrDefault(tgt.Id) + 1;
                definitions[tgt.Id] = val;
            }
        }

        foreach (var id in definitions.Keys.ToArray())
        {
            if (rawCounts.GetValueOrDefault(id) != 1 || byRefWritten.Contains(id))
            {
                definitions.Remove(id);
            }
        }

        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method);

        bool IsTlsBaseExpr(SemanticExpression expr, int depth = 0)
        {
            if (depth > 6)
            {
                return false;
            }

            var peeled = JointAnalysisState.PeelAddressCasts(expr);
            return peeled switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: var n }
                    when n == "arm64.mrs" || n.StartsWith("arm64.mrs.", StringComparison.Ordinal) => true,
                SemanticExpression.Local loc when definitions.TryGetValue(loc.Id, out var def) =>
                    IsTlsBaseExpr(def, depth + 1),
                _ => false
            };
        }

        bool IsTlsCanaryRead(SemanticExpression expr, int depth = 0)
        {
            if (depth > 8)
            {
                return false;
            }

            var peeled = JointAnalysisState.PeelAddressCasts(expr);
            if (peeled is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def))
            {
                return IsTlsCanaryRead(def, depth + 1);
            }

            if (peeled is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 1 or 2
                } load)
            {
                return false;
            }

            if (load.Arguments.Length == 2
                && SymbolicAddressLattice.TryEvaluateConstantInt64(load.Arguments[1], definitions, out var disp))
            {
                return disp == 40 && IsTlsBaseExpr(load.Arguments[0]);
            }

            if (load.Arguments.Length == 1
                && UnifiedMemoryFacts.TryAddress(load.Arguments[0], out var owner, out var baked))
            {
                return baked == 40 && IsTlsBaseExpr(owner);
            }

            return false;
        }

        // 1. 收集所有把 TLS 金丝雀写入栈帧槽的序言存储偏移（相对于规范入口 sp#0）
        var canarySlots = new HashSet<long>();
        var canaryStoreStmts = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown",
                        Arguments: [var storedVal, .. var addrParts]
                    } store
                    && addrParts.Length is 1 or 2
                    && IsTlsCanaryRead(storedVal)
                    && TryCanonicalFrameOffset(addrParts, definitions, pointerSize, out var slotOff))
                {
                    canarySlots.Add(slotOff);
                    canaryStoreStmts.Add(store);
                }
            }
        }

        bool IsCanaryFrameReload(SemanticExpression expr, int depth = 0)
        {
            if (depth > 8)
            {
                return false;
            }

            var peeled = JointAnalysisState.PeelAddressCasts(expr);
            if (peeled is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def))
            {
                return IsCanaryFrameReload(def, depth + 1);
            }

            return peeled is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: var args
                }
                && args.Length is 1 or 2
                && TryCanonicalFrameOffset(args, definitions, pointerSize, out var off)
                && canarySlots.Contains(off);
        }

        bool IsCanaryOperand(SemanticExpression expr) =>
            IsTlsCanaryRead(expr) || IsCanaryFrameReload(expr);

        var blocksById = method.Blocks.ToDictionary(b => b.Id);

        bool IsStackChkFailTrapBlock(int targetId, int depth = 0)
        {
            if (depth > 6 || !blocksById.TryGetValue(targetId, out var blk) || blk.Statements.IsDefaultOrEmpty)
            {
                return false;
            }

            if (blk.Statements.LastOrDefault() is SemanticStatement.Branch hop
                && blk.Statements.Take(blk.Statements.Length - 1).All(s =>
                    s is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var v }
                    && !EvaluationEffects.AnyObservable(v)))
            {
                return IsStackChkFailTrapBlock(hop.TargetBlock, depth + 1);
            }

            // 显式调用 __stack_chk_fail / arm64.brk / trap / unreachable 的陷阱块（CFG 规整可能在其末尾附加死 `return;` 终结符）
            if (blk.Statements.Any(s =>
                SemanticExpressionWalk.All(s).Any(n =>
                    n is SemanticExpression.Call { DisplayName: var dn } && dn.Contains("stack_chk_fail", StringComparison.OrdinalIgnoreCase)
                    || n is SemanticExpression.RuntimeIntrinsic { Name: var rn }
                        && (rn.Contains("stack_chk_fail", StringComparison.OrdinalIgnoreCase)
                            || rn is "arm64.brk" or "trap" or "unreachable"))))
            {
                return true;
            }

            if (blk.Statements.Any(s => s is SemanticStatement.Return))
            {
                return false;
            }

            return blk.Statements.Any(s =>
                s is SemanticStatement.Throw
                || SemanticExpressionWalk.All(s).Any(n =>
                    n is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" }));
        }

        // 2. 折叠尾声金丝雀条件分支 `if (canary == reload)` / `if ((canary ^ reload) != 0)`
        var rewritten = new Dictionary<int, SemanticBlock>();
        var foldedBranch = false;
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch cond
                || cond.TrueBlock == cond.FalseBlock)
            {
                continue;
            }

            if (!MatchesCanaryComparison(cond.Condition, definitions, IsCanaryOperand))
            {
                continue;
            }

            var trueIsTrap = IsStackChkFailTrapBlock(cond.TrueBlock);
            var falseIsTrap = IsStackChkFailTrapBlock(cond.FalseBlock);
            if (trueIsTrap == falseIsTrap)
            {
                continue;
            }

            var safeTarget = trueIsTrap ? cond.FalseBlock : cond.TrueBlock;
            rewritten[block.Id] = block with
            {
                Statements = block.Statements.SetItem(
                    block.Statements.Length - 1,
                    new SemanticStatement.Branch(safeTarget, cond.Evidence))
            };
            foldedBranch = true;
        }

        var working = foldedBranch ? SemanticReachability.KeepReachable(method, rewritten) : method;

        // 3. 若金丝雀槽在可达块中已无任何读取，移除序言金丝雀写；同时回收已无读者的死 TLS 金丝雀读取（`load.unknown(mrs, 40)`）与 `arm64.mrs` 局部
        var postDefs = SemanticDefinitions.Collect(working);
        var usedLocals = CollectReadLocalIds(working);
        var anyCanarySlotStillRead = false;
        if (canarySlots.Count > 0)
        {
            foreach (var block in working.Blocks)
            {
                foreach (var stmt in block.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tgt } && !usedLocals.Contains(tgt.Id))
                    {
                        continue;
                    }

                    foreach (var expr in SemanticExpressionWalk.All(stmt))
                    {
                        if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var lArgs }
                            && lArgs.Length is 1 or 2
                            && TryCanonicalFrameOffset(lArgs, postDefs, pointerSize, out var lOff)
                            && canarySlots.Contains(lOff))
                        {
                            anyCanarySlotStillRead = true;
                            break;
                        }
                    }

                    if (anyCanarySlotStillRead)
                    {
                        break;
                    }
                }
            }
        }

        var cleanedBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in working.Blocks)
        {
            var dropAny = false;
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var s in block.Statements)
            {
                if (!anyCanarySlotStillRead && canaryStoreStmts.Contains(s))
                {
                    dropAny = true;
                    continue;
                }

                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local tlsTarget, Value: var tlsRhs }
                    && !usedLocals.Contains(tlsTarget.Id)
                    && (IsTlsCanaryRead(tlsRhs) || IsTlsBaseExpr(tlsRhs)))
                {
                    dropAny = true;
                    continue;
                }

                kept.Add(s);
            }

            if (dropAny)
            {
                cleanedBlocks[block.Id] = block with { Statements = kept.ToImmutable() };
            }
        }

        if (cleanedBlocks.Count == 0 && !foldedBranch)
        {
            return working;
        }

        var afterCanaryDrop = cleanedBlocks.Count == 0 ? working : SemanticReachability.KeepReachable(working, cleanedBlocks);
        // 二次清扫因删除死 `load.unknown(mrs, 40)` 而刚变为无读者的 `arm64.mrs` 基址局部
        var finalUsed = CollectReadLocalIds(afterCanaryDrop);
        var secondPass = new Dictionary<int, SemanticBlock>();
        foreach (var block in afterCanaryDrop.Blocks)
        {
            if (block.Statements.Any(s => s is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var tr } && !finalUsed.Contains(tl.Id) && IsTlsBaseExpr(tr)))
            {
                secondPass[block.Id] = block with
                {
                    Statements = [.. block.Statements.Where(s => !(s is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var tr } && !finalUsed.Contains(tl.Id) && IsTlsBaseExpr(tr)))]
                };
            }
        }

        var settled = secondPass.Count == 0 ? afterCanaryDrop : SemanticReachability.KeepReachable(afterCanaryDrop, secondPass);
        return IncrementalJointWorklist.PruneDeadPureLocalsIncremental(settled).Method;
    }

    private static bool MatchesCanaryComparison(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Func<SemanticExpression, bool> isCanary)
    {
        var cur = condition;
        while (cur is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
        {
            cur = inner;
        }

        if (cur is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def))
        {
            cur = def;
        }

        if (cur is not SemanticExpression.Binary cmp)
        {
            return false;
        }

        if (isCanary(cmp.Left) && isCanary(cmp.Right))
        {
            return true;
        }

        // `(canary ^ reload) == 0` / `(canary - reload) != 0`
        if (SymbolicAddressLattice.TryEvaluateConstantInt64(cmp.Right, definitions, out var zero) && zero == 0)
        {
            var lhs = cmp.Left is SemanticExpression.Local lLoc && definitions.TryGetValue(lLoc.Id, out var lDef) ? lDef : cmp.Left;
            if (lhs is SemanticExpression.Binary { Operator: "^" or "xor" or "-" or "sub", Left: var a, Right: var b }
                && isCanary(a) && isCanary(b))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 一等 IL2CPP 异常辅助双栈抽象求值（<c>SPEC.md §3.4.2</c>）：
    /// 跟踪 <c>Il2CppLeaveTargetStack</c>（<c>base + (depth &lt;&lt; 2)</c>，4B cookie）与
    /// <c>ActiveExceptionStack</c>（<c>base + (depth &lt;&lt; 3)</c>，8B Exception*）上的压栈与弹栈深度，
    /// 将可达压栈值直接前递到弹栈读取并在栈基址未外泄时消去死辅助栈写。
    /// </summary>
    public static (SemanticMethod Method, int Folded) FoldExceptionAuxiliaryStacks(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var state = JointAnalysisState.Build(method, fields, fields as IAbiLayoutClassifier);
        var (forwarded, foldCount) = ByteExactFrameAndAllocaForwarder.Apply(state);
        return (forwarded, foldCount);
    }

    /// <summary>
    /// 拆分汇合块首部的单用途 φ 栈帧地址读取 <c>x = load(φ(A, B))</c> 到各唯一后继前驱末尾（取代旧 <c>PhiAddressLoadSplitting.Apply(frameOnly: true)</c>）。
    /// </summary>
    public static (SemanticMethod Method, int Split) SplitPhiFrameAddressLoads(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (method.Blocks.Count < 3)
        {
            return (method, 0);
        }

        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method);
        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            return (method, 0);
        }

        var uses = new Dictionary<int, int>();
        var assignCounts = new Dictionary<int, int>();
        var nextLocalId = 1;
        foreach (var blk in method.Blocks)
        {
            foreach (var stmt in blk.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var val })
                {
                    assignCounts[tgt.Id] = assignCounts.GetValueOrDefault(tgt.Id) + 1;
                    nextLocalId = Math.Max(nextLocalId, tgt.Id + 1);
                    foreach (var n in SemanticExpressionWalk.All(val))
                    {
                        if (n is SemanticExpression.Local rl)
                        {
                            uses[rl.Id] = uses.GetValueOrDefault(rl.Id) + 1;
                            nextLocalId = Math.Max(nextLocalId, rl.Id + 1);
                        }
                    }
                }
                else
                {
                    foreach (var root in SemanticExpressionWalk.Roots(stmt))
                    {
                        foreach (var n in SemanticExpressionWalk.All(root))
                        {
                            if (n is SemanticExpression.Local rl)
                            {
                                uses[rl.Id] = uses.GetValueOrDefault(rl.Id) + 1;
                                nextLocalId = Math.Max(nextLocalId, rl.Id + 1);
                            }
                        }
                    }
                }
            }
        }

        var exceptionTargets = method.Blocks
            .Where(b => !b.ExceptionSuccessors.IsDefaultOrEmpty)
            .SelectMany(b => b.ExceptionSuccessors)
            .ToHashSet();

        var mutatedParams = CollectMutatedParameters(method);
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var join in method.Blocks)
        {
            if (rewritten.ContainsKey(join.Id) || exceptionTargets.Contains(join.Id))
            {
                continue;
            }

            var incoming = cfg.PredecessorsOf(join.Id, includeExceptions: false).Distinct().ToList();
            if (incoming.Count < 2
                || !incoming.All(predId => blocks.TryGetValue(predId, out var predBlk)
                    && !rewritten.ContainsKey(predId)
                    && predBlk.ExceptionSuccessors.SequenceEqual(join.ExceptionSuccessors)
                    && predBlk.Statements is [.., SemanticStatement.Branch { TargetBlock: var tgt }]
                    && tgt == join.Id))
            {
                continue;
            }

            if (join.Statements.IsDefaultOrEmpty)
            {
                continue;
            }

            if (join.Statements[0] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local firstLoadTarget,
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound",
                        Arguments: [SemanticExpression.Local phiAddr, .. var firstRest]
                    } firstLoadIntr
                }
                && firstRest.All(r => r is SemanticExpression.Constant)
                && assignCounts.GetValueOrDefault(phiAddr.Id) >= 2)
            {
                var loadRun = new List<(SemanticExpression.Local Target, SemanticExpression.RuntimeIntrinsic Load)>
                {
                    (firstLoadTarget, firstLoadIntr)
                };
                var seenTargets = new HashSet<int> { firstLoadTarget.Id };
                for (var ri = 1; ri < join.Statements.Length; ri++)
                {
                    if (join.Statements[ri] is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local nextTarget,
                            Value: SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "load.unknown" or "load.compound",
                                Arguments: [SemanticExpression.Local nextPhi, .. var nextRest]
                            } nextLoad
                        }
                        && nextPhi.Id == phiAddr.Id
                        && nextRest.All(r => r is SemanticExpression.Constant)
                        && seenTargets.Add(nextTarget.Id))
                    {
                        loadRun.Add((nextTarget, nextLoad));
                    }
                    else
                    {
                        break;
                    }
                }

                if (uses.GetValueOrDefault(phiAddr.Id) == loadRun.Count)
                {
                    var armAddresses = new List<SemanticExpression>(incoming.Count);
                    var anyFrameArm = false;
                    var allValid = true;
                    foreach (var predId in incoming)
                    {
                        var reached = FindReachingLocalAssignAlongSinglePreds(predId, phiAddr.Id, blocks, cfg);
                        if (reached is null || !IsPureRematerializableAddress(reached, definitions, mutatedParams))
                        {
                            allValid = false;
                            break;
                        }

                        if (UnifiedMemoryFacts.FrameOffset(reached, definitions, 0, pointerSize) is not null)
                        {
                            anyFrameArm = true;
                        }

                        armAddresses.Add(reached);
                    }

                    if (allValid && anyFrameArm)
                    {
                        for (var i = 0; i < incoming.Count; i++)
                        {
                            var predBlk = blocks[incoming[i]];
                            var hoisted = new List<SemanticStatement>(loadRun.Count);
                            foreach (var (tgt, ld) in loadRun)
                            {
                                var predLoad = ld with { Arguments = ld.Arguments.SetItem(0, armAddresses[i]) };
                                hoisted.Add(new SemanticStatement.Assign(tgt, predLoad, ld.Evidence));
                            }

                            rewritten[predBlk.Id] = predBlk with
                            {
                                Statements = predBlk.Statements.InsertRange(predBlk.Statements.Length - 1, hoisted)
                            };
                        }

                        rewritten[join.Id] = join with { Statements = join.Statements.RemoveRange(0, loadRun.Count) };
                        continue;
                    }
                }
            }

            // Read-only System primitive value-type receiver call on a phi frame address (e.g. `(cond ? &slotA : &slotB)->Int32.ToString()`):
            // hoist scalar load `val = load.unknown<T>(armAddr)` into each predecessor and rewrite receiver to `val`.
            SemanticExpression.Call? matchedPrimCall = null;
            SemanticExpression.Local? primPhiAddr = null;
            int primBytes = 0;
            TypeConstraint? primConstraint = null;
            foreach (var expr in SemanticExpressionWalk.All(join.Statements[0]))
            {
                if (expr is SemanticExpression.Call
                    {
                        Receiver: SemanticExpression.Local rLoc,
                        Method: { DeclaringType: { Namespace: "System", Name: var pName }, Name: "ToString" or "GetHashCode" or "Equals" or "CompareTo" }
                    } pCall
                    && assignCounts.GetValueOrDefault(rLoc.Id) >= 2
                    && uses.GetValueOrDefault(rLoc.Id) == 1)
                {
                    (primBytes, primConstraint) = pName switch
                    {
                        "Boolean" => (1, (TypeConstraint?)new TypeConstraint.Integer(1, Signedness.Unsigned, pCall.Evidence)),
                        "Byte" => (1, new TypeConstraint.Integer(8, Signedness.Unsigned, pCall.Evidence)),
                        "SByte" => (1, new TypeConstraint.Integer(8, Signedness.Signed, pCall.Evidence)),
                        "Int16" => (2, new TypeConstraint.Integer(16, Signedness.Signed, pCall.Evidence)),
                        "UInt16" => (2, new TypeConstraint.Integer(16, Signedness.Unsigned, pCall.Evidence)),
                        "Char" => (2, new TypeConstraint.Integer(16, Signedness.Unsigned, pCall.Evidence, IsCharacter: true)),
                        "Int32" => (4, new TypeConstraint.Integer(32, Signedness.Signed, pCall.Evidence)),
                        "UInt32" => (4, new TypeConstraint.Integer(32, Signedness.Unsigned, pCall.Evidence)),
                        "Single" => (4, new TypeConstraint.Float(32, pCall.Evidence)),
                        "Int64" => (8, new TypeConstraint.Integer(64, Signedness.Signed, pCall.Evidence)),
                        "UInt64" => (8, new TypeConstraint.Integer(64, Signedness.Unsigned, pCall.Evidence)),
                        "Double" => (8, new TypeConstraint.Float(64, pCall.Evidence)),
                        _ => (0, null)
                    };
                    if (primBytes > 0 && primConstraint is not null)
                    {
                        matchedPrimCall = pCall;
                        primPhiAddr = rLoc;
                        break;
                    }
                }
            }

            if (matchedPrimCall is not null && primPhiAddr is not null && primConstraint is not null)
            {
                var armAddresses = new List<SemanticExpression>(incoming.Count);
                var allFrameArms = true;
                foreach (var predId in incoming)
                {
                    var reached = FindReachingLocalAssignAlongSinglePreds(predId, primPhiAddr.Id, blocks, cfg);
                    if (reached is null
                        || !IsPureRematerializableAddress(reached, definitions, mutatedParams)
                        || UnifiedMemoryFacts.FrameOffset(reached, definitions, 0, pointerSize) is null)
                    {
                        allFrameArms = false;
                        break;
                    }

                    armAddresses.Add(reached);
                }

                if (allFrameArms)
                {
                    var valLocal = new SemanticExpression.Local(nextLocalId++, null, primConstraint, matchedPrimCall.Evidence);
                    for (var i = 0; i < incoming.Count; i++)
                    {
                        var predBlk = blocks[incoming[i]];
                        var predLoad = new SemanticExpression.RuntimeIntrinsic("load.unknown", [armAddresses[i]], primConstraint, matchedPrimCall.Evidence)
                        {
                            AccessWidth = primBytes
                        };
                        rewritten[predBlk.Id] = predBlk with
                        {
                            Statements = predBlk.Statements.Insert(
                                predBlk.Statements.Length - 1,
                                new SemanticStatement.Assign(valLocal, predLoad, matchedPrimCall.Evidence))
                        };
                    }

                    var targetCall = matchedPrimCall;
                    var updatedFirst = SemanticExpressionRewrite.Statement(
                        join.Statements[0],
                        e => ReferenceEquals(e, targetCall) ? targetCall with { Receiver = valLocal } : e);
                    rewritten[join.Id] = join with { Statements = join.Statements.SetItem(0, updatedFirst) };
                }
            }
        }

        if (rewritten.Count == 0)
        {
            return (method, 0);
        }

        var candidate = SemanticReachability.WithBlocks(
            method,
            method.Blocks.Select(b => rewritten.GetValueOrDefault(b.Id, b)));
        var guarded = SemanticDefUse.Guard(method, candidate, nameof(SplitPhiFrameAddressLoads));
        return ReferenceEquals(guarded, method) ? (method, 0) : (guarded, rewritten.Count);
    }

    private static SemanticExpression? FindReachingLocalAssignAlongSinglePreds(
        int startBlockId,
        int localId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg)
    {
        var cur = startBlockId;
        for (var hop = 0; hop < 12 && blocks.TryGetValue(cur, out var blk); hop++)
        {
            for (var i = blk.Statements.Length - 1; i >= 0; i--)
            {
                if (blk.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs }
                    && tgt.Id == localId)
                {
                    return rhs;
                }
            }

            var preds = cfg.PredecessorsOf(cur, includeExceptions: true).Distinct().ToList();
            if (preds is not [var onlyPred])
            {
                return null;
            }

            cur = onlyPred;
        }

        return null;
    }

    private static bool IsPureRematerializableAddress(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs,
        HashSet<int> mutatedParams) =>
        SemanticExpressionWalk.All(expr).All(node => node switch
        {
            SemanticExpression.Local loc => singleDefs.ContainsKey(loc.Id),
            SemanticExpression.Parameter p => !mutatedParams.Contains(p.Index),
            SemanticExpression.Constant or SemanticExpression.Binary or SemanticExpression.Unary => true,
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" or "ssa.select" or "cselect" } => true,
            _ => false
        });

    private static HashSet<int> CollectMutatedParameters(SemanticMethod method)
    {
        var mutated = new HashSet<int>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Parameter p })
            {
                mutated.Add(p.Index);
            }

            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.AddressOf { Target: SemanticExpression.Parameter ap })
                {
                    mutated.Add(ap.Index);
                }
                else if (expr is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
                {
                    for (var i = 0; i < Math.Min(call.Arguments.Length, call.ParameterTypes.Length); i++)
                    {
                        if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                            && call.Arguments[i] is SemanticExpression.Parameter rp)
                        {
                            mutated.Add(rp.Index);
                        }
                    }
                }
            }
        }

        return mutated;
    }

    /// <summary>
    /// 转发被捕获形参或栈上 <c>[&amp;]</c> 闭包槽（<c>FinallyHelper</c> 存局部帧地址的槽），消解假逃逸。
    /// </summary>
    public static (SemanticMethod Method, int Folded) FoldCapturedFrameAddressSlots(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var ptrSize = SemanticLayoutHelper.ResolvePointerSize(method, fields);
        var (afterIncoming, incFolded) = FrameSpillForwarding.ForwardIncoming(
            method,
            ptrSize,
            (fields as IStaticFieldLookup)?.ClassStackSlotSizeDisplacement,
            capturedOnly: true);

        var current = incFolded > 0 ? afterIncoming : method;
        var definitions = SemanticDefinitions.Collect(current);
        var doms = SemanticDominators.WithExceptionEdges(current);

        // 查找仅写入过固定帧地址 `FrameCanonical + targetOff` 且无其它重叠改写的指针宽栈帧槽 `[FrameCanonical + capOff, +ptrSize)`
        var frameWrites = new List<(int Block, int Index, long Offset, int Width, int Lane, long? StoredFrameTarget, SemanticStatement.StoreIntrinsic Stmt)>();
        var escapedRanges = new List<(int Block, int Index, long Start, long End)>();

        foreach (var blk in current.Blocks)
        {
            for (var idx = 0; idx < blk.Statements.Length; idx++)
            {
                var st = blk.Statements[idx];
                if (st is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown",
                        Arguments: [var val, .. var addrArgs]
                    } store
                    && addrArgs.Length is 1 or 2
                    && TryCanonicalFrameOffset(addrArgs, definitions, ptrSize, out var wOff))
                {
                    var w = store.AccessWidth > 0 ? store.AccessWidth : UnifiedMemoryFacts.Width(val.Type, ptrSize) ?? ptrSize;
                    var storedTarget = UnifiedMemoryFacts.FrameOffset(val, definitions, 0, ptrSize);
                    frameWrites.Add((blk.Id, idx, wOff, w, -1, storedTarget, store));
                    continue;
                }

                if (st is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound",
                        Arguments: var cArgs
                    } cStore
                    && UnifiedMemoryFacts.StoreBaseIndex(cStore) is 2
                    && cArgs.Length is 3 or 4
                    && TryCanonicalFrameOffset(cArgs[2..], definitions, ptrSize, out var cOff))
                {
                    var totalW = cStore.AccessWidth > 0 ? cStore.AccessWidth : ptrSize * 2;
                    var laneW = totalW / 2;
                    if (laneW == ptrSize || laneW == 16)
                    {
                        var t0 = UnifiedMemoryFacts.FrameOffset(cArgs[0], definitions, 0, ptrSize);
                        var t1 = UnifiedMemoryFacts.FrameOffset(cArgs[1], definitions, 0, ptrSize);
                        frameWrites.Add((blk.Id, idx, cOff, laneW, 0, t0, cStore));
                        frameWrites.Add((blk.Id, idx, cOff + laneW, laneW, 1, t1, cStore));
                        continue;
                    }
                }

                // 记录传给调用（含 sret 与 call.* 原语）的逃逸帧地址范围及其块内位置（用于流敏感无害性判定）
                foreach (var node in SemanticExpressionWalk.All(st))
                {
                    if (node is SemanticExpression.Call call)
                    {
                        foreach (var arg in call.Receiver is { } r ? call.Arguments.Prepend(r) : call.Arguments)
                        {
                            if (UnifiedMemoryFacts.FrameOffset(arg, definitions, 0, ptrSize) is { } esc)
                            {
                                escapedRanges.Add((blk.Id, idx, esc, esc + 256));
                            }
                        }

                        if (call.StructureReturn is { } sret
                            && UnifiedMemoryFacts.FrameOffset(sret, definitions, 0, ptrSize) is { } sretEsc)
                        {
                            escapedRanges.Add((blk.Id, idx, sretEsc, sretEsc + 256));
                        }
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic { Name: var riName, Arguments: var riArgs }
                        && riName.StartsWith("call.", StringComparison.Ordinal))
                    {
                        foreach (var arg in riArgs)
                        {
                            if (UnifiedMemoryFacts.FrameOffset(arg, definitions, 0, ptrSize) is { } riEsc)
                            {
                                escapedRanges.Add((blk.Id, idx, riEsc, riEsc + 256));
                            }
                        }
                    }
                }
            }
        }

        if (frameWrites.Count == 0 || !frameWrites.Any(fw => fw.Width == ptrSize && fw.StoredFrameTarget is not null))
        {
            return (current, incFolded);
        }

        // 找到方法序言中支配全方法的主帧根局部 `frameRoot = sp#0 - FrameAlloc`
        (SemanticExpression.Local RootLocal, long RootOffset)? primaryRoot = null;
        foreach (var blk in current.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var rhs }
                    && definitions.ContainsKey(loc.Id)
                    && FramePointerAddressFolding.StackAllocationOffset(rhs, definitions) is { } allocOff)
                {
                    primaryRoot = (loc, allocOff);
                    break;
                }
            }

            if (primaryRoot is not null)
            {
                break;
            }
        }

        if (primaryRoot is not { } rootInfo)
        {
            return (current, incFolded);
        }

        // 构建块级可达性与可返回块集合：早于写入的 sret 逃逸，或走向异常终止（不再返回也读不到该槽）的清理调用（如 `FinallyHelper::~FinallyHelper`）不阻塞捕获槽折叠！
        var blockMap = current.Blocks.ToDictionary(b => b.Id);
        var reachCache = new Dictionary<int, HashSet<int>>();
        HashSet<int> ReachableBlocksFrom(int startBlk)
        {
            if (reachCache.TryGetValue(startBlk, out var cached))
            {
                return cached;
            }

            var seen = new HashSet<int>();
            if (blockMap.TryGetValue(startBlk, out var sb))
            {
                var stack = new Stack<int>(SemanticReachability.Successors(sb));
                while (stack.TryPop(out var curId))
                {
                    if (seen.Add(curId) && blockMap.TryGetValue(curId, out var cb))
                    {
                        foreach (var nxt in SemanticReachability.Successors(cb))
                        {
                            stack.Push(nxt);
                        }
                    }
                }
            }

            return reachCache[startBlk] = seen;
        }

        bool SiteReaches((int Block, int Index) from, (int Block, int Index) to) =>
            (from.Block == to.Block && from.Index < to.Index)
            || ReachableBlocksFrom(from.Block).Contains(to.Block);

        var cfg = SemanticCfg.Build(current);
        var returningBlocks = new HashSet<int>();
        var retQueue = new Queue<int>();
        foreach (var b in current.Blocks)
        {
            if (b.Statements.LastOrDefault() is SemanticStatement.Return && returningBlocks.Add(b.Id))
            {
                retQueue.Enqueue(b.Id);
            }
        }

        while (retQueue.TryDequeue(out var retBlkId))
        {
            foreach (var predId in cfg.PredecessorsOf(retBlkId, includeExceptions: true))
            {
                if (returningBlocks.Add(predId))
                {
                    retQueue.Enqueue(predId);
                }
            }
        }

        List<(int Block, int Index)> CollectSlotReads(long slotOff)
        {
            var list = new List<(int Block, int Index)>();
            foreach (var b in current.Blocks)
            {
                for (var si = 0; si < b.Statements.Length; si++)
                {
                    if (SemanticExpressionWalk.All(b.Statements[si]).Any(n =>
                        n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var la }
                        && la.Length is 1 or 2
                        && TryCanonicalFrameOffset(la, definitions, ptrSize, out var lo)
                        && lo == slotOff))
                    {
                        list.Add((b.Id, si));
                    }
                }
            }

            return list;
        }

        var candidates = new Dictionary<long, (List<(int Block, int Index, int Lane, SemanticStatement.StoreIntrinsic Stmt)> Writes, long TargetOff)>();
        foreach (var fw in frameWrites)
        {
            if (fw.Width != ptrSize || fw.StoredFrameTarget is not { } tgt || candidates.ContainsKey(fw.Offset))
            {
                continue;
            }

            var overlapping = frameWrites.Where(o => o.Offset < fw.Offset + ptrSize && fw.Offset < o.Offset + o.Width).ToList();
            if (!overlapping.All(o => o.Offset == fw.Offset && o.Width == ptrSize && o.StoredFrameTarget == tgt))
            {
                continue;
            }

            List<(int Block, int Index)>? slotReads = null;
            var harmfulEscape = escapedRanges.Any(e =>
                fw.Offset < e.End && e.Start < fw.Offset + ptrSize
                && overlapping.Any(w =>
                    SiteReaches((w.Block, w.Index), (e.Block, e.Index))
                    && (returningBlocks.Contains(e.Block)
                        || (slotReads ??= CollectSlotReads(fw.Offset)).Any(r => SiteReaches((e.Block, e.Index), r)))));
            if (harmfulEscape)
            {
                continue;
            }

            candidates[fw.Offset] = (overlapping.Select(o => (o.Block, o.Index, o.Lane, o.Stmt)).ToList(), tgt);
        }

        if (candidates.Count == 0)
        {
            return (current, incFolded);
        }

        bool WriteDominates(int wBlock, int wIdx, int rBlock, int rIdx) =>
            wBlock == rBlock ? wIdx < rIdx : doms.TryGetValue(rBlock, out var dSet) && dSet.Contains(wBlock);

        var folded = 0;
        var stillRead = new HashSet<long>();
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var blk in current.Blocks)
        {
            var builder = blk.Statements.ToBuilder();
            var changed = false;
            for (var idx = 0; idx < builder.Count; idx++)
            {
                var curIdx = idx;
                var before = folded;
                var mapped = SemanticExpressionRewrite.Statement(builder[idx], expr =>
                {
                    if (expr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            Arguments: var lArgs
                        } load
                        || lArgs.Length is not (1 or 2)
                        || !TryCanonicalFrameOffset(lArgs, definitions, ptrSize, out var lOff)
                        || !candidates.TryGetValue(lOff, out var cand))
                    {
                        return expr;
                    }

                    if ((load.AccessWidth != 0 && load.AccessWidth != ptrSize)
                        || !cand.Writes.Any(w => WriteDominates(w.Block, w.Index, blk.Id, curIdx)))
                    {
                        stillRead.Add(lOff);
                        return expr;
                    }

                    var delta = cand.TargetOff - rootInfo.RootOffset;
                    SemanticExpression rebuilt = rootInfo.RootLocal;
                    if (delta != 0)
                    {
                        var i64 = new TypeConstraint.Integer(ptrSize * 8, Signedness.Signed, load.Evidence);
                        rebuilt = new SemanticExpression.Binary(
                            delta > 0 ? "+" : "-",
                            rootInfo.RootLocal,
                            new SemanticExpression.Constant(Math.Abs(delta), i64, load.Evidence),
                            load.Type is TypeConstraint.Unknown ? i64 : load.Type,
                            load.Evidence);
                    }

                    folded++;
                    return rebuilt;
                });

                if (folded != before || !ReferenceEquals(mapped, builder[idx]))
                {
                    builder[idx] = mapped;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[blk.Id] = blk with { Statements = builder.ToImmutable() };
            }
        }

        // 移除已无人读取的帧地址捕获存储（对双通道 `store.compound(v0, v1, base[, disp])`，仅剥除该捕获通道并保留另一半为 `store.unknown`！）
        var storeEdits = new Dictionary<(int Block, int Index), SemanticStatement?>();
        foreach (var (slotOff, cand) in candidates)
        {
            if (stillRead.Contains(slotOff))
            {
                continue;
            }

            foreach (var w in cand.Writes)
            {
                var siteKey = (w.Block, w.Index);
                if (w.Lane < 0)
                {
                    storeEdits[siteKey] = null;
                }
                else if (storeEdits.ContainsKey(siteKey))
                {
                    // 成对写的两半均已无读者 -> 整条 `store.compound` 删除！
                    storeEdits[siteKey] = null;
                }
                else
                {
                    var keptVal = w.Lane == 0 ? w.Stmt.Arguments[1] : w.Stmt.Arguments[0];
                    var baseExpr = w.Stmt.Arguments[2];
                    long disp = 0;
                    if (w.Stmt.Arguments.Length == 4)
                    {
                        SemanticConstants.TryInt64(w.Stmt.Arguments[3], out disp);
                    }

                    if (w.Lane == 0)
                    {
                        disp += ptrSize;
                    }

                    var i64 = new TypeConstraint.Integer(ptrSize * 8, Signedness.Signed, w.Stmt.Evidence);
                    ImmutableArray<SemanticExpression> nextArgs = disp == 0
                        ? [keptVal, baseExpr]
                        : [keptVal, baseExpr, new SemanticExpression.Constant(disp, i64, w.Stmt.Evidence)];
                    storeEdits[siteKey] = new SemanticStatement.StoreIntrinsic("store.unknown", nextArgs, w.Stmt.Evidence)
                    {
                        AccessWidth = ptrSize
                    };
                }
            }
        }

        if (storeEdits.Count > 0)
        {
            foreach (var group in storeEdits.GroupBy(kv => kv.Key.Block))
            {
                var latest = rewritten.GetValueOrDefault(group.Key) ?? blockMap[group.Key];
                var stmts = latest.Statements;
                foreach (var item in group.OrderByDescending(kv => kv.Key.Index))
                {
                    stmts = item.Value is null
                        ? stmts.RemoveAt(item.Key.Index)
                        : stmts.SetItem(item.Key.Index, item.Value);
                    folded++;
                }

                rewritten[group.Key] = latest with { Statements = stmts };
            }
        }

        return rewritten.Count == 0
            ? (current, incFolded)
            : (SemanticReachability.KeepReachable(current, rewritten), incFolded + folded);
    }

    /// <summary>
    /// 结构体槽内部字段读取前递（取代旧 <c>StackSlotInteriorForwarding.Apply</c>）：
    /// 当整颗值类型 <c>V : ManagedValue(S)</c> 写入局部槽起点 <c>[slot + 0, +sizeof(S))</c> 后，
    /// 同一块或唯一非异常前驱块中对 <c>[slot + off, +w)</c>（<c>w &lt; sizeof(S)</c>）的窄读直接解析为 <c>V.&lt;field&gt;</c>。
    /// </summary>
    public static SemanticMethod ForwardInteriorStructSlots(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var hasStructStore = false;
        var hasLocalBaseLoad = false;
        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (!hasStructStore
                    && st is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: [{ Type: TypeConstraint.ManagedValue }, SemanticExpression.Local, ..] } stIntr
                    && stIntr.Arguments.Length is 2 or 3)
                {
                    hasStructStore = true;
                }

                if (!hasLocalBaseLoad)
                {
                    foreach (var n in SemanticExpressionWalk.All(st))
                    {
                        if (n is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local, ..] })
                        {
                            hasLocalBaseLoad = true;
                            break;
                        }
                    }
                }

                if (hasStructStore && hasLocalBaseLoad)
                {
                    break;
                }
            }

            if (hasStructStore && hasLocalBaseLoad)
            {
                break;
            }
        }

        if (!hasStructStore || !hasLocalBaseLoad)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var singleDefs = BuildEffectiveFrameDefinitions(method, SemanticDefinitions.Collect(method), pointerSize);
        var frameLocals = new HashSet<int>();
        foreach (var (lid, ldef) in singleDefs)
        {
            if (UnifiedMemoryFacts.FrameOffset(ldef, singleDefs, 0, pointerSize) is not null)
            {
                frameLocals.Add(lid);
            }
        }

        var cfg = SemanticCfg.Build(method);
        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var rpoIds = cfg.ReversePostOrder(includeExceptions: false);
        var rpoSet = new HashSet<int>(rpoIds);
        var orderedBlocks = rpoIds
            .Where(blocksById.ContainsKey)
            .Select(id => blocksById[id])
            .Concat(method.Blocks.Where(b => !rpoSet.Contains(b.Id)))
            .ToList();

        var exits = new Dictionary<int, Dictionary<(int RootId, long BaseOff), (SemanticExpression Value, TypeKey Type, int Width)>>();
        var rewrittenById = new Dictionary<int, SemanticBlock>();
        var changed = false;

        foreach (var block in orderedBlocks)
        {
            var allPreds = cfg.PredecessorsOf(block.Id, includeExceptions: true).ToList();
            var normalPreds = cfg.PredecessorsOf(block.Id, includeExceptions: false).ToList();
            var stored = new Dictionary<(int RootId, long BaseOff), (SemanticExpression Value, TypeKey Type, int Width)>();
            if (normalPreds.Count > 0 && allPreds.Count == normalPreds.Count && normalPreds.All(exits.ContainsKey))
            {
                foreach (var (k, v) in exits[normalPreds[0]])
                {
                    var allAgree = true;
                    for (var pi = 1; pi < normalPreds.Count; pi++)
                    {
                        if (!exits[normalPreds[pi]].TryGetValue(k, out var ov)
                            || ov.Width != v.Width
                            || ov.Type != v.Type
                            || !SemanticDefinitions.StructurallyEqual(ov.Value, v.Value))
                        {
                            allAgree = false;
                            break;
                        }
                    }

                    if (allAgree)
                    {
                        stored[k] = v;
                    }
                }
            }

            var stmts = block.Statements.ToBuilder();
            var blkChanged = false;
            for (var idx = 0; idx < stmts.Count; idx++)
            {
                var stmt = stmts[idx];
                if (stored.Count > 0)
                {
                    var next = SemanticExpressionRewrite.Statement(stmt, expr =>
                    {
                        if (expr is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load)
                        {
                            return expr;
                        }

                        int rootId;
                        long off = 0;
                        if (load.Arguments is [SemanticExpression.Local r0])
                        {
                            rootId = r0.Id;
                        }
                        else if (load.Arguments is [SemanticExpression.Local r1, var dExpr]
                            && SemanticConstants.TryInt64(dExpr, out off))
                        {
                            rootId = r1.Id;
                        }
                        else
                        {
                            return expr;
                        }

                        var w = load.AccessWidth > 0 ? load.AccessWidth : UnifiedMemoryFacts.Width(load.Type, pointerSize) ?? 0;
                        if (w <= 0)
                        {
                            return expr;
                        }

                        foreach (var ((sRoot, sBase), slot) in stored)
                        {
                            if (sRoot != rootId)
                            {
                                continue;
                            }

                            var relOff = off - sBase;
                            var structTotalWidth = lookup.UnboxedInstanceSize(slot.Type, context) ?? slot.Width;
                            if (relOff < 0 || relOff + w > slot.Width || (relOff == 0 && w >= structTotalWidth))
                            {
                                continue;
                            }

                            var leaf = InstanceOffsetFields.Resolve(slot.Type, relOff, slot.Value, lookup, context, load.Evidence);
                            for (var d = 0; d < 8 && leaf is { Type: TypeConstraint.ManagedValue { Type: var inner } }; d++)
                            {
                                if (UnifiedMemoryFacts.FieldByteWidth(leaf.Type, lookup, context, pointerSize) == w)
                                {
                                    break;
                                }

                                leaf = lookup.IsValueType(inner, context) == true
                                    ? InstanceOffsetFields.Resolve(inner, 0, leaf, lookup, context, load.Evidence)
                                    : null;
                            }

                            if (leaf is not null && UnifiedMemoryFacts.FieldByteWidth(leaf.Type, lookup, context, pointerSize) == w)
                            {
                                return leaf;
                            }
                        }

                        return expr;
                    });

                    if (!ReferenceEquals(next, stmt))
                    {
                        stmts[idx] = next;
                        stmt = next;
                        blkChanged = true;
                        changed = true;
                    }
                }

                UpdateInteriorSlotMap(stored, stmt, lookup, context, pointerSize, frameLocals, singleDefs);
            }

            exits[block.Id] = stored;
            if (blkChanged)
            {
                rewrittenById[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        return changed
            ? SemanticReachability.WithBlocks(method, method.Blocks.Select(b => rewrittenById.GetValueOrDefault(b.Id, b)))
            : method;
    }

    private static void UpdateInteriorSlotMap(
        Dictionary<(int RootId, long BaseOff), (SemanticExpression Value, TypeKey Type, int Width)> stored,
        SemanticStatement stmt,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        HashSet<int> frameLocals,
        IReadOnlyDictionary<int, SemanticExpression> singleDefs)
    {
        if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
            && store.Arguments.Length is 2 or 3
            && store.Arguments[1] is SemanticExpression.Local { Id: var rootId }
            && store.Arguments[0].Type is TypeConstraint.ManagedValue { Type: var vt })
        {
            long at = 0;
            if (store.Arguments.Length == 2 || SemanticConstants.TryInt64(store.Arguments[2], out at))
            {
                var width = store.AccessWidth > 0
                    ? store.AccessWidth
                    : UnifiedMemoryFacts.FieldByteWidth(store.Arguments[0].Type, lookup, context, pointerSize) ?? 0;
                if (width > 0)
                {
                    foreach (var k in stored.Keys.Where(k => k.RootId == rootId && !(at + width <= k.BaseOff || at >= k.BaseOff + stored[k].Width)).ToArray())
                    {
                        stored.Remove(k);
                    }

                    if (!EvaluationEffects.AnyObservable(store.Arguments[0]))
                    {
                        stored[(rootId, at)] = (store.Arguments[0], vt, width);
                    }

                    return;
                }
            }
        }

        if (stored.Count == 0)
        {
            return;
        }

        if (stmt is SemanticStatement.MemoryFence)
        {
            stored.Clear();
            return;
        }

        if (stmt is SemanticStatement.StoreIntrinsic otherStore)
        {
            // Non-overlapping frame store only invalidates overlapping intervals on frameLocals; unknown store clears non-frame roots.
            if (UnifiedMemoryFacts.StoreBaseIndex(otherStore) is { } bIdx
                && bIdx < otherStore.Arguments.Length
                && otherStore.Arguments[bIdx] is SemanticExpression.Local sLoc
                && frameLocals.Contains(sLoc.Id)
                && (bIdx + 1 == otherStore.Arguments.Length
                    || (bIdx + 2 == otherStore.Arguments.Length && SemanticConstants.TryInt64(otherStore.Arguments[bIdx + 1], out _))))
            {
                var oAt = bIdx + 2 == otherStore.Arguments.Length && SemanticConstants.TryInt64(otherStore.Arguments[bIdx + 1], out var parsedAt) ? parsedAt : 0L;
                var oWidth = otherStore.AccessWidth > 0 ? otherStore.AccessWidth : 16;
                foreach (var k in stored.Keys.Where(k => k.RootId == sLoc.Id && !(oAt + oWidth <= k.BaseOff || oAt >= k.BaseOff + stored[k].Width)).ToArray())
                {
                    stored.Remove(k);
                }
            }
            else
            {
                stored.Clear();
            }

            return;
        }

        // Pure or non-frame-escaping calls do not clobber un-escaped local stack frame slots!
        var anyNonFrameOrEscapingCall = SemanticExpressionWalk.All(stmt).Any(n =>
            (n is SemanticExpression.Call c
                && (c.Receiver is not null && UnifiedMemoryFacts.FrameOffset(c.Receiver, singleDefs, 0, pointerSize) is not null
                    || c.StructureReturn is not null && UnifiedMemoryFacts.FrameOffset(c.StructureReturn, singleDefs, 0, pointerSize) is not null
                    || c.Arguments.Any(a => UnifiedMemoryFacts.FrameOffset(a, singleDefs, 0, pointerSize) is not null)))
            || (n is SemanticExpression.RuntimeIntrinsic { Name: not ("load.unknown" or "load.compound" or "load.compound_part" or "ptr.add" or "arm64.add" or "ssa.select") } ri
                && ri.Name.StartsWith("call.", StringComparison.Ordinal)));

        if (anyNonFrameOrEscapingCall)
        {
            stored.Clear();
            return;
        }

        var hasAnyHeapCall = SemanticExpressionWalk.All(stmt).Any(n => n is SemanticExpression.Call);
        var writes = SemanticVariableWrites.Of(stmt);
        var writesMem = hasAnyHeapCall || stmt is SemanticStatement.Assign { Target: not (SemanticExpression.Local or SemanticExpression.Parameter) };
        foreach (var key in stored.Keys.ToArray())
        {
            if (!frameLocals.Contains(key.RootId) && hasAnyHeapCall)
            {
                stored.Remove(key);
                continue;
            }

            if (writes.Locals.Contains(key.RootId))
            {
                stored.Remove(key);
                continue;
            }

            var val = stored[key].Value;
            if (writesMem && SemanticExpressionWalk.All(val).Any(n => n is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference))
            {
                stored.Remove(key);
                continue;
            }

            if (SemanticExpressionWalk.All(val).Any(n =>
                (n is SemanticExpression.Local l && writes.Locals.Contains(l.Id))
                || (n is SemanticExpression.Parameter p && writes.Parameters.Contains(p.Index))))
            {
                stored.Remove(key);
            }
        }
    }

    /// <summary>
    /// 值类型块拷贝（<c>memcpy</c> / <c>memmove</c> / <c>CopyBlock*</c> / <c>memset</c> / <c>InitBlock*</c>）快照与赋值正规化（<c>SPEC.md §3.3.2 #8</c>）：
    /// 在写入点为整颗拷贝绑定快照局部（确保源随后被原地改写时目标仍保持写入时刻的值，<c>FrameValueTransferTests</c>），并将清零折叠为 <c>= default(T)</c>。
    /// </summary>
    public static (SemanticMethod Method, int Folded) FoldValueTypeBlockCopies(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return (method, 0);
        }

        var hasAnyCandidate = false;
        foreach (var blk in method.Blocks)
        {
            foreach (var s in blk.Statements)
            {
                if (TryExtractBlockFillOrCopy(s, out _, out _, out _, out _, out _))
                {
                    hasAnyCandidate = true;
                    break;
                }
            }

            if (hasAnyCandidate)
            {
                break;
            }
        }

        if (!hasAnyCandidate)
        {
            return (method, 0);
        }

        var context = method.Method.DeclaringType;
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var definitions = SemanticDefinitions.Collect(method);
        var cursors = ArrayAddressing.CollectByteCursors(method);
        var nextLocal = NextFreshLocalId(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var output = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 2);
            var changed = false;

            foreach (var stmt in block.Statements)
            {
                if (TryExtractBlockFillOrCopy(stmt, out var isCopyOp, out var opDst, out var opSrcOrFill, out var opLen, out var opEv)
                    && SymbolicAddressLattice.TryEvaluateConstantInt64(opLen, definitions, out var opBytes)
                    && opBytes > 0)
                {
                    var isZeroFill = (!isCopyOp && SymbolicAddressLattice.TryEvaluateConstantInt64(opSrcOrFill, definitions, out var zeroFillVal) && zeroFillVal == 0)
                        || (isCopyOp && UnifiedMemoryFacts.IsZeroOrDefaultExpression(JointAnalysisState.PeelAddressCasts(opSrcOrFill)));
                    if (isZeroFill
                        && TryResolveBlockCopyLvalue(opDst, (int)opBytes, definitions, cursors, lookup, context, pointerSize, opEv, out var clearTarget))
                    {
                        output.Add(new SemanticStatement.Assign(
                            clearTarget,
                            UnifiedMemoryFacts.BuildZeroOrDefaultForType(clearTarget.Type, lookup, context, opEv),
                            stmt.Evidence));
                        folded++;
                        changed = true;
                        continue;
                    }

                    if (isCopyOp
                        && TryResolveBlockCopyLvalue(opDst, (int)opBytes, definitions, cursors, lookup, context, pointerSize, opEv, out var dstTarget)
                        && TryResolveBlockCopySourceValue(opSrcOrFill, dstTarget.Type, (int)opBytes, definitions, cursors, lookup, context, pointerSize, opEv, out var srcVal))
                    {
                        // 在拷贝时刻绑定不可变快照局部，防止后续语句对源槽/字段的原地修改穿透到已拷贝副本（FrameValueTransferTests）！
                        if (srcVal is not SemanticExpression.Constant)
                        {
                            var snap = new SemanticExpression.Local(nextLocal++, null, dstTarget.Type, stmt.Evidence);
                            output.Add(new SemanticStatement.Assign(snap, srcVal, stmt.Evidence));
                            output.Add(new SemanticStatement.Assign(dstTarget, snap, stmt.Evidence));
                        }
                        else
                        {
                            output.Add(new SemanticStatement.Assign(dstTarget, srcVal, stmt.Evidence));
                        }

                        folded++;
                        changed = true;
                        continue;
                    }
                }

                output.Add(stmt);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = output.ToImmutable() };
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static bool TryExtractBlockFillOrCopy(
        SemanticStatement stmt,
        out bool isCopy,
        out SemanticExpression dstAddr,
        out SemanticExpression srcOrFill,
        out SemanticExpression byteLen,
        out EvidenceSet evidence)
    {
        isCopy = false;
        dstAddr = default!;
        srcOrFill = default!;
        byteLen = default!;
        evidence = default;

        if (stmt is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: ("call.memset" or "memset" or "Unsafe.InitBlock" or "Unsafe.InitBlockUnaligned"
                        or "call.memcpy" or "memcpy" or "call.memmove" or "memmove" or "Unsafe.CopyBlock" or "Unsafe.CopyBlockUnaligned") and var intrName,
                    Arguments: [var ia0, var ia1, var ia2]
                } intr
            })
        {
            isCopy = intrName is "call.memcpy" or "memcpy" or "call.memmove" or "memmove" or "Unsafe.CopyBlock" or "Unsafe.CopyBlockUnaligned";
            dstAddr = ia0;
            srcOrFill = ia1;
            byteLen = ia2;
            evidence = intr.Evidence;
            return true;
        }

        if (stmt is SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    Method: { Name: ("InitBlock" or "InitBlockUnaligned" or "CopyBlock" or "CopyBlockUnaligned" or "memset" or "memcpy" or "memmove") and var mName },
                    Receiver: null,
                    Arguments: [var ca0, var ca1, var ca2]
                } call
            })
        {
            isCopy = mName is "CopyBlock" or "CopyBlockUnaligned" or "memcpy" or "memmove";
            dstAddr = ca0;
            srcOrFill = ca1;
            byteLen = ca2;
            evidence = call.Evidence;
            return true;
        }

        return false;
    }

    private static bool TryResolveBlockCopyLvalue(
        SemanticExpression addrExpr,
        int byteCount,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        EvidenceSet evidence,
        out SemanticExpression lvalue)
    {
        lvalue = default!;
        var peeled = JointAnalysisState.PeelAddressCasts(addrExpr);
        if (peeled is SemanticExpression.AddressOf { Target: var directTarget }
            && UnifiedMemoryFacts.FieldByteWidth(directTarget.Type, lookup, context, pointerSize) == byteCount)
        {
            lvalue = directTarget;
            return true;
        }

        if (peeled is SemanticExpression.Local or SemanticExpression.Parameter
            && peeled.Type is TypeConstraint.ManagedValue { Type: var vt }
            && lookup.UnboxedInstanceSize(vt, context) == byteCount)
        {
            lvalue = peeled;
            return true;
        }

        if (peeled is SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef { Type: { } refVt } } byRefParam
            && lookup.UnboxedInstanceSize(refVt, context) == byteCount)
        {
            lvalue = byRefParam with { Type = new TypeConstraint.ManagedValue(refVt, byRefParam.Evidence) };
            return true;
        }

        if (ArrayAddressing.TrySlot(
                peeled,
                0,
                definitions,
                lookup,
                context,
                out var arr,
                out var idx,
                out var fieldOff,
                out var elemType,
                cursors)
            && fieldOff == 0
            && UnifiedMemoryFacts.FieldByteWidth(elemType, lookup, context, pointerSize) == byteCount)
        {
            lvalue = new SemanticExpression.ArrayElement(arr, idx, elemType, evidence);
            return true;
        }

        if (UnifiedMemoryFacts.TryAddress(peeled, out var owner, out var offset)
            && owner.Type is TypeConstraint.ManagedReference { Type: { } clsKey }
            && InstanceOffsetFields.Resolve(clsKey, offset, owner, lookup, context, evidence) is { } fieldExpr
            && UnifiedMemoryFacts.FieldByteWidth(fieldExpr.Type, lookup, context, pointerSize) == byteCount)
        {
            lvalue = fieldExpr;
            return true;
        }

        return false;
    }

    private static bool TryResolveBlockCopySourceValue(
        SemanticExpression srcAddr,
        TypeConstraint expectedType,
        int byteCount,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        EvidenceSet evidence,
        out SemanticExpression value)
    {
        if (TryResolveBlockCopyLvalue(srcAddr, byteCount, definitions, cursors, lookup, context, pointerSize, evidence, out value)
            && AccessPathTyping.Fits(value.Type, expectedType, pointerSize))
        {
            return true;
        }

        var peeled = JointAnalysisState.PeelAddressCasts(srcAddr);
        if (peeled is SemanticExpression.Local loc
            && definitions.TryGetValue(loc.Id, out var def)
            && TryResolveBlockCopyLvalue(def, byteCount, definitions, cursors, lookup, context, pointerSize, evidence, out value)
            && AccessPathTyping.Fits(value.Type, expectedType, pointerSize))
        {
            return true;
        }

        value = default!;
        return false;
    }

    /// <summary>
    /// 基于 <see cref="BytePartitionedMemorySsa"/> 与 <see cref="PartitionByteStoreMap"/>（<c>O(S log S)</c>）的统一栈槽转发与拷贝传播。
    /// </summary>
    public static (SemanticMethod Method, int Folded) ForwardStackSlots(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null,
        bool boundHandedOutReads = false,
        IReadOnlyDictionary<int, long>? ownReadFloors = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        _ = boundHandedOutReads;
        _ = ownReadFloors;
        return JointMemoryAndFrameSolver.Apply(method, fields, fields as IAbiLayoutClassifier);
    }

    public static (SemanticMethod Method, int Folded) PropagateFrameCopies(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null,
        bool forwardOnly = false,
        bool dropDeadStores = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var (forwarded, foldCount) = JointMemoryAndFrameSolver.Apply(method, fields, fields as IAbiLayoutClassifier);
        var current = forwarded;
        if (!forwardOnly && dropDeadStores && foldCount > 0)
        {
            var cleaned = DeadFrameStoreElimination.Apply(current, includeRawFrameStores: Analysis.Origins.OriginScope.Current is null);
            if (!ReferenceEquals(cleaned, current))
            {
                current = cleaned;
                foldCount++;
            }
        }

        return (current, foldCount);
    }

    /// <summary>
    /// 基于到达存储生命周期网（<c>LifetimeWeb</c>，纳入正常 CFG 与 LSDA <c>ExceptionSuccessors</c>）隔离的栈帧类型化变量恢复与标量槽提升（<c>SPEC.md §3.4.3</c>）：
    /// 同一物理栈帧偏移在不同生命周期（如正常路径上的 <c>Enumerator</c> 结构体与 <c>catch (Exception e)</c> / <c>finally</c> 槽）拥有互不相交的到达存储网，
    /// 分配彼此独立的局部变量 ID，从根源上杜绝跨生命周期类型串音！
    /// </summary>
    public static (SemanticMethod Method, int Folded) RecoverFrameVariables(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        bool passedByValueOnly = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var current = RemoveStackProtector(method);
        var totalFolded = ReferenceEquals(current, method) ? 0 : 1;

        if (fields is null)
        {
            return (current, totalFolded);
        }

        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(current, fields);
        var context = current.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(current);

        // 第 0a 步：将跨分支汇合后仅作只读基元值类型接收者（如 `(sp+8 / sp+12).ToString()`）或大值类型按值调用实参（如 `AddSegment(sp+64 / sp+352)`）的 φ 帧指针前移回各分支末尾求值
        var (phiFrameSplit, phiFrameCount) = SymbolicAddressLattice.SplitPhiFrameValueUses(current, fields, context, pointerSize);
        if (phiFrameCount > 0)
        {
            current = phiFrameSplit;
            totalFolded += phiFrameCount;
            definitions = SemanticDefinitions.Collect(current);
        }

        // 第 0b 步：在类型化生命周期网构建前，先把 8B `stp wA, wB` (`abi.pair-stride=4` / `AccessWidth == 8`) 等窄对栈写及覆写窄子槽的宽零写做精确拆分
        var preSplitCount = 0;
        var preSplit = SplitWideZeroAndPackedPairFrameStores(current, definitions, pointerSize, ref preSplitCount);
        if (preSplitCount > 0)
        {
            current = preSplit;
            totalFolded += preSplitCount;
            definitions = SemanticDefinitions.Collect(current);
        }

        // 第 1 步：收窄单用途 `(Scalar)load.compound(frameAddr)` 为精确标量宽读，避免 16B 宽读锁死相邻独立栈槽
        var (narrowed, narrowCount) = NarrowSingleUseFrameCompoundLoads(current, definitions, pointerSize);
        if (narrowCount > 0)
        {
            current = narrowed;
            totalFolded += narrowCount;
            definitions = SemanticDefinitions.Collect(current);
        }

        // 第 2 步：收集全方法规范栈帧槽上的类型化证据（sret / byref / 值类型 this / 按值传大结构体 / CopyBlock 帧间传播 / 整颗读写）并按 CFG+异常边生命周期网隔离
        for (var webPass = 0; webPass < 3; webPass++)
        {
            if (webPass > 0 && !HasRemainingFrameBlockCopy(current, definitions, pointerSize))
            {
                break;
            }

            var (recovered, recCount) = RecoverTypedFrameLifetimeWebs(current, fields, context, definitions, pointerSize, passedByValueOnly);
            if (recCount <= 0)
            {
                break;
            }

            current = recovered;
            totalFolded += recCount;
            definitions = SemanticDefinitions.Collect(current);
        }

        if (!passedByValueOnly)
        {
            var promoted = 0;
            var afterPromote = PromoteScalarAndStructFrameSlots(current, ref promoted, fields, fields as IAbiLayoutClassifier);
            if (promoted > 0)
            {
                current = afterPromote;
                totalFolded += promoted;
            }
        }

        return (current, totalFolded);
    }
}
