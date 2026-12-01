using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 维度 7 并发原语、异步异常重抛与 P/Invoke 封送包装识别：
/// <list type="bullet">
/// <item>ARM64 内联 LSE 原子指令（<c>arm64.cas*</c> / <c>arm64.ldadd*</c> / <c>arm64.swp*</c> / <c>arm64.ldclr*</c> / <c>arm64.ldset*</c>）
/// 还原为标准 <c>System.Threading.Interlocked</c> 调用（<c>CompareExchange</c> / <c>Add</c> / <c>Exchange</c> / <c>And</c> / <c>Or</c>）。</item>
/// <item>C# async <c>catch</c>/<c>finally</c> 中 Roslyn 生成的 <c>ExceptionDispatchInfo.Capture(ex).Throw()</c>
/// 还原为可追踪的重抛语义。</item>
/// <item>识别 IL2CPP 生成的 P/Invoke 封送包装体（<c>il2cpp_codegen_marshal_*</c> / <c>il2cpp_codegen_pinvoke_*</c>），
/// 供导出层结合 <c>[DllImport]</c> 元数据输出干净的 <c>extern</c> 声明。</item>
/// </list>
/// </summary>
public static class ConcurrencyAndPInvokeFolding
{
    private static readonly TypeKey InterlockedType = new("mscorlib.dll", "System.Threading", "Interlocked");
    private static readonly TypeKey VolatileType = new("mscorlib.dll", "System.Threading", "Volatile");

    public static SemanticMethod Apply(
        SemanticMethod method,
        out int folded,
        IInstanceFieldLookup? lookup = null,
        IMethodDeclarationLookup? methodLookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        folded = 0;

        // 0. 先折 ARMv8.0 LL/SC 独占重试循环（ldaxr/ldxr + stlxr/stxr + cbnz 重试 -> Interlocked.*）
        method = FoldExclusiveLlScLoops(method, ref folded, lookup);

        AccessPathFacts? facts = null;
        AddressEvaluator? evaluator = null;
        AccessPathResolver? resolver = null;
        if (lookup is not null
            && method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All)
                .Any(node => node is SemanticExpression.RuntimeIntrinsic { Name: var n } && n.StartsWith("arm64.", StringComparison.Ordinal)))
        {
            facts = new AccessPathFacts(method);
            evaluator = new AddressEvaluator(facts);
            resolver = new AccessPathResolver(lookup, method.Method.DeclaringType) { Definition = facts.SingleDefinition };
        }

        var nextLocal = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;

        var rewritten = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            List<SemanticStatement>? outStmts = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (evaluator is not null)
                {
                    evaluator.Use = (block.Id, i);
                    evaluator.Statement = stmt;
                }

                // 1. 内联 ARM64 LSE 原子指令 / Volatile 指令 -> System.Threading.Interlocked.* / Volatile.*
                // 注：保留 ExceptionDispatchInfo.Capture(ex).Throw() 原样，绝不改写成在 catch 外非法的裸 `throw;`。
                if (stmt is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic topIntrinsic } exprStmt
                    && TryLowerAtomicIntrinsic(topIntrinsic, resultDiscarded: true, evaluator, resolver, methodLookup, hoisted: null, ref nextLocal) is { } topLowered)
                {
                    outStmts ??= [.. block.Statements.Take(i)];
                    outStmts.Add(exprStmt with { Value = topLowered });
                    folded++;
                    continue;
                }

                var localCount = 0;
                List<SemanticStatement>? hoisted = null;
                var mapped = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic intrinsic
                        && TryLowerAtomicIntrinsic(intrinsic, resultDiscarded: false, evaluator, resolver, methodLookup, hoisted ??= [], ref nextLocal) is { } interlockedExpr)
                    {
                        localCount++;
                        return interlockedExpr;
                    }

                    return expr;
                });
                if (localCount > 0)
                {
                    outStmts ??= [.. block.Statements.Take(i)];
                    if (hoisted is { Count: > 0 })
                    {
                        outStmts.AddRange(hoisted);
                    }

                    outStmts.Add(mapped);
                    folded += localCount;
                }
                else
                {
                    outStmts?.Add(stmt);
                }
            }

            rewritten.Add(outStmts is null ? block : block with { Statements = [.. outStmts] });
        }

        if (folded == 0)
        {
            return method;
        }

        var result = AccessPathFolding.WithBlocks(method, rewritten);
        return SimplifyLdAddPlusDelta(result);
    }

    /// <summary>
    /// 判断该方法体是否纯粹是 IL2CPP 为 <c>[DllImport]</c> 生成的 P/Invoke 封送包装桩
    /// （仅含封送/反封送 helper 调用、本机入口调用与返回值转换，无用户托管字段写/分配/一般托管调用）。
    /// </summary>
    public static bool IsPInvokeMarshalingWrapper(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var sawMarshal = false;
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                // 纯封送桩不会直接写用户托管字段/数组元素。
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement })
                {
                    return false;
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    switch (expr)
                    {
                        case SemanticExpression.NewObject
                            or SemanticExpression.NewArray
                            or SemanticExpression.Await
                            or SemanticExpression.Lambda:
                            return false;
                        case SemanticExpression.RuntimeIntrinsic { Name: var name }
                            when name.Contains("marshal", StringComparison.OrdinalIgnoreCase)
                                || name.Contains("pinvoke", StringComparison.OrdinalIgnoreCase)
                                || name.Contains("il2cpp_codegen_get_marshal", StringComparison.OrdinalIgnoreCase):
                            sawMarshal = true;
                            break;
                        case SemanticExpression.Call { DisplayName: var callName } call:
                            if (callName.Contains("il2cpp_codegen_marshal", StringComparison.OrdinalIgnoreCase)
                                || callName.Contains("il2cpp_codegen_pinvoke", StringComparison.OrdinalIgnoreCase)
                                || call.Method?.DeclaringType is { Namespace: "System.Runtime.InteropServices", Name: "Marshal" or "SafeHandle" or "GCHandle" })
                            {
                                sawMarshal = true;
                            }
                            else
                            {
                                // 含有一般用户托管方法调用，不是纯 P/Invoke 包装桩。
                                return false;
                            }

                            break;
                    }
                }
            }
        }

        return sawMarshal;
    }

    private static SemanticExpression? TryLowerAtomicIntrinsic(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        bool resultDiscarded,
        AddressEvaluator? evaluator,
        AccessPathResolver? resolver,
        IMethodDeclarationLookup? methodLookup,
        List<SemanticStatement>? hoisted,
        ref int nextLocal)
    {
        var name = intrinsic.Name;
        if (!name.StartsWith("arm64.", StringComparison.Ordinal))
        {
            return null;
        }

        var stem = name["arm64.".Length..];
        var ev = intrinsic.Evidence;

        // cas / casa / casl / casal: (comparand, newValue, address) -> Interlocked.CompareExchange(ref location, newValue, comparand)
        if (IsWordAtomicStem(stem, "cas")
            && intrinsic.Arguments is [var comparand, var newValue, var casAddr]
            && IsNetStandardInterlockedType(intrinsic.Type, allowFloatAndRef: true))
        {
            var location = MakeByRefLocation(casAddr, intrinsic.Type, ev, evaluator, resolver);
            return new SemanticExpression.Call(
                new MethodKey(InterlockedType, "CompareExchange"),
                "Interlocked.CompareExchange",
                null,
                [location, newValue, comparand],
                CallDispatch.Direct,
                intrinsic.Type,
                ev,
                [new TypeConstraint.ManagedByRef(ManagedArrayType.KeyOf(intrinsic.Type), ev), intrinsic.Type, intrinsic.Type]);
        }

        // ldadd* 返回修改前的旧值，而 C# Interlocked.Add(ref location, delta) 返回修改后的新值（old + delta）：
        // 结果被抛弃（或 stadd* 仅存储形式）直接发 Interlocked.Add(ref location, delta)；
        // 结果被读取时若 delta 含副作用/调用则先提升到临时局部再发 `Interlocked.Add(ref location, tmp) - tmp`，绝不重复求值 delta。
        if ((IsWordAtomicStem(stem, "ldadd") || IsWordAtomicStem(stem, "stadd"))
            && intrinsic.Arguments is [var delta, var addAddr]
            && IsNetStandardInterlockedType(intrinsic.Type, allowFloatAndRef: false))
        {
            var isStoreOnly = stem.StartsWith("stadd", StringComparison.Ordinal);
            var deltaExpr = delta;
            if (!resultDiscarded && !isStoreOnly && !IsPureAtomicOperand(delta))
            {
                if (hoisted is null)
                {
                    return null;
                }

                var temp = new SemanticExpression.Local(nextLocal++, null, delta.Type is TypeConstraint.Unknown ? intrinsic.Type : delta.Type, ev);
                hoisted.Add(new SemanticStatement.Assign(temp, delta, ev));
                deltaExpr = temp;
            }

            var location = MakeByRefLocation(addAddr, intrinsic.Type, ev, evaluator, resolver);
            var addCall = new SemanticExpression.Call(
                new MethodKey(InterlockedType, "Add"),
                "Interlocked.Add",
                null,
                [location, deltaExpr],
                CallDispatch.Direct,
                intrinsic.Type,
                ev,
                [new TypeConstraint.ManagedByRef(ManagedArrayType.KeyOf(intrinsic.Type), ev), intrinsic.Type]);
            if (resultDiscarded || isStoreOnly)
            {
                return addCall;
            }

            return new SemanticExpression.Binary("-", addCall, deltaExpr, intrinsic.Type, ev);
        }

        // swp / swpa / swpl / swpal: (newValue, address) -> Interlocked.Exchange(ref location, newValue)
        if (IsWordAtomicStem(stem, "swp")
            && intrinsic.Arguments is [var swpVal, var swpAddr]
            && IsNetStandardInterlockedType(intrinsic.Type, allowFloatAndRef: true))
        {
            var location = MakeByRefLocation(swpAddr, intrinsic.Type, ev, evaluator, resolver);
            return new SemanticExpression.Call(
                new MethodKey(InterlockedType, "Exchange"),
                "Interlocked.Exchange",
                null,
                [location, swpVal],
                CallDispatch.Direct,
                intrinsic.Type,
                ev,
                [new TypeConstraint.ManagedByRef(ManagedArrayType.KeyOf(intrinsic.Type), ev), intrinsic.Type]);
        }

        // ldclr* / stclr* -> Interlocked.And(ref location, ~mask)；ldset* / stset* -> Interlocked.Or(ref location, mask)
        // 仅当目标运行时元数据声明了 .NET 5+ 的 Interlocked.And / Interlocked.Or 时发射，避免 netstandard2.1 编译失败。
        if ((IsWordAtomicStem(stem, "ldclr") || IsWordAtomicStem(stem, "stclr")
                || IsWordAtomicStem(stem, "ldset") || IsWordAtomicStem(stem, "stset"))
            && intrinsic.Arguments is [var bitMask, var bitAddr]
            && IsNetStandardInterlockedType(intrinsic.Type, allowFloatAndRef: false)
            && methodLookup is not null)
        {
            var isClear = stem.Contains("clr", StringComparison.Ordinal);
            var methodName = isClear ? "And" : "Or";
            var byRefType = new TypeConstraint.ManagedByRef(ManagedArrayType.KeyOf(intrinsic.Type), ev);
            if (methodLookup.DeclaresMethod(InterlockedType, methodName, isStatic: true, [byRefType, intrinsic.Type]))
            {
                var location = MakeByRefLocation(bitAddr, intrinsic.Type, ev, evaluator, resolver);
                var rhs = isClear
                    ? (SemanticExpression)new SemanticExpression.Unary("~", bitMask, intrinsic.Type, ev)
                    : bitMask;
                return new SemanticExpression.Call(
                    new MethodKey(InterlockedType, methodName),
                    $"Interlocked.{methodName}",
                    null,
                    [location, rhs],
                    CallDispatch.Direct,
                    intrinsic.Type,
                    ev,
                    [byRefType, intrinsic.Type]);
            }
        }

        // ldar / ldapr -> Volatile.Read(ref location), stlr -> Volatile.Write(ref location, value)
        // 仅对 System.Threading.Volatile 实际支持的类型（引用类型、基元数值/bool、指针）发射，避免对枚举或自定义结构体引发 CS1503。
        if ((stem is "ldar" or "ldarb" or "ldarh" or "ldapr" or "ldaprb" or "ldaprh")
            && intrinsic.Arguments is [var acquireAddr]
            && IsSupportedVolatileType(intrinsic.Type))
        {
            var location = MakeByRefLocation(acquireAddr, intrinsic.Type, ev, evaluator, resolver);
            return new SemanticExpression.Call(
                new MethodKey(VolatileType, "Read"),
                "Volatile.Read",
                null,
                [location],
                CallDispatch.Direct,
                intrinsic.Type,
                ev,
                [new TypeConstraint.ManagedByRef(ManagedArrayType.KeyOf(intrinsic.Type), ev)]);
        }

        if ((stem is "stlr" or "stlrb" or "stlrh")
            && intrinsic.Arguments is [var releaseVal, var releaseAddr])
        {
            var valType = releaseVal.Type is not TypeConstraint.Unknown ? releaseVal.Type : intrinsic.Type;
            if (!IsSupportedVolatileType(valType))
            {
                return null;
            }

            var location = MakeByRefLocation(releaseAddr, valType, ev, evaluator, resolver);
            return new SemanticExpression.Call(
                new MethodKey(VolatileType, "Write"),
                "Volatile.Write",
                null,
                [location, releaseVal],
                CallDispatch.Direct,
                new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "Void"), ev),
                ev,
                [new TypeConstraint.ManagedByRef(ManagedArrayType.KeyOf(valType), ev), valType]);
        }

        return null;
    }

    private static bool IsPureAtomicOperand(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Constant => true,
        SemanticExpression.Local => true,
        SemanticExpression.Parameter => true,
        SemanticExpression.Unary unary => IsPureAtomicOperand(unary.Operand),
        SemanticExpression.Binary binary => IsPureAtomicOperand(binary.Left) && IsPureAtomicOperand(binary.Right),
        _ => false
    };

    private static bool IsSupportedVolatileType(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference => true,
        TypeConstraint.NativePointer => true,
        TypeConstraint.Integer { Width: 1 or 8 or 16 or 32 or 64 } => true,
        TypeConstraint.Float { Width: 32 or 64 } => true,
        _ => false
    };

    /// <summary>
    /// 识别 ARMv8.0 LL/SC 独占重试循环并还原为标准 <c>System.Threading.Interlocked</c>：
    /// <list type="bullet">
    /// <item>单块 RMW 自循环：<c>old = *addr; next = op(old, rhs); status = stlxr/stxr(next, addr); if (status != 0) goto self else exit</c>
    /// → <c>Interlocked.Add</c> / <c>And</c> / <c>Or</c> / <c>Exchange</c>；</item>
    /// <item>两块 CAS 重试循环：<c>H: old = *addr; if (old != comparand) goto exit else S; S: status = stlxr/stxr(newVal, addr); if (status != 0) goto H else exit</c>
    /// → <c>old = Interlocked.CompareExchange(ref *addr, newVal, comparand); goto exit</c>。</item>
    /// </list>
    /// </summary>
    private static SemanticMethod FoldExclusiveLlScLoops(SemanticMethod method, ref int folded, IInstanceFieldLookup? lookup = null)
    {
        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var cfg = SemanticCfg.Build(method);
        var replacements = new Dictionary<int, SemanticBlock>();
        var eliminated = new HashSet<int>();

        foreach (var block in method.Blocks)
        {
            if (eliminated.Contains(block.Id) || replacements.ContainsKey(block.Id))
            {
                continue;
            }

            // 1. 两块 CAS 循环：H 读旧值并比较 comparand，S 执行 stlxr/stxr 并按 status!=0 回跳 H
            if (TryMatchTwoBlockCasLoop(block, blocksById, cfg, out var storeBlockId, out var casBlock))
            {
                replacements[block.Id] = casBlock;
                eliminated.Add(storeBlockId);
                folded++;
                continue;
            }

            // 2. 单块 RMW 自循环：同块读旧值 -> 计算新值 -> stlxr/stxr -> status!=0 回跳自身
            if (TryMatchSingleBlockRmwLoop(block, out var rmwBlock))
            {
                replacements[block.Id] = rmwBlock;
                folded++;
            }
        }

        if (replacements.Count == 0)
        {
            return method;
        }

        var nextBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            if (eliminated.Contains(block.Id))
            {
                continue;
            }

            nextBlocks.Add(replacements.TryGetValue(block.Id, out var updated) ? updated : block);
        }

        return AccessPathFolding.WithBlocks(method, nextBlocks);
    }

    private static bool TryMatchTwoBlockCasLoop(
        SemanticBlock header,
        Dictionary<int, SemanticBlock> blocksById,
        SemanticCfg cfg,
        out int storeBlockId,
        out SemanticBlock rewrittenHeader)
    {
        storeBlockId = -1;
        rewrittenHeader = null!;
        if (header.Statements.Length < 2
            || header.Statements[^1] is not SemanticStatement.ConditionalBranch headerBranch)
        {
            return false;
        }

        // 在 header 里寻找最后一条对内存的加载 `old = load(addr)`（含 ldaxr/ldxr intrinsic 或 Dereference/Field/ArrayElement）
        var loadIdx = -1;
        SemanticExpression.Local? oldLocal = null;
        SemanticExpression? loadAddr = null;
        for (var i = header.Statements.Length - 2; i >= 0; i--)
        {
            if (TryExtractExclusiveLoad(header.Statements[i], out var loaded, out var addr))
            {
                loadIdx = i;
                oldLocal = loaded;
                loadAddr = addr;
                break;
            }
        }

        if (loadIdx < 0 || oldLocal is null || loadAddr is null)
        {
            return false;
        }

        // header 末尾条件：比较 old == comparand（相等进 storeBlock，不等跳 exitBlock）
        if (!TryExtractEqualityBranch(headerBranch, oldLocal.Id, out var comparand, out var equalBlockId, out var exitBlockId))
        {
            return false;
        }

        if (equalBlockId == header.Id || !blocksById.TryGetValue(equalBlockId, out var storeBlock))
        {
            return false;
        }

        // storeBlock 即将被并入并删除：必须确认其唯一前驱是 header（且无异常边或入口直接进入），避免制造悬空跳转！
        if (cfg.EntryBlockId == storeBlock.Id
            || cfg.PredecessorsOf(storeBlock.Id) is not [var solePred]
            || solePred != header.Id)
        {
            return false;
        }

        // storeBlock 仅含 `status = stlxr/stxr(newVal, addr)` + `if (status != 0) goto header else exitBlock`
        if (!TryExtractExclusiveStoreBlock(storeBlock, header.Id, exitBlockId, loadAddr, out var newValue, out var ev))
        {
            return false;
        }

        // header 中 loadIdx 之前的前缀语句原本在每次 CAS 重试都会执行；
        // 折叠为单次 Interlocked.CompareExchange 后只会执行一次，因此只允许无副作用、不依赖 oldLocal 的纯计算前缀。
        for (var i = 0; i < loadIdx; i++)
        {
            var pre = header.Statements[i];
            if (pre is not SemanticStatement.Assign { Target: SemanticExpression.Local preTarget, Value: var preVal }
                || preTarget.Id == oldLocal.Id
                || SemanticSubstitution.Writes(preVal)
                || SemanticExpressionWalk.All(preVal).Any(node => node is SemanticExpression.Local { Id: var id } && id == oldLocal.Id))
            {
                return false;
            }
        }

        // 检查 loadIdx 与 headerBranch 之间的所有中间语句：绝不可静默丢弃！
        // 仅允许纯计算 comparand/newValue 的无副作用局部赋值（不读写 oldLocal、不写内存/调用），并保留在 casCall 之前。
        var middleStatements = new List<SemanticStatement>();
        for (var i = loadIdx + 1; i < header.Statements.Length - 1; i++)
        {
            var mid = header.Statements[i];
            if (mid is not SemanticStatement.Assign { Target: SemanticExpression.Local midTarget, Value: var midVal }
                || midTarget.Id == oldLocal.Id
                || SemanticExpressionWalk.All(midVal).Any(node =>
                    node is SemanticExpression.Local { Id: var id } && id == oldLocal.Id
                    || node is SemanticExpression.Call
                    || node is SemanticExpression.NewObject
                    || node is SemanticExpression.NewArray
                    || node is SemanticExpression.Await
                    || node is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }))
            {
                return false;
            }

            middleStatements.Add(mid);
        }

        var valueType = oldLocal.Type is not TypeConstraint.Unknown ? oldLocal.Type : newValue.Type;
        if (!IsNetStandardInterlockedType(valueType, allowFloatAndRef: true))
        {
            return false;
        }

        var location = MakeByRefLocation(loadAddr, valueType, ev);
        var casCall = new SemanticExpression.Call(
            new MethodKey(InterlockedType, "CompareExchange"),
            "Interlocked.CompareExchange",
            null,
            [location, newValue, comparand],
            CallDispatch.Direct,
            valueType,
            ev,
            [new TypeConstraint.ManagedByRef(ManagedArrayType.KeyOf(valueType), ev), valueType, valueType]);

        var prefix = header.Statements.Take(loadIdx).ToList();
        prefix.AddRange(middleStatements);
        prefix.Add(new SemanticStatement.Assign(oldLocal, casCall, ev));
        prefix.Add(new SemanticStatement.Branch(exitBlockId, headerBranch.Evidence));
        storeBlockId = storeBlock.Id;
        rewrittenHeader = header with { Statements = [.. prefix] };
        return true;
    }

    private static bool IsNetStandardInterlockedType(TypeConstraint type, bool allowFloatAndRef) =>
        type switch
        {
            TypeConstraint.Integer { Width: 32 or 64, Signedness: not Signedness.Unsigned } => true,
            TypeConstraint.Float { Width: 32 or 64 } => allowFloatAndRef,
            TypeConstraint.ManagedReference => allowFloatAndRef,
            TypeConstraint.Unknown => true,
            _ => false
        };

    private static bool TryMatchSingleBlockRmwLoop(SemanticBlock block, out SemanticBlock rewritten)
    {
        rewritten = null!;
        if (block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.ConditionalBranch branch)
        {
            return false;
        }

        // 末尾条件必须为 status != 0 回跳 block.Id，否则跳 exitBlock
        var stxrIdx = -1;
        SemanticExpression.Local? statusLocal = null;
        SemanticExpression? storeVal = null;
        SemanticExpression? storeAddr = null;
        EvidenceSet storeEv = default!;
        for (var i = block.Statements.Length - 2; i >= 0; i--)
        {
            if (TryExtractExclusiveStore(block.Statements[i], out var status, out var val, out var addr, out var ev))
            {
                stxrIdx = i;
                statusLocal = status;
                storeVal = val;
                storeAddr = addr;
                storeEv = ev;
                break;
            }
        }

        if (stxrIdx < 0 || statusLocal is null || storeVal is null || storeAddr is null)
        {
            return false;
        }

        if (!TryExtractRetryBranch(branch, statusLocal.Id, block.Id, out var exitBlockId))
        {
            return false;
        }

        // 向上寻找配对的加载 `old = load(addr)`（地址结构相同）
        var loadIdx = -1;
        SemanticExpression.Local? oldLocal = null;
        for (var i = stxrIdx - 1; i >= 0; i--)
        {
            if (TryExtractExclusiveLoad(block.Statements[i], out var loaded, out var addr)
                && SameAddress(addr, storeAddr))
            {
                loadIdx = i;
                oldLocal = loaded;
                break;
            }
        }

        if (loadIdx < 0 || oldLocal is null)
        {
            return false;
        }

        // 将 loadIdx+1 .. stxrIdx-1 的局部定义代换到 storeVal 中，识别运算种类。
        var localDefs = new Dictionary<int, SemanticExpression>();
        for (var i = loadIdx + 1; i < stxrIdx; i++)
        {
            if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local mid, Value: var midVal })
            {
                var expanded = SemanticExpressionMap.Map(midVal, node =>
                    node is SemanticExpression.Local l && localDefs.TryGetValue(l.Id, out var d) ? d : node);
                localDefs[mid.Id] = expanded;
            }
            else
            {
                return false;
            }
        }

        var computed = SemanticExpressionMap.Map(storeVal, node =>
            node is SemanticExpression.Local l && localDefs.TryGetValue(l.Id, out var d) ? d : node);
        var valueType = oldLocal.Type is not TypeConstraint.Unknown ? oldLocal.Type : computed.Type;
        var location = MakeByRefLocation(storeAddr, valueType, storeEv);
        var byRefParam = new TypeConstraint.ManagedByRef(ManagedArrayType.KeyOf(valueType), storeEv);

        SemanticExpression? lowered = null;
        if (!MentionsLocal(computed, oldLocal.Id))
        {
            lowered = new SemanticExpression.Call(
                new MethodKey(InterlockedType, "Exchange"),
                "Interlocked.Exchange",
                null,
                [location, computed],
                CallDispatch.Direct,
                valueType,
                storeEv,
                [byRefParam, valueType]);
        }
        else if (computed is SemanticExpression.Binary { Operator: "+" or "add", Left: var addL, Right: var addR })
        {
            SemanticExpression? delta = addL is SemanticExpression.Local al && al.Id == oldLocal.Id && !MentionsLocal(addR, oldLocal.Id)
                ? addR
                : addR is SemanticExpression.Local ar && ar.Id == oldLocal.Id && !MentionsLocal(addL, oldLocal.Id)
                    ? addL
                    : null;
            if (delta is not null)
            {
                var addCall = new SemanticExpression.Call(
                    new MethodKey(InterlockedType, "Add"),
                    "Interlocked.Add",
                    null,
                    [location, delta],
                    CallDispatch.Direct,
                    valueType,
                    storeEv,
                    [byRefParam, valueType]);
                lowered = new SemanticExpression.Binary("-", addCall, delta, valueType, storeEv);
            }
        }
        else if (computed is SemanticExpression.Binary { Operator: "-" or "sub", Left: SemanticExpression.Local subL, Right: var subR }
            && subL.Id == oldLocal.Id && !MentionsLocal(subR, oldLocal.Id))
        {
            var negDelta = new SemanticExpression.Unary("-", subR, valueType, storeEv);
            var addCall = new SemanticExpression.Call(
                new MethodKey(InterlockedType, "Add"),
                "Interlocked.Add",
                null,
                [location, negDelta],
                CallDispatch.Direct,
                valueType,
                storeEv,
                [byRefParam, valueType]);
            lowered = new SemanticExpression.Binary("+", addCall, subR, valueType, storeEv);
        }
        // 注：netstandard2.1（Unity）不存在 Interlocked.And / Interlocked.Or（.NET 5+ 新增），
        // LL/SC 位运算自旋环不得发射 Interlocked.And / Interlocked.Or。
        if (lowered is null)
        {
            return false;
        }

        var stmts = block.Statements.Take(loadIdx).ToList();
        stmts.Add(new SemanticStatement.Assign(oldLocal, lowered, storeEv));
        // 若中间计算局部（如 `newVal = old + 1`）在循环外还被读（例如返回新值），保留其按 oldLocal 的等价计算。
        for (var i = loadIdx + 1; i < stxrIdx; i++)
        {
            stmts.Add(block.Statements[i]);
        }

        stmts.Add(new SemanticStatement.Branch(exitBlockId, branch.Evidence));
        rewritten = block with { Statements = [.. stmts] };
        return true;
    }

    private static bool TryExtractExclusiveLoad(
        SemanticStatement statement,
        out SemanticExpression.Local target,
        out SemanticExpression address)
    {
        target = null!;
        address = null!;
        if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
        {
            return false;
        }

        switch (value)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var addr] }
                when name.StartsWith("arm64.ldaxr", StringComparison.Ordinal) || name.StartsWith("arm64.ldxr", StringComparison.Ordinal):
                target = local;
                address = addr;
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var rawPtr] }:
                target = local;
                address = rawPtr;
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var rawPtr2, var rawOff] }
                when SemanticConstants.TryInt64(rawOff, out var off) && off == 0:
                target = local;
                address = rawPtr2;
                return true;
            case SemanticExpression.Dereference { Pointer: var ptr }:
                target = local;
                address = ptr;
                return true;
            case SemanticExpression.Field or SemanticExpression.ArrayElement:
                target = local;
                address = value;
                return true;
            default:
                return false;
        }
    }

    private static bool TryExtractExclusiveStore(
        SemanticStatement statement,
        out SemanticExpression.Local status,
        out SemanticExpression value,
        out SemanticExpression address,
        out EvidenceSet evidence)
    {
        status = null!;
        value = null!;
        address = null!;
        evidence = EvidenceSet.Empty;
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local statusLoc,
                Value: SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var val, var addr] } intrinsic
            }
            && (name is "arm64.stlxr" or "arm64.stxr" or "arm64.stlxrb" or "arm64.stxrb" or "arm64.stlxrh" or "arm64.stxrh"))
        {
            status = statusLoc;
            value = val;
            address = addr;
            evidence = intrinsic.Evidence;
            return true;
        }

        return false;
    }

    private static bool TryExtractExclusiveStoreBlock(
        SemanticBlock storeBlock,
        int retryTargetId,
        int exitBlockId,
        SemanticExpression expectedAddr,
        out SemanticExpression newValue,
        out EvidenceSet evidence)
    {
        newValue = null!;
        evidence = EvidenceSet.Empty;
        if (storeBlock.Statements.Length != 2
            || storeBlock.Statements[1] is not SemanticStatement.ConditionalBranch branch
            || !TryExtractExclusiveStore(storeBlock.Statements[0], out var status, out var val, out var addr, out var ev)
            || !SameAddress(addr, expectedAddr)
            || !TryExtractRetryBranch(branch, status.Id, retryTargetId, out var actualExit)
            || actualExit != exitBlockId)
        {
            return false;
        }

        newValue = val;
        evidence = ev;
        return true;
    }

    private static bool TryExtractRetryBranch(
        SemanticStatement.ConditionalBranch branch,
        int statusLocalId,
        int retryBlockId,
        out int exitBlockId)
    {
        exitBlockId = -1;
        // `if (status != 0) goto retry else exit` 或 `if (status == 0) goto exit else retry` 或 `if (status) goto retry else exit`
        if (branch.Condition is SemanticExpression.Local l && l.Id == statusLocalId && branch.TrueBlock == retryBlockId)
        {
            exitBlockId = branch.FalseBlock;
            return true;
        }

        if (branch.Condition is SemanticExpression.Unary { Operator: "!", Operand: SemanticExpression.Local nl } && nl.Id == statusLocalId && branch.FalseBlock == retryBlockId)
        {
            exitBlockId = branch.TrueBlock;
            return true;
        }

        if (branch.Condition is SemanticExpression.Binary { Operator: ("!=" or "==") and var op, Left: var left, Right: var right })
        {
            var isStatusZero = (left is SemanticExpression.Local ll && ll.Id == statusLocalId && SemanticConstants.TryInt64(right, out var rv) && rv == 0)
                || (right is SemanticExpression.Local rl && rl.Id == statusLocalId && SemanticConstants.TryInt64(left, out var lv) && lv == 0);
            if (!isStatusZero)
            {
                return false;
            }

            if (op == "!=" && branch.TrueBlock == retryBlockId)
            {
                exitBlockId = branch.FalseBlock;
                return true;
            }

            if (op == "==" && branch.FalseBlock == retryBlockId)
            {
                exitBlockId = branch.TrueBlock;
                return true;
            }
        }

        return false;
    }

    private static bool TryExtractEqualityBranch(
        SemanticStatement.ConditionalBranch branch,
        int oldLocalId,
        out SemanticExpression comparand,
        out int equalBlockId,
        out int notEqualBlockId)
    {
        comparand = null!;
        equalBlockId = -1;
        notEqualBlockId = -1;
        if (branch.Condition is not SemanticExpression.Binary { Operator: ("==" or "!=") and var op, Left: var left, Right: var right })
        {
            return false;
        }

        SemanticExpression? other = left is SemanticExpression.Local ll && ll.Id == oldLocalId
            ? right
            : right is SemanticExpression.Local rl && rl.Id == oldLocalId
                ? left
                : null;
        if (other is null || MentionsLocal(other, oldLocalId))
        {
            return false;
        }

        comparand = other;
        equalBlockId = op == "==" ? branch.TrueBlock : branch.FalseBlock;
        notEqualBlockId = op == "==" ? branch.FalseBlock : branch.TrueBlock;
        return true;
    }

    private static bool SameAddress(SemanticExpression left, SemanticExpression right)
    {
        static SemanticExpression UnwrapAddr(SemanticExpression e) =>
            e is SemanticExpression.AddressOf a ? a.Target : e;
        return SemanticDefinitions.StructurallyEqual(UnwrapAddr(left), UnwrapAddr(right));
    }

    private static bool MentionsLocal(SemanticExpression expr, int localId) =>
        SemanticExpressionWalk.All(expr).Any(node => node is SemanticExpression.Local l && l.Id == localId);

    /// <summary>
    /// 化简 Clang 为 <c>Interlocked.Add(ref loc, delta)</c> 生成的「先 <c>ldadd</c> 取旧值、再加回 <c>delta</c>」：
    /// <list type="bullet">
    /// <item>内联形式：<c>(Interlocked.Add(ref loc, d) - d) + d</c> → <c>Interlocked.Add(ref loc, d)</c>；</item>
    /// <item>单次使用局部：<c>old = Interlocked.Add(ref loc, d) - d; ... old + d</c>（<c>old</c> 全方法仅在该加法中使用且 <c>d</c> 为不变项）
    /// → <c>old = Interlocked.Add(ref loc, d); ... old</c>。</item>
    /// </list>
    /// </summary>
    private static SemanticMethod SimplifyLdAddPlusDelta(SemanticMethod method)
    {
        var readCounts = new Dictionary<int, int>();
        var defCounts = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local def })
                {
                    defCounts[def.Id] = defCounts.GetValueOrDefault(def.Id) + 1;
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Local local
                        && !(stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } && ReferenceEquals(target, local)))
                    {
                        readCounts[local.Id] = readCounts.GetValueOrDefault(local.Id) + 1;
                    }
                }
            }
        }

        // 记录单定义、单读的 `old = Interlocked.Add(ref loc, d) - d`（仅常量或未重赋值的参数/局部 delta）。
        var oldAddDefs = new Dictionary<int, (SemanticExpression.Call AddCall, SemanticExpression Delta)>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Binary
                        {
                            Operator: "-",
                            Left: SemanticExpression.Call { Method: { DeclaringType.Name: "Interlocked", Name: "Add" }, Arguments: [_, var addDelta] } addCall,
                            Right: var subDelta
                        }
                    }
                    && defCounts.GetValueOrDefault(target.Id) == 1
                    && readCounts.GetValueOrDefault(target.Id) == 1
                    && SameSimpleOperand(addDelta, subDelta)
                    && IsUnmodifiedDelta(subDelta, defCounts))
                {
                    oldAddDefs[target.Id] = (addCall, subDelta);
                }
            }
        }

        var simplifiedIds = new HashSet<int>();
        var changed = false;
        var pass1 = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                var rewritten = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right })
                    {
                        // (Interlocked.Add(ref loc, d) - d) + d -> Interlocked.Add(ref loc, d)
                        if (left is SemanticExpression.Binary
                            {
                                Operator: "-",
                                Left: SemanticExpression.Call { Method: { DeclaringType.Name: "Interlocked", Name: "Add" }, Arguments: [_, var ld] } lCall,
                                Right: var lSub
                            }
                            && SameSimpleOperand(ld, lSub)
                            && SameSimpleOperand(lSub, right))
                        {
                            changed = true;
                            return lCall;
                        }

                        if (right is SemanticExpression.Binary
                            {
                                Operator: "-",
                                Left: SemanticExpression.Call { Method: { DeclaringType.Name: "Interlocked", Name: "Add" }, Arguments: [_, var rd] } rCall,
                                Right: var rSub
                            }
                            && SameSimpleOperand(rd, rSub)
                            && SameSimpleOperand(rSub, left))
                        {
                            changed = true;
                            return rCall;
                        }

                        // old + d (or d + old) where old = Interlocked.Add(ref loc, d) - d
                        if (left is SemanticExpression.Local lLocal
                            && oldAddDefs.TryGetValue(lLocal.Id, out var lDef)
                            && SameSimpleOperand(lDef.Delta, right))
                        {
                            simplifiedIds.Add(lLocal.Id);
                            changed = true;
                            return lLocal;
                        }

                        if (right is SemanticExpression.Local rLocal
                            && oldAddDefs.TryGetValue(rLocal.Id, out var rDef)
                            && SameSimpleOperand(rDef.Delta, left))
                        {
                            simplifiedIds.Add(rLocal.Id);
                            changed = true;
                            return rLocal;
                        }
                    }

                    return expr;
                });

                if (!ReferenceEquals(rewritten, stmt))
                {
                    builder ??= block.Statements.ToBuilder();
                    builder[i] = rewritten;
                }
            }

            pass1.Add(builder is null ? block : block with { Statements = builder.ToImmutable() });
        }

        if (!changed)
        {
            return method;
        }

        if (simplifiedIds.Count > 0)
        {
            for (var b = 0; b < pass1.Count; b++)
            {
                var block = pass1[b];
                ImmutableArray<SemanticStatement>.Builder? builder = null;
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                        && simplifiedIds.Contains(target.Id)
                        && oldAddDefs.TryGetValue(target.Id, out var def))
                    {
                        builder ??= block.Statements.ToBuilder();
                        builder[i] = assign with { Value = def.AddCall };
                    }
                }

                if (builder is not null)
                {
                    pass1[b] = block with { Statements = builder.ToImmutable() };
                }
            }
        }

        return AccessPathFolding.WithBlocks(method, pass1);
    }

    private static bool IsUnmodifiedDelta(SemanticExpression delta, Dictionary<int, int> defCounts) =>
        delta is SemanticExpression.Constant or SemanticExpression.Parameter
        || (delta is SemanticExpression.Local local && defCounts.GetValueOrDefault(local.Id) <= 1);

    private static bool SameSimpleOperand(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Constant a, SemanticExpression.Constant b) =>
                SemanticConstants.TryInt64(a, out var av) && SemanticConstants.TryInt64(b, out var bv) && av == bv,
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            _ => false
        };

    // .NET System.Threading.Interlocked 仅支持 32/64 位整型（不含 8/16 位 b/h 后缀）。
    private static bool IsWordAtomicStem(string stem, string prefix) =>
        stem.StartsWith(prefix, StringComparison.Ordinal)
        && stem[prefix.Length..] is "" or "a" or "l" or "al";

    private static SemanticExpression MakeByRefLocation(
        SemanticExpression address,
        TypeConstraint valueType,
        EvidenceSet ev,
        AddressEvaluator? evaluator = null,
        AccessPathResolver? resolver = null)
    {
        if (address is SemanticExpression.AddressOf addrOf)
        {
            return addrOf.Target;
        }

        if (address is SemanticExpression.Field or SemanticExpression.ArrayElement)
        {
            return address;
        }

        // 优先经通用地址求值与访问路径解析器把 raw 指针（如 ptr.add(this, 16)）解回托管字段 / 数组元素，与 BoundHelperFolding.FoldAtomics 对齐。
        if (evaluator is not null
            && resolver is not null
            && evaluator.Evaluate(address, out _) is { } linear
            && resolver.Resolve(linear, valueType, ev, out _) is (SemanticExpression.Field or SemanticExpression.ArrayElement) and var resolved)
        {
            return resolved;
        }

        if (address is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            return address;
        }

        return new SemanticExpression.Dereference(address, valueType, ev);
    }

    private static Dictionary<int, SemanticExpression> CollectExceptionDispatchCaptures(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var captures = new Dictionary<int, SemanticExpression>();
        foreach (var (id, value) in definitions)
        {
            if (IsExceptionDispatchCapture(value, out var captured))
            {
                captures[id] = captured;
            }
        }

        return captures;
    }

    private static bool IsExceptionDispatchCapture(SemanticExpression expr, out SemanticExpression captured)
    {
        if (expr is SemanticExpression.Call
            {
                DisplayName: "Capture" or "ExceptionDispatchInfo.Capture",
                Arguments: [var ex]
            } call
            && (call.Method?.DeclaringType.Name is "ExceptionDispatchInfo"
                || call.DisplayName.Contains("ExceptionDispatchInfo", StringComparison.Ordinal)))
        {
            captured = ex;
            return true;
        }

        captured = null!;
        return false;
    }

    private static SemanticStatement.Throw? TryRewriteExceptionDispatchThrow(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression> captures)
    {
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    DisplayName: "Throw",
                    Receiver: { } receiver,
                    Arguments.Length: 0
                } call
            })
        {
            return null;
        }

        var isEdi = call.Method?.DeclaringType.Name is "ExceptionDispatchInfo"
            || receiver.Type is TypeConstraint.ManagedReference { Type.Name: "ExceptionDispatchInfo" };
        if (!isEdi)
        {
            return null;
        }

        if (IsExceptionDispatchCapture(receiver, out var inlineEx))
        {
            return new SemanticStatement.Throw(inlineEx, statement.Evidence) { IsRethrow = true };
        }

        if (receiver is SemanticExpression.Local local && captures.TryGetValue(local.Id, out var capturedEx))
        {
            return new SemanticStatement.Throw(capturedEx, statement.Evidence) { IsRethrow = true };
        }

        return null;
    }
}
