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
    public static SemanticMethod Apply(
        SemanticMethod method,
        out int folded,
        IInstanceFieldLookup? lookup = null,
        IMethodDeclarationLookup? methodLookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        folded = 0;
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup);

        // [DllImport] (MethodAttributes.PinvokeImpl) 方法在 C# 中必为 static extern 无方法体声明；
        // 其二进制体纯粹是 IL2CPP 生成的 P/Invoke 解析与实参封送胶水代码，规整为标准桩以避免统计假残留。
        if (lookup?.IsPInvokeMethod(method.Method) == true && HasPInvokeGlueResidues(method))
        {
            folded = 1;
            return CollapsePInvokeExternBody(method);
        }

        // 先折调用点侧 AAPCS64 大值类型按值封送（栈暂存槽分片构造 / Unsafe.CopyBlockUnaligned 块拷贝传递）
        if (lookup is not null)
        {
            method = FoldPiecewiseScratchStructToLocal(method, lookup, ref folded);
            method = FoldBlockCopyStructMarshaling(method, lookup, ref folded);
        }

        // 0. 先折 ARMv8.0 LL/SC 独占重试循环（ldaxr/ldxr + stlxr/stxr + cbnz 重试 -> Interlocked.*）
        method = FoldExclusiveLlScLoops(method, coreLib, ref folded, lookup);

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
                    && TryLowerAtomicIntrinsic(topIntrinsic, coreLib, resultDiscarded: true, evaluator, resolver, methodLookup, hoisted: null, ref nextLocal) is { } topLowered)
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
                        && TryLowerAtomicIntrinsic(intrinsic, coreLib, resultDiscarded: false, evaluator, resolver, methodLookup, hoisted ??= [], ref nextLocal) is { } interlockedExpr)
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

        var result = SemanticReachability.WithBlocks(method, rewritten);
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
        string coreLib,
        bool resultDiscarded,
        AddressEvaluator? evaluator,
        AccessPathResolver? resolver,
        IMethodDeclarationLookup? methodLookup,
        List<SemanticStatement>? hoisted,
        ref int nextLocal)
    {
        var interlockedType = new TypeKey(coreLib, "System.Threading", "Interlocked");
        var volatileType = new TypeKey(coreLib, "System.Threading", "Volatile");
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
            if (MakeByRefLocation(casAddr, intrinsic.Type, ev, evaluator, resolver) is not { } location)
            {
                return null;
            }

            return new SemanticExpression.Call(
                new MethodKey(interlockedType, "CompareExchange"),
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

            if (MakeByRefLocation(addAddr, intrinsic.Type, ev, evaluator, resolver) is not { } location)
            {
                return null;
            }

            var addCall = new SemanticExpression.Call(
                new MethodKey(interlockedType, "Add"),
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
            if (MakeByRefLocation(swpAddr, intrinsic.Type, ev, evaluator, resolver) is not { } location)
            {
                return null;
            }

            return new SemanticExpression.Call(
                new MethodKey(interlockedType, "Exchange"),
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
            if (methodLookup.DeclaresMethod(interlockedType, methodName, isStatic: true, [byRefType, intrinsic.Type])
                && MakeByRefLocation(bitAddr, intrinsic.Type, ev, evaluator, resolver) is { } location)
            {
                var rhs = isClear
                    ? (SemanticExpression)new SemanticExpression.Unary("~", bitMask, intrinsic.Type, ev)
                    : bitMask;
                return new SemanticExpression.Call(
                    new MethodKey(interlockedType, methodName),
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
            if (MakeByRefLocation(acquireAddr, intrinsic.Type, ev, evaluator, resolver) is not { } location)
            {
                return null;
            }

            return new SemanticExpression.Call(
                new MethodKey(volatileType, "Read"),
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

            if (MakeByRefLocation(releaseAddr, valType, ev, evaluator, resolver) is not { } location)
            {
                return null;
            }

            return new SemanticExpression.Call(
                new MethodKey(volatileType, "Write"),
                "Volatile.Write",
                null,
                [location, releaseVal],
                CallDispatch.Direct,
                new TypeConstraint.ManagedValue(new TypeKey(coreLib, "System", "Void"), ev),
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
    private static SemanticMethod FoldExclusiveLlScLoops(SemanticMethod method, string coreLib, ref int folded, IInstanceFieldLookup? lookup = null)
    {
        var interlockedType = new TypeKey(coreLib, "System.Threading", "Interlocked");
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
            if (TryMatchTwoBlockCasLoop(block, blocksById, cfg, interlockedType, out var storeBlockId, out var casBlock))
            {
                replacements[block.Id] = casBlock;
                eliminated.Add(storeBlockId);
                folded++;
                continue;
            }

            // 2. 单块 RMW 自循环：同块读旧值 -> 计算新值 -> stlxr/stxr -> status!=0 回跳自身
            if (TryMatchSingleBlockRmwLoop(block, interlockedType, out var rmwBlock))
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

        return SemanticReachability.WithBlocks(method, nextBlocks);
    }

    private static bool TryMatchTwoBlockCasLoop(
        SemanticBlock header,
        Dictionary<int, SemanticBlock> blocksById,
        SemanticCfg cfg,
        TypeKey interlockedType,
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

        if (MakeByRefLocation(loadAddr, valueType, ev) is not { } location)
        {
            return false;
        }

        var casCall = new SemanticExpression.Call(
            new MethodKey(interlockedType, "CompareExchange"),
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
            _ => false
        };

    private static bool TryMatchSingleBlockRmwLoop(SemanticBlock block, TypeKey interlockedType, out SemanticBlock rewritten)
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

        // 0 .. loadIdx-1 会在每次重试迭代中执行：仅允许无副作用且不引用 oldLocal 的纯计算前缀。
        for (var i = 0; i < loadIdx; i++)
        {
            if (block.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local preTarget, Value: var preVal }
                || preTarget.Id == oldLocal.Id
                || EvaluationEffects.AnyObservable(preVal)
                || EvaluationEffects.WritesMemory(preVal)
                || MentionsLocal(preVal, oldLocal.Id))
            {
                return false;
            }
        }

        // 将 loadIdx+1 .. stxrIdx-1 的局部定义代换到 storeVal 中，识别运算种类。
        var localDefs = new Dictionary<int, SemanticExpression>();
        for (var i = loadIdx + 1; i < stxrIdx; i++)
        {
            if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local mid, Value: var midVal }
                && !EvaluationEffects.AnyObservable(midVal)
                && !EvaluationEffects.WritesMemory(midVal))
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
        if (!IsNetStandardInterlockedType(valueType, allowFloatAndRef: true))
        {
            return false;
        }

        if (MakeByRefLocation(storeAddr, valueType, storeEv) is not { } location)
        {
            return false;
        }

        var byRefParam = new TypeConstraint.ManagedByRef(ManagedArrayType.KeyOf(valueType), storeEv);

        SemanticExpression? lowered = null;
        if (!MentionsLocal(computed, oldLocal.Id))
        {
            lowered = new SemanticExpression.Call(
                new MethodKey(interlockedType, "Exchange"),
                "Interlocked.Exchange",
                null,
                [location, computed],
                CallDispatch.Direct,
                valueType,
                storeEv,
                [byRefParam, valueType]);
        }
        else if (computed is SemanticExpression.Binary { Operator: "+" or "add", Left: var addL, Right: var addR }
            && IsNetStandardInterlockedType(valueType, allowFloatAndRef: false))
        {
            SemanticExpression? delta = addL is SemanticExpression.Local al && al.Id == oldLocal.Id && !MentionsLocal(addR, oldLocal.Id)
                ? addR
                : addR is SemanticExpression.Local ar && ar.Id == oldLocal.Id && !MentionsLocal(addL, oldLocal.Id)
                    ? addL
                    : null;
            if (delta is not null)
            {
                var addCall = new SemanticExpression.Call(
                    new MethodKey(interlockedType, "Add"),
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
            && IsNetStandardInterlockedType(valueType, allowFloatAndRef: false)
            && subL.Id == oldLocal.Id && !MentionsLocal(subR, oldLocal.Id))
        {
            var negDelta = new SemanticExpression.Unary("-", subR, valueType, storeEv);
            var addCall = new SemanticExpression.Call(
                new MethodKey(interlockedType, "Add"),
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

        return SemanticReachability.WithBlocks(method, pass1);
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

    private static SemanticExpression? MakeByRefLocation(
        SemanticExpression? address,
        TypeConstraint valueType,
        EvidenceSet ev,
        AddressEvaluator? evaluator = null,
        AccessPathResolver? resolver = null)
    {
        if (address is null)
        {
            return null;
        }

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

    private static bool HasPInvokeGlueResidues(SemanticMethod method)
    {
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.StoreIntrinsic)
            {
                return true;
            }

            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                switch (expr)
                {
                    case SemanticExpression.Unknown:
                    case SemanticExpression.RuntimeIntrinsic { Name: not ("Default" or "default") }:
                        return true;
                    case SemanticExpression.Call { Method: { Name: "CopyBlockUnaligned" or "CopyBlock" } }:
                        return true;
                }
            }
        }

        return false;
    }

    private static SemanticMethod CollapsePInvokeExternBody(SemanticMethod method)
    {
        var ev = EvidenceSet.Empty;
        var isVoid = method.ReturnType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } };
        SemanticExpression? retExpr = isVoid
            ? null
            : new SemanticExpression.RuntimeIntrinsic("Default", [], method.ReturnType, ev);
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.AddBlock(new SemanticBlock(
            method.EntryBlockId,
            [new SemanticStatement.Return(retExpr, ev)]));
        result.CopyMetadataFrom(method, copyDiagnostics: false);
        return result;
    }

    /// <summary>
    /// 折叠栈暂存区逐字段构造后整块拷入已定型值类型局部的封送惯用法（如 <c>AddMediaToCache</c> 在 <c>[sp + 48 .. + 88)</c>
    /// 按分支写入各字段，汇合块用 <c>load.compound / load.unknown</c> + <c>store.compound / store.unknown</c> 1:1 拷入 <c>MediaCachingOptions</c> 局部）。
    /// </summary>
    private static SemanticMethod FoldPiecewiseScratchStructToLocal(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        ref int folded)
    {
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);

        // 查找仅通过一组连续栈暂存块拷贝初始化的已定型值类型局部 `targetLocal`
        foreach (var block in method.Blocks)
        {
            SemanticExpression.Local? candidateLocal = null;
            TypeKey structKey = default;
            int structSize = 0;
            long? frameBase = null;
            var copyRanges = new List<(long RelStart, int Width, int StmtIndex)>();
            var usedLoadTempIds = new HashSet<int>();

            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (block.Statements[i] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var fCandKey } } fDstLocal,
                            Key: var assignedFieldKey
                        },
                        Value: var fRhs
                    }
                    && (candidateLocal is null || candidateLocal.Id == fDstLocal.Id)
                    && lookup.IsValueType(fCandKey, context) == true
                    && lookup.UnboxedInstanceSize(fCandKey, context) is (> 0 and <= 1024 and var fCandSize)
                    && lookup.ValueTypeInstanceFields(fCandKey, context) is { Length: > 0 } vtDefs)
                {
                    var matchedField = vtDefs.FirstOrDefault(vf => vf.Key.Name == assignedFieldKey.Name);
                    if (!string.IsNullOrEmpty(matchedField.Key.Name)
                        && JointSolver.UnifiedMemoryFacts.FieldByteWidth(matchedField.Type, lookup, context, pointerSize) is > 0 and var fWidth)
                    {
                        int? tempId = null;
                        var unwrappedRhs = fRhs;
                        if (unwrappedRhs is SemanticExpression.Local fTemp && definitions.TryGetValue(fTemp.Id, out var fDef))
                        {
                            tempId = fTemp.Id;
                            unwrappedRhs = fDef;
                        }

                        if (TryExtractFrameChunkLoad(unwrappedRhs, definitions, pointerSize, out var srcFrameOff, out var loadWidth)
                            && loadWidth == fWidth)
                        {
                            var impliedBase = srcFrameOff - matchedField.Offset;
                            if (frameBase is null || frameBase.Value == impliedBase)
                            {
                                candidateLocal ??= fDstLocal;
                                structKey = fCandKey;
                                structSize = fCandSize;
                                frameBase = impliedBase;
                                copyRanges.Add((matchedField.Offset, fWidth, i));
                                if (tempId is { } tid)
                                {
                                    usedLoadTempIds.Add(tid);
                                }

                                continue;
                            }
                        }
                    }
                }

                if (block.Statements[i] is not SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound" or "store.unknown",
                        Arguments: var sArgs
                    } store)
                {
                    continue;
                }

                if (JointSolver.UnifiedMemoryFacts.StoreBaseIndex(store) is not ((1 or 2) and var baseIdx)
                    || sArgs.Length - baseIdx is not (1 or 2)
                    || sArgs[baseIdx] is not SemanticExpression.Local
                    {
                        Type: TypeConstraint.ManagedValue { Type: var candKey }
                    } dstLocal)
                {
                    continue;
                }

                if (lookup.IsValueType(candKey, context) != true
                    || lookup.UnboxedInstanceSize(candKey, context) is not (> 0 and <= 1024 and var candSize))
                {
                    continue;
                }

                long dstRel = 0;
                if (sArgs.Length - baseIdx == 2 && !SemanticConstants.TryInt64(sArgs[baseIdx + 1], out dstRel))
                {
                    continue;
                }

                if (candidateLocal is not null && candidateLocal.Id != dstLocal.Id)
                {
                    continue;
                }

                // 验证每个源 lane 都是来自栈帧同一相对基址 `frameBase + dstRel (+ laneOff)` 的单定义块读
                var laneCount = baseIdx;
                var totalWidth = store.AccessWidth > 0
                    ? store.AccessWidth
                    : (store.Name == "store.compound" ? laneCount * 16 : JointSolver.UnifiedMemoryFacts.Width(sArgs[0].Type, pointerSize) ?? 8);
                if (laneCount == 2 && store.AccessWidth == 0)
                {
                    // `store.compound(q0, q1, dst, 0)` 默认每条 vector lane 16B（若源是 `load.compound` 则为 16B，标量为 8B）
                    var w0 = InferChunkLoadWidth(sArgs[0], definitions, pointerSize);
                    var w1 = InferChunkLoadWidth(sArgs[1], definitions, pointerSize);
                    if (w0 <= 0 || w0 != w1)
                    {
                        continue;
                    }

                    totalWidth = w0 * 2;
                }
                else if (laneCount == 1 && store.AccessWidth == 0)
                {
                    var w0 = InferChunkLoadWidth(sArgs[0], definitions, pointerSize);
                    if (w0 > 0)
                    {
                        totalWidth = w0;
                    }
                }

                var laneWidth = totalWidth / laneCount;
                var allLanesMatch = true;
                long? inferredBase = frameBase;
                var localTemps = new List<int>(laneCount);
                for (var lane = 0; lane < laneCount; lane++)
                {
                    var laneVal = sArgs[lane];
                    int? tempId = null;
                    if (laneVal is SemanticExpression.Local lTemp && definitions.TryGetValue(lTemp.Id, out var lDef))
                    {
                        tempId = lTemp.Id;
                        laneVal = lDef;
                    }

                    if (!TryExtractFrameChunkLoad(laneVal, definitions, pointerSize, out var srcFrameOff, out var loadWidth)
                        || loadWidth != laneWidth)
                    {
                        allLanesMatch = false;
                        break;
                    }

                    var expectedRel = dstRel + lane * laneWidth;
                    var impliedBase = srcFrameOff - expectedRel;
                    if (inferredBase is null)
                    {
                        inferredBase = impliedBase;
                    }
                    else if (inferredBase.Value != impliedBase)
                    {
                        allLanesMatch = false;
                        break;
                    }

                    if (tempId is { } tid)
                    {
                        localTemps.Add(tid);
                    }
                }

                if (!allLanesMatch || inferredBase is null)
                {
                    continue;
                }

                candidateLocal ??= dstLocal;
                structKey = candKey;
                structSize = candSize;
                frameBase = inferredBase;
                copyRanges.Add((dstRel, totalWidth, i));
                foreach (var tid in localTemps)
                {
                    usedLoadTempIds.Add(tid);
                }
            }

            if (candidateLocal is null || frameBase is not { } baseOff || copyRanges.Count == 0)
            {
                continue;
            }

            // 校验 `copyRanges` 在 `[0 .. structSize)` 内无重叠，且完整覆盖全部实例字段（允许结构体对齐补白字节）
            var ordered = copyRanges.OrderBy(r => r.RelStart).ToList();
            long cursor = 0;
            var nonOverlapping = true;
            foreach (var r in ordered)
            {
                if (r.RelStart < cursor || r.RelStart + r.Width > structSize)
                {
                    nonOverlapping = false;
                    break;
                }

                cursor = r.RelStart + r.Width;
            }

            if (!nonOverlapping)
            {
                continue;
            }

            var exactCover = cursor == structSize && ordered[0].RelStart == 0
                && ordered.Zip(ordered.Skip(1), (a, b) => a.RelStart + a.Width == b.RelStart).All(x => x);
            if (!exactCover)
            {
                if (lookup.ValueTypeInstanceFields(structKey, context) is not { Length: > 0 } allStructFields)
                {
                    continue;
                }

                var allFieldsCovered = true;
                foreach (var sf in allStructFields)
                {
                    var fw = JointSolver.UnifiedMemoryFacts.FieldByteWidth(sf.Type, lookup, context, pointerSize);
                    if (fw <= 0 || !ordered.Any(r => r.RelStart <= sf.Offset && sf.Offset + fw <= r.RelStart + r.Width))
                    {
                        allFieldsCovered = false;
                        break;
                    }
                }

                if (!allFieldsCovered)
                {
                    continue;
                }
            }

            // 校验全方法内：
            // 1) `candidateLocal` 没有其它写（除可选 `Default()` 初值外）；
            // 2) `[baseOff .. baseOff + structSize)` 无任何其它读或地址逃逸，且所有写均可投影为 `candidateLocal` 的字段赋值或零初值。
            var copyStmtSet = copyRanges.Select(r => (block.Id, r.StmtIndex)).ToHashSet();
            var tempDefSites = new HashSet<(int BlockId, int StmtIndex)>();
            var fieldRewrites = new Dictionary<(int BlockId, int StmtIndex), List<SemanticStatement>>();
            var valid = true;

            foreach (var b in method.Blocks)
            {
                for (var si = 0; si < b.Statements.Length && valid; si++)
                {
                    var st = b.Statements[si];
                    if (copyStmtSet.Contains((b.Id, si)))
                    {
                        continue;
                    }

                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local aLoc } assignStmt)
                    {
                        if (aLoc.Id == candidateLocal.Id)
                        {
                            if (assignStmt.Value is not SemanticExpression.RuntimeIntrinsic { Name: "Default" or "default" })
                            {
                                valid = false;
                                break;
                            }

                            continue;
                        }

                        if (usedLoadTempIds.Contains(aLoc.Id))
                        {
                            tempDefSites.Add((b.Id, si));
                            continue;
                        }
                    }

                    if (st is SemanticStatement.StoreIntrinsic { Arguments: var stArgs } otherStore)
                    {
                        if (JointSolver.UnifiedMemoryFacts.StoreBaseIndex(otherStore) is (1 or 2) and var obIdx
                            && stArgs.Length - obIdx is 1 or 2)
                        {
                            if (stArgs[obIdx] is SemanticExpression.Local sl && sl.Id == candidateLocal.Id)
                            {
                                valid = false;
                                break;
                            }

                            if (TryResolveFrameOffset(stArgs.AsSpan()[obIdx..], definitions, pointerSize, out var wOff))
                            {
                                var wWidth = otherStore.AccessWidth > 0
                                    ? otherStore.AccessWidth
                                    : (otherStore.Name == "store.compound" ? obIdx * 16 : JointSolver.UnifiedMemoryFacts.Width(stArgs[0].Type, pointerSize) ?? pointerSize);
                                if (wOff < baseOff + structSize && baseOff < wOff + wWidth)
                                {
                                    if (obIdx != 1 || wOff < baseOff || wOff + wWidth > baseOff + structSize)
                                    {
                                        valid = false;
                                        break;
                                    }

                                    var rel = wOff - baseOff;
                                    if (JointSolver.UnifiedMemoryFacts.IsZeroOrDefaultExpression(stArgs[0]))
                                    {
                                        // 零写由入口 `targetLocal = default(T)` 结合按域覆盖承载（仅当在分支写之前支配时安全删除）
                                        if (b.Id == method.EntryBlockId)
                                        {
                                            fieldRewrites[(b.Id, si)] = [];
                                        }
                                        else if (TryProjectStoreToStructFields(structKey, candidateLocal, rel, wWidth, stArgs[0], lookup, definitions, context, otherStore.Evidence, pointerSize) is { } zAssigns)
                                        {
                                            fieldRewrites[(b.Id, si)] = zAssigns;
                                        }
                                        else
                                        {
                                            valid = false;
                                            break;
                                        }
                                    }
                                    else if (TryProjectStoreToStructFields(structKey, candidateLocal, rel, wWidth, stArgs[0], lookup, definitions, context, otherStore.Evidence, pointerSize) is { } fAssigns)
                                    {
                                        fieldRewrites[(b.Id, si)] = fAssigns;
                                    }
                                    else
                                    {
                                        valid = false;
                                        break;
                                    }

                                    continue;
                                }
                            }
                        }
                    }

                    // 检查表达式树中是否存在对 `[baseOff .. baseOff + structSize)` 的任何其它读取或逃逸，或对 `usedLoadTempIds` 的额外读取
                    foreach (var expr in SemanticExpressionWalk.All(st))
                    {
                        if (expr is SemanticExpression.Local lRef && usedLoadTempIds.Contains(lRef.Id))
                        {
                            valid = false;
                            break;
                        }

                        if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var lArgs }
                            && lArgs.Length is 1 or 2
                            && TryResolveFrameOffset(lArgs.AsSpan(), definitions, pointerSize, out var lOff))
                        {
                            var lw = expr is SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 and var aw } ? aw : 16;
                            if (lOff < baseOff + structSize && baseOff < lOff + lw)
                            {
                                valid = false;
                                break;
                            }
                        }
                        else if ((expr is SemanticExpression.Call || expr is SemanticExpression.RuntimeIntrinsic { Name: not ("load.unknown" or "load.compound" or "ptr.add" or "ptr.sub") })
                            && ExprEscapesFrameWindow(expr, definitions, pointerSize, baseOff, structSize))
                        {
                            valid = false;
                            break;
                        }
                    }
                }
            }

            if (!valid)
            {
                continue;
            }

            // 执行重写：入口补 `candidateLocal = Default()`，各栈偏移写改写为字段赋值，删除块拷贝与临时局部定义
            var hasDefaultInit = method.Blocks.FirstOrDefault(b => b.Id == method.EntryBlockId)?.Statements
                .Any(s => s is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "default" } } && tl.Id == candidateLocal.Id) == true;
            var outBlocks = new List<SemanticBlock>(method.Blocks.Count);
            foreach (var b in method.Blocks)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(b.Statements.Length + 2);
                if (b.Id == method.EntryBlockId && !hasDefaultInit)
                {
                    builder.Add(new SemanticStatement.Assign(
                        candidateLocal,
                        new SemanticExpression.RuntimeIntrinsic("Default", [], candidateLocal.Type, candidateLocal.Evidence),
                        candidateLocal.Evidence));
                }

                for (var si = 0; si < b.Statements.Length; si++)
                {
                    if (copyStmtSet.Contains((b.Id, si)) || tempDefSites.Contains((b.Id, si)))
                    {
                        continue;
                    }

                    if (fieldRewrites.TryGetValue((b.Id, si), out var projected))
                    {
                        builder.AddRange(projected);
                        continue;
                    }

                    builder.Add(b.Statements[si]);
                }

                outBlocks.Add(b with { Statements = builder.ToImmutable() });
            }

            folded++;
            return SweepDeadFramePointerTemporaries(SemanticReachability.WithBlocks(method, outBlocks));
        }

        return method;

        static int InferChunkLoadWidth(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> defs, int ptrSize)
        {
            var resolved = expr is SemanticExpression.Local l && defs.TryGetValue(l.Id, out var d) ? d : expr;
            if (resolved is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } lc)
            {
                return lc.AccessWidth > 0 ? lc.AccessWidth : 16;
            }

            if (resolved is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } lu)
            {
                return lu.AccessWidth > 0 ? lu.AccessWidth : JointSolver.UnifiedMemoryFacts.Width(lu.Type, ptrSize) ?? ptrSize;
            }

            return 0;
        }

        static bool TryExtractFrameChunkLoad(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            int ptrSize,
            out long frameOff,
            out int width)
        {
            frameOff = 0;
            width = 0;
            if (expr is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: var args } ld
                || args.Length is not (1 or 2)
                || !TryResolveFrameOffset(args.AsSpan(), defs, ptrSize, out frameOff))
            {
                return false;
            }

            width = ld.AccessWidth > 0
                ? ld.AccessWidth
                : (ld.Name == "load.compound" ? 16 : JointSolver.UnifiedMemoryFacts.Width(ld.Type, ptrSize) ?? ptrSize);
            return width > 0;
        }

        static List<SemanticStatement>? TryProjectStoreToStructFields(
            TypeKey owner,
            SemanticExpression.Local receiver,
            long relOffset,
            int width,
            SemanticExpression value,
            IInstanceFieldLookup lookup,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            TypeKey ctx,
            EvidenceSet ev,
            int ptrSize)
        {
            // 优先匹配整颗直接字段（或尾部跟有结构体对齐补白的窄标量字段，如 4B `int` + 4B padding 经 8B 写）
            if (lookup.FindInstanceField(owner, relOffset, ctx) is { } directField
                && JointSolver.UnifiedMemoryFacts.FieldByteWidth(directField.Type, lookup, ctx, ptrSize) is > 0 and var directWidth
                && (directWidth == width
                    || (directWidth < width
                        && width <= 8
                        && lookup.ValueTypeInstanceFields(owner, ctx) is { Length: > 0 } ownerFields
                        && !ownerFields.Any(f => f.Offset > relOffset && f.Offset < relOffset + width)))
                && SameOrCompatibleFieldValue(value, directField.Type, lookup, ctx, ev, out var coercedDirect))
            {
                var fieldExpr = new SemanticExpression.Field(directField.Key, receiver, false, directField.Type, ev);
                return [new SemanticStatement.Assign(fieldExpr, coercedDirect, ev)];
            }

            if (JointSolver.UnifiedMemoryFacts.TrySliceValueToFields(
                    owner,
                    receiver,
                    relOffset,
                    width,
                    value,
                    lookup,
                    defs,
                    ctx,
                    ev,
                    pointerSize: ptrSize) is { Count: > 0 } sliced)
            {
                return sliced.Select(pair => (SemanticStatement)new SemanticStatement.Assign(pair.Target, pair.Value, ev)).ToList();
            }

            return null;
        }

        static bool SameOrCompatibleFieldValue(
            SemanticExpression value,
            TypeConstraint fieldType,
            IInstanceFieldLookup lookup,
            TypeKey ctx,
            EvidenceSet ev,
            out SemanticExpression coerced)
        {
            coerced = value;
            if (JointSolver.UnifiedMemoryFacts.IsZeroOrDefaultExpression(value))
            {
                coerced = JointSolver.UnifiedMemoryFacts.BuildZeroOrDefaultForType(fieldType, lookup, ctx, ev);
                return true;
            }

            if (value.Type.Equals(fieldType))
            {
                return true;
            }

            if (value.Type is TypeConstraint.ManagedValue { Type: var vk }
                && fieldType is TypeConstraint.ManagedValue { Type: var fk })
            {
                return AccessPathFacts.SameType(vk, fk);
            }

            if ((value.Type is TypeConstraint.Integer || value.Type is TypeConstraint.NativePointer)
                && (fieldType is TypeConstraint.Integer || fieldType is TypeConstraint.NativePointer || fieldType is TypeConstraint.Enum
                    || fieldType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } }))
            {
                coerced = new SemanticExpression.Unary("cast", value, fieldType, ev);
                return true;
            }

            if (value.Type is TypeConstraint.ManagedReference && fieldType is TypeConstraint.ManagedReference)
            {
                return true;
            }

            if (value.Type is TypeConstraint.Float { Width: var vw } && fieldType is TypeConstraint.Float { Width: var fw } && vw == fw)
            {
                return true;
            }

            return false;
        }
    }

    /// <summary>
    /// 折叠调用点侧 AAPCS64 大值类型（&gt;16B）经 <c>Unsafe.CopyBlockUnaligned</c> 拷入栈暂存区传递或链式拷入数组元素/字段的封送样板：
    /// <list type="bullet">
    /// <item><c>CopyBlockUnaligned(sp + k, &amp;srcStruct, sizeof(T)); Call(..., sp + k)</c> → <c>Call(..., srcStruct)</c>；</item>
    /// <item><c>CopyBlockUnaligned(sp + a, &amp;Default, sizeof(T)); CopyBlockUnaligned(sp + b, sp + a, sizeof(T)); CopyBlockUnaligned(&amp;arr[i], sp + b, sizeof(T))</c> → <c>arr[i] = Default</c>。</item>
    /// </list>
    /// </summary>
    private static SemanticMethod FoldBlockCopyStructMarshaling(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        ref int folded)
    {
        if (!method.Blocks.SelectMany(b => b.Statements).Any(IsCopyBlockStatement))
        {
            return method;
        }

        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        var facts = new AccessPathFacts(method);
        var evaluator = new AddressEvaluator(facts);
        var resolver = new AccessPathResolver(lookup, context) { Definition = facts.SingleDefinition };
        var cfg = SemanticCfg.Build(method);
        var blocksById = method.Blocks.ToDictionary(b => b.Id);

        // 收集循环归纳字节偏移变量（如 `num5 = 32; for (int i = 0; ...; i++, num5 += 144)` -> `num5` 对应数组下标 `i`）
        var arrayInductionMap = CollectArrayByteInductionLocals(method, definitions);

        // 按直链 / 异常守卫单前驱块链传播栈暂存槽 `[slotOff, slotSize)` 的源表达式
        var blockInCopies = new Dictionary<int, Dictionary<(long Offset, int Size), (int DefBlock, int DefIndex, SemanticExpression RawSource)>>();
        var blockOutCopies = new Dictionary<int, Dictionary<(long Offset, int Size), (int DefBlock, int DefIndex, SemanticExpression RawSource)>>();
        var consumedScratchSlots = new HashSet<(int DefBlock, int DefIndex, long Offset, int Size)>();
        var statementReplacements = new Dictionary<(int BlockId, int StmtIndex), SemanticStatement?>();

        foreach (var block in method.Blocks)
        {
            Dictionary<(long Offset, int Size), (int DefBlock, int DefIndex, SemanticExpression RawSource)> active;
            var preds = cfg.PredecessorsOf(block.Id, includeExceptions: false).ToList();
            if (preds.Count == 1 && blockOutCopies.TryGetValue(preds[0], out var predOut))
            {
                active = new(predOut);
            }
            else
            {
                active = [];
            }

            blockInCopies[block.Id] = new(active);

            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                evaluator.Use = (block.Id, i);
                evaluator.Statement = stmt;

                if (TryParseCopyBlock(stmt, definitions, out var dstArg, out var srcArg, out var copySize))
                {
                    if (TrySingleFrameOffset(dstArg, definitions, pointerSize, out var dstSlotOff))
                    {
                        // 使重叠旧暂存槽失效
                        foreach (var key in active.Keys.Where(k => dstSlotOff < k.Offset + k.Size && k.Offset < dstSlotOff + copySize).ToList())
                        {
                            active.Remove(key);
                        }

                        if (TrySingleFrameOffset(srcArg, definitions, pointerSize, out var srcSlotOff)
                            && active.TryGetValue((srcSlotOff, copySize), out var chainedSrc))
                        {
                            active[(dstSlotOff, copySize)] = chainedSrc;
                            // 中间中转暂存拷贝本身若无其它读者也可一并清除
                            active[(dstSlotOff, copySize)] = (block.Id, i, chainedSrc.RawSource);
                            consumedScratchSlots.Add((chainedSrc.DefBlock, chainedSrc.DefIndex, srcSlotOff, copySize));
                        }
                        else
                        {
                            active[(dstSlotOff, copySize)] = (block.Id, i, PeelPointerCastWrappers(srcArg));
                        }

                        continue;
                    }

                    // `CopyBlockUnaligned(ToPointer(structLocal), null/0, sizeof(T))` -> `structLocal = Default(T)`
                    if (dstArg is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var zeroVt } } zeroDstLocal
                        && lookup.IsValueType(zeroVt, context) == true
                        && lookup.UnboxedInstanceSize(zeroVt, context) == copySize
                        && JointSolver.UnifiedMemoryFacts.IsZeroOrDefaultExpression(srcArg))
                    {
                        statementReplacements[(block.Id, i)] = new SemanticStatement.Assign(
                            zeroDstLocal,
                            new SemanticExpression.RuntimeIntrinsic("Default", [], zeroDstLocal.Type, stmt.Evidence),
                            stmt.Evidence);
                        continue;
                    }

                    // 目标不是栈帧槽（例如数组元素 `&videoTrackInfo2[i]` 或实例字段）：尝试从栈暂存槽或直接源还原为强类型值赋值 `dstLValue = srcValue`！
                    SemanticExpression effectiveRawSrc = PeelPointerCastWrappers(srcArg);
                    (int DefBlock, int DefIndex, long SlotOff)? usedSlot = null;
                    if (TrySingleFrameOffset(srcArg, definitions, pointerSize, out var fromSlotOff)
                        && active.TryGetValue((fromSlotOff, copySize), out var slotSource))
                    {
                        effectiveRawSrc = slotSource.RawSource;
                        usedSlot = (slotSource.DefBlock, slotSource.DefIndex, fromSlotOff);
                    }

                    if (TryResolveCopyDestinationLValue(dstArg, copySize, evaluator, resolver, lookup, definitions, arrayInductionMap, context, stmt.Evidence, pointerSize, out var dstLValue, out var elemStructType)
                        && TryResolveCopySourceValue(effectiveRawSrc, elemStructType, copySize, evaluator, resolver, lookup, definitions, context, stmt.Evidence, out var srcTypedValue))
                    {
                        statementReplacements[(block.Id, i)] = new SemanticStatement.Assign(dstLValue, srcTypedValue, stmt.Evidence);
                        if (usedSlot is { } us)
                        {
                            consumedScratchSlots.Add((us.DefBlock, us.DefIndex, us.SlotOff, copySize));
                        }

                        continue;
                    }
                }

                // 普通语句中消费栈暂存槽：
                // 1) 调用实参 `call(..., sp + slotOff)` 对应按值结构体形参 `ManagedValue(T)`；
                // 2) `FromPointer<T>(sp + slotOff)` / `load.indirect_value<T>(sp + slotOff)`。
                if (active.Count > 0)
                {
                    var localChanged = false;
                    var nextStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                    {
                        if (expr is SemanticExpression.Call call && !call.ParameterTypes.IsDefaultOrEmpty)
                        {
                            ImmutableArray<SemanticExpression>.Builder? argBuilder = null;
                            for (var ai = 0; ai < call.Arguments.Length && ai < call.ParameterTypes.Length; ai++)
                            {
                                if (call.ParameterTypes[ai] is TypeConstraint.ManagedValue { Type: var pKey } pValType
                                    && lookup.IsValueType(pKey, context) == true
                                    && lookup.UnboxedInstanceSize(pKey, context) is { } pSize
                                    && pSize > 0
                                    && TryUnwrapFrameSlotValueArg(call.Arguments[ai], pKey, definitions, pointerSize, out var argSlotOff)
                                    && active.TryGetValue((argSlotOff, pSize), out var argCopy)
                                    && TryResolveCopySourceValue(argCopy.RawSource, pValType, pSize, evaluator, resolver, lookup, definitions, context, call.Evidence, out var resolvedArg)
                                    && !SourceMutatedBetween(method, argCopy.DefBlock, argCopy.DefIndex, block.Id, i, resolvedArg))
                                {
                                    argBuilder ??= call.Arguments.ToBuilder();
                                    argBuilder[ai] = resolvedArg;
                                    consumedScratchSlots.Add((argCopy.DefBlock, argCopy.DefIndex, argSlotOff, pSize));
                                    localChanged = true;
                                }
                            }

                            if (argBuilder is not null)
                            {
                                return call with { Arguments = argBuilder.ToImmutable() };
                            }
                        }

                        if (expr is SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "from.pointer" or "FromPointer" or "load.indirect_value",
                                Type: TypeConstraint.ManagedValue { Type: var fpKey } fpValType,
                                Arguments: [var fpAddr]
                            }
                            && lookup.IsValueType(fpKey, context) == true
                            && lookup.UnboxedInstanceSize(fpKey, context) is { } fpSize
                            && fpSize > 0
                            && TrySingleFrameOffset(fpAddr, definitions, pointerSize, out var fpSlotOff)
                            && active.TryGetValue((fpSlotOff, fpSize), out var fpCopy)
                            && TryResolveCopySourceValue(fpCopy.RawSource, fpValType, fpSize, evaluator, resolver, lookup, definitions, context, expr.Evidence, out var resolvedFp)
                            && !SourceMutatedBetween(method, fpCopy.DefBlock, fpCopy.DefIndex, block.Id, i, resolvedFp))
                        {
                            consumedScratchSlots.Add((fpCopy.DefBlock, fpCopy.DefIndex, fpSlotOff, fpSize));
                            localChanged = true;
                            return resolvedFp;
                        }

                        return expr;
                    });

                    if (localChanged && !ReferenceEquals(nextStmt, stmt))
                    {
                        statementReplacements[(block.Id, i)] = nextStmt;
                    }
                }

                // 若当前语句对栈暂存区有其它写，使对应暂存项失效
                if (stmt is SemanticStatement.StoreIntrinsic { Arguments: var sArgs } rawStore)
                {
                    if (JointSolver.UnifiedMemoryFacts.StoreBaseIndex(rawStore) is (1 or 2) and var bIdx
                        && sArgs.Length - bIdx is 1 or 2
                        && TryResolveFrameOffset(sArgs.AsSpan()[bIdx..], definitions, pointerSize, out var wOff))
                    {
                        var wLen = rawStore.AccessWidth > 0 ? rawStore.AccessWidth : 16;
                        foreach (var key in active.Keys.Where(k => wOff < k.Offset + k.Size && k.Offset < wOff + wLen).ToList())
                        {
                            active.Remove(key);
                        }
                    }
                }
            }

            blockOutCopies[block.Id] = active;
        }

        if (statementReplacements.Count == 0)
        {
            return method;
        }

        // 先应用消费点替换，再检查已消费的栈暂存 `CopyBlockUnaligned(sp + off, ...)` 是否已无任何剩余读取/逃逸，若是则安全删去！
        var pass1Blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var b in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(b.Statements.Length);
            for (var si = 0; si < b.Statements.Length; si++)
            {
                if (statementReplacements.TryGetValue((b.Id, si), out var repl))
                {
                    if (repl is not null)
                    {
                        builder.Add(repl);
                    }
                }
                else
                {
                    builder.Add(b.Statements[si]);
                }
            }

            pass1Blocks.Add(b with { Statements = builder.ToImmutable() });
        }

        var intermediate = SemanticReachability.WithBlocks(method, pass1Blocks);
        var interDefs = SemanticDefinitions.Collect(intermediate);

        // 不动点消除链式已消费且在 `intermediate` 中不再有任何剩余读取/逃逸的栈暂存 `CopyBlock` 语句（如 `Default -> sp+352 -> sp+208 -> arr[i]`）
        var deadCopySites = new HashSet<(int BlockId, int StmtIndex)>();
        for (var sweep = 0; sweep < 4; sweep++)
        {
            var added = false;
            foreach (var consumed in consumedScratchSlots)
            {
                if (deadCopySites.Contains((consumed.DefBlock, consumed.DefIndex)))
                {
                    continue;
                }

                if (!FrameWindowHasRemainingReadersOrEscapes(intermediate, interDefs, pointerSize, consumed.Offset, consumed.Size, deadCopySites, consumed.DefBlock, consumed.DefIndex))
                {
                    deadCopySites.Add((consumed.DefBlock, consumed.DefIndex));
                    added = true;
                }
            }

            if (!added)
            {
                break;
            }
        }

        if (deadCopySites.Count > 0)
        {
            var cleanedBlocks = new List<SemanticBlock>(intermediate.Blocks.Count);
            foreach (var b in intermediate.Blocks)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(b.Statements.Length);
                for (var si = 0; si < b.Statements.Length; si++)
                {
                    // 注意 pass1 中语句数量未增减（statementReplacements 均为非 null Assign/Call 替换），下标保持 1:1
                    if (!deadCopySites.Contains((b.Id, si)))
                    {
                        builder.Add(b.Statements[si]);
                    }
                }

                cleanedBlocks.Add(b with { Statements = builder.ToImmutable() });
            }

            intermediate = SemanticReachability.WithBlocks(intermediate, cleanedBlocks);
        }

        folded += statementReplacements.Count + deadCopySites.Count;
        return SweepDeadFramePointerTemporaries(intermediate);
    }

    private static bool IsCopyBlockStatement(SemanticStatement stmt) =>
        stmt is SemanticStatement.Expression
        {
            Value: SemanticExpression.Call
            {
                Method: { Name: "CopyBlockUnaligned" or "CopyBlock" },
                Arguments.Length: 3
            }
        };

    private static bool TryParseCopyBlock(
        SemanticStatement stmt,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dst,
        out SemanticExpression src,
        out int size)
    {
        dst = null!;
        src = null!;
        size = 0;
        if (stmt is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    Method: { Name: "CopyBlockUnaligned" or "CopyBlock" },
                    Arguments: [var d, var s, var len]
                }
            })
        {
            return false;
        }

        var unwrappedLen = PeelPointerCastWrappers(len);
        if (unwrappedLen is SemanticExpression.Local lLoc && definitions.TryGetValue(lLoc.Id, out var lDef))
        {
            unwrappedLen = PeelPointerCastWrappers(lDef);
        }

        if (!SemanticConstants.TryInt64(unwrappedLen, out var rawSize) || rawSize is <= 0 or > 4096)
        {
            return false;
        }

        dst = PeelPointerCastWrappers(d);
        src = PeelPointerCastWrappers(s);
        size = (int)rawSize;
        return true;
    }

    private static SemanticExpression PeelPointerCastWrappers(SemanticExpression expr)
    {
        while (true)
        {
            if (expr is SemanticExpression.Unary { Operator: "cast" or "bit_cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend", Operand: var inner })
            {
                expr = inner;
                continue;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic { Name: "to.pointer" or "ToPointer" or "cast", Arguments: [var arg0] })
            {
                expr = arg0;
                continue;
            }

            if (expr is SemanticExpression.AddressOf addrOf)
            {
                expr = addrOf.Target;
                continue;
            }

            return expr;
        }
    }

    private static bool TryUnwrapFrameSlotValueArg(
        SemanticExpression arg,
        TypeKey expectedStruct,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        out long slotOff)
    {
        var cur = arg;
        if (cur is SemanticExpression.RuntimeIntrinsic
            {
                Name: "from.pointer" or "FromPointer" or "load.indirect_value",
                Arguments: [var innerAddr]
            })
        {
            cur = innerAddr;
        }

        cur = PeelPointerCastWrappers(cur);
        return TrySingleFrameOffset(cur, definitions, pointerSize, out slotOff);
    }

    private static bool TryResolveCopySourceValue(
        SemanticExpression rawSource,
        TypeConstraint.ManagedValue expectedType,
        int expectedSize,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey context,
        EvidenceSet evidence,
        out SemanticExpression resolvedValue)
    {
        resolvedValue = null!;
        var candidate = rawSource;
        if (candidate is SemanticExpression.Local srcLoc && definitions.TryGetValue(srcLoc.Id, out var srcDef))
        {
            var peeledDef = PeelPointerCastWrappers(srcDef);
            if (peeledDef.Type is TypeConstraint.ManagedValue { Type: var defVt } && AccessPathFacts.SameType(defVt, expectedType.Type))
            {
                resolvedValue = candidate with { Type = expectedType };
                return true;
            }

            candidate = peeledDef;
        }

        if (candidate.Type is TypeConstraint.ManagedValue { Type: var directVt } && AccessPathFacts.SameType(directVt, expectedType.Type))
        {
            resolvedValue = candidate;
            return true;
        }

        if (evaluator.Evaluate(candidate, out _) is { } linear
            && resolver.Resolve(linear, expectedType, evidence, out _) is (SemanticExpression.Field or SemanticExpression.ArrayElement) and var lvalue
            && lvalue.Type is TypeConstraint.ManagedValue { Type: var lvVt }
            && AccessPathFacts.SameType(lvVt, expectedType.Type))
        {
            resolvedValue = lvalue;
            return true;
        }

        // 直接对象内偏移兜底：`ptr.add(offset, obj)` / `obj + offset`
        if (TryDecomposeObjectPlusConstant(candidate, definitions, out var objExpr, out var byteOff)
            && objExpr.Type is TypeConstraint.ManagedReference { Type: { } ownerClass }
            && lookup.FindInstanceField(ownerClass, byteOff, context) is { Type: TypeConstraint.ManagedValue { Type: var fVt } } fieldBind
            && AccessPathFacts.SameType(fVt, expectedType.Type)
            && lookup.UnboxedInstanceSize(fVt, context) == expectedSize)
        {
            resolvedValue = new SemanticExpression.Field(fieldBind.Key, objExpr, false, expectedType, evidence);
            return true;
        }

        return false;
    }

    private static bool TryResolveCopyDestinationLValue(
        SemanticExpression rawDst,
        int copySize,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<(int ByteLocalId, int ElemStride), SemanticExpression.Local> arrayInductionMap,
        TypeKey context,
        EvidenceSet evidence,
        int pointerSize,
        out SemanticExpression dstLValue,
        out TypeConstraint.ManagedValue elemStructType)
    {
        dstLValue = null!;
        elemStructType = null!;
        var candidate = rawDst is SemanticExpression.Local dLoc && definitions.TryGetValue(dLoc.Id, out var dDef)
            ? PeelPointerCastWrappers(dDef)
            : rawDst;

        // 数组元素地址：`arr + byteCursor` 或 `byteCursor + arr`（含 `32 + i * elemSize` 步进局部或显式线性下标）
        if (TryDecomposeBaseAndOffsetExpr(candidate, definitions, out var arrExpr, out var offsetExpr)
            && ManagedArrayType.IsSingleDimensional(arrExpr.Type)
            && ManagedArrayType.TryElement(arrExpr.Type, k => lookup.IsValueType(k, context), out var elemConstraint)
            && elemConstraint is TypeConstraint.ManagedValue { Type: var elemKey }
            && lookup.UnboxedInstanceSize(elemKey, context) == copySize)
        {
            elemStructType = new TypeConstraint.ManagedValue(elemKey, evidence);
            if (evaluator.Evaluate(candidate, out _) is { } linear
                && resolver.Resolve(linear, elemStructType, evidence, out _) is SemanticExpression.ArrayElement resolvedElem)
            {
                dstLValue = resolvedElem;
                return true;
            }

            if (PeelPointerCastWrappers(offsetExpr) is SemanticExpression.Local byteIndLocal
                && arrayInductionMap.TryGetValue((byteIndLocal.Id, copySize), out var idxLocal))
            {
                dstLValue = new SemanticExpression.ArrayElement(arrExpr, idxLocal, elemStructType, evidence);
                return true;
            }
        }

        // 实例字段目标地址：`this + fieldOffset` / `ptr.add(fieldOffset, obj)` -> `obj.field`
        if (TryDecomposeObjectPlusConstant(candidate, definitions, out var objExpr, out var fieldByteOff)
            && objExpr.Type is TypeConstraint.ManagedReference { Type: { } ownerClass }
            && lookup.FindInstanceField(ownerClass, fieldByteOff, context) is { Type: TypeConstraint.ManagedValue { Type: var fVt } } dstFieldBind
            && lookup.IsValueType(fVt, context) == true
            && lookup.UnboxedInstanceSize(fVt, context) == copySize)
        {
            elemStructType = new TypeConstraint.ManagedValue(fVt, evidence);
            dstLValue = new SemanticExpression.Field(dstFieldBind.Key, objExpr, false, elemStructType, evidence);
            return true;
        }

        return false;
    }

    /// <summary>
    /// 识别与循环整数索引 <c>i</c>（初值 <c>0</c>，步长 <c>+1</c>）同块锁步递增的数组字节游标局部
    /// <c>byteOff</c>（初值 <c>32</c> = 64 位 <c>Il2CppArray</c> 首元素偏移，步长 <c>+elemSize</c>）。
    /// </summary>
    private static Dictionary<(int ByteLocalId, int ElemStride), SemanticExpression.Local> CollectArrayByteInductionLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var result = new Dictionary<(int, int), SemanticExpression.Local>();
        var assignsByLocal = method.Blocks
            .SelectMany(b => b.Statements.Select(s => (BlockId: b.Id, Stmt: s)))
            .Where(x => x.Stmt is SemanticStatement.Assign { Target: SemanticExpression.Local })
            .GroupBy(x => ((SemanticExpression.Local)((SemanticStatement.Assign)x.Stmt).Target).Id)
            .ToDictionary(g => g.Key, g => g.ToList());

        var unitCounters = new List<(int InitBlock, int StepBlock, SemanticExpression.Local Local)>();
        foreach (var (id, sites) in assignsByLocal)
        {
            if (sites.Count != 2)
            {
                continue;
            }

            int? initBlk = null;
            int? stepBlk = null;
            SemanticExpression.Local? counterLoc = null;
            foreach (var (blkId, st) in sites)
            {
                var a = (SemanticStatement.Assign)st;
                if (SemanticConstants.TryInt64(PeelPointerCastWrappers(a.Value), out var c0) && c0 == 0)
                {
                    initBlk = blkId;
                    counterLoc = (SemanticExpression.Local)a.Target;
                }
                else if (IsSelfPlusConst(a.Value, id, definitions, out var delta) && delta == 1)
                {
                    stepBlk = blkId;
                }
            }

            if (initBlk is { } ib && stepBlk is { } sb && counterLoc is not null)
            {
                unitCounters.Add((ib, sb, counterLoc));
            }
        }

        if (unitCounters.Count == 0)
        {
            return result;
        }

        foreach (var (id, sites) in assignsByLocal)
        {
            if (sites.Count != 2)
            {
                continue;
            }

            int? initBlk = null;
            int? stepBlk = null;
            long stride = 0;
            foreach (var (blkId, st) in sites)
            {
                var a = (SemanticStatement.Assign)st;
                if (SemanticConstants.TryInt64(PeelPointerCastWrappers(a.Value), out var initByte) && initByte is 32 or 16)
                {
                    initBlk = blkId;
                }
                else if (IsSelfPlusConst(a.Value, id, definitions, out var stepByte) && stepByte > 0)
                {
                    stepBlk = blkId;
                    stride = stepByte;
                }
            }

            if (initBlk is { } bInit && stepBlk is { } bStep && stride > 0)
            {
                var matching = unitCounters.Where(c => c.StepBlock == bStep).ToList();
                if (matching.Count == 1)
                {
                    result[(id, (int)stride)] = matching[0].Local;
                }
            }
        }

        return result;

        static bool IsSelfPlusConst(
            SemanticExpression expr,
            int localId,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            out long delta)
        {
            delta = 0;
            var peeled = PeelPointerCastWrappers(expr);
            if (peeled is SemanticExpression.Binary { Operator: "+" or "add", Left: var l, Right: var r })
            {
                if (PeelPointerCastWrappers(l) is SemanticExpression.Local ll && ll.Id == localId && SemanticConstants.TryInt64(PeelPointerCastWrappers(r), out delta))
                {
                    return true;
                }

                if (PeelPointerCastWrappers(r) is SemanticExpression.Local rl && rl.Id == localId && SemanticConstants.TryInt64(PeelPointerCastWrappers(l), out delta))
                {
                    return true;
                }
            }

            return false;
        }
    }

    private static bool TryDecomposeObjectPlusConstant(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression baseObj,
        out long offset)
    {
        baseObj = null!;
        offset = 0;
        var cur = PeelPointerCastWrappers(expr);
        if (cur is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def))
        {
            cur = PeelPointerCastWrappers(def);
        }

        if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var pa, var pb] })
        {
            if (SemanticConstants.TryInt64(PeelPointerCastWrappers(pa), out offset))
            {
                baseObj = PeelPointerCastWrappers(pb);
                return true;
            }

            if (SemanticConstants.TryInt64(PeelPointerCastWrappers(pb), out offset))
            {
                baseObj = PeelPointerCastWrappers(pa);
                return true;
            }
        }
        else if (cur is SemanticExpression.Binary { Operator: "+" or "add", Left: var bl, Right: var br })
        {
            if (SemanticConstants.TryInt64(PeelPointerCastWrappers(bl), out offset))
            {
                baseObj = PeelPointerCastWrappers(br);
                return true;
            }

            if (SemanticConstants.TryInt64(PeelPointerCastWrappers(br), out offset))
            {
                baseObj = PeelPointerCastWrappers(bl);
                return true;
            }
        }

        return false;
    }

    private static bool TryDecomposeBaseAndOffsetExpr(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression arrayBase,
        out SemanticExpression offsetExpr)
    {
        arrayBase = null!;
        offsetExpr = null!;
        var cur = PeelPointerCastWrappers(expr);
        if (cur is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def))
        {
            cur = PeelPointerCastWrappers(def);
        }

        SemanticExpression? a = null;
        SemanticExpression? b = null;
        if (cur is SemanticExpression.Binary { Operator: "+" or "add", Left: var bl, Right: var br })
        {
            a = bl;
            b = br;
        }
        else if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var pa, var pb] })
        {
            a = pa;
            b = pb;
        }

        if (a is null || b is null)
        {
            return false;
        }

        if (ManagedArrayType.IsSingleDimensional(a.Type))
        {
            arrayBase = a;
            offsetExpr = b;
            return true;
        }

        if (ManagedArrayType.IsSingleDimensional(b.Type))
        {
            arrayBase = b;
            offsetExpr = a;
            return true;
        }

        return false;
    }

    private static bool SourceMutatedBetween(
        SemanticMethod method,
        int defBlock,
        int defIdx,
        int useBlock,
        int useIdx,
        SemanticExpression sourceValue)
    {
        if (defBlock != useBlock)
        {
            // 跨单前驱纯异常检查块（`if (...) throw ...`）无副作用修改
            var blocks = method.Blocks.ToDictionary(b => b.Id);
            if (!blocks.TryGetValue(defBlock, out var db))
            {
                return true;
            }

            for (var si = defIdx + 1; si < db.Statements.Length; si++)
            {
                if (StatementMayMutateValue(db.Statements[si], sourceValue))
                {
                    return true;
                }
            }

            if (blocks.TryGetValue(useBlock, out var ub))
            {
                for (var si = 0; si < useIdx; si++)
                {
                    if (StatementMayMutateValue(ub.Statements[si], sourceValue))
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        var blk = method.Blocks.First(b => b.Id == defBlock);
        for (var si = defIdx + 1; si < useIdx; si++)
        {
            if (StatementMayMutateValue(blk.Statements[si], sourceValue))
            {
                return true;
            }
        }

        return false;

        static bool StatementMayMutateValue(SemanticStatement st, SemanticExpression val) => st switch
        {
            SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.Throw => false,
            SemanticStatement.Assign { Target: SemanticExpression.Local } =>
                val is SemanticExpression.Local vLoc && st is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc } && vLoc.Id == tLoc.Id,
            SemanticStatement.Expression { Value: SemanticExpression.Call { Method: { Name: "CopyBlockUnaligned" or "CopyBlock" } } } => false,
            _ => true
        };
    }

    private static bool FrameWindowHasRemainingReadersOrEscapes(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        long start,
        int size,
        HashSet<(int BlockId, int StmtIndex)> alreadyDead,
        int skipBlock,
        int skipIndex)
    {
        foreach (var b in method.Blocks)
        {
            for (var si = 0; si < b.Statements.Length; si++)
            {
                if ((b.Id == skipBlock && si == skipIndex) || alreadyDead.Contains((b.Id, si)))
                {
                    continue;
                }

                var st = b.Statements[si];
                if (IsCopyBlockStatement(st) && TryParseCopyBlock(st, definitions, out _, out var srcArg, out var cSize))
                {
                    if (TrySingleFrameOffset(srcArg, definitions, pointerSize, out var sOff)
                        && sOff < start + size && start < sOff + cSize)
                    {
                        return true;
                    }

                    continue;
                }

                foreach (var expr in SemanticExpressionWalk.All(st))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: var lArgs }
                        && lArgs.Length is 1 or 2
                        && TryResolveFrameOffset(lArgs.AsSpan(), definitions, pointerSize, out var lOff))
                    {
                        var lw = expr is SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 and var aw } ? aw : 16;
                        if (lOff < start + size && start < lOff + lw)
                        {
                            return true;
                        }
                    }
                    else if ((expr is SemanticExpression.Call || expr is SemanticExpression.RuntimeIntrinsic { Name: not ("load.unknown" or "load.compound" or "ptr.add" or "ptr.sub") })
                        && ExprEscapesFrameWindow(expr, definitions, pointerSize, start, size))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    private static bool ExprEscapesFrameWindow(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        long start,
        int size)
    {
        if (expr is SemanticExpression.Call call)
        {
            if (call.Receiver is { } r && TrySingleFrameOffset(r, definitions, pointerSize, out var rOff) && rOff < start + size && start < rOff + 64)
            {
                return true;
            }

            foreach (var arg in call.Arguments)
            {
                if (TrySingleFrameOffset(arg, definitions, pointerSize, out var aOff) && aOff < start + size && start < aOff + size)
                {
                    return true;
                }
            }

            if (call.StructureReturn is { } sret && TrySingleFrameOffset(sret, definitions, pointerSize, out var sOff) && sOff < start + size && start < sOff + 64)
            {
                return true;
            }
        }
        else if (expr is SemanticExpression.RuntimeIntrinsic ri)
        {
            foreach (var arg in ri.Arguments)
            {
                if (TrySingleFrameOffset(arg, definitions, pointerSize, out var aOff) && aOff < start + size && start < aOff + size)
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool TryResolveFrameOffset(
        ReadOnlySpan<SemanticExpression> addrArgs,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        out long offset)
    {
        offset = 0;
        if (addrArgs.Length is not (1 or 2))
        {
            return false;
        }

        long extra = 0;
        if (addrArgs.Length == 2 && !SemanticConstants.TryInt64(PeelPointerCastWrappers(addrArgs[1]), out extra))
        {
            return false;
        }

        if (!TrySingleFrameOffset(addrArgs[0], definitions, pointerSize, out var baseOff))
        {
            return false;
        }

        offset = baseOff + extra;
        return true;
    }

    private static bool TrySingleFrameOffset(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize,
        out long offset)
    {
        var peeled = PeelPointerCastWrappers(expr);
        if (JointSolver.UnifiedMemoryFacts.FrameOffset(peeled, definitions, 0, pointerSize) is { } direct)
        {
            offset = direct;
            return true;
        }

        offset = 0;
        return false;
    }

    /// <summary>
    /// 迭代清除消除暂存块拷贝后零读取的无副作用地址/帧基址临时局部（包括不再被任何指令读取的 <c>sp = sp#0 - N</c>）。
    /// </summary>
    private static SemanticMethod SweepDeadFramePointerTemporaries(SemanticMethod method)
    {
        var current = method;
        for (var pass = 0; pass < 4; pass++)
        {
            var reads = new HashSet<int>();
            foreach (var stmt in current.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal, Value: var assignValue })
                {
                    foreach (var node in SemanticExpressionWalk.All(assignValue))
                    {
                        if (node is SemanticExpression.Local l && l.Id != targetLocal.Id)
                        {
                            reads.Add(l.Id);
                        }
                    }

                    continue;
                }

                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Local l)
                    {
                        reads.Add(l.Id);
                    }
                }
            }

            var changed = false;
            var nextBlocks = new List<SemanticBlock>(current.Blocks.Count);
            foreach (var b in current.Blocks)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(b.Statements.Length);
                foreach (var st in b.Statements)
                {
                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Local defLoc, Value: var rhs }
                        && !reads.Contains(defLoc.Id)
                        && IsSideEffectFreeAddressOrDefault(rhs))
                    {
                        changed = true;
                        continue;
                    }

                    builder.Add(st);
                }

                nextBlocks.Add(b with { Statements = builder.ToImmutable() });
            }

            if (!changed)
            {
                break;
            }

            current = SemanticReachability.WithBlocks(current, nextBlocks);
        }

        return current;

        static bool IsSideEffectFreeAddressOrDefault(SemanticExpression expr) => expr switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Unknown => true,
            SemanticExpression.Field { Receiver: var r } => r is null || IsSideEffectFreeAddressOrDefault(r),
            SemanticExpression.Unary { Operand: var o } => IsSideEffectFreeAddressOrDefault(o),
            SemanticExpression.Binary { Left: var l, Right: var r } => IsSideEffectFreeAddressOrDefault(l) && IsSideEffectFreeAddressOrDefault(r),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub" or "Default" or "default" or "to.pointer" or "ToPointer", Arguments: var args } =>
                args.All(IsSideEffectFreeAddressOrDefault),
            _ => false
        };
    }
}
