using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 语义阶段的收敛驱动与快速前置判定：
/// <list type="bullet">
/// <item>提供有界不动点执行（<see cref="RunFixpoint"/>），一轮无变化立即停止，替代手工展开的重复调用；</item>
/// <item>按变化门控死局部消除（<see cref="DceIfChanged"/>），避免无改动时反复全图扫描；</item>
/// <item>快速检查方法里是否仍存在未解析的访存原语（<see cref="HasUnresolvedLoads"/> / <see cref="HasUnresolvedStores"/>），
/// 让主访问路径引擎（<c>AccessPathFolding</c>）先落位后直接跳过多余的遗留兜底趟。</item>
/// </list>
/// </summary>
internal static class SemanticPhaseRunner
{
    private const int DefaultMaxExpressionDepth = 1024;

    /// <summary>最多执行 <paramref name="maxRounds"/> 轮；某轮未返回新方法实例时立即收敛退出，每轮校验取消令牌与表达式深度。</summary>
    public static SemanticMethod RunFixpoint(
        SemanticMethod method,
        int maxRounds,
        Func<SemanticMethod, SemanticMethod> roundBody,
        bool dceOnChange = false,
        CancellationToken cancellationToken = default,
        string? stageName = null,
        int maxExpressionDepth = DefaultMaxExpressionDepth)
    {
        var current = method;
        for (var round = 0; round < maxRounds; round++)
        {
            cancellationToken.ThrowIfCancellationRequested();
            var next = roundBody(current);
            if (ReferenceEquals(next, current))
            {
                break;
            }

            var previous = current;
            var candidate = dceOnChange ? DeadLocalElimination.Apply(next).Method : next;
            if (maxExpressionDepth > 0)
            {
                var depth = SemanticExpressionWalk.MaxDepth(candidate);
                if (depth > maxExpressionDepth)
                {
                    previous.Diagnostics.Warn(
                        "PHASE_DEPTH_STOP",
                        $"表达式嵌套深度达到上限：{(stageName ?? "fixpoint")} 第 {round + 1} 轮后最深 {depth} 层（上限 {maxExpressionDepth}），已回退至上一收敛轮次。");
                    break;
                }
            }

            current = candidate;
        }

        if (!ReferenceEquals(current, method))
        {
            current.Locals.SyncFromBlocks(current.Blocks);
        }

        return current;
    }

    /// <summary>同步方法级局部符号表，默认校验全部结构性错误（SEM003/SEM005–SEM008）及局部类型矛盾（SEM002）。</summary>
    public static SemanticMethod SyncAndAudit(SemanticMethod method)
    {
        method.Locals.SyncFromBlocks(method.Blocks);
        var mode = Environment.GetEnvironmentVariable("IL2CPP_VERIFY_SEMANTIC");
        if (mode == "0")
        {
            return method;
        }

        var report = SemanticInvariantVerifier.Verify(method, DefaultMaxExpressionDepth);
        var includeAllWarnings = mode == "1";
        foreach (var issue in report.Issues)
        {
            if (issue.Severity == Model.DiagnosticSeverity.Error)
            {
                method.Diagnostics.Error(issue.Code, issue.Message);
            }
            else if (issue.Severity == Model.DiagnosticSeverity.Warning
                && (includeAllWarnings || string.Equals(issue.Code, "SEM002", StringComparison.Ordinal)))
            {
                method.Diagnostics.Warn(issue.Code, issue.Message);
            }
        }

        return method;
    }

    /// <summary>
    /// 执行带结构不变量硬门禁的语义阶段：若改写产生无效控制流/重复块/超深表达式（<see cref="SemanticInvariantReport.IsValid"/> == false），
    /// 自动回滚至改写前的合法方法并记入诊断，防止坏 IR 向下游级联放大。
    /// </summary>
    public static SemanticMethod RunVerified(
        SemanticMethod method,
        string phaseName,
        Func<SemanticMethod, SemanticMethod> transform,
        int maxExpressionDepth = DefaultMaxExpressionDepth)
    {
        SemanticMethod candidate;
        try
        {
            candidate = transform(method);
        }
        catch (Exception exception) when (exception is not OperationCanceledException)
        {
            method.Diagnostics.Warn(
                "PHASE_FAULT_ROLLBACK",
                $"阶段 {phaseName} 抛出异常 {exception.GetType().Name}（{exception.Message}），已自动回滚保持等价 IR。");
            return method;
        }

        if (ReferenceEquals(candidate, method))
        {
            return method;
        }

        var report = SemanticInvariantVerifier.Verify(candidate, maxExpressionDepth);
        if (!report.IsValid)
        {
            var first = report.Issues.First(i => i.Severity == Model.DiagnosticSeverity.Error);
            method.Diagnostics.Warn(
                "PHASE_ROLLBACK",
                $"阶段 {phaseName} 触发不变量违例 {first.Code}（{first.Message}），已自动回滚保持等价 IR。");
            return method;
        }

        return candidate;
    }

    /// <summary>仅当 <paramref name="after"/> 与 <paramref name="before"/> 不是同一实例时跑一次死局部消除。</summary>
    public static SemanticMethod DceIfChanged(SemanticMethod before, SemanticMethod after) =>
        ReferenceEquals(before, after) ? after : DeadLocalElimination.Apply(after).Method;

    /// <summary>方法里是否仍有可由 <c>AccessPathFolding</c> / <c>LocalTypeSolver</c> 解析的原始内存读写（与 <see cref="HasUnresolvedLoads"/> / <see cref="HasUnresolvedStores"/> 口径对齐）。</summary>
    public static bool HasUnresolvedMemoryOps(SemanticMethod method, bool includeStores, bool includeLoads)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (includeStores)
                {
                    if (statement is SemanticStatement.StoreIntrinsic store
                        && SemanticIntrinsicClassifier.IsUnresolvedStore(store.Kind))
                    {
                        return true;
                    }

                    if (statement is SemanticStatement.Expression
                        {
                            Value: SemanticExpression.RuntimeIntrinsic
                            {
                                Kind: SemanticIntrinsicKind.CallUnknown or SemanticIntrinsicKind.CallIndirect
                            }
                        })
                    {
                        return true;
                    }
                }

                if (includeLoads)
                {
                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
                            && SemanticIntrinsicClassifier.IsUnresolvedLoad(intrinsic.Kind))
                        {
                            return true;
                        }
                    }
                }
            }
        }

        return false;
    }

    /// <summary>方法里是否仍有未解出的原始加载、lane 读取或可能折叠的地址算术。</summary>
    public static bool HasUnresolvedLoads(SemanticMethod method)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
                        && SemanticIntrinsicClassifier.IsUnresolvedLoad(intrinsic.Kind))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    /// <summary>方法里是否仍有未解出的原始存储（<c>store.unknown</c> / <c>store.compound</c> / 语句级写屏障调用）。</summary>
    public static bool HasUnresolvedStores(SemanticMethod method)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.StoreIntrinsic store when SemanticIntrinsicClassifier.IsUnresolvedStore(store.Kind):
                        return true;
                    case SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic intrinsic
                    } when intrinsic.Kind is SemanticIntrinsicKind.CallUnknown or SemanticIntrinsicKind.CallIndirect:
                        return true;
                }
            }
        }

        return false;
    }
}
