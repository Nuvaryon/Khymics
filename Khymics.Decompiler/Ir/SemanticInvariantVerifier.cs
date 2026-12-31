using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Ir;

public sealed record SemanticInvariantIssue(
    string Code,
    DiagnosticSeverity Severity,
    string Message,
    int? BlockId = null,
    int? LocalId = null);

public sealed record SemanticInvariantReport(
    ImmutableArray<SemanticInvariantIssue> Issues)
{
    public bool IsValid => Issues.All(issue => issue.Severity != DiagnosticSeverity.Error);

    public bool HasWarnings => Issues.Any(issue => issue.Severity == DiagnosticSeverity.Warning);
}

/// <summary>
/// 语义 IR 结构、控制流、定义-使用与类型一致性校验器：
/// 用来在阶段边界捕获悬空跳转边、未定义局部读取、同一局部矛盾类型、表达式深度失控与非法 StoreIntrinsic 结构。
/// </summary>
public static class SemanticInvariantVerifier
{
    public static SemanticInvariantReport Verify(
        SemanticMethod method,
        int maxExpressionDepth = 1024)
    {
        ArgumentNullException.ThrowIfNull(method);
        var issues = ImmutableArray.CreateBuilder<SemanticInvariantIssue>();
        if (maxExpressionDepth > 0)
        {
            var depth = SemanticExpressionWalk.MaxDepth(method);
            if (depth > maxExpressionDepth)
            {
                issues.Add(new SemanticInvariantIssue(
                    "SEM003",
                    DiagnosticSeverity.Error,
                    $"表达式最大嵌套深度 {depth} 超过上限 {maxExpressionDepth}。"));
                return new SemanticInvariantReport(issues.ToImmutable());
            }
        }

        var localTypes = new Dictionary<int, TypeConstraint>();
        var conflictedLocals = new HashSet<int>();
        VerifyMethodScope(
            method,
            scopeBucket: 0,
            enclosingBuckets: new HashSet<int>(),
            localTypes,
            conflictedLocals,
            issues,
            parentReadLocals: null);

        return new SemanticInvariantReport(issues.ToImmutable());
    }

    private static void VerifyMethodScope(
        SemanticMethod method,
        int scopeBucket,
        IReadOnlySet<int> enclosingBuckets,
        Dictionary<int, TypeConstraint> localTypes,
        HashSet<int> conflictedLocals,
        ImmutableArray<SemanticInvariantIssue>.Builder issues,
        Dictionary<int, int>? parentReadLocals)
    {
        var blockIds = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (!blockIds.Add(block.Id))
            {
                issues.Add(new SemanticInvariantIssue(
                    "SEM005",
                    DiagnosticSeverity.Error,
                    $"重复的基本块编号 B{block.Id}。",
                    BlockId: block.Id));
            }
        }

        if (method.Blocks.Count > 0 && !blockIds.Contains(method.EntryBlockId))
        {
            issues.Add(new SemanticInvariantIssue(
                "SEM006",
                DiagnosticSeverity.Error,
                $"入口块 B{method.EntryBlockId} 不存在于方法块表中。",
                BlockId: method.EntryBlockId));
        }

        var definedLocals = new HashSet<int>();
        var readLocals = new Dictionary<int, int>();

        foreach (var block in method.Blocks)
        {
            foreach (var exTarget in block.ExceptionSuccessors)
            {
                if (!blockIds.Contains(exTarget))
                {
                    issues.Add(new SemanticInvariantIssue(
                        "SEM007",
                        DiagnosticSeverity.Error,
                        $"块 B{block.Id} 的异常后继 B{exTarget} 不存在。",
                        BlockId: block.Id));
                }
            }

            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Branch branch when !blockIds.Contains(branch.TargetBlock):
                        issues.Add(new SemanticInvariantIssue(
                            "SEM008",
                            DiagnosticSeverity.Error,
                            $"块 B{block.Id} 跳转到不存在的块 B{branch.TargetBlock}。",
                            BlockId: block.Id));
                        break;
                    case SemanticStatement.ConditionalBranch cond:
                        if (!blockIds.Contains(cond.TrueBlock))
                        {
                            issues.Add(new SemanticInvariantIssue(
                                "SEM008",
                                DiagnosticSeverity.Error,
                                $"块 B{block.Id} 条件真分支跳转到不存在的块 B{cond.TrueBlock}。",
                                BlockId: block.Id));
                        }

                        if (!blockIds.Contains(cond.FalseBlock))
                        {
                            issues.Add(new SemanticInvariantIssue(
                                "SEM008",
                                DiagnosticSeverity.Error,
                                $"块 B{block.Id} 条件假分支跳转到不存在的块 B{cond.FalseBlock}。",
                                BlockId: block.Id));
                        }

                        break;
                    case SemanticStatement.StoreIntrinsic store when store.ValueCount > 0 && store.ValueCount >= store.Arguments.Length:
                        issues.Add(new SemanticInvariantIssue(
                            "SEM004",
                            DiagnosticSeverity.Warning,
                            $"块 B{block.Id} 的 {store.Name} 声明了 ValueCount={store.ValueCount}，但总参数只有 {store.Arguments.Length} 个。",
                            BlockId: block.Id));
                        break;
                }

                VerifyStatementInScope(
                    statement,
                    block.Id,
                    scopeBucket,
                    enclosingBuckets,
                    definedLocals,
                    readLocals,
                    localTypes,
                    conflictedLocals,
                    issues);
            }
        }

        FinalizeScopeReads(scopeBucket, enclosingBuckets, definedLocals, readLocals, issues, parentReadLocals);
    }

    private static void VerifyStatementsScope(
        ImmutableArray<SemanticStatement> statements,
        int defaultBlockId,
        int scopeBucket,
        IReadOnlySet<int> enclosingBuckets,
        Dictionary<int, TypeConstraint> localTypes,
        HashSet<int> conflictedLocals,
        ImmutableArray<SemanticInvariantIssue>.Builder issues,
        Dictionary<int, int>? parentReadLocals)
    {
        var definedLocals = new HashSet<int>();
        var readLocals = new Dictionary<int, int>();

        foreach (var statement in statements)
        {
            VerifyStatementInScope(
                statement,
                defaultBlockId,
                scopeBucket,
                enclosingBuckets,
                definedLocals,
                readLocals,
                localTypes,
                conflictedLocals,
                issues);
        }

        FinalizeScopeReads(scopeBucket, enclosingBuckets, definedLocals, readLocals, issues, parentReadLocals);
    }

    private static void VerifyStatementInScope(
        SemanticStatement statement,
        int blockId,
        int scopeBucket,
        IReadOnlySet<int> enclosingBuckets,
        HashSet<int> definedLocals,
        Dictionary<int, int> readLocals,
        Dictionary<int, TypeConstraint> localTypes,
        HashSet<int> conflictedLocals,
        ImmutableArray<SemanticInvariantIssue>.Builder issues)
    {
        foreach (var expr in SemanticExpressionWalk.Evaluated(statement))
        {
            switch (expr)
            {
                case SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLocal }:
                    definedLocals.Add(addrLocal.Id);
                    break;
                case SemanticExpression.Call call:
                    if (call.StructureReturn is SemanticExpression.Local callSret)
                    {
                        definedLocals.Add(callSret.Id);
                    }

                    if (!call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                        for (var i = 0; i < count; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                                && call.Arguments[i] is SemanticExpression.Local byRefArg)
                            {
                                definedLocals.Add(byRefArg.Id);
                            }
                        }
                    }

                    break;
                case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                {
                    var count = Math.Min(created.Arguments.Length, created.ParameterTypes.Length);
                    for (var i = 0; i < count; i++)
                    {
                        if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                            && created.Arguments[i] is SemanticExpression.Local byRefArg)
                        {
                            definedLocals.Add(byRefArg.Id);
                        }
                    }

                    break;
                }
                case SemanticExpression.RuntimeIntrinsic { StructureReturn: SemanticExpression.Local intrinsicSret }:
                    definedLocals.Add(intrinsicSret.Id);
                    break;
                case SemanticExpression.Lambda lambda:
                {
                    System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
                    var childEnclosing = new HashSet<int>(enclosingBuckets);
                    if (scopeBucket >= 0)
                    {
                        childEnclosing.Add(scopeBucket);
                    }

                    if (lambda.Graph is { } graph)
                    {
                        var lambdaBucket = SemanticLocalRenumbering.InferOwnBucket(graph, childEnclosing);
                        VerifyMethodScope(
                            graph,
                            lambdaBucket,
                            childEnclosing,
                            localTypes,
                            conflictedLocals,
                            issues,
                            readLocals);
                    }
                    else if (!lambda.Body.IsDefaultOrEmpty)
                    {
                        var lambdaBucket = InferBodyBucket(lambda.Body, childEnclosing);
                        VerifyStatementsScope(
                            lambda.Body,
                            blockId,
                            lambdaBucket,
                            childEnclosing,
                            localTypes,
                            conflictedLocals,
                            issues,
                            readLocals);
                    }

                    break;
                }
            }
        }

        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal })
        {
            definedLocals.Add(targetLocal.Id);
            RecordLocalType(targetLocal, localTypes, conflictedLocals, issues, blockId);
            foreach (var expr in SemanticExpressionWalk.Evaluated(
                ((SemanticStatement.Assign)statement).Value))
            {
                if (expr is SemanticExpression.Local readLocal)
                {
                    readLocals.TryAdd(readLocal.Id, blockId);
                    RecordLocalType(readLocal, localTypes, conflictedLocals, issues, blockId);
                }
            }

            return;
        }

        foreach (var expr in SemanticExpressionWalk.Evaluated(statement))
        {
            if (expr is SemanticExpression.Local readLocal)
            {
                readLocals.TryAdd(readLocal.Id, blockId);
                RecordLocalType(readLocal, localTypes, conflictedLocals, issues, blockId);
            }
        }
    }

    private static void FinalizeScopeReads(
        int scopeBucket,
        IReadOnlySet<int> enclosingBuckets,
        HashSet<int> definedLocals,
        Dictionary<int, int> readLocals,
        ImmutableArray<SemanticInvariantIssue>.Builder issues,
        Dictionary<int, int>? parentReadLocals)
    {
        foreach (var (localId, blockId) in readLocals)
        {
            if (definedLocals.Contains(localId))
            {
                continue;
            }

            var bucket = SemanticLocalRenumbering.Bucket(localId);
            if (enclosingBuckets.Contains(bucket))
            {
                parentReadLocals?.TryAdd(localId, blockId);
                continue;
            }

            var belongsToCurrentScope = bucket == scopeBucket
                || (scopeBucket < 0 && bucket >= SemanticLocalRenumbering.MinBucket);
            if (belongsToCurrentScope)
            {
                issues.Add(new SemanticInvariantIssue(
                    "SEM001",
                    DiagnosticSeverity.Warning,
                    $"局部 v{localId} 在块 B{blockId} 中被读取，但在整个方法中没有任何赋值定义。",
                    BlockId: blockId,
                    LocalId: localId));
            }
        }
    }

    private static int InferBodyBucket(
        ImmutableArray<SemanticStatement> body,
        IReadOnlySet<int> enclosingBuckets)
    {
        var own = -1;
        foreach (var statement in body)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: >= SemanticLocalRenumbering.NestedBase } local })
            {
                var bucket = SemanticLocalRenumbering.Bucket(local.Id);
                if (!enclosingBuckets.Contains(bucket) && bucket > own)
                {
                    own = bucket;
                }
            }
        }

        if (own >= 0)
        {
            return own;
        }

        foreach (var statement in body)
        {
            foreach (var expr in SemanticExpressionWalk.Evaluated(statement))
            {
                if (expr is SemanticExpression.Local { Id: >= SemanticLocalRenumbering.NestedBase } local)
                {
                    var bucket = SemanticLocalRenumbering.Bucket(local.Id);
                    if (!enclosingBuckets.Contains(bucket) && bucket > own)
                    {
                        own = bucket;
                    }
                }
            }
        }

        return own;
    }

    private static void RecordLocalType(
        SemanticExpression.Local local,
        Dictionary<int, TypeConstraint> localTypes,
        HashSet<int> conflictedLocals,
        ImmutableArray<SemanticInvariantIssue>.Builder issues,
        int blockId)
    {
        if (local.Type is TypeConstraint.Unknown)
        {
            return;
        }

        if (!localTypes.TryGetValue(local.Id, out var previous))
        {
            localTypes[local.Id] = local.Type;
            return;
        }

        if (!TypeConstraintShape.Same(previous, local.Type) && conflictedLocals.Add(local.Id))
        {
            issues.Add(new SemanticInvariantIssue(
                "SEM002",
                DiagnosticSeverity.Warning,
                $"局部 v{local.Id} 同时携带不同的类型约束：{previous.GetType().Name} 与 {local.Type.GetType().Name}。",
                BlockId: blockId,
                LocalId: local.Id));
        }
    }
}
