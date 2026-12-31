using System.Collections.Immutable;

namespace Khymics.Decompiler.Ir;

/// <summary>
/// 语义方法级局部符号条目：为 <see cref="SemanticExpression.Local.Id"/> 提供集中、权威的声明类型、
/// 命名偏好、作用域段号（外层 = 0，嵌套 lambda >= 1）与语义标志（ref / 捕获）。
/// </summary>
public sealed record SemanticLocalSymbol(
    int Id,
    string? PreferredName,
    TypeConstraint DeclaredType,
    int ScopeBucket = 0,
    bool IsRefLocal = false,
    bool IsCaptured = false);

/// <summary>
/// 挂在 <see cref="SemanticMethod"/> 上的局部符号表，消除“同一 Local.Id 靠散落出现点各自携带不同类型”的歧义，
/// 并在方法块图重建与改写时随之保留。
/// </summary>
public sealed class SemanticLocalTable
{
    private readonly Dictionary<int, SemanticLocalSymbol> _symbols = [];

    public int Count => _symbols.Count;

    public IReadOnlyDictionary<int, SemanticLocalSymbol> Symbols => _symbols;

    public void Declare(SemanticLocalSymbol symbol)
    {
        ArgumentNullException.ThrowIfNull(symbol);
        _symbols[symbol.Id] = symbol;
    }

    public bool TryGet(int id, out SemanticLocalSymbol symbol) =>
        _symbols.TryGetValue(id, out symbol!);

    public void Remove(int id) => _symbols.Remove(id);

    public void CopyFrom(SemanticLocalTable other)
    {
        ArgumentNullException.ThrowIfNull(other);
        foreach (var pair in other._symbols)
        {
            _symbols[pair.Key] = pair.Value;
        }
    }

    /// <summary>从当前方法块图的定义、使用与闭包捕获中同步/补全符号表条目。</summary>
    public void SyncFromBlocks(IReadOnlyList<SemanticBlock> blocks)
    {
        var captured = new HashSet<int>();
        var enclosingBuckets = new HashSet<int> { 0 };
        void ScanStatements(IEnumerable<SemanticStatement> statements, int currentBucket)
        {
            var added = currentBucket >= 0 && enclosingBuckets.Add(currentBucket);
            foreach (var statement in statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local defined })
                {
                    ObserveLocal(defined, isCaptured: captured.Contains(defined.Id), allowRefLocal: true);
                }

                ScanExpressions(SemanticExpressionWalk.Roots(statement), currentBucket);
            }

            if (added)
            {
                enclosingBuckets.Remove(currentBucket);
            }
        }

        void MarkCapturedIfEnclosing(int localId, int currentBucket)
        {
            var bucket = SemanticLocalRenumbering.Bucket(localId);
            if (bucket != currentBucket && enclosingBuckets.Contains(bucket))
            {
                captured.Add(localId);
            }
        }

        void PushChildren(SemanticExpression expr, Stack<SemanticExpression> stack, List<SemanticExpression> children)
        {
            children.Clear();
            children.AddRange(SemanticExpressionWalk.Children(expr));
            for (var i = children.Count - 1; i >= 0; i--)
            {
                stack.Push(children[i]);
            }
        }

        void ScanExpressions(IEnumerable<SemanticExpression> roots, int currentBucket)
        {
            var stack = new Stack<SemanticExpression>();
            var children = new List<SemanticExpression>(4);
            foreach (var root in roots)
            {
                stack.Push(root);
            }

            while (stack.Count > 0)
            {
                var expr = stack.Pop();
                switch (expr)
                {
                    case SemanticExpression.Local local:
                        MarkCapturedIfEnclosing(local.Id, currentBucket);
                        ObserveLocal(local, isCaptured: captured.Contains(local.Id), allowRefLocal: false);
                        break;
                    case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed }:
                        MarkCapturedIfEnclosing(addressed.Id, currentBucket);
                        ObserveLocal(addressed, isCaptured: captured.Contains(addressed.Id), allowRefLocal: false);
                        break;
                    case SemanticExpression.Call call:
                        if (call.StructureReturn is SemanticExpression.Local callSret)
                        {
                            MarkCapturedIfEnclosing(callSret.Id, currentBucket);
                            ObserveLocal(callSret, isCaptured: captured.Contains(callSret.Id), allowRefLocal: false);
                        }

                        if (!call.ParameterTypes.IsDefaultOrEmpty)
                        {
                            var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                            for (var i = 0; i < count; i++)
                            {
                                if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                                    && call.Arguments[i] is SemanticExpression.Local byRefArg)
                                {
                                    MarkCapturedIfEnclosing(byRefArg.Id, currentBucket);
                                    ObserveLocal(byRefArg, isCaptured: captured.Contains(byRefArg.Id), allowRefLocal: false);
                                }
                            }
                        }

                        PushChildren(call, stack, children);
                        break;
                    case SemanticExpression.NewObject created:
                        if (!created.ParameterTypes.IsDefaultOrEmpty)
                        {
                            var count = Math.Min(created.Arguments.Length, created.ParameterTypes.Length);
                            for (var i = 0; i < count; i++)
                            {
                                if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                                    && created.Arguments[i] is SemanticExpression.Local byRefArg)
                                {
                                    MarkCapturedIfEnclosing(byRefArg.Id, currentBucket);
                                    ObserveLocal(byRefArg, isCaptured: captured.Contains(byRefArg.Id), allowRefLocal: false);
                                }
                            }
                        }

                        PushChildren(created, stack, children);
                        break;
                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        if (intrinsic.StructureReturn is SemanticExpression.Local intrinsicSret)
                        {
                            MarkCapturedIfEnclosing(intrinsicSret.Id, currentBucket);
                            ObserveLocal(intrinsicSret, isCaptured: captured.Contains(intrinsicSret.Id), allowRefLocal: false);
                        }

                        PushChildren(intrinsic, stack, children);
                        break;
                    case SemanticExpression.Lambda lambda:
                        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
                        var lambdaBucket = lambda.Graph is { } graph
                            ? SemanticLocalRenumbering.InferOwnBucket(graph, enclosingBuckets)
                            : InferBodyBucket(lambda.Body, enclosingBuckets);
                        ScanStatements(lambda.BodyStatements, lambdaBucket >= 0 ? lambdaBucket : -1);
                        break;
                    default:
                        PushChildren(expr, stack, children);
                        break;
                }
            }
        }

        ScanStatements(blocks.SelectMany(block => block.Statements), 0);

        if (captured.Count > 0)
        {
            foreach (var id in captured)
            {
                if (_symbols.TryGetValue(id, out var sym) && !sym.IsCaptured)
                {
                    _symbols[id] = sym with { IsCaptured = true };
                }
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

    private void ObserveLocal(SemanticExpression.Local local, bool isCaptured, bool allowRefLocal)
    {
        local = local.WithoutRefinement();
        var isRef = allowRefLocal && local.Type is TypeConstraint.ManagedByRef;
        if (_symbols.TryGetValue(local.Id, out var existing))
        {
            var nextType = existing.DeclaredType;
            if (existing.DeclaredType is TypeConstraint.Unknown && local.Type is not TypeConstraint.Unknown and not TypeConstraint.Conflict)
            {
                nextType = local.Type;
            }
            else if (local.Type is not TypeConstraint.Unknown and not TypeConstraint.Conflict
                && existing.DeclaredType is not TypeConstraint.Unknown
                && TypeConstraintMerger.Merge(existing.DeclaredType, local.Type) is { } merged and not TypeConstraint.Conflict)
            {
                nextType = merged;
            }

            var nextName = existing.PreferredName ?? local.PreferredName;
            _symbols[local.Id] = existing with
            {
                DeclaredType = nextType,
                PreferredName = nextName,
                IsRefLocal = existing.IsRefLocal || isRef,
                IsCaptured = existing.IsCaptured || isCaptured
            };
            return;
        }

        _symbols[local.Id] = new SemanticLocalSymbol(
            local.Id,
            local.PreferredName,
            local.Type is TypeConstraint.Conflict ? new TypeConstraint.Unknown(local.Evidence) : local.Type,
            SemanticLocalRenumbering.Bucket(local.Id),
            IsRefLocal: isRef,
            IsCaptured: isCaptured);
    }
}
