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
            var added = enclosingBuckets.Add(currentBucket);
            foreach (var statement in statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local defined })
                {
                    ObserveLocal(defined, isCaptured: captured.Contains(defined.Id));
                }

                ScanExpressions(SemanticExpressionWalk.Roots(statement), currentBucket);
            }

            if (added)
            {
                enclosingBuckets.Remove(currentBucket);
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
                        if (SemanticLocalRenumbering.Bucket(local.Id) != currentBucket
                            && enclosingBuckets.Contains(SemanticLocalRenumbering.Bucket(local.Id)))
                        {
                            captured.Add(local.Id);
                        }

                        break;
                    case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed }:
                        ObserveLocal(addressed, isCaptured: captured.Contains(addressed.Id));
                        if (SemanticLocalRenumbering.Bucket(addressed.Id) != currentBucket
                            && enclosingBuckets.Contains(SemanticLocalRenumbering.Bucket(addressed.Id)))
                        {
                            captured.Add(addressed.Id);
                        }

                        break;
                    case SemanticExpression.Lambda lambda:
                        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
                        var lambdaBucket = lambda.Graph is { } graph
                            ? SemanticLocalRenumbering.OwnBucket(graph)
                            : InferBodyBucket(lambda.Body);
                        ScanStatements(lambda.BodyStatements, lambdaBucket >= 0 ? lambdaBucket : currentBucket + 1);
                        break;
                    default:
                        children.Clear();
                        children.AddRange(SemanticExpressionWalk.Children(expr));
                        for (var i = children.Count - 1; i >= 0; i--)
                        {
                            stack.Push(children[i]);
                        }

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

    private static int InferBodyBucket(ImmutableArray<SemanticStatement> body)
    {
        var own = -1;
        foreach (var statement in body)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: >= SemanticLocalRenumbering.NestedBase } local })
            {
                var bucket = SemanticLocalRenumbering.Bucket(local.Id);
                if (bucket > own)
                {
                    own = bucket;
                }
            }
        }

        return own;
    }

    private void ObserveLocal(SemanticExpression.Local local, bool isCaptured)
    {
        var isRef = local.Type is TypeConstraint.ManagedByRef;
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
