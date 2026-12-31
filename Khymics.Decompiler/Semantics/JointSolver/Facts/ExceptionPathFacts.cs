using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 失败路径的可观察效果只剩一次抛出时，记录异常的来源。普通构造只证明异常类型，
/// 还须由调用方证明保留边上的访问会抛出相同异常。未知调用的返回值不证明异常类型。
/// </summary>
internal readonly record struct ExceptionPathFacts(string? Name, bool RuntimeRaised, bool Synthetic)
{
    public bool Implicit(string expected) => Synthetic || RuntimeRaised && Name == expected;

    // An explicit raise may be the only operation with an exceptional edge.
    // Ignore empty jump blocks, but keep the handler set of the actual throw
    // and require every operation used to construct it to agree.
    internal static bool TryProtectedThrow(int start, IReadOnlyDictionary<int, SemanticBlock> blocks,
        string expected, out SemanticBlock source, out ExceptionPathFacts facts, bool allowObservableWrites = false)
    {
        source = null!;
        facts = default;
        var current = start;
        HashSet<int>? visited = null;
        while (blocks.TryGetValue(current, out var block))
        {
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty
                || block.Statements.IsDefaultOrEmpty
                || block.Statements[^1] is not SemanticStatement.Branch jump
                || !block.Statements[..^1].All(s => s is SemanticStatement.Assign { Target: SemanticExpression.Local }))
            {
                source = block;
                facts = Solve(start, blocks, block, allowObservableWrites);
                return facts.Name == expected;
            }
            if (!(visited ??= []).Add(current)) return false;
            current = jump.TargetBlock;
        }
        return false;
    }

    internal static bool SameHandlers(SemanticBlock left, SemanticBlock right,
        IReadOnlyDictionary<int, SemanticBlock>? blocks = null)
    {
        var a = left.ExceptionSuccessors.AsSpan();
        var b = right.ExceptionSuccessors.AsSpan();
        if (a.SequenceEqual(b)) return true;
        if (blocks is null || a.Length != b.Length) return false;
        for (int i = 0; i < a.Length; ++i)
        {
            if (a[i] == b[i]) continue;
            var ha = Handler(a[i], blocks);
            var hb = Handler(b[i], blocks);
            if (ha != hb && !EquivalentFaultSubgraphs(ha, hb, blocks)) return false;
        }
        return true;
    }

    private static bool EquivalentFaultSubgraphs(
        int rootA,
        int rootB,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var blockMap = new Dictionary<int, int>();
        var localMap = new Dictionary<int, int>();
        return MatchBlock(rootA, rootB, 0);

        bool MatchBlock(int idA, int idB, int depth)
        {
            if (idA == idB) return true;
            if (depth > 6) return false;
            if (blockMap.TryGetValue(idA, out var mappedB)) return mappedB == idB;
            if (!blocks.TryGetValue(idA, out var blkA) || !blocks.TryGetValue(idB, out var blkB)) return false;
            if (!blkA.ExceptionSuccessors.AsSpan().SequenceEqual(blkB.ExceptionSuccessors.AsSpan())) return false;
            if (blkA.Statements.Length != blkB.Statements.Length) return false;
            blockMap[idA] = idB;

            for (int i = 0; i < blkA.Statements.Length; i++)
            {
                if (!MatchStmt(blkA.Statements[i], blkB.Statements[i], depth)) return false;
            }
            return true;
        }

        bool MatchStmt(SemanticStatement sa, SemanticStatement sb, int depth)
        {
            switch (sa, sb)
            {
                case (SemanticStatement.Assign { Target: SemanticExpression.Local la, Value: var va },
                      SemanticStatement.Assign { Target: SemanticExpression.Local lb, Value: var vb }):
                    if (!MatchExpr(va, vb)) return false;
                    if (localMap.TryGetValue(la.Id, out var prevB)) return prevB == lb.Id;
                    localMap[la.Id] = lb.Id;
                    return true;
                case (SemanticStatement.Expression ea, SemanticStatement.Expression eb):
                    return MatchExpr(ea.Value, eb.Value);
                case (SemanticStatement.Throw ta, SemanticStatement.Throw tb):
                    return MatchExpr(ta.Value, tb.Value);
                case (SemanticStatement.Branch ba, SemanticStatement.Branch bb):
                    return MatchBlock(ba.TargetBlock, bb.TargetBlock, depth + 1);
                case (SemanticStatement.ConditionalBranch ca, SemanticStatement.ConditionalBranch cb):
                    return MatchExpr(ca.Condition, cb.Condition)
                        && MatchBlock(ca.TrueBlock, cb.TrueBlock, depth + 1)
                        && MatchBlock(ca.FalseBlock, cb.FalseBlock, depth + 1);
                default:
                    return false;
            }
        }

        bool MatchExpr(SemanticExpression? ea, SemanticExpression? eb)
        {
            if (ea is null || eb is null) return ea is null && eb is null;
            return (ea, eb) switch
            {
                (SemanticExpression.Local la, SemanticExpression.Local lb) =>
                    localMap.TryGetValue(la.Id, out var mapped) ? mapped == lb.Id : la.Id == lb.Id,
                (SemanticExpression.Parameter pa, SemanticExpression.Parameter pb) => pa.Index == pb.Index,
                (SemanticExpression.Constant ca, SemanticExpression.Constant cb) => Equals(ca.Value, cb.Value),
                (SemanticExpression.Field fa, SemanticExpression.Field fb) =>
                    fa.IsStatic == fb.IsStatic && fa.Key == fb.Key && MatchExpr(fa.Receiver, fb.Receiver),
                (SemanticExpression.Unary ua, SemanticExpression.Unary ub) =>
                    ua.Operator == ub.Operator && MatchExpr(ua.Operand, ub.Operand),
                (SemanticExpression.Binary ba, SemanticExpression.Binary bb) =>
                    ba.Operator == bb.Operator && MatchExpr(ba.Left, bb.Left) && MatchExpr(ba.Right, bb.Right),
                (SemanticExpression.Call ca, SemanticExpression.Call cb) =>
                    ca.Method == cb.Method
                    && ca.DisplayName == cb.DisplayName
                    && ca.Dispatch == cb.Dispatch
                    && ca.Arguments.Length == cb.Arguments.Length
                    && MatchExpr(ca.Receiver, cb.Receiver)
                    && ca.Arguments.Zip(cb.Arguments).All(p => MatchExpr(p.First, p.Second)),
                (SemanticExpression.RuntimeIntrinsic ra, SemanticExpression.RuntimeIntrinsic rb) =>
                    ra.Name == rb.Name
                    && ra.Arguments.Length == rb.Arguments.Length
                    && ra.Arguments.Zip(rb.Arguments).All(p => MatchExpr(p.First, p.Second)),
                _ => false
            };
        }
    }

    private static int Handler(int start, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = start;
        HashSet<int>? seen = null;
        while (blocks.TryGetValue(current, out var block) && block.ExceptionSuccessors.IsDefaultOrEmpty
            && block.Statements is [SemanticStatement.Branch jump])
        {
            if (!(seen ??= []).Add(current)) return start;
            current = jump.TargetBlock;
        }
        return blocks.ContainsKey(current) ? current : start;
    }

    public static ExceptionPathFacts Solve(int start, IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticBlock? protectedBy = null, bool allowObservableWrites = false)
    {
        // 只沿无条件边传播，φ 拷贝链不设固定跳数。路径内至多允许构造一个异常对象。
        HashSet<int>? visited = null;
        HashSet<int>? writes = null;
        HashSet<int>? throwPath = null;
        var path = new Path();
        var current = start;
        while (blocks.TryGetValue(current, out var block) && !block.Statements.IsDefaultOrEmpty)
        {
            if (protectedBy is not null && block.Statements is not [SemanticStatement.Branch]
                && !SameHandlers(protectedBy, block, blocks))
            {
                return default;
            }

            (throwPath ??= []).Add(current);
            var statements = block.Statements;
            var end = statements[^1];
            for (var index = 0; index < statements.Length - 1; index++)
            {
                if (!path.Append(statements[index]))
                {
                    return default;
                }
                if (!block.ExceptionSuccessors.IsDefaultOrEmpty
                    && statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                    (writes ??= []).Add(local.Id);
            }

            if (end is not SemanticStatement.Branch jump)
            {
                if (!path.Append(end) || !allowObservableWrites && writes is not null && Observable(writes, block, blocks, throwPath)) return default;
                return path.Result;
            }

            if (!(visited ??= []).Add(current))
            {
                return default;
            }

            current = jump.TargetBlock;
        }

        return default;
    }

    // A handler can observe assignments made before the throw, including via a
    // shared landing pad, iff at least one written local has an upward-exposed
    // read reachable from the throw's exception successors before being overwritten.
    private static bool Observable(
        HashSet<int> writes,
        SemanticBlock source,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        HashSet<int>? throwPath = null)
    {
        if (source.ExceptionSuccessors.IsDefaultOrEmpty) return false;
        foreach (var writtenId in writes)
        {
            if (IsUpwardExposedFromHandlers(writtenId, source, blocks, throwPath))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsUpwardExposedFromHandlers(
        int targetLocalId,
        SemanticBlock source,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        HashSet<int>? throwPath)
    {
        var pending = new Stack<int>(source.ExceptionSuccessors);
        var seen = new HashSet<int>();
        var registry = SemanticReachability.CurrentRegistry;
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id)) continue;
            if (!blocks.TryGetValue(id, out var block)) return true;

            var killed = false;
            foreach (var statement in block.Statements)
            {
                if (ReadsLocal(statement, targetLocalId))
                {
                    return true;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned }
                    && assigned.Id == targetLocalId)
                {
                    killed = true;
                    foreach (var exc in block.ExceptionSuccessors)
                    {
                        pending.Push(exc);
                    }

                    break;
                }

                if (statement is SemanticStatement.IndirectBranch indirect)
                {
                    if (registry is not null
                        && SemanticJumpTables.Registered(indirect, registry) is { } registered
                        && registered.All(blocks.ContainsKey))
                    {
                        foreach (var target in registered)
                        {
                            pending.Push(target);
                        }
                    }
                    else
                    {
                        foreach (var candidateId in blocks.Keys)
                        {
                            if (throwPath?.Contains(candidateId) != true)
                            {
                                pending.Push(candidateId);
                            }
                        }
                    }
                }
            }

            if (!killed)
            {
                foreach (var next in SemanticReachability.Successors(block))
                {
                    pending.Push(next);
                }
            }
        }

        return false;
    }

    private static bool ReadsLocal(SemanticStatement statement, int localId)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs })
        {
            foreach (var node in SemanticExpressionWalk.All(rhs))
            {
                if (node is SemanticExpression.Local local && local.Id == localId)
                {
                    return true;
                }
            }

            return false;
        }

        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.Local local && local.Id == localId)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>CFG 和结构化块按求值顺序输入同一个状态。只有最后一条语句能终结路径。</summary>
    internal struct Path
    {
        private HashSet<int>? _aliases;
        private string? _created;
        private bool _pendingCall;
        public ExceptionPathFacts Result { get; private set; }

        public bool Append(SemanticStatement statement)
        {
            if (Result != default)
            {
                return false;
            }

            if (SyntheticNoreturn.IsTerminator(statement) && _created is null)
            {
                Result = new(null, false, true);
                return true;
            }

            // 未绑定的调用仅能紧邻已证不返回的终结符，不能据此推断后续显式 throw 的类型。
            if (_pendingCall)
            {
                return false;
            }

            if (statement is SemanticStatement.Throw thrown)
            {
                var name = thrown.Value switch
                {
                    SemanticExpression.NewObject direct when _created is null => ExceptionName(direct),
                    SemanticExpression.Local local when _aliases?.Contains(local.Id) == true => _created,
                    _ => null
                };
                if (name is null)
                {
                    return false;
                }

                Result = new(name, thrown.RuntimeRaised, false);
                return true;
            }

            if (IsNativeTerminatorCall(statement))
            {
                _pendingCall = true;
                return true;
            }

            if (statement is SemanticStatement.Expression expr && SemanticAbi.IsPlaceholder(expr.Value))
            {
                return true;
            }

            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } target,
                    Value: var value
                })
            {
                return false;
            }

            if (value is SemanticExpression.NewObject construction)
            {
                if (_created is not null || ExceptionName(construction) is not { } name)
                {
                    return false;
                }

                _created = name;
                _aliases = [target.Id];
            }
            else if (value is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } source
                && _aliases?.Contains(source.Id) == true)
            {
                _aliases.Add(target.Id);
            }
            else
            {
                if (!SemanticAbi.IsPlaceholder(value) && !ConditionEvaluation.CanDiscard(value))
                {
                    return false;
                }

                _aliases?.Remove(target.Id);
            }

            return true;
        }
    }

    private static string? ExceptionName(SemanticExpression.NewObject value) =>
        value.ObjectType is { Namespace: "System", IsConstructed: false } type
        && TypeKey.IsCoreLibAssembly(type.Assembly)
        && (value.Arguments.IsDefaultOrEmpty
            || value.Arguments is [SemanticExpression.Constant { Value: "" }])
        && (value.ParameterTypes.IsDefaultOrEmpty
            || value.Arguments is [SemanticExpression.Constant { Value: "" }] && value.ParameterTypes.Length <= 1)
        && value.Members.IsDefaultOrEmpty
        && value.CollectionItems.IsDefaultOrEmpty
            ? type.Name
            : null;

    private static bool IsNativeTerminatorCall(SemanticStatement statement) =>
        (statement switch
        {
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } } assign => assign.Value,
            _ => null
        }) is SemanticExpression.RuntimeIntrinsic
        {
            Kind: SemanticIntrinsicKind.CallUnknown,
            Operation: null,
            StructureReturn: null,
            CallsResolvedMethod: false
        } call && (call.Arguments.IsDefaultOrEmpty || call.Arguments.All(ConditionEvaluation.CanDiscard));
}
