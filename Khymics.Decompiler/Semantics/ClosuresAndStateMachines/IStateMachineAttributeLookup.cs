using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public enum StateMachineAttributeKind : byte
{
    Async = 1,
    Iterator = 2,
    AsyncIterator = 3
}

/// <summary>
/// 元数据驱动的状态机宿主↔状态机类型绑定与嵌套/泛型结构查询契约（读取 <c>[AsyncStateMachine]</c>、
/// <c>[IteratorStateMachine]</c>、<c>[AsyncIteratorStateMachine]</c> 特性、ECMA-335 <c>DeclaringType</c>
/// 嵌套关系与泛型形参映射），彻底消除启动方法重载串绑、混淆重命名误判或泛型实参错位。
/// </summary>
public interface IStateMachineAttributeLookup
{
    bool TryGetStateMachine(
        MethodKey hostMethod,
        out StateMachineAttributeKind kind,
        out TypeKey stateMachineType);

    bool TryGetStateMachine(
        SemanticMethod hostMethod,
        out StateMachineAttributeKind kind,
        out TypeKey stateMachineType) =>
        TryGetStateMachine(hostMethod.Method, out kind, out stateMachineType);

    bool IsNestedInType(TypeKey candidateNested, TypeKey candidateOuter) => false;

    bool IsImmediateNestedInType(TypeKey candidateNested, TypeKey candidateOuter) => false;

    bool IsCompilerStateMachineType(TypeKey type, out StateMachineAttributeKind kind)
    {
        kind = default;
        return false;
    }

    bool TryMapStateMachineTypeParameters(
        TypeKey stateMachineType,
        MethodKey hostMethod,
        out ImmutableDictionary<string, TypeKey> typeParameterMap)
    {
        typeParameterMap = ImmutableDictionary<string, TypeKey>.Empty;
        return false;
    }

    bool TryResolveFieldByMetadataIndex(
        TypeKey owner,
        int fieldIndex,
        out FieldKey fieldKey,
        out TypeConstraint fieldType)
    {
        fieldKey = default;
        fieldType = default!;
        return false;
    }

    bool TryResolveIteratorCurrentField(
        TypeKey machineType,
        out FieldKey fieldKey,
        out TypeConstraint fieldType)
    {
        fieldKey = default;
        fieldType = default!;
        return false;
    }
}

/// <summary>
/// 跨过程闭包与状态机分析期间保留被调方法自身 <see cref="Disassembly.JumpTableRegistry"/> / <see cref="Structuring.ISwitchStructureProvider"/>
/// 的内部桥接契约，避免把宿主方法（空的）跳转表错传给 <c>MoveNext</c> 导致稠密跳转表状态分发丢失。
/// </summary>
internal interface IClosureSwitchLookup
{
    void CaptureCurrentSwitchProvider(SemanticMethod method, Structuring.ISwitchStructureProvider? switches);

    Structuring.ISwitchStructureProvider? GetClosureSwitchProvider(SemanticMethod closureMethod);

    Disassembly.JumpTableRegistry? GetClosureJumpTableRegistry(SemanticMethod closureMethod);
}

internal static class ClosureSwitchHelper
{
    public static Disassembly.JumpTableRegistry? ExtractRegistry(Structuring.ISwitchStructureProvider? switches) =>
        switches switch
        {
            Structuring.JumpTableSwitchProvider direct => direct.Registry,
            NormalizingSwitchProvider norm => ExtractRegistry(norm.Inner),
            _ => SemanticReachability.CurrentRegistry
        };

    public static string? GetLastRejectReason(Structuring.ISwitchStructureProvider? switches) =>
        switches switch
        {
            Structuring.JumpTableSwitchProvider direct => direct.LastRejectReason,
            NormalizingSwitchProvider norm => norm.LastRejectReason,
            _ => null
        };

    public static Disassembly.JumpTableRegistry? SnapshotRegistryForMethod(
        SemanticMethod method,
        Disassembly.JumpTableRegistry? source)
    {
        if (source is null)
        {
            return null;
        }

        var snapshot = new Disassembly.JumpTableRegistry();
        var copied = 0;
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.IndirectBranch branch
                && Structuring.JumpTableSwitchProvider.TableOf(source, branch) is { } table)
            {
                snapshot.Add(table);
                copied++;
            }
        }

        return copied > 0 ? snapshot : source;
    }

    public sealed record CapturedJumpTableSnapshot(
        SemanticMethod StageMethod,
        Disassembly.JumpTableRegistry? Snapshot,
        Disassembly.JumpTableRegistry? Source,
        Structuring.ISwitchStructureProvider? Fallback);

    public static bool IsTableValidForBlocks(
        Disassembly.ResolvedJumpTable table,
        IReadOnlySet<int> blockIds)
    {
        foreach (var item in table.Cases)
        {
            if (!blockIds.Contains(item.Target.Id))
            {
                return false;
            }
        }

        return table.SparseLabel is null || blockIds.Contains(table.Default.Id);
    }

    private static Disassembly.ResolvedJumpTable? TryProjectTableToFinalBlocks(
        Disassembly.ResolvedJumpTable table,
        SemanticMethod stageMethod,
        IReadOnlySet<int> finalBlockIds)
    {
        if (IsTableValidForBlocks(table, finalBlockIds))
        {
            return table;
        }

        var stageBlocks = stageMethod.Blocks.ToDictionary(b => b.Id);
        int? ResolveCollapsed(int id)
        {
            if (finalBlockIds.Contains(id))
            {
                return id;
            }

            var cur = id;
            var seen = new HashSet<int>();
            while (seen.Add(cur)
                   && stageBlocks.TryGetValue(cur, out var blk)
                   && blk.Statements.LastOrDefault() is SemanticStatement.Branch jump)
            {
                cur = jump.TargetBlock;
                if (finalBlockIds.Contains(cur))
                {
                    return cur;
                }
            }

            return null;
        }

        var mappedCases = ImmutableArray.CreateBuilder<(long Case, BlockId Target)>(table.Cases.Length);
        foreach (var (caseVal, target) in table.Cases)
        {
            if (ResolveCollapsed(target.Id) is not { } resolvedId)
            {
                return null;
            }

            mappedCases.Add((caseVal, new BlockId(resolvedId)));
        }

        var mappedDefault = table.Default;
        if (table.SparseLabel is not null)
        {
            if (ResolveCollapsed(table.Default.Id) is not { } resolvedDefault)
            {
                return null;
            }

            mappedDefault = new BlockId(resolvedDefault);
        }
        else if (ResolveCollapsed(table.Default.Id) is { } optDefault)
        {
            mappedDefault = new BlockId(optDefault);
        }

        return table with
        {
            Cases = mappedCases.MoveToImmutable(),
            Default = mappedDefault
        };
    }

    private static int VariantSimilarityScore(SemanticMethod stageMethod, HashSet<(int BlockId, int LocalId)> finalBlockLocals)
    {
        if (ReferenceEquals(stageMethod, null) || finalBlockLocals.Count == 0)
        {
            return 0;
        }

        var score = 0;
        var seen = new HashSet<(int BlockId, int LocalId)>();
        foreach (var blk in stageMethod.Blocks)
        {
            foreach (var stmt in blk.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Local loc
                        && seen.Add((blk.Id, loc.Id))
                        && finalBlockLocals.Contains((blk.Id, loc.Id)))
                    {
                        score++;
                    }
                }
            }
        }

        return score;
    }

    public static Disassembly.JumpTableRegistry? BuildVerifiedSnapshot(
        IReadOnlyList<CapturedJumpTableSnapshot> captured,
        SemanticMethod method,
        out Disassembly.JumpTableRegistry? destinationSource,
        out Structuring.ISwitchStructureProvider? fallbackProvider)
    {
        destinationSource = captured.Count > 0 ? captured[^1].Source : null;
        fallbackProvider = captured.Count > 0 ? captured[^1].Fallback : null;
        if (captured.Count == 0)
        {
            return null;
        }

        var finalBlockLocals = new HashSet<(int BlockId, int LocalId)>();
        foreach (var blk in method.Blocks)
        {
            foreach (var stmt in blk.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Local loc)
                    {
                        finalBlockLocals.Add((blk.Id, loc.Id));
                    }
                }
            }
        }

        var rankedIndices = Enumerable.Range(0, captured.Count)
            .OrderByDescending(i => VariantSimilarityScore(captured[i].StageMethod, finalBlockLocals))
            .ThenByDescending(i => i)
            .ToArray();

        destinationSource = captured[rankedIndices[0]].Source ?? destinationSource;
        fallbackProvider = captured[rankedIndices[0]].Fallback ?? fallbackProvider;

        var blockIds = method.Blocks.Select(b => b.Id).ToHashSet();
        var branches = method.Blocks.SelectMany(b => b.Statements).OfType<SemanticStatement.IndirectBranch>().ToArray();
        if (branches.Length == 0)
        {
            return captured[rankedIndices[0]].Snapshot ?? captured[rankedIndices[0]].Source;
        }

        var combined = new Disassembly.JumpTableRegistry();
        var matchedAny = false;
        foreach (var branch in branches)
        {
            Disassembly.ResolvedJumpTable? resolved = null;
            foreach (var i in rankedIndices)
            {
                if (captured[i].Snapshot is { } snap
                    && Structuring.JumpTableSwitchProvider.TableOf(snap, branch) is { } candidate
                    && TryProjectTableToFinalBlocks(candidate, captured[i].StageMethod, blockIds) is { } projected)
                {
                    resolved = projected;
                    destinationSource ??= captured[i].Source;
                    break;
                }
            }

            if (resolved is null)
            {
                foreach (var i in rankedIndices)
                {
                    if (captured[i].Source is { } src
                        && Structuring.JumpTableSwitchProvider.TableOf(src, branch) is { } srcCandidate
                        && TryProjectTableToFinalBlocks(srcCandidate, captured[i].StageMethod, blockIds) is { } srcProjected)
                    {
                        resolved = srcProjected;
                        destinationSource ??= src;
                        break;
                    }
                }
            }

            if (resolved is not null)
            {
                combined.Add(resolved);
                matchedAny = true;
            }
        }

        if (!matchedAny)
        {
            return captured[rankedIndices[0]].Snapshot ?? captured[rankedIndices[0]].Source;
        }

        RestoreSnapshotInto(combined, destinationSource, method);
        return combined;
    }

    public static void RestoreSnapshotInto(
        Disassembly.JumpTableRegistry snapshot,
        Disassembly.JumpTableRegistry? destination,
        SemanticMethod method)
    {
        if (destination is null || ReferenceEquals(snapshot, destination))
        {
            return;
        }

        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.IndirectBranch branch
                && Structuring.JumpTableSwitchProvider.TableOf(snapshot, branch) is { } table)
            {
                destination.Add(table);
            }
        }
    }

    public static Structuring.ISwitchStructureProvider? FromCurrentRegistry() =>
        SemanticReachability.CurrentRegistry is { } registry
            ? new Structuring.JumpTableSwitchProvider(registry)
            : null;

    public static Structuring.ISwitchStructureProvider? WrapNormalizing(Structuring.ISwitchStructureProvider? inner) =>
        inner switch
        {
            null => null,
            NormalizingSwitchProvider already => already,
            _ => new NormalizingSwitchProvider(inner)
        };

    public static Structuring.ISwitchStructureProvider? ResolveForClosure(
        SemanticMethod closureMethod,
        IClosureMethodResolver? closures,
        Structuring.ISwitchStructureProvider? fallbackSwitches)
    {
        if ((closures as IClosureSwitchLookup)?.GetClosureSwitchProvider(closureMethod) is { } captured)
        {
            return WrapNormalizing(captured);
        }

        if (fallbackSwitches is not null)
        {
            return WrapNormalizing(fallbackSwitches);
        }

        return WrapNormalizing(FromCurrentRegistry());
    }

    public static IDisposable EnterClosureJumpTables(
        SemanticMethod closureMethod,
        IClosureMethodResolver? closures,
        Structuring.ISwitchStructureProvider? fallbackSwitches,
        out Disassembly.JumpTableRegistry? hostRegistry,
        out Disassembly.JumpTableRegistry? closureRegistry)
    {
        hostRegistry = SemanticReachability.CurrentRegistry
            ?? ExtractRegistry(fallbackSwitches);
        closureRegistry = (closures as IClosureSwitchLookup)?.GetClosureJumpTableRegistry(closureMethod)
            ?? hostRegistry;
        return closureRegistry is not null
            ? SemanticReachability.UseJumpTables(closureRegistry)
            : NoOpDisposable.Instance;
    }

    public static void MergeInlinedJumpTables(
        SemanticMethod inlinedHost,
        Disassembly.JumpTableRegistry? closureRegistry,
        Disassembly.JumpTableRegistry? hostRegistry)
    {
        if (closureRegistry is null || hostRegistry is null || ReferenceEquals(closureRegistry, hostRegistry))
        {
            return;
        }

        foreach (var stmt in inlinedHost.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.IndirectBranch branch
                && Structuring.JumpTableSwitchProvider.TableOf(closureRegistry, branch) is { } table)
            {
                hostRegistry.Add(table);
            }
        }
    }

    private sealed class NoOpDisposable : IDisposable
    {
        public static readonly NoOpDisposable Instance = new();

        public void Dispose()
        {
        }
    }

    private sealed class NormalizingSwitchProvider(Structuring.ISwitchStructureProvider inner)
        : Structuring.ISwitchStructureProvider
    {
        private readonly System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, SemanticMethod> _normalizedMethods = new();

        public Structuring.ISwitchStructureProvider Inner => inner;

        public string? LastRejectReason => (inner as Structuring.JumpTableSwitchProvider)?.LastRejectReason;

        public Structuring.SwitchStructure? GetSwitch(SemanticMethod method, SemanticBlock block)
        {
            if (inner.GetSwitch(method, block) is { } direct)
            {
                return direct;
            }

            if (block.Statements.LastOrDefault() is not SemanticStatement.IndirectBranch)
            {
                return null;
            }

            var normalized = _normalizedMethods.GetValue(method, BuildNormalizedGuardMethod);
            if (ReferenceEquals(normalized, method))
            {
                return null;
            }

            var normalizedBlock = normalized.Blocks.FirstOrDefault(b => b.Id == block.Id);
            return normalizedBlock is null ? null : inner.GetSwitch(normalized, normalizedBlock);
        }

        private static SemanticMethod BuildNormalizedGuardMethod(SemanticMethod method)
        {
            var changed = false;
            var blocks = new List<SemanticBlock>(method.Blocks.Count);
            foreach (var blk in method.Blocks)
            {
                if (blk.Statements.Length > 0
                    && blk.Statements[^1] is SemanticStatement.ConditionalBranch cb
                    && TryNormalizeNzcvGuard(blk, cb.Condition, out var nextCond))
                {
                    var stmts = blk.Statements.ToBuilder();
                    stmts[^1] = cb with { Condition = nextCond };
                    blocks.Add(blk with { Statements = stmts.MoveToImmutable() });
                    changed = true;
                }
                else
                {
                    blocks.Add(blk);
                }
            }

            if (!changed)
            {
                return method;
            }

            var rebuilt = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
            {
                EntryBlockId = method.EntryBlockId
            };
            rebuilt.CopyMetadataFrom(method, copyDiagnostics: false);
            foreach (var blk in blocks)
            {
                rebuilt.AddBlock(blk);
            }

            return rebuilt;
        }

        private static bool TryNormalizeNzcvGuard(
            SemanticBlock guardBlock,
            SemanticExpression condition,
            out SemanticExpression normalized)
        {
            normalized = null!;
            if (condition is not SemanticExpression.Binary { Operator: var op, Left: var lhs, Right: var rhs } bin)
            {
                return false;
            }

            if (IsZeroConstant(rhs) && TryExtractCompareOperands(guardBlock, lhs, out var cmpL, out var cmpR))
            {
                normalized = new SemanticExpression.Binary(op, cmpL, cmpR, bin.Type, bin.Evidence);
                return true;
            }

            if (IsZeroConstant(lhs)
                && FlipRelationalOperator(op) is { } flipped
                && TryExtractCompareOperands(guardBlock, rhs, out var cmpL2, out var cmpR2))
            {
                normalized = new SemanticExpression.Binary(flipped, cmpL2, cmpR2, bin.Type, bin.Evidence);
                return true;
            }

            return false;
        }

        private static bool IsZeroConstant(SemanticExpression expr) =>
            SemanticConstants.TryInt64(expr, out var val) && val == 0;

        private static bool TryExtractCompareOperands(
            SemanticBlock guardBlock,
            SemanticExpression expr,
            out SemanticExpression left,
            out SemanticExpression right,
            int depth = 0)
        {
            left = null!;
            right = null!;
            if (depth > 6)
            {
                return false;
            }

            switch (expr)
            {
                case SemanticExpression.Binary
                {
                    Operator: "compare" or "compare.f" or "arm64.cmp" or "arm64.fcmp"
                        or "arm64.nzcv.compare" or "arm64.nzcv.subtract",
                    Left: var bl,
                    Right: var br
                }:
                    left = bl;
                    right = br;
                    return true;

                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "compare" or "compare.f" or "ssa.floatcompare"
                        or "arm64.cmp" or "arm64.fcmp"
                        or "arm64.nzcv.compare" or "arm64.nzcv.subtract",
                    Arguments: [var al, var ar]
                }:
                    left = al;
                    right = ar;
                    return true;

                case SemanticExpression.Unary
                {
                    Operator: "cast" or "copy" or "truncate" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert",
                    Operand: var inner
                }:
                    return TryExtractCompareOperands(guardBlock, inner, out left, out right, depth + 1);

                case SemanticExpression.Local loc:
                    for (var i = guardBlock.Statements.Length - 2; i >= 0; i--)
                    {
                        if (guardBlock.Statements[i] is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local target,
                                Value: var assigned
                            }
                            && target.Id == loc.Id)
                        {
                            return TryExtractCompareOperands(guardBlock, assigned, out left, out right, depth + 1);
                        }
                    }

                    return false;

                default:
                    return false;
            }
        }

        private static string? FlipRelationalOperator(string op) =>
            op switch
            {
                "<" => ">",
                "<=" => ">=",
                ">" => "<",
                ">=" => "<=",
                "<u" => ">u",
                "<=u" => ">=u",
                ">u" => "<u",
                ">=u" => "<=u",
                "==" => "==",
                "!=" => "!=",
                _ => null
            };
    }
}
