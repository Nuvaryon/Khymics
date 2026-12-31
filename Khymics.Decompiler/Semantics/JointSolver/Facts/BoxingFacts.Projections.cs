using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.Fgs;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class BoxingFacts
{
    // Unbox yields an interior address. It can be represented by one value snapshot
    // only if all its consumers read the same, unmodified storage version.
    internal static IEnumerable<(SemanticStatement.Assign Definition, List<SemanticStatement.Assign> Reads)>
        SharedProjectionSources(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!definitions.Values.Any(v => v is SemanticExpression.RuntimeIntrinsic
            { Operation: RuntimeOperation.Unbox, Arguments.Length: 2 })) yield break;

        var candidates = new Dictionary<int, (SemanticBlock Block, int Index, SemanticStatement.Assign Definition)>();
        var counts = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local,
                    Value: SemanticExpression.RuntimeIntrinsic { Arguments: [var obj, var token] } call } assign
                && PlainUnbox(call) && definitions.ContainsKey(local.Id)
                && obj is SemanticExpression.Local or SemanticExpression.Parameter
                && (token is SemanticExpression.Local || token is SemanticExpression.RuntimeIntrinsic metadata && IsToken(metadata)))
                candidates[local.Id] = (block, index, assign);

            var nodes = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assignment
                ? SemanticExpressionWalk.All(assignment.Value) : SemanticExpressionWalk.All(statement);
            foreach (var read in nodes.OfType<SemanticExpression.Local>())
                if (definitions.GetValueOrDefault(read.Id) is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox })
                    counts[read.Id] = counts.GetValueOrDefault(read.Id) + 1;
        }

        SemanticCfg? cfg = null;
        foreach (var (id, (definitionBlock, start, definition)) in candidates)
        {
            if (counts.GetValueOrDefault(id) < 2) continue;
            var reads = new List<SemanticStatement.Assign>();
            var block = definitionBlock;
            var visited = new HashSet<int> { block.Id };
            var index = start + 1;
            while (index < block.Statements.Length && reads.Count < counts[id])
            {
                var statement = block.Statements[index++];
                if (statement is SemanticStatement.Branch edge)
                {
                    cfg ??= SemanticCfg.Build(method);
                    if (cfg.HasUnresolvedIndirectBranch || !visited.Add(edge.TargetBlock)
                        || edge.TargetBlock == method.EntryBlockId || cfg.PredecessorsOf(edge.TargetBlock).Length != 1
                        || !cfg.Blocks.TryGetValue(edge.TargetBlock, out block)
                        || !block.ExceptionSuccessors.SequenceEqual(definitionBlock.ExceptionSuccessors)) break;
                    index = 0;
                    continue;
                }

                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } read) break;
                if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound",
                        Arguments: [SemanticExpression.Local pointer, ..] } load && pointer.Id == id
                    && (load.Arguments.Length == 1 || load.Arguments is [_, SemanticExpression.Constant])
                    && FgsProtocolLifter.IsPlain(load) && !load.MarksReference && !FrameByteIntervals.IsVolatileOrAcquireLoad(load))
                    reads.Add(read);
                else if (ConditionEvaluation.Analyze(value) != ConditionEffects.Registers
                    && !(value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local, SemanticExpression.Constant] } part && FgsProtocolLifter.IsPlain(part)))
                    break;
            }
            if (reads.Count == counts[id]) yield return (definition, reads);
        }
    }

    private static partial class ValueBoxSolver
    {
        private static bool SameUnchangedElementBasis(
            SemanticExpression left,
            SemanticExpression right,
            IReadOnlyDictionary<int, SemanticExpression> assignments,
            IReadOnlySet<int> assignedParameters)
        {
            var a = PeelElementBasisCast(left, assignments);
            var b = PeelElementBasisCast(right, assignments);
            if (!SemanticDefinitions.StructurallyEqual(a, b))
            {
                return false;
            }

            return a switch
            {
                SemanticExpression.Parameter param => !assignedParameters.Contains(param.Index),
                SemanticExpression.Local local => assignments.ContainsKey(local.Id),
                SemanticExpression.Field { Receiver: null } => true,
                SemanticExpression.Field { Receiver: SemanticExpression.Parameter p } => !assignedParameters.Contains(p.Index),
                SemanticExpression.Field { Receiver: SemanticExpression.Local l } => assignments.ContainsKey(l.Id),
                _ => false
            };
        }

        private static SemanticExpression PeelElementBasisCast(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> assignments)
        {
            var current = Unwrap(expression, assignments);
            for (var depth = 0; depth < 6; depth++)
            {
                if (current is SemanticExpression.Unary { Operator: "cast" or "as" or "copy" } unary)
                {
                    current = Unwrap(unary.Operand, assignments);
                    continue;
                }

                break;
            }

            return current;
        }

        /// <summary>
        /// 收集方法内被按偏移 0 读过对象头（<c>load.unknown(x)</c> / <c>load.unknown(x, 0)</c> / <c>load.compound(x)</c>）的局部
        /// 及其经纯赋值传递的上游源局部。装箱值类型落到此类局部时必须保留 <c>box(val)</c> 包装以区分对象头与值类型 0 号字段。
        /// </summary>
        private static HashSet<int> CollectHeaderReadLocals(SemanticMethod method)
        {
            var headerRead = new HashSet<int>();
            var copySources = new Dictionary<int, List<int>>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local dst,
                        Value: SemanticExpression.Local src
                    }
                    && dst.Id != src.Id)
                {
                    if (!copySources.TryGetValue(dst.Id, out var list))
                    {
                        list = [];
                        copySources[dst.Id] = list;
                    }

                    list.Add(src.Id);
                }

                foreach (var expr in SemanticExpressionWalk.All(statement))
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments: [SemanticExpression.Local baseLocal, ..] args
                        }
                        && (args.Length == 1 || (args.Length >= 2 && IsOffset(args[1], 0))))
                    {
                        headerRead.Add(baseLocal.Id);
                    }
                }
            }

            if (headerRead.Count == 0 || copySources.Count == 0)
            {
                return headerRead;
            }

            var queue = new Queue<int>(headerRead);
            while (queue.Count > 0)
            {
                var id = queue.Dequeue();
                if (!copySources.TryGetValue(id, out var sources))
                {
                    continue;
                }

                foreach (var src in sources)
                {
                    if (headerRead.Add(src))
                    {
                        queue.Enqueue(src);
                    }
                }
            }

            return headerRead;
        }

        private static bool TryElementClassBasis(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> assignments,
            long offset,
            out SemanticExpression basis)
        {
            basis = null!;
            var current = Unwrap(expression, assignments);
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 2
                } load
                || !IsOffset(load.Arguments[1], offset))
            {
                return false;
            }

            basis = Unwrap(load.Arguments[0], assignments);
            if (IsTypeMetadataLoad(basis, assignments) || IsResolvedValueType(basis, assignments))
            {
                return true;
            }

            if (basis is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound"
                } klass)
            {
                if (klass.Arguments.Length == 1)
                {
                    basis = Unwrap(klass.Arguments[0], assignments);
                    return true;
                }

                if (klass.Arguments.Length >= 2 && IsOffset(klass.Arguments[1], 0))
                {
                    basis = Unwrap(klass.Arguments[0], assignments);
                    return true;
                }
            }

            return true;
        }

        private static IEnumerable<SemanticExpression> Roots(SemanticStatement statement) =>
            statement switch
            {
                SemanticStatement.Assign assign => Wrap(assign.Value).Concat(
                    assign.Target is SemanticExpression.Local ? [] : Wrap(assign.Target)),
                SemanticStatement.Expression expression => Wrap(expression.Value),
                SemanticStatement.Return { Value: { } value } => Wrap(value),
                SemanticStatement.Throw thrown => Wrap(thrown.Value),
                SemanticStatement.ConditionalBranch branch => Wrap(branch.Condition),
                SemanticStatement.StoreIntrinsic store => store.Arguments,
                _ => []
            };

        private static IEnumerable<SemanticExpression> Children(SemanticExpression expression) =>
            expression is SemanticExpression.Lambda ? [] : SemanticExpressionWalk.Children(expression);

        private static IEnumerable<SemanticExpression> Wrap(params SemanticExpression?[] items) =>
            items.Where(item => item is not null)!;
    }
}
