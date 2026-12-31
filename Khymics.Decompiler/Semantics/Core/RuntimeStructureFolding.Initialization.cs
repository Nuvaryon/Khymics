using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.JointSolver;
using E = Khymics.Decompiler.Ir.SemanticExpression;
using S = Khymics.Decompiler.Ir.SemanticStatement;

namespace Khymics.Decompiler.Semantics;

public static partial class RuntimeStructureFolding
{
    private sealed partial class Analysis
    {
        private Dictionary<int, List<int>>? _predecessors;
        private HashSet<int>? _addressed;

        // obj->klass only supplies a lower bound. Equality on an incoming edge proves
        // its exact identity here, never at other uses of the same local.
        public bool TryInstanceInitialization(S.ConditionalBranch guard, out S initialization, out int continuation)
        {
            initialization = null!;
            continuation = 0;
            if (guard.Condition is not E.Binary { Operator: "==" or "!=" } comparison ||
                _layout.ClassCctorFinished is not { } finished ||
                _siteBlock is not { } site || site.Id == _method.EntryBlockId ||
                !site.ExceptionSuccessors.IsDefaultOrEmpty || _siteIndex != site.Statements.Length - 1 ||
                guard.TrueBlock == guard.FalseBlock)
                return false;

            var read = Zero(comparison.Left) ? comparison.Right : Zero(comparison.Right) ? comparison.Left : null;
            if (read is not E.RuntimeIntrinsic
                {
                    Kind: SemanticIntrinsicKind.LoadUnknown, AccessWidth: 4, Operation: null,
                    Arguments: [E.Local klass, E.Constant displacement]
                } || !SemanticConstants.TryInt64(displacement, out var offset) || offset != finished ||
                _assignments.GetValueOrDefault(klass.Id) is not [E.RuntimeIntrinsic
                {
                    Kind: SemanticIntrinsicKind.LoadUnknown, Operation: null, AccessWidth: var width,
                    Arguments: [var instance]
                } header] || width != _layout.PointerSize || Evaluate(instance) is not Value.Instance ||
                !ReferenceEquals(SemanticDefinitions.Reaching(klass, _method, site, _siteIndex), header))
                return false;

            _predecessors ??= SemanticFlow.Predecessors(_method);
            if (_predecessors[site.Id] is not [var predecessor] ||
                _blocks[predecessor] is not { } before || !before.ExceptionSuccessors.IsDefaultOrEmpty ||
                before.Statements.LastOrDefault() is not S.ConditionalBranch
                {
                    Condition: E.Binary { Operator: "==" or "!=" } match
                } test || test.TrueBlock == test.FalseBlock ||
                (match.Operator == "==" ? test.TrueBlock : test.FalseBlock) != site.Id ||
                _method.Blocks.Any(b => b.Statements.LastOrDefault() is S.IndirectBranch))
                return false;

            var other = IsKlass(match.Left) ? match.Right : IsKlass(match.Right) ? match.Left : null;
            if (other is not E.RuntimeIntrinsic token || !IsTypeToken(token, out var type) ||
                !ReferenceEquals(SemanticDefinitions.Reaching(klass, _method, before, before.Statements.Length - 1), header) ||
                !StableLocal(klass.Id))
                return false;

            continuation = comparison.Operator == "!=" ? guard.TrueBlock : guard.FalseBlock;
            var cold = comparison.Operator == "!=" ? guard.FalseBlock : guard.TrueBlock;
            if (!_blocks.TryGetValue(cold, out var block) ||
                block.Statements.FirstOrDefault() is not S.Expression
                {
                    Value: E.RuntimeIntrinsic
                    {
                        Kind: SemanticIntrinsicKind.CallUnknown, Operation: RuntimeOperation.ClassInit,
                        Arguments: [var argument], StructureReturn: null, IsTailCall: false, CallsResolvedMethod: false
                    } initializer
                } || !IsKlass(argument) ||
                !EquivalentAfterInitialization(continuation, cold, klass, type))
                return false;

            // Initialization can fail or mutate state. Preserve the trigger even
            // for beforefieldinit types and even if a static call follows.
            initialization = RunClassConstructor(type, initializer.Evidence.Union(guard.Evidence).Union(match.Evidence));
            Folded++;
            ClassGuards++;
            return true;

            static bool Zero(E e) => e is E.Constant && SemanticConstants.TryInt64(e, out var value) && value == 0;
            bool IsKlass(E e) => e is E.Local local && local.Id == klass.Id;
        }

        private bool IsTypeToken(E.RuntimeIntrinsic token, out TypeKey type)
        {
            type = default;
            if (token is not { Kind: SemanticIntrinsicKind.MetadataType, IsSlotAddress: false, Operation: null,
                    Type: TypeConstraint.ManagedReference { Type: { } key } } ||
                string.IsNullOrEmpty(key.Assembly) || HasTypeParameters(key) ||
                token.Name != "metadata.type:" + key ||
                token.Arguments.Any(a => a is not (E.Constant or E.Local)) ||
                Evaluate(token) is not Value.Object
                    { Shared: false, Item: { Kind: RuntimeObjectKind.Klass, Binding.Type: { } actual } } ||
                actual != key)
                return false;
            type = key;
            return true;
        }

        private bool StableLocal(int id)
        {
            _addressed ??= SemanticMethodWalk.CollectAddressTakenLocals(_method);
            if (_addressed.Contains(id))
                return false;
            foreach (var node in SemanticMethodWalk.AllExpressions(_method))
            {
                if (node is E.Lambda ||
                    node is E.Unary { Operator: "byref", Operand: E.Local u } && u.Id == id ||
                    node is E.RuntimeIntrinsic { Kind: SemanticIntrinsicKind.AddressOf, Arguments: [E.Local a] } && a.Id == id ||
                    node is E.Call call && (call.StructureReturn is E.Local s && s.Id == id ||
                        (call.ParameterTypes.IsDefault || call.ParameterTypes.Length < call.Arguments.Length) &&
                        call.Arguments.Any(e => e is E.Local l && l.Id == id)) ||
                    node is E.RuntimeIntrinsic helper && (helper.StructureReturn is E.Local r && r.Id == id ||
                        helper.Kind is SemanticIntrinsicKind.CallUnknown or SemanticIntrinsicKind.CallIndirect &&
                        helper.Operation is not (RuntimeOperation.ClassInit or RuntimeOperation.Unbox) &&
                        helper.Arguments.Any(e => e is E.Local l && l.Id == id)))
                    return false;
            }
            return true;
        }

        // Compare the SSA operations up to a return. Local definitions must be
        // private to their path. No stores, hidden writes, unknown calls or handlers.
        private bool EquivalentAfterInitialization(int ready, int cold, E.Local klass, TypeKey type)
        {
            var aliases = new List<E.Local>();
            return Collect(ready, false) is { } first && Collect(cold, true) is { } second &&
                   JointBlockEquality.SameOperations(first, second);

            ImmutableArray<S>? Collect(int start, bool afterInit)
            {
                var path = ImmutableArray.CreateBuilder<S>();
                var names = new Dictionary<int, E.Local>();
                var reads = new Dictionary<int, int>();
                var visited = new HashSet<int>();
                var id = start;
                var index = 0;
                while (visited.Add(id) && _blocks.TryGetValue(id, out var block) &&
                       block.ExceptionSuccessors.IsDefaultOrEmpty && !block.Statements.IsDefaultOrEmpty)
                {
                    var startIndex = afterInit && id == start ? 1 : 0;
                    for (int position = startIndex; position < block.Statements.Length; position++)
                    {
                        var statement = block.Statements[position];
                        if (statement is S.Branch jump && position == block.Statements.Length - 1)
                        {
                            id = jump.TargetBlock;
                            break;
                        }
                        var value = statement switch
                        {
                            S.Assign { Target: E.Local, Value: var v } => v,
                            S.Return ret => ret.Value,
                            S.Expression expr => expr.Value,
                            _ => null
                        };
                        if (value is null && statement is not S.Return { Value: null })
                            return null;
                        if (value is not null)
                        {
                            foreach (var item in SemanticExpressionWalk.All(value))
                            {
                                if (item is E.Local local)
                                    reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
                                else if (item is E.Unary unary && (SemanticMethodWalk.IsAddressTakenUnary(unary) || unary.Operator == "byref") ||
                                    item is not (E.Constant or E.Parameter or E.Binary or E.Unary or E.Field or
                                    E.Call { Method: not null, StructureReturn: null } or
                                    E.RuntimeIntrinsic { StructureReturn: null, Operation: RuntimeOperation.Unbox } or
                                    E.RuntimeIntrinsic { StructureReturn: null, Operation: null,
                                        Kind: SemanticIntrinsicKind.LoadCompound or SemanticIntrinsicKind.LoadCompoundPart or
                                            SemanticIntrinsicKind.InsertRegisterLane or SemanticIntrinsicKind.LoadRegisterLane or
                                            SemanticIntrinsicKind.DefaultValue or SemanticIntrinsicKind.MetadataType }))
                                    return null;
                            }
                            value = SemanticExpressionMap.Map(value, node =>
                                node is E.Local l && names.TryGetValue(l.Id, out var mapped)
                                    ? mapped.Id == klass.Id ? klass : mapped with { Type = l.Type }
                                    : node);
                        }
                        if (statement is S.Assign { Target: E.Local target } assign)
                        {
                            if (_assignments.GetValueOrDefault(target.Id) is not [_] || _addressed!.Contains(target.Id) ||
                                reads.ContainsKey(target.Id) || target.Id == klass.Id)
                                return null;
                            if (value is E.RuntimeIntrinsic token && IsTypeToken(token, out var key) && key == type)
                            {
                                names.Add(target.Id, klass);
                                continue;
                            }
                            if (afterInit)
                            {
                                if (index >= aliases.Count || !TypeConstraintShape.Same(target.Type, aliases[index].Type))
                                    return null;
                                names.Add(target.Id, aliases[index++]);
                            }
                            else
                            {
                                aliases.Add(target);
                                names.Add(target.Id, target);
                            }
                            path.Add(assign with { Target = names[target.Id], Value = value! });
                        }
                        else if (statement is S.Expression expression)
                            path.Add(expression with { Value = value! });
                        else if (statement is S.Return ret && position == block.Statements.Length - 1 &&
                                 names.Keys.All(k => _reads.GetValueOrDefault(k) == reads.GetValueOrDefault(k)))
                        {
                            path.Add(ret with { Value = value });
                            return path.ToImmutable();
                        }
                        else
                            return null;
                    }
                }
                return null;
            }
        }

        private S.Expression RunClassConstructor(TypeKey type, EvidenceSet evidence)
        {
            var core = SemanticLayoutHelper.CoreLibAssembly(_method, _statics as IInstanceFieldLookup);
            var systemType = new TypeKey(core, "System", "Type");
            var helpers = new TypeKey(core, "System.Runtime.CompilerServices", "RuntimeHelpers");
            var handle = new TypeConstraint.ManagedValue(new TypeKey(core, "System", "RuntimeTypeHandle"), evidence);
            var token = new E.RuntimeIntrinsic("metadata.type:" + Typeof(type), [],
                new TypeConstraint.ManagedReference(systemType, evidence), evidence);
            var argument = new E.Call(new MethodKey(systemType, "get_TypeHandle"), "get_TypeHandle",
                token, [], CallDispatch.Virtual, handle, evidence);
            return new S.Expression(new E.Call(new MethodKey(helpers, "RunClassConstructor"), "RunClassConstructor",
                null, [argument], CallDispatch.Direct, new TypeConstraint.Unknown(evidence), evidence, [handle]), evidence);
        }
    }
}
