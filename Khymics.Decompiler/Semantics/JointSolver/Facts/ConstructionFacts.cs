using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>Field constraints refine the producing allocation in place. A store is never a kill proof.</summary>
internal static class ConstructionFacts
{
    internal static AllocationCtorFoldingResult Bind(SemanticMethod method, IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var reaching = new Dictionary<Site, (TypeKey Type, SemanticExpression.Local Local)>();
        var changed = new Dictionary<int, SemanticBlock>();
        HashSet<int>? blocked = null;
        LocalCopyFacts.ReferenceWrites? references = null;
        LocalCopyFacts.ReferenceWrites References() => references ??= ReferenceWrites(method, fields);
        Dictionary<int, SemanticExpression>? tokens = null;
        var constraints = definitions.Values.Any(value => value is SemanticExpression.NewObject
            { ObjectType: { IsConstructed: false, Arity: > 0 } })
            ? ProducerConstraints(method, fields, References()) : null;
        var count = 0;
        foreach (var block in method.Blocks)
        {
            reaching.Clear();
            var before = count;
            var statements = block.Statements.ToBuilder();
            for (int index = 0; index < statements.Count; ++index)
            {
                var statement = statements[index];
                if (statement is SemanticStatement.Assign { Value: SemanticExpression.NewObject created } store
                    && (store.Target switch
                    {
                        SemanticExpression.Field field => Declared(field, fields, method.Method.DeclaringType),
                        SemanticExpression.Local source => constraints?.GetValueOrDefault(source.Id),
                        _ => null
                    }) is { IsConstructed: true } target
                    && Refine(created, target) is { } bound)
                {
                    statement = store with { Value = bound };
                    count++;
                }

                // A nested use may refer to the same native allocation. Only reuse an
                // unescaped, single-definition local in its own block after the definition.
                if (reaching.Count != 0)
                    statement = SemanticExpressionMap.MapEvaluatedReads(statement, BindUse);
                statements[index] = statement;
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } write
                    || !definitions.ContainsKey(local.Id)
                    || write.Value is not (SemanticExpression.NewObject or SemanticExpression.Lambda)
                    || Origin(write.Value.Evidence) is not { } origin
                    || write.Value.Type is not TypeConstraint.ManagedReference { Type: { } referenceType }
                    || local.Type is not (TypeConstraint.ManagedReference or TypeConstraint.Unknown)) continue;
                var declared = write.Value is SemanticExpression.NewObject obj
                    ? obj.ObjectType : ((SemanticExpression.Lambda)write.Value).DelegateType ?? referenceType;
                if (BoxingFacts.Reconcile(referenceType, declared) is not { } boundType
                    || BoxingFacts.Reconcile(boundType, Key(local.Type) ?? boundType) is not { } key) continue;
                blocked ??= LocalCopyFacts.Unstable(method, References().All);
                if (!blocked.Contains(local.Id) && !reaching.TryAdd(origin, (key, local)))
                    reaching[origin] = default;
            }

            if (count != before)
                changed.Add(block.Id, new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors));
        }
        return new(count == 0 ? method : SemanticReachability.KeepReachable(method, changed), count);

        SemanticExpression BindUse(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic
                { Name: "object_new" or "call.unknown", Arguments: [var klass] } intrinsic
                || intrinsic.Name != "object_new" && intrinsic.Operation != RuntimeOperation.ObjectNew
                || Origin(expression.Evidence) is not { } address
                || !reaching.TryGetValue(address, out var allocation) || allocation.Local is null
                || !BoxingFacts.HasOperands(intrinsic, RuntimeOperation.ObjectNew, 1)
                || !intrinsic.ArgumentRegisters.IsDefaultOrEmpty && intrinsic.ArgumentRegisters is not ["x0"]
                || intrinsic.Type is not (TypeConstraint.Unknown or TypeConstraint.ManagedReference)
                || ClassLiteral(klass is SemanticExpression.Local
                    ? ClassOperand(klass, tokens ??= ClassTokens(method, fields, References())) : klass) is not { } allocated
                || BoxingFacts.Reconcile(allocation.Type, allocated) is not { } agreed
                || Key(intrinsic.Type) is { } annotation && BoxingFacts.Reconcile(agreed, annotation) is null)
                return expression;
            count++;
            return allocation.Local;
        }
    }

    private sealed record Producer(int Id, TypeKey Definition);

    private static LocalCopyFacts.ReferenceWrites ReferenceWrites(SemanticMethod method, IInstanceFieldLookup? fields) =>
        new(method, fields is IStaticFieldLookup layout
            ? new SharedArgumentFacts(layout, new SharedStorageFacts(method.Method, layout)) : null);

    private sealed record Token(TypeKey Type, SemanticExpression Value);

    // Only the class proof may make an indirect metadata token available to
    // the allocation solver. The general assignment map also contains aliases
    // whose definitions can be missing on one path, and non-repeatable calls.
    internal static void BindClassLocals(SemanticMethod method, IInstanceFieldLookup? fields,
        Dictionary<int, SemanticExpression> assignments)
    {
        if (!method.Blocks.Any(block => block.Statements.Any(statement =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic token }
                && (token.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                    || token.Name.StartsWith("typeof:", StringComparison.Ordinal))))) return;
        foreach (var id in assignments.Where(pair => ClassLiteral(pair.Value) is not null).Select(pair => pair.Key).ToArray())
            assignments.Remove(id);
        foreach (var (id, token) in ClassTokens(method, fields)) assignments[id] = token;
    }

    internal static SemanticExpression ClassOperand(SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        value is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var token)
            && ClassLiteral(token) is { } key
            && CompatibleClassStorage(local.Type, key)
                ? token
                : value;

    // A name alone is not a class identity. Two method instantiations can print
    // the very same definition name while referring to different runtime types.
    internal static Dictionary<int, SemanticExpression> ClassTokens(SemanticMethod method,
        IInstanceFieldLookup? fields, LocalCopyFacts.ReferenceWrites? references = null)
    {
        var writes = AccessPathFacts.CollectAssignmentsByLocal(method);
        var copies = new LocalCopyFacts(method, SemanticCfg.Build(method), references ?? ReferenceWrites(method, fields), writes);
        var tokens = copies.Prove<Token>(
            static (target, value) => ClassStorage(target.Type)
                && (value is not SemanticExpression.Local || ClassStorage(value.Type)),
            static (target, value) => ClassLiteral(value) is { } key && CompatibleClassStorage(target.Type, key)
                ? new Token(key, value)
                : null,
            static (left, right) => SharedStorageFacts.Same(left.Type, right.Type, null));
        return tokens.ToDictionary(pair => pair.Key, pair => pair.Value.Value);
    }

    private static bool ClassStorage(TypeConstraint type) =>
        type is TypeConstraint.Unknown
            or TypeConstraint.NativePointer
            or TypeConstraint.Integer { Width: 64 }
            or TypeConstraint.ManagedReference;

    private static bool CompatibleClassStorage(TypeConstraint storage, TypeKey tokenType) =>
        ClassStorage(storage)
        && (storage is not TypeConstraint.ManagedReference { Type: { } annotated }
            || (annotated is { Namespace: "System", Name: "Type" }
                && (string.IsNullOrEmpty(annotated.Assembly) || TypeKey.IsCoreLibAssembly(annotated.Assembly)))
            || BoxingFacts.Reconcile(tokenType, annotated) is not null
            || TypeKey.SameDefinition(tokenType, annotated));

    internal static TypeKey? UninitializedType(SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        TypeKey? target = null;
        if (expression is SemanticExpression.Unary { Operator: "cast", Operand: var inner,
            Type: TypeConstraint.ManagedReference { Type: { } cast } })
        {
            target = cast;
            expression = inner;
        }
        if (expression is not SemanticExpression.Call
            {
                Method: { DeclaringType: { Namespace: "System.Runtime.CompilerServices", Name: "RuntimeHelpers", Arity: 0 } owner,
                    Name: AllocationCtorFolding.UninitializedName, GenericArity: 0, IsConstructed: false },
                Receiver: null, StructureReturn: null, HiddenMethodInfo: null, RuntimeMethodStackOffset: null,
                Dispatch: CallDispatch.Direct, InlinedAccessor: InlinedAccessorKind.None,
                ConstrainedType: null, UsageInstance: null, Arguments: [var klass]
            } call || !TypeKey.IsCoreLibAssembly(owner.Assembly)
            || !call.ParameterTypes.IsDefaultOrEmpty && (call.ParameterTypes is not
                [TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Type", Arity: 0 } parameter }]
                || !TypeKey.IsCoreLibAssembly(parameter.Assembly))
            || ClassLiteral(definitions is null ? klass : ClassOperand(klass, definitions)) is not { } literal)
            return null;
        return target is { } annotation ? BoxingFacts.Reconcile(annotation, literal) : literal;
    }

    // Propagate an allocation identity forward, then meet all field constraints
    // on that identity. No store or constructor needs to move across a call.
    private static Dictionary<int, TypeKey?> ProducerConstraints(SemanticMethod method, IInstanceFieldLookup? fields,
        LocalCopyFacts.ReferenceWrites references)
    {
        var constraints = new Dictionary<int, TypeKey?>();
        var writes = AccessPathFacts.CollectAssignmentsByLocal(method);
        var copies = new LocalCopyFacts(method, SemanticCfg.Build(method), references, writes);
        var sources = copies.Prove<Producer>(
            static (local, value) => local.Type is TypeConstraint.Unknown or TypeConstraint.ManagedReference
                && value.Type is TypeConstraint.Unknown or TypeConstraint.ManagedReference,
            (local, value) => value is SemanticExpression.NewObject { ObjectType: { IsConstructed: false, Arity: > 0 } type }
                && writes[local.Id].Count == 1 ? new Producer(local.Id, type) : null,
            static (left, right) => left == right);
        foreach (var block in method.Blocks.Where(b => copies.Reachable.Contains(b.Id)))
        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.Assign assign) continue;
            if (assign.Target is SemanticExpression.Local target && sources.TryGetValue(target.Id, out var root))
            {
                Constrain(root, Key(target.Type));
                if (assign.Value is SemanticExpression.Local alias)
                    Constrain(root, Key(alias.Type));
            }
            if (assign is { Target: SemanticExpression.Field field, Value: SemanticExpression.Local source }
                && sources.TryGetValue(source.Id, out var producer))
            {
                Constrain(producer, Key(source.Type));
                Constrain(producer, Declared(field, fields, method.Method.DeclaringType));
            }
        }
        return constraints;

        void Constrain(Producer producer, TypeKey? key)
        {
            if (key is not { } actual) return;
            if (!constraints.TryGetValue(producer.Id, out var current)) current = producer.Definition;
            if (current is { } previous) constraints[producer.Id] = BoxingFacts.Reconcile(previous, actual);
        }
    }

    private readonly record struct Site(ulong Start, ulong End, string? Image);

    private static Site? Origin(EvidenceSet evidence)
    {
        Site? origin = null;
        foreach (var item in evidence.Items)
        {
            if (item.SourceKind != EvidenceSourceKind.Instruction) continue;
            if (item.Confidence != EvidenceConfidence.Fact || item.AddressStart is not { } address
                || item.AddressEnd is not { } end || end <= address) return null;
            var site = new Site(address, end, item.ImageHash);
            if (origin is { } previous && previous != site) return null;
            origin = site;
        }
        return origin;
    }

    private static TypeKey? Declared(SemanticExpression.Field field, IInstanceFieldLookup? fields, TypeKey context)
    {
        if (!field.IsStatic && fields?.FindInstanceFieldByName(field.Key.DeclaringType, field.Key.Name, context) is { } binding)
        {
            if (binding.Key.Name != field.Key.Name
                || binding.Key.Token is { } a && field.Key.Token is { } b && a != b
                || BoxingFacts.Reconcile(field.Key.DeclaringType, binding.Key.DeclaringType) is null)
                return null;
            if (Key(binding.Type) is { } declared) return declared;
        }
        return Key(field.Type);
    }

    private static TypeKey? Key(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference reference => reference.Type,
        TypeConstraint.ManagedValue value => value.Type,
        _ => null
    };

    internal static TypeKey? ClassLiteral(SemanticExpression value)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic token || !token.ArgumentRegisters.IsDefaultOrEmpty)
            return null;
        const string prefix = "typeof:";
        if (token.Name.StartsWith(prefix, StringComparison.Ordinal))
            token = token with { Name = "metadata.type:" + token.Name[prefix.Length..] };
        return BoxingFacts.TypeOf(token);
    }

    internal static TypeKey? AllocationType(SemanticExpression.RuntimeIntrinsic call, SemanticExpression klass)
    {
        if (call is not { Name: "object_new" or "call.unknown", Arguments.Length: > 0,
            Operation: null or RuntimeOperation.ObjectNew, AccessWidth: 0, Access: null, MarksReference: false,
            StructureReturn: null, CallsResolvedMethod: false, IsSlotAddress: false, IsTailCall: false,
            UsageMethod: null, UsageField: null, UsageType: null }
            || !call.ArgumentRegisters.IsDefaultOrEmpty && (call.ArgumentRegisters[0] != "x0"
                || call.ArgumentRegisters.Length != call.Arguments.Length)
            || ClassLiteral(klass) is not { } type) return null;
        // An annotation on the result may describe a base class or a native register.
        // Only an annotation for this definition constrains its type arguments.
        return Key(call.Type) is { } annotation && TypeKey.SameDefinition(annotation, type)
            ? BoxingFacts.Reconcile(type, annotation) : type;
    }

    private static SemanticExpression.NewObject? Refine(SemanticExpression.NewObject created, TypeKey target)
    {
        if (created.ObjectType == target
            || BoxingFacts.Reconcile(created.ObjectType, target) is not { } agreed
            || agreed == created.ObjectType
            || Key(created.Type) is { } annotated && BoxingFacts.Reconcile(annotated, agreed) is null)
            return null;
        TypeConstraint type = created.Type is TypeConstraint.ManagedValue
            ? new TypeConstraint.ManagedValue(agreed, created.Type.Evidence)
            : new TypeConstraint.ManagedReference(agreed, created.Type.Evidence);
        return created with { ObjectType = agreed, Type = type };
    }
}
