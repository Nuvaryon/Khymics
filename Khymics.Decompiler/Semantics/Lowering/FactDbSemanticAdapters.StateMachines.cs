using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class FactDbSemanticAdapters : IStateMachineAttributeLookup
{
    /// <inheritdoc />
    public bool TryGetStateMachine(
        MethodKey hostMethod,
        out StateMachineAttributeKind kind,
        out TypeKey stateMachineType)
    {
        kind = default;
        stateMachineType = default;
        if (CustomAttributes is null)
        {
            return false;
        }

        var definitions = MethodDefinitionsFor(hostMethod).ToList();
        if (definitions.Count == 0)
        {
            return false;
        }

        // 无 Token 且同名重载存在多个方法定义时（如 MEC.Timing._StartWhenDone 的多个重载），
        // 仅当全部带状态机特性的重载指向同一个状态机定义时才返回，绝不盲目取首个重载串绑。
        StateMachineAttributeKind matchedKind = default;
        TypeKey? matchedMachine = null;
        foreach (var definition in definitions)
        {
            if (!TryExtractStateMachineAttribute(definition, out var candidateKind, out var candidateMachine))
            {
                continue;
            }

            if (hostMethod.Token is { } wantedToken and not 0)
            {
                if (definition.Token == wantedToken)
                {
                    kind = candidateKind;
                    stateMachineType = candidateMachine;
                    return true;
                }

                continue;
            }

            if (matchedMachine is null)
            {
                matchedKind = candidateKind;
                matchedMachine = candidateMachine;
            }
            else if (matchedKind != candidateKind || !TypeKey.SameDefinition(matchedMachine.Value, candidateMachine))
            {
                return false;
            }
        }

        if (matchedMachine is { } unique && (definitions.Count == 1 || hostMethod.Token is not (null or 0)))
        {
            kind = matchedKind;
            stateMachineType = unique;
            return true;
        }

        return false;
    }

    /// <inheritdoc />
    public bool TryGetStateMachine(
        SemanticMethod hostMethod,
        out StateMachineAttributeKind kind,
        out TypeKey stateMachineType)
    {
        kind = default;
        stateMachineType = default;
        if (CustomAttributes is null)
        {
            return false;
        }

        if (hostMethod.Method.Token is not (null or 0)
            && TryGetStateMachine(hostMethod.Method, out kind, out stateMachineType))
        {
            return true;
        }

        var definitions = MethodDefinitionsFor(hostMethod.Method).ToList();
        if (definitions.Count == 0)
        {
            return false;
        }

        var explicitParams = hostMethod.Parameters
            .Where(p => p.Index >= 0)
            .OrderBy(p => p.Index)
            .ToArray();

        var signatureMatches = definitions
            .Where(def => MatchesHostSignature(def, hostMethod.IsStatic, explicitParams))
            .ToList();
        if (signatureMatches.Count == 1
            && TryExtractStateMachineAttribute(signatureMatches[0], out kind, out stateMachineType))
        {
            return true;
        }

        if (definitions.Count == 1
            && TryExtractStateMachineAttribute(definitions[0], out kind, out stateMachineType))
        {
            return true;
        }

        return false;
    }

    private bool MatchesHostSignature(
        MethodDefinition definition,
        bool hostIsStatic,
        IReadOnlyList<SemanticExpression.Parameter> explicitParams)
    {
        if (definition.IsStatic is { } defStatic && defStatic != hostIsStatic)
        {
            return false;
        }

        var defParamCount = !definition.ParameterTypeIndices.IsDefault
            ? definition.ParameterTypeIndices.Length
            : Math.Max(0, definition.Parameters.Count);
        if (defParamCount != explicitParams.Count)
        {
            return false;
        }

        if (definition.ParameterTypeIndices.IsDefaultOrEmpty)
        {
            return true;
        }

        for (var i = 0; i < explicitParams.Count; i++)
        {
            var declared = ResolveType(definition.ParameterTypeIndices[i]);
            var actual = explicitParams[i].Type;
            if (declared is TypeConstraint.Unknown || actual is TypeConstraint.Unknown)
            {
                continue;
            }

            if (TypeConstraintShape.Same(declared, actual))
            {
                continue;
            }

            var declKey = CompoundTypeKeyOf(declared);
            var actKey = CompoundTypeKeyOf(actual);
            if (declKey is { } dk && actKey is { } ak)
            {
                if (IsBareTypeParameter(dk) || IsBareTypeParameter(ak) || TypeKey.SameDefinition(dk, ak))
                {
                    continue;
                }
            }

            return false;
        }

        return true;
    }

    private bool TryExtractStateMachineAttribute(
        MethodDefinition definition,
        out StateMachineAttributeKind kind,
        out TypeKey stateMachineType)
    {
        kind = default;
        stateMachineType = default;
        if (CustomAttributes is null
            || definition.Token is not { } methodToken
            || !CustomAttributes.TryGetStateMachineType(
                definition.DeclaringTypeIndex,
                methodToken,
                out var attrName,
                out var typeIndex))
        {
            return false;
        }

        var resolved = ResolveType(typeIndex);
        var key = resolved switch
        {
            TypeConstraint.ManagedValue { Type: { } val } => val,
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedByRef { Type: { } byRef } => byRef,
            _ => (TypeKey?)null
        };
        if (key is not { } machineKey || string.IsNullOrEmpty(machineKey.Name))
        {
            return false;
        }

        kind = attrName switch
        {
            "AsyncStateMachineAttribute" => StateMachineAttributeKind.Async,
            "IteratorStateMachineAttribute" => StateMachineAttributeKind.Iterator,
            "AsyncIteratorStateMachineAttribute" => StateMachineAttributeKind.AsyncIterator,
            _ => default
        };
        if (kind == default)
        {
            return false;
        }

        stateMachineType = machineKey;
        return true;
    }

    /// <inheritdoc />
    public bool IsNestedInType(TypeKey candidateNested, TypeKey candidateOuter) =>
        CheckNesting(candidateNested, candidateOuter, immediateOnly: false);

    /// <inheritdoc />
    public bool IsImmediateNestedInType(TypeKey candidateNested, TypeKey candidateOuter) =>
        CheckNesting(candidateNested, candidateOuter, immediateOnly: true);

    private bool CheckNesting(TypeKey candidateNested, TypeKey candidateOuter, bool immediateOnly)
    {
        var nestedDef = ResolveCompilerOrUserTypeDefinition(candidateNested);
        var outerDef = ResolveCompilerOrUserTypeDefinition(candidateOuter);
        if (nestedDef is null || outerDef is null)
        {
            return false;
        }

        var current = nestedDef;
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 8 && current.DeclaringTypeIndex is { } parentIdx && seen.Add(current.Index); depth++)
        {
            if (parentIdx == outerDef.Index)
            {
                return true;
            }

            if (immediateOnly || !_facts.Types.TryGetValue(parentIdx, out var parentFact))
            {
                break;
            }

            current = parentFact.Value;
        }

        return false;
    }

    /// <inheritdoc />
    public bool IsCompilerStateMachineType(TypeKey type, out StateMachineAttributeKind kind)
    {
        kind = default;
        var def = ResolveCompilerOrUserTypeDefinition(type);
        if (def is null || def.DeclaringTypeIndex is null)
        {
            return false;
        }

        if (DeclaredInterfaces?.Invoke(def.Index) is { IsDefaultOrEmpty: false } interfaces)
        {
            var implementsAsync = false;
            var implementsAsyncEnum = false;
            var implementsEnum = false;
            foreach (var ifaceTypeIndex in interfaces)
            {
                if (CompoundTypeKeyOf(ResolveType(ifaceTypeIndex)) is not { } ifaceKey)
                {
                    continue;
                }

                if (ifaceKey.Namespace == "System.Runtime.CompilerServices"
                    && ifaceKey.Name == "IAsyncStateMachine")
                {
                    implementsAsync = true;
                }
                else if (ifaceKey.Namespace == "System.Collections.Generic"
                    && ifaceKey.Name.StartsWith("IAsyncEnumerator", StringComparison.Ordinal))
                {
                    implementsAsyncEnum = true;
                }
                else if (ifaceKey.Namespace is "System.Collections" or "System.Collections.Generic"
                    && ifaceKey.Name.StartsWith("IEnumerator", StringComparison.Ordinal))
                {
                    implementsEnum = true;
                }
            }

            if (implementsAsyncEnum)
            {
                kind = StateMachineAttributeKind.AsyncIterator;
                return true;
            }

            if (implementsAsync)
            {
                kind = StateMachineAttributeKind.Async;
                return true;
            }

            if (implementsEnum && DisplayClassLambdaFolding.IsStateMachineName(def.Name))
            {
                kind = StateMachineAttributeKind.Iterator;
                return true;
            }
        }

        return false;
    }

    /// <inheritdoc />
    public bool TryMapStateMachineTypeParameters(
        TypeKey stateMachineType,
        MethodKey hostMethod,
        out ImmutableDictionary<string, TypeKey> typeParameterMap)
    {
        typeParameterMap = ImmutableDictionary<string, TypeKey>.Empty;
        var machineParams = TypeParametersOf(stateMachineType);
        if (machineParams.IsDefaultOrEmpty)
        {
            return false;
        }

        var hostScopeParams = new List<TypeKey>();
        foreach (var tp in TypeParametersOf(hostMethod.DeclaringType))
        {
            if (!string.IsNullOrEmpty(tp.Name))
            {
                hostScopeParams.Add(new TypeKey(string.Empty, string.Empty, tp.Name));
            }
        }

        if (!hostMethod.Arguments.IsDefaultOrEmpty
            && hostMethod.Arguments.All(IsBareTypeParameter))
        {
            hostScopeParams.AddRange(hostMethod.Arguments);
        }
        else
        {
            foreach (var mp in MethodParametersOf(hostMethod))
            {
                if (!string.IsNullOrEmpty(mp.Name))
                {
                    hostScopeParams.Add(new TypeKey(string.Empty, string.Empty, mp.Name));
                }
            }
        }

        if (hostScopeParams.Count == 0)
        {
            return false;
        }

        var count = Math.Min(machineParams.Length, hostScopeParams.Count);
        var builder = ImmutableDictionary.CreateBuilder<string, TypeKey>(StringComparer.Ordinal);
        for (var i = 0; i < count; i++)
        {
            var smParamName = machineParams[i].Name;
            var hostParamKey = hostScopeParams[i];
            if (!string.IsNullOrEmpty(smParamName) && smParamName != hostParamKey.Name)
            {
                builder[smParamName] = hostParamKey;
            }

            // 共享泛型降层常生成占位名 T0 / T1 ...，当位置一一对应且无同名冲突时一并映射回宿主形参名。
            var positionalPlaceholder = $"T{i}";
            if (positionalPlaceholder != hostParamKey.Name
                && !machineParams.Any(p => p.Position != i && p.Name == positionalPlaceholder))
            {
                builder.TryAdd(positionalPlaceholder, hostParamKey);
            }
        }

        typeParameterMap = builder.ToImmutable();
        return typeParameterMap.Count > 0;
    }

    /// <inheritdoc />
    public bool TryResolveFieldByMetadataIndex(
        TypeKey owner,
        int fieldIndex,
        out FieldKey fieldKey,
        out TypeConstraint fieldType)
    {
        fieldKey = default;
        fieldType = default!;
        if (fieldIndex < 0)
        {
            return false;
        }

        var def = ResolveCompilerOrUserTypeDefinition(owner);
        if (def is null)
        {
            return false;
        }

        var absoluteIndex = def.Fields.Start + fieldIndex;
        if (absoluteIndex < def.Fields.Start
            || absoluteIndex >= def.Fields.End
            || !_facts.Fields.TryGetValue(absoluteIndex, out var fieldFact)
            || IsStaticField(fieldFact.Value))
        {
            return false;
        }

        var resolved = fieldFact.Value.TypeIndex is { } typeIndex
            ? ResolveType(typeIndex)
            : new TypeConstraint.Unknown(fieldFact.Evidence);
        var declaringKey = DeclaringTypeKey(def);
        if (!owner.Arguments.IsDefaultOrEmpty)
        {
            resolved = SubstituteTypeParameters(resolved, owner.Arguments);
        }

        fieldKey = new FieldKey(declaringKey, fieldFact.Value.Name, fieldFact.Value.Token);
        fieldType = resolved;
        return true;
    }

    /// <inheritdoc />
    public bool TryResolveIteratorCurrentField(
        TypeKey machineType,
        out FieldKey fieldKey,
        out TypeConstraint fieldType)
    {
        fieldKey = default;
        fieldType = default!;
        var def = ResolveCompilerOrUserTypeDefinition(machineType);
        if (def is null)
        {
            return false;
        }

        for (var idx = def.Fields.Start; idx < def.Fields.End; idx++)
        {
            if (!_facts.Fields.TryGetValue(idx, out var fieldFact)
                || IsStaticField(fieldFact.Value)
                || !CompilerGeneratedNames.IsIteratorCurrentField(fieldFact.Value.Name))
            {
                continue;
            }

            var resolved = fieldFact.Value.TypeIndex is { } typeIndex
                ? ResolveType(typeIndex)
                : new TypeConstraint.Unknown(fieldFact.Evidence);
            var declaringKey = DeclaringTypeKey(def);
            if (!machineType.Arguments.IsDefaultOrEmpty)
            {
                resolved = SubstituteTypeParameters(resolved, machineType.Arguments);
            }

            fieldKey = new FieldKey(declaringKey, fieldFact.Value.Name, fieldFact.Value.Token);
            fieldType = resolved;
            return true;
        }

        return false;
    }

    internal TypeDefinition? ResolveCompilerOrUserTypeDefinition(TypeKey key)
    {
        var stripped = PrintedGenericTypeKeys.Normalize(key) with { GenericArguments = [] };
        if (OutliningType(stripped) is { } found)
        {
            return found;
        }

        if (OutliningType(key) is { } exact)
        {
            return exact;
        }

        var wantedFull = EnclosingStyleFullName(stripped);
        var wantedSimple = PrintedGenericTypeKeys.StripArity(CompilerGeneratedNames.NestedSimpleName(stripped.Name));
        TypeDefinition? uniqueMatch = null;
        foreach (var candidate in _facts.Types.Values)
        {
            var td = candidate.Value;
            if (!string.IsNullOrEmpty(key.Assembly)
                && !string.IsNullOrEmpty(td.AssemblyName)
                && !TypeKey.SameAssemblyOrCoreLib(td.AssemblyName, key.Assembly))
            {
                continue;
            }

            var candidateSimple = PrintedGenericTypeKeys.StripArity(CompilerGeneratedNames.NestedSimpleName(td.Name));
            if (!CompilerGeneratedNames.Same(candidateSimple, wantedSimple))
            {
                continue;
            }

            if (TypeKeyFor(td.Index) is { } tdKey)
            {
                var tdFull = EnclosingStyleFullName(PrintedGenericTypeKeys.Normalize(tdKey) with { GenericArguments = [] });
                if (CompilerGeneratedNames.Same(tdFull, wantedFull))
                {
                    return td;
                }
            }

            uniqueMatch = uniqueMatch is null ? td : null;
        }

        return uniqueMatch;
    }

    private static string EnclosingStyleFullName(TypeKey key)
    {
        var name = (key.Name ?? string.Empty).Replace('+', '.').Replace('/', '.');
        name = PrintedGenericTypeKeys.StripArity(name);
        return string.IsNullOrEmpty(key.Namespace) ? name : key.Namespace + "." + name;
    }
}
