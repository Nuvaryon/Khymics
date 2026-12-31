using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 本地模型的题面与答案绑定要用的元数据目录：按源码写法找类型，列出字段位移与宽度。
/// 全部来自 global-metadata 的类型 / 字段表与画像量出的对象头大小。
/// </summary>
public sealed partial class FactDbSemanticAdapters : IAnalystCatalog
{
    private IReadOnlyDictionary<string, ImmutableArray<int>>? _catalogNames;

    public IReadOnlyList<TypeKey> FindTypes(string name, TypeKey context)
    {
        if (string.IsNullOrWhiteSpace(name))
        {
            return [];
        }

        var text = name.Trim().Replace('+', '.').Replace("global::", "", StringComparison.Ordinal);
        var catalog = _catalogNames ?? BuildCatalogNames();

        var generic = text.IndexOf('<');
        var stem = generic > 0 ? text[..generic] : text;
        if (!catalog.TryGetValue(stem, out var indices) || indices.IsDefaultOrEmpty)
        {
            return [];
        }

        var found = indices
            .Select(index => TypeKeyFor(index))
            .OfType<TypeKey>()
            .Distinct()
            .ToList();
        if (found.Count > 1 && !string.IsNullOrEmpty(context.Assembly))
        {
            // 同名时先认本方法所在程序集的那一个（Assembly-CSharp 里的 Settings 与引擎里的同名类型）。
            var local = found.Where(type => TypeKey.SameAssemblyOrCoreLib(type.Assembly, context.Assembly)).ToList();
            if (local.Count == 1)
            {
                return local;
            }
        }

        return found;
    }

    private IReadOnlyDictionary<string, ImmutableArray<int>> BuildCatalogNames()
    {
        var map = new Dictionary<string, List<int>>(StringComparer.Ordinal);
        foreach (var definition in _facts.Types.Values)
        {
            if (!definition.CanRewrite || TypeKeyFor(definition.Value.Index) is not { } key)
            {
                continue;
            }

            var bare = CompilerGeneratedNames.GenericDefinitionName(definition.Value.Name);
            var tick = bare.IndexOf('`');
            if (tick > 0)
            {
                bare = bare[..tick];
            }

            // 短名、全名、外层.短名各登记一份；同名的嵌套类型（Enumerator）在短名下不唯一，按更长的名字区分。
            foreach (var alias in new[]
                     {
                         bare,
                         string.IsNullOrEmpty(key.Namespace) ? bare : CatalogStem(key.Namespace) + "." + bare
                     })
            {
                if (!map.TryGetValue(alias, out var list))
                {
                    list = [];
                    map[alias] = list;
                }

                if (!list.Contains(definition.Value.Index))
                {
                    list.Add(definition.Value.Index);
                }
            }

            if (definition.Value.DeclaringTypeIndex is { } outer
                && outer != definition.Value.Index
                && _facts.Types.TryGetValue(outer, out var outerDefinition))
            {
                var outerName = CatalogStem(CompilerGeneratedNames.GenericDefinitionName(outerDefinition.Value.Name));
                var nested = outerName + "." + bare;
                if (!map.TryGetValue(nested, out var list))
                {
                    list = [];
                    map[nested] = list;
                }

                if (!list.Contains(definition.Value.Index))
                {
                    list.Add(definition.Value.Index);
                }
            }
        }

        var snapshot = map.ToDictionary(pair => pair.Key, pair => pair.Value.ToImmutableArray(), StringComparer.Ordinal);
        return Interlocked.CompareExchange(ref _catalogNames, snapshot, null) ?? snapshot;
    }

    /// <summary>
    /// 类型键对应的定义：全名唯一就是它；短名（脚本里的嵌套类型常丢了外层）按所在方法的声明类型消歧，
    /// 与字段查询（<see cref="TypesMatching"/>）同一套规则；仍不唯一就不认。
    /// </summary>
    private int? CatalogTypeIndex(TypeKey owner, TypeKey context)
    {
        if (TypeDefinitionFor(owner) is { } exact && !IsAmbiguousTypeName(owner))
        {
            return exact;
        }

        var types = TypesMatching(owner, context);
        if (types.Length == 0 && !string.IsNullOrEmpty(owner.Assembly))
        {
            types = TypesMatching(owner with { Assembly = string.Empty }, context);
        }

        return types.Length == 1 ? types[0].Index : null;
    }

    private static string CatalogStem(string name)
    {
        var tick = name.IndexOf('`');
        return tick > 0 ? name[..tick] : name;
    }

    public IReadOnlyList<AnalystField> InstanceFields(TypeKey owner, TypeKey context)
    {
        var value = IsValueType(owner, context) == true;
        var header = checked((int)ObjectHeaderBytes());
        var fields = new List<AnalystField>();
        if (!owner.IsConstructed && CatalogTypeIndex(owner, context) is { } index && _facts.Types.TryGetValue(index, out var own))
        {
            // 值类型的表通常按装箱记（含对象头），未装箱访问要减掉头；表里出现小于头的位移时就已经是未装箱的。
            var shift = value && ValueTypeOffsetsAreBoxed(own.Value, header) ? header : 0;
            foreach (var link in value ? [index] : TypeChainIndices(index))
            {
                if (!_facts.Types.TryGetValue(link, out var declaring))
                {
                    continue;
                }

                for (var field = declaring.Value.Fields.Start; field < declaring.Value.Fields.End; field++)
                {
                    if (!_facts.Fields.TryGetValue(field, out var definition)
                        || IsStaticField(definition.Value)
                        || definition.Value.Offset is not { } stored
                        || stored < 0)
                    {
                        continue;
                    }

                    var offset = EffectiveInstanceOffset(declaring.Value, definition.Value);

                    var type = definition.Value.TypeIndex is { } typeIndex
                        ? ResolveType(typeIndex)
                        : new TypeConstraint.Unknown(definition.Evidence);
                    fields.Add(new AnalystField(
                        new FieldKey(DeclaringTypeKey(declaring.Value), definition.Value.Name, definition.Value.Token),
                        offset - shift,
                        StorageWidth(type, context),
                        type,
                        false));
                }
            }

            return fields.OrderBy(field => field.Offset).ToList();
        }

        // 泛型实例的布局按实参重算过：逐位移问已有的查询（它会代换实参），只收起点对上的那一个。
        var size = UnboxedInstanceSize(owner, context) ?? 0;
        var start = value ? 0L : header;
        var end = value ? size : Math.Max(size, header);
        for (var at = start; at < end && fields.Count < 64; at++)
        {
            if (FindInstanceField(owner, at, context) is not { } binding)
            {
                continue;
            }

            var width = StorageWidth(binding.Type, context);
            fields.Add(new AnalystField(binding.Key, at, width, binding.Type, false));
            at += Math.Max(width, 1) - 1;
        }

        return fields;
    }

    public IReadOnlyList<AnalystField> StaticFields(TypeKey owner, TypeKey context)
    {
        if (CatalogTypeIndex(owner, context) is not { } index || !_facts.Types.TryGetValue(index, out var declaring))
        {
            return [];
        }

        var key = DeclaringTypeKey(declaring.Value);
        if (GenericStaticLayout(declaring.Value, owner, context) is { } staticLayout)
        {
            return [.. staticLayout.Fields
                .OrderBy(field => field.Offset)
                .Select(field => new AnalystField(
                    new FieldKey(key, StaticAccessName(field.Field.Name, key), field.Field.Token),
                    field.Offset,
                    (int)field.Size,
                    field.Type,
                    true))];
        }

        var fields = new List<AnalystField>();
        for (var field = declaring.Value.Fields.Start; field < declaring.Value.Fields.End; field++)
        {
            if (!_facts.Fields.TryGetValue(field, out var definition)
                || definition.Value.Offset is not { } offset
                || Il2CppFieldOffsets.IsThreadLocalStatic(offset)
                || !OccupiesStaticStorage(definition.Value))
            {
                continue;
            }

            var type = definition.Value.TypeIndex is { } typeIndex
                ? ResolveType(typeIndex)
                : new TypeConstraint.Unknown(definition.Evidence);
            fields.Add(new AnalystField(
                new FieldKey(key, StaticAccessName(definition.Value.Name, key), definition.Value.Token),
                offset,
                StorageWidth(type, context),
                type,
                true));
        }

        return fields.OrderBy(field => field.Offset).ToList();
    }

    public TypeKey? BaseType(TypeKey owner, TypeKey context)
    {
        var chain = TypeChain(owner);
        return chain.Length >= 2 ? chain[1] : null;
    }

    bool? IAnalystCatalog.IsValueType(TypeKey owner, TypeKey context) => IsValueType(owner, context);

    public int? InstanceSize(TypeKey owner, TypeKey context) => UnboxedInstanceSize(owner, context);

    public IReadOnlyList<DispatchMethodInfo> Methods(TypeKey owner, string name, TypeKey context)
    {
        if (string.IsNullOrEmpty(name)
            || CatalogTypeIndex(owner, context) is not { } index
            || !_facts.Types.TryGetValue(index, out var declaring))
        {
            return [];
        }

        var normalizedOwner = PrintedGenericTypeKeys.Normalize(owner);
        var declaringKey = normalizedOwner.IsConstructed ? normalizedOwner : DeclaringTypeKey(declaring.Value);
        var methods = new List<DispatchMethodInfo>();
        for (var slot = declaring.Value.Methods.Start; slot < declaring.Value.Methods.End; slot++)
        {
            if (!_facts.Methods.TryGetValue(slot, out var definition)
                || !string.Equals(definition.Value.Name, name, StringComparison.Ordinal))
            {
                continue;
            }

            var methodKey = new MethodKey(
                declaringKey,
                definition.Value.Name,
                definition.Value.Token,
                definition.Value.GenericArity);
            var paramIndices = definition.Value.ParameterTypeIndices.IsDefault
                ? ImmutableArray<int>.Empty
                : definition.Value.ParameterTypeIndices;
            var paramTypes = ImmutableArray.CreateBuilder<TypeConstraint>(paramIndices.Length);
            for (var pSlot = 0; pSlot < paramIndices.Length; pSlot++)
            {
                var paramIndex = paramIndices[pSlot];
                var paramType = normalizedOwner.IsConstructed && _facts.TypeModels.TryGetValue(paramIndex, out var pModel)
                    ? SubstitutedType(paramIndex, pModel, methodKey, definition.Evidence, parametersInScope: true) ?? ResolveType(paramIndex, definition.Evidence)
                    : ResolveType(paramIndex, definition.Evidence);
                paramTypes.Add(RefineParameterByRefDirection(definition.Value, pSlot, paramIndex, paramType));
            }

            TypeConstraint? returnType = null;
            var returnsVoid = false;
            if (definition.Value.ReturnTypeIndex is { } retIndex)
            {
                returnType = normalizedOwner.IsConstructed && _facts.TypeModels.TryGetValue(retIndex, out var rModel)
                    ? SubstitutedType(retIndex, rModel, methodKey, definition.Evidence, parametersInScope: true) ?? ResolveType(retIndex, definition.Evidence)
                    : ResolveType(retIndex, definition.Evidence);
                returnsVoid = returnType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } };
            }

            var paramCount = paramIndices.Length != 0
                ? paramIndices.Length
                : Math.Max(0, definition.Value.Parameters.Count);
            methods.Add(new DispatchMethodInfo(
                methodKey,
                definition.Value.Name,
                paramCount,
                returnsVoid,
                paramTypes.ToImmutable(),
                definition.Value.IsStatic,
                returnType));
        }

        return methods;
    }

    public IReadOnlyList<string> MethodNames(TypeKey owner, TypeKey context)
    {
        if (CatalogTypeIndex(owner, context) is not { } index || !_facts.Types.TryGetValue(index, out var declaring))
        {
            return [];
        }

        var names = new List<string>();
        for (var method = declaring.Value.Methods.Start; method < declaring.Value.Methods.End; method++)
        {
            if (_facts.Methods.TryGetValue(method, out var definition) && !names.Contains(definition.Value.Name))
            {
                names.Add(definition.Value.Name);
            }
        }

        return names;
    }

    /// <summary>字段在内存里占几个字节：基元按宽度，引用与指针 8，值类型按未装箱体积。</summary>
    private int StorageWidth(TypeConstraint type, TypeKey context) => type switch
    {
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer integer => Math.Max(1, integer.Width / 8),
        TypeConstraint.Float floating => floating.Width / 8,
        TypeConstraint.Enum enumeration => Math.Max(1, enumeration.Underlying.Width / 8),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => TargetPointerSize,
        TypeConstraint.ManagedValue { Type: var key } => UnboxedInstanceSize(key, context) ?? 0,
        _ => 0
    };
}
