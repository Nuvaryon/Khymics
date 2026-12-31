using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 反内联（<see cref="CalleeOutliningFolding"/>）要用的类型 / 方法定位。只是把本类已有的按键查定义
/// 的逻辑开给管线层，不加新的判据。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    internal FactDb OutliningFacts => _facts;

    /// <summary>键对应的唯一类型定义：命名空间 + 名字（泛型实参 / 反引号 arity 两种写法都认）；程序集给了就要对得上。</summary>
    internal TypeDefinition? OutliningType(TypeKey key)
    {
        if (MatchUniqueType(key) is { } unique)
        {
            return unique;
        }

        if (TypeDefinitionFor(key) is { } index
            && !IsAmbiguousTypeName(key)
            && _facts.Types.TryGetValue(index, out var fact)
            && (string.IsNullOrEmpty(key.Assembly)
                || string.IsNullOrEmpty(fact.Value.AssemblyName)
                || TypeKey.SameAssemblyOrCoreLib(fact.Value.AssemblyName, key.Assembly)))
        {
            return fact.Value;
        }

        return null;
    }

    internal TypeDefinition? OutliningTypeAt(int index) =>
        _facts.Types.TryGetValue(index, out var fact) ? fact.Value : null;

    private IReadOnlyDictionary<(string Image, uint Token), FieldDefinition>? _fieldsByTokenAndImage;

    /// <summary>
    /// 字段 token 在它的镜像里唯一：键上带着 token 时按它找字段定义。嵌套类型的键只有短名（<c>AmbientOcclusionModel.Settings</c> 的键是
    /// 空命名空间的 <c>Settings</c>），同名的嵌套类型一多（PostProcessing 每个 Model 各有一个 <c>Settings</c>）按名字说不清是哪个类型的字段。
    /// </summary>
    internal FieldDefinition? OutliningFieldByToken(string assembly, uint token)
    {
        if (string.IsNullOrEmpty(assembly))
        {
            return null;
        }

        var map = _fieldsByTokenAndImage;
        if (map is null)
        {
            var built = _facts.Fields
                .Values
                .Where(fact => fact.Value.Token is { } own and not 0)
                .GroupBy(fact => (
                    TypeKeyFor(fact.Value.DeclaringTypeIndex)?.Assembly ?? string.Empty,
                    fact.Value.Token!.Value))
                .Where(group => group.Count() == 1)
                .ToDictionary(group => group.Key, group => group.First().Value);
            map = Interlocked.CompareExchange(ref _fieldsByTokenAndImage, built, null) ?? built;
        }

        return map.TryGetValue((assembly, token), out var field) ? field : null;
    }

    internal TypeKey? OutliningTypeKey(int index) => TypeKeyFor(index);

    /// <summary>types 表下标 → 带实参的类型键（GENERICINST 带上实参）。</summary>
    internal TypeKey? OutliningTypeKeyForTypeIndex(int typeIndex) => TypeKeyForTypeIndex(typeIndex);

    internal TypeModel? OutliningTypeModel(int typeIndex) =>
        _facts.TypeModels.TryGetValue(typeIndex, out var model) ? model.Value : null;

    internal MethodDefinition? OutliningMethod(MethodKey key) => FindMethod(key)?.Value;

    internal bool OutliningIsValueType(TypeDefinition type) => IsValueType(type);

    internal bool OutliningIsEnum(TypeDefinition type) => IsEnumType(type);

    internal string OutliningAssembly(int typeIndex) => AssemblyNameOf(typeIndex);

    /// <summary>
    /// 元数据驱动获取 C# 匿名类型（<c>&lt;&gt;f__AnonymousTypeN`M</c>）构造函数的形参名列表（按参数顺序，即匿名对象属性名）。
    /// </summary>
    internal System.Collections.Immutable.ImmutableArray<string>? AnonymousTypeProperties(TypeKey key, int arity)
    {
        if (arity <= 0)
        {
            return null;
        }

        var definition = OutliningType(key);
        if (definition is null)
        {
            var wanted = PrintedGenericTypeKeys.StripArity(CompilerGeneratedNames.NestedSimpleName(PrintedGenericTypeKeys.Normalize(key).Name));
            foreach (var candidate in _facts.Types.Values)
            {
                var t = candidate.Value;
                if (!string.IsNullOrEmpty(key.Assembly) && !string.IsNullOrEmpty(t.AssemblyName) && !TypeKey.SameAssemblyOrCoreLib(t.AssemblyName, key.Assembly))
                {
                    continue;
                }

                var simple = PrintedGenericTypeKeys.StripArity(CompilerGeneratedNames.NestedSimpleName(t.Name));
                if (CompilerGeneratedNames.Same(simple, wanted))
                {
                    definition = t;
                    break;
                }
            }
        }

        if (definition is null)
        {
            return null;
        }

        for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
        {
            if (_facts.Methods.TryGetValue(index, out var methodFact)
                && methodFact.Value.Name == ".ctor"
                && methodFact.Value.IsStatic != true
                && !methodFact.Value.ParameterNames.IsDefaultOrEmpty
                && methodFact.Value.ParameterNames.Length == arity)
            {
                return methodFact.Value.ParameterNames;
            }
        }

        return null;
    }
}
