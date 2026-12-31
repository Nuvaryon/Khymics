using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 打印形的类型实参认回 metadata 里的类型。泛型实例的方法记录（转储里的，或按 registration 合成的）把实参写在名字里，写法是
/// Il2CppDumper 的：不带命名空间、基元写关键字、泛型实例 <c>名字&lt;实参&gt;</c>
/// （<c>WeakDictionary&lt;object, ValueTuple&lt;object, int, DateTime, object&gt;&gt;</c>）。<see cref="PrintedGenericTypeKeys"/> 拆出来的实参键
/// 只有短名：按名字找定义时 <c>DateTime</c> 撞上别处嵌着的同名类型（System.Net.Http.Headers.Parser.DateTime，引用类型），
/// <c>ValueTuple&lt;…四个…&gt;</c> 在 mscorlib 里有 System 与 Mono 两个，哪个都定不下来——值特化体里带这些实参的字段量不出体积，
/// 整段布局落空（UniTask WeakDictionary.ToList：32 字节的 Value 拷贝没定型，随后按引用传的那格被另一颗值的局部顶替，静默错码）。
///
/// 这些名字就是从泛型实例的实参表（<c>Il2CppGenericInst</c>）打印出来的：实参表里的每一项连同它的全名都在 metadata 里。
/// 把打印倒回去——短名、元数、实参逐层都对得上的那一项——就是它。先在正在分析的实例体自己的实参里找（名字是它的声明类型打印出来的），
/// 再在全程序的实参表里找；对上的不止一个类型（两个命名空间里的同名类型都当过实参）就不认，键原样留着。
///
/// 只在查定义 / 布局的入口换（<see cref="Canonical"/>）：键本身的拼法不动。打印形的键到处拿来比「是不是同一个类型」
/// （声明类型、它的嵌套类型、字段的类型都是从同一个名字拆出来的），拆的时候就换成全名的话，分析之外拆出来的那些还是短名，两边对不上，
/// 定义视图里就冒出实例的具体类型和一串转换。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    /// <summary>全程序泛型实例的实参（去掉元数的短名 → 类型），第一次用到时建。</summary>
    private IReadOnlyDictionary<string, ImmutableArray<TypeKey>>? _printedArguments;

    /// <summary><see cref="Canonical"/> 的结果（布局查询是热路径）。体内的那份随实例体切换并按 AsyncLocal 隔离。</summary>
    private readonly ConcurrentDictionary<TypeKey, TypeKey> _canonical = new();

    private IReadOnlyDictionary<string, ImmutableArray<TypeKey>> PrintedArguments()
    {
        if (_printedArguments is { } built)
        {
            return built;
        }

        var map = new Dictionary<string, List<TypeKey>>(StringComparer.Ordinal);
        foreach (var inst in _facts.GenericInsts.Values)
        {
            foreach (var index in inst.Value.TypeIndices)
            {
                AddPrintedArgument(map, index);
            }
        }

        var snapshot = map.ToDictionary(pair => pair.Key, pair => pair.Value.ToImmutableArray(), StringComparer.Ordinal);
        return Interlocked.CompareExchange(ref _printedArguments, snapshot, null) ?? snapshot;
    }

    private IReadOnlyDictionary<string, ImmutableArray<TypeKey>>? BodyPrintedArguments(ImmutableArray<int> classArguments, ImmutableArray<int> methodArguments)
    {
        Dictionary<string, List<TypeKey>>? found = null;
        foreach (var index in (classArguments.IsDefault ? [] : classArguments).Concat(methodArguments.IsDefault ? [] : methodArguments))
        {
            AddPrintedArgument(found ??= new Dictionary<string, List<TypeKey>>(StringComparer.Ordinal), index);
        }

        return found is { Count: > 0 }
            ? found.ToDictionary(pair => pair.Key, pair => pair.Value.ToImmutableArray(), StringComparer.Ordinal)
            : null;
    }

    /// <summary>实参表的一项和它里面的实参（泛型实例逐层展开）。基元、数组、类型形参、完全共享的占位不记：打印形里它们不靠名字认。</summary>
    private void AddPrintedArgument(Dictionary<string, List<TypeKey>> index, int typeIndex)
    {
        if (TypeKeyForTypeIndex(typeIndex) is { } key)
        {
            AddPrintedArgument(index, key, 0);
        }
    }

    private static void AddPrintedArgument(Dictionary<string, List<TypeKey>> index, TypeKey key, int depth)
    {
        if (depth > 8
            || string.IsNullOrEmpty(key.Name)
            || ManagedArrayType.IsArray(key)
            || IsPrimitiveValueType(key)
            || key is { Namespace: "System", Name: "Object" or "String" }
            || FullySharedGenericAbi.IsFullySharedGenericType(key.Definition)
            || PositionalTypeParameter(key) is not null)
        {
            return;
        }

        var name = PrintedGenericTypeKeys.StripArity(key.Name);
        if (!index.TryGetValue(name, out var keys))
        {
            index[name] = keys = [];
        }

        if (!keys.Contains(key))
        {
            keys.Add(key);
        }

        foreach (var argument in key.Arguments)
        {
            AddPrintedArgument(index, argument, depth + 1);
        }
    }

    /// <summary>
    /// 查定义 / 布局用的键：打印形的实参（键自己，或它的实参里，逐层）换成认回来的类型；没有可换的原样返回。
    /// </summary>
    /// <param name="bodyOnly">只按正在分析的实例体自己的实参认（体内的对应是确定的）。</param>
    private TypeKey Canonical(TypeKey key, bool bodyOnly = false)
    {
        if (!key.IsConstructed && !string.IsNullOrEmpty(key.Assembly))
        {
            return key;
        }

        if (bodyOnly && _bodyPrintedArguments is null)
        {
            return key;
        }

        var cache = (bodyOnly || _bodyPrintedArguments is not null ? _canonicalInBody : null) ?? _canonical;
        var cacheKey = bodyOnly ? key with { Assembly = "?" + key.Assembly } : key;
        if (cache.TryGetValue(cacheKey, out var found))
        {
            return found;
        }

        found = Canonical(key, bodyOnly, 0);
        cache.TryAdd(cacheKey, found);
        return found;
    }

    private TypeKey Canonical(TypeKey key, bool bodyOnly, int depth)
    {
        if (depth > 8 || string.IsNullOrEmpty(key.Name))
        {
            return key;
        }

        if (string.IsNullOrEmpty(key.Assembly) && ResolvePrintedArgument(key, bodyOnly || depth == 0 && !key.IsConstructed) is { } resolved)
        {
            return resolved;
        }

        if (!key.IsConstructed)
        {
            return key;
        }

        ImmutableArray<TypeKey>.Builder? arguments = null;
        for (var index = 0; index < key.Arguments.Length; index++)
        {
            var argument = Canonical(key.Arguments[index], bodyOnly, depth + 1);
            if (!argument.Equals(key.Arguments[index]))
            {
                arguments ??= key.Arguments.ToBuilder();
                arguments[index] = argument;
            }
        }

        return arguments is null ? key : key with { GenericArguments = arguments.ToImmutable() };
    }

    /// <summary>
    /// 打印形拆出来的一枚实参键（没有程序集）在 metadata 里的那个类型；认不出（不是打印形、没当过实参、对上的不止一个）为 null。
    /// </summary>
    /// <param name="bodyOnly">
    /// 只在正在分析的实例体自己的实参里找。单独一个不带实参的短名不一定是打印形的实参——嵌套类型在它外层的上下文里也常只写短名
    /// （<c>Entry</c>）；全程序的实参表里碰巧有个同名的顶层类型时不能拿它顶替。写在别的键的实参位上的、自己带着实参的才确定是打印形。
    /// </param>
    internal TypeKey? ResolvePrintedArgument(TypeKey printed, bool bodyOnly = false)
    {
        if (!string.IsNullOrEmpty(printed.Assembly)
            || string.IsNullOrEmpty(printed.Name)
            || FullySharedGenericAbi.IsFullySharedGenericType(printed)
            || PositionalTypeParameter(printed) is not null)
        {
            return null;
        }

        var name = PrintedGenericTypeKeys.StripArity(printed.Name);
        return Unique(_bodyPrintedArguments) ?? (bodyOnly ? null : Unique(PrintedArguments()));

        TypeKey? Unique(IReadOnlyDictionary<string, ImmutableArray<TypeKey>>? index)
        {
            if (index is null || !index.TryGetValue(name, out var candidates))
            {
                return null;
            }

            TypeKey? found = null;
            foreach (var candidate in candidates)
            {
                if (!SamePrinted(printed, candidate, 0))
                {
                    continue;
                }

                if (found is not null)
                {
                    return null;
                }

                found = candidate;
            }

            return found;
        }
    }

    /// <summary>
    /// <paramref name="exact"/>（metadata 的键）按 Il2CppDumper 的写法打印、再拆开，是不是 <paramref name="printed"/>：
    /// 短名相同、实参个数相同且逐个对得上；打印形没写外层的是顶层类型，写了的（嵌套类型的「外层.内层」，或带着命名空间）要对得上外层。
    /// </summary>
    private bool SamePrinted(TypeKey printed, TypeKey exact, int depth)
    {
        if (depth > 8)
        {
            return false;
        }

        printed = PrintedGenericTypeKeys.Normalize(printed);
        exact = PrintedGenericTypeKeys.Normalize(exact);

        // 基元：打印形把关键字收成了 System 的键（程序集按 CoreLib 同义词比）。
        if (printed is { Namespace: "System", Arguments.Length: 0 } && TypeKey.IsCoreLibAssembly(printed.Assembly))
        {
            return exact is { Namespace: "System", Arguments.Length: 0 }
                && (string.IsNullOrEmpty(exact.Assembly) || TypeKey.IsCoreLibAssembly(exact.Assembly))
                && string.Equals(printed.Name, exact.Name, StringComparison.Ordinal);
        }

        if (!string.IsNullOrEmpty(printed.Assembly)
            && !string.IsNullOrEmpty(exact.Assembly)
            && !TypeKey.SameAssemblyOrCoreLib(printed.Assembly, exact.Assembly))
        {
            return false;
        }

        if (!string.Equals(PrintedGenericTypeKeys.StripArity(printed.Name), PrintedGenericTypeKeys.StripArity(exact.Name), StringComparison.Ordinal)
            || printed.Arguments.Length != exact.Arguments.Length)
        {
            return false;
        }

        for (var index = 0; index < printed.Arguments.Length; index++)
        {
            if (!SamePrinted(printed.Arguments[index], exact.Arguments[index], depth + 1))
            {
                return false;
            }
        }

        if (string.IsNullOrEmpty(printed.Namespace))
        {
            // 嵌套类型的键把外层全名放在命名空间位，定义上记着外层。
            return TypeDefinitionFor(exact) is { } definition
                && _facts.Types.TryGetValue(definition, out var fact)
                && (fact.Value.DeclaringTypeIndex is not { } outer || outer == fact.Value.Index);
        }

        if (TypeKey.SameDefinition(printed, exact))
        {
            return true;
        }

        var written = PrintedGenericTypeKeys.StripArity(printed.Namespace);
        var actual = PrintedGenericTypeKeys.StripArity(exact.Namespace ?? string.Empty);
        return string.Equals(written, actual, StringComparison.Ordinal)
            || actual.EndsWith("." + written, StringComparison.Ordinal);
    }
}
