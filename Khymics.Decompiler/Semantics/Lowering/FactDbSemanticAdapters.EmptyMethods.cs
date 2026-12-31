using System.Collections.Concurrent;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class FactDbSemanticAdapters
{
    /// <summary><c>ret x30</c> 的机器字：AArch64 里 <c>ret</c> 的唯一编码。</summary>
    private const uint RetInstruction = 0xD65F03C0;

    /// <summary>
    /// 读某个入口地址处的第一条指令字（由会话接上 ELF 读取器）。没接上就判不了「空方法」，一律不放行。
    /// </summary>
    public Func<ulong, uint?>? InstructionReader { get; set; }

    /// <summary>
    /// (镜像名去 .dll, 方法 token) → 该方法每个已编译实例化的入口地址（script.json 按实例化展开的地址表）。
    /// 泛型类型上的方法（<c>List&lt;T&gt;.Enumerator.Dispose</c>）在定义上没有地址，只有实例化有。
    /// </summary>
    public IReadOnlyDictionary<(string Image, uint Token), ulong[]>? InstantiationAddresses { get; set; }

    public bool IsEmptyInstanceMethod(TypeKey owner, string name)
    {
        if (_abiDescriptor.Architecture != TargetArchitecture.Arm64
            || InstructionReader is not { } read
            || string.IsNullOrEmpty(name))
        {
            return false;
        }

        // 精确匹配 → 泛型实例（Dictionary<K,V>.Enumerator）挂在泛型定义上 → 嵌套类型的去元数名（List.Enumerator）。
        // 空方法对所有实例化是同一份 IL。名字对上不止一个类型时，要它们每一个都被证明为空才放行。
        TypeDefinition[] candidates;
        if (MatchUniqueType(owner) is { } unique)
        {
            candidates = [unique];
        }
        else if (LooksGeneric(owner) && TryParsePrintedGenericDefinition(owner) is { } definition)
        {
            candidates = [definition];
        }
        else
        {
            candidates = ReadableTypesNamedLike(owner);
            if (candidates.Length == 0)
            {
                candidates = NestedTypesByFlattenedName(owner);
            }
        }

        var empty = candidates.Length > 0
            && candidates.All(type => HasOnlyAnEmptyInstanceMethod(type, name, read) || LacksInstanceMethod(type, name));
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_EMPTY") == "1")
        {
            Console.Error.WriteLine(
                $"[empty-method] {owner.FullName}.{name}: 候选 {candidates.Length} 个 → {(empty ? "空方法" : "未证明为空")}");
        }

        return empty;
    }

    /// <summary>值类型及其基类（ValueType / Object）上根本没有这个方法：调它什么也不会发生（不实现 IDisposable 的结构体枚举器，C# 的 foreach 展开里没有 finally）。</summary>
    private bool LacksInstanceMethod(TypeDefinition type, string name)
    {
        if (!IsValueType(type))
        {
            return false;
        }

        var seen = new HashSet<int>();
        TypeDefinition? current = type;
        while (current is not null && seen.Add(current.Index))
        {
            for (var slot = current.Methods.Start; slot < current.Methods.End; slot++)
            {
                if (_facts.Methods.TryGetValue(slot, out var method)
                    && (string.Equals(method.Value.Name, name, StringComparison.Ordinal) || method.Value.Name.EndsWith("." + name, StringComparison.Ordinal)))
                {
                    return false;
                }
            }

            current = NextParentTypeIndex(current) is { } parentIndex
                && _facts.Types.TryGetValue(parentIndex, out var parentFact)
                    ? parentFact.Value
                    : null;
        }

        return true;
    }

    private readonly ConcurrentDictionary<TypeKey, TypeDefinition[]> _readableTypesCache = new();

    /// <summary>
    /// 只读元数据用的同名类型：与 <c>TypesNamedLike</c> 同一套名字规则，但不要求「可重写」——
    /// mscorlib 的类型（<c>List&lt;T&gt;.Enumerator</c>）不是我们会改写的，却完全可以读它的方法表。
    /// </summary>
    private TypeDefinition[] ReadableTypesNamedLike(TypeKey owner)
    {
        var key = owner with { Assembly = string.Empty };
        if (_readableTypesCache.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var computed = _facts.Types.Values
            .Where(fact => MatchesOwner(fact.Value, key))
            .Select(fact => fact.Value)
            .ToArray();
        _readableTypesCache.TryAdd(key, computed);
        return computed;
    }

    private IReadOnlyDictionary<(string Namespace, string Name), TypeDefinition[]>? _nestedByFlattenedName;

    /// <summary>
    /// 嵌套类型在语义 IR 里写成扁平名：<c>System.Collections.Generic</c> + <c>List.Enumerator</c>；元数据里却是
    /// 外层 <c>List`1</c> 的嵌套类型 <c>Enumerator</c>。沿元数据的外层类型链拼出「去掉元数的扁平名」再比，
    /// 命名空间取最外层类型的。只看元数据结构，不猜名字。
    /// </summary>
    private TypeDefinition[] NestedTypesByFlattenedName(TypeKey owner)
    {
        var map = _nestedByFlattenedName ?? BuildNestedByFlattenedName();
        return map.TryGetValue((owner.Namespace ?? string.Empty, StripArity(owner.Name)), out var found)
            ? found
            : [];
    }

    private IReadOnlyDictionary<(string Namespace, string Name), TypeDefinition[]> BuildNestedByFlattenedName()
    {
        var groups = new Dictionary<(string Namespace, string Name), List<TypeDefinition>>();
        foreach (var fact in _facts.Types.Values)
        {
            if (fact.Value.DeclaringTypeIndex is null)
            {
                continue;
            }

            var names = new List<string> { StripArity(fact.Value.Name) };
            var outermost = fact.Value;
            var guard = 0;
            while (outermost.DeclaringTypeIndex is { } outer
                   && _facts.Types.TryGetValue(outer, out var outerFact)
                   && guard++ < 16)
            {
                names.Insert(0, StripArity(outerFact.Value.Name));
                outermost = outerFact.Value;
            }

            var key = (outermost.Namespace ?? string.Empty, string.Join('.', names));
            if (!groups.TryGetValue(key, out var list))
            {
                list = [];
                groups[key] = list;
            }

            list.Add(fact.Value);
        }

        IReadOnlyDictionary<(string Namespace, string Name), TypeDefinition[]> snapshot =
            groups.ToDictionary(pair => pair.Key, pair => pair.Value.ToArray());
        return Interlocked.CompareExchange(ref _nestedByFlattenedName, snapshot, null) ?? snapshot;
    }

    /// <summary><c>List`1</c> → <c>List</c>；每一段都去掉元数后缀。</summary>
    private static string StripArity(string name) =>
        string.Join('.', name.Split('.').Select(segment =>
            segment.IndexOf('`') is var tick and >= 0 ? segment[..tick] : segment));

    /// <summary>
    /// 类型上名为 <paramref name="name"/> 的无参实例方法恰好一个，且它的每个入口第一条指令都是 <c>ret</c>。
    /// 非泛型方法看自己的地址；泛型类型上的方法看所有已编译实例化的地址——AOT 下没有代码的实例化不可能执行，
    /// 所以「每个实例化都是一条 ret」就是「这个方法在本程序里是空方法」。
    /// 重载不唯一、一个入口都没有、读不到指令都算「没证明」。
    /// </summary>
    private bool HasOnlyAnEmptyInstanceMethod(TypeDefinition type, string name, Func<ulong, uint?> read)
    {
        ulong[]? addresses = null;
        for (var index = type.Methods.Start; index < type.Methods.End; index++)
        {
            if (!_facts.Methods.TryGetValue(index, out var method)
                || !string.Equals(method.Value.Name, name, StringComparison.Ordinal)
                || method.Value.IsStatic == true)
            {
                continue;
            }

            if (method.Value.Parameters.Count != 0 || addresses is not null)
            {
                Trace($"{type.Name}.{name}: 重载不唯一或带参数");
                return false;
            }

            addresses = method.Value.NativeAddress is > 0
                ? [method.Value.NativeAddress.Value]
                : InstantiatedEntries(type, method.Value);
        }

        if (addresses is not { Length: > 0 })
        {
            Trace($"{type.Name}.{name}: 没有可读的入口");
            return false;
        }

        try
        {
            var empty = addresses.All(entry => IsEmptyRetBody(read, entry));
            Trace($"{type.Name}.{name}: {addresses.Length} 个入口 → {(empty ? "全是 ret" : "不全是 ret")}");
            return empty;
        }
        catch (InvalidDataException)
        {
            return false;
        }
    }

    private static bool IsEmptyRetBody(Func<ulong, uint?> read, ulong entry)
    {
        var cursor = entry;
        for (var skip = 0; skip < 3; skip++)
        {
            if (read(cursor) is not { } word)
            {
                return false;
            }

            if (word is RetInstruction or 0xD65F0BFFu or 0xD65F0FFFu) // ret / retaa / retab
            {
                return true;
            }

            if (word == 0xD503201Fu || (word & 0xFFFFFF3Fu) == 0xD503241Fu) // nop / bti [c|j|jc]
            {
                cursor = unchecked(cursor + 4);
                continue;
            }

            return false;
        }

        return false;
    }

    private ulong[] InstantiatedEntries(TypeDefinition type, MethodDefinition method) =>
        method.Token is { } token
        && InstantiationAddresses is { } table
        && table.TryGetValue((TrimDll(type.AssemblyName), token), out var entries)
            ? entries
            : [];

    private static void Trace(string message)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_EMPTY") == "1")
        {
            Console.Error.WriteLine($"[empty-method]   {message}");
        }
    }
}
