namespace Khymics.Decompiler.Model;

/// <summary>
/// BCL 里编译器/运行时会直接碰的字段，源码对应的是属性。
///
/// il2cpp 把 <c>string.Length</c> 内联成读 <c>Il2CppString.length</c>（元数据名常见
/// <c>_stringLength</c> / <c>m_stringLength</c>）。集合的 <c>Count</c> 内联成
/// <c>_size</c> / <c>_count</c>（<c>get_Count</c> 在 2020–6000 的 BCL 都是这一对
/// 后备字段，不是某个游戏脚本）。那是布局事实，不是写死类型名去猜用户字段。
/// </summary>
public static class WellKnownBclMembers
{
    public static MethodKey? PropertyGetter(FieldKey key) =>
        PropertyName(key) is { } name
            ? new MethodKey(key.DeclaringType, "get_" + name)
            : null;

    public static string? PropertyName(FieldKey key) =>
        IsSystemString(key.DeclaringType) && IsStringLengthField(key.Name)
            ? "Length"
            : IsCollectionCountField(key)
                ? "Count"
                : IsEnumeratorCurrentField(key)
                    ? "Current"
                    : KeyValuePairProperty(key);

    public static bool IsDictionary(TypeKey type) =>
        IsBclCollection(type, "Dictionary");

    public static bool IsEnumerator(TypeKey type) =>
        !string.IsNullOrEmpty(type.Name) && NestedSimpleName(type.Name) == "Enumerator";

    public static bool IsKeyValuePair(TypeKey type) =>
        !string.IsNullOrEmpty(type.Name)
        && NestedSimpleName(type.Name) == "KeyValuePair"
        && (IsCollectionsNamespace(type.Namespace)
            || string.IsNullOrEmpty(type.Namespace));

    public static string? PropertyName(TypeKey declaringType, string? field) =>
        string.IsNullOrEmpty(field)
            ? null
            : PropertyName(new FieldKey(declaringType, field));

    /// <summary>
    /// il2cpp 里 <c>List&lt;T&gt;</c> / <c>Stack&lt;T&gt;</c> 的
    /// <c>_size</c> 位于对象头及数组引用之后（64 位对象头 16 字节时偏移 24；32 位对象头 8 字节时偏移 12）。
    /// <c>Queue&lt;T&gt;</c> 先放 head/tail，不能用这个偏移。
    /// </summary>
    public static bool HasInlinedCountAtListSizeOffset(TypeKey type) =>
        IsBclCollection(type, "List") || IsBclCollection(type, "Stack");

    public static long ListSizeOffset(int objectHeaderBytes = 16) =>
        objectHeaderBytes + (objectHeaderBytes / 2);

    public static bool HasInlinedCountAtListSizeOffset(TypeKey type, long fieldOffset, int objectHeaderBytes = 16) =>
        HasInlinedCountAtListSizeOffset(type) && fieldOffset == ListSizeOffset(objectHeaderBytes);

    public static bool IsBclCollection(TypeKey type) =>
        IsCollectionsNamespace(type.Namespace)
            && IsKnownCollectionName(type.Name)
        || string.IsNullOrEmpty(type.Namespace)
            && HasGenericArity(type.Name)
            && IsKnownCollectionName(type.Name);

    /// <summary>
    /// <c>List&lt;T&gt;</c> / <c>Stack&lt;T&gt;</c> 的 <c>_items</c> / <c>_array</c>
    /// 元素就是那个 T。构造后的泛型实例带实参；开放 <c>List`1</c> 没有。
    /// </summary>
    public static TypeKey? ItemsElement(TypeKey collection) =>
        IsBclCollection(collection) && collection.Arguments.Length == 1
            ? collection.Arguments[0]
            : null;

    /// <summary>
    /// 共享泛型的 <c>Pop</c> / <c>get_Item</c> 在 metadata 里返回 <c>object</c>。
    /// 接收者已经是构造后的 <c>Stack&lt;T&gt;</c> / <c>List&lt;T&gt;</c> 时，
    /// 元素就是 T。这是 CLR 泛型实例化事实，2020–6000 的 BCL 都成立。
    /// </summary>
    public static TypeKey? ElementType(TypeKey collection, string method)
    {
        if (!IsBclCollection(collection))
        {
            return null;
        }

        var simple = CollectionSimpleName(collection.Name);
        var args = collection.Arguments;
        if (method is "get_Item")
        {
            if (args.Length == 1)
            {
                return args[0];
            }

            if (args.Length == 2
                && simple is "Dictionary" or "SortedDictionary" or "SortedList"
                    or "ConcurrentDictionary" or "ImmutableDictionary")
            {
                return args[1];
            }

            return null;
        }

        if (method is "Pop" or "Peek" or "Dequeue" && args.Length == 1)
        {
            return args[0];
        }

        return null;
    }

    private static bool IsBclCollection(TypeKey type, string simple) =>
        IsBclCollection(type) && CollectionSimpleName(type.Name) == simple;

    private static bool IsCollectionCountField(FieldKey key) =>
        IsCountBackingField(key.Name) && IsBclCollection(key.DeclaringType);

    private static bool IsCountBackingField(string name) =>
        name is "_size" or "_count" or "m_size" or "m_count";

    private static bool IsEnumeratorCurrentField(FieldKey key) =>
        IsEnumerator(key.DeclaringType)
        && key.Name is "_current" or "current" or "m_current"
            or "_currentValue" or "currentValue" or "m_currentValue"
            or "_currentKey" or "currentKey" or "m_currentKey";

    private static string? KeyValuePairProperty(FieldKey key)
    {
        if (!IsKeyValuePair(key.DeclaringType))
        {
            return null;
        }

        return key.Name.ToLowerInvariant() switch
        {
            "key" or "_key" or "m_key" => "Key",
            "value" or "_value" or "m_value" => "Value",
            _ => null
        };
    }

    private static string NestedSimpleName(string name)
    {
        // 先在泛型实参尖括号之外找最内层嵌套类型名，再去泛型后缀：
        // 否则 `Dictionary`2.ValueCollection.Enumerator` / `Dictionary<K, V>.ValueCollection.Enumerator`
        // 会先在外层的 `` ` `` / `<` 处截断成 `Dictionary`，使内层 `Enumerator` 无法识别。
        var depth = 0;
        var lastSeparator = -1;
        for (var i = 0; i < name.Length; i++)
        {
            switch (name[i])
            {
                case '<':
                    depth++;
                    break;
                case '>':
                    if (depth > 0)
                    {
                        depth--;
                    }

                    break;
                case '.' or '+' when depth == 0:
                    lastSeparator = i;
                    break;
            }
        }

        var leaf = lastSeparator >= 0 ? name[(lastSeparator + 1)..] : name;
        return CollectionSimpleName(leaf);
    }

    private static bool IsSystemString(TypeKey type) =>
        (type.Namespace == "System" && type.Name == "String")
        || (string.IsNullOrEmpty(type.Namespace) && type.Name == "string");

    private static bool IsStringLengthField(string name) =>
        name is "_stringLength" or "m_stringLength" or "length";

    private static bool IsCollectionsNamespace(string? ns) =>
        ns == "System.Collections"
        || ns is not null && ns.StartsWith("System.Collections.", StringComparison.Ordinal);

    private static bool IsKnownCollectionName(string name)
    {
        var simple = CollectionSimpleName(name);
        return simple is "List" or "Stack" or "Queue" or "HashSet"
            or "Dictionary" or "SortedList" or "SortedDictionary" or "SortedSet"
            or "LinkedList" or "Collection" or "KeyedCollection"
            or "ConcurrentQueue" or "ConcurrentStack" or "ConcurrentBag"
            or "ConcurrentDictionary" or "ReadOnlyCollection"
            or "ObservableCollection" or "ImmutableList" or "ImmutableHashSet"
            or "ImmutableDictionary" or "ImmutableQueue" or "ImmutableStack";
    }

    private static string CollectionSimpleName(string name)
    {
        var simple = name;
        var plus = simple.LastIndexOf('+');
        if (plus >= 0)
        {
            simple = simple[(plus + 1)..];
        }

        var tick = simple.IndexOf('`');
        if (tick > 0)
        {
            return simple[..tick];
        }

        var open = simple.IndexOf('<');
        return open > 0 ? simple[..open] : simple;
    }

    private static bool HasGenericArity(string name) =>
        name.Contains('`', StringComparison.Ordinal)
        || name.Contains('<', StringComparison.Ordinal);
}
