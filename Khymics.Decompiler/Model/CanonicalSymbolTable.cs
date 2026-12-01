using System.Collections.Concurrent;
using System.Collections.Immutable;

namespace Khymics.Decompiler.Model;

/// <summary>规范化驻留后的类型句柄（跨程序集别名与泛型拼法唯一、传递相等）。</summary>
public readonly record struct TypeId(int Value)
{
    public bool IsNone => Value <= 0;

    public override string ToString() => $"T#{Value}";
}

/// <summary>规范化驻留后的字段句柄（消除 token 有无混用导致的非传递相等）。</summary>
public readonly record struct FieldId(int Value)
{
    public bool IsNone => Value <= 0;

    public override string ToString() => $"F#{Value}";
}

/// <summary>规范化驻留后的方法句柄。</summary>
public readonly record struct MethodId(int Value)
{
    public bool IsNone => Value <= 0;

    public override string ToString() => $"M#{Value}";
}

/// <summary>
/// 规范符号驻留表：把 Unity 2020–6000.6 不同来源（global-metadata、mscorlib / System.Private.CoreLib / netstandard、
/// 泛型实例化拼法、带/不带 token 的 <see cref="FieldKey"/>）映射到传递相等的规范整型句柄 <see cref="TypeId"/> /
/// <see cref="FieldId"/> / <see cref="MethodId"/>。全程线程安全、无全局静态状态泄漏。
/// </summary>
public sealed class CanonicalSymbolTable
{
    private const string CoreLibCanonicalName = "corlib";

    private readonly ConcurrentDictionary<TypeKey, TypeId> _typeToId = new();
    private readonly ConcurrentDictionary<TypeId, TypeKey> _idToType = new();
    private readonly ConcurrentDictionary<FieldCanonicalKey, FieldId> _fieldToId = new();
    private readonly ConcurrentDictionary<FieldId, FieldKey> _idToField = new();
    private readonly ConcurrentDictionary<MethodCanonicalKey, MethodId> _methodToId = new();
    private readonly ConcurrentDictionary<MethodId, MethodKey> _idToMethod = new();

    private int _nextTypeId;
    private int _nextFieldId;
    private int _nextMethodId;

    private readonly record struct FieldCanonicalKey(TypeId DeclaringType, string Name);

    private readonly record struct MethodCanonicalKey(
        TypeId DeclaringType,
        string Name,
        int GenericArity,
        uint? Token,
        ImmutableArray<TypeId> GenericArguments)
    {
        public bool Equals(MethodCanonicalKey other) =>
            DeclaringType == other.DeclaringType
            && string.Equals(Name, other.Name, StringComparison.Ordinal)
            && GenericArity == other.GenericArity
            && Token == other.Token
            && (GenericArguments.IsDefaultOrEmpty
                ? other.GenericArguments.IsDefaultOrEmpty
                : !other.GenericArguments.IsDefaultOrEmpty
                    && GenericArguments.AsSpan().SequenceEqual(other.GenericArguments.AsSpan()));

        public override int GetHashCode() =>
            HashCode.Combine(DeclaringType, Name, GenericArity, Token, GenericArguments.IsDefault ? 0 : GenericArguments.Length);
    }

    public static string NormalizeAssembly(string? assembly)
    {
        if (string.IsNullOrWhiteSpace(assembly))
        {
            return string.Empty;
        }

        if (TypeKey.IsCoreLibAssembly(assembly))
        {
            return CoreLibCanonicalName;
        }

        var trimmed = assembly.Trim();
        return trimmed.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            ? trimmed[..^4]
            : trimmed;
    }

    public static TypeKey NormalizeTypeKey(TypeKey type)
    {
        var assembly = NormalizeAssembly(type.Assembly);
        var ns = type.Namespace ?? string.Empty;
        var name = type.Name ?? string.Empty;
        if (type.Arguments.IsDefaultOrEmpty)
        {
            return new TypeKey(assembly, ns, name);
        }

        var builder = ImmutableArray.CreateBuilder<TypeKey>(type.Arguments.Length);
        foreach (var argument in type.Arguments)
        {
            builder.Add(NormalizeTypeKey(argument));
        }

        return new TypeKey(assembly, ns, name, builder.MoveToImmutable());
    }

    public TypeId InternType(TypeKey type)
    {
        var normalized = NormalizeTypeKey(type);
        if (_typeToId.TryGetValue(normalized, out var existing))
        {
            return existing;
        }

        var allocated = new TypeId(Interlocked.Increment(ref _nextTypeId));
        var actual = _typeToId.GetOrAdd(normalized, allocated);
        if (actual == allocated)
        {
            _idToType[actual] = type;
        }

        return actual;
    }

    public FieldId InternField(FieldKey field)
    {
        var declaringId = InternType(field.DeclaringType);
        var key = new FieldCanonicalKey(declaringId, field.Name ?? string.Empty);
        if (_fieldToId.TryGetValue(key, out var existing))
        {
            // 若新键带有 metadata token 而已存条目尚未带 token，单调补充（不改变 ID）。
            if (field.Token is not null && _idToField.TryGetValue(existing, out var prev) && prev.Token is null)
            {
                _idToField[existing] = field;
            }

            return existing;
        }

        var allocated = new FieldId(Interlocked.Increment(ref _nextFieldId));
        var actual = _fieldToId.GetOrAdd(key, allocated);
        if (actual == allocated)
        {
            _idToField[actual] = field;
        }

        return actual;
    }

    public MethodId InternMethod(MethodKey method)
    {
        var declaringId = InternType(method.DeclaringType);
        var argIds = method.Arguments.IsDefaultOrEmpty
            ? ImmutableArray<TypeId>.Empty
            : [.. method.Arguments.Select(InternType)];
        var key = new MethodCanonicalKey(declaringId, method.Name ?? string.Empty, method.GenericArity, method.Token, argIds);
        if (_methodToId.TryGetValue(key, out var existing))
        {
            return existing;
        }

        var allocated = new MethodId(Interlocked.Increment(ref _nextMethodId));
        var actual = _methodToId.GetOrAdd(key, allocated);
        if (actual == allocated)
        {
            _idToMethod[actual] = method;
        }

        return actual;
    }

    public bool TryGetType(TypeId id, out TypeKey type) => _idToType.TryGetValue(id, out type);

    public bool TryGetField(FieldId id, out FieldKey field) => _idToField.TryGetValue(id, out field);

    public bool TryGetMethod(MethodId id, out MethodKey method) => _idToMethod.TryGetValue(id, out method);

    public bool SameType(TypeKey left, TypeKey right) => InternType(left) == InternType(right);

    public bool SameField(FieldKey left, FieldKey right) => InternField(left) == InternField(right);
}
