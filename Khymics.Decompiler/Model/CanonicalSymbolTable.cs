using System.Collections.Concurrent;
using System.Collections.Immutable;
using System.Text;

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
    private readonly ConcurrentDictionary<MethodSignatureKey, MethodBucket> _methodBuckets = new();
    private readonly ConcurrentDictionary<MethodId, MethodKey> _idToMethod = new();

    private int _nextTypeId;
    private int _nextFieldId;
    private int _nextMethodId;

    private readonly record struct FieldCanonicalKey(TypeId DeclaringType, string Name);

    private readonly record struct MethodSignatureKey(
        TypeId DeclaringType,
        string Name,
        int GenericArity,
        ImmutableArray<TypeId> GenericArguments)
    {
        public bool Equals(MethodSignatureKey other) =>
            DeclaringType == other.DeclaringType
            && string.Equals(Name, other.Name, StringComparison.Ordinal)
            && GenericArity == other.GenericArity
            && (GenericArguments.IsDefaultOrEmpty
                ? other.GenericArguments.IsDefaultOrEmpty
                : !other.GenericArguments.IsDefaultOrEmpty
                    && GenericArguments.AsSpan().SequenceEqual(other.GenericArguments.AsSpan()));

        public override int GetHashCode()
        {
            var hash = new HashCode();
            hash.Add(DeclaringType);
            hash.Add(Name, StringComparer.Ordinal);
            hash.Add(GenericArity);
            if (!GenericArguments.IsDefaultOrEmpty)
            {
                foreach (var arg in GenericArguments)
                {
                    hash.Add(arg);
                }
            }

            return hash.ToHashCode();
        }
    }

    private sealed class MethodBucket
    {
        public readonly object Gate = new();
        public readonly Dictionary<uint, MethodId> ByToken = [];
        public MethodId? TokenlessId;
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
        var ns = StripPrintedTypeArguments(type.Namespace ?? string.Empty);
        var name = StripPrintedTypeArguments(type.Name ?? string.Empty);
        var args = type.Arguments;

        var combined = string.IsNullOrEmpty(ns) ? name : $"{ns}.{name}";
        combined = ReplacePlusOutsideBrackets(combined);
        var split = LastTopLevelDot(combined);
        var normalizedNs = split >= 0 ? combined[..split] : string.Empty;
        var normalizedName = split >= 0 ? combined[(split + 1)..] : combined;

        if (args.IsDefaultOrEmpty)
        {
            return new TypeKey(assembly, normalizedNs, normalizedName);
        }

        var builder = ImmutableArray.CreateBuilder<TypeKey>(args.Length);
        foreach (var argument in args)
        {
            builder.Add(NormalizeTypeKey(argument));
        }

        return new TypeKey(assembly, normalizedNs, normalizedName, builder.MoveToImmutable());
    }

    private static string StripPrintedTypeArguments(string text)
    {
        if (!text.Contains('<', StringComparison.Ordinal))
        {
            return text;
        }

        var builder = new StringBuilder(text.Length);
        var index = 0;
        while (index < text.Length)
        {
            if (text[index] == '<' && index > 0 && text[index - 1] is not ('.' or '+'))
            {
                var depth = 0;
                var end = index;
                for (; end < text.Length; end++)
                {
                    if (text[end] == '<')
                    {
                        depth++;
                    }
                    else if (text[end] == '>')
                    {
                        depth--;
                        if (depth == 0)
                        {
                            break;
                        }
                    }
                }

                if (end < text.Length
                    && depth == 0
                    && (end + 1 == text.Length || text[end + 1] is '.' or '+' or '['))
                {
                    index = end + 1;
                    continue;
                }
            }

            builder.Append(text[index]);
            index++;
        }

        return builder.ToString();
    }

    private static string ReplacePlusOutsideBrackets(string text)
    {
        if (!text.Contains('+'))
        {
            return text;
        }

        var chars = text.ToCharArray();
        var angleDepth = 0;
        var squareDepth = 0;
        for (var i = 0; i < chars.Length; i++)
        {
            switch (chars[i])
            {
                case '<': angleDepth++; break;
                case '>': if (angleDepth > 0) angleDepth--; break;
                case '[': squareDepth++; break;
                case ']': if (squareDepth > 0) squareDepth--; break;
                case '+' when angleDepth == 0 && squareDepth == 0:
                    chars[i] = '.';
                    break;
            }
        }

        return new string(chars);
    }

    private static int LastTopLevelDot(string text)
    {
        var angleDepth = 0;
        var squareDepth = 0;
        for (var i = text.Length - 1; i >= 0; i--)
        {
            switch (text[i])
            {
                case '>': angleDepth++; break;
                case '<': if (angleDepth > 0) angleDepth--; break;
                case ']': squareDepth++; break;
                case '[': if (squareDepth > 0) squareDepth--; break;
                case '.' when angleDepth == 0 && squareDepth == 0:
                    return i;
            }
        }

        return -1;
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
        var signature = new MethodSignatureKey(declaringId, method.Name ?? string.Empty, method.GenericArity, argIds);
        var bucket = _methodBuckets.GetOrAdd(signature, static _ => new MethodBucket());
        lock (bucket.Gate)
        {
            if (method.Token is { } token)
            {
                if (bucket.ByToken.TryGetValue(token, out var existing))
                {
                    return existing;
                }

                // 若该签名此前仅有一个无 token 占位且尚无其他带 token 重载，则单调晋升该 ID。
                // 保留 TokenlessId 指向 soleTokenless，确保后续有更多重载再以 Token == null 查询时仍保持严格幂等。
                if (bucket.ByToken.Count == 0 && bucket.TokenlessId is { } soleTokenless)
                {
                    bucket.ByToken[token] = soleTokenless;
                    _idToMethod[soleTokenless] = method;
                    return soleTokenless;
                }

                var allocated = new MethodId(Interlocked.Increment(ref _nextMethodId));
                bucket.ByToken[token] = allocated;
                _idToMethod[allocated] = method;
                return allocated;
            }

            if (bucket.TokenlessId is { } existingTokenless)
            {
                return existingTokenless;
            }

            // 仅当该签名下恰有唯一带 token 方法（无重载歧义）时才与无 token 查询统一，并记忆为 TokenlessId 以维持幂等。
            if (bucket.ByToken.Count == 1)
            {
                var sole = bucket.ByToken.Values.First();
                bucket.TokenlessId = sole;
                return sole;
            }

            var tokenlessId = new MethodId(Interlocked.Increment(ref _nextMethodId));
            bucket.TokenlessId = tokenlessId;
            _idToMethod[tokenlessId] = method;
            return tokenlessId;
        }
    }

    public bool TryGetType(TypeId id, out TypeKey type) => _idToType.TryGetValue(id, out type);

    public bool TryGetField(FieldId id, out FieldKey field) => _idToField.TryGetValue(id, out field);

    public bool TryGetMethod(MethodId id, out MethodKey method) => _idToMethod.TryGetValue(id, out method);

    public bool SameType(TypeKey left, TypeKey right) => InternType(left) == InternType(right);

    public bool SameField(FieldKey left, FieldKey right) => InternField(left) == InternField(right);

    public bool SameMethod(MethodKey left, MethodKey right) => InternMethod(left) == InternMethod(right);
}
