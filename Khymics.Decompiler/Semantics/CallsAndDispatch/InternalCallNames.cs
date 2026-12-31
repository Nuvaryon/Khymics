using System.Collections.Concurrent;
using System.Collections.Immutable;
using System.Text;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// il2cpp 的 icall 名字。codegen 给每个 InternalCall 方法（源码里的 <c>[MethodImpl(MethodImplOptions.InternalCall)] extern</c>）生成这样一段包装：
/// <code>
/// typedef R (*M_ftn)(实参…);
/// static M_ftn _il2cpp_icall_func;
/// if (!_il2cpp_icall_func)
///     _il2cpp_icall_func = (M_ftn)il2cpp_codegen_resolve_icall("命名空间.类型::方法(形参类型,…)");
/// return _il2cpp_icall_func(实参…);
/// </code>
/// 名字串是 il2cpp icall 表的键（<c>vm/InternalCalls.cpp</c> 按它查本机函数），由 codegen 照这个托管方法拼出来：
/// 类型全名（嵌套类型用 <c>/</c>）、<c>::</c>、方法名、括号里各形参类型的全名（byref 带 <c>&amp;</c>）。所以它说的就是 metadata 里的那个方法。
/// 这里把镜像里只读数据段上的这样一个 C 字符串对回 metadata 的方法；对不上唯一一个就不认。
/// </summary>
public sealed class InternalCallNames(IConstantMemoryReader memory, INamedMethodResolver methods)
{
    private const int MaximumLength = 1024;

    private readonly int _pointerSize = 8;
    private readonly ConcurrentDictionary<ulong, DispatchMethodInfo?> _resolved = new();

    public InternalCallNames(IConstantMemoryReader memory, INamedMethodResolver methods, int pointerSize)
        : this(memory, methods)
    {
        _pointerSize = pointerSize > 0 ? pointerSize : 8;
    }

    public DispatchMethodInfo? At(ulong address) => _resolved.GetOrAdd(address, Resolve);

    private DispatchMethodInfo? Resolve(ulong address)
    {
        if (ReadName(address) is not { } name || Parse(name) is not var (type, method, parameters))
        {
            return null;
        }

        var candidates = methods.ResolveNamedMethods($"metadata.method:{type}::{method}")
            .Where(candidate => candidate.ParameterCount == parameters.Length)
            .ToList();
        if (candidates.Count > 1)
        {
            // 同名同元数的重载：逐个形参比类型名。
            candidates = candidates.Where(candidate => SameParameters(candidate, parameters)).ToList();
        }

        return candidates.Count == 1 ? candidates[0] : null;
    }

    /// <summary>只读数据段上一个以 0 结尾、全是可打印 ASCII 的串。</summary>
    private string? ReadName(ulong address)
    {
        var text = new StringBuilder();
        for (var offset = 0; offset < MaximumLength; offset++)
        {
            if (!memory.TryRead(address + (ulong)offset, 1, out var data) || data.Length < 1)
            {
                return null;
            }

            if (data[0] == 0)
            {
                return text.Length > 0 && memory.IsReadOnly(address, text.Length + 1) ? text.ToString() : null;
            }

            if (data[0] is < 0x20 or > 0x7E)
            {
                return null;
            }

            text.Append((char)data[0]);
        }

        return null;
    }

    /// <summary><c>类型::方法(形参,…)</c> 拆成类型全名（嵌套的 <c>/</c> 换成 <c>.</c>，和 usage 名字同一种写法）、方法名、各形参的类型名。</summary>
    internal static (string Type, string Method, ImmutableArray<string> Parameters)? Parse(string name)
    {
        var open = name.IndexOf('(');
        if (open <= 0 || name[^1] != ')')
        {
            return null;
        }

        var head = name[..open];
        var separator = head.LastIndexOf("::", StringComparison.Ordinal);
        if (separator <= 0 || separator + 2 >= head.Length)
        {
            return null;
        }

        var type = head[..separator];
        var method = head[(separator + 2)..];
        if (type.Any(character => !(char.IsLetterOrDigit(character) || character is '.' or '_' or '/' or '`' or '<' or '>'))
            || method.Any(character => !(char.IsLetterOrDigit(character) || character is '_' or '.' or '<' or '>')))
        {
            return null;
        }

        var inside = name[(open + 1)..^1];
        var parameters = ImmutableArray.CreateBuilder<string>();
        var depth = 0;
        var start = 0;
        for (var index = 0; index <= inside.Length; index++)
        {
            if (index == inside.Length || inside[index] == ',' && depth == 0)
            {
                var part = inside[start..index].Trim();
                if (part.Length == 0 && (index != inside.Length || parameters.Count > 0 || inside.Trim().Length > 0))
                {
                    return null;
                }

                if (part.Length > 0)
                {
                    parameters.Add(part);
                }

                start = index + 1;
            }
            else if (inside[index] is '<' or '[')
            {
                depth++;
            }
            else if (inside[index] is '>' or ']')
            {
                depth--;
            }
        }

        return (type.Replace('/', '.'), method, parameters.ToImmutable());
    }

    private bool SameParameters(DispatchMethodInfo candidate, ImmutableArray<string> parameters) =>
        !candidate.ParameterTypes.IsDefault
        && candidate.ParameterTypes.Length == parameters.Length
        && candidate.ParameterTypes.Zip(parameters).All(pair => SameType(pair.First, pair.Second, _pointerSize));

    /// <summary>icall 名字里的一个形参类型（全名，byref 带 <c>&amp;</c>、指针带 <c>*</c>、数组带 <c>[]</c>/<c>[,]</c>）和 metadata 里那个形参是不是同一个类型。说不清的算不是。</summary>
    private static bool SameType(TypeConstraint declared, string written, int pointerSize)
    {
        if (written.EndsWith('&'))
        {
            var inner = written[..^1];
            return declared is TypeConstraint.ManagedByRef { Type: { } target }
                && SameTypeKey(target, inner);
        }

        if (written.EndsWith('*'))
        {
            if (declared is not TypeConstraint.NativePointer { Pointee: var pointee })
            {
                return false;
            }

            if (pointee is null)
            {
                return written == "System.Void*";
            }

            return SameType(pointee, written[..^1], pointerSize);
        }

        var pointerBits = pointerSize * 8;
        return declared switch
        {
            TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => false,
            TypeConstraint.ManagedReference { Type: { } type } => SameTypeKey(type, written),
            TypeConstraint.ManagedValue { Type: var type } => SameTypeKey(type, written),
            TypeConstraint.Enum { Type: { } type } => SameTypeKey(type, written),
            TypeConstraint.Integer { Width: 1 } => written == "System.Boolean",
            TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => written == "System.SByte",
            TypeConstraint.Integer { Width: 8 } => written == "System.Byte",
            TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => written == "System.Int16",
            TypeConstraint.Integer { Width: 16 } => written is "System.UInt16" or "System.Char",
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } =>
                written == "System.Int32" || (pointerBits == 32 && written == "System.IntPtr"),
            TypeConstraint.Integer { Width: 32 } =>
                written == "System.UInt32" || (pointerBits == 32 && written == "System.UIntPtr"),
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed } =>
                written == "System.Int64" || (pointerBits == 64 && written == "System.IntPtr"),
            TypeConstraint.Integer { Width: 64 } =>
                written == "System.UInt64" || (pointerBits == 64 && written == "System.UIntPtr"),
            TypeConstraint.Float { Width: 32 } => written == "System.Single",
            TypeConstraint.Float { Width: 64 } => written == "System.Double",
            _ => false
        };
    }

    private static bool SameTypeKey(TypeKey type, string written)
    {
        if (written.EndsWith('*'))
        {
            return type.Name.EndsWith('*')
                && SameTypeKey(type with { Name = type.Name[..^1] }, written[..^1]);
        }

        if (TrySplitArraySuffix(written, out var writtenElement, out var writtenRank))
        {
            var expectedSuffix = writtenRank == 1 ? "[]" : $"[{new string(',', writtenRank - 1)}]";
            return ManagedArrayType.RankOf(type.Name) == writtenRank
                && type.Name.EndsWith(expectedSuffix, StringComparison.Ordinal)
                && SameTypeKey(type with { Name = type.Name[..^expectedSuffix.Length] }, writtenElement);
        }

        return SameName(type.Name, type.Namespace, written);
    }

    private static bool TrySplitArraySuffix(string written, out string element, out int rank)
    {
        element = written;
        rank = 0;
        if (!written.EndsWith(']'))
        {
            return false;
        }

        var open = written.LastIndexOf('[');
        if (open <= 0)
        {
            return false;
        }

        var inner = written[(open + 1)..^1];
        for (var i = 0; i < inner.Length; i++)
        {
            if (inner[i] != ',')
            {
                return false;
            }
        }

        element = written[..open];
        rank = inner.Length + 1;
        return true;
    }

    private static bool SameName(string name, string @namespace, string written)
    {
        var normalized = written.Replace('/', '.');
        var full = string.IsNullOrEmpty(@namespace) ? name : $"{@namespace}.{name}";
        return normalized == full || normalized.EndsWith("." + name, StringComparison.Ordinal) && string.IsNullOrEmpty(@namespace);
    }
}
