using System.Collections.Immutable;
using System.Linq;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

internal static class CSharpTypeRenderer
{
    private static readonly AsyncLocal<string?> s_sharedTypeParameterName = new();
    private static readonly AsyncLocal<IReadOnlyList<string>?> s_sharedTypeParameterNames = new();
    private static readonly AsyncLocal<IReadOnlySet<string>?> s_inScopeParameterNames = new();
    private static readonly AsyncLocal<bool> s_noTypeParametersInScope = new();

    // 泛型共享代码使用不带程序集和命名空间的 T / TM 占位。它们会与全局类型或嵌套枚举短名重名。
    internal static bool IsScopedTypeParameter(TypeKey key) =>
        string.IsNullOrEmpty(key.Assembly) && string.IsNullOrEmpty(key.Namespace)
        && key.Arguments.IsDefaultOrEmpty && s_inScopeParameterNames.Value?.Contains(key.Name) == true;

    internal static IDisposable EnterSharedTypeParameterScope(string? parameterName, bool noTypeParametersInScope = false)
    {
        var previousName = s_sharedTypeParameterName.Value;
        var previousNames = s_sharedTypeParameterNames.Value;
        var previousInScope = s_inScopeParameterNames.Value;
        var previousNoParams = s_noTypeParametersInScope.Value;
        s_sharedTypeParameterName.Value = string.IsNullOrWhiteSpace(parameterName) ? null : parameterName;
        s_sharedTypeParameterNames.Value = null;
        s_inScopeParameterNames.Value = null;
        s_noTypeParametersInScope.Value = noTypeParametersInScope;
        return new SharedTypeParameterRestore(previousName, previousNames, previousInScope, previousNoParams);
    }

    internal static IDisposable EnterSharedTypeParameterScope(
        IReadOnlyList<string>? parameterNames,
        IReadOnlySet<string>? inScopeParameterNames = null,
        string? fallbackName = null,
        bool noTypeParametersInScope = false)
    {
        var previousName = s_sharedTypeParameterName.Value;
        var previousNames = s_sharedTypeParameterNames.Value;
        var previousInScope = s_inScopeParameterNames.Value;
        var previousNoParams = s_noTypeParametersInScope.Value;
        s_sharedTypeParameterName.Value = string.IsNullOrWhiteSpace(fallbackName) ? null : fallbackName;
        s_sharedTypeParameterNames.Value = parameterNames is { Count: > 0 } ? parameterNames : null;
        s_inScopeParameterNames.Value = inScopeParameterNames;
        s_noTypeParametersInScope.Value = noTypeParametersInScope;
        return new SharedTypeParameterRestore(previousName, previousNames, previousInScope, previousNoParams);
    }

    private sealed class SharedTypeParameterRestore(
        string? previousName,
        IReadOnlyList<string>? previousNames,
        IReadOnlySet<string>? previousInScope,
        bool previousNoParams) : IDisposable
    {
        public void Dispose()
        {
            s_sharedTypeParameterName.Value = previousName;
            s_sharedTypeParameterNames.Value = previousNames;
            s_inScopeParameterNames.Value = previousInScope;
            s_noTypeParametersInScope.Value = previousNoParams;
        }
    }

    public static TypeSyntax Render(TypeConstraint type) =>
        SyntaxFactory.ParseTypeName(RenderName(type));

    /// <summary>
    /// 方法 / 属性声明的返回类型。按引用返回（签名的返回类型带 byref）写成 <c>ref T</c>；别处的 byref 值是一枚地址，照旧。
    /// </summary>
    public static TypeSyntax RenderReturn(TypeConstraint type) =>
        type is TypeConstraint.ManagedByRef { Type: not null } byRef
            ? SyntaxFactory.RefType(RenderByRefElement(byRef))
            : Render(type);

    /// <summary>泛型实参位置上的类型：指针及指针数组不能作类型实参（CS0306），退化为同宽的 nint / nint[]。</summary>
    public static TypeSyntax RenderTypeArgument(TypeConstraint type)
    {
        if (IsPointer(type))
        {
            return SyntaxFactory.ParseTypeName("nint");
        }

        var rendered = RenderName(type);
        if (!rendered.Contains('*', StringComparison.Ordinal))
        {
            return SyntaxFactory.ParseTypeName(rendered);
        }

        var rank = ManagedArrayType.RankOf(rendered);
        return SyntaxFactory.ParseTypeName(rank >= 1 ? "nint" + ManagedArrayType.RankSuffix(rank) : "nint");
    }

    /// <summary>写出来是 C# 指针类型（<c>T*</c> / <c>delegate*&lt;...&gt;</c>）。</summary>
    public static bool IsPointer(TypeConstraint? type) =>
        type is TypeConstraint.FunctionPointer
        || type is TypeConstraint.NativePointer && UnmanagedPointerTyping.IsTypedPointer(type)
        || (type is TypeConstraint.ManagedValue { Type: var vk } && vk.Name?.EndsWith('*') == true)
        || (type is TypeConstraint.ManagedReference { Type: { } rk } && rk.Name?.EndsWith('*') == true);

    public static TypeSyntax RenderStorage(TypeConstraint type) =>
        RenderName(type) == "void"
            ? SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword))
            : Render(type);

    /// <summary>
    /// 类型名，内置类型按 C# 别名写（<c>System.String</c> 是 <c>string</c>）。判定要拿类型名
    /// 互相比对时必须都走这里：一边写 <c>System.String</c>、另一边写 <c>string</c> 就永远
    /// 对不上，而内置类型上声明的运算符（string 的 <c>==</c>、decimal 的 <c>+</c>）全靠这个比对。
    /// </summary>
    internal static string RenderName(TypeKey type) => Managed(type);

    public static string RenderName(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer integer when integer.IsCharacter => "char",
        TypeConstraint.Integer { IsNativeInteger: true } native => native.Signedness == Signedness.Unsigned ? "nuint" : "nint",
        TypeConstraint.Integer integer => integer.Width switch
        {
            1 => "bool",
            8 when integer.Signedness == Signedness.Unsigned => "byte",
            8 => "sbyte",
            16 when integer.Signedness == Signedness.Unsigned => "ushort",
            16 => "short",
            32 when integer.Signedness == Signedness.Unsigned => "uint",
            32 => "int",
            64 when integer.Signedness == Signedness.Unsigned => "ulong",
            64 => "long",
            _ => "nint"
        },
        TypeConstraint.Float { Width: 32 } => "float",
        TypeConstraint.Float => "double",
        // 元素能写成 C# 指针的指针（metadata 的 ELEMENT_TYPE_PTR、UnmanagedPointerTyping 定型的局部）写成 T*；元素说不清的仍是 nint。
        TypeConstraint.NativePointer { Pointee: var pointee } when UnmanagedPointerTyping.IsElement(pointee) => RenderName(pointee!) + "*",
        TypeConstraint.NativePointer => "nint",
        TypeConstraint.FunctionPointer fnPtr => RenderFunctionPointer(fnPtr),
        TypeConstraint.ManagedReference reference =>
            reference.Type is null ? "object" : Managed(reference.Type.Value),
        TypeConstraint.ManagedByRef => "nint",
        TypeConstraint.ManagedValue value =>
            string.IsNullOrEmpty(value.Type.Name) ? "object" : value.Type.FullName == "System.Void" ? "void" : Managed(value.Type),
        TypeConstraint.Enum value => Managed(value.Type),
        TypeConstraint.Conflict => "object",
        _ => "object"
    };

    private static string RenderFunctionPointer(TypeConstraint.FunctionPointer fnPtr)
    {
        var prefix = fnPtr.IsUnmanaged
            ? string.IsNullOrEmpty(fnPtr.CallingConvention)
                ? "delegate* unmanaged"
                : $"delegate* unmanaged[{fnPtr.CallingConvention}]"
            : "delegate*";
        var typeArgs = fnPtr.Parameters.Select(RenderName).Append(RenderName(fnPtr.ReturnType));
        return $"{prefix}<{string.Join(", ", typeArgs)}>";
    }

    /// <summary>
    /// ECMA <c>ELEMENT_TYPE_CHAR</c>（0x03）与 <c>System.Char</c>。il2cpp 2020–6000
    /// 字符串下标就是这个类型；不要跟 <c>ushort</c>（0x07）混。
    /// </summary>
    internal static bool IsCharacter(TypeConstraint type) =>
        RenderName(type) == "char";

    /// <summary>按引用参数的目标元素类型名（剥去 ref/in/out，System.Void 退成 object）；未知元素返回 null。</summary>
    internal static string? RenderByRefElementName(TypeConstraint.ManagedByRef byRef)
    {
        if (byRef.Type is not { } referent || string.IsNullOrEmpty(referent.Name))
        {
            return null;
        }

        return ByRefPointerStorage.View(referent, byRef.Evidence) is { } pointer
            ? RenderName(pointer)
            : referent.FullName == "System.Void" ? "object" : Managed(referent);
    }

    /// <summary>按引用参数完整形式（<c>in Vector3</c> / <c>out int</c> / <c>ref float</c>），未知元素退回 <c>nint</c>。</summary>
    internal static string RenderByRefName(TypeConstraint.ManagedByRef byRef)
    {
        if (RenderByRefElementName(byRef) is not { } element)
        {
            return "nint";
        }

        var modifier = byRef.Direction switch
        {
            ByRefDirection.In => "in",
            ByRefDirection.Out => "out",
            _ => "ref"
        };
        return $"{modifier} {element}";
    }

    /// <summary>按引用参数的目标元素类型语法节点，未知元素退回 <c>nint</c>。</summary>
    internal static TypeSyntax RenderByRefElement(TypeConstraint.ManagedByRef byRef) =>
        SyntaxFactory.ParseTypeName(RenderByRefElementName(byRef) ?? "nint");

    internal static bool IsDirectTypeName(TypeKey type)
    {
        if (string.IsNullOrEmpty(type.Name) || type.Namespace == FactDbSemanticAdapters.SymbolicMetadataSlotNamespace)
        {
            return false;
        }

        var stem = type.Name;
        var hadArray = false;
        while (true)
        {
            if (ManagedArrayType.RankOf(stem) is var rank and >= 1)
            {
                hadArray = true;
                stem = stem[..^ManagedArrayType.RankSuffix(rank).Length];
                continue;
            }

            if (stem.EndsWith('*') && stem.Length > 1)
            {
                if (hadArray)
                {
                    return false;
                }

                stem = stem[..^1];
                continue;
            }

            break;
        }

        return IsSimpleManagedName(stem);
    }

    /// <summary>
    /// 泛型定义名（<c>List`1</c>）以及段中已写实参的嵌套泛型（<c>Outer&lt;int&gt;.Inner</c>、<c>Dictionary&lt;string, int[]&gt;</c>）
    /// 可以直接写成托管类型名，不要退化成 <c>object</c> 或把尖括号清洗成下划线。
    /// </summary>
    private static bool IsSimpleManagedName(string name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var segments = SplitTopLevelSegments(name);
        if (segments.Count == 0)
        {
            return false;
        }

        foreach (var segment in segments)
        {
            if (!IsSimpleManagedSegment(segment))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsSimpleManagedSegment(string segment)
    {
        if (string.IsNullOrEmpty(segment))
        {
            return false;
        }

        var rest = segment;
        if (rest[0] == '<')
        {
            var close = FindMatchingAngleClose(rest, 0);
            if (close < 0 || close == rest.Length - 1)
            {
                return false;
            }

            rest = rest[(close + 1)..];
        }

        if (TrySplitGeneric(rest, out var head, out var args))
        {
            if (!IsPlainSegmentWithOptionalArity(head))
            {
                return false;
            }

            foreach (var arg in args)
            {
                if (!IsValidGenericArgumentText(arg))
                {
                    return false;
                }
            }

            return true;
        }

        return IsPlainSegmentWithOptionalArity(rest);
    }

    private static bool IsPlainSegmentWithOptionalArity(string segment)
    {
        if (string.IsNullOrEmpty(segment) || segment.IndexOfAny(['[', ']', '*', '&', '<', '>']) >= 0)
        {
            return false;
        }

        var tick = segment.IndexOf('`');
        if (tick < 0)
        {
            return true;
        }

        var arity = segment[(tick + 1)..];
        return tick > 0 && arity.Length > 0 && arity.All(char.IsDigit);
    }

    private static bool IsValidGenericArgumentText(string arg)
    {
        var trimmed = arg.Trim();
        if (string.IsNullOrEmpty(trimmed))
        {
            return false;
        }

        if (trimmed.EndsWith('?') && trimmed.Length > 1)
        {
            trimmed = trimmed[..^1].TrimEnd();
        }

        while (true)
        {
            if (ManagedArrayType.RankOf(trimmed) is var rank and >= 1)
            {
                trimmed = trimmed[..^ManagedArrayType.RankSuffix(rank).Length].TrimEnd();
                continue;
            }

            if (trimmed.EndsWith('*') && trimmed.Length > 1)
            {
                trimmed = trimmed[..^1].TrimEnd();
                continue;
            }

            break;
        }

        return IsSimpleManagedName(trimmed);
    }

    internal static List<string> SplitTopLevelSegments(string value)
    {
        var result = new List<string>();
        var angleDepth = 0;
        var bracketDepth = 0;
        var start = 0;
        for (var i = 0; i < value.Length; i++)
        {
            switch (value[i])
            {
                case '<':
                    angleDepth++;
                    break;
                case '>':
                    if (angleDepth > 0)
                    {
                        angleDepth--;
                    }

                    break;
                case '[':
                    bracketDepth++;
                    break;
                case ']':
                    if (bracketDepth > 0)
                    {
                        bracketDepth--;
                    }

                    break;
                case '.' or '+' when angleDepth == 0 && bracketDepth == 0:
                    if (i > start)
                    {
                        result.Add(value[start..i]);
                    }

                    start = i + 1;
                    break;
            }
        }

        if (angleDepth == 0 && bracketDepth == 0 && start < value.Length)
        {
            result.Add(value[start..]);
        }
        else if (angleDepth != 0 || bracketDepth != 0)
        {
            result.Clear();
        }

        return result;
    }

    private static string Managed(TypeKey type, int? placeholderSlot = null)
    {
        if (string.IsNullOrEmpty(type.Name) || type.Namespace == FactDbSemanticAdapters.SymbolicMetadataSlotNamespace)
        {
            return "object";
        }

        // 完全共享的那份实例化里的占位类型：代码写的是类型形参（方法体取自这份实例化时，签名里的 T 打印成了占位类型，别处的 `default(__Il2CppFullySharedGenericType)` 编不过）。
        // `where T : struct` 的形参占位是另一个名字（__Il2CppFullySharedGenericStructType），同样是那个类型形参。
        if (type.Name is FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)
        {
            if (s_sharedTypeParameterNames.Value is { Count: > 0 } names)
            {
                var slot = placeholderSlot ?? 0;
                return slot < names.Count ? names[slot] : (s_sharedTypeParameterName.Value ?? names[^1]);
            }

            if (s_sharedTypeParameterName.Value is { } overrideName)
            {
                return overrideName;
            }

            return placeholderSlot is > 0 ? $"T{placeholderSlot.Value}" : "T";
        }

        // 在真实元数据确认当前作用域无泛型形参（或仅部分外层/方法形参在作用域内）时，
        // 泄漏出的未在作用域内的裸类型参数名统一安全降级为 `object`（避免 CS0246）。
        if ((s_noTypeParametersInScope.Value || s_inScopeParameterNames.Value is not null)
            && IsLeakedTypeParameterInScope(type))
        {
            return "object";
        }

        if (TryRewriteGenericName(type, out var rewritten))
        {
            type = rewritten;
        }

        if (ManagedArrayType.RankOf(type.Name) is var rank and >= 1)
        {
            var element = type with
            {
                Name = type.Name[..^ManagedArrayType.RankSuffix(rank).Length]
            };
            var inner = Managed(element, placeholderSlot);
            // 元素写不出名字（退成 object）时整颗数组也只能是 object；元素本来就是 System.Object 时是 object[]
            // （`new object[] { move, rate, … }` 声明成 object 就没有下标可写）。
            return (inner == "object" && !IsSystemObject(element)) || inner.EndsWith('*')
                ? "object"
                : inner + ManagedArrayType.RankSuffix(rank);
        }

        if (type.Name.EndsWith('*') && type.Name.Length > 1)
        {
            var pointee = type with { Name = type.Name[..^1] };
            var inner = pointee.FullName == "System.Void" || (string.IsNullOrEmpty(pointee.Namespace) && pointee.Name is "Void" or "void")
                ? "void"
                : Managed(pointee, placeholderSlot);
            return inner == "object" ? "void*" : inner + "*";
        }

        if (IsNullable(type) && type.Arguments.Length == 1)
        {
            var inner = Managed(type.Arguments[0], placeholderSlot);
            return inner == "object" ? "object" : inner + "?";
        }

        if (HasConstructedGenericSegment(type))
        {
            return RenderConstructedSegmentType(type);
        }

        var definition = type.Definition;
        if (!IsDirectTypeName(definition))
        {
            return "object";
        }

        if (!type.IsConstructed)
        {
            return ManagedName(definition.FullName);
        }

        var nextSlot = 0;
        var scopedParamCount = s_sharedTypeParameterNames.Value?.Count ?? 0;
        var positionalGenericSlots = scopedParamCount > 0
            && (type.Arguments.Length == scopedParamCount
                || (type.Arguments.Length > scopedParamCount && type.Arguments.Length % scopedParamCount == 0));
        var renderedArgs = new string[type.Arguments.Length];
        for (var i = 0; i < type.Arguments.Length; i++)
        {
            var arg = type.Arguments[i];
            int? argSlot = ContainsSharedPlaceholder(arg)
                ? (positionalGenericSlots ? i % scopedParamCount : nextSlot++)
                : null;
            renderedArgs[i] = Managed(arg, argSlot);
        }

        return CSharpNames.GenericTypeName(
            definition.Namespace,
            definition.Name,
            renderedArgs);
    }

    private static bool ContainsSharedPlaceholder(TypeKey key) =>
        !string.IsNullOrEmpty(key.Name)
        && (key.Name is FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName
            || ManagedArrayType.RankOf(key.Name) is var rank and >= 1
                && ContainsSharedPlaceholder(key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] })
            || key.IsConstructed && key.Arguments.Any(ContainsSharedPlaceholder));

    private static bool HasConstructedGenericSegment(TypeKey type)
    {
        static bool SegmentHasArgs(string segment)
        {
            if (string.IsNullOrEmpty(segment))
            {
                return false;
            }

            var rest = segment;
            if (rest[0] == '<')
            {
                var close = FindMatchingAngleClose(rest, 0);
                if (close < 0 || close == rest.Length - 1)
                {
                    return false;
                }

                rest = rest[(close + 1)..];
            }

            return TrySplitGeneric(rest, out _, out _);
        }

        return (!string.IsNullOrEmpty(type.Namespace) && SplitTopLevelSegments(type.Namespace).Any(SegmentHasArgs))
            || (!string.IsNullOrEmpty(type.Name) && SplitTopLevelSegments(type.Name).Any(SegmentHasArgs));
    }

    private static int FindMatchingAngleClose(string text, int openIndex)
    {
        if (openIndex < 0 || openIndex >= text.Length || text[openIndex] != '<')
        {
            return -1;
        }

        var depth = 0;
        for (var i = openIndex; i < text.Length; i++)
        {
            if (text[i] == '<')
            {
                depth++;
            }
            else if (text[i] == '>')
            {
                depth--;
                if (depth == 0)
                {
                    return i;
                }
            }
        }

        return -1;
    }

    private static string RenderConstructedSegmentType(TypeKey type)
    {
        var nsSegments = string.IsNullOrEmpty(type.Namespace) ? [] : SplitTopLevelSegments(type.Namespace);
        var nameSegments = string.IsNullOrEmpty(type.Name) ? [] : SplitTopLevelSegments(type.Name);
        if (nsSegments.Count == 0 && nameSegments.Count == 0)
        {
            return "object";
        }

        var allSegments = new List<string>(nsSegments.Count + nameSegments.Count);
        allSegments.AddRange(nsSegments);
        allSegments.AddRange(nameSegments);

        foreach (var seg in allSegments)
        {
            if (!IsSimpleManagedSegment(seg))
            {
                return "object";
            }
        }

        var parts = new List<string>(allSegments.Count);
        var nextPlaceholderSlot = 0;
        var scopedSegParamCount = s_sharedTypeParameterNames.Value?.Count ?? 0;
        var positionalSegSlots = scopedSegParamCount > 0
            && type.IsConstructed
            && (type.Arguments.Length == scopedSegParamCount
                || (type.Arguments.Length > scopedSegParamCount && type.Arguments.Length % scopedSegParamCount == 0));
        var extraArgs = type.IsConstructed
            ? type.Arguments.Select((arg, idx) =>
            {
                int? slot = ContainsSharedPlaceholder(arg)
                    ? (positionalSegSlots ? idx % scopedSegParamCount : nextPlaceholderSlot++)
                    : null;
                return Managed(arg, slot);
            }).ToArray()
            : null;
        var extraCursor = 0;

        for (var i = 0; i < allSegments.Count; i++)
        {
            var seg = allSegments[i];
            if (TrySplitGeneric(seg, out var head, out var segArgs))
            {
                var tick = head.IndexOf('`');
                var core = tick >= 0 ? head[..tick] : head;
                var renderedHead = CSharpNames.Identifier(CSharpNames.StripSharedGenericSuffix(core), "UnknownType");
                var renderedSegArgs = segArgs.Select(arg =>
                {
                    var argKey = FromPrintedName(type.Assembly, arg);
                    int? slot = ContainsSharedPlaceholder(argKey) ? nextPlaceholderSlot++ : null;
                    return Managed(argKey, slot);
                });
                parts.Add($"{renderedHead}<{string.Join(", ", renderedSegArgs)}>");
            }
            else
            {
                var tick = seg.IndexOf('`');
                var core = tick >= 0 ? seg[..tick] : seg;
                var arity = tick >= 0 && SafeNumerics.TryParseAsciiInt32(seg.AsSpan(tick + 1), out var parsed) ? parsed : 0;
                var renderedHead = CSharpNames.Identifier(CSharpNames.StripSharedGenericSuffix(core), "UnknownType");
                if (arity > 0)
                {
                    var segAssigned = new List<string>(arity);
                    for (var slot = 0; slot < arity; slot++)
                    {
                        segAssigned.Add(extraArgs is not null && extraCursor < extraArgs.Length ? extraArgs[extraCursor++] : "object");
                    }

                    parts.Add($"{renderedHead}<{string.Join(", ", segAssigned)}>");
                }
                else if (i == allSegments.Count - 1 && extraArgs is not null && extraCursor < extraArgs.Length)
                {
                    parts.Add($"{renderedHead}<{string.Join(", ", extraArgs.Skip(extraCursor))}>");
                    extraCursor = extraArgs.Length;
                }
                else
                {
                    parts.Add(renderedHead);
                }
            }
        }

        return string.Join(".", parts);
    }

    private static bool IsSystemObject(TypeKey type) =>
        !type.IsConstructed && type.Namespace == "System" && type.Name == "Object";

    private static bool IsLeakedTypeParameterInScope(TypeKey type)
    {
        if (s_inScopeParameterNames.Value is { } inScope
            && !string.IsNullOrEmpty(type.Name)
            && inScope.Contains(type.Name))
        {
            return false;
        }

        if (CSharpCoercion.IsUnboundTypeParameter(type))
        {
            return true;
        }

        // 来自外部程序集开放泛型的类型形参可能携带程序集名（如 `TypeKey("mscorlib.dll", "", "T")` 或 `TM` / `U`）：
        // 无命名空间、无泛型实参、未命中元数据真实类型定义且符合经典泛型形参命名时按泄漏形参降级。
        return string.IsNullOrEmpty(type.Namespace)
            && !string.IsNullOrEmpty(type.Name)
            && type.Arguments.IsDefaultOrEmpty
            && (type.Name.Length == 1 && char.IsUpper(type.Name[0])
                || type.Name.Length >= 2 && type.Name[0] == 'T' && (char.IsUpper(type.Name[1]) || char.IsDigit(type.Name[1])))
            && type.Name.IndexOfAny(['.', '+', '/', '[', '*', '`', '<']) < 0
            && CSharpCoercion.IsValueType?.Invoke(type) is null
            && CSharpCoercion.IsValueType?.Invoke(type with { Assembly = string.Empty }) is null;
    }

    /// <summary>
    /// metadata / dump 常把构造泛型写进 Name（<c>Nullable&lt;double&gt;</c>），
    /// 没有填 <see cref="TypeKey.GenericArguments"/>。再走 Identifier 会变成
    /// <c>Nullable_double_</c>。拆开后再按构造泛型渲染。
    /// </summary>
    private static bool TryRewriteGenericName(TypeKey type, out TypeKey rewritten)
    {
        rewritten = type;
        if (type.IsConstructed)
        {
            return false;
        }

        var fromName = TrySplitGeneric(type.Name, out var definition, out var arguments);
        if (!fromName && !TrySplitGeneric(type.FullName, out definition, out arguments))
        {
            return false;
        }

        // 嵌套类型的 Name 本身带点（`List.Enumerator`）：点前面是外层类型，不是命名空间。
        // 只有 Name 里没有命名空间信息、又是从 FullName 拆出来的，才把前缀当命名空间。
        var ns = type.Namespace;
        var name = definition;
        if (!fromName)
        {
            if (!string.IsNullOrEmpty(ns) && definition.StartsWith(ns + ".", StringComparison.Ordinal))
            {
                name = definition[(ns.Length + 1)..];
            }
            else
            {
                var dot = definition.LastIndexOf('.');
                if (dot >= 0)
                {
                    ns = definition[..dot];
                    name = definition[(dot + 1)..];
                }
            }
        }
        else if (string.IsNullOrEmpty(ns))
        {
            var dot = definition.LastIndexOf('.');
            if (dot >= 0)
            {
                ns = definition[..dot];
                name = definition[(dot + 1)..];
            }
        }

        if (name is "Nullable")
        {
            name = "Nullable`1";
        }

        rewritten = new TypeKey(
            type.Assembly,
            ns,
            name,
            arguments.Select(item => FromPrintedName(type.Assembly, item)).ToImmutableArray());
        return true;
    }

    /// <summary>
    /// 把写在 Name 里的实参（<c>double</c> / <c>System.Int32</c> / <c>int?</c> / <c>Foo&lt;A.B, C.D&gt;</c> / <c>int[]</c>）
    /// 收成 TypeKey。递归拆嵌套泛型并按深度 0 切命名空间点号，避免把泛型实参里的点号误切为外层命名空间，
    /// 同时正确识别可空后缀 <c>T?</c> 与数组后缀 <c>T[]</c>。
    /// </summary>
    internal static TypeKey FromPrintedName(string assembly, string printed)
    {
        printed = printed.Trim();
        if (printed.Length == 0)
        {
            return new TypeKey(assembly, "", "Object");
        }

        // 数组后缀（如 `System.Int32[]`、`int[,]`）：剥掉最外层数组秩再递归元素类型。
        var arrayRank = ManagedArrayType.RankOf(printed);
        if (arrayRank >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(arrayRank);
            var elem = FromPrintedName(assembly, printed[..^suffix.Length]);
            return elem with { Name = elem.Name + suffix };
        }

        if (printed.EndsWith('*') && printed.Length > 1)
        {
            var pointee = FromPrintedName(assembly, printed[..^1]);
            return pointee with { Name = pointee.Name + "*" };
        }

        // 可空后缀（如 `int?`、`System.DateTime?`）：收成 System.Nullable`1<inner>。
        if (printed.EndsWith('?') && printed.Length > 1)
        {
            var inner = FromPrintedName(assembly, printed[..^1]);
            return new TypeKey("mscorlib.dll", "System", "Nullable`1", [inner]);
        }

        // 嵌套构造泛型（如 `System.Collections.Generic.List<A.B, C.D>`）：先按尖括号配平拆分。
        if (TrySplitGeneric(printed, out var genericDef, out var genericArgs))
        {
            var defDot = genericDef.LastIndexOf('.');
            var defNs = defDot >= 0 ? genericDef[..defDot] : "";
            var defName = defDot >= 0 ? genericDef[(defDot + 1)..] : genericDef;
            if (defName == "Nullable" && genericArgs.Length == 1)
            {
                defNs = "System";
                defName = "Nullable`1";
            }
            else if (!defName.Contains('`', StringComparison.Ordinal))
            {
                defName = $"{defName}`{genericArgs.Length}";
            }

            return new TypeKey(
                assembly,
                defNs,
                defName,
                [.. genericArgs.Select(arg => FromPrintedName(assembly, arg))]);
        }

        var ns = "";
        var name = printed;
        var dot = printed.LastIndexOf('.');
        if (dot >= 0)
        {
            ns = printed[..dot];
            name = printed[(dot + 1)..];
        }

        // 仅当命名空间是 System 或写成小写 C# 关键字时才映射为基元/System 类型；
        // 绝不可把 UnityEngine.Object 或全局命名空间下的自定义类 `Object`/`String`/`Single` 篡改成 System.Object！
        if (ns == "System")
        {
            return name switch
            {
                "Void" => new TypeKey(assembly, "System", "Void"),
                "Boolean" => new TypeKey(assembly, "System", "Boolean"),
                "SByte" => new TypeKey(assembly, "System", "SByte"),
                "Byte" => new TypeKey(assembly, "System", "Byte"),
                "Char" => new TypeKey(assembly, "System", "Char"),
                "Int16" => new TypeKey(assembly, "System", "Int16"),
                "UInt16" => new TypeKey(assembly, "System", "UInt16"),
                "Int32" => new TypeKey(assembly, "System", "Int32"),
                "UInt32" => new TypeKey(assembly, "System", "UInt32"),
                "Int64" => new TypeKey(assembly, "System", "Int64"),
                "UInt64" => new TypeKey(assembly, "System", "UInt64"),
                "Single" => new TypeKey(assembly, "System", "Single"),
                "Double" => new TypeKey(assembly, "System", "Double"),
                "Decimal" => new TypeKey(assembly, "System", "Decimal"),
                "String" => new TypeKey(assembly, "System", "String"),
                "Object" => new TypeKey(assembly, "System", "Object"),
                _ => new TypeKey(assembly, ns, name)
            };
        }

        if (ns.Length == 0)
        {
            return name switch
            {
                "void" => new TypeKey(assembly, "System", "Void"),
                "bool" => new TypeKey(assembly, "System", "Boolean"),
                "sbyte" => new TypeKey(assembly, "System", "SByte"),
                "byte" => new TypeKey(assembly, "System", "Byte"),
                "char" => new TypeKey(assembly, "System", "Char"),
                "short" => new TypeKey(assembly, "System", "Int16"),
                "ushort" => new TypeKey(assembly, "System", "UInt16"),
                "int" => new TypeKey(assembly, "System", "Int32"),
                "uint" => new TypeKey(assembly, "System", "UInt32"),
                "long" => new TypeKey(assembly, "System", "Int64"),
                "ulong" => new TypeKey(assembly, "System", "UInt64"),
                "float" => new TypeKey(assembly, "System", "Single"),
                "double" => new TypeKey(assembly, "System", "Double"),
                "decimal" => new TypeKey(assembly, "System", "Decimal"),
                "string" => new TypeKey(assembly, "System", "String"),
                "object" => new TypeKey(assembly, "System", "Object"),
                _ => new TypeKey(assembly, ns, name)
            };
        }

        return new TypeKey(assembly, ns, name);
    }

    /// <summary>
    /// script.json / 合成泛型方法记录把方法类型实参写在 <see cref="MethodKey.Name"/> 末尾
    /// （如 <c>GetStorageDataType&lt;Color&gt;</c>），没有填 <see cref="MethodKey.GenericArguments"/>。
    /// 按与 <see cref="TryRewriteGenericName"/> 相同的配平解析拆出各类型实参。
    /// </summary>
    internal static ImmutableArray<TypeKey> ParsePrintedMethodArguments(string methodName, string assembly) =>
        ParsePrintedMethodArguments(methodName, assembly, out _);

    internal static ImmutableArray<TypeKey> ParsePrintedMethodArguments(string methodName, string assembly,
        out string definition)
    {
        definition = methodName;
        if (!methodName.EndsWith('>')) return [];
        // 显式接口实现名（如 `System.Collections.Generic.ICollection<KeyValuePair<TKey, TValue>>.CopyTo`）
        // 在接口前缀里自带 `<...>`，绝不可把接口的类型实参当成方法自己的泛型实参（CS0308）。
        // 只解析末尾方法名段里的 `<...>`（最后一段 `.` 之后）。
        var tail = methodName;
        var depth = 0;
        var lastTopDot = -1;
        for (var i = 0; i < methodName.Length; i++)
        {
            switch (methodName[i])
            {
                case '<': depth++; break;
                case '>': depth--; break;
                case '.' when depth == 0: lastTopDot = i; break;
            }
        }

        if (lastTopDot >= 0 && lastTopDot + 1 < methodName.Length)
        {
            tail = methodName[(lastTopDot + 1)..];
        }

        if (!TrySplitGeneric(tail, out var name, out var arguments)) return [];
        definition = methodName[..(lastTopDot + 1)] + name;
        return [.. arguments.Select(item => FromPrintedName(assembly, item))];
    }

    private static bool TrySplitGeneric(
        string name,
        out string definition,
        out ImmutableArray<string> arguments)
    {
        definition = "";
        arguments = [];
        if (string.IsNullOrEmpty(name)
            || !PrintedGenericTypeKeys.TrySplitTrailingArguments(name, out var head, out var inner)) return false;
        var parts = PrintedGenericTypeKeys.SplitTopLevel(inner).Select(part => part.Trim()).ToImmutableArray();
        if (parts.IsEmpty || parts.Any(string.IsNullOrEmpty)) return false;
        definition = head;
        arguments = parts;
        return true;
    }

    /// <summary>
    /// 泛型定义本身（<c>Nullable`1</c>、<c>List`1</c>、<c>List`1.Enumerator</c>，没有实参）：渲染出来的 <c>&lt;object&gt;</c> 是占位，不是哪个实例。
    /// 数组看元素。
    /// </summary>
    internal static bool IsOpenDefinition(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => IsOpenDefinition(key),
            TypeConstraint.ManagedValue { Type: var key } => IsOpenDefinition(key),
            TypeConstraint.Enum { Type: var key } => IsOpenDefinition(key),
            _ => false
        };

    private static bool IsOpenDefinition(TypeKey key)
    {
        if (string.IsNullOrEmpty(key.Name) || key.IsConstructed || TryRewriteGenericName(key, out _))
        {
            return false;
        }

        if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
        {
            return IsOpenDefinition(key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] });
        }

        return key.FullName.Split(['.', '+']).Any(segment =>
            segment.IndexOf('`') is var tick and > 0
            && tick + 1 < segment.Length
            && segment[(tick + 1)..].All(char.IsDigit));
    }

    internal static bool IsNullable(TypeKey type)
    {
        if (TryRewriteGenericName(type, out var rewritten))
        {
            type = rewritten;
        }

        var name = type.Definition.Name;
        var full = type.Definition.FullName;
        return name is "Nullable`1" or "Nullable"
            || full is "System.Nullable`1" or "System.Nullable";
    }

    internal static string ManagedName(string name) => name switch
    {
        "System.Void" or "void" => "void",
        "System.Boolean" or "bool" => "bool",
        "System.SByte" or "sbyte" => "sbyte",
        "System.Byte" or "byte" => "byte",
        "System.Char" or "char" => "char",
        "System.Int16" or "short" => "short",
        "System.UInt16" or "ushort" => "ushort",
        "System.Int32" or "int" => "int",
        "System.UInt32" or "uint" => "uint",
        "System.Int64" or "long" => "long",
        "System.UInt64" or "ulong" => "ulong",
        "System.Single" or "float" => "float",
        "System.Double" or "double" => "double",
        "System.String" or "string" => "string",
        "System.Object" or "object" => "object",
        "System.Decimal" or "decimal" => "decimal",
        _ => CSharpNames.TypeName(name)
    };
}

