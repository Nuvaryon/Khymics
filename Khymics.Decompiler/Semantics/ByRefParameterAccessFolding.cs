using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ByRefParameterAccessFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 方法自己的 <c>ref</c> / <c>out</c> 形参在寄存器里是一枚指针：<c>out T[] hits</c> 里的 <c>hits = …</c> 编出来是
/// <c>str x0, [x1]</c>，读是 <c>ldr x0, [x1]</c>。形参在 C# 视角下就是被引用的那个变量，整宽、零偏移的读写
/// 就是对它本身的读写：<c>store.unknown(v, hits)</c> → <c>hits = v</c>、<c>load.unknown(hits)</c> → <c>hits</c>。
///
/// 只收被引用类型是引用（类、数组，8 字节）或基元（宽度与读写宽度一致）的；被引用的是结构体时零偏移的窄读写是
/// 它的第一个字段，交给字段折叠。判据来自签名里的 byref 标记（降层时记在形参的证据里）与读写宽度。
/// </summary>
public static class ByRefParameterAccessFolding
{
    internal const string Rule = "param.byref";

    public static EvidenceSet Tag(EvidenceSet evidence, ByRefDirection direction) =>
        evidence.Union(new EvidenceSet(
        [
            new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, Rule, direction.ToString())
        ]));

    internal static bool IsByRef(SemanticExpression.Parameter parameter) =>
        parameter.Type is TypeConstraint.ManagedByRef
        || (!parameter.Evidence.Items.IsDefaultOrEmpty
            && parameter.Evidence.Items.Any(item => item.RuleId == Rule));

    /// <summary>统一判定表达式是否具有托管按引用（ref/out/in 形参或 ref 局部）语义。</summary>
    internal static bool IsByRefExpression(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedByRef
        || expression is SemanticExpression.Parameter parameter && IsByRef(parameter);

    public static ByRefParameterAccessFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var widths = new Dictionary<int, int>();
        foreach (var parameter in method.Parameters)
        {
            if (IsByRef(parameter) && ReferencedWidth(parameter.Type, lookup, method.Method.DeclaringType) is { } width)
            {
                widths[parameter.Index] = width;
            }
        }

        var context = method.Method.DeclaringType;
        var hasTypedByRef = widths.Count > 0 || HasTypedByRefExpression(method);
        if (!hasTypedByRef)
        {
            return new ByRefParameterAccessFoldingResult(method, 0);
        }

        // 形参指针先抄进 callee-saved 寄存器再用：每次定义都是 L = p 的局部就是 p 的别名。
        var aliases = widths.Count > 0 ? Aliases(method, widths) : new Dictionary<int, SemanticExpression.Parameter>();

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = statement;
                if (statement is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown",
                        Arguments: [var value, var address, .. var rest]
                    } store
                    && ZeroOffset(rest))
                {
                    if (Resolve(address, aliases) is { } target
                        && widths.TryGetValue(target.Index, out var width)
                        && (store.AccessWidth == 0 || store.AccessWidth == width))
                    {
                        next = new SemanticStatement.Assign(target, value, store.Evidence);
                        folded++;
                    }
                    else if (address is SemanticExpression.Parameter wholeParam
                        && IsByRef(wholeParam)
                        && wholeParam.Type is TypeConstraint.ManagedByRef { Type: { } wholeType }
                        && value.Type is TypeConstraint.ManagedValue { Type: { } valType }
                        && TypeKey.SameDefinition(wholeType, valType))
                    {
                        next = new SemanticStatement.Assign(wholeParam, value, store.Evidence);
                        folded++;
                    }
                    else if (TryDereferenceTypedByRef(address, store.AccessWidth, lookup, context, store.Evidence) is { } derefTarget)
                    {
                        next = new SemanticStatement.Assign(derefTarget, value, store.Evidence);
                        folded++;
                    }
                }

                var count = 0;
                next = SemanticExpressionRewrite.Statement(next, expression => Load(expression, widths, aliases, lookup, context, ref count));
                folded += count;
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return folded == 0
            ? new ByRefParameterAccessFoldingResult(method, 0)
            : new ByRefParameterAccessFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static bool HasTypedByRefExpression(SemanticMethod method) =>
        method.Blocks.SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(expr => expr.Type is TypeConstraint.ManagedByRef { Type: not null });

    /// <summary>
    /// 对按引用返回的属性/调用结果或带 <c>ManagedByRef(T)</c> 类型的表达式作整宽零偏移解引用
    /// （如 Unity 6 URP 的 <c>load.unknown(cameraData.get_camera():ManagedByRef)</c> → <c>cameraData.camera</c>）。
    /// 只对引用类型、数组和基元解引用；结构体保留给字段访问折叠。
    /// </summary>
    private static SemanticExpression? TryDereferenceTypedByRef(
        SemanticExpression address,
        int accessWidth,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (address.Type is not TypeConstraint.ManagedByRef { Type: { } referent }
            || address is not (SemanticExpression.Call or SemanticExpression.Local or SemanticExpression.Field or SemanticExpression.Parameter)
            || KeyWidth(referent, lookup, context) is not { } width
            || accessWidth != 0 && accessWidth != width)
        {
            return null;
        }

        var derefType = DereferencedType(referent, lookup, context, evidence);
        return address with { Type = derefType };
    }

    internal static TypeConstraint? TryPrimitiveView(TypeKey key, EvidenceSet evidence)
    {
        if (key.Namespace != "System")
        {
            return null;
        }

        return key.Name switch
        {
            "Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
            "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
            "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
            "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
            "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
            "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
            "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
            "IntPtr" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            "UIntPtr" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
            "Single" => new TypeConstraint.Float(32, evidence),
            "Double" => new TypeConstraint.Float(64, evidence),
            _ => null
        };
    }

    private static TypeConstraint DereferencedType(
        TypeKey key,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (TryPrimitiveView(key, evidence) is { } primitive)
        {
            return primitive;
        }

        return lookup?.IsValueType(key, context) == true
            ? new TypeConstraint.ManagedValue(key, evidence)
            : new TypeConstraint.ManagedReference(key, evidence);
    }

    /// <summary>形参本身，或只被 <c>L = p</c> 定义过的局部（换成那个形参）。</summary>
    private static SemanticExpression.Parameter? Resolve(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression.Parameter> aliases) =>
        address switch
        {
            SemanticExpression.Parameter parameter when IsByRef(parameter) => parameter,
            SemanticExpression.Local local when aliases.TryGetValue(local.Id, out var parameter) => parameter,
            _ => null
        };

    private static Dictionary<int, SemanticExpression.Parameter> Aliases(
        SemanticMethod method,
        IReadOnlyDictionary<int, int> widths)
    {
        var candidates = new Dictionary<int, SemanticExpression.Parameter?>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                continue;
            }

            var source = value is SemanticExpression.Parameter parameter
                && IsByRef(parameter)
                && widths.ContainsKey(parameter.Index)
                    ? parameter
                    : null;
            if (!candidates.TryGetValue(local.Id, out var known))
            {
                candidates[local.Id] = source;
            }
            else if (known is null || source is null || known.Index != source.Index)
            {
                candidates[local.Id] = null;
            }
        }

        return candidates
            .Where(pair => pair.Value is not null)
            .ToDictionary(pair => pair.Key, pair => pair.Value!);
    }

    private static SemanticExpression Load(
        SemanticExpression expression,
        Dictionary<int, int> widths,
        IReadOnlyDictionary<int, SemanticExpression.Parameter> aliases,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        ref int folded)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var address, .. var rest]
            } load
            && ZeroOffset(rest))
        {
            if (Resolve(address, aliases) is { } source
                && widths.TryGetValue(source.Index, out var width)
                && (load.AccessWidth == 0 || load.AccessWidth == width))
            {
                folded++;
                return source;
            }

            if (TryDereferenceTypedByRef(address, load.AccessWidth, lookup, context, load.Evidence) is { } deref)
            {
                folded++;
                return deref;
            }
        }

        return expression;
    }

    private static bool ZeroOffset(ImmutableArray<SemanticExpression> rest) =>
        rest.Length == 0
        || rest.Length == 1 && SemanticConstants.TryInt64(rest[0], out var offset) && offset == 0;

    /// <summary>被引用的变量占几个字节：引用 8、基元/枚举按宽度、可计量值类型按未装箱尺寸、引用共享开放泛型 T 按指针 8。</summary>
    private static int? ReferencedWidth(TypeConstraint type, IInstanceFieldLookup? lookup, TypeKey context) =>
        type switch
        {
            TypeConstraint.ManagedReference => 8,
            TypeConstraint.Integer { Width: var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Float { Width: var bits } => bits / 8,
            TypeConstraint.Enum { Underlying: { } underlying } => ReferencedWidth(underlying, lookup, context),
            TypeConstraint.ManagedValue { Type: var key } => KeyWidth(key, lookup, context),
            // 后面的趟会把形参类型换回签名里的 byref（ManagedByRef 键就是被引用的类型）。
            TypeConstraint.ManagedByRef { Type: { } key } => KeyWidth(key, lookup, context),
            _ => null
        };

    private static int? KeyWidth(TypeKey key, IInstanceFieldLookup? lookup, TypeKey context)
    {
        if (ManagedArrayType.IsArray(key))
        {
            return 8;
        }

        if (Primitive(key) is { } bytes)
        {
            return bytes;
        }

        if (lookup?.IsValueType(key, context) == false)
        {
            return 8;
        }

        // 枚举（含外部/自定义枚举，只有单个 value__ 整数字段）：按底层整型宽度匹配；
        // 多字段结构体不得在此按宽折叠，以免零偏移窄读写误吞首个字段或把打包整型硬塞进结构体。
        if (lookup?.ValueTypeInstanceFields(key, context) is [{ Key.Name: "value__", Type: TypeConstraint.Integer { Width: var enumBits } }])
        {
            return Math.Max(1, enumBits / 8);
        }

        // 引用共享的开放泛型形参（非值类型约束的 `out T result`）：底层以 8 字节引用槽传递。
        if (SharedGenericUseFolding.IsTypeParameter(key) && lookup?.IsValueType(key, context) is null)
        {
            return 8;
        }

        return null;
    }

    private static int? Primitive(TypeKey key) =>
        key.Namespace != "System"
            ? null
            : key.Name switch
            {
                "Boolean" or "Byte" or "SByte" => 1,
                "Int16" or "UInt16" or "Char" => 2,
                "Int32" or "UInt32" or "Single" => 4,
                "Int64" or "UInt64" or "Double" or "IntPtr" or "UIntPtr" => 8,
                "String" or "Object" => 8,
                _ => null
            };
}
