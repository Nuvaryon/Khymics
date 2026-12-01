using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 按类型导出的方法体发完之后的纯语法收尾：省掉可推断的方法类型实参、省掉不被遮挡的 <c>this.</c>。
///
/// 顺序不能反：类型实参判定把体里的裸名字当局部看（发射端此时对成员一律写 <c>this.x</c> /
/// <c>T.x</c>）；先省 <c>this.</c> 的话，裸名字就可能是字段了。
/// </summary>
internal static class CSharpBodySugar
{
    public static BlockSyntax Apply(
        BlockSyntax body,
        StructuredMethod method,
        IReadOnlyCollection<string> parameters,
        IMethodSignatureLookup? signatures)
    {
        body = CSharpTypeArgumentElision.Elide(body, parameters, ConcreteParameterTypes(method, parameters));

        // 形参与泛型形参的声明都在外壳里。泛型形参会先于成员被简单名查找命中；拿不到
        // metadata 的名字表时，泛型上下文里就不知道会不会撞名，保持原样。
        if (signatures is null
            && (CSharpNames.OpenGenericArity(method.Method.DeclaringType) > 0
                || CSharpNames.OpenGenericArity(method.Method) > 0))
        {
            return body;
        }

        // 与类型同名的成员（`Color Color` 式的属性）收成裸名字后要靠 C# 的 Color Color 规则
        // 才指回成员；体里看不到的类型名也算，一律留 this.。
        return CSharpThisQualifier.OmitRedundant(
            body,
            signatures is null
                ? parameters
                : parameters
                    .Concat(signatures.GenericParameterNames)
                    .Concat(signatures.TypeNames),
            signatures is null
                ? null
                : name => signatures.HasInstanceMember(method.Method.DeclaringType, name) == false);
    }

    internal static Dictionary<string, string?>? ConcreteParameterTypes(
        StructuredMethod method,
        IReadOnlyCollection<string> renderedNames)
    {
        if (method.Parameters.IsDefaultOrEmpty || renderedNames.Count != method.Parameters.Length)
        {
            return null;
        }

        Dictionary<string, string?>? map = null;
        var index = 0;
        foreach (var name in renderedNames)
        {
            var type = method.Parameters[index++].Type;
            if (type is TypeConstraint.Unknown or TypeConstraint.Conflict or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef)
            {
                continue;
            }

            if (type is TypeConstraint.ManagedReference { Type: null }
                || type is TypeConstraint.ManagedReference { Type: { } r } && CSharpCoercion.IsUnboundTypeParameter(r)
                || type is TypeConstraint.ManagedValue { Type: var v } && CSharpCoercion.IsUnboundTypeParameter(v))
            {
                continue;
            }

            var rendered = CSharpTypeRenderer.Render(type).ToString();
            if (rendered is "object" or "nint" or "nuint")
            {
                continue;
            }

            map ??= new Dictionary<string, string?>(StringComparer.Ordinal);
            map[name] = rendered;
        }

        return map;
    }
}
