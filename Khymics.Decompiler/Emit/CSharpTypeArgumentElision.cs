using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 泛型方法的类型实参能被 C# 推断出来时不写：源码里是 <c>.SetEase(Ease.Linear)</c>，发射端一律写
/// <c>SetEase&lt;TweenerCore&lt;Vector3, Vector3, VectorOptions&gt;&gt;(…)</c>。
///
/// 只做能证明结果不变的保守子集：
/// <list type="bullet">
/// <item>静态调用（扩展方法目前也发成静态形式）；候选集合里所有同名方法 arity 相同，每一位实参
/// 对应的形参要么不含方法类型形参，要么就是某个类型形参本身，且这种对应在所有重载里一致，
/// 靠默认值补上的形参不含类型形参（由 <see cref="IMethodSignatureLookup"/> 判）；</item>
/// <item>每个类型形参至少出现在一位实参上，那些实参的静态类型能从语法上确定，并且逐字等于显式
/// 类型实参：显式转换、<c>new</c>、显式声明类型的局部、宿主类型里同名方法返回类型全一致的静态调用。lambda、方法组、
/// <c>null</c>、字面量、<c>var</c> 局部、形参与字段一律不认。</item>
/// </list>
/// 这样每个候选推断出的类型实参都恰好是显式写的那一组，候选集合与代入后的签名都和原来一样，
/// 重载决议的结果也就一样。
///
/// 发射调用时只在语法节点上挂注解（签名信息此时才有），整块方法体发完之后再统一判定——
/// 局部的声明类型那时才都在树上。
/// </summary>
internal static class CSharpTypeArgumentElision
{
    private const string ReturnsKind = "il2cpp.call-returns";
    private const string InferKind = "il2cpp.call-infer";

    // 诊断（默认关）：IL2CPP_TRACE_TYPEARGS=1 时把每个泛型静态调用的判定写到 stderr。
    private static readonly bool Trace =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEARGS") == "1";

    /// <summary>给发射出来的调用挂上它的静态返回类型与（静态泛型调用的）推断形态。</summary>
    public static InvocationExpressionSyntax Annotate(
        InvocationExpressionSyntax invocation,
        SemanticExpression.Call call,
        IMethodSignatureLookup? signatures)
    {
        // 只看静态调用：实例调用绑到哪个方法还取决于接收者的静态类型，这里不知道。
        if (signatures is null
            || call.Receiver is not null
            || call.Method is not { } method
            || invocation.Expression is not MemberAccessExpressionSyntax { Name: { } name })
        {
            return invocation;
        }

        var member = name.Identifier.ValueText;
        var argumentCount = invocation.ArgumentList.Arguments.Count;
        var annotations = new List<SyntaxAnnotation>();
        if (signatures.TryGetReturnType(method, call.Arguments.Length, out var returnType))
        {
            annotations.Add(new SyntaxAnnotation(ReturnsKind, $"{member}\n{returnType}"));
        }

        if (name is GenericNameSyntax generic
            && generic.TypeArgumentList.Arguments.Count == method.Arguments.Length)
        {
            var shaped = signatures.TryGetInferenceSlots(
                    method,
                    call.Arguments.Length,
                    argumentCount,
                    out var slots)
                && slots.Length == argumentCount;
            if (shaped)
            {
                annotations.Add(new SyntaxAnnotation(InferKind, Encode(member, slots)));
            }

            if (Trace)
            {
                Console.Error.WriteLine(
                    $"[typeargs] {method} args={argumentCount} shape={(shaped ? Encode(member, slots).Replace('\n', ' ') : "none")}");
            }
        }

        return annotations.Count == 0
            ? invocation
            : invocation.WithAdditionalAnnotations(annotations);
    }

    /// <summary>
    /// 整块判定：能省的类型实参去掉。<paramref name="outerNames"/> 是体外声明、体内可见的名字
    /// （方法形参）；<paramref name="outerTypes"/> 可选提供已确定具体静态类型的外层形参（如值特化方法中的 <c>Color value</c>），
    /// 未提供的外层名按未知处理。
    /// </summary>
    public static TNode Elide<TNode>(
        TNode root,
        IEnumerable<string>? outerNames = null,
        IReadOnlyDictionary<string, string?>? outerTypes = null)
        where TNode : SyntaxNode
    {
        ArgumentNullException.ThrowIfNull(root);
        var candidates = root.GetAnnotatedNodes(InferKind)
            .OfType<InvocationExpressionSyntax>()
            .ToList();
        if (candidates.Count == 0)
        {
            return root;
        }

        var locals = LocalTypes(root, outerNames, outerTypes);
        var elided = new List<GenericNameSyntax>();
        foreach (var invocation in candidates)
        {
            if (Elidable(invocation, locals) is { } generic)
            {
                elided.Add(generic);
            }
            else if (Trace)
            {
                Console.Error.WriteLine($"[typeargs] kept {invocation.Expression}");
            }
        }

        return elided.Count == 0
            ? root
            : root.ReplaceNodes(
                elided,
                (original, _) => SyntaxFactory.IdentifierName(original.Identifier)
                    .WithTriviaFrom(original));
    }

    private static GenericNameSyntax? Elidable(
        InvocationExpressionSyntax invocation,
        Dictionary<string, string?> locals)
    {
        if (invocation.Expression is not MemberAccessExpressionSyntax
            {
                Name: GenericNameSyntax generic
            }
            || invocation.GetAnnotations(InferKind).FirstOrDefault()?.Data is not { } data
            || !TryDecode(data, out var member, out var slots)
            || generic.Identifier.ValueText != member
            || slots.Length != invocation.ArgumentList.Arguments.Count)
        {
            return null;
        }

        var typeArguments = generic.TypeArgumentList.Arguments;
        var covered = new bool[typeArguments.Count];
        for (var position = 0; position < slots.Length; position++)
        {
            var slot = slots[position];
            var argument = invocation.ArgumentList.Arguments[position];
            if (slot.IsClosed)
            {
                continue;
            }

            if (slot.TypeParameter >= typeArguments.Count
                || argument.NameColon is not null
                || slot.ByRef != !argument.RefKindKeyword.IsKind(SyntaxKind.None)
                || argument.RefKindKeyword.IsKind(SyntaxKind.InKeyword)
                || StaticType(argument.Expression, locals) is not { } type
                || Normalize(type) != Normalize(typeArguments[slot.TypeParameter].ToString()))
            {
                return null;
            }

            covered[slot.TypeParameter] = true;
        }

        return covered.All(item => item) ? generic : null;
    }

    /// <summary>
    /// 表达式在 C# 里的静态类型（只认语法上就能确定的几种）；确定不了给 null。
    /// </summary>
    private static string? StaticType(ExpressionSyntax expression, Dictionary<string, string?> locals)
    {
        switch (expression)
        {
            case ParenthesizedExpressionSyntax parenthesized:
                return StaticType(parenthesized.Expression, locals);
            case CastExpressionSyntax cast:
                return cast.Type.ToString();
            case ObjectCreationExpressionSyntax creation:
                return creation.Type.ToString();
            case DeclarationExpressionSyntax
            {
                Designation: SingleVariableDesignationSyntax
            } declaration when !declaration.Type.IsVar:
                return declaration.Type.ToString();
            case IdentifierNameSyntax identifier:
                return locals.TryGetValue(identifier.Identifier.ValueText, out var declared)
                    ? declared
                    : null;
            case InvocationExpressionSyntax invocation:
                var member = invocation.Expression switch
                {
                    MemberAccessExpressionSyntax access => access.Name.Identifier.ValueText,
                    _ => null
                };
                foreach (var annotation in invocation.GetAnnotations(ReturnsKind))
                {
                    var text = annotation.Data ?? string.Empty;
                    var split = text.IndexOf('\n');
                    if (split > 0 && member is not null && text[..split] == member)
                    {
                        return text[(split + 1)..];
                    }
                }

                return null;
            default:
                return null;
        }
    }

    /// <summary>
    /// 局部名 → 显式声明的类型文本。同名声明不止一种类型、或有一处是 <c>var</c> / 隐式类型
    /// （lambda 形参、foreach var、递归模式里的变量）、或是方法形参时记 null。
    /// </summary>
    private static Dictionary<string, string?> LocalTypes(
        SyntaxNode root,
        IEnumerable<string>? outerNames,
        IReadOnlyDictionary<string, string?>? outerTypes)
    {
        var types = new Dictionary<string, string?>(StringComparer.Ordinal);
        void RecordText(string name, string? text)
        {
            if (types.TryGetValue(name, out var existing))
            {
                types[name] = existing is not null && text is not null
                    && Normalize(existing) == Normalize(text)
                        ? existing
                        : null;
            }
            else
            {
                types[name] = text;
            }
        }

        void Record(string name, TypeSyntax? type) =>
            RecordText(name, type is null || type.IsVar ? null : type.ToString());

        foreach (var name in outerNames ?? [])
        {
            RecordText(name, outerTypes is not null && outerTypes.TryGetValue(name, out var known) ? known : null);
        }

        foreach (var node in root.DescendantNodesAndSelf())
        {
            switch (node)
            {
                case VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax declaration } variable:
                    Record(variable.Identifier.ValueText, declaration.Type);
                    break;
                case SingleVariableDesignationSyntax designation:
                    Record(
                        designation.Identifier.ValueText,
                        designation.Parent switch
                        {
                            DeclarationExpressionSyntax expression => expression.Type,
                            DeclarationPatternSyntax pattern => pattern.Type,
                            _ => null
                        });
                    break;
                case ForEachStatementSyntax loop:
                    Record(loop.Identifier.ValueText, loop.Type);
                    break;
                case CatchDeclarationSyntax { Identifier.ValueText.Length: > 0 } caught:
                    Record(caught.Identifier.ValueText, caught.Type);
                    break;
                case ParameterSyntax parameter:
                    Record(parameter.Identifier.ValueText, null);
                    break;
                case LocalFunctionStatementSyntax function:
                    Record(function.Identifier.ValueText, null);
                    break;
            }
        }

        return types;
    }

    private static string Normalize(string type) =>
        string.Concat(type.Where(character => !char.IsWhiteSpace(character)))
            .Replace("global::", string.Empty, StringComparison.Ordinal);

    private static string Encode(string member, ImmutableArray<InferenceSlot> slots) =>
        member + "\n" + string.Join(
            ",",
            slots.Select(slot => slot.IsClosed
                ? "-"
                : (slot.ByRef ? "r" : string.Empty) + slot.TypeParameter.ToString(CultureInfo.InvariantCulture)));

    private static bool TryDecode(
        string data,
        out string member,
        out ImmutableArray<InferenceSlot> slots)
    {
        member = string.Empty;
        slots = [];
        var split = data.IndexOf('\n');
        if (split <= 0)
        {
            return false;
        }

        member = data[..split];
        var body = data[(split + 1)..];
        if (body.Length == 0)
        {
            return true;
        }

        var builder = ImmutableArray.CreateBuilder<InferenceSlot>();
        foreach (var part in body.Split(','))
        {
            if (part == "-")
            {
                builder.Add(InferenceSlot.Closed);
                continue;
            }

            var byRef = part.StartsWith('r');
            if (!int.TryParse(
                    byRef ? part[1..] : part,
                    NumberStyles.None,
                    CultureInfo.InvariantCulture,
                    out var parameter))
            {
                return false;
            }

            builder.Add(new InferenceSlot(parameter, byRef));
        }

        slots = builder.ToImmutable();
        return true;
    }
}
