using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record MathFToMathfFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 Unity 方法里残留的 <c>System.MathF</c> 收成 <c>UnityEngine.Mathf</c>。
///
/// <c>Mathf.Sqrt</c> 在 il2cpp 里经常被内联成 <c>fsqrt</c>，语义层先收成
/// <c>MathF.Sqrt</c>（BCL 名字）。游戏源码写的是 <c>Mathf</c>；方法体已经在用
/// <c>UnityEngine.*</c> 时，同名包装就是那一层，不是另一个算法。
/// 只改 Unity <c>Mathf</c> 确实有的那几个（<c>Sign</c> 返回类型不同，不改）。
/// </summary>
public static class MathFToMathfFolding
{
    private static readonly TypeKey MathF = new("mscorlib.dll", "System", "MathF");
    private static readonly TypeKey Mathf =
        new("UnityEngine.CoreModule.dll", "UnityEngine", "Mathf");

    private static readonly HashSet<string> SharedNames = new(StringComparer.Ordinal)
    {
        "Abs",
        "Acos",
        "Asin",
        "Atan",
        "Atan2",
        "Ceil",
        "Cos",
        "Exp",
        "Floor",
        "Log",
        "Log10",
        "Max",
        "Min",
        "Pow",
        "Sin",
        "Sqrt",
        "Tan"
    };

    public static MathFToMathfFoldingResult Apply(SemanticMethod method, IMethodDeclarationLookup? methods = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!UsesUnityEngine(method))
        {
            return new MathFToMathfFoldingResult(method, 0);
        }

        return ApplyCore(method, methods);
    }

    /// <summary>
    /// 写成 Mathf 的哪个方法，本游戏 metadata 里就得有它（实参都是 float）：裁剪过的游戏里没有的方法源码没调过，
    /// 按游戏自己的程序集编也不存在，留着 MathF。查不了 metadata 时照旧。
    /// </summary>
    private static bool Declared(IMethodDeclarationLookup? methods, string name, int arity) =>
        methods is null
        || methods.DeclaresMethod(Mathf, name, true, [.. Enumerable.Repeat<TypeConstraint?>(new TypeConstraint.Float(32, EvidenceSet.Empty), arity)]);

    private static MathFToMathfFoldingResult ApplyCore(SemanticMethod method, IMethodDeclarationLookup? methods)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(statements[index], methods, ref folded);
                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                statements[index] = next;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new MathFToMathfFoldingResult(method, 0)
            : new MathFToMathfFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement Rewrite(SemanticStatement statement, IMethodDeclarationLookup? methods, ref int folded)
    {
        var count = folded;
        var rewritten = SemanticExpressionRewrite.Statement(
            statement,
            expression => RewriteCall(expression, methods, ref count));
        folded = count;
        return rewritten;
    }

    private static SemanticExpression RewriteCall(SemanticExpression rewritten, IMethodDeclarationLookup? methods, ref int folded)
    {

        if (rewritten is SemanticExpression.Call exp2
            && IsLibmExp2(exp2)
            && !exp2.Arguments.IsDefaultOrEmpty
            && Declared(methods, "Pow", 2))
        {
            folded++;
            return new SemanticExpression.Call(
                new MethodKey(Mathf, "Pow"),
                "Pow",
                null,
                [
                    new SemanticExpression.Constant(2f, exp2.Arguments[0].Type, exp2.Evidence),
                    exp2.Arguments[0]
                ],
                CallDispatch.Direct,
                exp2.Type,
                exp2.Evidence);
        }

        if (rewritten is not SemanticExpression.Call mapped
            || !IsMathFWrapper(mapped)
            || !Declared(methods, mapped.Method?.Name ?? mapped.DisplayName, mapped.Arguments.Length))
        {
            return rewritten;
        }

        folded++;
        return mapped with
        {
            Method = mapped.Method is { } key
                ? key with { DeclaringType = Mathf }
                : new MethodKey(Mathf, mapped.DisplayName)
        };
    }

    private static bool IsLibmExp2(SemanticExpression.Call call)
    {
        if (call.DisplayName is not ("Exp2" or "exp2" or "exp2f" or "call.exp2f"))
        {
            return false;
        }

        if (call.Method is not { } method)
        {
            return true;
        }

        var name = method.DeclaringType.Name;
        return name is "MathF" or "Mathf" or "Math";
    }

    private static bool IsMathFWrapper(SemanticExpression.Call call)
    {
        if (call.Method is not { } method
            || !string.Equals(method.DeclaringType.Name, MathF.Name, StringComparison.Ordinal)
            || !string.Equals(method.DeclaringType.Namespace, MathF.Namespace, StringComparison.Ordinal))
        {
            return false;
        }

        var name = method.Name;
        return SharedNames.Contains(name);
    }

    private static bool UsesUnityEngine(SemanticMethod method)
    {
        if (IsUnityEngine(method.Method.DeclaringType))
        {
            return true;
        }

        foreach (var parameter in method.Parameters)
        {
            if (IsUnityEngine(ManagedType(parameter.Type)))
            {
                return true;
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (IsUnityEngine(ManagedType(expression.Type))
                    || expression is SemanticExpression.Call call
                        && IsUnityEngine(call.Method?.DeclaringType)
                    || expression is SemanticExpression.Field field
                        && IsUnityEngine(field.Key.DeclaringType)
                    || expression is SemanticExpression.NewObject created
                        && IsUnityEngine(created.ObjectType))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool IsUnityEngine(TypeKey? type) =>
        type is { Namespace: { } ns }
        && (string.Equals(ns, "UnityEngine", StringComparison.Ordinal)
            || ns.StartsWith("UnityEngine.", StringComparison.Ordinal));

    private static TypeKey? ManagedType(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.ManagedValue { Type: { } key } => key,
        TypeConstraint.Enum { Type: { } key } => key,
        _ => null
    };
}
