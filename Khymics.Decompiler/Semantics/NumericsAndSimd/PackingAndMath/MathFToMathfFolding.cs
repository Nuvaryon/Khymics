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
    private static readonly TypeKey ModularMathf =
        new("UnityEngine.CoreModule.dll", "UnityEngine", "Mathf");
    private static readonly TypeKey MonolithicMathf =
        new("UnityEngine.dll", "UnityEngine", "Mathf");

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
        if (!TryResolveUnityEngineMathf(method, out var mathfKey))
        {
            return new MathFToMathfFoldingResult(method, 0);
        }

        return ApplyCore(method, methods, mathfKey);
    }

    /// <summary>
    /// 写成 Mathf 的哪个方法，本游戏 metadata 里就得有它（实参都是 float）：裁剪过的游戏里没有的方法源码没调过，
    /// 按游戏自己的程序集编也不存在，留着 MathF。查不了 metadata 时照旧。
    /// </summary>
    private static TypeKey? ResolveDeclaredMathf(IMethodDeclarationLookup? methods, TypeKey preferredMathf, string name, int arity)
    {
        if (methods is null)
        {
            return preferredMathf;
        }

        var floatArgs = Enumerable.Repeat<TypeConstraint?>(new TypeConstraint.Float(32, EvidenceSet.Empty), arity).ToArray();
        if (methods.DeclaresMethod(preferredMathf, name, true, floatArgs))
        {
            return preferredMathf;
        }

        var fallback = preferredMathf.Assembly == MonolithicMathf.Assembly ? ModularMathf : MonolithicMathf;
        return methods.DeclaresMethod(fallback, name, true, floatArgs) ? fallback : null;
    }

    private static MathFToMathfFoldingResult ApplyCore(SemanticMethod method, IMethodDeclarationLookup? methods, TypeKey preferredMathf)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(statements[index], methods, preferredMathf, ref folded);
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

    private static SemanticStatement Rewrite(SemanticStatement statement, IMethodDeclarationLookup? methods, TypeKey preferredMathf, ref int folded)
    {
        var count = folded;
        var rewritten = SemanticExpressionRewrite.Statement(
            statement,
            expression => RewriteCall(expression, methods, preferredMathf, ref count),
            descendIntoLambdas: true);
        folded = count;
        return rewritten;
    }

    private static SemanticExpression RewriteCall(SemanticExpression rewritten, IMethodDeclarationLookup? methods, TypeKey preferredMathf, ref int folded)
    {

        if (rewritten is SemanticExpression.Call exp2
            && IsLibmExp2(exp2)
            && !exp2.Arguments.IsDefaultOrEmpty
            && ResolveDeclaredMathf(methods, preferredMathf, "Pow", 2) is { } powMathf)
        {
            folded++;
            return new SemanticExpression.Call(
                new MethodKey(powMathf, "Pow"),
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
            || ResolveDeclaredMathf(methods, preferredMathf, mapped.Method?.Name ?? mapped.DisplayName, mapped.Arguments.Length) is not { } targetMathf)
        {
            return rewritten;
        }

        folded++;
        return mapped with
        {
            Method = mapped.Method is { } key
                ? key with { DeclaringType = targetMathf }
                : new MethodKey(targetMathf, mapped.DisplayName)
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
            || !string.Equals(method.DeclaringType.Name, "MathF", StringComparison.Ordinal)
            || !string.Equals(method.DeclaringType.Namespace, "System", StringComparison.Ordinal))
        {
            return false;
        }

        var name = method.Name;
        return SharedNames.Contains(name);
    }

    private static bool TryResolveUnityEngineMathf(SemanticMethod method, out TypeKey mathfKey)
    {
        var sawUnityEngine = false;
        var monolithic = false;
        void CheckType(TypeKey? type)
        {
            if (IsUnityEngine(type))
            {
                sawUnityEngine = true;
                if (string.Equals(type!.Value.Assembly, MonolithicMathf.Assembly, StringComparison.Ordinal))
                {
                    monolithic = true;
                }
            }
        }

        CheckType(method.Method.DeclaringType);
        foreach (var parameter in method.Parameters)
        {
            CheckType(ManagedType(parameter.Type));
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                CheckType(ManagedType(expression.Type));
                switch (expression)
                {
                    case SemanticExpression.Call call:
                        CheckType(call.Method?.DeclaringType);
                        break;
                    case SemanticExpression.Field field:
                        CheckType(field.Key.DeclaringType);
                        break;
                    case SemanticExpression.NewObject created:
                        CheckType(created.ObjectType);
                        break;
                }
            }
        }

        mathfKey = monolithic ? MonolithicMathf : ModularMathf;
        return sawUnityEngine;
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
