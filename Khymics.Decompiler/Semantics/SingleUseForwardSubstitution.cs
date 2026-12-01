using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record ForwardSubstitutionResult(
    SemanticMethod Method,
    int Substituted);

/// <summary>
/// 把「只被用一次的局部」代入它的使用处，让每个 SSA 值一行的流水账变回表达式。
/// 对应 Rosetta <c>ExprPropagator</c> 的前向传播；这里用两条可证的约束换取无需别名分析：
///
/// <list type="number">
/// <item>定义与使用必须**紧邻**——中间没有别的语句，也就无所谓"跨越副作用"；</item>
/// <item>被代入的位置必须是下一条语句在**从左到右求值序里的第一个叶子**——
/// C# 的求值序是自左向右，站在最前面就不会有任何原本在它之后的东西被提到它前面。</item>
/// </list>
///
/// 这两条一起保证代入前后的副作用顺序完全一致，因此不需要判断被代入的表达式纯不纯：
/// 调用、访存都可以安全前移。命名解析必须先于本 pass——名字没落地时，把三行折成
/// <c>load(load(addr(...),376))</c> 只会更难读。
/// </summary>
public static class SingleUseForwardSubstitution
{
    public static ForwardSubstitutionResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var uses = CountLocalUses(method);
        var result = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        var substituted = 0;
        foreach (var block in method.Blocks)
        {
            var withLambdas = RewriteLambdas(block.Statements, ref substituted);
            result.AddBlock(new SemanticBlock(
                block.Id,
                Rewrite(withLambdas, uses, ref substituted),
                block.ExceptionSuccessors));
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return new ForwardSubstitutionResult(result, substituted);
    }

    private static ImmutableArray<SemanticStatement> Rewrite(
        ImmutableArray<SemanticStatement> statements,
        IReadOnlyDictionary<int, int> uses,
        ref int substituted)
    {
        var output = statements.ToList();

        // 折出来的那条语句还要再当一次代入的源：`a = f(); b = g(a); if (b)` 三行是一条链，
        // 只往前推一步就停在 `b = g(f()); if (b)`，而源码里它本来就是 `if (g(f()))`。
        // 代入还会造出新的相邻关系（`a = f(); b = g(); c = a - b` 折掉 b 之后 a 才紧邻），
        // 所以每折一次都要退回去重看前一对。
        for (var index = 0; index + 1 < output.Count; index++)
        {
            if (output[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
                || uses.GetValueOrDefault(local.Id) != 1
                || IsVoidResult(assign.Value)
                || !SemanticSubstitution.TryLeftmost(
                    output[index + 1],
                    local.Id,
                    assign.Value,
                    out var folded))
            {
                continue;
            }

            output[index + 1] = folded;
            output.RemoveAt(index);
            substituted++;
            index -= 2;
            index = Math.Max(index, -1);
        }

        return ForwardRegisterAddresses(output, uses, ref substituted);
    }

    /// <summary>
    /// 只由寄存器算出来的地址（<c>x0 = sp + 12</c>：局部加减常数，不读内存、没有调用）在哪一句求值都是同一个数，
    /// 上面「紧邻、最左」两条为保住副作用次序设的限制对它不适用：只用一次的这种局部，定义和使用之间隔着别的语句照样可以代进去，
    /// 条件只有一条——中间没有语句改写它提到的局部。
    /// clang 把 <c>add x0, sp, #12</c> 排在 <c>str w8, [sp, #12]</c> 前面时，后面按「先写槽、再把槽地址交出去」认形状的趟
    /// （按槽转发、装箱载荷）就对不上：juice-fresh-match3 Counter_.Update 的 <c>(a - b).ToString()</c> 那颗 int 临时量的写被当成同一格上
    /// 枚举装箱的载荷收走，读出来是「未定义局部值」。代进去之后与先写后取地址的那几处同形。
    /// 只在同一块里代（块间的留给按定义看地址的趟）；使用处把这颗局部当存储交出去的（取它的地址、按引用实参）不代。
    /// </summary>
    private static ImmutableArray<SemanticStatement> ForwardRegisterAddresses(
        List<SemanticStatement> output,
        IReadOnlyDictionary<int, int> uses,
        ref int substituted)
    {
        for (var index = 0; index < output.Count; index++)
        {
            if (output[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id, Type: TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.NativePointer },
                    Value: SemanticExpression.Binary { Operator: "+" or "-" } address
                }
                || uses.GetValueOrDefault(id) != 1
                || RegisterAddressBase(address) is not { } basis
                || basis == id)
            {
                continue;
            }

            for (var at = index + 1; at < output.Count; at++)
            {
                var (reads, defines) = SemanticDefUse.Effect(output[at]);
                var mentioned = SemanticExpressionWalk.Roots(output[at]).SelectMany(SemanticExpressionWalk.All).Any(node => node is SemanticExpression.Local local && local.Id == id);
                if (mentioned)
                {
                    // 只读这颗局部的值才代：出现在目标里、或被当成存储交出去（可能定义）的不动。
                    var assignsIt = output[at] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } } && written == id;
                    if (reads.Contains(id) && !defines.Contains(id) && !assignsIt)
                    {
                        output[at] = SemanticExpressionRewrite.Statement(output[at], node => node is SemanticExpression.Local local && local.Id == id ? address : node);
                        output.RemoveAt(index);
                        substituted++;
                        index--;
                    }

                    break;
                }

                if (defines.Contains(basis) || output[at] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var reassigned } } && reassigned == basis)
                {
                    break;
                }
            }
        }

        return [.. output];
    }

    /// <summary><c>局部 ± 常数</c>（或 <c>常数 + 局部</c>）里的那颗局部；别的形状不是这里说的「只由寄存器算出来的地址」。</summary>
    private static int? RegisterAddressBase(SemanticExpression.Binary address) =>
        (address.Left, address.Right) switch
        {
            (SemanticExpression.Local basis, SemanticExpression.Constant { Value: not (null or float or double or string or bool) }) => basis.Id,
            (SemanticExpression.Constant { Value: not (null or float or double or string or bool) }, SemanticExpression.Local basis) when address.Operator == "+" => basis.Id,
            _ => null
        };

    /// <summary>
    /// 闭包折进 lambda 之后，临时局部往往还带着外层方法的编号。按整方法计数会
    /// 把两个 lambda 里各用一次的 <c>clip</c> 当成两次使用，折不进去。每个
    /// lambda 体单独计数、单独代入。
    /// </summary>
    private static ImmutableArray<SemanticStatement> RewriteLambdas(
        ImmutableArray<SemanticStatement> statements,
        ref int substituted)
    {
        if (statements.IsDefaultOrEmpty)
        {
            return statements;
        }

        var builder = statements.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var next = RewriteLambdaStatement(builder[index], ref substituted);
            if (ReferenceEquals(next, builder[index]))
            {
                continue;
            }

            builder[index] = next;
            changed = true;
        }

        return changed ? builder.ToImmutable() : statements;
    }

    private static SemanticStatement RewriteLambdaStatement(
        SemanticStatement statement,
        ref int substituted) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteLambdaExpression(assign.Value, ref substituted)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteLambdaExpression(expression.Value, ref substituted)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = RewriteLambdaExpression(value, ref substituted) },
            _ => statement
        };

    private static SemanticExpression RewriteLambdaExpression(
        SemanticExpression expression,
        ref int substituted)
    {
        if (expression is SemanticExpression.Lambda lambda)
        {
            var uses = new Dictionary<int, int>();
            foreach (var statement in lambda.Body)
            {
                SemanticSubstitution.CountUses(statement, uses);
            }

            var nested = RewriteLambdas(lambda.Body, ref substituted);
            return lambda with { Body = Rewrite(nested, uses, ref substituted) };
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteLambdaExpression(receiver, ref substituted)
                    : null,
                Arguments = RewriteLambdaArguments(call.Arguments, ref substituted)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteLambdaArguments(created.Arguments, ref substituted)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteLambdaArguments(intrinsic.Arguments, ref substituted)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticExpression> RewriteLambdaArguments(
        ImmutableArray<SemanticExpression> arguments,
        ref int substituted)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewriteLambdaExpression(builder[index], ref substituted);
        }

        return builder.ToImmutable();
    }

    private static Dictionary<int, int> CountLocalUses(SemanticMethod method)
    {
        var uses = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            SemanticSubstitution.CountUses(statement, uses);
        }

        return uses;
    }

    /// <summary>
    /// void 方法的「返回值」只是 caller-saved 寄存器的残值。代入成下一句的
    /// receiver 会把两句粘成 <c>Foo().Bar()</c>，而源码里 <c>Foo</c> 根本没有返回值。
    /// </summary>
    private static bool IsVoidResult(SemanticExpression value) =>
        value is SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type.Name: "Void" } }
            or SemanticExpression.Call
            {
                Type: TypeConstraint.ManagedValue { Type.FullName: "System.Void" }
            };
}
