using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record VoidCallResultFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 void 调用从「值」里拆出来，并把随后误用 caller-saved 残值当 receiver 的实例调用
/// 收回 <c>this</c>。
///
/// ARM64 上 void 方法仍然破坏 x0，lowering 会给这次调用一个 SSA 定义。前向代入再把它
/// 填进下一句的 receiver，源码里的 <c>Foo(); Bar();</c> 就变成 <c>Foo().Bar()</c>。
/// 下一句若是当前类型上的实例方法，机器码会从 callee-saved 的 this 再装回 x0；那次拷贝
/// 若没留下来，receiver 就是一个从未赋值的局部。
/// </summary>
public static class VoidCallResultFolding
{
    public static VoidCallResultFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var self = ThisParameter(method);
        var assigned = AssignedLocals(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var peeled = new List<SemanticExpression.Call>();
                var next = RewriteStatement(
                    statement,
                    method,
                    self,
                    assigned,
                    peeled,
                    ref folded);
                if (peeled.Count > 0 || !ReferenceEquals(next, statement))
                {
                    changed = true;
                }

                foreach (var call in peeled)
                {
                    statements.Add(new SemanticStatement.Expression(call, call.Evidence));
                }

                statements.Add(next);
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
            ? new VoidCallResultFoldingResult(method, 0)
            : new VoidCallResultFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement RewriteStatement(
        SemanticStatement statement,
        SemanticMethod method,
        SemanticExpression.Parameter? self,
        IReadOnlySet<int> assigned,
        List<SemanticExpression.Call> peeled,
        ref int folded)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local,
                Value: SemanticExpression.Call call
            } assign
            && IsVoid(call.Type))
        {
            folded++;
            var value = RewriteExpression(call, method, self, assigned, peeled, ref folded);
            return new SemanticStatement.Expression(value, assign.Evidence);
        }

        return statement switch
        {
            SemanticStatement.Assign nested => nested with
            {
                Value = RewriteExpression(nested.Value, method, self, assigned, peeled, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteExpression(
                    expression.Value, method, self, assigned, peeled, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = RewriteExpression(value, method, self, assigned, peeled, ref folded)
            },
            _ => statement
        };
    }

    private static SemanticExpression RewriteExpression(
        SemanticExpression expression,
        SemanticMethod method,
        SemanticExpression.Parameter? self,
        IReadOnlySet<int> assigned,
        List<SemanticExpression.Call> peeled,
        ref int folded)
    {
        if (expression is SemanticExpression.Call call)
        {
            var receiver = call.Receiver is { } nested
                ? RewriteExpression(nested, method, self, assigned, peeled, ref folded)
                : null;
            if (receiver is SemanticExpression.Call inner && IsVoid(inner.Type))
            {
                peeled.Add(inner);
                folded++;
                receiver = ReplacementReceiver(call, inner.Receiver, method, self);
            }
            else if (receiver is SemanticExpression.Local local
                && !assigned.Contains(local.Id)
                && IsCurrentInstanceCall(call, method)
                && self is not null)
            {
                folded++;
                receiver = self;
            }

            var arguments = RewriteArguments(
                call.Arguments, method, self, assigned, peeled, ref folded);
            if (!ReferenceEquals(receiver, call.Receiver)
                || !ReferenceEquals(arguments, call.Arguments))
            {
                return call with { Receiver = receiver, Arguments = arguments };
            }
        }

        return expression;
    }

    private static ImmutableArray<SemanticExpression> RewriteArguments(
        ImmutableArray<SemanticExpression> arguments,
        SemanticMethod method,
        SemanticExpression.Parameter? self,
        IReadOnlySet<int> assigned,
        List<SemanticExpression.Call> peeled,
        ref int folded)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var next = RewriteExpression(
                builder[index], method, self, assigned, peeled, ref folded);
            if (ReferenceEquals(next, builder[index]))
            {
                continue;
            }

            builder[index] = next;
            changed = true;
        }

        return changed ? builder.ToImmutable() : arguments;
    }

    private static SemanticExpression? ReplacementReceiver(
        SemanticExpression.Call outer,
        SemanticExpression? innerReceiver,
        SemanticMethod method,
        SemanticExpression.Parameter? self) =>
        IsCurrentInstanceCall(outer, method) && self is not null
            ? self
            : innerReceiver;

    private static bool IsCurrentInstanceCall(SemanticExpression.Call call, SemanticMethod method) =>
        call.Method is { } key
        && SameDeclaringType(key.DeclaringType, method.Method.DeclaringType);

    private static SemanticExpression.Parameter? ThisParameter(SemanticMethod method)
    {
        if (method.IsStatic)
        {
            return null;
        }

        return method.Parameters.FirstOrDefault(parameter => parameter.Index == -1)
            ?? new SemanticExpression.Parameter(
                -1,
                "this",
                new TypeConstraint.ManagedReference(method.Method.DeclaringType, EvidenceSet.Empty),
                EvidenceSet.Empty);
    }

    private static HashSet<int> AssignedLocals(SemanticMethod method)
    {
        var assigned = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                })
            {
                assigned.Add(local.Id);
            }
        }

        return assigned;
    }

    private static bool SameDeclaringType(TypeKey left, TypeKey right) =>
        CompilerGeneratedNames.SameTypeName(left.FullName, right.FullName)
        || CompilerGeneratedNames.Same(left.Name, right.Name);

    internal static bool IsVoid(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type.Name: "Void" };
}
