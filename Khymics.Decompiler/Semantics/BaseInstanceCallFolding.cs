using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record BaseInstanceCallFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「<c>this</c> 上对基类实现的直接调用」标成 <see cref="CallDispatch.Base"/>。
///
/// C# 的 <c>base.M()</c> 在 IL 里是 <c>call</c> 而不是 <c>callvirt</c>，IL2CPP 则是
/// 一条直接 <c>bl</c> 到基类方法。语义层按地址还原之后仍是
/// <see cref="CallDispatch.Direct"/>，发射端会写成 <c>this.M()</c>——当前类型一旦
/// 覆写了 <c>M</c>，这就是递归。vtable 虚调用不走这条，仍然是 <c>this.M()</c>。
///
/// 判据只靠类型事实：接收者是 this，目标声明类型不是当前类型，且当前类型自己声明了
/// 同名实例方法。没有方法表时，退回「当前方法与被调方法同名」——Unity 生命周期里的
/// <c>base.Awake()</c> 就是这个形状。
/// </summary>
public static class BaseInstanceCallFolding
{
    public static BaseInstanceCallFoldingResult Apply(
        SemanticMethod method,
        IVirtualDispatchResolver? resolver)
    {
        ArgumentNullException.ThrowIfNull(method);
        var thisAliases = ThisAliasLocals(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(statements[index], method.Method, thisAliases, resolver, ref folded);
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
            ? new BaseInstanceCallFoldingResult(method, 0)
            : new BaseInstanceCallFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        MethodKey current,
        IReadOnlySet<int> thisAliases,
        IVirtualDispatchResolver? resolver,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => RewriteAssign(assign, current, thisAliases, resolver, ref folded),
            SemanticStatement.Expression expression => RewriteExpressionStatement(expression, current, thisAliases, resolver, ref folded),
            SemanticStatement.Return { Value: { } value } returned =>
                RewriteReturn(returned, value, current, thisAliases, resolver, ref folded),
            SemanticStatement.Throw thrown => RewriteThrow(thrown, current, thisAliases, resolver, ref folded),
            SemanticStatement.ConditionalBranch branch => RewriteBranch(branch, current, thisAliases, resolver, ref folded),
            _ => statement
        };

    private static SemanticStatement RewriteAssign(
        SemanticStatement.Assign assign,
        MethodKey current,
        IReadOnlySet<int> thisAliases,
        IVirtualDispatchResolver? resolver,
        ref int folded)
    {
        var target = Rewrite(assign.Target, current, thisAliases, resolver, ref folded);
        var value = Rewrite(assign.Value, current, thisAliases, resolver, ref folded);
        return ReferenceEquals(target, assign.Target) && ReferenceEquals(value, assign.Value)
            ? assign
            : assign with { Target = target, Value = value };
    }

    private static SemanticStatement RewriteExpressionStatement(
        SemanticStatement.Expression expression,
        MethodKey current,
        IReadOnlySet<int> thisAliases,
        IVirtualDispatchResolver? resolver,
        ref int folded)
    {
        var value = Rewrite(expression.Value, current, thisAliases, resolver, ref folded);
        return ReferenceEquals(value, expression.Value) ? expression : expression with { Value = value };
    }

    private static SemanticStatement RewriteReturn(
        SemanticStatement.Return returned,
        SemanticExpression value,
        MethodKey current,
        IReadOnlySet<int> thisAliases,
        IVirtualDispatchResolver? resolver,
        ref int folded)
    {
        var next = Rewrite(value, current, thisAliases, resolver, ref folded);
        return ReferenceEquals(next, value) ? returned : returned with { Value = next };
    }

    private static SemanticStatement RewriteThrow(
        SemanticStatement.Throw thrown,
        MethodKey current,
        IReadOnlySet<int> thisAliases,
        IVirtualDispatchResolver? resolver,
        ref int folded)
    {
        var next = Rewrite(thrown.Value, current, thisAliases, resolver, ref folded);
        return ReferenceEquals(next, thrown.Value) ? thrown : thrown with { Value = next };
    }

    private static SemanticStatement RewriteBranch(
        SemanticStatement.ConditionalBranch branch,
        MethodKey current,
        IReadOnlySet<int> thisAliases,
        IVirtualDispatchResolver? resolver,
        ref int folded)
    {
        var next = Rewrite(branch.Condition, current, thisAliases, resolver, ref folded);
        return ReferenceEquals(next, branch.Condition) ? branch : branch with { Condition = next };
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        MethodKey current,
        IReadOnlySet<int> thisAliases,
        IVirtualDispatchResolver? resolver,
        ref int folded)
    {
        if (expression is SemanticExpression.Call call
            && TryMarkBase(call, current, thisAliases, resolver) is { } marked)
        {
            folded++;
            return marked with
            {
                Receiver = marked.Receiver is { } receiver
                    ? Rewrite(receiver, current, thisAliases, resolver, ref folded)
                    : null,
                Arguments = Rewrite(marked.Arguments, current, thisAliases, resolver, ref folded)
            };
        }

        switch (expression)
        {
            case SemanticExpression.Call nested:
            {
                var receiver = nested.Receiver is { } r
                    ? Rewrite(r, current, thisAliases, resolver, ref folded)
                    : null;
                var arguments = Rewrite(nested.Arguments, current, thisAliases, resolver, ref folded);
                return ReferenceEquals(receiver, nested.Receiver) && arguments == nested.Arguments
                    ? nested
                    : nested with { Receiver = receiver, Arguments = arguments };
            }
            case SemanticExpression.Field field:
            {
                var receiver = field.Receiver is { } r
                    ? Rewrite(r, current, thisAliases, resolver, ref folded)
                    : null;
                return ReferenceEquals(receiver, field.Receiver) ? field : field with { Receiver = receiver };
            }
            case SemanticExpression.Binary binary:
            {
                var left = Rewrite(binary.Left, current, thisAliases, resolver, ref folded);
                var right = Rewrite(binary.Right, current, thisAliases, resolver, ref folded);
                return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                    ? binary
                    : binary with { Left = left, Right = right };
            }
            case SemanticExpression.Unary unary:
            {
                var operand = Rewrite(unary.Operand, current, thisAliases, resolver, ref folded);
                return ReferenceEquals(operand, unary.Operand) ? unary : unary with { Operand = operand };
            }
            case SemanticExpression.RuntimeIntrinsic intrinsic:
            {
                var arguments = Rewrite(intrinsic.Arguments, current, thisAliases, resolver, ref folded);
                return arguments == intrinsic.Arguments ? intrinsic : intrinsic with { Arguments = arguments };
            }
            case SemanticExpression.NewObject created:
            {
                var arguments = Rewrite(created.Arguments, current, thisAliases, resolver, ref folded);
                return arguments == created.Arguments ? created : created with { Arguments = arguments };
            }
            case SemanticExpression.NewArray array:
            {
                var innerFolded = folded;
                var mapped = array.MapOperands(item => Rewrite(item, current, thisAliases, resolver, ref innerFolded));
                folded = innerFolded;
                return mapped;
            }
            case SemanticExpression.ArrayElement element:
            {
                var array = Rewrite(element.Array, current, thisAliases, resolver, ref folded);
                var index = Rewrite(element.Index, current, thisAliases, resolver, ref folded);
                var second = element.Second is { } trailing
                    ? Rewrite(trailing, current, thisAliases, resolver, ref folded)
                    : null;
                var extra = Rewrite(element.ExtraIndices, current, thisAliases, resolver, ref folded);
                return ReferenceEquals(array, element.Array)
                    && ReferenceEquals(index, element.Index)
                    && ReferenceEquals(second, element.Second)
                    && extra == element.ExtraIndices
                    ? element
                    : element with { Array = array, Index = index, Second = second, ExtraIndices = extra };
            }
            case SemanticExpression.Dereference deref:
            {
                var ptr = Rewrite(deref.Pointer, current, thisAliases, resolver, ref folded);
                return ReferenceEquals(ptr, deref.Pointer) ? deref : deref with { Pointer = ptr };
            }
            case SemanticExpression.AddressOf addressOf:
            {
                var target = Rewrite(addressOf.Target, current, thisAliases, resolver, ref folded);
                return ReferenceEquals(target, addressOf.Target) ? addressOf : addressOf with { Target = target };
            }
            case SemanticExpression.StackAlloc stackAlloc:
            {
                var count = Rewrite(stackAlloc.Count, current, thisAliases, resolver, ref folded);
                return ReferenceEquals(count, stackAlloc.Count) ? stackAlloc : stackAlloc with { Count = count };
            }
            case SemanticExpression.Await awaitExpression:
            {
                var inner = Rewrite(awaitExpression.Expression, current, thisAliases, resolver, ref folded);
                return ReferenceEquals(inner, awaitExpression.Expression)
                    ? awaitExpression
                    : awaitExpression with { Expression = inner };
            }
            case SemanticExpression.Lambda lambda:
                return RewriteLambda(lambda, current, thisAliases, resolver, ref folded);
            default:
                return expression;
        }
    }

    private static SemanticExpression.Lambda RewriteLambda(
        SemanticExpression.Lambda lambda,
        MethodKey current,
        IReadOnlySet<int> thisAliases,
        IVirtualDispatchResolver? resolver,
        ref int folded)
    {
        var changed = false;
        var body = lambda.Body;
        if (!body.IsDefaultOrEmpty)
        {
            var bodyAliases = CollectThisAliasesFromStatements(body, thisAliases);
            var builder = body.ToBuilder();
            for (var i = 0; i < builder.Count; i++)
            {
                var next = Rewrite(builder[i], current, bodyAliases, resolver, ref folded);
                if (!ReferenceEquals(next, builder[i]))
                {
                    builder[i] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                body = builder.ToImmutable();
            }
        }

        var graph = lambda.Graph;
        if (graph is not null)
        {
            var graphAliases = ThisAliasLocals(graph, thisAliases);
            var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
            foreach (var block in graph.Blocks)
            {
                var stmts = block.Statements.ToBuilder();
                var blockChanged = false;
                for (var i = 0; i < stmts.Count; i++)
                {
                    var next = Rewrite(stmts[i], current, graphAliases, resolver, ref folded);
                    if (!ReferenceEquals(next, stmts[i]))
                    {
                        stmts[i] = next;
                        blockChanged = true;
                    }
                }

                if (blockChanged)
                {
                    rewrittenBlocks[block.Id] = block with { Statements = stmts.ToImmutable() };
                }
            }

            if (rewrittenBlocks.Count > 0)
            {
                graph = SemanticReachability.KeepReachable(graph, rewrittenBlocks);
                changed = true;
            }
        }

        return changed ? lambda with { Body = body, Graph = graph } : lambda;
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> arguments,
        MethodKey current,
        IReadOnlySet<int> thisAliases,
        IVirtualDispatchResolver? resolver,
        ref int folded)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            var next = Rewrite(arguments[index], current, thisAliases, resolver, ref folded);
            if (!ReferenceEquals(next, arguments[index]))
            {
                builder ??= arguments.ToBuilder();
                builder[index] = next;
            }
        }

        return builder is null ? arguments : builder.ToImmutable();
    }

    private static SemanticExpression.Call? TryMarkBase(
        SemanticExpression.Call call,
        MethodKey current,
        IReadOnlySet<int> thisAliases,
        IVirtualDispatchResolver? resolver)
    {
        if (call.Dispatch != CallDispatch.Direct
            || call.Method is not { } callee
            || callee.Name is ".ctor" or ".cctor"
            || TypeKey.SameDefinition(callee.DeclaringType, current.DeclaringType)
            || !IsThis(call.Receiver, thisAliases)
            || !(CurrentTypeOverrides(current, callee.Name, resolver)
                || (resolver is not null && resolver.IsVirtualInstanceMethod(callee.DeclaringType, callee.Name))))
        {
            return null;
        }

        return call with { Dispatch = CallDispatch.Base };
    }

    private static bool CurrentTypeOverrides(
        MethodKey current,
        string name,
        IVirtualDispatchResolver? resolver)
    {
        if (resolver is not null && resolver.TypeDeclaresInstanceMethod(current.DeclaringType, name))
        {
            return true;
        }

        // 没有方法表时：正在编译的方法与被调方法同名，就是 Unity 生命周期里
        // 最常见的 `base.Awake()` / `base.OnEnable()`。
        return string.Equals(current.Name, name, StringComparison.Ordinal);
    }

    private static bool IsThis(
        SemanticExpression? expression,
        IReadOnlySet<int> thisAliases) =>
        expression switch
        {
            SemanticExpression.Parameter { Index: -1 } => true,
            SemanticExpression.Local local => thisAliases.Contains(local.Id),
            _ => false
        };

    private static HashSet<int> ThisAliasLocals(SemanticMethod method, IReadOnlySet<int>? inheritedAliases = null) =>
        CollectThisAliasesFromStatements(method.Blocks.SelectMany(block => block.Statements), inheritedAliases);

    /// <summary>
    /// 计算在所有赋值点上值都恒为 <c>this</c>（或其同类别名局部）的局部集合。
    /// 支持跨分支/循环被多次赋值为 <c>this</c> 的局部变量，同时保守排除被取地址或作为 sret 目标写入的局部。
    /// </summary>
    private static HashSet<int> CollectThisAliasesFromStatements(
        IEnumerable<SemanticStatement> statements,
        IReadOnlySet<int>? inheritedAliases)
    {
        var allAssigns = new Dictionary<int, List<SemanticExpression>>();
        var mutatedByAddress = new HashSet<int>();
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                if (!allAssigns.TryGetValue(local.Id, out var rhsList))
                {
                    rhsList = [];
                    allAssigns[local.Id] = rhsList;
                }

                rhsList.Add(assign.Value);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLocal }:
                        mutatedByAddress.Add(addrLocal.Id);
                        break;
                    case SemanticExpression.Unary { Operator: "addr" or "address_of" or "byref", Operand: SemanticExpression.Local unaryLocal }:
                        mutatedByAddress.Add(unaryLocal.Id);
                        break;
                    case SemanticExpression.Call { StructureReturn: SemanticExpression.Local sretLocal }:
                        mutatedByAddress.Add(sretLocal.Id);
                        break;
                    case SemanticExpression.Call { Arguments: var args, ParameterTypes: var paramTypes } when !paramTypes.IsDefaultOrEmpty:
                        for (var i = 0; i < args.Length && i < paramTypes.Length; i++)
                        {
                            if (paramTypes[i] is TypeConstraint.ManagedByRef && args[i] is SemanticExpression.Local byRefLocal)
                            {
                                mutatedByAddress.Add(byRefLocal.Id);
                            }
                        }

                        break;
                }
            }
        }

        // 不动点：从「所有具有直接赋值的候选局部（含外层继承别名）」中移除任何存在非-this / 非-别名赋值的局部。
        var aliases = new HashSet<int>(allAssigns.Keys);
        if (inheritedAliases is not null)
        {
            foreach (var id in inheritedAliases)
            {
                if (!allAssigns.ContainsKey(id))
                {
                    aliases.Add(id);
                }
            }
        }

        aliases.ExceptWith(mutatedByAddress);

        bool changed;
        do
        {
            changed = false;
            foreach (var (id, rhsList) in allAssigns)
            {
                if (!aliases.Contains(id))
                {
                    continue;
                }

                var stillAlias = true;
                foreach (var rhs in rhsList)
                {
                    if (rhs is SemanticExpression.Parameter { Index: -1 })
                    {
                        continue;
                    }

                    if (rhs is SemanticExpression.Local other && aliases.Contains(other.Id))
                    {
                        continue;
                    }

                    stillAlias = false;
                    break;
                }

                if (!stillAlias)
                {
                    aliases.Remove(id);
                    changed = true;
                }
            }
        }
        while (changed);

        return aliases;
    }
}
