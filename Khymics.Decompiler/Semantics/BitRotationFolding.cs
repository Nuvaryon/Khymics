using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// <c>ror</c> 是循环右移：源码里是 <c>(x &gt;&gt; n) | (x &lt;&lt; (32 - n))</c> 一类的旋转（哈希 / 加密里的 RotateLeft / RotateRight 小方法内联之后，
/// xxHash、MD4、AesTransform），clang 认成了一条 <c>ror</c>。按指令宽度 w 写回 <c>(x &gt;&gt;&gt; n) | (x &lt;&lt; (w - n))</c>：C# 的移位数按 w 取模，
/// n = 0 时左移 w 位就是不移，两半或起来还是 x，与 <c>ror #0</c> 一样，所以对任何 n 都精确。操作数带内存读或调用、在当前语句里必然求值时
/// 先落进一颗临时局部只求值一次，避免重复求值。宽度不是 32 / 64 的不动。
/// </summary>
internal static class BitRotationFolding
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var nextLocalId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var hoisted = new List<SemanticStatement>();
                var next = RewriteStatement(statement, hoisted, ref nextLocalId);
                if (hoisted.Count > 0 || !ReferenceEquals(next, statement))
                {
                    statements.AddRange(hoisted);
                    statements.Add(next);
                    changed = true;
                }
                else
                {
                    statements.Add(statement);
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement RewriteStatement(
        SemanticStatement statement,
        List<SemanticStatement> hoisted,
        ref int nextLocalId)
    {
        var id = nextLocalId;
        SemanticExpression Rewrite(SemanticExpression node, bool unconditional)
        {
            var updated = RewriteChildren(node, unconditional);
            return RotateRight(updated, unconditional, hoisted, ref id)
                ?? ZeroIntoDefaultLane(updated)
                ?? updated;
        }

        SemanticExpression RewriteChildren(SemanticExpression node, bool unconditional) => node switch
        {
            SemanticExpression.Binary binary => RebuildBinary(binary, unconditional),
            SemanticExpression.Unary unary =>
                Rewrite(unary.Operand, unconditional) is var op && ReferenceEquals(op, unary.Operand)
                    ? unary
                    : unary with { Operand = op },
            SemanticExpression.RuntimeIntrinsic intrinsic => RebuildIntrinsic(intrinsic, unconditional),
            SemanticExpression.Call call => RebuildCall(call, unconditional),
            SemanticExpression.NewObject created => RebuildNewObject(created, unconditional),
            SemanticExpression.Field field =>
                field.Receiver is { } recv && Rewrite(recv, unconditional) is var nextRecv && !ReferenceEquals(nextRecv, recv)
                    ? field with { Receiver = nextRecv }
                    : field,
            SemanticExpression.ArrayElement element => RebuildArrayElement(element, unconditional),
            SemanticExpression.NewArray array => RebuildNewArray(array, unconditional),
            SemanticExpression.Await awaited =>
                Rewrite(awaited.Expression, unconditional) is var expr && ReferenceEquals(expr, awaited.Expression)
                    ? awaited
                    : awaited with { Expression = expr },
            _ => node
        };

        SemanticExpression RebuildBinary(SemanticExpression.Binary binary, bool unconditional)
        {
            var left = Rewrite(binary.Left, unconditional);
            var rightUnconditional = unconditional && binary.Operator is not ("&&" or "||");
            var right = Rewrite(binary.Right, rightUnconditional);
            return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                ? binary
                : binary with { Left = left, Right = right };
        }

        SemanticExpression RebuildIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic, bool unconditional)
        {
            if (intrinsic.Arguments.IsDefaultOrEmpty)
            {
                return intrinsic;
            }

            var isSelect = intrinsic.Name is "cselect" or "ssa.select";
            var changed = false;
            var builder = intrinsic.Arguments.ToBuilder();
            for (var i = 0; i < builder.Count; i++)
            {
                var argUnconditional = unconditional && (!isSelect || i == 0);
                var next = Rewrite(builder[i], argUnconditional);
                if (!ReferenceEquals(next, builder[i]))
                {
                    builder[i] = next;
                    changed = true;
                }
            }

            return changed ? intrinsic with { Arguments = builder.ToImmutable() } : intrinsic;
        }

        SemanticExpression RebuildCall(SemanticExpression.Call call, bool unconditional)
        {
            var receiver = call.Receiver is { } recv ? Rewrite(recv, unconditional) : null;
            var args = call.Arguments;
            var argsChanged = false;
            if (!args.IsDefaultOrEmpty)
            {
                var builder = args.ToBuilder();
                for (var i = 0; i < builder.Count; i++)
                {
                    var next = Rewrite(builder[i], unconditional);
                    if (!ReferenceEquals(next, builder[i]))
                    {
                        builder[i] = next;
                        argsChanged = true;
                    }
                }

                if (argsChanged)
                {
                    args = builder.ToImmutable();
                }
            }

            return ReferenceEquals(receiver, call.Receiver) && !argsChanged
                ? call
                : call with { Receiver = receiver, Arguments = args };
        }

        SemanticExpression RebuildNewObject(SemanticExpression.NewObject created, bool unconditional)
        {
            if (created.Arguments.IsDefaultOrEmpty)
            {
                return created;
            }

            var changed = false;
            var builder = created.Arguments.ToBuilder();
            for (var i = 0; i < builder.Count; i++)
            {
                var next = Rewrite(builder[i], unconditional);
                if (!ReferenceEquals(next, builder[i]))
                {
                    builder[i] = next;
                    changed = true;
                }
            }

            return changed ? created with { Arguments = builder.ToImmutable() } : created;
        }

        SemanticExpression RebuildArrayElement(SemanticExpression.ArrayElement element, bool unconditional)
        {
            var arr = Rewrite(element.Array, unconditional);
            var idx = Rewrite(element.Index, unconditional);
            var second = element.Second is { } s ? Rewrite(s, unconditional) : null;
            return ReferenceEquals(arr, element.Array) && ReferenceEquals(idx, element.Index) && ReferenceEquals(second, element.Second)
                ? element
                : element with { Array = arr, Index = idx, Second = second };
        }

        SemanticExpression RebuildNewArray(SemanticExpression.NewArray array, bool unconditional)
        {
            var len = Rewrite(array.Length, unconditional);
            var extraLengths = array.ExtraLengths;
            var extraChanged = false;
            if (!extraLengths.IsDefaultOrEmpty)
            {
                var builder = extraLengths.ToBuilder();
                for (var i = 0; i < builder.Count; i++)
                {
                    var next = Rewrite(builder[i], unconditional);
                    if (!ReferenceEquals(next, builder[i]))
                    {
                        builder[i] = next;
                        extraChanged = true;
                    }
                }

                if (extraChanged)
                {
                    extraLengths = builder.ToImmutable();
                }
            }

            var elements = array.Elements;
            var elementsChanged = false;
            if (!elements.IsDefaultOrEmpty)
            {
                var builder = elements.ToBuilder();
                for (var i = 0; i < builder.Count; i++)
                {
                    var next = Rewrite(builder[i], unconditional);
                    if (!ReferenceEquals(next, builder[i]))
                    {
                        builder[i] = next;
                        elementsChanged = true;
                    }
                }

                if (elementsChanged)
                {
                    elements = builder.ToImmutable();
                }
            }

            return ReferenceEquals(len, array.Length) && !extraChanged && !elementsChanged
                ? array
                : array with { Length = len, ExtraLengths = extraLengths, Elements = elements };
        }

        SemanticStatement result = statement switch
        {
            SemanticStatement.Assign assign =>
                (Rewrite(assign.Target, true), Rewrite(assign.Value, true)) is var (t, v)
                && ReferenceEquals(t, assign.Target) && ReferenceEquals(v, assign.Value)
                    ? assign
                    : assign with { Target = t, Value = v },
            SemanticStatement.Expression expr =>
                Rewrite(expr.Value, true) is var v && ReferenceEquals(v, expr.Value)
                    ? expr
                    : expr with { Value = v },
            SemanticStatement.Return { Value: { } val } ret =>
                Rewrite(val, true) is var v && ReferenceEquals(v, val)
                    ? ret
                    : ret with { Value = v },
            SemanticStatement.Throw thrown =>
                Rewrite(thrown.Value, true) is var v && ReferenceEquals(v, thrown.Value)
                    ? thrown
                    : thrown with { Value = v },
            SemanticStatement.ConditionalBranch branch =>
                Rewrite(branch.Condition, true) is var c && ReferenceEquals(c, branch.Condition)
                    ? branch
                    : branch with { Condition = c },
            SemanticStatement.StoreIntrinsic store => RewriteStore(store),
            _ => statement
        };
        nextLocalId = id;
        return result;

        SemanticStatement RewriteStore(SemanticStatement.StoreIntrinsic store)
        {
            if (store.Arguments.IsDefaultOrEmpty)
            {
                return store;
            }

            var changed = false;
            var builder = store.Arguments.ToBuilder();
            for (var i = 0; i < builder.Count; i++)
            {
                var next = Rewrite(builder[i], true);
                if (!ReferenceEquals(next, builder[i]))
                {
                    builder[i] = next;
                    changed = true;
                }
            }

            return changed ? store with { Arguments = builder.ToImmutable() } : store;
        }
    }

    /// <summary>
    /// 往全零的值（<c>default(T)</c>）的一格寄存器 lane 里写 0：值不变，还是那个 default（<c>Span&lt;jvalue&gt;</c> 的 (指针, 长度) 两格都是 0 的那一路：
    /// AndroidJavaObject._Call 在实参为空时 <c>insert.register_lane(insert.register_lane(default(Span&lt;jvalue&gt;), 0, 0), 1, 0)</c>）。
    /// </summary>
    private static SemanticExpression? ZeroIntoDefaultLane(SemanticExpression node) =>
        node is SemanticExpression.RuntimeIntrinsic { Name: "insert.register_lane", Arguments: [var aggregate, _, var value] }
        && aggregate is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
        && SemanticConstants.TryInt64(value, out var zero)
        && zero == 0
            ? aggregate
            : null;

    private static SemanticExpression? RotateRight(
        SemanticExpression node,
        bool unconditional,
        List<SemanticStatement> hoisted,
        ref int nextLocalId)
    {
        if (node is not SemanticExpression.RuntimeIntrinsic { Name: "arm64.ror", Arguments: [var value, var amount], Type: TypeConstraint.Integer { Width: 32 or 64 } type } rotate)
        {
            return null;
        }

        var valuePure = AsyncStateMachineGraph.IsSideEffectFree(value);
        var amountPure = AsyncStateMachineGraph.IsSideEffectFree(amount);
        if ((!valuePure || !amountPure)
            && (!unconditional || HasCallOrAllocation(value) || HasCallOrAllocation(amount)))
        {
            return null;
        }

        var evidence = rotate.Evidence;
        if (!valuePure)
        {
            var temp = new SemanticExpression.Local(nextLocalId++, null, value.Type is TypeConstraint.Unknown ? type : value.Type, evidence);
            hoisted.Add(new SemanticStatement.Assign(temp, value, evidence));
            value = temp;
        }

        var countType = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        if (!amountPure)
        {
            var temp = new SemanticExpression.Local(nextLocalId++, null, amount.Type is TypeConstraint.Unknown ? countType : amount.Type, evidence);
            hoisted.Add(new SemanticStatement.Assign(temp, amount, evidence));
            amount = temp;
        }

        var complement = SemanticConstants.TryInt64(amount, out var constant)
            ? new SemanticExpression.Constant((long)((type.Width - constant % type.Width) % type.Width), countType, evidence)
            : (SemanticExpression)new SemanticExpression.Binary("-", new SemanticExpression.Constant((long)type.Width, countType, evidence), amount, countType, evidence);
        return new SemanticExpression.Binary(
            "|",
            new SemanticExpression.Binary(">>u", value, amount, type, evidence),
            new SemanticExpression.Binary("<<", value, complement, type, evidence),
            type,
            evidence);
    }

    /// <summary>含调用 / 分配 / await / lambda 的操作数不提升，避免改变可见调用次序或破坏不复制调用结果的契约。</summary>
    private static bool HasCallOrAllocation(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node =>
            node is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.None }
                or SemanticExpression.NewObject { Type: not TypeConstraint.ManagedValue }
                or SemanticExpression.NewArray
                or SemanticExpression.Await
                or SemanticExpression.Lambda
                or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] });
}
