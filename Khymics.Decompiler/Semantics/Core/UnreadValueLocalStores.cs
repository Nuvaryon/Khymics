using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 写进一颗再没人读的值局部：<c>stp xzr, x8, [sp, #8]</c>（FinallyHelper 的 m_Exception 和捕获指针落在复用的栈格上，析构摘掉之后这一格没人读了，
/// StaticShadowMap.RefreshStaticRenderers）、结构体局部只剩按位移的写。局部不是指针（值类型，或不超过 32 位的整数），
/// 方法里除了这些写的目的操作数没有别的读：这些写什么也改变不了。写进去的值本身不能有副作用。
/// </summary>
public static class UnreadValueLocalStores
{
    public static SemanticMethod Apply(SemanticMethod method, IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerBits = (abi?.PointerSize ?? TargetAbiDescriptor.For(method.Abi).PointerSize) * 8;
        // 按引用约定，定义是地址运算、或是堆 / 静态存储上的存储表达式的局部是那处存储的地址：经它的写落在那处存储上，不是写这颗局部
        // （advanced-platformer-2d APCharacterController.AddImpulse：两条路各取 `.x` 的地址，一臂收成了 `m_motor.m_velocity`，局部随之定成 Vector2，
        // 经它写回的 x 分量被当成写局部删掉——静默丢了一次更新）。
        var aliases = new HashSet<int>(SemanticMethodWalk.CollectAddressTakenLocals(method));
        var copyEdges = new List<(int Target, int Source)>();
        var allStatements = SemanticMethodWalk.AllStatements(method).ToList();
        foreach (var statement in allStatements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                var peeled = Peel(value);
                if (IsMemoryAlias(peeled))
                {
                    aliases.Add(target.Id);
                }
                else if (peeled is SemanticExpression.Local src)
                {
                    copyEdges.Add((target.Id, src.Id));
                }
            }
        }

        // Transitive closure over copy aliases (e.g. a = ptr.add(b, 8); c = a; store(..., c, ...)).
        var grew = true;
        while (grew)
        {
            grew = false;
            foreach (var (target, source) in copyEdges)
            {
                if (aliases.Contains(source) && aliases.Add(target))
                {
                    grew = true;
                }
            }
        }

        var candidates = new Dictionary<SemanticStatement, int>(ReferenceEqualityComparer.Instance);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && Destination(store) is SemanticExpression.Local local
                && (local.Type is TypeConstraint.ManagedValue
                    || local.Type is TypeConstraint.Integer { Width: var w } && w < pointerBits)
                && !aliases.Contains(local.Id)
                && store.Arguments.All(argument => SemanticSubstitution.CannotThrow(argument)))
            {
                candidates[store] = local.Id;
            }
        }

        if (candidates.Count == 0)
        {
            return method;
        }

        var read = new HashSet<int>();
        foreach (var statement in allStatements)
        {
            var roots = statement switch
            {
                SemanticStatement.StoreIntrinsic store when candidates.ContainsKey(store) =>
                    store.Arguments.Where(argument => !ReferenceEquals(argument, Destination(store))),
                SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } => [value],
                _ => SemanticExpressionWalk.Roots(statement)
            };
            read.UnionWith(roots.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id));
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements.Where(statement => !(candidates.TryGetValue(statement, out var local) && !read.Contains(local))).ToImmutableArray();
            if (kept.Length != block.Statements.Length)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, kept, block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 这个定义式说的是一处内存（局部经它访存时就是那处的地址）：地址运算（<c>ptr.add</c>、带引用 / 指针操作数的加减），
    /// 或根在堆 / 静态存储上的字段、数组元素。值类型局部、形参上一路取字段的不算——那是这颗值自己的存储。
    /// </summary>
    private static SemanticExpression Peel(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4 && expression is SemanticExpression.Unary { Operator: "copy" or "cast" } unary; depth++)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static bool IsMemoryAlias(SemanticExpression value)
    {
        switch (value)
        {
            case SemanticExpression.AddressOf:
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "ptr.sub" or "arm64.sub" }:
                return true;
            case SemanticExpression.Binary { Operator: "+" or "-" } arithmetic
                when arithmetic.Left.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
                    || arithmetic.Right.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer:
                return true;
            case SemanticExpression.ArrayElement:
                return true;
            case SemanticExpression.Field { IsStatic: true }:
                return true;
            case SemanticExpression.Field field:
                var current = field.Receiver;
                while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } inner, Type: TypeConstraint.ManagedValue })
                {
                    current = inner;
                }

                return current is not (SemanticExpression.Local { Type: TypeConstraint.ManagedValue } or SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue });
            default:
                return false;
        }
    }

    /// <summary>写的目的操作数：<c>store.unknown(v, d[, k])</c>、<c>store.compound(v, d[, k])</c>、<c>store.compound(a, b, d[, k])</c>。</summary>
    internal static SemanticExpression? Destination(SemanticStatement.StoreIntrinsic store) =>
        store.Arguments switch
        {
            [_, var destination] => destination,
            [_, var destination, var offset] when SemanticConstants.TryInt64(offset, out _) => destination,
            [_, _, var destination] when store.Name == "store.compound" => destination,
            [_, _, var destination, var offset] when store.Name == "store.compound" && SemanticConstants.TryInt64(offset, out _) => destination,
            _ => null
        };
}

/// <summary>
/// 拷贝点把定义抄了过去：<c>x0 = sp</c> 成了 <c>x0 = 入口 sp - 224</c>（帧根自己的定义式）。这之后按「局部 + 位移」认帧地址的各趟都看不出 x0 就是 sp+0，
/// 把这一格当成没人取过地址：写进去的实参被当死写删掉（ControlManagerGame.TapAction，一条路传的 Ray 整颗没了）。换回帧根局部。
/// </summary>
public static class FrameRootCopies
{
    public static SemanticMethod Restore(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var roots = definitions
            .Where(pair => pair.Value is SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Unknown, Right: SemanticExpression.Constant })
            .Select(pair => (pair.Key, Definition: pair.Value))
            .ToList();
        if (roots.Count == 0)
        {
            return method;
        }

        SemanticExpression.Local? root = null;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { PreferredName: "sp" } local }
                && roots.Exists(candidate => candidate.Key == local.Id))
            {
                root = local;
                break;
            }
        }

        if (root is null || !definitions.TryGetValue(root.Id, out var definition))
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
                    && target.Id != root.Id
                    && value is SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Unknown { Reason: var reason }, Right: var amount }
                    && definition is SemanticExpression.Binary { Left: SemanticExpression.Unknown { Reason: var rootReason }, Right: var rootAmount }
                    && reason == rootReason
                    && SemanticConstants.TryInt64(amount, out var left)
                    && SemanticConstants.TryInt64(rootAmount, out var right)
                    && left == right)
                {
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = assign with { Value = root };
                }
            }

            if (statements is not null)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        var result = rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        return NormalizeAlignedStackOr(result, root);
    }

    /// <summary>
    /// AAPCS64 保证 <c>sp</c> 始终 16 字节对齐，LLVM 常用 <c>orr x1, sp, #8</c>（或对齐帧基址上的 <c>(sp + 16k) | c</c>，
    /// <c>0 &lt; c &lt; 16</c> 且低位不交叠）代替 <c>add</c> 计算字段地址（如 <c>UniTask&lt;T&gt;.result</c> 在 <c>sp + 8</c>）。
    /// 在早趟统一归一回 <c>+</c>，让后续地址起源、帧槽转发与帧变量恢复都能看到真实的栈偏移。
    /// </summary>
    private static SemanticMethod NormalizeAlignedStackOr(SemanticMethod method, SemanticExpression.Local spRoot)
    {
        var defs = SemanticDefinitions.Collect(method);
        var changed = false;
        var mapped = SemanticExpressionMap.Map(method, expr =>
        {
            if (expr is not SemanticExpression.Binary { Operator: "|" } orBinary)
            {
                return expr;
            }

            if (SemanticConstants.TryInt64(orBinary.Right, out var rightMask)
                && rightMask > 0
                && rightMask < 16
                && IsAlignedStackBase(orBinary.Left, rightMask, spRoot.Id, defs))
            {
                changed = true;
                return orBinary with { Operator = "+" };
            }

            if (SemanticConstants.TryInt64(orBinary.Left, out var leftMask)
                && leftMask > 0
                && leftMask < 16
                && IsAlignedStackBase(orBinary.Right, leftMask, spRoot.Id, defs))
            {
                changed = true;
                return orBinary with { Operator = "+" };
            }

            return expr;
        });

        return changed ? mapped : method;
    }

    private static bool IsAlignedStackBase(
        SemanticExpression expr,
        long mask,
        int spRootId,
        IReadOnlyDictionary<int, SemanticExpression> defs)
    {
        var current = expr;
        long offset = 0;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local local)
            {
                if (local.Id == spRootId || local.PreferredName is "sp" or "x29")
                {
                    return (offset & mask) == 0;
                }

                if (defs.TryGetValue(local.Id, out var def))
                {
                    current = def;
                    continue;
                }

                return false;
            }

            if (current is SemanticExpression.Binary { Operator: "+" } add)
            {
                if (SemanticConstants.TryInt64(add.Right, out var c))
                {
                    offset += c;
                    current = add.Left;
                    continue;
                }

                if (SemanticConstants.TryInt64(add.Left, out var lc))
                {
                    offset += lc;
                    current = add.Right;
                    continue;
                }
            }
            else if (current is SemanticExpression.Binary { Operator: "-" } sub
                && SemanticConstants.TryInt64(sub.Right, out var sc))
            {
                offset -= sc;
                current = sub.Left;
                continue;
            }

            return false;
        }

        return false;
    }
}
