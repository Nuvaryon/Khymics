using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record UnassignedEnclosingThisFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「从未赋值、却拿来读宿主实例字段」的局部收成 <c>this</c>。
///
/// 迭代器 MoveNext 里外层实例在 ARM64 上常停在 callee-saved 寄存器，抄进宿主之后
/// 那个局部没有定义。源码里它就是 <c>this</c>。只在它当接收者去碰当前类型的
/// 实例字段或实例方法时才认——别把别的未绑定寄存器改成 this。
///
/// 实例方法的接收者若已经是 bool / 整数 / 浮点 / 枚举（或别的值类型），也不可能是
/// 当前引用类型的 <c>this</c>。ARM64 上前一次调用的返回值占着 x0，随后同类型的
/// 实例调用会绑到那个返回值上。
/// </summary>
public static class UnassignedEnclosingThisFolding
{
    public static UnassignedEnclosingThisFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (method.IsStatic || ThisParameter(method) is not { } self)
        {
            return new UnassignedEnclosingThisFoldingResult(method, 0);
        }

        var assigned = AssignedLocals(method);
        var candidates = CandidateLocals(method, assigned, lookup);
        var rewriteHoistedThis =
            !DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name)
            && !DisplayClassLambdaFolding.IsDisplayClassName(method.Method.DeclaringType.Name);

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(
                    statements[index],
                    self,
                    candidates,
                    rewriteHoistedThis,
                    ref folded);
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
            ? new UnassignedEnclosingThisFoldingResult(method, 0)
            : new UnassignedEnclosingThisFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static HashSet<int> CandidateLocals(
        SemanticMethod method,
        IReadOnlySet<int> assigned,
        IInstanceFieldLookup? lookup)
    {
        var enclosing = method.Method.DeclaringType;
        var candidates = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            ConsiderStore(statement, enclosing, assigned, candidates, lookup);
            foreach (var expression in Roots(statement))
            {
                Collect(expression, enclosing, assigned, candidates, lookup);
            }
        }

        candidates.RemoveWhere(id => UsedAsForeignInstance(method, id, enclosing));
        // 栈指针也是「从未赋值」的活入值，`sp + 16` 照样能撞上宿主字段的位移（迭代器的 <>1__state 在 16）；它指向帧，永远不是 this。
        // 以前 CharacterAbilityManager 协程里帧上结构体的地址 `sp + 0x10` 被收成 `this + 16`，帧上的写落到了 <>1__state 旁边。
        candidates.RemoveWhere(id => StackPointerLocals(method).Contains(id));
        // 返回缓冲（AAPCS64 的间接结果位置，入口 x8；降层绑成返回类型的局部）也是「从未赋值」的活入值，往里写的正是宿主类型的字段
        // （结构体方法返回自己的类型：UniTask<T>.Preserve 的 `return new UniTask<T>(…)`），但它永远不是 this。认成 this 之后
        // 往返回值上的写全成了改 this（`this = default; this.token = token; …`），调用方的那颗值被改掉，返回的又是别的（静默错码）。
        // 出口处整颗读出来返回的那颗局部就是它。
        candidates.ExceptWith(ReturnedWholeLocals(method));
        return candidates;
    }

    private static HashSet<int> ReturnedWholeLocals(SemanticMethod method) =>
        method.ReturnType is TypeConstraint.ManagedValue
            ? method.Blocks
                .SelectMany(block => block.Statements)
                .OfType<SemanticStatement.Return>()
                .Select(returned => returned.Value switch
                {
                    SemanticExpression.Local local => local.Id,
                    SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: [SemanticExpression.Local whole] } => whole.Id,
                    _ => (int?)null
                })
                .OfType<int>()
                .ToHashSet()
            : [];

    private static HashSet<int> StackPointerLocals(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Where(local => local.PreferredName is { } name
                && (name.Equals("sp", StringComparison.OrdinalIgnoreCase)
                    || name.Equals("wsp", StringComparison.OrdinalIgnoreCase)
                    || name.Equals("fp", StringComparison.OrdinalIgnoreCase)
                    || name.Equals("x29", StringComparison.OrdinalIgnoreCase)))
            .Select(local => local.Id)
            .ToHashSet();

    /// <summary>
    /// 从未赋值的局部若是别的类型的实例指针（值类型方法的 this、结构体字段基址），
    /// 不能收成宿主 this。宿主布局和 <c>RaycastHit</c> 这类栈上结构体经常撞上同一个
    /// 位移，按宿主字段偏移会误伤。
    /// </summary>
    private static bool UsedAsForeignInstance(
        SemanticMethod method,
        int localId,
        TypeKey enclosing)
    {
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Call
                {
                    Receiver: { } receiver,
                    Method.DeclaringType: { } declared
                }
                && MentionsLocal(receiver, localId)
                && !SameType(declared, enclosing))
            {
                return true;
            }

            if (expression is SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: { } fieldReceiver,
                    Key.DeclaringType: { } fieldOwner
                }
                && MentionsLocal(fieldReceiver, localId)
                && !SameType(fieldOwner, enclosing))
            {
                return true;
            }
        }

        return false;
    }

    private static bool MentionsLocal(SemanticExpression expression, int localId) =>
        expression switch
        {
            SemanticExpression.Local local => local.Id == localId,
            SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
                when SemanticConstants.TryInt64(binary.Right, out _) =>
                MentionsLocal(binary.Left, localId),
            SemanticExpression.Binary { Operator: "+" or "add" } binary
                when SemanticConstants.TryInt64(binary.Left, out _) =>
                MentionsLocal(binary.Right, localId),
            _ => false
        };

    private static void Collect(
        SemanticExpression? expression,
        TypeKey enclosing,
        IReadOnlySet<int> assigned,
        HashSet<int> candidates,
        IInstanceFieldLookup? lookup)
    {
        if (expression is null)
        {
            return;
        }

        ConsiderAddress(expression, enclosing, assigned, candidates, lookup);

        switch (expression)
        {
            case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local local } field
                when !assigned.Contains(local.Id)
                && SameType(field.Key.DeclaringType, enclosing):
                candidates.Add(local.Id);
                Collect(field.Receiver, enclosing, assigned, candidates, lookup);
                return;
            case SemanticExpression.Call
            {
                Receiver: SemanticExpression.Local local,
                Method.DeclaringType: { } declared
            } call
                when !assigned.Contains(local.Id) && SameType(declared, enclosing):
                candidates.Add(local.Id);
                Collect(call.Receiver, enclosing, assigned, candidates, lookup);
                foreach (var argument in call.Arguments)
                {
                    Collect(argument, enclosing, assigned, candidates, lookup);
                }

                return;
            case SemanticExpression.Call call:
                Collect(call.Receiver, enclosing, assigned, candidates, lookup);
                foreach (var argument in call.Arguments)
                {
                    Collect(argument, enclosing, assigned, candidates, lookup);
                }

                return;
            case SemanticExpression.Field field:
                Collect(field.Receiver, enclosing, assigned, candidates, lookup);
                return;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    Collect(argument, enclosing, assigned, candidates, lookup);
                }

                return;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    Collect(argument, enclosing, assigned, candidates, lookup);
                }

                return;
            case SemanticExpression.Binary binary:
                Collect(binary.Left, enclosing, assigned, candidates, lookup);
                Collect(binary.Right, enclosing, assigned, candidates, lookup);
                return;
            case SemanticExpression.Unary unary:
                Collect(unary.Operand, enclosing, assigned, candidates, lookup);
                return;
            case SemanticExpression.ArrayElement element:
                Collect(element.Array, enclosing, assigned, candidates, lookup);
                Collect(element.Index, enclosing, assigned, candidates, lookup);
                if (element.Second is { } trailing)
                {
                    Collect(trailing, enclosing, assigned, candidates, lookup);
                }

                return;
        }
    }

    /// <summary>
    /// 迭代器抄进宿主之后，字段读往往还是 <c>ptr.add(off, x20)</c> / <c>load.unknown(x20, off)</c>。
    /// 位移能对上当前类型的实例字段时，那个从未赋值的局部就是 <c>this</c>。
    /// </summary>
    private static void ConsiderAddress(
        SemanticExpression expression,
        TypeKey enclosing,
        IReadOnlySet<int> assigned,
        HashSet<int> candidates,
        IInstanceFieldLookup? lookup)
    {
        if (lookup is null || !TryOwnerOffset(expression, out var owner, out var offset))
        {
            return;
        }

        ConsiderOwner(owner, offset, enclosing, assigned, candidates, lookup);
    }

    private static void ConsiderStore(
        SemanticStatement statement,
        TypeKey enclosing,
        IReadOnlySet<int> assigned,
        HashSet<int> candidates,
        IInstanceFieldLookup? lookup)
    {
        if (lookup is null
            || statement is not SemanticStatement.StoreIntrinsic store
            || store.Arguments.Length < 3
            || !SemanticConstants.TryInt64(store.Arguments[^1], out var offset))
        {
            return;
        }

        ConsiderOwner(store.Arguments[^2], offset, enclosing, assigned, candidates, lookup);
    }

    private static void ConsiderOwner(
        SemanticExpression owner,
        long offset,
        TypeKey enclosing,
        IReadOnlySet<int> assigned,
        HashSet<int> candidates,
        IInstanceFieldLookup lookup)
    {
        if (owner is SemanticExpression.Local local
            && !assigned.Contains(local.Id)
            && !IsForeignTyped(local, enclosing)
            && lookup.FindInstanceField(enclosing, offset, enclosing) is not null)
        {
            candidates.Add(local.Id);
        }
    }

    /// <summary>
    /// sret 缓冲经常被标成返回值类型（<c>val T</c>），位移却和宿主字段撞号。
    /// 那是返回结构体，不是 <c>this</c>。没定型的局部仍可以是迭代器里的 this。
    /// </summary>
    private static bool IsForeignTyped(SemanticExpression.Local local, TypeKey enclosing)
    {
        var key = local.Type switch
        {
            TypeConstraint.ManagedValue { Type: { } value } => value,
            TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } reference } => reference,
            _ => (TypeKey?)null
        };
        return key is { } typed && !TypeKey.SameDefinition(typed, enclosing);
    }

    private static bool TryOwnerOffset(
        SemanticExpression expression,
        out SemanticExpression owner,
        out long offset)
    {
        owner = expression;
        offset = 0;
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when SemanticConstants.TryInt64(binary.Right, out offset):
                owner = binary.Left;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when SemanticConstants.TryInt64(binary.Left, out offset):
                owner = binary.Right;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add"
                    or "arm64.add"
                    or WritebackFolding.StoreWriteback
                    or WritebackFolding.AddressWriteback,
                Arguments.Length: >= 2
            } add when SemanticConstants.TryInt64(add.Arguments[1], out offset):
                owner = add.Arguments[0];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } swapped when SemanticConstants.TryInt64(swapped.Arguments[0], out offset):
                owner = swapped.Arguments[1];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load when SemanticConstants.TryInt64(load.Arguments[1], out offset):
                owner = load.Arguments[0];
                return true;
            default:
                return false;
        }
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        SemanticExpression.Parameter self,
        IReadOnlySet<int> candidates,
        bool rewriteHoistedThis,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Rewrite(assign.Target, self, candidates, false, ref folded),
                Value = Rewrite(assign.Value, self, candidates, rewriteHoistedThis, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(
                    expression.Value, self, candidates, rewriteHoistedThis, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = Rewrite(value, self, candidates, rewriteHoistedThis, ref folded)
                },
            SemanticStatement.Throw thrown =>
                thrown with
                {
                    Value = Rewrite(thrown.Value, self, candidates, rewriteHoistedThis, ref folded)
                },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(
                    branch.Condition, self, candidates, rewriteHoistedThis, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(
                    store.Arguments, self, candidates, rewriteHoistedThis, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticStatement> Rewrite(
        ImmutableArray<SemanticStatement> statements,
        SemanticExpression.Parameter self,
        IReadOnlySet<int> candidates,
        bool rewriteHoistedThis,
        ref int folded)
    {
        if (statements.IsDefaultOrEmpty)
        {
            return statements;
        }

        var builder = statements.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index], self, candidates, rewriteHoistedThis, ref folded);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        SemanticExpression.Parameter self,
        IReadOnlySet<int> candidates,
        bool rewriteHoistedThis,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index], self, candidates, rewriteHoistedThis, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        SemanticExpression.Parameter self,
        IReadOnlySet<int> candidates,
        bool rewriteHoistedThis,
        ref int folded)
    {
        if (expression is SemanticExpression.Local local && candidates.Contains(local.Id))
        {
            folded++;
            return self;
        }

        if (rewriteHoistedThis
            && expression is SemanticExpression.Field { Key.Name: { } name }
            && name.Contains("4__this", StringComparison.Ordinal))
        {
            folded++;
            return self;
        }

        return expression switch
        {
            SemanticExpression.Call call => RewriteCall(
                call, self, candidates, rewriteHoistedThis, ref folded),
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, self, candidates, rewriteHoistedThis, ref folded)
                    : null
            },
            SemanticExpression.NewObject created =>
                created with
                {
                    Arguments = Rewrite(
                        created.Arguments, self, candidates, rewriteHoistedThis, ref folded)
                },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = Rewrite(lambda.Body, self, candidates, rewriteHoistedThis, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with
                {
                    Arguments = Rewrite(
                        intrinsic.Arguments, self, candidates, rewriteHoistedThis, ref folded)
                },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, self, candidates, rewriteHoistedThis, ref folded),
                Right = Rewrite(binary.Right, self, candidates, rewriteHoistedThis, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with
                {
                    Operand = Rewrite(
                        unary.Operand, self, candidates, rewriteHoistedThis, ref folded)
                },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, self, candidates, rewriteHoistedThis, ref folded),
                Index = Rewrite(element.Index, self, candidates, rewriteHoistedThis, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, self, candidates, rewriteHoistedThis, ref folded) : null
            },
            _ => expression
        };
    }

    private static SemanticExpression RewriteCall(
        SemanticExpression.Call call,
        SemanticExpression.Parameter self,
        IReadOnlySet<int> candidates,
        bool rewriteHoistedThis,
        ref int folded)
    {
        var receiver = call.Receiver is { } value
            ? Rewrite(value, self, candidates, rewriteHoistedThis, ref folded)
            : null;
        var arguments = Rewrite(
            call.Arguments, self, candidates, rewriteHoistedThis, ref folded);
        if (receiver is not null
            && HostType(self) is { } host
            && call.Method is { } key
            && TypeKey.SameDefinition(key.DeclaringType, host)
            && ReceiverCannotBeInstance(receiver, host))
        {
            folded++;
            receiver = self;
        }

        return call with { Receiver = receiver, Arguments = arguments };
    }

    private static TypeKey? HostType(SemanticExpression.Parameter self) =>
        self.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } type } => type,
            TypeConstraint.ManagedValue { Type: var type } => type,
            _ => null
        };

    private static bool ReceiverCannotBeInstance(
        SemanticExpression receiver,
        TypeKey enclosing)
    {
        if (receiver is SemanticExpression.Parameter { Index: -1 or 0 })
        {
            return false;
        }

        return receiver.Type switch
        {
            TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum => true,
            TypeConstraint.ManagedValue { Type: { } type }
                when !TypeKey.SameDefinition(type, enclosing) => true,
            _ => false
        };
    }

    private static SemanticExpression.Parameter? ThisParameter(SemanticMethod method) =>
        method.Parameters.FirstOrDefault(parameter => parameter.Index == -1)
        ?? new SemanticExpression.Parameter(
            -1,
            "this",
            new TypeConstraint.ManagedReference(method.Method.DeclaringType, EvidenceSet.Empty),
            EvidenceSet.Empty);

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

    private static IEnumerable<SemanticExpression> Roots(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign => Wrap(assign.Target, assign.Value),
            SemanticStatement.Expression expression => Wrap(expression.Value),
            SemanticStatement.Return { Value: { } value } => Wrap(value),
            SemanticStatement.Throw thrown => Wrap(thrown.Value),
            SemanticStatement.ConditionalBranch branch => Wrap(branch.Condition),
            SemanticStatement.StoreIntrinsic store => store.Arguments,
            _ => []
        };

    private static IEnumerable<SemanticExpression> Wrap(params SemanticExpression?[] items) =>
        items.Where(item => item is not null)!;

    private static bool SameType(TypeKey left, TypeKey right) =>
        CompilerGeneratedNames.SameTypeName(left.FullName, right.FullName)
        || CompilerGeneratedNames.Same(left.Name, right.Name);
}
