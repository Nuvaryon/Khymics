using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record UnassignedStateMachineFieldFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把迭代器 <c>MoveNext</c> 里从未赋值、名字却对得上状态机字段的局部收成
/// <c>this.duration</c>。
///
/// 启动方法折进宿主时，捕获会变成形参；直接反编译 <c>MoveNext</c> 时这些读
/// 常常停在 callee-saved 上，发射层就写成 <c>float duration = default</c>。
/// 对不上名字就不改。
/// </summary>
public static class UnassignedStateMachineFieldFolding
{
    public static UnassignedStateMachineFieldFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (method.IsStatic
            || ThisParameter(method) is not { } self
            || !IsMoveNextStateMachine(method, self))
        {
            return new UnassignedStateMachineFieldFoldingResult(method, 0);
        }

        var fields = BindUnassignedFields(method, self, lookup);
        var state = BindStateField(method, self, lookup);
        if (fields.Count == 0 && state is null)
        {
            return new UnassignedStateMachineFieldFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (state is { } stateField
                    && TryRewriteStateAccess(statements[index], self, stateField, out var written))
                {
                    statements[index] = written;
                    folded++;
                    changed = true;
                    continue;
                }

                var next = Rewrite(statements[index], fields, ref folded);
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
            ? new UnassignedStateMachineFieldFoldingResult(method, 0)
            : new UnassignedStateMachineFieldFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static Dictionary<int, SemanticExpression.Field> BindUnassignedFields(
        SemanticMethod method,
        SemanticExpression.Parameter self,
        IInstanceFieldLookup? lookup)
    {
        var reachable = ReachableBlocks(method);
        var assigned = new HashSet<int>();
        foreach (var statement in method.Blocks
            .Where(block => reachable.Contains(block.Id))
            .SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
                && !IsScopePlaceholder(value))
            {
                assigned.Add(local.Id);
            }

            // 帧上的值类型临时量常只按字段写（`handle.m_InternalOp = …`）：那也是它的定义，不是从未赋值的捕获。
            // 经引用局部写字段（`x21.isSceneLoaded = 1`）定义的是对象，不是局部。
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        IsStatic: false,
                        Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } structLocal
                    }
                })
            {
                assigned.Add(structLocal.Id);
            }
        }

        // 作 out / ref 实参交给调用的局部是 MoveNext 帧上的变量，被调方写它（`TryGetValue(clip, out volumes)`）：
        // 赋过值，不是从未赋值的捕获。
        assigned.UnionWith(SemanticDefinitions.ByRefArguments(method, reachable));

        var owner = method.Method.DeclaringType;
        var fields = new Dictionary<int, SemanticExpression.Field>();
        foreach (var expression in method.Blocks
            .Where(block => reachable.Contains(block.Id))
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.Local local
                || assigned.Contains(local.Id)
                || fields.ContainsKey(local.Id)
                || BindField(local, owner, self, lookup, method) is not { } field)
            {
                continue;
            }

            fields[local.Id] = field;
        }

        return fields;
    }

    /// <summary>
    /// 共享泛型状态机常把 <c>&lt;&gt;1__state</c> 收成 <c>load.unknown(this)</c> /
    /// <c>store.unknown(n, this)</c>：字段指针被剥回接收者。源码就是普通字段读写。
    /// </summary>
    private static SemanticExpression.Field? BindStateField(
        SemanticMethod method,
        SemanticExpression.Parameter self,
        IInstanceFieldLookup? lookup)
    {
        if (lookup?.FindStateField(method.Method.DeclaringType, method.Method.DeclaringType)
            is not { } binding)
        {
            return null;
        }

        return new SemanticExpression.Field(
            binding.Key,
            self,
            false,
            binding.Type,
            self.Evidence);
    }

    private static bool TryRewriteStateAccess(
        SemanticStatement statement,
        SemanticExpression.Parameter self,
        SemanticExpression.Field state,
        out SemanticStatement rewritten)
    {
        rewritten = statement;
        // 写的是 `[this + 0]`、宽度就是状态字段的宽度：值类型状态机的 this 指着数据起点，<>1__state 是第一个字段。
        // 位移不是 0 的写落在别的字段上（`str x21, [this, #80]` 是 <>u__1 的第二个字，曾被这里写成 `this.<>1__state = …`，静默错码），
        // 比状态字段宽的写盖住的不止它一个，都不是对状态字段的赋值。
        if (statement is SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: { Length: 2 or 3 } arguments
            } store
            && IsThis(arguments[1], self)
            && (arguments.Length == 2 || SemanticConstants.TryInt64(arguments[2], out var displacement) && displacement == 0)
            && (store.AccessWidth == 0 || state.Type is not TypeConstraint.Integer { Width: var bits } || store.AccessWidth * 8 == bits))
        {
            rewritten = new SemanticStatement.Assign(state, arguments[0], statement.Evidence);
            return true;
        }

        var next = SemanticExpressionRewrite.Statement(
            statement,
            expression => FoldStateLoad(expression, self, state));
        if (ReferenceEquals(next, statement))
        {
            return false;
        }

        rewritten = next;
        return true;
    }

    private static SemanticExpression FoldStateLoad(
        SemanticExpression expression,
        SemanticExpression.Parameter self,
        SemanticExpression.Field state)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var receiver]
            }
            && IsThis(receiver, self))
        {
            return state;
        }

        return expression;
    }

    private static bool IsThis(SemanticExpression expression, SemanticExpression.Parameter self) =>
        expression is SemanticExpression.Parameter parameter
        && (parameter.Index == self.Index
            || string.Equals(parameter.Name, self.Name, StringComparison.Ordinal));

    private static bool IsMoveNextStateMachine(
        SemanticMethod method,
        SemanticExpression.Parameter self)
    {
        var declaring = method.Method.DeclaringType;
        return DisplayClassLambdaFolding.IsStateMachineName(declaring.Name)
            || DisplayClassLambdaFolding.IsStateMachineName(declaring.FullName)
            || (ManagedType(self.Type) is { } typed
                && (DisplayClassLambdaFolding.IsStateMachineName(typed.Name)
                    || DisplayClassLambdaFolding.IsStateMachineName(typed.FullName)));
    }

    private static SemanticExpression.Field? BindField(
        SemanticExpression.Local local,
        TypeKey owner,
        SemanticExpression.Parameter self,
        IInstanceFieldLookup? lookup,
        SemanticMethod method)
    {
        if (lookup is not null)
        {
            foreach (var name in FieldNames(local.PreferredName))
            {
                if (CompilerGeneratedNames.IsStateMachineField(name)
                    || ContainsProtocolMarker(name))
                {
                    continue;
                }

                if (lookup.FindInstanceFieldByName(owner, name, owner) is not { } binding)
                {
                    continue;
                }

                return new SemanticExpression.Field(
                    binding.Key,
                    self,
                    false,
                    binding.Type ?? local.Type,
                    local.Evidence);
            }
        }

        return BindThisCapture(local, owner, self, lookup, method);
    }

    /// <summary>
    /// 直接反编译 MoveNext 时，外层实例常停在从未赋值的 callee-saved 上，
    /// 名字是 x20 而对得上 <c>&lt;&gt;4__this</c> 的类型。
    /// </summary>
    private static SemanticExpression.Field? BindThisCapture(
        SemanticExpression.Local local,
        TypeKey owner,
        SemanticExpression.Parameter self,
        IInstanceFieldLookup? lookup,
        SemanticMethod method)
    {
        if (CaptureType(local, owner, method) is not { } localType)
        {
            return null;
        }

        var binding = lookup?.FindThisCaptureField(owner, localType, owner)
            ?? lookup?.FindThisCaptureField(owner, localType, contextDeclaringType: null)
            ?? lookup?.FindThisCaptureField(owner, capturedType: null, owner);
        if (binding is { } found
            && (ManagedType(found.Type) is not { } fieldType
                || CaptureTypeCompatible(fieldType, localType)))
        {
            return new SemanticExpression.Field(
                found.Key,
                self,
                false,
                found.Type ?? local.Type,
                local.Evidence);
        }

        // 字段表里有 `<>4__this` 但类型对不上，或者局部本身是值类型（帧上的 AsyncOperationHandle 临时量）：
        // 那不是外层实例，不能硬绑到 this 上。只在查不到字段、且局部是类实例时才按名字兜底。
        if (binding is not null || local.Type is not TypeConstraint.ManagedReference and not TypeConstraint.Unknown)
        {
            return null;
        }

        return new SemanticExpression.Field(
            new FieldKey(owner, "<>4__this"),
            self,
            false,
            local.Type is TypeConstraint.Unknown ? new TypeConstraint.ManagedReference(localType, local.Evidence) : local.Type,
            local.Evidence);
    }

    private static TypeKey? CaptureType(
        SemanticExpression.Local local,
        TypeKey owner,
        SemanticMethod method)
    {
        if (ManagedType(local.Type) is { } typed
            && !IsOwnerType(typed, owner))
        {
            return typed;
        }

        TypeKey? found = null;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (!TryCaptureUse(expression, local.Id, owner, out var used))
            {
                continue;
            }

            if (found is { } existing && !TypeKey.SameDefinition(existing, used))
            {
                return null;
            }

            found = used;
        }

        return found;
    }

    /// <summary>
    /// 宿主实例不只出现在调用接收者上：<c>this.MainSceneID</c> /
    /// <c>this.isSceneLoaded = true</c> 是字段读/写。类型还是 Unknown 时
    /// 只能从声明类型反推，跟 Unity / metadata 版本无关。
    /// </summary>
    private static bool TryCaptureUse(
        SemanticExpression expression,
        int localId,
        TypeKey owner,
        out TypeKey used)
    {
        used = default!;
        switch (expression)
        {
            case SemanticExpression.Call
            {
                Receiver: SemanticExpression.Local receiver,
                Method: { } callee
            } when receiver.Id == localId
                && SharedGenericUseFolding.ConcreteWitness(callee.DeclaringType) is { } callType:
                used = callType;
                break;
            case SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: SemanticExpression.Local receiver,
                Key.DeclaringType: { } fieldOwner
            } when receiver.Id == localId:
                used = fieldOwner;
                break;
            default:
                return false;
        }

        return !IsOwnerType(used, owner)
            && !DisplayClassLambdaFolding.IsStateMachineName(used.Name);
    }

    /// <summary>
    /// 作用域提升写下的 <c>x = Default()</c> 不是用户赋值。callee-saved
    /// 上的宿主实例常先被抬成这句，再拿去读字段。
    /// </summary>
    private static bool IsScopePlaceholder(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized"
        };

    private static bool IsOwnerType(TypeKey type, TypeKey owner) =>
        TypeKey.SameDefinition(type, owner)
        || CompilerGeneratedNames.SameTypeName(type.Name, owner.Name)
        || CompilerGeneratedNames.SameTypeName(type.FullName, owner.FullName);

    private static bool CaptureTypeCompatible(TypeKey fieldType, TypeKey localType) =>
        TypeKey.SameDefinition(fieldType, localType)
        || CompilerGeneratedNames.SameTypeName(fieldType.Name, localType.Name)
        || CompilerGeneratedNames.SameTypeName(fieldType.FullName, localType.FullName);

    private static HashSet<int> ReachableBlocks(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var reachable = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(method.EntryBlockId);
        while (pending.TryPop(out var current))
        {
            if (!reachable.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                pending.Push(successor);
            }
        }

        return reachable;
    }

    private static TypeKey? ManagedType(TypeConstraint? type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.ManagedValue managed => managed.Type,
        _ => null
    };

    private static IEnumerable<string> FieldNames(string? preferred)
    {
        if (string.IsNullOrEmpty(preferred))
        {
            yield break;
        }

        yield return preferred;
        var normalized = CompilerGeneratedNames.Normalize(preferred);
        if (!string.Equals(normalized, preferred, StringComparison.Ordinal))
        {
            yield return normalized;
        }

        if (CompilerGeneratedNames.UserCaptureName(preferred) is { } user
            && !string.Equals(user, preferred, StringComparison.Ordinal)
            && !string.Equals(user, normalized, StringComparison.Ordinal))
        {
            yield return user;
        }
    }

    private static bool ContainsProtocolMarker(string name) =>
        name.Contains("2__current", StringComparison.Ordinal)
        || name.Contains("1__state", StringComparison.Ordinal);

    private static SemanticExpression.Parameter? ThisParameter(SemanticMethod method)
    {
        var existing = method.Parameters.FirstOrDefault(parameter => parameter.Index == -1)
            ?? method.Parameters.FirstOrDefault(parameter =>
                string.Equals(parameter.Name, "this", StringComparison.Ordinal));
        if (existing is not null)
        {
            return existing;
        }

        if (method.IsStatic)
        {
            return null;
        }

        return new SemanticExpression.Parameter(
            -1,
            "this",
            new TypeConstraint.ManagedReference(method.Method.DeclaringType, EvidenceSet.Empty),
            EvidenceSet.Empty);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression.Field> fields,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = assign.Target is SemanticExpression.Local
                    ? assign.Target
                    : Rewrite(assign.Target, fields, ref folded),
                Value = Rewrite(assign.Value, fields, ref folded)
            },
            SemanticStatement.Expression expression =>
                expression with { Value = Rewrite(expression.Value, fields, ref folded) },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, fields, ref folded) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, fields, ref folded) },
            SemanticStatement.ConditionalBranch branch =>
                branch with { Condition = Rewrite(branch.Condition, fields, ref folded) },
            SemanticStatement.StoreIntrinsic store =>
                store with { Arguments = RewriteAll(store.Arguments, fields, ref folded) },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> RewriteAll(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression.Field> fields,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], fields, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression.Field> fields,
        ref int folded)
    {
        if (expression is SemanticExpression.Local local
            && fields.TryGetValue(local.Id, out var field))
        {
            folded++;
            return field;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, fields, ref folded)
                    : null,
                Arguments = RewriteAll(call.Arguments, fields, ref folded)
            },
            SemanticExpression.Field nested => nested with
            {
                Receiver = nested.Receiver is { } receiver
                    ? Rewrite(receiver, fields, ref folded)
                    : null
            },
            SemanticExpression.NewObject created =>
                created with { Arguments = RewriteAll(created.Arguments, fields, ref folded) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = RewriteAll(intrinsic.Arguments, fields, ref folded) },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, fields, ref folded),
                Right = Rewrite(binary.Right, fields, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, fields, ref folded) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, fields, ref folded),
                Index = Rewrite(element.Index, fields, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, fields, ref folded) : null
            },
            _ => expression
        };
    }
}
