using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「先分配，再 .ctor」收成一次 <c>new T(args)</c>。
///
/// il2cpp（2020–6000）把 <c>new T(x)</c> 拆成
/// <c>il2cpp_codegen_object_new</c> / 栈槽和
/// <c>call T::.ctor(this, x)</c>。结构化之后常是
/// <c>t = new T(…占位…); …算实参…; t..ctor(实参)</c>、
/// <c>t = Default(); t..ctor(x)</c>，或引用类型委托
/// <c>t = call.unknown(); t..ctor(this, method)</c>。
/// 源码只有后一次构造。
///
/// 只合并「对同一局部的 .ctor、中间没有再给它赋值」。
/// <c>new T(args)</c> 写在原来的 .ctor 处，中间算出的实参保持在前面。
/// 用户自己的 <c>x = new T(); x.M()</c> 不是 .ctor，不动。
/// </summary>
public sealed class StructuredValueCtorReplayPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, context, new HashSet<int>());
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        StructuredResugaringContext context,
        IReadOnlySet<int> readonlyLocals)
    {
        var constructors = context.Constructors;
        var aliased = CollectEscapedLocals(block);
        var statements = StructuredBlocks.Flatten(
                StructuredStatementFactory.Block(block.Statements.Select(statement => RewriteNested(statement, context, readonlyLocals))))
            .Statements
            .ToList();
        var skip = new HashSet<int>();
        for (var index = 0; index < statements.Count; index++)
        {
            if (skip.Contains(index)
                || !TryAlloc(statements[index], out var local, out var type, out var evidence, out var allocatedExactly)
                || aliased.Contains(local.Id)
                || readonlyLocals.Contains(local.Id))
            {
                continue;
            }

            var aliases = new HashSet<int> { local.Id };
            var copies = new List<int>();
            for (var cursor = index + 1; cursor < statements.Count; cursor++)
            {
                if (TryCopy(statements[cursor], out var dest, out var source)
                    && aliases.Contains(source)
                    && !aliased.Contains(dest)
                    && !readonlyLocals.Contains(dest))
                {
                    aliases.Add(dest);
                    copies.Add(cursor);
                    continue;
                }

                if (statements[cursor] is not StructuredStatement.Semantic
                    || Assigns(statements[cursor], aliases))
                {
                    break;
                }

                if (!TryCtor(
                        statements[cursor],
                        aliases,
                        out var ctorLocal,
                        out var arguments,
                        out var ctorType,
                        out var parameterTypes))
                {
                    if (MentionsAny(statements[cursor], aliases))
                    {
                        break;
                    }

                    continue;
                }

                if (HasOtherAliasReadAfter(statements, cursor + 1, aliases, ctorLocal.Id)
                    || readonlyLocals.Contains(ctorLocal.Id))
                {
                    break;
                }

                // 分配的就是对象的运行时类型（object_new 的 klass）：派生类的无参构造只调 base() 被内联掉时，调用点上剩的是基类的 .ctor
                // （UIButton 的 `m_OnClick = new UIButtonClickedEvent()` 曾写成 `new UnityEvent()`，类型不符）。类型是按局部猜的才让 .ctor 的声明类型说了算。
                var constructed = (allocatedExactly ? type : null) ?? ctorType ?? type ?? TypeOf(ctorLocal.Type);
                if (constructed is null)
                {
                    break;
                }

                if (allocatedExactly && AllocationCtorFolding.InlinedParameterlessConstructor(constructed.Value, ctorType, arguments.Length, constructors))
                {
                    arguments = [];
                    parameterTypes = default;
                }

                statements[cursor] = new StructuredStatement.Semantic(
                    new SemanticStatement.Assign(
                        ctorLocal,
                        new SemanticExpression.NewObject(
                            constructed.Value,
                            arguments,
                            ResultType(ctorLocal.Type, constructed.Value, evidence),
                            evidence,
                            parameterTypes),
                        evidence),
                    evidence);
                skip.Add(index);
                foreach (var copy in copies)
                {
                    skip.Add(copy);
                }

                break;
            }
        }

        return StructuredStatementFactory.Block(
            statements.Where((_, index) => !skip.Contains(index)).Select(stmt => OnExistingStorage(stmt, context, readonlyLocals)));
    }

    /// <summary>
    /// 值类型的 <c>.ctor</c> 直接打在已有的存储上（形参 <c>Vector3? axis</c> 的栈格：<c>mov x0, sp; bl Nullable&lt;Vector3&gt;..ctor</c>）：前面没有分配可并，这一句就是 <c>axis = new Vector3?(v)</c>。
    /// 值类型构造器里的 <c>this..ctor(…)</c> 是构造器链，不在此列；只读字段 / foreach-using-catch 只读局部 / <c>in</c> 形参绝不改写（CS0191 / CS1656 / CS8331）。
    /// </summary>
    private static StructuredStatement OnExistingStorage(
        StructuredStatement statement,
        StructuredResugaringContext context,
        IReadOnlySet<int> readonlyLocals)
    {
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        Receiver: SemanticExpression.Local or SemanticExpression.Parameter { Index: >= 0 } or SemanticExpression.Field or SemanticExpression.ArrayElement,
                        Receiver.Type: TypeConstraint.ManagedValue { Type: var type }
                    } call
                },
                Evidence: var evidence
            }
            || !IsCtor(call)
            || (call.Method?.DeclaringType is { Namespace: "System", Name: "Object" or "ValueType" } && !call.Arguments.IsDefaultOrEmpty)
            || (call.Method is { } method && !call.Arguments.IsDefaultOrEmpty && !TypeKey.SameDefinition(type, method.DeclaringType))
            || !IsWritableExistingStorage(call.Receiver!, context, readonlyLocals))
        {
            return statement;
        }

        return new StructuredStatement.Semantic(
            new SemanticStatement.Assign(
                call.Receiver!,
                new SemanticExpression.NewObject(type, call.Arguments, call.Receiver!.Type, evidence, call.ParameterTypes),
                evidence),
            evidence);
    }

    private static bool IsWritableExistingStorage(
        SemanticExpression receiver,
        StructuredResugaringContext context,
        IReadOnlySet<int> readonlyLocals)
    {
        var caller = context.Semantic.Method;
        var initOnlyLookup = context.FieldLookup as IInitOnlyFieldLookup;
        var current = receiver;
        while (current is not null)
        {
            switch (current)
            {
                case SemanticExpression.Local loc:
                    return !readonlyLocals.Contains(loc.Id);
                case SemanticExpression.Parameter param:
                    if (param.Index < 0)
                    {
                        return false;
                    }

                    if (param.Type is TypeConstraint.ManagedByRef { Direction: ByRefDirection.In })
                    {
                        return false;
                    }

                    var declaredParam = context.Semantic.Parameters.FirstOrDefault(p => p.Index == param.Index);
                    return declaredParam?.Type is not TypeConstraint.ManagedByRef { Direction: ByRefDirection.In };
                case SemanticExpression.Field field:
                {
                    var isInitOnly = initOnlyLookup?.IsInitOnly(field.Key) == true
                        || context.Callees?.ResolveField(field.Key)?.IsInitOnly == true;
                    if (isInitOnly)
                    {
                        var allowedInCtor = field.IsStatic
                            ? caller.Name is ".cctor" && TypeKey.SameDefinition(field.Key.DeclaringType, caller.DeclaringType)
                            : caller.Name is ".ctor"
                                && TypeKey.SameDefinition(field.Key.DeclaringType, caller.DeclaringType)
                                && field.Receiver is SemanticExpression.Parameter { Index: -1 } or SemanticExpression.Parameter { Index: 0 };
                        if (!allowedInCtor)
                        {
                            return false;
                        }
                    }

                    if (field.IsStatic || field.Receiver is null)
                    {
                        return true;
                    }

                    if (field.Receiver.Type is TypeConstraint.ManagedReference)
                    {
                        return !HasSideEffects(field.Receiver);
                    }

                    current = field.Receiver;
                    continue;
                }
                case SemanticExpression.ArrayElement element:
                    return !HasSideEffects(element.Array)
                        && !HasSideEffects(element.Index)
                        && (element.Second is null || !HasSideEffects(element.Second))
                        && (element.ExtraIndices.IsDefaultOrEmpty || !element.ExtraIndices.Any(HasSideEffects));
                default:
                    return false;
            }
        }

        return false;

        static bool HasSideEffects(SemanticExpression expr) =>
            SemanticExpressionWalk.All(expr).Any(node => node is SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Lambda
                or SemanticExpression.Await
                or SemanticExpression.AddressOf
                or SemanticExpression.StackAlloc
                or SemanticExpression.RuntimeIntrinsic
                || (node is SemanticExpression.Unary u && (SemanticAliasing.IsMutatingUnary(u) || SemanticAliasing.IsAddressTakenUnary(u))));
    }

    private static HashSet<int> CollectEscapedLocals(StructuredStatement.Block block)
    {
        var escaped = new HashSet<int>();
        void AddLocalRoot(SemanticExpression expression)
        {
            if (StructuredLocalWrites.StackRoot(expression) is SemanticExpression.Local root)
            {
                escaped.Add(root.Id);
            }
        }

        foreach (var node in StructuredExpressionWalk.All(block))
        {
            switch (node)
            {
                case SemanticExpression.AddressOf addressOf:
                    AddLocalRoot(addressOf.Target);
                    break;
                case SemanticExpression.Unary unary
                    when SemanticAliasing.IsAddressTakenUnary(unary) || SemanticAliasing.IsMutatingUnary(unary):
                    AddLocalRoot(unary.Operand);
                    break;
                case SemanticExpression.Call call:
                    if (!IsCtor(call) && !call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                        for (var i = 0; i < count; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                            {
                                AddLocalRoot(call.Arguments[i]);
                            }
                        }
                    }

                    if (call.StructureReturn is { } sret)
                    {
                        AddLocalRoot(sret);
                    }

                    break;
                case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                {
                    var count = Math.Min(created.Arguments.Length, created.ParameterTypes.Length);
                    for (var i = 0; i < count; i++)
                    {
                        if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                        {
                            AddLocalRoot(created.Arguments[i]);
                        }
                    }

                    break;
                }
                case SemanticExpression.Lambda lambda:
                    foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        escaped.Add(captured.Id);
                    }

                    break;
            }
        }

        foreach (var semantic in StructuredExpressionWalk.Semantics(block))
        {
            if (semantic is SemanticStatement.StoreIntrinsic store)
            {
                foreach (var local in store.Arguments.Skip(1).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    escaped.Add(local.Id);
                }
            }
        }

        return escaped;
    }

    private static bool MentionsAny(StructuredStatement statement, HashSet<int> ids) =>
        StructuredExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local loc && ids.Contains(loc.Id));

    private static bool HasOtherAliasReadAfter(List<StructuredStatement> statements, int start, HashSet<int> aliases, int keptId)
    {
        if (aliases.Count <= 1)
        {
            return false;
        }

        for (var i = start; i < statements.Count; i++)
        {
            if (StructuredExpressionWalk.All(statements[i]).Any(node =>
                node is SemanticExpression.Local loc && loc.Id != keptId && aliases.Contains(loc.Id)))
            {
                return true;
            }
        }

        return false;
    }

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        StructuredResugaringContext context,
        IReadOnlySet<int> readonlyLocals)
    {
        IReadOnlySet<int> WithReadOnly(int? id)
        {
            if (id is not { } localId || readonlyLocals.Contains(localId))
            {
                return readonlyLocals;
            }

            var copy = new HashSet<int>(readonlyLocals) { localId };
            return copy;
        }

        return statement switch
        {
            StructuredStatement.Semantic { Statement: var sem } node
                when SemanticExpressionWalk.All(sem).Any(e => e is SemanticExpression.Lambda { StructuredBody: not null }) =>
                node with
                {
                    Statement = SemanticExpressionMap.Map(sem, expr => expr is SemanticExpression.Lambda { StructuredBody: { } lb } lambda
                        ? lambda with { StructuredBody = RewriteBlock(lb, context, readonlyLocals) }
                        : expr)
                },
            StructuredStatement.Block nested => RewriteBlock(nested, context, readonlyLocals),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                RewriteBlock(conditional.Then, context, readonlyLocals),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise, context, readonlyLocals) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, context, readonlyLocals) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, context, readonlyLocals) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, context, readonlyLocals) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, context, WithReadOnly(loop.Item?.Id)) },
            StructuredStatement.Using scope => scope with { Body = RewriteBlock(scope.Body, context, WithReadOnly(scope.Resource.Id)) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body, context, readonlyLocals) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, context, readonlyLocals)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, context, readonlyLocals),
                Handler = RewriteBlock(guarded.Handler, context, WithReadOnly(guarded.Exception?.Id)),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = RewriteBlock(clause.Body, context, WithReadOnly(clause.Exception?.Id)) })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, context, readonlyLocals) : null
            },
            _ => statement
        };
    }

    private static bool TryAlloc(
        StructuredStatement statement,
        out SemanticExpression.Local local,
        out TypeKey? type,
        out EvidenceSet evidence,
        out bool exact)
    {
        local = null!;
        type = null;
        evidence = default!;
        exact = false;
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: { } value
                }
            } semantic)
        {
            return false;
        }

        local = target;
        evidence = semantic.Evidence;
        value = Peel(value);
        switch (value)
        {
            case SemanticExpression.NewObject created:
                type = created.ObjectType;
                // object_new 分配的引用类型对象：类型就是那次分配的 klass。值类型的 `new T(…占位…)` 可能是按 HFA 形状猜的类型，不算。
                exact = created.Type is TypeConstraint.ManagedReference;
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }:
                type = TypeOf(target.Type);
                return true;
            // object_new 常落成无类型的 call.unknown；局部若已有声明类型
            // （委托、用户类），.ctor 实参仍按下面那次调用收。
            case SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "object_new" or "object.new" } alloc
                when alloc.Arguments.IsDefaultOrEmpty || alloc.Arguments.Length <= 1:
                type = TypeOf(target.Type);
                return true;
            case SemanticExpression.Call { DisplayName: "call.unknown" or "object_new" or "object.new" } alloc
                when alloc.Arguments.IsDefaultOrEmpty || alloc.Arguments.Length <= 1:
                type = TypeOf(target.Type);
                return true;
            default:
                return false;
        }
    }

    private static TypeConstraint ResultType(
        TypeConstraint local,
        TypeKey constructed,
        EvidenceSet evidence) =>
        local is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
            ? local
            : new TypeConstraint.ManagedValue(constructed, evidence);

    private static bool TryCtor(
        StructuredStatement statement,
        HashSet<int> aliases,
        out SemanticExpression.Local ctorLocal,
        out ImmutableArray<SemanticExpression> arguments,
        out TypeKey? type,
        out ImmutableArray<TypeConstraint> parameterTypes)
    {
        arguments = [];
        type = null;
        parameterTypes = default;
        ctorLocal = null!;
        if (statement is not StructuredStatement.Semantic { Statement: { } semantic }
            || !TryCall(semantic, aliases, out var call, out ctorLocal)
            || !IsCtor(call))
        {
            return false;
        }

        parameterTypes = call.ParameterTypes;
        if (call.Receiver is SemanticExpression.Local receiver && aliases.Contains(receiver.Id))
        {
            arguments = call.Arguments;
            type = ConstructedBy(call) ?? TypeOf(receiver.Type);
            ctorLocal = receiver;
            return true;
        }

        if (call.Receiver is null
            && call.Arguments.Length > 0
            && call.Arguments[0] is SemanticExpression.Local first
            && aliases.Contains(first.Id))
        {
            arguments = call.Arguments.RemoveAt(0);
            if (!parameterTypes.IsDefaultOrEmpty
                && parameterTypes.Length == call.Arguments.Length)
            {
                parameterTypes = parameterTypes.RemoveAt(0);
            }

            type = ConstructedBy(call) ?? TypeOf(first.Type);
            ctorLocal = first;
            return true;
        }

        return false;
    }

    /// <summary><c>IL2CPP_NO_CTOR_SITE_INSTANCE=1</c>：构造出来的类型回到只看方法键的声明类型（开关验证用）。</summary>
    internal static readonly bool DisabledCallSiteInstance =
        Environment.GetEnvironmentVariable("IL2CPP_NO_CTOR_SITE_INSTANCE") == "1";

    /// <summary>
    /// 这次 <c>.ctor</c> 造的是哪个类型：调用点的隐藏 MethodInfo 说的那份实例（<see cref="SemanticExpression.Call.DeclaringInstance"/>）。
    /// 共享代码的方法键只到泛型定义 / 共享实例（<c>ValueTuple`1</c>、<c>ValueTuple&lt;__Il2CppFullySharedGenericType&gt;</c>），
    /// 按它写出来的 <c>new</c> 丢了类型实参，和接它的局部、形参都对不上；调用没带实例时就是方法键的声明类型。
    /// </summary>
    private static TypeKey? ConstructedBy(SemanticExpression.Call call) =>
        DisabledCallSiteInstance ? call.Method?.DeclaringType : call.DeclaringInstance;

    private static bool TryCall(
        SemanticStatement statement,
        HashSet<int> aliases,
        out SemanticExpression.Call call,
        out SemanticExpression.Local target)
    {
        target = null!;
        switch (statement)
        {
            case SemanticStatement.Expression { Value: SemanticExpression.Call expression }:
                call = expression;
                return true;
            case SemanticStatement.Assign
            {
                Target: SemanticExpression.Local assigned,
                Value: SemanticExpression.Call value
            } when aliases.Contains(assigned.Id):
                call = value;
                target = assigned;
                return true;
            default:
                call = null!;
                return false;
        }
    }

    private static bool TryCopy(
        StructuredStatement statement,
        out int dest,
        out int source)
    {
        dest = 0;
        source = 0;
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                }
            })
        {
            return false;
        }

        value = Peel(value);
        if (value is not SemanticExpression.Local local)
        {
            return false;
        }

        dest = target.Id;
        source = local.Id;
        return dest != source;
    }

    private static bool Assigns(StructuredStatement statement, HashSet<int> aliases) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: var value
            }
        }
        && aliases.Contains(local.Id)
        && (value is not SemanticExpression.Call call || !IsCtor(call));

    private static SemanticExpression Peel(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Unary
            {
                Operator: "truncate" or "zero_extend" or "sign_extend"
                    or "int_convert" or "uint_convert" or "float_convert" or "cast",
                Operand: var operand
            } => Peel(operand),
            SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit"
                    or "int_convert" or "float_convert" or "abi.return_cast",
                Arguments: [var converted]
            } => Peel(converted),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "op_Implicit" or "op_Explicit"
                    or "int_convert" or "float_convert" or "abi.return_cast",
                Arguments: [var intrinsic]
            } => Peel(intrinsic),
            _ => expression
        };

    private static bool IsCtor(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        return name.EndsWith(".ctor", StringComparison.Ordinal)
            || name.Equals("ctor", StringComparison.Ordinal)
            || name.Equals("_ctor", StringComparison.Ordinal);
    }

    private static TypeKey? TypeOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue managed => managed.Type,
        TypeConstraint.ManagedReference reference => reference.Type,
        _ => null
    };
}
