using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把值类型打到丢失栈槽再按 <c>default(T)</c> 读回来的往返摊平。
///
/// il2cpp（2020–6000）把结构体交给隐式转换、拼接或按值传递时，
/// 先 <c>sub sp, sp, #N</c> 再按字段 <c>stp</c> 进这个槽。sp 丢了之后
/// 结构化里常是 <c>fp = default(long) - N</c>、<c>store.*(v.field, fp, off)</c>，
/// 汇合后又收成未赋值的 <c>T</c> 局部或 <c>default(T)</c>。源码用的就是
/// 那颗结构体，没有这次栈拷贝。
///
/// 只认丢失栈分配（16 字节对齐的 <c>0/Default - N</c>）。字段或用户局部
/// 当基址时不动。不绑类型名、脚本或 Unity 版本。
/// </summary>
public sealed class StructuredLostStackSlotPass : IStructuredResugaringPass
{
    private HashSet<int> _written = [];
    private IInstanceFieldLookup? _lookup;

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var run = new StructuredLostStackSlotPass
        {
            _written = [],
            _lookup = context.FieldLookup
        };
        CollectWritten(body, run._written);
        return run.RewriteBlock(body, NextLocalId(body));
    }

    private StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        int nextLocal)
    {
        var statements = StructuredBlocks.Flatten(
                StructuredStatementFactory.Block(block.Statements.Select(
                    statement => RewriteNested(statement, nextLocal))))
            .Statements
            .ToList();
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            // 改写只换掉了它认得的那几次读回、删掉了往槽里的写：帧基址在改写结果或后面的语句里还被用（另一条臂上的槽、
            // 按地址交给 invoker 的实参 `sp - 48`），删掉的写可能正是那里要读的，这一处整个不改。
            // g4s OrderedDictionary.set_Item 以前照改：`sp = 0 - 96` 与 `store.compound(value, key, sp, -48)` 都没了，后面八处读成未定义局部。
            if (TryFrame(statements[index], out var frame)
                && TryRewriteFrom(
                    statements,
                    index,
                    frame,
                    ref nextLocal,
                    out var rewritten,
                    out var consumed)
                && !rewritten.Concat(statements.Skip(consumed + 1)).Any(statement => Reads(statement, frame.Id)))
            {
                output.AddRange(rewritten);
                index = consumed;
                continue;
            }

            output.Add(statements[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    private StructuredStatement RewriteNested(
        StructuredStatement statement,
        int nextLocal) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, nextLocal),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                RewriteBlock(conditional.Then, nextLocal),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise, nextLocal) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, nextLocal) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, nextLocal) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, nextLocal) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body, nextLocal) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, nextLocal)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, nextLocal),
                Handler = RewriteBlock(guarded.Handler, nextLocal)
            },
            _ => statement
        };

    private bool TryRewriteFrom(
        IReadOnlyList<StructuredStatement> statements,
        int frameAt,
        SemanticExpression.Local frame,
        ref int nextLocal,
        out List<StructuredStatement> rewritten,
        out int consumed)
    {
        rewritten = [];
        consumed = frameAt;
        if (frameAt + 1 >= statements.Count)
        {
            return false;
        }

        var cursor = frameAt + 1;
        var prologue = new List<StructuredStatement>();
        while (cursor < statements.Count && IsPrologueNoise(statements[cursor]))
        {
            prologue.Add(statements[cursor]);
            cursor++;
        }

        if (cursor < statements.Count
            && statements[cursor] is StructuredStatement.If guard
            && TryRewriteIf(guard, frame, ref nextLocal, out var cleaned, out var value, out var type))
        {
            rewritten.AddRange(prologue);
            rewritten.Add(cleaned);
            consumed = ReplaceFollowing(
                statements,
                cursor + 1,
                frame.Id,
                value,
                TypeKeyOf(value.Type) ?? type,
                rewritten);
            return true;
        }

        if (TryRewriteLinear(
            statements,
            frameAt,
            frame,
            out rewritten,
            out consumed))
        {
            return true;
        }

        return TryRewriteConstructedValue(
            statements,
            frameAt,
            frame,
            _lookup,
            ref nextLocal,
            out rewritten,
            out consumed);
    }

    /// <summary>
    /// 栈上拼一颗值类型再整颗读走：<c>stp xzr, xzr</c>、<c>str 1f, [fp, #8]</c>、
    /// <c>dest = (T)load.compound(fp)</c>。源码是 <c>dest = new T { … }</c> /
    /// <c>defaultSettings</c>，不是 spill 某一颗已有的值。
    /// 2020–6000 的 PostProcessing Reset、默认 Settings 都是这个形状。
    /// </summary>
    private static bool TryRewriteConstructedValue(
        IReadOnlyList<StructuredStatement> statements,
        int frameAt,
        SemanticExpression.Local frame,
        IInstanceFieldLookup? lookup,
        ref int nextLocal,
        out List<StructuredStatement> rewritten,
        out int consumed)
    {
        rewritten = [];
        consumed = frameAt;
        var cursor = frameAt + 1;
        while (cursor < statements.Count && IsPrologueNoise(statements[cursor]))
        {
            cursor++;
        }

        var stores = new List<StructuredStatement>();
        while (cursor < statements.Count)
        {
            if (IsPrologueNoise(statements[cursor]))
            {
                cursor++;
                continue;
            }

            if (!IsStoreTo(statements[cursor], frame.Id))
            {
                break;
            }

            stores.Add(statements[cursor]);
            cursor++;
        }

        if (stores.Count == 0
            || cursor >= statements.Count
            || !TryTypedFrameLoadAssign(
                statements[cursor],
                frame.Id,
                lookup,
                out var target,
                out var type,
                out var evidence))
        {
            return false;
        }

        var slot = new SemanticExpression.Local(
            nextLocal++,
            type.Name,
            new TypeConstraint.ManagedValue(type, evidence),
            evidence);
        rewritten.Add(new StructuredStatement.Semantic(
            new SemanticStatement.Assign(
                slot,
                new SemanticExpression.RuntimeIntrinsic("Default", [], slot.Type, evidence),
                evidence),
            evidence));
        foreach (var store in stores)
        {
            if (IsZeroFrameStore(store, frame.Id))
            {
                continue;
            }

            rewritten.Add(
                TryFieldStore(store, frame.Id, slot, type, lookup)
                ?? RetargetFrameStore(store, frame.Id, slot));
        }

        rewritten.Add(new StructuredStatement.Semantic(
            new SemanticStatement.Assign(target, slot, evidence),
            evidence));
        for (var rest = cursor + 1; rest < statements.Count; rest++)
        {
            rewritten.Add(statements[rest]);
        }

        consumed = statements.Count - 1;
        return true;
    }

    private static bool TryTypedFrameLoadAssign(
        StructuredStatement statement,
        int frameId,
        IInstanceFieldLookup? lookup,
        out SemanticExpression target,
        out TypeKey type,
        out EvidenceSet evidence)
    {
        target = null!;
        type = default;
        evidence = EvidenceSet.Empty;
        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            } assigned)
        {
            var loaded = PeelCast(assign.Value);
            if (!IsFrameLoad(loaded, frameId))
            {
                return false;
            }

            var typed = TypeKeyOf(assign.Target.Type)
                ?? TypeKeyOf(assign.Value.Type)
                ?? TypeKeyOf(loaded.Type)
                ?? FieldValueType(assign.Target, lookup);
            if (typed is not { Name.Length: > 0 } valueType || IsPrimitiveType(valueType))
            {
                return false;
            }

            target = assign.Target;
            type = valueType;
            evidence = assigned.Evidence;
            return true;
        }

        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call call
                }
            } invoked
            && call.DisplayName.StartsWith("set_", StringComparison.Ordinal)
            && call.Arguments.Length >= 1
            && IsFrameLoad(PeelCast(call.Arguments[0]), frameId)
            && SetterField(call, lookup) is { } setter)
        {
            target = setter.Field;
            type = setter.Type;
            evidence = invoked.Evidence;
            return true;
        }

        return false;
    }

    private static (SemanticExpression.Field Field, TypeKey Type)? SetterField(
        SemanticExpression.Call call,
        IInstanceFieldLookup? lookup)
    {
        if (lookup is null || call.Receiver is null)
        {
            return null;
        }

        var property = call.DisplayName["set_".Length..];
        var owner = call.Method?.DeclaringType
            ?? TypeKeyOf(call.Receiver.Type);
        if (owner is not { Name.Length: > 0 } declaring)
        {
            return null;
        }

        foreach (var name in FieldNameCandidates(property))
        {
            if (lookup.FindInstanceFieldByName(declaring, name) is { Type: var found }
                && TypeKeyOf(found) is { Name.Length: > 0 } typed
                && !IsPrimitiveType(typed))
            {
                return (new SemanticExpression.Field(
                    new FieldKey(declaring, name),
                    call.Receiver,
                    false,
                    found,
                    call.Evidence), typed);
            }
        }

        var typedArgument = TypeKeyOf(call.Arguments[0].Type)
            ?? (!call.ParameterTypes.IsDefaultOrEmpty
                ? TypeKeyOf(call.ParameterTypes[0])
                : null);
        return typedArgument is { Name.Length: > 0 } argumentType && !IsPrimitiveType(argumentType)
            ? (new SemanticExpression.Field(
                new FieldKey(declaring, property),
                call.Receiver,
                false,
                call.Arguments[0].Type,
                call.Evidence), argumentType)
            : null;
    }

    private static TypeKey? FieldValueType(
        SemanticExpression target,
        IInstanceFieldLookup? lookup)
    {
        if (target is not SemanticExpression.Field field || lookup is null)
        {
            return null;
        }

        foreach (var name in FieldNameCandidates(field.Key.Name))
        {
            if (lookup.FindInstanceFieldByName(field.Key.DeclaringType, name) is { Type: var found }
                && TypeKeyOf(found) is { Name.Length: > 0 } typed
                && !IsPrimitiveType(typed))
            {
                return typed;
            }
        }

        return null;
    }

    /// <summary>
    /// 属性 <c>settings</c> 的 backing field 在 C# / Unity 里是
    /// <c>m_Settings</c>，IR 字段名经常还是属性名。
    /// </summary>
    private static IEnumerable<string> FieldNameCandidates(string name)
    {
        yield return name;
        yield return "m_" + name;
        if (name.Length > 0)
        {
            yield return "m_" + char.ToUpperInvariant(name[0]) + name[1..];
        }
    }

    private static SemanticExpression PeelCast(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is not SemanticExpression.Unary unary)
            {
                return current;
            }

            current = unary.Operand;
        }

        return current;
    }

    private static bool IsFrameLoad(SemanticExpression expression, int frameId) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments.Length: >= 1
        } load
        && load.Arguments[0] is SemanticExpression.Local local
        && local.Id == frameId;

    private static bool IsZeroFrameStore(StructuredStatement statement, int frameId)
    {
        if (statement is not StructuredStatement.Semantic { Statement: var semantic }
            || !TryStore(semantic, out _, out var arguments)
            || arguments.Length < 2)
        {
            return false;
        }

        var destIndex = SemanticConstants.TryInt64(arguments[^1], out _) && arguments.Length >= 3
            ? arguments.Length - 2
            : arguments.Length - 1;
        if (arguments[destIndex] is not SemanticExpression.Local { Id: var id } || id != frameId)
        {
            return false;
        }

        return arguments.Take(destIndex).All(value =>
            SemanticConstants.TryInt64(value, out var zero) && zero == 0);
    }

    private static StructuredStatement? TryFieldStore(
        StructuredStatement statement,
        int frameId,
        SemanticExpression.Local slot,
        TypeKey owner,
        IInstanceFieldLookup? lookup)
    {
        if (lookup is null
            || statement is not StructuredStatement.Semantic { Statement: var semantic }
            || !TryStore(semantic, out _, out var arguments)
            || arguments.Length < 2)
        {
            return null;
        }

        long offset = 0;
        var destIndex = arguments.Length - 1;
        if (SemanticConstants.TryInt64(arguments[^1], out offset) && arguments.Length >= 3)
        {
            destIndex = arguments.Length - 2;
        }

        if (arguments[destIndex] is not SemanticExpression.Local { Id: var id } || id != frameId)
        {
            return null;
        }

        if (lookup.FindInstanceField(owner, offset) is not { } binding)
        {
            return null;
        }

        var field = new SemanticExpression.Field(
            binding.Key,
            slot,
            false,
            binding.Type,
            semantic.Evidence);
        return new StructuredStatement.Semantic(
            new SemanticStatement.Assign(field, arguments[0], semantic.Evidence),
            statement.Evidence);
    }

    private static StructuredStatement RetargetFrameStore(
        StructuredStatement statement,
        int frameId,
        SemanticExpression.Local slot)
    {
        if (statement is not StructuredStatement.Semantic { Statement: var semantic } wrapped)
        {
            return statement;
        }

        return semantic switch
        {
            SemanticStatement.StoreIntrinsic store => wrapped with
            {
                Statement = store with
                {
                    Arguments = ReplaceFrame(store.Arguments, frameId, slot)
                }
            },
            SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic intrinsic
            } expression => wrapped with
            {
                Statement = expression with
                {
                    Value = intrinsic with
                    {
                        Arguments = ReplaceFrame(intrinsic.Arguments, frameId, slot)
                    }
                }
            },
            _ => statement
        };
    }

    private static ImmutableArray<SemanticExpression> ReplaceFrame(
        ImmutableArray<SemanticExpression> arguments,
        int frameId,
        SemanticExpression.Local slot)
    {
        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            if (builder[index] is SemanticExpression.Local { Id: var id } && id == frameId)
            {
                builder[index] = slot;
            }
        }

        return builder.ToImmutable();
    }

    private static bool IsPrimitiveType(TypeKey type) =>
        type.Namespace == "System"
        && type.Name is "Boolean" or "Byte" or "SByte" or "Char" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr"
            or "Single" or "Double" or "Void";

    private bool TryRewriteIf(
        StructuredStatement.If guard,
        SemanticExpression.Local frame,
        ref int nextLocal,
        out StructuredStatement.If cleaned,
        out SemanticExpression value,
        out TypeKey type)
    {
        cleaned = guard;
        value = null!;
        type = default;
        if (!TryRecover(guard.Then, frame, out var thenValue, out var thenBody, out var thenType))
        {
            return false;
        }

        thenBody = ReplaceBlock(thenBody, thenValue, frame.Id, thenType);

        // 只有真支把标量打到槽上（float.ToString 这类）时，假支不能挡整段。
        // 假支若也写了同一槽却收不回来，开槽还在用，整段不动。
        if (guard.Else is null || StructuredCompilerCheck.IsEmpty(guard.Else))
        {
            cleaned = new StructuredStatement.If(
                guard.Condition,
                thenBody,
                guard.Else,
                guard.Evidence);
            value = thenValue;
            type = thenType;
            return true;
        }

        if (!TryRecover(guard.Else, frame, out var elseValue, out var elseBody, out var elseType)
            || !SameSpillType(thenType, elseType, thenValue.Type, elseValue.Type))
        {
            if (ContainsStoreTo(guard.Else, frame.Id))
            {
                return false;
            }

            cleaned = new StructuredStatement.If(
                guard.Condition,
                thenBody,
                guard.Else,
                guard.Evidence);
            value = thenValue;
            type = thenType;
            return true;
        }

        elseBody = ReplaceBlock(elseBody, elseValue, frame.Id, elseType);
        type = thenType;
        if (StructuredEquality.Same(thenValue, elseValue))
        {
            value = thenValue;
            cleaned = new StructuredStatement.If(
                guard.Condition,
                thenBody,
                elseBody,
                guard.Evidence);
            return true;
        }

        var join = new SemanticExpression.Local(
            nextLocal++,
            null,
            thenValue.Type,
            guard.Evidence);
        value = join;
        cleaned = new StructuredStatement.If(
            guard.Condition,
            AppendAssign(thenBody, join, thenValue, guard.Evidence),
            AppendAssign(elseBody, join, elseValue, guard.Evidence),
            guard.Evidence);
        return true;
    }

    private bool TryRewriteLinear(
        IReadOnlyList<StructuredStatement> statements,
        int frameAt,
        SemanticExpression.Local frame,
        out List<StructuredStatement> rewritten,
        out int consumed)
    {
        rewritten = [];
        consumed = frameAt;
        var prefix = new List<StructuredStatement>();
        var along = new Dictionary<int, SemanticExpression>();
        SemanticExpression? recovered = null;
        TypeKey type = default;
        var dropped = false;
        for (var index = frameAt + 1; index < statements.Count; index++)
        {
            var statement = statements[index];
            if (statement is StructuredStatement.If
                or StructuredStatement.Switch
                or StructuredStatement.While
                or StructuredStatement.DoWhile
                or StructuredStatement.For
                or StructuredStatement.Try)
            {
                break;
            }

            RememberAssign(statement, along);
            if (IsStoreTo(statement, frame.Id))
            {
                if (TryPrincipal(statement, along, out var root, out var key))
                {
                    if (recovered is not null && !StructuredEquality.Same(recovered, root))
                    {
                        return false;
                    }

                    recovered = root;
                    type = key;
                }

                dropped = true;
                continue;
            }

            if (recovered is not null
                && dropped
                && ContainsSlotUse(
                    statement,
                    frame.Id,
                    TypeKeyOf(recovered.Type) ?? type))
            {
                rewritten.AddRange(prefix);
                rewritten.Add(ReplaceUses(
                    statement,
                    recovered,
                    frame.Id,
                    TypeKeyOf(recovered.Type) ?? type));
                for (var rest = index + 1; rest < statements.Count; rest++)
                {
                    rewritten.Add(statements[rest]);
                }

                consumed = statements.Count - 1;
                return true;
            }

            prefix.Add(statement);
        }

        return false;
    }

    private static bool TryRecover(
        StructuredStatement.Block block,
        SemanticExpression.Local frame,
        out SemanticExpression value,
        out StructuredStatement.Block cleaned,
        out TypeKey type)
    {
        value = null!;
        type = default;
        var along = new Dictionary<int, SemanticExpression>();
        var output = new List<StructuredStatement>(block.Statements.Length);
        SemanticExpression? recovered = null;
        var dropped = false;
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Block nested
                && TryRecover(nested, frame, out var inner, out var innerClean, out var innerType))
            {
                if (recovered is not null && !StructuredEquality.Same(recovered, inner))
                {
                    cleaned = block;
                    return false;
                }

                recovered = inner;
                type = innerType;
                dropped = true;
                output.Add(innerClean);
                continue;
            }

            RememberAssign(statement, along);
            if (IsStoreTo(statement, frame.Id))
            {
                if (TryPrincipal(statement, along, out var root, out var key))
                {
                    if (recovered is not null && !StructuredEquality.Same(recovered, root))
                    {
                        cleaned = block;
                        return false;
                    }

                    recovered = root;
                    type = key;
                }

                dropped = true;
                continue;
            }

            output.Add(statement);
        }

        cleaned = StructuredStatementFactory.Block(output);
        if (recovered is null || !dropped)
        {
            return false;
        }

        value = recovered;
        return true;
    }

    private int ReplaceFollowing(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        int frameId,
        SemanticExpression value,
        TypeKey type,
        List<StructuredStatement> output)
    {
        var replaced = false;
        var last = start - 1;
        for (var index = start; index < statements.Count; index++)
        {
            var statement = statements[index];
            last = index;
            if (!replaced && ContainsSlotUse(statement, frameId, type))
            {
                output.Add(ReplaceUses(statement, value, frameId, type));
                replaced = true;
                continue;
            }

            if (!replaced && StructuredContinuation.IsInvisible(statement))
            {
                output.Add(statement);
                continue;
            }

            output.Add(statement);
            if (replaced)
            {
                for (var rest = index + 1; rest < statements.Count; rest++)
                {
                    output.Add(statements[rest]);
                    last = rest;
                }

                break;
            }
        }

        return last;
    }

    private static StructuredStatement.Block AppendAssign(
        StructuredStatement.Block block,
        SemanticExpression.Local target,
        SemanticExpression value,
        EvidenceSet evidence)
    {
        var statements = block.Statements.ToList();
        statements.Add(new StructuredStatement.Semantic(
            new SemanticStatement.Assign(target, value, evidence),
            evidence));
        return StructuredStatementFactory.Block(statements);
    }

    private static void RememberAssign(
        StructuredStatement statement,
        Dictionary<int, SemanticExpression> along)
    {
        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                }
            }
            && Root(value, along) is { } root)
        {
            along[local.Id] = root;
        }
    }

    private static bool TryPrincipal(
        StructuredStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> along,
        out SemanticExpression root,
        out TypeKey type)
    {
        root = null!;
        type = default;
        if (!TryStoreValue(statement, out var stored))
        {
            return false;
        }

        var candidate = Root(stored, along);
        if (!IsSpillable(candidate.Type))
        {
            return false;
        }

        root = candidate;
        type = TypeKeyOf(candidate.Type) ?? default;
        return true;
    }

    private static SemanticExpression Root(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> along)
    {
        // 到达定义可以成环（循环拷贝），按局部号记走过的点，不要无界递归。
        var visiting = new HashSet<int>();
        while (true)
        {
            var current = Peel(expression);
            if (current is SemanticExpression.Local local
                && visiting.Add(local.Id)
                && along.TryGetValue(local.Id, out var bound))
            {
                // 定义是调用、分配或读内存：搬到读回处等于再求一次值（g4s OrderedDictionary.set_Item 的 TryGetValue 被调了两次），
                // 停在这个局部上——它的赋值还留在原处（Deref 停在分配 / 调用）。
                if (!Recomputable(Peel(bound)))
                {
                    return current;
                }

                expression = bound;
                continue;
            }

            if (current is SemanticExpression.Field { Receiver: { } receiver })
            {
                expression = receiver;
                continue;
            }

            return current;
        }
    }

    private static SemanticExpression Peel(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part" or "load.compound",
                Arguments: [var first, ..]
            } => Peel(first),
            SemanticExpression.Call
            {
                DisplayName: "load.compound_part" or "load.compound",
                Arguments: [var first, ..]
            } => Peel(first),
            SemanticExpression.Unary
            {
                Operator: "truncate" or "zero_extend" or "sign_extend"
                    or "int_convert" or "uint_convert" or "cast",
                Operand: var operand
            } => Peel(operand),
            _ => expression
        };

    private static bool IsPrologueNoise(StructuredStatement statement) =>
        StructuredContinuation.IsInvisible(statement)
        || statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign { Value: var value }
        }
        && (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized"
            }
            || value is SemanticExpression.Constant { Value: null });

    private static bool Reads(StructuredStatement statement, int id) =>
        StructuredExpressionWalk.All(statement).Any(expression => expression is SemanticExpression.Local local && local.Id == id);

    private static bool TryFrame(StructuredStatement statement, out SemanticExpression.Local frame)
    {
        frame = null!;
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                }
            }
            || !FramePointerAddressFolding.IsLostStackAllocation(value))
        {
            return false;
        }

        frame = local;
        return true;
    }

    private static bool IsStoreTo(StructuredStatement statement, int frameId) =>
        statement is StructuredStatement.Semantic { Statement: var semantic }
        && TryStore(semantic, out _, out var arguments)
        && arguments.Any(argument =>
            argument is SemanticExpression.Local local && local.Id == frameId);

    private static bool ContainsStoreTo(StructuredStatement statement, int frameId) =>
        statement switch
        {
            StructuredStatement.Semantic => IsStoreTo(statement, frameId),
            StructuredStatement.Block block =>
                block.Statements.Any(item => ContainsStoreTo(item, frameId)),
            StructuredStatement.If conditional =>
                ContainsStoreTo(conditional.Then, frameId)
                || (conditional.Else is { } otherwise
                    && ContainsStoreTo(otherwise, frameId)),
            StructuredStatement.While loop => ContainsStoreTo(loop.Body, frameId),
            StructuredStatement.DoWhile loop => ContainsStoreTo(loop.Body, frameId),
            StructuredStatement.For loop => ContainsStoreTo(loop.Body, frameId),
            StructuredStatement.Switch selection =>
                selection.Cases.Any(item => ContainsStoreTo(item.Body, frameId))
                || ContainsStoreTo(selection.Default, frameId),
            StructuredStatement.Try guarded =>
                ContainsStoreTo(guarded.Body, frameId)
                || ContainsStoreTo(guarded.Handler, frameId),
            _ => false
        };

    private static bool TryStoreValue(StructuredStatement statement, out SemanticExpression value)
    {
        value = null!;
        if (statement is not StructuredStatement.Semantic { Statement: var semantic }
            || !TryStore(semantic, out _, out var arguments)
            || arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        value = arguments[0];
        return true;
    }

    private static bool TryStore(
        SemanticStatement statement,
        out string name,
        out ImmutableArray<SemanticExpression> arguments)
    {
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic store:
                name = store.Name;
                arguments = store.Arguments;
                return name.StartsWith("store.", StringComparison.Ordinal);
            case SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic intrinsic
            } when intrinsic.Name.StartsWith("store.", StringComparison.Ordinal):
                name = intrinsic.Name;
                arguments = intrinsic.Arguments;
                return true;
            case SemanticStatement.Expression
            {
                Value: SemanticExpression.Call { DisplayName: { } display } call
            } when display.StartsWith("store.", StringComparison.Ordinal):
                name = display;
                arguments = call.Arguments;
                return true;
            default:
                name = "";
                arguments = [];
                return false;
        }
    }

    private bool ContainsSlotUse(
        StructuredStatement statement,
        int frameId,
        TypeKey type)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: var semantic }:
                foreach (var expression in SemanticExpressionWalk.All(semantic))
                {
                    if (IsSlotUse(expression, frameId, type))
                    {
                        return true;
                    }
                }

                return false;
            case StructuredStatement.If conditional:
                return ContainsSlotUse(conditional.Then, frameId, type)
                    || (conditional.Else is { } otherwise
                        && ContainsSlotUse(otherwise, frameId, type));
            case StructuredStatement.Block nested:
                return nested.Statements.Any(item => ContainsSlotUse(item, frameId, type));
            default:
                return false;
        }
    }

    private bool IsSlotUse(SemanticExpression expression, int frameId, TypeKey type)
    {
        if (IsEmptySlot(expression) && SlotTypeFits(expression.Type, type))
        {
            return true;
        }

        if (expression is SemanticExpression.Local local
            && !_written.Contains(local.Id)
            && SlotTypeFits(local.Type, type)
            && IsValueType(local.Type))
        {
            return true;
        }

        if (frameId < 0)
        {
            return false;
        }

        return expression switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "FromPointer" or "from.pointer",
                Arguments: [SemanticExpression.Local slot, ..]
            } => slot.Id == frameId,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: { } name,
                Arguments: [SemanticExpression.Local slot, ..]
            } when name.StartsWith("load.", StringComparison.Ordinal) =>
                slot.Id == frameId,
            _ => IsFrameAddress(expression, frameId)
        };
    }

    /// <summary>
    /// 值类型实例方法的 <c>this</c> 是槽地址：<c>frame</c> 或 <c>frame + off</c>。
    /// AAPCS64 / il2cpp 2020–6000 都是指针，不是把标量放进寄存器当接收者。
    /// </summary>
    private static bool IsFrameAddress(SemanticExpression expression, int frameId) =>
        expression switch
        {
            SemanticExpression.Local local => local.Id == frameId,
            SemanticExpression.Binary { Operator: "+" or "add" } binary =>
                (IsFrameLocal(binary.Left, frameId) && IsConstantOffset(binary.Right))
                || (IsFrameLocal(binary.Right, frameId) && IsConstantOffset(binary.Left)),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments: [var left, var right, ..]
            } =>
                (IsFrameLocal(left, frameId) && IsConstantOffset(right))
                || (IsFrameLocal(right, frameId) && IsConstantOffset(left)),
            _ => false
        };

    private static bool IsFrameLocal(SemanticExpression expression, int frameId) =>
        expression is SemanticExpression.Local local && local.Id == frameId;

    private static bool IsConstantOffset(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out _);

    /// <summary>在别处再写一遍还是同一个值：局部、形参、常数、它们上的字段读。</summary>
    private static bool Recomputable(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.Field { Receiver: { } receiver } => Recomputable(Peel(receiver)),
            _ => false
        };

    /// <summary>
    /// 按 default(T) / 未绑定的值读回来的槽。<c>Uninitialized()</c> 不算：那是结构化给汇合前声明的局部放的占位（「这里还没有值」），
    /// 不是一次读——以前把 <c>x0 = Uninitialized()</c> 当成读回，换成了存进槽里的调用（重复调用）。
    /// </summary>
    private static bool IsEmptySlot(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
        || SemanticAbi.IsPlaceholder(expression)
        || expression is SemanticExpression.Unknown
        || expression is SemanticExpression.NewObject { Arguments: { Length: 0 } };

    private static bool SlotTypeFits(TypeConstraint expressionType, TypeKey spilled) =>
        TypeKeyOf(expressionType) is { } typed
            ? TypeKey.SameDefinition(typed, spilled)
            : expressionType is TypeConstraint.Unknown;

    private StructuredStatement ReplaceUses(
        StructuredStatement statement,
        SemanticExpression value,
        int frameId,
        TypeKey type) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = ReplaceSemantic(semantic.Statement, value, frameId, type)
            },
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                ReplaceBlock(conditional.Then, value, frameId, type),
                conditional.Else is { } otherwise
                    ? ReplaceBlock(otherwise, value, frameId, type)
                    : null,
                conditional.Evidence),
            StructuredStatement.Block nested => ReplaceBlock(nested, value, frameId, type),
            _ => statement
        };

    private StructuredStatement.Block ReplaceBlock(
        StructuredStatement.Block block,
        SemanticExpression value,
        int frameId,
        TypeKey type) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(item => ReplaceUses(item, value, frameId, type)));

    private SemanticStatement ReplaceSemantic(
        SemanticStatement statement,
        SemanticExpression value,
        int frameId,
        TypeKey type) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = ReplaceExpression(assign.Value, value, frameId, type)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = ReplaceExpression(expression.Value, value, frameId, type)
            },
            SemanticStatement.Return { Value: { } returned } result => result with
            {
                Value = ReplaceExpression(returned, value, frameId, type)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = ReplaceExpression(thrown.Value, value, frameId, type)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = [.. store.Arguments.Select(item =>
                    ReplaceExpression(item, value, frameId, type))]
            },
            _ => statement
        };

    private SemanticExpression ReplaceExpression(
        SemanticExpression expression,
        SemanticExpression value,
        int frameId,
        TypeKey type)
    {
        if (IsSlotUse(expression, frameId, type))
        {
            return value;
        }

        return expression switch
        {
            // 交给指针形参（metadata 的 ELEMENT_TYPE_PTR）的槽地址就是实参本身（`GetUIntBytes((byte*)&value)`），不是按值传的那颗值：
            // 不换。换成值会把地址写成值（BitConverterLE.GetBytes 的 `GetUIntBytes((byte*)value)`，静默错码）；
            // 留着，槽基址还有人读，这一处整个不改（见 RewriteBlock）。
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? ReplaceExpression(receiver, value, frameId, type)
                    : null,
                Arguments = [.. call.Arguments.Select((item, index) =>
                    !call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length && call.ParameterTypes[index] is TypeConstraint.NativePointer
                        ? item
                        : ReplaceExpression(item, value, frameId, type))]
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = ReplaceExpression(binary.Left, value, frameId, type),
                Right = ReplaceExpression(binary.Right, value, frameId, type)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = ReplaceExpression(unary.Operand, value, frameId, type)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = [.. created.Arguments.Select(item =>
                    ReplaceExpression(item, value, frameId, type))]
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = [.. intrinsic.Arguments.Select(item =>
                    ReplaceExpression(item, value, frameId, type))]
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? ReplaceExpression(receiver, value, frameId, type)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = ReplaceExpression(element.Array, value, frameId, type),
                Index = ReplaceExpression(element.Index, value, frameId, type),
                Second = element.Second is { } trailing ? ReplaceExpression(trailing, value, frameId, type) : null
            },
            _ => expression
        };
    }

    private static bool IsValueType(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue or TypeConstraint.Enum;

    /// <summary>
    /// 打到栈槽再按地址调用实例方法的，除了用户结构体，还包括
    /// <c>float</c> / <c>int</c> 这类 BCL 值类型（<c>ToString</c> / <c>GetHashCode</c>）。
    /// </summary>
    private static bool IsSpillable(TypeConstraint type) =>
        IsValueType(type)
        || type is TypeConstraint.Float
        || type is TypeConstraint.Integer;

    private static bool SameSpillType(
        TypeKey leftKey,
        TypeKey rightKey,
        TypeConstraint left,
        TypeConstraint right)
    {
        if (!string.IsNullOrEmpty(leftKey.Name) && !string.IsNullOrEmpty(rightKey.Name))
        {
            return TypeKey.SameDefinition(leftKey, rightKey);
        }

        return (left, right) switch
        {
            (TypeConstraint.Float leftFloat, TypeConstraint.Float rightFloat) =>
                leftFloat.Width == rightFloat.Width,
            (TypeConstraint.Integer leftInt, TypeConstraint.Integer rightInt) =>
                leftInt.Width == rightInt.Width,
            _ => false
        };
    }

    private static TypeKey? TypeKeyOf(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedValue managed => managed.Type,
            TypeConstraint.ManagedReference reference => reference.Type,
            TypeConstraint.Enum enumeration => enumeration.Type,
            _ => null
        };

    private static void CollectWritten(StructuredStatement statement, HashSet<int> written)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: var value
                }
            } when !IsCompilerInit(value):
                written.Add(local.Id);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectWritten(child, written);
                }

                break;
            case StructuredStatement.If conditional:
                CollectWritten(conditional.Then, written);
                if (conditional.Else is { } otherwise)
                {
                    CollectWritten(otherwise, written);
                }

                break;
            case StructuredStatement.While loop:
                CollectWritten(loop.Body, written);
                break;
            case StructuredStatement.DoWhile loop:
                CollectWritten(loop.Body, written);
                break;
            case StructuredStatement.For loop:
                CollectWritten(loop.Body, written);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectWritten(item.Body, written);
                }

                CollectWritten(selection.Default, written);
                break;
            case StructuredStatement.Try guarded:
                CollectWritten(guarded.Body, written);
                CollectWritten(guarded.Handler, written);
                break;
        }
    }

    private static bool IsCompilerInit(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
        || value is SemanticExpression.Constant { Value: null }
        || SemanticAbi.IsPlaceholder(value);

    private static int NextLocalId(StructuredStatement statement) =>
        StructuredLocalNumbering.NextOuterId(
            StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Select(local => local.Id));

    private static void CollectLocalIds(StructuredStatement statement, ref int max)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: var semantic }:
                foreach (var expression in SemanticExpressionWalk.All(semantic))
                {
                    if (expression is SemanticExpression.Local local && local.Id > max)
                    {
                        max = local.Id;
                    }
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectLocalIds(child, ref max);
                }

                break;
            case StructuredStatement.If conditional:
                CollectLocalIds(conditional.Then, ref max);
                if (conditional.Else is { } otherwise)
                {
                    CollectLocalIds(otherwise, ref max);
                }

                break;
            case StructuredStatement.While loop:
                CollectLocalIds(loop.Body, ref max);
                break;
            case StructuredStatement.DoWhile loop:
                CollectLocalIds(loop.Body, ref max);
                break;
            case StructuredStatement.For loop:
                CollectLocalIds(loop.Body, ref max);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectLocalIds(item.Body, ref max);
                }

                CollectLocalIds(selection.Default, ref max);
                break;
            case StructuredStatement.Try guarded:
                CollectLocalIds(guarded.Body, ref max);
                CollectLocalIds(guarded.Handler, ref max);
                break;
        }
    }
}
