using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Structuring;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Fgs;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class BoxingFacts
{
    // A bound Box consumes only the class and the data address. An unbound
    // helper has no ABI proof that any extra register can be ignored.
    internal static bool HasTwoOperands(SemanticExpression.RuntimeIntrinsic call) =>
        HasOperands(call, RuntimeOperation.Box, 2);

    internal static bool HasOperands(SemanticExpression.RuntimeIntrinsic call, RuntimeOperation operation, int count)
    {
        if (call.Arguments.Length < count || call.Operation is { } bound && bound != operation
            || call is not {
            MarksReference: false, AccessWidth: 0, IsSlotAddress: false, Access: null,
            StructureReturn: null, CallsResolvedMethod: false, IsTailCall: false,
            UsageMethod: null, UsageField: null, UsageType: null }) return false;
        if (call.Operation is null)
            return call.Arguments.Length == count && call.FloatRegisters.IsDefaultOrEmpty;
        for (int i = count; i < call.Arguments.Length; i++)
            if (!IsRegisterValue(call.Arguments[i])) return false;
        if (!call.FloatRegisters.IsDefaultOrEmpty)
            foreach (var register in call.FloatRegisters)
                if (!IsRegisterValue(register)) return false;
        return true;
    }

    private static bool IsRegisterValue(SemanticExpression value) =>
        value is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant;

    internal static bool PlainUnbox(SemanticExpression.RuntimeIntrinsic call) =>
        call is { Operation: RuntimeOperation.Unbox, MarksReference: false, AccessWidth: 0 }
        && FgsProtocolLifter.IsPlain(call with { Operation = null, DirectCallSite = null });

    internal static bool CanDiscard(SemanticExpression.RuntimeIntrinsic call, bool consumed)
    {
        if (call.Operation == RuntimeOperation.Box)
        {
            if (!HasTwoOperands(call)) return false;
        }
        else if (!PlainUnbox(call) || call.Arguments.Length != 1 && !(consumed && call.Arguments.Length == 2))
            return false;
        foreach (var arg in call.Arguments)
            if (!IsRegisterValue(arg) && !(arg is SemanticExpression.RuntimeIntrinsic literal && IsToken(literal)))
                return false;
        return true;
    }

    internal static bool HasPureSlotOperands(
        SemanticExpression.RuntimeIntrinsic token,
        int expectedBytes = 0,
        bool allowRegisterPage = true) =>
        !token.MarksReference
        && token.ArgumentRegisters.IsDefaultOrEmpty
        && !FrameByteIntervals.IsVolatileOrAcquireLoad(token)
        && (token.AccessWidth == 0
            || (expectedBytes == 0 ? token.AccessWidth is 4 or 8 : token.AccessWidth == expectedBytes))
        && FgsProtocolLifter.IsPlain(token.UsageMethod is null && token.UsageField is null && token.UsageType is null
            ? token
            : token with { UsageMethod = null, UsageField = null, UsageType = null })
        && (token.Arguments.IsDefaultOrEmpty
            || (!token.IsSlotAddress
                && token.Arguments.Length <= 2
                && (token.Arguments.Length == 2 && IsPureRgctxTableRead(token.Arguments[0], 0)
                        && SemanticConstants.TryInt64(token.Arguments[1], out _)
                    || (allowRegisterPage && token.Arguments.Length == 2
                        ? (token.Arguments[0] is SemanticExpression.Constant
                            || token.Arguments[0] is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef })
                          && SemanticConstants.TryInt64(token.Arguments[1], out _)
                        : token.Arguments.All(arg => SemanticConstants.TryInt64(arg, out _))))));

    private static bool IsPureRgctxTableRead(SemanticExpression expression, int depth)
    {
        if (depth > 4)
        {
            return false;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "runtime.methodinfo",
                Arguments.IsDefaultOrEmpty: true,
                MarksReference: false,
                AccessWidth: 0
            } info)
        {
            return FgsProtocolLifter.IsPlain(info);
        }

        return expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var basis, var disp],
                MarksReference: false,
                AccessWidth: 0 or 8
            } load
            && FgsProtocolLifter.IsPlain(load)
            && !FrameByteIntervals.IsVolatileOrAcquireLoad(load)
            && SemanticConstants.TryInt64(disp, out var offset)
            && offset >= 0
            && IsPureRgctxTableRead(basis, depth + 1);
    }

    internal static bool IsToken(SemanticExpression.RuntimeIntrinsic token) =>
        HasPureSlotOperands(token, expectedBytes: 8, allowRegisterPage: true)
        && FactDbVirtualDispatchResolver.TryParseTypeUsageName(token.Name, out _, out _);

    internal static bool IsNullable(TypeKey type) =>
        type is { Namespace: "System", Name: "Nullable`1" or "Nullable", Arguments: [_] }
        && TypeKey.IsCoreLibAssembly(type.Assembly);

    internal static TypeKey? TypeOf(SemanticExpression.RuntimeIntrinsic token) =>
        IsToken(token) ? MetadataIdentity(token) : null;

    internal static bool AcceptsField(TypeConstraint field, TypeConstraint payload, IInstanceFieldLookup lookup, TypeKey? context)
    {
        if (field is TypeConstraint.ManagedValue value && payload is TypeConstraint.ManagedValue held)
            return SharedStorageFacts.Same(value.Type, held.Type, null);
        if (field is not TypeConstraint.ManagedReference { Type: { } target }
            || payload is not TypeConstraint.ManagedReference { Type: { } source }) return false;
        return SharedStorageFacts.Same(source, target, null)
            || lookup.IsAssignableTo(source, target, context) == true;
    }

    internal static SemanticExpression? LeadingValue(SemanticExpression value, TypeKey target,
        IInstanceFieldLookup? lookup, TypeKey? context)
    {
        if (lookup is null || value is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field)
            || value.Type is not TypeConstraint.ManagedValue) return null;
        var seen = new HashSet<TypeKey>();
        while (value.Type is TypeConstraint.ManagedValue { Type: var owner } && seen.Add(owner))
        {
            if (SharedStorageFacts.Same(owner, target, null)) return value;
            if (lookup.ValueTypeInstanceFields(owner, context) is not { IsDefaultOrEmpty: false } fields) break;
            ValueTypeField? leading = null;
            foreach (var member in fields)
            {
                if (member.Offset != 0) continue;
                if (leading is not null || member.Type is not TypeConstraint.ManagedValue
                    || Reconcile(owner, member.Key.DeclaringType) is null) return null;
                leading = member;
            }
            if (leading is not { } field) break;
            value = new SemanticExpression.Field(field.Key, value, false, field.Type, value.Evidence);
        }
        return null;
    }

    internal static SemanticExpression.NewObject? ConstructField(TypeKey owner, ValueTypeField field,
        SemanticExpression argument, IInstanceFieldLookup lookup, TypeKey? context)
    {
        if (Reconcile(owner, field.Key.DeclaringType) is null) return null;
        var evidence = argument.Evidence;
        var type = new TypeConstraint.ManagedValue(owner, evidence);
        var readOnly = (lookup as IInitOnlyFieldLookup)?.IsInitOnly(field.Key);
        var accessible = context is { } site && lookup is IInlinedAccessorPolicy policy
            ? policy.CanAccessFieldDirectly(field.Key, site, type) : (bool?)null;
        var created = new SemanticExpression.NewObject(owner, [argument], type, evidence, [field.Type]);
        if ((readOnly != false || accessible != true)
            && lookup is ITrivialConstructorLookup constructors
            && constructors.TrivialConstructorFields(owner, 1) is [var member]
            && member.Name == field.Key.Name
            && (member.Token is null || field.Key.Token is null || member.Token == field.Key.Token)
            && Reconcile(owner, member.DeclaringType) is not null
            && (context is not { } caller || lookup is not IConstructorSignatureLookup signatures
                || signatures.CanCallUniqueConstructorDirectly(owner, 1, caller)))
            return created;
        return readOnly == true || accessible == false ? null : created with { Members = [field.Key] };
    }

    // 查询元数据本身的身份，不保证槽地址可当值使用，也不授权移除读取或副作用。
    internal static TypeKey? MetadataIdentity(SemanticExpression.RuntimeIntrinsic token)
    {
        if (FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(token, out _)) return null;
        var direct = token.Type switch
        {
            TypeConstraint.ManagedReference reference => reference.Type,
            TypeConstraint.ManagedValue value => value.Type,
            _ => null
        };
        if (!FactDbVirtualDispatchResolver.TryParseTypeUsageName(token.Name, out var assembly, out var name)
            || FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, name) is not { } printed) return null;
        if (token.UsageType is { } usage)
        {
            if (Reconcile(usage, printed) is not { } agreed) return null;
            printed = agreed;
        }
        if (direct is not { } key
            || key is { Namespace: "Il2Cpp", Name: "TypeInfo" }
            || key is { Namespace: "System", Name: "Type" or "Object" }
                && (string.IsNullOrEmpty(key.Assembly) || TypeKey.IsCoreLibAssembly(key.Assembly)))
            return PrintedGenericTypeKeys.Normalize(printed);
        return Reconcile(key, printed);
    }

    // A spelling can omit the assembly and the argument list of a definition.
    // Neither source can override a conflicting identity from the other.
    internal static TypeKey? Reconcile(TypeKey key, TypeKey printed)
    {
        key = PrintedGenericTypeKeys.Normalize(key);
        printed = PrintedGenericTypeKeys.Normalize(printed);
        if (!string.IsNullOrEmpty(key.Assembly) && !string.IsNullOrEmpty(printed.Assembly)
            && !TypeKey.SameAssemblyOrCoreLib(key.Assembly, printed.Assembly)) return null;
        if (key.FullName != printed.FullName && !TypeKey.SameDefinition(key, printed)) return null;
        var assembly = string.IsNullOrEmpty(key.Assembly) ? printed.Assembly : key.Assembly;
        if (!key.IsConstructed && printed.IsConstructed)
            return TypeKey.SameDefinition(key, printed) ? printed with { Assembly = assembly } : null;
        if (!printed.IsConstructed) return key with { Assembly = assembly };
        if (key.Arguments.Length != printed.Arguments.Length) return null;
        var args = key.Arguments;
        for (int i = 0; i < args.Length; i++)
        {
            if (Reconcile(args[i], printed.Arguments[i]) is not { } agreed) return null;
            if (args[i] != agreed) args = args.SetItem(i, agreed);
        }
        return key with { Assembly = assembly, GenericArguments = args };
    }

    /// <summary>
    /// <c>il2cpp_codegen_would_box_to_non_null(klass, objBuffer)</c>（§4.4 #5 relocated）：
    /// 值类型恒为真，可空值类型看 <c>HasValue</c>，引用类型看缓冲里的指针。
    /// </summary>
    internal static SemanticMethod FoldWouldBoxProbes(SemanticMethod method, string coreLib, ref int folded)
    {
        if (!method.Blocks.Any(b => b.Statements.Any(s => s is SemanticStatement.ConditionalBranch branch
                && TryBoolProbe(branch.Condition, out _, out _)))) return method;
        var assignments = SemanticDefinitions.Collect(method);
        var probes = new Dictionary<int, (SemanticExpression TypeToken, SemanticExpression Buffer)>();
        foreach (var (id, definition) in assignments)
        {
            if (definition is SemanticExpression.RuntimeIntrinsic call
                && TryWouldBox(call, assignments, out var token, out var buffer))
                probes.Add(id, (token, buffer));
        }

        if (probes.Count == 0)
        {
            return method;
        }

        var uses = new Dictionary<int, int>();
        var other = SemanticDefUse.ReadBeforeDefinition(method, probes.Keys.ToHashSet());
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.ConditionalBranch branch
                && TryBoolProbe(branch.Condition, out var probed, out _)
                && probes.ContainsKey(probed))
            {
                uses[probed] = uses.GetValueOrDefault(probed) + 1;
                continue;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local defined }
                && probes.ContainsKey(defined.Id))
            {
                NoteOtherProbeLocals(statement, defined.Id, probes, other);
                continue;
            }

            NoteOtherProbeLocals(statement, excluded: null, probes, other);
        }

        foreach (var id in probes.Keys.Where(id => other.Contains(id) || !uses.ContainsKey(id)).ToArray())
            probes.Remove(id);

        if (probes.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var statement = block.Statements[i];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign
                    && probes.TryGetValue(local.Id, out var definition))
                {
                    if (uses[local.Id] == 1 && i + 1 < block.Statements.Length
                        && block.Statements[i + 1] is SemanticStatement.ConditionalBranch adjacent
                        && TryBoolProbe(adjacent.Condition, out var next, out var inverted) && next == local.Id)
                    {
                        statements.Add(adjacent with
                        {
                            Condition = BuildNullProbe(definition.TypeToken, definition.Buffer, inverted, assign.Evidence, coreLib)
                        });
                        i++;
                    }
                    else
                    {
                        var test = BuildNullProbe(definition.TypeToken, definition.Buffer, false, assign.Evidence, coreLib);
                        statements.Add(assign with { Target = local with { Type = test.Type }, Value = test });
                    }
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch branch
                    && TryBoolProbe(branch.Condition, out var probed, out var nullWhenTrue)
                    && probes.ContainsKey(probed))
                {
                    var type = new TypeConstraint.Integer(1, Signedness.Unsigned, branch.Evidence);
                    var flag = SemanticExpressionWalk.Evaluated(branch.Condition).OfType<SemanticExpression.Local>()
                        .First(l => l.Id == probed) with { Type = type };
                    statements.Add(branch with
                    {
                        Condition = nullWhenTrue ? new SemanticExpression.Unary("!", flag, type, branch.Evidence) : flag
                    });
                    folded++;
                    changed = true;
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static void NoteOtherProbeLocals(
        SemanticStatement statement,
        int? excluded,
        Dictionary<int, (SemanticExpression TypeToken, SemanticExpression Buffer)> probes,
        HashSet<int> other)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Local local
                && local.Id != excluded
                && probes.ContainsKey(local.Id))
            {
                other.Add(local.Id);
            }
        }
    }

    private static bool TryWouldBox(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression typeToken,
        out SemanticExpression buffer)
    {
        typeToken = default!;
        buffer = default!;
        if (call.Name is not ("call.unknown" or "box")
            || call.Operation is not null
            || call.StructureReturn is not null
            || call.Arguments.Length != 2
            || !IsWouldBoxTypeToken(SemanticDefinitions.Deref(call.Arguments[0], definitions))
            || EvaluationEffects.AnyObservable(call.Arguments[1]))
        {
            return false;
        }

        typeToken = SemanticDefinitions.Deref(call.Arguments[0], definitions);
        buffer = call.Arguments[1];
        return true;
    }

    private static bool IsWouldBoxTypeToken(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.type", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("metadata.candidate:", StringComparison.Ordinal)
            || intrinsic.Name is "typeof");

    private static bool TryBoolProbe(
        SemanticExpression condition,
        out int local,
        out bool nullWhenTrue)
    {
        local = 0;
        nullWhenTrue = false;
        condition = ConditionCodeFolding.NormalizeBitTest(condition) ?? condition;
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } compare)
        {
            return false;
        }

        if (IsProbeSmallInt(compare.Right, 0) && TryProbeFlag(compare.Left, out local))
        {
            nullWhenTrue = compare.Operator == "==";
            return true;
        }

        if (IsProbeSmallInt(compare.Left, 0) && TryProbeFlag(compare.Right, out local))
        {
            nullWhenTrue = compare.Operator == "==";
            return true;
        }

        return false;
    }

    private static bool TryProbeFlag(SemanticExpression expression, out int local)
    {
        local = 0;
        if (expression is SemanticExpression.Unary { Operator: "truncate" or "cast" } unary)
        {
            expression = unary.Operand;
        }

        if (expression is SemanticExpression.Local direct)
        {
            local = direct.Id;
            return true;
        }

        if (expression is not SemanticExpression.Binary { Operator: "&" } mask)
        {
            return false;
        }

        if (IsProbeSmallInt(mask.Right, 1) && mask.Left is SemanticExpression.Local left)
        {
            local = left.Id;
            return true;
        }

        if (IsProbeSmallInt(mask.Left, 1) && mask.Right is SemanticExpression.Local right)
        {
            local = right.Id;
            return true;
        }

        return false;
    }

    private static bool IsProbeSmallInt(SemanticExpression expression, int expected) =>
        expression is SemanticExpression.Constant { Value: var value }
        && value switch
        {
            byte number => number == expected,
            sbyte number => number == expected,
            short number => number == expected,
            ushort number => number == expected,
            int number => number == expected,
            uint number => number == expected,
            long number => number == expected,
            ulong number => number == (ulong)expected,
            _ => false
        };

    private static SemanticExpression BuildNullProbe(
        SemanticExpression typeToken,
        SemanticExpression buffer,
        bool nullWhenTrue,
        EvidenceSet evidence,
        string coreLib)
    {
        var resolvedCoreLib = string.IsNullOrWhiteSpace(coreLib) ? "mscorlib.dll" : coreLib;
        var objectType = new TypeConstraint.ManagedReference(new TypeKey(resolvedCoreLib, "System", "Object"), evidence);
        if (typeToken is SemanticExpression.RuntimeIntrinsic token
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(token.Name, out _, out var fullName)
            && IsKnownNonNullablePrimitive(fullName))
        {
            return new SemanticExpression.Constant(
                !nullWhenTrue,
                new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                evidence);
        }

        var loaded = new SemanticExpression.RuntimeIntrinsic(
            "load.unknown",
            [buffer],
            new TypeConstraint.Unknown(evidence),
            evidence);
        var nullConstant = new SemanticExpression.Constant(null, objectType, evidence);
        return new SemanticExpression.Binary(
            nullWhenTrue ? "==" : "!=",
            loaded,
            nullConstant,
            new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            evidence);
    }

    private static bool IsKnownNonNullablePrimitive(string fullName) =>
        fullName is "System.Boolean" or "System.Byte" or "System.SByte"
            or "System.Int16" or "System.UInt16" or "System.Char"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
            or "System.Single" or "System.Double" or "System.Decimal"
            or "System.IntPtr" or "System.UIntPtr";

    internal static (SemanticMethod Method, int Folded) SolveBoxedInstanceCalls(SemanticMethod method) =>
        BoxedInstanceCallSolver.Apply(method);

    internal static (SemanticMethod Method, int Folded) SolveValueBoxes(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        JumpTableRegistry? jumpTables = null) =>
        ValueBoxSolver.Apply(method, layout, jumpTables);

    internal static (SemanticMethod Method, int Folded) FoldRecoveredPayloads(
        SemanticMethod method,
        IInstanceFieldLookup? lookup) =>
        ValueBoxSolver.FoldRecoveredPayloads(method, lookup);

    internal static (SemanticMethod Method, int Folded) FoldBoxedEnumNewObjects(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        var folded = 0;
        var updated = ValueBoxSolver.FoldBoxedEnumNewObjects(method, lookup, ref folded);
        return folded == 0 ? (method, 0) : (updated, folded);
    }

    private static class BoxedInstanceCallSolver
    {
    private static readonly HashSet<string> ObjectMethods = new(StringComparer.Ordinal)
    {
        "ToString",
        "GetHashCode",
        "Equals",
        "GetType"
    };

    private static bool SupportsBoxedCallArity(string methodName, int userArgCount) =>
        methodName switch
        {
            "GetHashCode" or "GetType" => userArgCount == 0,
            "Equals" => userArgCount == 1,
            "ToString" => userArgCount <= 2,
            _ => false
        };

    private static readonly TypeKey SystemObject = new("mscorlib.dll", "System", "Object");

    internal static (SemanticMethod Method, int Folded) Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assignments = SingleAssignments(method);
        var nextLocal = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(-1)
            .Max() + 1;
        var boxes = CollectBoxes(method, assignments, ref nextLocal);
        if (boxes.Count == 0)
        {
            return (method, 0);
        }

        var consumed = new HashSet<(int BlockId, int Index)>();
        var deferredWrites = new List<DeferredBoxWrite>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method);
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
                    block,
                    index,
                    assignments,
                    boxes,
                    consumed,
                    deferredWrites,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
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

        if (folded == 0)
        {
            return (method, 0);
        }

        var replacedByDeferred = deferredWrites
            .Where(write => write.ReplaceStatement)
            .Select(write => (write.BlockId, write.StatementIndex))
            .ToHashSet();
        foreach (var site in boxes.Where(site => !site.MergedPayloads.IsDefaultOrEmpty && consumed.Contains((site.BlockId, site.StoreIndex))))
        {
            foreach (var (blockId, index, value) in site.MergedPayloads)
            {
                if (replacedByDeferred.Contains((blockId, index)))
                {
                    continue;
                }

                var block = rewritten.GetValueOrDefault(blockId, blocks[blockId]);
                rewritten[blockId] = block with
                {
                    Statements = block.Statements.SetItem(index, new SemanticStatement.Assign((SemanticExpression.Local)site.Payload!, value, block.Statements[index].Evidence))
                };
            }
        }

        if (deferredWrites.Count > 0)
        {
            return (
                FinalizeBlocks(method, rewritten, blocks, deferredWrites, consumed),
                folded);
        }

        var replaced = SemanticReachability.KeepReachable(method, rewritten);
        return (
            StripConsumedStores(replaced, consumed),
            folded);
    }

    private readonly record struct BoxSlot(int BaseId, long Offset);

    private sealed record DeferredBoxWrite(
        int BlockId,
        int StatementIndex,
        bool ReplaceStatement,
        SemanticStatement Statement);

    private sealed record BoxedCallMatch(
        SemanticExpression Receiver,
        TypeKey DeclaringType,
        CallDispatch Dispatch,
        IReadOnlyList<BoxSite> Sites,
        (int BlockId, int Index)? ExtraConsumedStore = null,
        IReadOnlyList<DeferredBoxWrite>? DeferredWrites = null);

    private sealed record BoxSite(
        BoxSlot Slot,
        TypeKey Type,
        int BlockId,
        int StoreIndex,
        SemanticExpression? Payload,
        int? PayloadIndex,
        ImmutableArray<(int BlockId, int Index, SemanticExpression Value)> MergedPayloads = default);

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyList<BoxSite> boxes,
        HashSet<(int BlockId, int Index)> consumed,
        List<DeferredBoxWrite> deferredWrites,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        ref int nextLocal,
        ref int folded)
    {
        return statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(
                    assign.Value,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    consumed,
                    deferredWrites,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(
                    expression.Value,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    consumed,
                    deferredWrites,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = Rewrite(
                        value,
                        block,
                        statementIndex,
                        assignments,
                        boxes,
                        consumed,
                        deferredWrites,
                        method,
                        blocks,
                        predecessors,
                        ref nextLocal,
                        ref folded)
                },
            _ => statement
        };
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyList<BoxSite> boxes,
        HashSet<(int BlockId, int Index)> consumed,
        List<DeferredBoxWrite> deferredWrites,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        ref int nextLocal,
        ref int folded)
    {
        if (expression is SemanticExpression.Call call
            && call.Receiver is { } receiver
            && (SimpleName(call.DisplayName) ?? call.Method?.Name ?? "") is var callMethodName
            && ObjectMethods.Contains(callMethodName)
            && (call.Arguments.IsDefaultOrEmpty
                ? ImmutableArray<SemanticExpression>.Empty
                : call.Arguments.Where(arg => !IsMetadataUsage(arg)).ToImmutableArray()) is var callUserArgs
            && SupportsBoxedCallArity(callMethodName, callUserArgs.Length)
            && TryBoxedCall(
                receiver,
                block,
                statementIndex,
                assignments,
                boxes,
                method,
                blocks,
                predecessors,
                ref nextLocal,
                out var match))
        {
            folded++;
            Consume(match, consumed, deferredWrites);
            var rewrittenArgs = callUserArgs.IsEmpty
                ? callUserArgs
                : Rewrite(callUserArgs, block, statementIndex, assignments, boxes, consumed, deferredWrites, method, blocks, predecessors, ref nextLocal, ref folded);
            // 声明类型用被装箱的值类型。留在 System.Object 上时，整数接收者会走
            // int.ToString()，枚举打出来的是数字而不是成员名。
            return call with
            {
                Receiver = match.Receiver,
                Method = new MethodKey(match.DeclaringType, callMethodName),
                DisplayName = callMethodName,
                Dispatch = match.Dispatch,
                Arguments = rewrittenArgs
            };
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect"
            } intrinsic
            && SemanticCallNames.MethodName(intrinsic) is { } intrinsicMethodName
            && ObjectMethods.Contains(intrinsicMethodName)
            && UserArguments(intrinsic) is [var boxedReceiver, .. var extraUserArgs]
            && SupportsBoxedCallArity(intrinsicMethodName, extraUserArgs.Length)
            && TryBoxedCall(
                boxedReceiver,
                block,
                statementIndex,
                assignments,
                boxes,
                method,
                blocks,
                predecessors,
                ref nextLocal,
                out var unknownMatch))
        {
            folded++;
            Consume(unknownMatch, consumed, deferredWrites);
            var rewrittenExtra = extraUserArgs.Length == 0
                ? ImmutableArray<SemanticExpression>.Empty
                : Rewrite([.. extraUserArgs], block, statementIndex, assignments, boxes, consumed, deferredWrites, method, blocks, predecessors, ref nextLocal, ref folded);
            return new SemanticExpression.Call(
                new MethodKey(unknownMatch.DeclaringType, intrinsicMethodName),
                intrinsicMethodName,
                unknownMatch.Receiver,
                rewrittenExtra,
                unknownMatch.Dispatch,
                expression.Type,
                expression.Evidence);
        }

        return expression switch
        {
            SemanticExpression.Call nested => nested with
            {
                Receiver = nested.Receiver is { } inner
                    ? Rewrite(
                        inner,
                        block,
                        statementIndex,
                        assignments,
                        boxes,
                        consumed,
                        deferredWrites,
                        method,
                        blocks,
                        predecessors,
                        ref nextLocal,
                        ref folded)
                    : null,
                Arguments = Rewrite(
                    nested.Arguments,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    consumed,
                    deferredWrites,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    ref folded)
            },
            SemanticExpression.RuntimeIntrinsic nestedIntrinsic => nestedIntrinsic with
            {
                Arguments = Rewrite(
                    nestedIntrinsic.Arguments,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    consumed,
                    deferredWrites,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    ref folded)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyList<BoxSite> boxes,
        HashSet<(int BlockId, int Index)> consumed,
        List<DeferredBoxWrite> deferredWrites,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        ref int nextLocal,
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
                builder[index],
                block,
                statementIndex,
                assignments,
                boxes,
                consumed,
                deferredWrites,
                method,
                blocks,
                predecessors,
                ref nextLocal,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static List<BoxSite> CollectBoxes(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ref int nextLocal)
    {
        var boxes = new List<BoxSite>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound",
                        Arguments.Length: >= 3
                    } store)
                {
                    continue;
                }

                // 哨兵必须是 UINTPTR_MAX。2020.3–6000.3 的
                // IL2CPP_FAKE_BOX_SENTRY 都是这个值；普通的成对存储不是装箱。
                if (store.Arguments.Length < 2
                    || !SemanticConstants.TryInt64(store.Arguments[1], out var sentry)
                    || sentry != -1
                    || !TryTypeUsage(store.Arguments[0], assignments, out var type)
                    || !TrySlot(store, assignments, out var slot))
                {
                    continue;
                }

                var payload = FindPayloadInBlock(
                    block,
                    slot,
                    index,
                    assignments,
                    SemanticLayoutHelper.ResolveObjectHeaderSize(method),
                    SemanticLayoutHelper.ResolvePointerSize(method),
                    out var payloadIndex);
                var merged = default(ImmutableArray<(int BlockId, int Index, SemanticExpression Value)>);
                if (payload is null && FindPayloadsBeforeBlock(method, block, slot, assignments) is { Count: > 0 } before)
                {
                    if (before.All(write => SameBoxedValue(write.Value, before[0].Value)))
                    {
                        payload = before[0].Value;
                    }
                    else
                    {
                        // 各路写的是不同的值：汇合到一个新局部，调用的接收者就是它。
                        payload = new SemanticExpression.Local(nextLocal++, null, new TypeConstraint.ManagedValue(type, store.Evidence), store.Evidence);
                        merged = [.. before];
                    }
                }

                boxes.Add(new BoxSite(slot, type, block.Id, index, payload, payloadIndex, merged));
            }
        }

        return boxes;
    }

    private static bool TrySlot(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out BoxSlot slot)
    {
        slot = default;
        if (store.Arguments.Length == 4
            && TryLocalId(store.Arguments[2], assignments, out var dest)
            && SemanticConstants.TryInt64(store.Arguments[3], out var offset))
        {
            slot = new BoxSlot(dest, offset);
            return true;
        }

        if (store.Arguments.Length == 3
            && TryLocalId(store.Arguments[1], assignments, out var destAt)
            && SemanticConstants.TryInt64(store.Arguments[2], out var at))
        {
            slot = new BoxSlot(destAt, at);
            return true;
        }

        if (store.Arguments.Length == 3
            && TryLocalId(store.Arguments[2], assignments, out var boxed)
            && SemanticConstants.TryInt64(store.Arguments[1], out _))
        {
            slot = new BoxSlot(boxed, 0);
            return true;
        }

        return false;
    }

    private static bool TryBoxSlot(
        SemanticExpression expression,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out BoxSlot slot)
    {
        if (TryPointerAdd(expression, assignments, out slot)
            || TryPointerAdd(Unwrap(expression, assignments), assignments, out slot))
        {
            return true;
        }

        if (expression is SemanticExpression.Local local
            && PrecedingDefinition(local.Id, block, statementIndex) is { } defined)
        {
            if (TryPointerAdd(defined, assignments, out slot))
            {
                return true;
            }

            if (TryLocalId(defined, assignments, out var boxed))
            {
                slot = new BoxSlot(boxed, 0);
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression? PrecedingDefinition(
        int localId,
        SemanticBlock block,
        int statementIndex)
    {
        for (var index = statementIndex - 1; index >= 0; index--)
        {
            if (block.Statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id },
                    Value: var value
                }
                && id == localId)
            {
                return value;
            }
        }

        return null;
    }

    private static bool TryPointerAdd(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out BoxSlot slot)
    {
        slot = default;
        if (expression is SemanticExpression.Binary { Operator: "+" } binary)
        {
            if (TryLocalId(binary.Left, assignments, out var leftId)
                && SemanticConstants.TryInt64(binary.Right, out var rightOff))
            {
                slot = new BoxSlot(leftId, rightOff);
                return true;
            }

            if (TryLocalId(binary.Right, assignments, out var rightId)
                && SemanticConstants.TryInt64(binary.Left, out var leftOff))
            {
                slot = new BoxSlot(rightId, leftOff);
                return true;
            }
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: 2
            } add
            && TryLocalId(add.Arguments[0], assignments, out var baseId)
            && SemanticConstants.TryInt64(add.Arguments[1], out var offset))
        {
            slot = new BoxSlot(baseId, offset);
            return true;
        }

        return false;
    }

    private static bool TryTypeUsage(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out TypeKey type)
    {
        type = default!;
        var current = Unwrap(expression, assignments);
        if (IsGetTypeFromHandle(current, out var token))
        {
            current = Unwrap(token, assignments);
        }

        if (TryTypeToken(current, out var tokenType) && !IsSystemTypeName(tokenType))
        {
            type = tokenType;
            return true;
        }

        TypeKey? resolved = current.Type switch
        {
            TypeConstraint.ManagedValue { Type: { } value } => value,
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.Enum { Type: { } enumeration } => enumeration,
            _ => null
        };
        if (resolved is not { Name.Length: > 0 } found || IsSystemTypeName(found))
        {
            return false;
        }

        type = found;
        return true;
    }

    private static bool TryTypeToken(SemanticExpression expression, out TypeKey type)
    {
        type = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return false;
        }

        if (FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out var assembly,
                out var fullName)
            && FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is { } parsed
            && !IsSystemTypeName(parsed))
        {
            type = parsed;
            return true;
        }

        const string typeofPrefix = "typeof:";
        if (!intrinsic.Name.StartsWith(typeofPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        var name = intrinsic.Name[typeofPrefix.Length..];
        if (string.IsNullOrWhiteSpace(name)
            || FactDbVirtualDispatchResolver.TypeKeyFromFullName("", name) is not { } fromTypeof
            || IsSystemTypeName(fromTypeof))
        {
            return false;
        }

        type = fromTypeof;
        return true;
    }

    private static bool IsGetTypeFromHandle(
        SemanticExpression expression,
        out SemanticExpression token)
    {
        token = null!;
        if (expression is not SemanticExpression.Call call
            || call.Arguments.Length != 1)
        {
            return false;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        if (!name.EndsWith("GetTypeFromHandle", StringComparison.Ordinal))
        {
            return false;
        }

        token = call.Arguments[0];
        return true;
    }

    private static bool IsSystemTypeName(TypeKey type) =>
        type.Namespace == "System"
        && type.Name is "Type" or "RuntimeTypeHandle" or "RuntimeType";

    /// <summary>
    /// 装箱槽旁边那次 <c>store.unknown(value, sp, header)</c> 就是被装箱的值。
    /// 没有 payload 时，类型唯一的形参仍可用——和 6000 单测同一条退路。
    /// 同一栈槽在方法里会反复装箱，payload 必须绑在这次 <c>store.compound</c>
    /// 所在的块上，不能在全方法里要求唯一。
    /// </summary>
    private static bool TryBoxedCall(
        SemanticExpression expression,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyList<BoxSite> boxes,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        ref int nextLocal,
        out BoxedCallMatch match)
    {
        match = null!;
        // 调用接收者就是装箱槽：`store.compound(klass, -1, slot)` 然后 `slot.ToString()`。
        // 槽局部在本块里往往还有 `fp-N` 这种定义，顺着定义看会落到别的基址上。
        if (expression is SemanticExpression.Local boxLocal)
        {
            var directSlot = new BoxSlot(boxLocal.Id, 0);
            if (TryTailMergedHeaderBox(
                    directSlot,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    out match))
            {
                return true;
            }

            if (TryBuildSitesMatch(
                    MatchAllReachingSites(directSlot, block.Id, statementIndex, boxes, predecessors),
                    method,
                    blocks,
                    ref nextLocal,
                    out match))
            {
                return true;
            }
        }

        if (TryBoxSlot(expression, block, statementIndex, assignments, out var slot))
        {
            if (TryTailMergedHeaderBox(
                    slot,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    out match))
            {
                return true;
            }

            if (TryBuildSitesMatch(
                    MatchAllReachingSites(slot, block.Id, statementIndex, boxes, predecessors),
                    method,
                    blocks,
                    ref nextLocal,
                    out match))
            {
                return true;
            }
        }

        if (expression is not SemanticExpression.Local local
            || !TryReachingDefs(
                local.Id,
                block.Id,
                statementIndex,
                blocks,
                predecessors,
                out var defs))
        {
            return false;
        }

        SemanticExpression? common = null;
        var matched = new List<BoxSite>();
        foreach (var def in defs)
        {
            if (!TrySlotFromDefinition(def.Expression, assignments, out var reaching)
                || !TrySitesValue(
                    MatchAllReachingSites(reaching, def.BlockId, int.MaxValue, boxes, predecessors),
                    method,
                    out var next,
                    out var nextSites))
            {
                return false;
            }

            if (common is null)
            {
                common = next;
            }
            else if (!SameBoxedValue(common, next))
            {
                return false;
            }

            matched.AddRange(nextSites);
        }

        if (common is null || matched.Count == 0)
        {
            return false;
        }

        match = new BoxedCallMatch(common, matched[0].Type, CallDispatch.Direct, matched);
        return true;
    }

    /// <summary>
    /// 另一种尾合并（与 <see cref="FindPayloadsBeforeBlock"/> 对称）：各分支各自写装箱头
    /// <c>store.compound(klass_i, -1, sp, off)</c> 并把载荷放进汇合局部，跳到公共汇合块再写
    /// <c>store.unknown(payload, sp, off + 16)</c> 并调 <c>ToString / GetHashCode</c>。
    /// 同类型直接以 payload 为接收者；不同类型（如分支一装 <c>EnumA</c>、分支二装 <c>EnumB</c>）
    /// 则在各分支定义处装箱到同一个 <c>object</c> 局部再虚调 <c>Object.ToString / GetHashCode</c>，
    /// 既消掉栈槽残留又保持各分支的真实枚举/值类型语义。
    /// </summary>
    private static bool TryTailMergedHeaderBox(
        BoxSlot slot,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyList<BoxSite> boxes,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        ref int nextLocal,
        out BoxedCallMatch match)
    {
        match = null!;
        if (boxes.Any(site => site.Slot == slot && site.BlockId == block.Id && site.StoreIndex < statementIndex))
        {
            return false;
        }

        var payload = FindPayloadInBlock(
            block,
            slot,
            statementIndex,
            assignments,
            SemanticLayoutHelper.ResolveObjectHeaderSize(method),
            SemanticLayoutHelper.ResolvePointerSize(method),
            out var payloadIndex);
        if (payload is null || payloadIndex is not { } callPayloadIndex || callPayloadIndex >= statementIndex)
        {
            return false;
        }

        var reachingSites = MatchAllReachingSites(slot, block.Id, statementIndex, boxes, predecessors);
        if (reachingSites.Count == 0)
        {
            return false;
        }

        var firstType = reachingSites[0].Type;
        if (reachingSites.All(site => TypeKey.SameDefinition(site.Type, firstType)))
        {
            var receiver = payload is SemanticExpression.Field { Key.Name: "value__", Receiver: { } owner }
                ? owner
                : payload;
            match = new BoxedCallMatch(
                receiver,
                firstType,
                CallDispatch.Direct,
                reachingSites,
                ExtraConsumedStore: (block.Id, callPayloadIndex));
            return true;
        }

        if (payload is not SemanticExpression.Local payloadLocal
            || !TryReachingDefLocations(
                payloadLocal.Id,
                block.Id,
                callPayloadIndex,
                blocks,
                predecessors,
                out var rawDefs))
        {
            return false;
        }

        var defLocations = rawDefs
            .GroupBy(item => (item.BlockId, item.StatementIndex))
            .Select(group => group.First())
            .ToList();
        if (defLocations.Count == 0)
        {
            return false;
        }

        var defTypes = new List<(int BlockId, int StatementIndex, SemanticExpression Expression, TypeKey BoxType)>(defLocations.Count);
        foreach (var def in defLocations)
        {
            var sitesAtDef = MatchAllReachingSites(slot, def.BlockId, int.MaxValue, boxes, predecessors);
            if (sitesAtDef.Count == 0)
            {
                return false;
            }

            var branchType = sitesAtDef[0].Type;
            if (!sitesAtDef.All(site => TypeKey.SameDefinition(site.Type, branchType)))
            {
                return false;
            }

            defTypes.Add((def.BlockId, def.StatementIndex, def.Expression, branchType));
        }

        var systemObject = new TypeKey(SemanticLayoutHelper.CoreLibAssembly(method), "System", "Object");
        var objectType = new TypeConstraint.ManagedReference(systemObject, payloadLocal.Evidence);
        var boxedLocal = new SemanticExpression.Local(nextLocal++, null, objectType, payloadLocal.Evidence);
        CountLocalOccurrences(method, payloadLocal.Id, out var totalDefs, out var totalReads);
        var replaceDefs = totalReads == 1 && totalDefs == defTypes.Count;

        var writes = new List<DeferredBoxWrite>(defTypes.Count);
        foreach (var (defBlockId, defStmtIndex, defExpr, branchType) in defTypes)
        {
            var sourceExpr = replaceDefs ? defExpr : payloadLocal;
            var typedSource = TypedBoxOperand(sourceExpr, branchType);
            var evidence = blocks[defBlockId].Statements[defStmtIndex].Evidence;
            writes.Add(new DeferredBoxWrite(
                defBlockId,
                defStmtIndex,
                replaceDefs,
                new SemanticStatement.Assign(boxedLocal, typedSource, evidence)));
        }

        match = new BoxedCallMatch(
            boxedLocal,
            systemObject,
            CallDispatch.Virtual,
            reachingSites,
            ExtraConsumedStore: (block.Id, callPayloadIndex),
            DeferredWrites: writes);
        return true;
    }

    private static SemanticExpression TypedBoxOperand(SemanticExpression expression, TypeKey boxType)
    {
        if (expression is SemanticExpression.Field { Key.Name: "value__", Receiver: { } owner }
            && SameType(owner.Type, boxType))
        {
            return owner;
        }

        if (SameType(expression.Type, boxType))
        {
            return expression;
        }

        return new SemanticExpression.Unary(
            "cast",
            expression,
            new TypeConstraint.ManagedValue(boxType, expression.Evidence),
            expression.Evidence);
    }

    private static IReadOnlyList<BoxSite> MatchAllReachingSites(
        BoxSlot slot,
        int blockId,
        int beforeStatementIndex,
        IReadOnlyList<BoxSite> boxes,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors)
    {
        var inBlock = boxes
            .Where(site => site.Slot == slot && site.BlockId == blockId && site.StoreIndex < beforeStatementIndex)
            .OrderByDescending(site => site.StoreIndex)
            .FirstOrDefault();
        if (inBlock is not null)
        {
            return [inBlock];
        }

        if (!predecessors.TryGetValue(blockId, out var directPreds) || directPreds.IsDefaultOrEmpty)
        {
            return [];
        }

        var seen = new HashSet<int> { blockId };
        var pending = new Stack<int>();
        foreach (var pred in directPreds)
        {
            pending.Push(pred);
        }

        var found = new List<BoxSite>();
        var foundKeys = new HashSet<(int BlockId, int StoreIndex)>();
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id))
            {
                continue;
            }

            if (seen.Count > 256)
            {
                return [];
            }

            var site = boxes
                .Where(candidate => candidate.Slot == slot && candidate.BlockId == id)
                .OrderByDescending(candidate => candidate.StoreIndex)
                .FirstOrDefault();
            if (site is not null)
            {
                if (foundKeys.Add((site.BlockId, site.StoreIndex)))
                {
                    found.Add(site);
                }

                continue;
            }

            if (!predecessors.TryGetValue(id, out var preds) || preds.IsDefaultOrEmpty)
            {
                return [];
            }

            foreach (var pred in preds)
            {
                pending.Push(pred);
            }
        }

        return found;
    }

    private static bool TryReachingDefLocations(
        int localId,
        int blockId,
        int before,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        out List<(int BlockId, int StatementIndex, SemanticExpression Expression)> defs)
    {
        defs = [];
        return CollectReachingLocations(localId, blockId, before, blocks, predecessors, [], defs)
            && defs.Count > 0;
    }

    private static bool CollectReachingLocations(
        int localId,
        int blockId,
        int before,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        HashSet<int> walking,
        List<(int BlockId, int StatementIndex, SemanticExpression Expression)> defs)
    {
        if (!blocks.TryGetValue(blockId, out var block))
        {
            return false;
        }

        for (var index = before - 1; index >= 0; index--)
        {
            if (block.Statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id },
                    Value: var value
                }
                && id == localId)
            {
                defs.Add((blockId, index, value));
                return true;
            }
        }

        if (!walking.Add(blockId))
        {
            return true;
        }

        if (!predecessors.TryGetValue(blockId, out var preds) || preds.IsDefaultOrEmpty)
        {
            return false;
        }

        foreach (var pred in preds)
        {
            if (!blocks.TryGetValue(pred, out var predBlock)
                || !CollectReachingLocations(
                    localId,
                    pred,
                    predBlock.Statements.Length,
                    blocks,
                    predecessors,
                    walking,
                    defs))
            {
                return false;
            }
        }

        return true;
    }

    private static void CountLocalOccurrences(
        SemanticMethod method,
        int localId,
        out int definitions,
        out int reads)
    {
        definitions = 0;
        reads = 0;
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var targetId } } assign)
                {
                    if (targetId == localId)
                    {
                        definitions++;
                    }

                    reads += SemanticExpressionWalk.All(assign.Value)
                        .OfType<SemanticExpression.Local>()
                        .Count(local => local.Id == localId);
                    continue;
                }

                reads += SemanticExpressionWalk.All(statement)
                    .OfType<SemanticExpression.Local>()
                    .Count(local => local.Id == localId);
            }
        }
    }

    private static bool TrySlotFromDefinition(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out BoxSlot slot)
    {
        if (TryPointerAdd(expression, assignments, out slot)
            || TryPointerAdd(Unwrap(expression, assignments), assignments, out slot))
        {
            return true;
        }

        if (TryLocalId(expression, assignments, out var boxed))
        {
            slot = new BoxSlot(boxed, 0);
            return true;
        }

        slot = default;
        return false;
    }

    /// <summary>
    /// 将到达当前调用点的全部装箱点（所有前驱路径均必须到达一次装箱，不可仅取 BFS 第一条前驱）合并为合法的接收者：
    /// 各路同类型同值时直接复用该值；各路同类型但载荷不同（如一路写局部、另一路写常量 0）时，
    /// 建一个汇合局部并在各路载荷存储处赋进该局部；各路类型不同时装箱到公共 <c>object</c> 局部并虚调。
    /// </summary>
    private static bool TryBuildSitesMatch(
        IReadOnlyList<BoxSite> sites,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        ref int nextLocal,
        out BoxedCallMatch match)
    {
        match = null!;
        if (sites.Count == 0)
        {
            return false;
        }

        var firstType = sites[0].Type;
        var sameType = sites.All(site => TypeKey.SameDefinition(site.Type, firstType));
        if (sameType && TrySitesValue(sites, method, out var singleValue, out var matchedSites))
        {
            match = new BoxedCallMatch(singleValue, firstType, CallDispatch.Direct, matchedSites);
            return true;
        }

        // 多条前驱路径各自写入不同载荷（或不同值类型）到同一栈槽再尾合并到公共调用点：
        // 每条到达点都必须有明确的载荷存储，以便在各路写点写入同一个汇合局部。
        if (sites.Count < 2)
        {
            return false;
        }

        foreach (var site in sites)
        {
            if (site.Payload is null || (site.PayloadIndex is null && site.MergedPayloads.IsDefaultOrEmpty))
            {
                return false;
            }
        }

        var systemObject = new TypeKey(SemanticLayoutHelper.CoreLibAssembly(method), "System", "Object");
        var evidence = blocks[sites[0].BlockId].Statements[sites[0].StoreIndex].Evidence;
        var mergedType = sameType
            ? (TypeConstraint)new TypeConstraint.ManagedValue(firstType, evidence)
            : new TypeConstraint.ManagedReference(systemObject, evidence);
        var mergedLocal = new SemanticExpression.Local(nextLocal++, null, mergedType, evidence);
        var writes = new List<DeferredBoxWrite>();
        var writtenLocations = new HashSet<(int BlockId, int StatementIndex)>();

        foreach (var site in sites)
        {
            if (!site.MergedPayloads.IsDefaultOrEmpty)
            {
                foreach (var (mBlockId, mIndex, mValue) in site.MergedPayloads)
                {
                    if (!writtenLocations.Add((mBlockId, mIndex)))
                    {
                        continue;
                    }

                    var rhs = sameType
                        ? UnwrapEnumPayload(mValue)
                        : TypedBoxOperand(mValue, site.Type);
                    writes.Add(new DeferredBoxWrite(
                        mBlockId,
                        mIndex,
                        ReplaceStatement: true,
                        new SemanticStatement.Assign(mergedLocal, rhs, blocks[mBlockId].Statements[mIndex].Evidence)));
                }
            }
            else if (site.PayloadIndex is { } pIndex && site.Payload is { } pValue)
            {
                if (!writtenLocations.Add((site.BlockId, pIndex)))
                {
                    continue;
                }

                var rhs = sameType
                    ? UnwrapEnumPayload(pValue)
                    : TypedBoxOperand(pValue, site.Type);
                writes.Add(new DeferredBoxWrite(
                    site.BlockId,
                    pIndex,
                    ReplaceStatement: true,
                    new SemanticStatement.Assign(mergedLocal, rhs, blocks[site.BlockId].Statements[pIndex].Evidence)));
            }
        }

        if (writes.Count == 0)
        {
            return false;
        }

        var systemObjectFallback = new TypeKey(SemanticLayoutHelper.CoreLibAssembly(method), "System", "Object");
        match = sameType
            ? new BoxedCallMatch(mergedLocal, firstType, CallDispatch.Direct, sites, DeferredWrites: writes)
            : new BoxedCallMatch(mergedLocal, systemObjectFallback, CallDispatch.Virtual, sites, DeferredWrites: writes);
        return true;
    }

    private static SemanticExpression UnwrapEnumPayload(SemanticExpression payload) =>
        payload is SemanticExpression.Field { Key.Name: "value__", Receiver: { } owner }
            ? owner
            : payload;

    private static bool TrySitesValue(
        IReadOnlyList<BoxSite> sites,
        SemanticMethod method,
        out SemanticExpression value,
        out IReadOnlyList<BoxSite> matched)
    {
        value = null!;
        matched = [];
        if (sites.Count == 0)
        {
            return false;
        }

        SemanticExpression? common = null;
        foreach (var site in sites)
        {
            if (FindBoxedValue(site, method) is not { } next)
            {
                return false;
            }

            if (common is null)
            {
                common = next;
            }
            else if (!SameBoxedValue(common, next))
            {
                return false;
            }
        }

        value = common!;
        matched = sites;
        return true;
    }

    private static bool TryReachingDefs(
        int localId,
        int blockId,
        int before,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        out List<(SemanticExpression Expression, int BlockId)> defs)
    {
        defs = [];
        return CollectReaching(localId, blockId, before, blocks, predecessors, [], defs)
            && defs.Count > 0;
    }

    private static bool CollectReaching(
        int localId,
        int blockId,
        int before,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        HashSet<int> walking,
        List<(SemanticExpression Expression, int BlockId)> defs)
    {
        if (!blocks.TryGetValue(blockId, out var block))
        {
            return false;
        }

        for (var index = before - 1; index >= 0; index--)
        {
            if (block.Statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id },
                    Value: var value
                }
                && id == localId)
            {
                defs.Add((value, blockId));
                return true;
            }
        }

        if (!walking.Add(blockId))
        {
            return true;
        }

        if (!predecessors.TryGetValue(blockId, out var preds) || preds.IsDefaultOrEmpty)
        {
            return false;
        }

        foreach (var pred in preds)
        {
            if (!blocks.TryGetValue(pred, out var predBlock)
                || !CollectReaching(
                    localId,
                    pred,
                    predBlock.Statements.Length,
                    blocks,
                    predecessors,
                    walking,
                    defs))
            {
                return false;
            }
        }

        return true;
    }

    private static SemanticExpression? FindBoxedValue(BoxSite site, SemanticMethod method)
    {
        if (site.Payload is { } payload)
        {
            // 字段折叠有时先把槽里的枚举收成 value__。源码调用的是枚举，不是底层整数。
            return payload is SemanticExpression.Field { Key.Name: "value__", Receiver: { } owner }
                ? owner
                : payload;
        }

        // 绝不退回到"唯一同类型形参"瞎猜——那会把 .ToString()/.GetHashCode() 错挂到无关形参上。
        return null;
    }

    /// <summary>
    /// 尾巴合并之后，值先写好再跳到造对象头和调用的那一块（几个 case 共用 <c>stp klass, #-1; ToString</c>）：沿前驱往回，每条路上最后一次写值那一格的语句。
    /// 有一条路找不到就不认：退到「唯一同类型形参」是猜，猜错了就把调用挂到别的值上。
    /// </summary>
    private static List<(int BlockId, int Index, SemanticExpression Value)>? FindPayloadsBeforeBlock(
        SemanticMethod method,
        SemanticBlock block,
        BoxSlot slot,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var blocks = method.Blocks.ToDictionary(candidate => candidate.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var seen = new HashSet<int>();
        var pending = new Stack<int>(predecessors.GetValueOrDefault(block.Id) ?? []);
        var writes = new List<(int BlockId, int Index, SemanticExpression Value)>();
        if (pending.Count == 0)
        {
            return null;
        }

        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || seen.Count > 64 || !blocks.TryGetValue(id, out var current))
            {
                continue;
            }

            var objectHeaderSize = SemanticLayoutHelper.ResolveObjectHeaderSize(method);
            var found = false;
            for (var index = current.Statements.Length - 1; index >= 0; index--)
            {
                if (current.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && TryPayloadSlot(store, assignments, out var written)
                    && written.BaseId == slot.BaseId
                    && written.Offset - slot.Offset == objectHeaderSize)
                {
                    writes.Add((id, index, store.Arguments[0]));
                    found = true;
                    break;
                }
            }

            if (found)
            {
                continue;
            }

            if (predecessors.GetValueOrDefault(id) is not { Count: > 0 } before)
            {
                return null;
            }

            foreach (var predecessor in before)
            {
                pending.Push(predecessor);
            }
        }

        return writes;
    }

    private static SemanticExpression? FindPayloadInBlock(
        SemanticBlock block,
        BoxSlot slot,
        int compoundIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        int objectHeaderSize,
        int pointerSize,
        out int? payloadIndex)
    {
        payloadIndex = null;
        var matches = new List<(int Index, SemanticExpression Value, long Delta)>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not SemanticStatement.StoreIntrinsic
                {
                    Name: "store.unknown"
                } store
                || !TryPayloadSlot(store, assignments, out var payload)
                || payload.BaseId != slot.BaseId)
            {
                continue;
            }

            var delta = payload.Offset - slot.Offset;
            // Il2CppObject 头是两个指针：64 位游戏值在 +16，32 位在 +8。
            if (delta != objectHeaderSize && delta != pointerSize)
            {
                continue;
            }

            matches.Add((index, store.Arguments[0], delta));
        }

        if (matches.Count == 0)
        {
            return null;
        }

        var preferred = matches
            .Where(match => match.Delta == objectHeaderSize)
            .ToList();
        if (preferred.Count > 0)
        {
            matches = preferred;
        }

        var chosen = matches
            .Where(match => match.Index < compoundIndex)
            .LastOrDefault();
        if (chosen.Value is null)
        {
            chosen = matches[0];
        }

        payloadIndex = chosen.Index;
        return chosen.Value;
    }

    private static bool TryPayloadSlot(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out BoxSlot slot)
    {
        slot = default;
        if (store.Arguments.Length == 3
            && TryLocalId(store.Arguments[1], assignments, out var baseId)
            && SemanticConstants.TryInt64(store.Arguments[2], out var offset))
        {
            slot = new BoxSlot(baseId, offset);
            return true;
        }

        return false;
    }

    private static bool SameType(TypeConstraint type, TypeKey key) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: { } value } =>
                TypeKey.SameDefinition(value, key),
            TypeConstraint.ManagedReference { Type: { } reference } =>
                TypeKey.SameDefinition(reference, key),
            TypeConstraint.Enum { Type: { } enumeration } =>
                TypeKey.SameDefinition(enumeration, key),
            _ => false
        };

    private static SemanticMethod StripConsumedStores(
        SemanticMethod method,
        HashSet<(int BlockId, int Index)> consumed)
    {
        if (consumed.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (consumed.Contains((block.Id, index)))
                {
                    changed = true;
                    continue;
                }

                statements.Add(block.Statements[index]);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticMethod FinalizeBlocks(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> rewritten,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        List<DeferredBoxWrite> deferredWrites,
        HashSet<(int BlockId, int Index)> consumed)
    {
        var replacements = deferredWrites
            .Where(write => write.ReplaceStatement)
            .GroupBy(write => (write.BlockId, write.StatementIndex))
            .ToDictionary(group => group.Key, group => group.Last().Statement);
        var insertions = deferredWrites
            .Where(write => !write.ReplaceStatement)
            .GroupBy(write => (write.BlockId, write.StatementIndex))
            .ToDictionary(group => group.Key, group => group.Select(item => item.Statement).ToList());

        var finalBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var originalBlock in method.Blocks)
        {
            var block = rewritten.GetValueOrDefault(originalBlock.Id, blocks[originalBlock.Id]);
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = rewritten.ContainsKey(originalBlock.Id);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (consumed.Contains((block.Id, index)))
                {
                    changed = true;
                    continue;
                }

                if (replacements.TryGetValue((block.Id, index), out var replacement))
                {
                    statements.Add(replacement);
                    changed = true;
                }
                else
                {
                    statements.Add(block.Statements[index]);
                }

                if (insertions.TryGetValue((block.Id, index), out var extra))
                {
                    foreach (var added in extra)
                    {
                        statements.Add(added);
                    }

                    changed = true;
                }
            }

            if (changed)
            {
                finalBlocks[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return finalBlocks.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, finalBlocks);
    }

    private static void Consume(
        BoxedCallMatch match,
        HashSet<(int BlockId, int Index)> consumed,
        List<DeferredBoxWrite> deferredWrites)
    {
        var replacedByDeferred = match.DeferredWrites?
            .Where(write => write.ReplaceStatement)
            .Select(write => (write.BlockId, write.StatementIndex))
            .ToHashSet();
        foreach (var site in match.Sites)
        {
            consumed.Add((site.BlockId, site.StoreIndex));
            if (match.ExtraConsumedStore is null
                && site.PayloadIndex is { } payload
                && (replacedByDeferred is null || !replacedByDeferred.Contains((site.BlockId, payload))))
            {
                consumed.Add((site.BlockId, payload));
            }
        }

        if (match.ExtraConsumedStore is { } extra)
        {
            consumed.Add(extra);
        }

        if (match.DeferredWrites is { Count: > 0 } writes)
        {
            deferredWrites.AddRange(writes);
        }
    }

    private static bool SameBoxedValue(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                FieldKey.TokenCompatibleEquals(first.Key, second.Key)
                && first.IsStatic == second.IsStatic
                && ((first.Receiver, second.Receiver) switch
                {
                    (null, null) => true,
                    ({ } leftReceiver, { } rightReceiver) =>
                        SameBoxedValue(leftReceiver, rightReceiver),
                    _ => false
                }),
            _ => left.Equals(right)
        };

    private static Dictionary<int, ImmutableArray<int>> Predecessors(SemanticMethod method)
    {
        var predecessors = method.Blocks.ToDictionary(
            block => block.Id,
            _ => ImmutableArray.CreateBuilder<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add(block.Id);
                }
            }
        }

        return predecessors.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutable());
    }

    private static ImmutableArray<SemanticExpression> UserArguments(
        SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Arguments.IsDefaultOrEmpty)
        {
            return [];
        }

        return [.. intrinsic.Arguments.Where(argument => !IsMetadataUsage(argument))];
    }

    private static bool IsMetadataUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("got.", StringComparison.Ordinal)
            || FactDbVirtualDispatchResolver.TryParseUsageName(
                intrinsic.Name,
                out _,
                out _,
                out _)
            || FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out _,
                out _));

    /// <summary>
    /// 栈槽身份就是那个局部。不能跟着赋值解到 <c>sp-80</c> 这种二进制，
    /// 否则 <c>store.compound(..., num2, 8)</c> 和 <c>num3 = num2+8</c> 对不上。
    /// </summary>
    private static bool TryLocalId(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int id)
    {
        if (expression is SemanticExpression.Local local)
        {
            id = local.Id;
            return true;
        }

        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.Local unwrapped)
        {
            id = unwrapped.Id;
            return true;
        }

        id = -1;
        return false;
    }

    private static string? SimpleName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return name;
        }

        var tick = name.IndexOf('`');
        if (tick >= 0)
        {
            name = name[..tick];
        }

        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        return separator >= 0 ? name[(separator + 2)..] : name;
    }

    private static SemanticExpression Unwrap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            return current;
        }

        return current;
    }

    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                values[local.Id] = assign.Value;
            }
        }

        return values
            .Where(entry => counts[entry.Key] == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }

    }
}
