using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;
using Khymics.Decompiler.Semantics.Fgs;
using Khymics.Decompiler.Structuring;
using static Khymics.Decompiler.Semantics.SemanticMethodWalk;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class UnifiedTypeConstraintSolver
{
    private static class RgctxSolver
    {
    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IStaticFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null
            || lookup.PointerSize is not { } pointer
            || pointer <= 0)
        {
            return (method, 0);
        }

        var current = method;
        var totalFolded = 0;
        for (var round = 0; round < 3; round++)
        {
            var definitions = SemanticDefinitions.CollectSeeingThroughCopies(current);
            var packedLocals = CollectPackedPairLocals(current, definitions);
            var rewritten = new Dictionary<int, SemanticBlock>();
            var folded = 0;
            foreach (var block in current.Blocks)
            {
                var statements = block.Statements.ToBuilder();
                var changed = false;
                // 块内到达定义叠加层：Clang 展开 normal+catch finally 块时常复用同一寄存器号保存 rgctx_data，
                // 导致该局部全方法非单定义而被 definitions 忽略；按块内顺序记录局部定义即可同时解开两条路径。
                Dictionary<int, SemanticExpression>? blockDefs = null;
                for (var index = 0; index < statements.Count; index++)
                {
                    var activeDefs = blockDefs is null ? definitions : blockDefs;
                    var next = Rewrite(
                        statements[index],
                        current.Method,
                        activeDefs,
                        lookup,
                        pointer,
                        packedLocals,
                        ref folded);
                    if (!ReferenceEquals(next, statements[index]))
                    {
                        statements[index] = next;
                        changed = true;
                    }

                    if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local assignedLocal, Value: var assignedValue }
                        && !definitions.ContainsKey(assignedLocal.Id))
                    {
                        blockDefs ??= new Dictionary<int, SemanticExpression>(definitions);
                        blockDefs[assignedLocal.Id] = assignedValue;
                    }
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
                break;
            }

            totalFolded += folded;
            current = SemanticReachability.KeepReachable(current, rewritten);
        }

        return totalFolded == 0
            ? (method, 0)
            : (current, totalFolded);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        long pointer,
        IReadOnlySet<int> packedLocals,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(
                    assign.Value,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(
                    expression.Value,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = Rewrite(
                        value,
                        method,
                        definitions,
                        lookup,
                        pointer,
                        packedLocals,
                        ref folded)
                },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(
                    thrown.Value,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(
                    branch.Condition,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(
                    store.Arguments,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        long pointer,
        IReadOnlySet<int> packedLocals,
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
                method,
                definitions,
                lookup,
                pointer,
                packedLocals,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        long pointer,
        IReadOnlySet<int> packedLocals,
        ref int folded)
    {
        if (TryUsage(expression, method, definitions, lookup, pointer, packedLocals) is { } usage)
        {
            folded++;
            return usage;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(
                        receiver,
                        method,
                        definitions,
                        lookup,
                        pointer,
                        packedLocals,
                        ref folded)
                    : null,
                Arguments = Rewrite(
                    call.Arguments,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded),
                HiddenMethodInfo = call.HiddenMethodInfo is { } hiddenMethod
                    ? Rewrite(
                        hiddenMethod,
                        method,
                        definitions,
                        lookup,
                        pointer,
                        packedLocals,
                        ref folded)
                    : null,
                StructureReturn = call.StructureReturn is { } callSret
                    ? Rewrite(
                        callSret,
                        method,
                        definitions,
                        lookup,
                        pointer,
                        packedLocals,
                        ref folded)
                    : null
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(
                        receiver,
                        method,
                        definitions,
                        lookup,
                        pointer,
                        packedLocals,
                        ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(
                    binary.Left,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded),
                Right = Rewrite(
                    binary.Right,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(
                    unary.Operand,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(
                    created.Arguments,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(
                    element.Array,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded),
                Index = Rewrite(
                    element.Index,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded),
                Second = element.Second is { } trailing
                    ? Rewrite(trailing, method, definitions, lookup, pointer, packedLocals, ref folded)
                    : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : Rewrite(element.ExtraIndices, method, definitions, lookup, pointer, packedLocals, ref folded)
            },
            SemanticExpression.Dereference deref => deref with
            {
                Pointer = Rewrite(deref.Pointer, method, definitions, lookup, pointer, packedLocals, ref folded)
            },
            SemanticExpression.AddressOf addr => addr with
            {
                Target = Rewrite(addr.Target, method, definitions, lookup, pointer, packedLocals, ref folded)
            },
            SemanticExpression.Lambda lambda => RewriteLambda(
                lambda, method, definitions, lookup, pointer, packedLocals, ref folded),
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(
                    intrinsic.Arguments,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded),
                StructureReturn = intrinsic.StructureReturn is { } intrinsicSret
                    ? Rewrite(
                        intrinsicSret,
                        method,
                        definitions,
                        lookup,
                        pointer,
                        packedLocals,
                        ref folded)
                    : null
            },
            _ => expression
        };
    }

    private static SemanticExpression.Lambda RewriteLambda(
        SemanticExpression.Lambda lambda,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> outerDefinitions,
        IStaticFieldLookup lookup,
        long pointer,
        IReadOnlySet<int> packedLocals,
        ref int folded)
    {
        var body = lambda.Body;
        if (!body.IsDefaultOrEmpty)
        {
            var merged = new Dictionary<int, SemanticExpression>(outerDefinitions);
            var bodyAssigns = new Dictionary<int, List<SemanticExpression>>();
            foreach (var stmt in body)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var val })
                {
                    if (!bodyAssigns.TryGetValue(loc.Id, out var list))
                    {
                        list = [];
                        bodyAssigns[loc.Id] = list;
                    }

                    list.Add(val);
                }
            }

            foreach (var (id, vals) in bodyAssigns)
            {
                if (vals.Count == 1)
                {
                    merged[id] = vals[0];
                }
                else
                {
                    merged.Remove(id);
                }
            }

            var builder = body.ToBuilder();
            var changed = false;
            for (var index = 0; index < builder.Count; index++)
            {
                var next = Rewrite(builder[index], method, merged, lookup, pointer, packedLocals, ref folded);
                if (!ReferenceEquals(next, builder[index]))
                {
                    builder[index] = next;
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
            var graphResult = Apply(graph, lookup);
            if (graphResult.Folded > 0)
            {
                graph = graphResult.Method;
                folded += graphResult.Folded;
            }
        }

        return ReferenceEquals(body, lambda.Body) && ReferenceEquals(graph, lambda.Graph)
            ? lambda
            : lambda with { Body = body, Graph = graph };
    }

    private static SemanticExpression? TryUsage(
        SemanticExpression expression,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        long pointer,
        IReadOnlySet<int> packedLocals)
    {
        if (TryPackedPairSibling(expression, method, definitions, lookup, pointer) is { } sibling)
        {
            return sibling;
        }

        // ldp 一次搬两个指针槽。整颗 load.compound 是 Type+Method 一对；
        // 收成 typeof 会让 load.compound_part(..., 1) 丢掉表身份。
        // 高半槽的读已经记在 packedLocals 里时，整颗对留着给邻槽解析。
        if (IsPackedCompoundLoad(expression, definitions, packedLocals))
        {
            return null;
        }

        // 先按"表达式本身就是槽读"试：槽 0 是 `load(table)`，一实参 load 与 methodPointer 的再读长得一样，
        // 先剥的话会把表指针当成槽、把 `method->rgctx_data` 当成第 7 槽。本身对不上再剥一层 methodPointer。
        if (TryUsageOf(expression, expression, method, definitions, lookup, pointer) is { } direct)
        {
            return direct;
        }

        var peeled = PeelMethodPointerLoad(expression, definitions, lookup);
        return ReferenceEquals(peeled, expression)
            ? null
            : TryUsageOf(peeled, expression, method, definitions, lookup, pointer);
    }

    /// <summary>
    /// <c>ldp xN, xM, [rgctx, #i * ptr]</c> 的高半：
    /// <c>load.compound_part(load.compound(table, i*ptr), 1)</c> 是槽 <c>i+1</c>。
    /// 整颗 compound 已经被收成 <c>metadata.type</c> 时，若该方法 / 类型表里
    /// 这个 Type 槽唯一，邻槽仍按表项收，不猜方法名。
    /// </summary>
    private static SemanticExpression? TryPackedPairSibling(
        SemanticExpression expression,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        long pointer)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            || !SemanticConstants.TryInt64(part.Arguments[1], out var lane)
            || lane < 1)
        {
            return null;
        }

        var evidence = expression.Evidence;
        if (TryMatchLoad(part.Arguments[0], definitions, out var table, out var slotOffset, pointer)
            && slotOffset >= 0
            && slotOffset % pointer == 0
            && slotOffset / pointer <= int.MaxValue - lane
            && TryMatchLoad(table, definitions, out var inner, out var rgctxOffset, pointer)
            && TryResolveTableSlotBinding(
                inner,
                rgctxOffset,
                checked((int)(slotOffset / pointer + lane)),
                method,
                definitions,
                lookup,
                out var packed))
        {
            return UsageExpression(packed, expression.Type, evidence);
        }

        if (lane < int.MinValue || lane > int.MaxValue)
        {
            return null;
        }

        return AdjacentUsageAfterTypeFold(
            part.Arguments[0],
            checked((int)lane),
            method,
            definitions,
            lookup,
            expression.Type,
            evidence);
    }

    private static SemanticExpression? AdjacentUsageAfterTypeFold(
        SemanticExpression typeValue,
        int delta,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        TypeConstraint type,
        EvidenceSet evidence)
    {
        var current = SemanticDefinitions.Deref(typeValue, definitions);
        if (!IsTypeUsage(current))
        {
            return null;
        }

        if (!TryUniqueTypeSlot(
                current,
                method,
                lookup,
                out var table,
                out var slot)
            || slot + delta < 0)
        {
            return null;
        }

        var adjacent = table == RgctxTableKind.Method
            ? lookup.FindRgctxSlot(method, slot + delta)
            : lookup.FindClassRgctxSlot(method.DeclaringType, slot + delta);
        return adjacent is { DisplayName.Length: > 0 }
            ? UsageExpression(adjacent, type, evidence)
            : null;
    }

    private static bool TryUniqueTypeSlot(
        SemanticExpression typeUsage,
        MethodKey method,
        IStaticFieldLookup lookup,
        out RgctxTableKind table,
        out int slot)
    {
        table = default;
        slot = -1;
        var found = 0;
        var methodLimit = Math.Max(64, lookup.RgctxSlotCount(method));
        var classLimit = Math.Max(64, lookup.ClassRgctxSlotCount(method.DeclaringType));
        var limit = Math.Max(methodLimit, classLimit);
        for (var index = 0; index < limit; index++)
        {
            if (index < methodLimit
                && lookup.FindRgctxSlot(method, index) is { } methodSlot
                && SameTypeUsage(typeUsage, methodSlot))
            {
                found++;
                table = RgctxTableKind.Method;
                slot = index;
            }

            if (index < classLimit
                && lookup.FindClassRgctxSlot(method.DeclaringType, index) is { } classSlot
                && SameTypeUsage(typeUsage, classSlot))
            {
                found++;
                table = RgctxTableKind.Class;
                slot = index;
            }
        }

        return found == 1;
    }

    private static bool SameTypeUsage(
        SemanticExpression typeUsage,
        MetadataUsageBinding slot)
    {
        if (slot.Kind != MetadataUsageKind.Type
            || typeUsage is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return false;
        }

        if (intrinsic.UsageType is { } identity && slot.Type is { } target)
        {
            return SharedStorageFacts.Same(identity, target, null);
        }

        if (string.Equals(intrinsic.Name, UsageName(slot), StringComparison.Ordinal))
        {
            return true;
        }

        if (slot.Type is { } declared
            && typeUsage.Type is TypeConstraint.ManagedReference { Type: { } used }
            && declared.Equals(used))
        {
            return true;
        }

        var display = TypeUsageDisplay(intrinsic.Name);
        return display.Length > 0
            && string.Equals(display, slot.DisplayName, StringComparison.Ordinal);
    }

    private static string TypeUsageDisplay(string name)
    {
        const string metadata = "metadata.type:";
        const string typeofPrefix = "typeof:";
        if (name.StartsWith(metadata, StringComparison.Ordinal))
        {
            return name[metadata.Length..];
        }

        return name.StartsWith(typeofPrefix, StringComparison.Ordinal)
            ? name[typeofPrefix.Length..]
            : "";
    }

    private static bool IsTypeUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && (name.StartsWith("metadata.type:", StringComparison.Ordinal)
            || name.StartsWith("typeof:", StringComparison.Ordinal));

    /// <summary>约束调用项解出的方法：在证据里记一笔，调用折叠据此按约束调用协议认（见 <see cref="MetadataUsageBinding.ConstrainedCall"/>）。</summary>
    internal const string ConstrainedCallRule = "rgctx.constrained";

    internal static EvidenceSet ConstrainedEvidence(EvidenceSet evidence) =>
        evidence.Add(new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, ConstrainedCallRule, "IL2CPP_RGCTX_DATA_CONSTRAINED"));

    private static SemanticExpression UsageExpression(
        MetadataUsageBinding binding,
        TypeConstraint type,
        EvidenceSet evidence)
    {
        evidence = binding.ConstrainedCall ? MethodInfoCallFolding.ConstrainedEvidence(evidence) : evidence;
        var name = UsageName(binding);
        if (binding.Kind == MetadataUsageKind.Type && binding.Type is { } typed)
        {
            return new SemanticExpression.RuntimeIntrinsic(
                name,
                [],
                new TypeConstraint.ManagedReference(typed, evidence),
                evidence) { UsageType = typed };
        }

        // 方法项的实例跟着 UsageMethod 走（值是 MethodInfo*，见 SharedGenericUseFolding.UsageInstantiationArgument）。
        return new SemanticExpression.RuntimeIntrinsic(name, [], type, evidence)
        {
            UsageMethod = binding.Method is { } method && (method.IsConstructed || method.DeclaringType.IsConstructed) ? method : null
        };
    }

    private enum RgctxTableKind
    {
        Method,
        Class
    }

    /// <summary>
    /// <c>ldp</c> 高半读过的那些局部：它们的定义是整颗 16 字节 compound，
    /// 不能先收成单个 Type 槽。
    /// </summary>
    private static HashSet<int> CollectPackedPairLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var locals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is not SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments.Length: >= 2
                    } part
                    || !SemanticConstants.TryInt64(part.Arguments[1], out var lane)
                    || lane < 1)
                {
                    continue;
                }

                if (part.Arguments[0] is SemanticExpression.Local local)
                {
                    locals.Add(local.Id);
                }

                if (SemanticDefinitions.Deref(part.Arguments[0], definitions)
                    is SemanticExpression.Local inner)
                {
                    locals.Add(inner.Id);
                }
            }
        }

        return locals;
    }

    private static bool IsPackedCompoundLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> packedLocals)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound"
            })
        {
            return false;
        }

        foreach (var id in packedLocals)
        {
            if (definitions.TryGetValue(id, out var definition)
                && SameCompoundLoad(definition, expression))
            {
                return true;
            }
        }

        return false;
    }

    private static bool SameCompoundLoad(SemanticExpression left, SemanticExpression right)
    {
        if (left is not SemanticExpression.RuntimeIntrinsic leftLoad
            || right is not SemanticExpression.RuntimeIntrinsic rightLoad
            || leftLoad.Name != "load.compound"
            || rightLoad.Name != "load.compound"
            || leftLoad.Arguments.Length != rightLoad.Arguments.Length
            || leftLoad.Arguments.Length < 1)
        {
            return false;
        }

        if (leftLoad.Arguments.Length >= 2)
        {
            if (!SemanticConstants.TryInt64(leftLoad.Arguments[1], out var leftOff)
                || !SemanticConstants.TryInt64(rightLoad.Arguments[1], out var rightOff)
                || leftOff != rightOff)
            {
                return false;
            }
        }

        if (leftLoad.Arguments[0] is SemanticExpression.Local leftLocal
            && rightLoad.Arguments[0] is SemanticExpression.Local rightLocal)
        {
            return leftLocal.Id == rightLocal.Id;
        }

        return leftLoad.Arguments[0] is SemanticExpression.RuntimeIntrinsic leftInner
            && rightLoad.Arguments[0] is SemanticExpression.RuntimeIntrinsic rightInner
            && StructuralEquality.Equal(leftInner, rightInner);
    }

    private static SemanticExpression? TryUsageOf(
        SemanticExpression candidate,
        SemanticExpression expression,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        long pointer)
    {
        if (!TryMatchLoad(candidate, definitions, out var table, out var slotOffset, pointer)
            || slotOffset < 0
            || slotOffset % pointer != 0
            || slotOffset / pointer > int.MaxValue)
        {
            return null;
        }

        var slot = checked((int)(slotOffset / pointer));
        if (TryMatchLoad(table, definitions, out var inner, out var rgctxOffset, pointer)
            && TryResolveTableSlotBinding(inner, rgctxOffset, slot, method, definitions, lookup, out var binding))
        {
            return UsageExpression(binding, expression.Type, expression.Evidence);
        }

        if (PeelCasts(SemanticDefinitions.Deref(candidate, definitions), definitions) is SemanticExpression.RuntimeIntrinsic
            {
                Operation: RuntimeOperation.Rgctx
            })
        {
            if (lookup.MethodInfoRgctxDataDisplacement is { } mOff
                && TryResolveTableSlotBinding(table, mOff, slot, method, definitions, lookup, out var directMethodBinding))
            {
                return UsageExpression(directMethodBinding, expression.Type, expression.Evidence);
            }

            if (lookup.ClassRgctxDataDisplacement is { } cOff
                && TryResolveTableSlotBinding(table, cOff, slot, method, definitions, lookup, out var directClassBinding))
            {
                return UsageExpression(directClassBinding, expression.Type, expression.Evidence);
            }
        }

        return null;
    }

    private static bool TryResolveTableSlotBinding(
        SemanticExpression inner,
        long rgctxOffset,
        int slot,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        out MetadataUsageBinding binding)
    {
        binding = default!;
        if (TryMethodInfoOwner(inner, method, definitions, lookup, out var ownerMethod))
        {
            if (BindingForTable(ownerMethod, slot, inner, rgctxOffset, definitions, lookup) is not { } resolved
                || string.IsNullOrWhiteSpace(resolved.DisplayName))
            {
                return false;
            }

            if (!ownerMethod.Equals(method) && ContainsOpenTypeParameter(resolved))
            {
                var instantiatedInCaller = ownerMethod.IsConstructed || ownerMethod.DeclaringType.IsConstructed;
                if (!instantiatedInCaller || !BindingOpenParametersInMethodScope(resolved, method))
                {
                    return false;
                }
            }

            binding = resolved;
            return true;
        }

        // 内联进来的构造泛型类静态方法（如 Span<byte>::op_Implicit / EqualityComparer<T>::get_Default）直接从 TypeInfo*->rgctx_data[slot] 取槽：
        if (lookup.ClassRgctxDataDisplacement is { } classOffset
            && rgctxOffset == classOffset
            && TryTypeInfoOwner(inner, definitions, out var ownerType)
            && (ownerType.IsConstructed || ownerType.Equals(method.DeclaringType))
            && lookup.FindClassRgctxSlot(ownerType, slot) is { } classBinding
            && !string.IsNullOrWhiteSpace(classBinding.DisplayName))
        {
            if (!ownerType.Equals(method.DeclaringType)
                && ContainsOpenTypeParameter(classBinding)
                && (!ownerType.IsConstructed || !BindingOpenParametersInMethodScope(classBinding, method)))
            {
                return false;
            }

            binding = classBinding;
            return true;
        }

        return false;
    }

    private static bool TryTypeInfoOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out TypeKey ownerType)
    {
        ownerType = default;
        var current = PeelCasts(SemanticDefinitions.Deref(expression, definitions), definitions);
        if (current is SemanticExpression.RuntimeIntrinsic { UsageType: { } usageType } && IsTypeUsage(current))
        {
            ownerType = usageType;
            return true;
        }

        if (IsTypeUsage(current) && current.Type is TypeConstraint.ManagedReference { Type: { } refType })
        {
            ownerType = refType;
            return true;
        }

        return false;
    }

    private static bool BindingOpenParametersInMethodScope(MetadataUsageBinding binding, MethodKey method)
    {
        if (binding.Type is { } t && !RuntimeStructureFolding.AnalysisOpenParametersInScope(t, method))
        {
            return false;
        }

        if (binding.Method is { } m)
        {
            if (!RuntimeStructureFolding.AnalysisOpenParametersInScope(m.DeclaringType, method))
            {
                return false;
            }

            foreach (var arg in m.Arguments)
            {
                if (!RuntimeStructureFolding.AnalysisOpenParametersInScope(arg, method))
                {
                    return false;
                }
            }
        }

        return true;
    }

    private static bool ContainsOpenTypeParameter(MetadataUsageBinding binding)
    {
        if (binding.Type is { } t && ContainsOpenTypeParameter(t, 0))
        {
            return true;
        }

        if (binding.Method is { } m)
        {
            if (ContainsOpenTypeParameter(m.DeclaringType, 0))
            {
                return true;
            }

            foreach (var arg in m.Arguments)
            {
                if (ContainsOpenTypeParameter(arg, 0))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool ContainsOpenTypeParameter(TypeKey key, int depth)
    {
        if (depth > 16)
        {
            return false;
        }

        if (RuntimeStructureQueries.IsUnboundTypeParameter(key))
        {
            return true;
        }

        foreach (var arg in key.Arguments)
        {
            if (ContainsOpenTypeParameter(arg, depth + 1))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 这颗值若是 RGCTX 槽里的类型（<c>method-&gt;rgctx_data[i]</c> / <c>klass-&gt;rgctx_data[i]</c>），给出收好的
    /// <c>metadata.type</c>；不是槽读、或槽里不是类型时为 null。给在本趟之前就要认出类的趟用（内联 CastclassClass 的被测类）。
    /// </summary>
    internal static SemanticExpression.RuntimeIntrinsic? TypeSlot(
        SemanticExpression expression,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup) =>
        lookup.PointerSize is { } pointer
        && pointer > 0
        && TryUsageOf(expression, expression, method, definitions, lookup, pointer) is SemanticExpression.RuntimeIntrinsic
        {
            Type: TypeConstraint.ManagedReference
        } usage
        && usage.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
            ? usage
            : null;

    /// <summary>
    /// RGCTX 槽是 MethodInfo* / TypeInfo*。codegen 再 ldr 一次 methodPointer
    /// （1 实参 load 或位移 0）。剥完之后整棵才能收成 metadata.method。
    /// 槽 0 自己也是位移 0，不能把表指针误当成槽。
    /// </summary>
    private static SemanticExpression PeelMethodPointerLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup)
    {
        var current = expression;
        for (var depth = 0; depth < 3; depth++)
        {
            var peeled = TryPeelMethodPointerLoad(current, definitions, lookup);
            if (ReferenceEquals(peeled, current))
            {
                return current;
            }

            current = peeled;
        }

        return current;
    }

    private static SemanticExpression TryPeelMethodPointerLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic
            || intrinsic.Name is not ("load.unknown" or "load.compound" or "load.compound_part")
            || intrinsic.Arguments.Length < 1)
        {
            return expression;
        }

        if (intrinsic.Arguments.Length >= 2
            && !(SemanticConstants.TryInt64(intrinsic.Arguments[1], out var displacement)
                && displacement == 0))
        {
            return expression;
        }

        var inner = intrinsic.Arguments[0];
        var pointer = lookup.PointerSize is { } p && p > 0 ? p : 8;
        if (!TryMatchLoad(inner, definitions, out var table, out _, pointer)
            || !TryMatchLoad(table, definitions, out _, out var rgctxOffset, pointer))
        {
            return expression;
        }

        var classTable = lookup.ClassRgctxDataDisplacement is { } classOffset
            && rgctxOffset == classOffset;
        var methodTable = lookup.MethodInfoRgctxDataDisplacement is { } methodOffset
            && rgctxOffset == methodOffset;
        return classTable || methodTable ? inner : expression;
    }

    /// <summary>
    /// <c>klass-&gt;rgctx_data</c> 用类型 token，<c>method-&gt;rgctx_data</c> 用方法
    /// token。位移相同（少见）时看中间有没有 <c>method-&gt;klass</c>，两张表绝不混查。
    /// </summary>
    private static MetadataUsageBinding? BindingForTable(
        MethodKey method,
        int slot,
        SemanticExpression inner,
        long rgctxOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup)
    {
        var classTable = lookup.ClassRgctxDataDisplacement is { } classOffset
            && rgctxOffset == classOffset;
        var methodTable = lookup.MethodInfoRgctxDataDisplacement is { } methodOffset
            && rgctxOffset == methodOffset;
        if (classTable && methodTable)
        {
            classTable = IsKlassLoadOfMethodInfo(inner, definitions, lookup);
            methodTable = !classTable;
        }

        if (classTable)
        {
            return lookup.FindClassRgctxSlot(method.DeclaringType, slot);
        }

        return methodTable ? lookup.FindRgctxSlot(method, slot) : null;
    }

    private static bool IsKlassLoadOfMethodInfo(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup) =>
        lookup.MethodInfoKlassDisplacement is { } klass
        && TryMatchLoad(expression, definitions, out var methodInfo, out var offset, lookup.PointerSize is { } p && p > 0 ? p : 8)
        && offset == klass
        && (IsRuntimeMethodInfo(methodInfo, definitions) || TryMetadataMethodKey(methodInfo, definitions, out _));

    private static bool IsRuntimeMethodInfo(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.RuntimeIntrinsic
        {
            Name: var name
        } && name.StartsWith("runtime.methodinfo", StringComparison.Ordinal);

    /// <summary>
    /// 识别 RGCTX 链的 MethodInfo* 根：既可以是当前方法自身的隐藏 <c>runtime.methodinfo</c>，
    /// 也可以是被内联进当前方法体的共享泛型被调方的 <c>metadata.method:...</c>（例如内联的 <c>UniTask&lt;T&gt;.Awaiter::GetResult</c>
    /// 从自身 <c>method-&gt;klass-&gt;rgctx_data[i]</c> 查接口类型 <c>IUniTaskSource&lt;T&gt;</c>）。
    /// </summary>
    private static bool TryMethodInfoOwner(
        SemanticExpression expression,
        MethodKey currentMethod,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        out MethodKey owner,
        int depth = 0)
    {
        owner = currentMethod;
        if (depth > 8)
        {
            return false;
        }

        var current = PeelCasts(SemanticDefinitions.Deref(expression, definitions), definitions);
        if (IsRuntimeMethodInfo(current, definitions))
        {
            owner = currentMethod;
            return true;
        }

        if (TryMetadataMethodKey(current, definitions, out owner))
        {
            return true;
        }

        return lookup.MethodInfoKlassDisplacement is { } klass
            && TryMatchLoad(current, definitions, out var methodInfo, out var offset, lookup.PointerSize is { } p && p > 0 ? p : 8)
            && offset == klass
            && TryMethodInfoOwner(methodInfo, currentMethod, definitions, lookup, out owner, depth + 1);
    }

    private static bool TryMetadataMethodKey(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out MethodKey methodKey)
    {
        methodKey = default;
        var current = PeelCasts(SemanticDefinitions.Deref(expression, definitions), definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
            || !name.StartsWith("metadata.method:", StringComparison.Ordinal))
        {
            return false;
        }

        if (intrinsic.UsageMethod is { } bound)
        {
            methodKey = bound;
            return true;
        }

        const string prefix = "metadata.method:";
        var body = name[prefix.Length..];
        uint? token = null;
        var bracket = body.LastIndexOf("[0x", StringComparison.Ordinal);
        if (bracket >= 0 && body.EndsWith(']'))
        {
            var hex = body[(bracket + 3)..^1];
            if (uint.TryParse(hex, System.Globalization.NumberStyles.HexNumber, System.Globalization.CultureInfo.InvariantCulture, out var parsed))
            {
                token = parsed;
            }

            body = body[..bracket];
        }

        var separator = body.LastIndexOf("::", StringComparison.Ordinal);
        if (separator <= 0 || separator + 2 >= body.Length)
        {
            return false;
        }

        var typePart = body[..separator];
        var methodPart = body[(separator + 2)..];
        var assemblySep = typePart.IndexOf(':');
        if (assemblySep <= 0 || assemblySep + 1 >= typePart.Length)
        {
            return false;
        }

        var assembly = typePart[..assemblySep];
        var fullType = typePart[(assemblySep + 1)..];
        var parsedType = FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullType);
        if (parsedType is null)
        {
            var lastDot = fullType.LastIndexOf('.');
            var ns = lastDot > 0 ? fullType[..lastDot] : "";
            var typeName = lastDot > 0 ? fullType[(lastDot + 1)..] : fullType;
            parsedType = new TypeKey(assembly, ns, typeName);
        }

        var arity = 0;
        var backtick = methodPart.LastIndexOf('`');
        var methodName = methodPart;
        if (backtick > 0 && int.TryParse(methodPart[(backtick + 1)..], out var parsedArity))
        {
            arity = parsedArity;
            methodName = methodPart[..backtick];
        }

        methodKey = new MethodKey(parsedType.Value, methodName, token, arity);
        return true;
    }

    private static SemanticExpression PeelCasts(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var i = 0; i < 6; i++)
        {
            current = SemanticDefinitions.Deref(current, definitions);
            if (current is SemanticExpression.Unary { Operator: "cast" } cast)
            {
                current = cast.Operand;
                continue;
            }

            break;
        }

        return current;
    }

    private static bool TryMatchLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression inner,
        out long displacement,
        long pointer = 8)
    {
        inner = expression;
        displacement = 0;
        var current = PeelCasts(SemanticDefinitions.Deref(expression, definitions), definitions);
        // 指针偏移后的 `[0]` 解引用（如 `cast(cast(metadata.method:...) + 32)[0]`）等价于 `load.unknown(base, 32)`。
        if (current is SemanticExpression.ArrayElement { Array: var arrayExpr, Index: var indexExpr, Second: null }
            && SemanticConstants.TryInt64(indexExpr, out var elemIndex)
            && elemIndex == 0)
        {
            if (TryAddressDisplacement(arrayExpr, definitions, out var elemBase, out var elemAdded))
            {
                inner = elemBase;
                displacement = elemAdded;
                return true;
            }

            inner = arrayExpr;
            displacement = 0;
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Operation: RuntimeOperation.Rgctx,
                Arguments: [var rgctxTable, var rgctxIndex, ..]
            }
            && pointer > 0
            && TryRgctxConstantIndex(rgctxIndex, definitions, out var slotIdx)
            && slotIdx >= 0
            && slotIdx <= long.MaxValue / pointer)
        {
            inner = rgctxTable;
            displacement = slotIdx * pointer;
            return true;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic
            || intrinsic.Name is not ("load.unknown" or "load.compound" or "load.compound_part")
            || intrinsic.Arguments.Length < 1)
        {
            return false;
        }

        if (intrinsic.Name == "load.compound_part")
        {
            // load.compound_part(pair, lane)：把 pair 里的第 0/1 槽（每槽 8B）转换成对内层 load.compound 基址的偏移。
            if (intrinsic.Arguments.Length < 2
                || !SemanticConstants.TryInt64(intrinsic.Arguments[1], out var lane)
                || lane is not (0 or 1))
            {
                return false;
            }

            if (!TryMatchLoad(intrinsic.Arguments[0], definitions, out var pairBase, out var pairDisp, pointer))
            {
                return false;
            }

            inner = pairBase;
            displacement = pairDisp + lane * pointer;
            return true;
        }

        // 一实参的 `load(table)` 就是第 0 槽（`ldr x0, [x8]`）。
        if (intrinsic.Arguments.Length >= 2
            && !SemanticConstants.TryInt64(intrinsic.Arguments[1], out displacement))
        {
            return false;
        }

        // 共享泛型常把 `method->klass` 或表槽地址编成先算地址再 ldr：
        // `load(address_writeback(method, klassOff))` 或 `load(method + klassOff)` / `load(table + slotOff)`。
        // 剥开基址上的常量偏移并累加到 displacement，使下游按 (根, 偏移) 统一匹配。
        if (TryAddressDisplacement(intrinsic.Arguments[0], definitions, out var addressBase, out var added))
        {
            inner = addressBase;
            displacement += added;
            return true;
        }

        inner = intrinsic.Arguments[0];
        return true;
    }

    private static bool TryAddressDisplacement(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression baseExpression,
        out long displacement)
    {
        baseExpression = expression;
        displacement = 0;
        var current = PeelCasts(SemanticDefinitions.Deref(expression, definitions), definitions);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.address_writeback",
                Arguments.Length: >= 2
            } writeback
            && SemanticConstants.TryInt64(writeback.Arguments[1], out displacement)
            && IsRuntimeMethodInfo(writeback.Arguments[0], definitions))
        {
            baseExpression = writeback.Arguments[0];
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "ptr.sub",
                Arguments: [var a, var b]
            } ptr)
        {
            if (SemanticConstants.TryInt64(b, out var right))
            {
                baseExpression = a;
                displacement = ptr.Name == "ptr.sub" ? -right : right;
                return true;
            }

            if (ptr.Name == "ptr.add" && SemanticConstants.TryInt64(a, out var left))
            {
                baseExpression = b;
                displacement = left;
                return true;
            }
        }

        if (current is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary)
        {
            if (SemanticConstants.TryInt64(binary.Right, out var right))
            {
                baseExpression = binary.Left;
                displacement = binary.Operator is "-" or "sub" ? -right : right;
                return true;
            }

            if (binary.Operator is "+" or "add" && SemanticConstants.TryInt64(binary.Left, out var left))
            {
                baseExpression = binary.Right;
                displacement = left;
                return true;
            }
        }

        return false;
    }

    private static string UsageName(MetadataUsageBinding usage)
    {
        var kind = usage.Kind.ToString().ToLowerInvariant();
        return $"metadata.{kind}:{usage.DisplayName}";
    }

    private static bool TryRgctxConstantIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out long index)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            current = SemanticDefinitions.Deref(current, definitions);
            if (SemanticConstants.TryInt64(current, out index))
            {
                return true;
            }

            if (current is SemanticExpression.Unary
                {
                    Operator: "cast" or "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" or "copy",
                    Operand: var inner
                })
            {
                current = inner;
                continue;
            }

            break;
        }

        index = 0;
        return false;
    }

    }

    private static class TypeHandleSolver
    {
    private static readonly TypeKey SystemType = new("mscorlib.dll", "System", "Type");

    /// <summary>IL2CPP 中 <c>Il2CppClass::byval_arg</c> 相对类头的固定偏移（image / gc_desc / name / namespaze 共 4 个指针 = 32 字节，Unity 2020–6000 不变）。</summary>
    private const long ByValArgOffset = 32;

    public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.CollectSeeingThroughCopies(method);
        var multiHandleLocals = CollectMultiAssignedTypeHandleLocals(method, definitions);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Rewrite(statement, definitions, multiHandleLocals, ref folded);
                changed |= !ReferenceEquals(next, statement);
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

        return rewritten.Count == 0
            ? (method, 0)
            : (
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// 多分支合流赋值的 <c>RuntimeTypeHandle</c> 局部（各臂分别赋 <c>typeof(T1) + 32</c> / <c>typeof(T2)</c>，
    /// 汇合处统一调 <c>Type.GetTypeFromHandle(local)</c>）：每处赋值都可解析为 <c>typeof(T)</c> 且所有使用点都是
    /// <c>GetTypeFromHandle(local)</c> 或 <c>System.Type</c> 时，直接把各臂改成 <c>typeof(T)</c>、汇合处省掉 <c>GetTypeFromHandle</c>。
    /// </summary>
    private static HashSet<int> CollectMultiAssignedTypeHandleLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var assignments = new Dictionary<int, List<SemanticExpression>>();
        var handleCalls = new HashSet<int>();
        var otherUses = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!assignments.TryGetValue(target.Id, out var list))
                {
                    list = [];
                    assignments[target.Id] = list;
                }

                list.Add(value);
                ScanUses(value, inHandleCall: false);
                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                ScanUses(root, inHandleCall: false);
            }
        }

        var result = new HashSet<int>();
        foreach (var (id, values) in assignments)
        {
            if (values.Count >= 2
                && handleCalls.Contains(id)
                && !otherUses.Contains(id)
                && values.All(value => TryTypeof(value, definitions) is not null))
            {
                result.Add(id);
            }
        }

        return result;

        void ScanUses(SemanticExpression expression, bool inHandleCall)
        {
            if (expression is SemanticExpression.Call call
                && IsGetTypeFromHandle(call)
                && call.Arguments is [var arg])
            {
                var peeled = PeelHandleWrapper(arg);
                if (peeled is SemanticExpression.Local local)
                {
                    handleCalls.Add(local.Id);
                    return;
                }

                ScanUses(arg, inHandleCall: true);
                return;
            }

            if (expression is SemanticExpression.Local used)
            {
                if (!inHandleCall)
                {
                    otherUses.Add(used.Id);
                }

                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                ScanUses(child, inHandleCall: false);
            }
        }
    }

    private static SemanticExpression PeelHandleWrapper(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Unary unary)
            {
                current = unary.Operand;
                continue;
            }

            if (current is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "RuntimeTypeHandle" } }, Arguments: [var inner] })
            {
                current = inner;
                continue;
            }

            break;
        }

        return current;
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        ref int folded)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } multiAssign
            && multiHandleLocals.Contains(target.Id)
            && TryTypeof(value, definitions) is { } multiTypeOf)
        {
            folded++;
            var typedTarget = target with { Type = new TypeConstraint.ManagedReference(SystemType, target.Evidence) };
            return multiAssign with { Target = typedTarget, Value = WithSystemType(multiTypeOf) };
        }

        return statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(
                    assign.Value,
                    definitions,
                    multiHandleLocals,
                    ExpectedType(assign.Target),
                    ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, multiHandleLocals, null, ref folded)
            },
            SemanticStatement.Return { Value: { } returnedValue } returned =>
                returned with { Value = Rewrite(returnedValue, definitions, multiHandleLocals, null, ref folded) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, definitions, multiHandleLocals, null, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, definitions, multiHandleLocals, null, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteAll(store.Arguments, definitions, multiHandleLocals, ref folded)
            },
            _ => statement
        };
    }

    private static ImmutableArray<SemanticExpression> RewriteAll(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, multiHandleLocals, null, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        TypeConstraint? expected,
        ref int folded)
    {
        if (TryTypeFromHandle(expression, definitions, multiHandleLocals, ref folded) is { } typeOf)
        {
            return typeOf;
        }

        if (TryBareTypeof(expression, definitions, expected, ref folded) is { } bare)
        {
            return bare;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, multiHandleLocals, null, ref folded)
                    : null,
                Arguments = RewriteCallArguments(call, definitions, multiHandleLocals, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } fieldReceiver
                    ? Rewrite(fieldReceiver, definitions, multiHandleLocals, null, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, multiHandleLocals, null, ref folded),
                Right = Rewrite(binary.Right, definitions, multiHandleLocals, null, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, definitions, multiHandleLocals, null, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteAll(intrinsic.Arguments, definitions, multiHandleLocals, ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteAll(created.Arguments, definitions, multiHandleLocals, ref folded)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, multiHandleLocals, null, ref folded),
                Index = Rewrite(element.Index, definitions, multiHandleLocals, null, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, multiHandleLocals, null, ref folded) : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambdaBody(lambda.Body, definitions, multiHandleLocals, ref folded)
            },
            SemanticExpression.Await awaitExpression => awaitExpression with
            {
                Expression = Rewrite(awaitExpression.Expression, definitions, multiHandleLocals, null, ref folded)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticStatement> RewriteLambdaBody(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticStatement>(body.Length);
        var changed = false;
        foreach (var statement in body)
        {
            var next = Rewrite(statement, definitions, multiHandleLocals, ref folded);
            changed |= !ReferenceEquals(next, statement);
            builder.Add(next);
        }

        return changed ? builder.ToImmutable() : body;
    }

    private static ImmutableArray<SemanticExpression> RewriteCallArguments(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        ref int folded)
    {
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return call.Arguments;
        }

        var builder = call.Arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                definitions,
                multiHandleLocals,
                ParameterType(call, index),
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression? TryTypeFromHandle(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        ref int folded)
    {
        if (expression is not SemanticExpression.Call call
            || !IsGetTypeFromHandle(call)
            || call.Arguments.Length != 1)
        {
            return null;
        }

        if (PeelHandleWrapper(call.Arguments[0]) is SemanticExpression.Local multiLocal
            && multiHandleLocals.Contains(multiLocal.Id))
        {
            folded++;
            return multiLocal with { Type = new TypeConstraint.ManagedReference(SystemType, multiLocal.Evidence) };
        }

        if (TryTypeof(call.Arguments[0], definitions) is not { } typeOf)
        {
            return null;
        }

        folded++;
        return WithSystemType(typeOf);
    }

    private static SemanticExpression? TryBareTypeof(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeConstraint? expected,
        ref int folded)
    {
        if (TryTypeof(expression, definitions) is not { } typeOf)
        {
            return null;
        }

        var needsType = expected is { } wanted && IsSystemType(wanted)
            || expression is SemanticExpression.RuntimeIntrinsic { Arguments.Length: > 0 };
        if (!needsType)
        {
            return null;
        }

        if (typeOf is SemanticExpression.RuntimeIntrinsic intrinsic
            && (!intrinsic.Arguments.IsDefaultOrEmpty || !IsSystemType(intrinsic.Type)))
        {
            folded++;
            return WithSystemType(intrinsic with { Arguments = [] });
        }

        if (!IsSystemType(typeOf.Type))
        {
            folded++;
            return WithSystemType(typeOf);
        }

        return null;
    }

    private static SemanticExpression? TryTypeof(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined))
            {
                current = defined;
                continue;
            }

            // GetTypeFromHandle 的形参是 RuntimeTypeHandle：codegen 会先
            // `(RuntimeTypeHandle)typeof(T)` / `new RuntimeTypeHandle(...)` / `&klass->byval_arg`（klass + 32）。
            if (current is SemanticExpression.Unary unary)
            {
                current = unary.Operand;
                continue;
            }

            if (current is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "RuntimeTypeHandle" } }, Arguments: [var handleArg] })
            {
                current = handleArg;
                continue;
            }

            if (TryUnwrapByValArg(current) is { } klass)
            {
                current = klass;
                continue;
            }

            return IsTypeof(current) ? current : null;
        }

        return IsTypeof(current) ? current : null;
    }

    /// <summary><c>klass + 32</c> / <c>ptr.add(klass, 32)</c>：取 <c>&amp;Il2CppClass::byval_arg</c> 作为 <c>Il2CppType*</c>（<c>RuntimeTypeHandle</c>）。</summary>
    private static SemanticExpression? TryUnwrapByValArg(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }
                when SemanticConstants.TryInt64(right, out var offR) && offR == ByValArgOffset => left,
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }
                when SemanticConstants.TryInt64(left, out var offL) && offL == ByValArgOffset => right,
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] }
                when SemanticConstants.TryInt64(right, out var offR) && offR == ByValArgOffset => left,
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] }
                when SemanticConstants.TryInt64(left, out var offL) && offL == ByValArgOffset => right,
            _ => null
        };

    private static SemanticExpression WithSystemType(SemanticExpression expression)
    {
        var type = new TypeConstraint.ManagedReference(SystemType, expression.Evidence);
        return WithArguments(expression) with { Type = type };
    }

    /// <summary>
    /// 换成 System.Type 之前，令牌自己的类型是封闭泛型（<c>List&lt;int&gt;</c>）时把实参写进名字（见 <see cref="TypeofName"/>）：
    /// usage 名不带实参，类型一换掉实参就没了，发射时只能按 arity 补 object。
    /// </summary>
    private static SemanticExpression WithArguments(SemanticExpression expression)
    {
        var key = expression.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue { Type: { } value } => value,
            _ => (TypeKey?)null
        };
        return expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && key is { IsConstructed: true } constructed
            && intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out _, out var fullName)
            && fullName == constructed.FullName
                ? intrinsic with { Name = "metadata.type:" + TypeofName.Of(constructed) }
                : expression;
    }

    private static bool IsGetTypeFromHandle(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        if (!name.EndsWith("GetTypeFromHandle", StringComparison.Ordinal))
        {
            return false;
        }

        return call.Method is not { } method
            || method.DeclaringType.Name == "Type"
                && method.DeclaringType.Namespace == "System";
    }

    private static bool IsTypeof(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic || FactDbSemanticAdapters.TryExtractSymbolicMetadataSlot(intrinsic, out _))
        {
            return false;
        }

        return intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
            || FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out _, out _);
    }

    private static TypeConstraint? ExpectedType(SemanticExpression target) =>
        target.Type;

    private static TypeConstraint? ParameterType(SemanticExpression.Call call, int index)
    {
        if (!call.ParameterTypes.IsDefaultOrEmpty
            && index < call.ParameterTypes.Length)
        {
            return call.ParameterTypes[index];
        }

        return IsSystemTypeName(call.Method?.DeclaringType, "Type")
            && (call.Method?.Name ?? call.DisplayName) is "GetTypeFromHandle"
                ? new TypeConstraint.ManagedValue(
                    new TypeKey("mscorlib.dll", "System", "RuntimeTypeHandle"),
                    call.Evidence)
                : null;
    }

    private static bool IsSystemType(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
            && IsSystemTypeName(key, "Type");

    private static bool IsSystemTypeName(TypeKey? type, string name) =>
        type is { } key
        && key.Namespace == "System"
        && key.Name == name;

    }

    private static class GenericTypeofCallSolver
    {
    public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method, INamedMethodResolver? resolver)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (resolver is null)
        {
            return (method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var uses = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                SemanticSubstitution.CountUses(statement, uses);
            }
        }

        var cache = new Dictionary<MethodKey, IReadOnlyList<DispatchMethodInfo>>();

        // 第一遍：找候选。调用结果多半先落在一个局部，`as` 再读它（`x = AddComponent(typeof(T)); r = x as T`）；
        // 该局部的每一次读都得是同一个 `as`，改写成泛型调用后 x 本身就是 T。
        var viaLocal = new Dictionary<int, (SemanticExpression.Call Generic, TypeConstraint Type, int AsUses)>();
        var rejected = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                SemanticExpressionMap.Map(statement, expression =>
                {
                    if (expression is SemanticExpression.Unary
                        {
                            Operator: "as" or "cast",
                            Operand: SemanticExpression.Local local,
                            Type: TypeConstraint.ManagedReference { Type: not null } asType
                        }
                        && !rejected.Contains(local.Id)
                        && definitions.TryGetValue(local.Id, out var definition)
                        && definition is SemanticExpression.Call defined)
                    {
                        if (viaLocal.TryGetValue(local.Id, out var known))
                        {
                            if (TypesAgree(known.Type, asType))
                            {
                                viaLocal[local.Id] = (known.Generic, known.Type, known.AsUses + 1);
                            }
                            else
                            {
                                viaLocal.Remove(local.Id);
                                rejected.Add(local.Id);
                            }
                        }
                        else if (TryFoldCall(defined, asType, method.Method, definitions, resolver, cache, out var generic))
                        {
                            viaLocal[local.Id] = (generic, asType, 1);
                        }
                        else
                        {
                            rejected.Add(local.Id);
                        }
                    }

                    return expression;
                });
            }
        }

        foreach (var (id, candidate) in viaLocal.ToArray())
        {
            if (candidate.AsUses != uses.GetValueOrDefault(id))
            {
                viaLocal.Remove(id);
            }
        }

        // 第二遍：改写。直接 `M(typeof(T)) as T` 就地换；经局部的把定义换成泛型调用、局部定成 T、`as` 去掉。
        var folded = 0;
        var rebuilt = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: SemanticExpression.Call } assign
                    && viaLocal.TryGetValue(assigned.Id, out var chosen))
                {
                    folded++;
                    statements.Add(assign with
                    {
                        Target = assigned with { Type = chosen.Type },
                        Value = chosen.Generic
                    });
                    continue;
                }

                statements.Add(SemanticExpressionMap.Map(statement, expression =>
                {
                    switch (expression)
                    {
                        case SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary
                            when viaLocal.TryGetValue(operand.Id, out var through) && unary.Operator is "as" or "cast":
                            return operand with { Type = through.Type };
                        case SemanticExpression.Local local when viaLocal.TryGetValue(local.Id, out var retyped):
                            return local with { Type = retyped.Type };
                        case SemanticExpression.Unary
                        {
                            Operator: "as" or "cast",
                            Operand: SemanticExpression.Call call,
                            Type: TypeConstraint.ManagedReference { Type: not null } asType
                        } when TryFoldCall(call, asType, method.Method, definitions, resolver, cache, out var generic):
                            folded++;
                            return generic;
                        default:
                            return expression;
                    }
                }));
            }

            rebuilt.AddBlock(new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors));
        }

        if (folded == 0)
        {
            return (method, 0);
        }

        rebuilt.EntryBlockId = method.EntryBlockId;
        foreach (var diagnostic in method.Diagnostics.Items)
        {
            rebuilt.Diagnostics.Add(diagnostic);
        }

        return (rebuilt, folded);
    }

    private static bool TypesAgree(TypeConstraint left, TypeConstraint right) =>
        KeyOf(left) is { } l && KeyOf(right) is { } r && SameType(l, r);

    private static bool TryFoldCall(
        SemanticExpression.Call call,
        TypeConstraint.ManagedReference asType,
        MethodKey current,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        INamedMethodResolver resolver,
        Dictionary<MethodKey, IReadOnlyList<DispatchMethodInfo>> cache,
        out SemanticExpression.Call generic)
    {
        generic = call;
        if (call.Method is not { } key
            || asType.Type is not { } target
            || key.GenericArity != 0
            || key.IsConstructed
            || call.Dispatch is CallDispatch.LocalFunction
            || call.StructureReturn is not null)
        {
            return false;
        }

        // 实参里恰好一个 typeof(T)（可能先落在局部里），且 T 就是 as 的目标。
        var typeArgument = -1;
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (!TryTypeof(call.Arguments[index], definitions, out var argumentType))
            {
                continue;
            }

            if (typeArgument >= 0 || !SameType(argumentType, target))
            {
                return false;
            }

            typeArgument = index;
        }

        if (typeArgument < 0)
        {
            return false;
        }

        if (!cache.TryGetValue(key, out var overloads))
        {
            var declaring = key.DeclaringType;
            var fullName = string.IsNullOrEmpty(declaring.Namespace) ? declaring.Name : $"{declaring.Namespace}.{declaring.Name}";
            overloads = resolver.ResolveNamedMethods($"metadata.method:{declaring.Assembly}:{fullName}::{key.Name}");
            cache[key] = overloads;
        }

        DispatchMethodInfo? candidate = null;
        foreach (var overload in overloads)
        {
            if (overload.Method.GenericArity != 1
                || overload.ParameterCount != call.Arguments.Length - 1
                || overload.IsStatic is { } isStatic && isStatic != (call.Receiver is null)
                || !ParametersLineUp(call, typeArgument, overload))
            {
                continue;
            }

            if (candidate is not null)
            {
                Trace(key, target, overloads, "多个候选");
                return false;
            }

            candidate = overload;
        }

        if (candidate is null)
        {
            Trace(key, target, overloads, "没有候选");
            return false;
        }

        if (candidate.ReturnType is { } candidateReturn
            && !IsGenericParameter(candidateReturn)
            && KeyOf(candidateReturn) is { } retKey
            && retKey is not { Namespace: "System", Name: "Object" }
            && !SameType(retKey, target))
        {
            Trace(key, target, overloads, "返回类型与目标不兼容");
            return false;
        }

        // 正在反编译的就是这个泛型便捷包装：再写成 M<T>() 是对自身递归。
        // 只挡当前方法；调用方内联进来的同一形状照常收。
        if (IsCurrentMethod(current, candidate.Method))
        {
            Trace(key, target, overloads, "当前方法自身");
            return false;
        }

        var remaining = ImmutableArray.CreateBuilder<SemanticExpression>(call.Arguments.Length - 1);
        var parameterTypes = call.ParameterTypes.IsDefaultOrEmpty || call.ParameterTypes.Length != call.Arguments.Length
            ? null
            : ImmutableArray.CreateBuilder<TypeConstraint>(call.Arguments.Length - 1);
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (index == typeArgument)
            {
                continue;
            }

            remaining.Add(call.Arguments[index]);
            parameterTypes?.Add(call.ParameterTypes[index]);
        }

        generic = call with
        {
            Method = candidate.Method with { GenericArguments = [target] },
            Arguments = remaining.MoveToImmutable(),
            ParameterTypes = parameterTypes?.MoveToImmutable() ?? default,
            Type = asType
        };
        return true;
    }

    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_GENERIC_TYPEOF") == "1";

    private static void Trace(MethodKey key, TypeKey target, IReadOnlyList<DispatchMethodInfo> overloads, string reason)
    {
        if (!s_trace)
        {
            return;
        }

        var listed = string.Join(
            "; ",
            overloads.Select(overload =>
                $"{overload.Name}`{overload.Method.GenericArity}({overload.ParameterCount}) static={overload.IsStatic}"));
        Console.Error.WriteLine($"[generic-typeof] {key} typeof({target.Namespace}.{target.Name}): {reason}; 重载: [{listed}]");
    }

    /// <summary>
    /// 非泛型那份去掉 typeof 位之后，其余形参与泛型重载逐位同型；泛型形参（没有程序集的占位 <c>T</c>）接受任何实参。
    /// 两边都缺形参类型时按个数放行——个数与静态性已经对上。
    /// </summary>
    private static bool ParametersLineUp(SemanticExpression.Call call, int typeArgument, DispatchMethodInfo overload)
    {
        if (overload.ParameterTypes.IsDefaultOrEmpty
            || call.ParameterTypes.IsDefaultOrEmpty
            || call.ParameterTypes.Length != call.Arguments.Length)
        {
            return true;
        }

        var position = 0;
        for (var index = 0; index < call.ParameterTypes.Length; index++)
        {
            if (index == typeArgument)
            {
                continue;
            }

            var declared = overload.ParameterTypes[position++];
            if (IsGenericParameter(declared))
            {
                continue;
            }

            if (!SameConstraint(declared, call.ParameterTypes[index]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsGenericParameter(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key } && string.IsNullOrEmpty(key.Assembly)
        || type is TypeConstraint.ManagedValue { Type: { } valueKey } && string.IsNullOrEmpty(valueKey.Assembly);

    private static bool SameConstraint(TypeConstraint left, TypeConstraint right)
    {
        var leftKey = KeyOf(left);
        var rightKey = KeyOf(right);
        if (leftKey is { } l && rightKey is { } r)
        {
            return SameType(l, r);
        }

        return leftKey is null && rightKey is null && left.GetType() == right.GetType();
    }

    private static TypeKey? KeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.ManagedValue { Type: { } key } => key,
        _ => null
    };

    private static bool TryTypeof(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out TypeKey type)
    {
        type = default;
        if (expression is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition))
        {
            expression = definition;
        }

        if (expression is SemanticExpression.Unary unary)
        {
            expression = unary.Operand;
            if (expression is SemanticExpression.Local inner
                && definitions.TryGetValue(inner.Id, out var innerDefined))
            {
                expression = innerDefined;
            }
        }

        // usage 槽读出来的 typeof 常包着一层 `metadata.type:T(metadata.type:T(slot…))`，实参不为空也照认。
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out var assembly, out var fullName)
            || FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is not { } key)
        {
            return false;
        }

        type = key;
        return true;
    }

    /// <summary>字面量与签名两边的程序集名可能一个带 .dll 一个不带、或一边为空：比命名空间 + 名字及泛型实参。</summary>
    private static bool SameType(TypeKey left, TypeKey right) =>
        string.Equals(left.Namespace, right.Namespace, StringComparison.Ordinal)
        && string.Equals(left.Name, right.Name, StringComparison.Ordinal)
        && left.Arguments.Length == right.Arguments.Length
        && left.Arguments.Zip(right.Arguments).All(pair => SameType(pair.First, pair.Second));

    /// <summary>
    /// 当前方法就是候选泛型重载：token 对得上，或同类型同名且当前已是泛型/膨胀。
    /// 膨胀实例的 Name 有时写成 <c>M&lt;T&gt;</c>，GenericArity 仍是 0。
    /// </summary>
    private static bool IsCurrentMethod(MethodKey current, MethodKey candidate)
    {
        if (!TypeKey.SameDefinition(current.DeclaringType, candidate.DeclaringType))
        {
            return false;
        }

        if (current.Token is { } left && candidate.Token is { } right)
        {
            return left == right;
        }

        return NamesMatch(current, candidate)
            && (current.GenericArity == candidate.GenericArity
                || current.IsConstructed
                || current.GenericArity == 1);
    }

    private static bool NamesMatch(MethodKey current, MethodKey candidate)
    {
        if (string.Equals(current.Name, candidate.Name, StringComparison.Ordinal))
        {
            return true;
        }

        return current.Name.StartsWith(candidate.Name + "<", StringComparison.Ordinal)
            || candidate.Name.StartsWith(current.Name + "<", StringComparison.Ordinal);
    }

    }
}
