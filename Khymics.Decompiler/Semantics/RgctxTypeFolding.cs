using System.Collections.Generic;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RgctxTypeFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把共享泛型里的 <c>load(klass-&gt;rgctx_data[i])</c> / <c>load(method-&gt;rgctx_data[i])</c>
/// 收成已经落地的 <c>metadata.type</c> / <c>metadata.method</c>。
///
/// 非共享方法的 TypeInfo 在 GOT usage 槽里，lowering 就能写成 typeof。共享泛型没有
/// 那条槽，codegen 按 libil2cpp <c>il2cpp_rgctx_data</c> 从隐藏 <c>MethodInfo*</c>
/// 走到膨胀类。<c>klass-&gt;rgctx_data</c> 查类型 token，<c>method-&gt;rgctx_data</c>
/// 查方法 token。偏移来自画像；对不上就原样留着。
///
/// 必须在 <see cref="ClassInitGuardFolding"/> 之后跑：过早收成 typeof 会让 Init 钻石
/// 的 klass 根变成 usage，守卫认不出来。
/// </summary>
public static class RgctxTypeFolding
{
    public static RgctxTypeFoldingResult Apply(
        SemanticMethod method,
        IStaticFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null
            || lookup.PointerSize is not { } pointer
            || pointer <= 0)
        {
            return new RgctxTypeFoldingResult(method, 0);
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
                for (var index = 0; index < statements.Count; index++)
                {
                    var next = Rewrite(
                        statements[index],
                        current.Method,
                        definitions,
                        lookup,
                        pointer,
                        packedLocals,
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
                break;
            }

            totalFolded += folded;
            current = SemanticReachability.KeepReachable(current, rewritten);
        }

        return totalFolded == 0
            ? new RgctxTypeFoldingResult(method, 0)
            : new RgctxTypeFoldingResult(current, totalFolded);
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
                    ref folded)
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
                    : null
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(
                    intrinsic.Arguments,
                    method,
                    definitions,
                    lookup,
                    pointer,
                    packedLocals,
                    ref folded)
            },
            _ => expression
        };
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
            || lane < 1
            || lane > 1)
        {
            return null;
        }

        var evidence = expression.Evidence;
        if (TryMatchLoad(part.Arguments[0], definitions, out var table, out var slotOffset)
            && slotOffset >= 0
            && slotOffset % pointer == 0
            && slotOffset / pointer <= int.MaxValue - lane
            && TryMatchLoad(table, definitions, out var inner, out var rgctxOffset)
            && TryMethodInfoOwner(inner, method, definitions, lookup, out var ownerMethod)
            && BindingForTable(
                ownerMethod,
                checked((int)(slotOffset / pointer + lane)),
                inner,
                rgctxOffset,
                definitions,
                lookup) is { } packed
            && !string.IsNullOrWhiteSpace(packed.DisplayName))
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
        evidence = binding.ConstrainedCall ? ConstrainedEvidence(evidence) : evidence;
        var name = UsageName(binding);
        if (binding.Kind == MetadataUsageKind.Type && binding.Type is { } typed)
        {
            return new SemanticExpression.RuntimeIntrinsic(
                name,
                [],
                new TypeConstraint.ManagedReference(typed, evidence),
                evidence);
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
            && string.Equals(leftInner.Name, rightInner.Name, StringComparison.Ordinal);
    }

    private static SemanticExpression? TryUsageOf(
        SemanticExpression candidate,
        SemanticExpression expression,
        MethodKey method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        long pointer)
    {
        if (!TryMatchLoad(candidate, definitions, out var table, out var slotOffset)
            || slotOffset < 0
            || slotOffset % pointer != 0
            || slotOffset / pointer > int.MaxValue)
        {
            return null;
        }

        var slot = checked((int)(slotOffset / pointer));
        if (!TryMatchLoad(table, definitions, out var inner, out var rgctxOffset)
            || !TryMethodInfoOwner(inner, method, definitions, lookup, out var ownerMethod)
            || BindingForTable(ownerMethod, slot, inner, rgctxOffset, definitions, lookup)
                is not { } binding
            || string.IsNullOrWhiteSpace(binding.DisplayName))
        {
            return null;
        }

        // 内联进来的外部泛型被调方（metadata.method:...，不同于当前方法）：FindRgctxSlot / FindClassRgctxSlot 按开放定义查表，
        // 返回含裸泛型形参的类型或方法（如 `T`、`List<T>`、`IUniTaskSource<T>`、`Foo.Bar<T>`）时，
        // 绝不可把未实例化的外部形参泄漏进当前方法，留给下游 RuntimeStructureFolding 按 usage 槽上的闭合 MethodSpec 实参实例化。
        if (!ownerMethod.Equals(method) && ContainsOpenTypeParameter(binding))
        {
            return null;
        }

        return UsageExpression(binding, expression.Type, expression.Evidence);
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

        if (string.IsNullOrEmpty(key.Assembly) && string.IsNullOrEmpty(key.Namespace))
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
        if (!TryMatchLoad(inner, definitions, out var table, out _)
            || !TryMatchLoad(table, definitions, out _, out var rgctxOffset))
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
        && TryMatchLoad(expression, definitions, out var methodInfo, out var offset)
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
            && TryMatchLoad(current, definitions, out var methodInfo, out var offset)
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
        out long displacement)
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

            if (!TryMatchLoad(intrinsic.Arguments[0], definitions, out var pairBase, out var pairDisp))
            {
                return false;
            }

            inner = pairBase;
            displacement = pairDisp + lane * 8;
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
}
