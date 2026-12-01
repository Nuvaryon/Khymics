using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

public readonly record struct SharedGenericFieldFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 完整泛型共享的实例字段：codegen 不发 <c>this.field</c> 的固定偏移，
/// 而是 <c>get_instance_field_data_pointer(obj, &amp;klass-&gt;fields[i])</c>
/// （libil2cpp 2021.2+，<c>il2cpp-codegen.h</c>）。字段表指针、
/// <c>sizeof(FieldInfo)</c> 都来自画像；量不到整趟不做。
///
/// 源码就是普通字段读写。<c>assert_field_size</c> 只在 Debug 断言，删掉。
/// </summary>
public static class SharedGenericFieldFolding
{
    public static SharedGenericFieldFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is not IStaticFieldLookup layout)
        {
            return new SharedGenericFieldFoldingResult(method, 0);
        }

        var hasFieldTable = layout.ClassFieldsDisplacement is { } fieldsOffset
            && fieldsOffset >= 0
            && layout.FieldInfoSize is { } fieldSize
            && fieldSize > 0;
        var hasRgctxFieldOffset = ContainsRgctxFieldOffset(method);
        if (!hasFieldTable && !hasRgctxFieldOffset)
        {
            return new SharedGenericFieldFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.CollectSeeingThroughCopies(method);
        var context = new FoldContext(
            method,
            lookup,
            layout,
            definitions,
            hasFieldTable ? layout.ClassFieldsDisplacement!.Value : -1,
            hasFieldTable ? layout.FieldInfoSize!.Value : 0);
        var addresses = CollectAddressLocals(method, context);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var position = 0; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                if (IsAssert(statement, context))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (ZeroedField(block.Statements, position, context, addresses) is var (cleared, run))
                {
                    statements.Add(new SemanticStatement.Assign(
                        cleared,
                        new SemanticExpression.RuntimeIntrinsic("Default", [], cleared.Type, statement.Evidence),
                        statement.Evidence));
                    position += run - 1;
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryWriteCall(statement, context, out var written, out var data))
                {
                    statements.Add(new SemanticStatement.Assign(
                        written,
                        data,
                        statement.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryStoreToField(statement, context, addresses, out written, out data))
                {
                    // 写满一个结构体字段的零：那是整颗的 default（initobj），不是给它的首字段写 0。
                    statements.Add(new SemanticStatement.Assign(
                        written,
                        IsZero(data) && IsStructure(written.Type, context)
                            ? new SemanticExpression.RuntimeIntrinsic("Default", [], written.Type, statement.Evidence)
                            : data,
                        statement.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                if (IsUnusedGet(statement, context)
                    || IsUnusedSizeof(statement, context))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryStaticWrite(statement, context) is { } staticWrite)
                {
                    statements.Add(staticWrite);
                    folded++;
                    changed = true;
                    continue;
                }

                var statics = SemanticExpressionRewrite.Statement(statement, expression => TryStaticField(expression, context) ?? expression);
                if (!ReferenceEquals(statics, statement))
                {
                    statements.Add(statics);
                    folded++;
                    changed = true;
                    continue;
                }

                // 先收「对字段地址 helper 的零位移读」：那次读拿到的是字段的值。
                // 这一遍不碰 helper 本身，外层读看到的还是原来的地址；要是先把 helper 换成字段，
                // 外层就成了「对引用字段再读一次」，会被当成读 klass 而留下来。
                var dereferenced = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => IsPointerLoad(expression, out var helper) && TryGetField(helper, context, out var value)
                        ? value
                        : expression);
                var next = SemanticExpressionRewrite.Statement(
                    dereferenced,
                    expression => FoldLoad(expression, context, addresses));
                // 地址局部自己的定义（`x = get_instance_field_data_pointer(obj, field)`）：目标那个局部也会被当成字段地址换掉，
                // 成了 `obj.field = obj.field`。迭代器折叠把这条自赋值当成 yield 的值（g4 TaskExtensions.AsIEnumerator 的
                // `yield return default(T)` 成了读 `<>2__current`）。目标原样留局部，死了再由下面删。
                if (dereferenced is SemanticStatement.Assign { Target: SemanticExpression.Local definedLocal }
                    && next is SemanticStatement.Assign { Target: not SemanticExpression.Local } retargeted)
                {
                    next = retargeted with { Target = definedLocal };
                }

                if (next is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign
                    && TryGetField(assign.Value, context, out _))
                {
                    next = assign with { Target = local };
                }

                changed |= !ReferenceEquals(next, statement);
                if (!ReferenceEquals(next, statement)
                    && ContainsFoldedField(next, statement))
                {
                    folded++;
                }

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

        if (rewritten.Count == 0 && addresses.Count == 0)
        {
            return new SharedGenericFieldFoldingResult(method, 0);
        }

        var current = rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        current = DropDeadAddressAssigns(current, context, ref folded);
        return new SharedGenericFieldFoldingResult(current, folded);
    }

    private static Dictionary<int, SemanticExpression.Field> CollectAddressLocals(
        SemanticMethod method,
        FoldContext context)
    {
        var addresses = new Dictionary<int, SemanticExpression.Field>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
                || !TryGetField(value, context, out var field))
            {
                continue;
            }

            addresses[local.Id] = field;
        }

        return addresses;
    }

    private static SemanticExpression FoldLoad(
        SemanticExpression expression,
        FoldContext context,
        IReadOnlyDictionary<int, SemanticExpression.Field> addresses)
    {
        // get_instance_field_data_pointer 的返回值就是字段地址：
        // memset / memcpy / 直接当引用用时不会再套一层 load。
        if (TryGetField(expression, context, out var field))
        {
            return field;
        }

        if (IsPointerLoad(expression, out var address))
        {
            if (TryFieldAtAddress(address, context, addresses, out field))
            {
                return field;
            }

        }

        return expression;
    }

    private static bool TryStoreToField(
        SemanticStatement statement,
        FoldContext context,
        IReadOnlyDictionary<int, SemanticExpression.Field> addresses,
        out SemanticExpression.Field field,
        out SemanticExpression data)
    {
        field = null!;
        data = default!;
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown" or "store.compound",
                Arguments: { Length: >= 2 } arguments
            })
        {
            return false;
        }

        var store = (SemanticStatement.StoreIntrinsic)statement;
        if (TryFieldAtAddress(arguments[1], context, addresses, out field))
        {
            data = arguments[0];
            return CoversField(store, field, context);
        }

        if (arguments.Length >= 3
            && IsZero(arguments[2])
            && TryFieldAtAddress(arguments[1], context, addresses, out field))
        {
            data = arguments[0];
            return CoversField(store, field, context);
        }

        return false;
    }

    /// <summary>
    /// 经字段地址的一次写当得了「给这个字段赋值」，要写满字段的全部字节：写宽（降层按指令记的）不小于值类型字段的体积。
    /// 更窄的写只写了其中一截（`str xzr, [p]` 只清 24 字节 CancellationTokenRegistration 的头 8 字节，另 16 字节由同一指针上的 `stp xzr, xzr, [p, #8]` 写），
    /// 当成整颗赋值就把别的字节说成了这颗值的一部分，之后按值的宽度再钻成首字段写，那 16 字节就丢了（UniTask WaitAsyncSource.TryReturn）。
    /// 写宽没记下时照旧。
    /// </summary>
    /// <summary>结构体（不是基元、不是枚举）的值类型。</summary>
    private static bool IsStructure(TypeConstraint type, FoldContext context) =>
        type is TypeConstraint.ManagedValue { Type: { } key } managed
        && !IndirectResultAbi.IsPrimitive(managed)
        && context.Fields.FindInstanceFieldByName(key, "value__", context.Method.Method.DeclaringType) is null;

    private static bool CoversField(SemanticStatement.StoreIntrinsic store, SemanticExpression.Field field, FoldContext context) =>
        store.AccessWidth <= 0
        || field.Type is not TypeConstraint.ManagedValue { Type: { } key }
        || context.Fields.UnboxedInstanceSize(key, context.Method.Method.DeclaringType) is not { } size
        || store.AccessWidth >= size;

    /// <summary>
    /// 从 <paramref name="start"/> 起相邻的几次零值写都经同一个值类型字段的地址、合起来正好盖住它的全部字节：这就是 <c>字段 = default</c>
    /// （源码的 <c>cancellationTokenRegistration = default;</c>，clang 把那次 initobj 摊成了 <c>stp xzr, xzr, [p, #8]; str xzr, [p]</c>）。
    /// 给出字段和这几句的句数；盖不满就不认，留给按字节切叶子的那几趟。
    /// </summary>
    private static (SemanticExpression.Field Field, int Count)? ZeroedField(
        ImmutableArray<SemanticStatement> statements,
        int start,
        FoldContext context,
        IReadOnlyDictionary<int, SemanticExpression.Field> addresses)
    {
        SemanticExpression.Field? field = null;
        long size = 0;
        var covered = new List<(long Start, long End)>();
        for (var index = start; index < statements.Length; index++)
        {
            if (ZeroSpan(statements[index], context, addresses) is not var (target, from, to)
                || field is not null && !StructuralEquality.Equal(target, field))
            {
                break;
            }

            if (field is null)
            {
                if (target.Type is not TypeConstraint.ManagedValue { Type: { } key }
                    || context.Fields.UnboxedInstanceSize(key, context.Method.Method.DeclaringType) is not ({ } known and > 0))
                {
                    return null;
                }

                field = target;
                size = known;
            }

            covered.Add((from, to));
            if (Covers(covered, size))
            {
                // 一次写就盖满的是普通整颗赋值，归 TryStoreToField。
                return index == start ? null : (field, index - start + 1);
            }
        }

        return null;
    }

    private static bool Covers(List<(long Start, long End)> spans, long size)
    {
        var reached = 0L;
        foreach (var (from, to) in spans.OrderBy(span => span.Start))
        {
            if (from > reached)
            {
                return false;
            }

            reached = Math.Max(reached, to);
        }

        return reached >= size;
    }

    /// <summary>一次零值写（store.unknown / store.compound，所有值都是 0、写宽已知）经字段地址写到的字段与字节区间。</summary>
    private static (SemanticExpression.Field Field, long Start, long End)? ZeroSpan(
        SemanticStatement statement,
        FoldContext context,
        IReadOnlyDictionary<int, SemanticExpression.Field> addresses)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", AccessWidth: > 0 and var width, Arguments.Length: >= 2 } store)
        {
            return null;
        }

        var arguments = store.Arguments;
        var count = arguments.Length;
        var offset = 0L;
        if (count >= 3 && SemanticConstants.TryInt64(arguments[^1], out var displacement) && !TryFieldAtAddress(arguments[^1], context, addresses, out _))
        {
            offset = displacement;
            count--;
        }

        return count >= 2
            && arguments[..(count - 1)].All(IsZero)
            && TryFieldAtAddress(arguments[count - 1], context, addresses, out var field)
            && offset >= 0
                ? (field, offset, offset + width)
                : null;
    }

    private static bool TryWriteCall(
        SemanticStatement statement,
        FoldContext context,
        out SemanticExpression.Field field,
        out SemanticExpression data)
    {
        field = null!;
        data = default!;
        var call = statement switch
        {
            SemanticStatement.Expression { Value: { } value } => value,
            SemanticStatement.Assign { Value: { } value } => value,
            _ => null
        };
        return call is not null && TryWriteField(call, context, out field, out data);
    }

    private static bool IsAssert(SemanticStatement statement, FoldContext context) =>
        statement is SemanticStatement.Expression { Value: { } value }
        && TryClassify(value, context, out var kind, out _, out _, out _, out _)
        && kind == HelperKind.Assert;

    private static bool IsUnusedGet(SemanticStatement statement, FoldContext context) =>
        statement is SemanticStatement.Expression { Value: { } value }
        && TryGetField(value, context, out _);

    /// <summary>
    /// 共享泛型的静态字段：<c>field-&gt;parent-&gt;static_fields + field-&gt;offset</c>（<c>il2cpp_codegen_get_static_field_data_pointer</c> 并进来之后的样子；FieldInfo 的布局 2021.2+ 不变）。
    /// 完全共享的值用指针代表，这个地址就是那颗值。
    /// </summary>
    private static SemanticExpression.Field? TryStaticField(SemanticExpression expression, FoldContext context)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" } sum
            || context.Layout.StaticFieldsDisplacement is not { } statics)
        {
            return null;
        }

        var fieldInfoOffset = context.FieldInfoOffset;
        var fieldInfoParent = context.FieldInfoParent;
        foreach (var (offset, storage) in new[] { (sum.Left, sum.Right), (sum.Right, sum.Left) })
        {
            if (LoadAt(offset, fieldInfoOffset, context) is { } first
                && LoadAt(storage, statics, context) is { } parent
                && LoadAt(parent, fieldInfoParent, context) is { } second
                && TryFieldIndex(first, context, out var index, out var owner)
                && TryFieldIndex(second, context, out var again, out _)
                && index == again
                && context.Fields.FindClassStaticFieldByIndex(owner, index, context.Method.Method.DeclaringType) is { } binding)
            {
                return new SemanticExpression.Field(binding.Key, null, true, binding.Type, expression.Evidence);
            }
        }

        return null;
    }

    /// <summary><c>il2cpp_codegen_set_static_field(field, 值的地址, 大小)</c>：完全共享的值用指针代表，就是给字段赋这颗值。</summary>
    private static SemanticStatement? TryStaticWrite(SemanticStatement statement, FoldContext context)
    {
        var call = statement switch
        {
            SemanticStatement.Expression { Value: var value } => value,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } => value,
            _ => null
        };
        if (call is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [var handle, var written, var size, ..] }
            || !IsHiddenSize(size, context)
            || !TryFieldIndex(handle, context, out var index, out var owner)
            || context.Fields.FindClassStaticFieldByIndex(owner, index, context.Method.Method.DeclaringType) is not { } binding)
        {
            return null;
        }

        return new SemanticStatement.Assign(
            new SemanticExpression.Field(binding.Key, null, true, binding.Type, call.Evidence),
            written,
            statement.Evidence);
    }

    private const long DefaultFieldInfoParent = 16;
    private const long DefaultFieldInfoOffset = 24;

    private static bool ContainsRgctxFieldOffset(SemanticMethod method) =>
        method.Blocks.SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(IsRgctxFieldOffset);

    private static bool IsRgctxFieldOffset(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: var name, UsageField: not null }
        && name.StartsWith("metadata.field_offset:", StringComparison.Ordinal);

    private static bool TryRgctxFieldOffset(
        SemanticExpression expression,
        FoldContext context,
        out FieldKey field)
    {
        if (SemanticDefinitions.Deref(expression, context.Definitions) is SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                UsageField: { } key
            }
            && name.StartsWith("metadata.field_offset:", StringComparison.Ordinal))
        {
            field = key;
            return true;
        }

        field = default!;
        return false;
    }

    private static bool TryBindRgctxField(
        FoldContext context,
        SemanticExpression instance,
        FieldKey rgctxField,
        EvidenceSet evidence,
        out SemanticExpression.Field field)
    {
        var binding = context.Fields.FindInstanceFieldByName(
            rgctxField.DeclaringType,
            rgctxField.Name,
            context.Method.Method.DeclaringType);
        var key = binding?.Key ?? rgctxField;
        var type = binding?.Type ?? new TypeConstraint.Unknown(evidence);
        field = new SemanticExpression.Field(key, instance, false, type, evidence);
        return true;
    }

    /// <summary><c>load(基址, 位移)</c> 的基址（顺着单定义局部）。</summary>
    private static SemanticExpression? LoadAt(SemanticExpression expression, long displacement, FoldContext context) =>
        SemanticDefinitions.Deref(expression, context.Definitions) is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments: [var basis, var at]
        }
        && SemanticConstants.TryInt64(at, out var known)
        && known == displacement
            ? basis
            : null;

    private static bool TryGetField(
        SemanticExpression expression,
        FoldContext context,
        out SemanticExpression.Field field)
    {
        field = null!;
        if (TryClassify(
                expression,
                context,
                out var kind,
                out var instance,
                out var index,
                out var owner,
                out _)
            && kind == HelperKind.Get
            && TryBind(context, instance, owner, index, expression.Evidence, out field))
        {
            return true;
        }

        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect",
                Arguments: { Length: 2 } getArgs
            }
            && TryRgctxFieldOffset(getArgs[1], context, out var rgctxGetField)
            && TryBindRgctxField(context, getArgs[0], rgctxGetField, expression.Evidence, out field))
        {
            return true;
        }

        return TryInlinedInstanceField(expression, context, out field);
    }

    /// <summary>
    /// 共享泛型里被内联展开的 <c>il2cpp_codegen_get_instance_field_data_pointer(obj, field)</c>：
    /// <c>obj + field-&gt;offset</c>（值类型未装箱地址时再减 <c>sizeof(Il2CppObject)</c>），与 <see cref="TryStaticField"/> 对称。
    /// </summary>
    private static bool TryInlinedInstanceField(
        SemanticExpression expression,
        FoldContext context,
        out SemanticExpression.Field field)
    {
        field = null!;
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        var header = context.Layout.ObjectHeaderSize ?? 0;
        var statics = context.Layout.StaticFieldsDisplacement;
        var fieldInfoOffset = context.FieldInfoOffset;
        // 外层可能是 `(instance + fieldOffset) - header` 或 `(instance + fieldOffset) + (-header)`（值类型未装箱地址剥除对象头）。
        // 必须先剥离外层 `- header` 再拆内层 `+`，否则 `-` 会被提前拒掉、残留 `(tasks.Item1 - 16)`。
        var outerSubtractedHeader = false;
        if (header > 0)
        {
            if (current is SemanticExpression.Binary { Operator: "-", Left: var innerSum, Right: var outerSub }
                && SemanticConstants.TryInt64(outerSub, out var outerSubVal)
                && outerSubVal == header)
            {
                current = SemanticDefinitions.Deref(innerSum, context.Definitions);
                outerSubtractedHeader = true;
            }
            else if (current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments: [var innerSub, var outerSubIntr] }
                && SemanticConstants.TryInt64(outerSubIntr, out var outerSubIntrVal)
                && outerSubIntrVal == header)
            {
                current = SemanticDefinitions.Deref(innerSub, context.Definitions);
                outerSubtractedHeader = true;
            }
            else if (current is SemanticExpression.Binary { Operator: "+", Left: var innerSum2, Right: var outerNeg }
                && SemanticConstants.TryInt64(outerNeg, out var outerNegVal)
                && outerNegVal == -header)
            {
                current = SemanticDefinitions.Deref(innerSum2, context.Definitions);
                outerSubtractedHeader = true;
            }
            else if (current is SemanticExpression.Binary { Operator: "+", Left: var outerNegL, Right: var innerSum3 }
                && SemanticConstants.TryInt64(outerNegL, out var outerNegValL)
                && outerNegValL == -header)
            {
                current = SemanticDefinitions.Deref(innerSum3, context.Definitions);
                outerSubtractedHeader = true;
            }
        }

        SemanticExpression left;
        SemanticExpression right;
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "+", Left: var l, Right: var r }:
                left = l;
                right = r;
                break;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var l, var r] }:
                left = l;
                right = r;
                break;
            default:
                return false;
        }

        foreach (var (offsetSide, objectSide) in new[] { (left, right), (right, left) })
        {
            var peeledOffset = offsetSide;
            var subtractedHeader = outerSubtractedHeader;
            if (!subtractedHeader
                && header > 0
                && ((SemanticDefinitions.Deref(offsetSide, context.Definitions) is SemanticExpression.Binary { Operator: "-", Left: var rawOffset, Right: var sub }
                        && SemanticConstants.TryInt64(sub, out var subVal)
                        && subVal == header)
                    || (SemanticDefinitions.Deref(offsetSide, context.Definitions) is SemanticExpression.Binary { Operator: "+", Left: var rawOffset2, Right: var negSub }
                        && SemanticConstants.TryInt64(negSub, out var negSubVal)
                        && negSubVal == -header
                        && (rawOffset = rawOffset2) is not null)))
            {
                peeledOffset = rawOffset;
                subtractedHeader = true;
            }

            // Unity 6000.6 (v108) Il2CppRGCTXDataType.FieldOffset：偏移直接来自 RGCTX，无需经过 FieldInfo->offset。
            if (TryRgctxFieldOffset(peeledOffset, context, out var rgctxField))
            {
                if (statics is { } staticsOff2 && LoadAt(objectSide, staticsOff2, context) is not null)
                {
                    continue;
                }

                var rgctxInstance = objectSide;
                if (!subtractedHeader
                    && header > 0
                    && SemanticDefinitions.Deref(objectSide, context.Definitions) is SemanticExpression.Binary { Operator: "-", Left: var rawObj2, Right: var objSub2 }
                    && SemanticConstants.TryInt64(objSub2, out var objSubVal2)
                    && objSubVal2 == header)
                {
                    rgctxInstance = rawObj2;
                    subtractedHeader = true;
                }

                if (subtractedHeader && context.Fields.IsValueType(rgctxField.DeclaringType, context.Method.Method.DeclaringType) != true)
                {
                    continue;
                }

                if (TryBindRgctxField(context, rgctxInstance, rgctxField, expression.Evidence, out field))
                {
                    return true;
                }

                continue;
            }

            if (context.FieldInfoSize <= 0
                || LoadAt(peeledOffset, fieldInfoOffset, context) is not { } fieldPtr
                || !TryFieldIndex(fieldPtr, context, out var index, out var owner))
            {
                continue;
            }

            // 静态字段地址（field->parent->static_fields + field->offset）由 TryStaticField 处理，绝不误收成实例字段。
            if (statics is { } staticsOff && LoadAt(objectSide, staticsOff, context) is not null)
            {
                continue;
            }

            var instance = objectSide;
            if (!subtractedHeader
                && header > 0
                && SemanticDefinitions.Deref(objectSide, context.Definitions) is SemanticExpression.Binary { Operator: "-", Left: var rawObj, Right: var objSub }
                && SemanticConstants.TryInt64(objSub, out var objSubVal)
                && objSubVal == header)
            {
                instance = rawObj;
                subtractedHeader = true;
            }

            if (subtractedHeader && context.Fields.IsValueType(owner, context.Method.Method.DeclaringType) != true)
            {
                continue;
            }

            if (TryBind(context, instance, owner, index, expression.Evidence, out field))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryWriteField(
        SemanticExpression expression,
        FoldContext context,
        out SemanticExpression.Field field,
        out SemanticExpression data)
    {
        field = null!;
        data = default!;
        // Unity 6000.6 (v108)：il2cpp_codegen_write_field_data(instance, field, fieldOffset, data[, size])
        if (SemanticDefinitions.Deref(expression, context.Definitions) is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect",
                Arguments: { Length: >= 4 } writeArgs
            }
            && TryRgctxFieldOffset(writeArgs[2], context, out var rgctxWriteField)
            && TryBindRgctxField(context, writeArgs[0], rgctxWriteField, expression.Evidence, out field))
        {
            data = writeArgs[3];
            return true;
        }

        if (!TryClassify(
                expression,
                context,
                out var kind,
                out var instance,
                out var index,
                out var owner,
                out data,
                out var secondWord)
            || kind != HelperKind.Write
            || !TryBind(context, instance, owner, index, expression.Evidence, out field))
        {
            return false;
        }

        if (secondWord is not null)
        {
            // 9..16 字节非 HFA 结构体按 AAPCS64 分占两个通用寄存器（x2:x3）传给 il2cpp_codegen_write_instance_field_data<T>(obj, field, data)：
            // 第一格已经是整颗目标值类型且第二格只是它的高字 / 字段时直接写整颗，否则按寄存器 lane 拼回该值类型。
            if (field.Type is not TypeConstraint.ManagedValue { Type: var valueKey }
                || context.Fields.UnboxedInstanceSize(valueKey, context.Method.Method.DeclaringType) is not (> 8 and <= 16))
            {
                return false;
            }

            if (data.Type is TypeConstraint.ManagedValue { Type: var dataKey }
                && TypeKey.SameDefinition(dataKey, valueKey)
                && IsSecondWordOf(secondWord, data, context.Definitions))
            {
                return true;
            }

            var blank = new SemanticExpression.RuntimeIntrinsic("Default", [], field.Type, expression.Evidence);
            var withLow = RegisterLanes.InsertLane(blank, 0, data, expression.Evidence);
            data = RegisterLanes.InsertLane(withLow, 1, secondWord, expression.Evidence);
        }

        return true;
    }

    private static bool IsSecondWordOf(
        SemanticExpression secondWord,
        SemanticExpression whole,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var unwrapped = SemanticDefinitions.Deref(secondWord, definitions);
        var root = SemanticDefinitions.Deref(whole, definitions);
        if (RegisterLanes.TryLoadLane(unwrapped, out var aggregate, out var lane) && lane == 1)
        {
            return SemanticDefinitions.StructurallyEqual(SemanticDefinitions.Deref(aggregate, definitions), root);
        }

        if (unwrapped is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
        {
            return SemanticDefinitions.StructurallyEqual(SemanticDefinitions.Deref(receiver, definitions), root);
        }

        return false;
    }

    private static bool TryFieldAtAddress(
        SemanticExpression address,
        FoldContext context,
        IReadOnlyDictionary<int, SemanticExpression.Field> addresses,
        out SemanticExpression.Field field)
    {
        field = null!;
        var current = SemanticDefinitions.Deref(address, context.Definitions);
        if (current is SemanticExpression.Local local
            && addresses.TryGetValue(local.Id, out field))
        {
            return true;
        }

        return TryGetField(current, context, out field);
    }

    private static bool TryClassify(
        SemanticExpression expression,
        FoldContext context,
        out HelperKind kind,
        out SemanticExpression instance,
        out int index,
        out TypeKey owner,
        out SemanticExpression data) =>
        TryClassify(expression, context, out kind, out instance, out index, out owner, out data, out _);

    private static bool TryClassify(
        SemanticExpression expression,
        FoldContext context,
        out HelperKind kind,
        out SemanticExpression instance,
        out int index,
        out TypeKey owner,
        out SemanticExpression data,
        out SemanticExpression? secondWord)
    {
        kind = HelperKind.None;
        instance = default!;
        index = -1;
        owner = default!;
        data = default!;
        secondWord = null;
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect",
                Arguments: { Length: >= 2 } arguments
            } _)
        {
            return false;
        }

        var fieldArg = -1;
        for (var i = 0; i < arguments.Length; i++)
        {
            if (MethodInfoCallFolding.IsCompilerHiddenMethodInfo(
                    arguments[i],
                    context.Definitions)
                || SemanticDefinitions.Deref(arguments[i], context.Definitions)
                    is SemanticExpression.Unknown)
            {
                continue;
            }

            if (!TryFieldIndex(arguments[i], context, out var found, out var foundOwner))
            {
                continue;
            }

            if (fieldArg >= 0)
            {
                return false;
            }

            fieldArg = i;
            index = found;
            owner = foundOwner;
        }

        if (fieldArg < 0)
        {
            return false;
        }

        var extras = new List<(int Position, SemanticExpression Value)>();
        for (var i = 0; i < arguments.Length; i++)
        {
            if (i == fieldArg
                || MethodInfoCallFolding.IsCompilerHiddenMethodInfo(
                    arguments[i],
                    context.Definitions)
                || SemanticDefinitions.Deref(arguments[i], context.Definitions)
                    is SemanticExpression.Unknown)
            {
                continue;
            }

            // 按字节量的隐藏实参只出现在 helper 签名里放它的位置：断言 `assert_field_size(field, size)` 里紧跟字段，
            // 写 `write_instance_field_data(obj, field, data, size)` 里排在数据后面。
            // 注意 9..16B 结构体（如 KeyValuePair<object, int>）经 `write_instance_field_data<KVP>(this, field, x2, x3)` 传入双寄存器时，
            // `x3`（i == fieldArg + 2）可能是高位常数（如 `1`），只有真正是 sizeof 表达式，或者位于双字之后（i >= fieldArg + 3）、
            // 或该字段不是 >8B 结构体且存在隐藏尺寸语义时才跳过。
            var isKnownWideStructField = fieldArg > 0
                && context.Fields.FindClassFieldByIndex(owner, index, context.Method.Method.DeclaringType) is { } targetBinding
                && targetBinding.Type is TypeConstraint.ManagedValue { Type: var targetKey }
                && context.Fields.UnboxedInstanceSize(targetKey, context.Method.Method.DeclaringType) is > 8 and <= 16;
            if (fieldArg == 0 && IsHiddenSize(arguments[i], context))
            {
                continue;
            }

            if (fieldArg > 0 && i >= fieldArg + 2)
            {
                var isComputedSize = IsComputedSizeExpression(arguments[i], context);
                if (isComputedSize
                    || (!isKnownWideStructField && IsHiddenSize(arguments[i], context))
                    || (isKnownWideStructField && i >= fieldArg + 3 && IsHiddenSize(arguments[i], context)))
                {
                    continue;
                }
            }

            extras.Add((i, arguments[i]));
        }

        switch (extras.Count)
        {
            case 0:
                kind = HelperKind.Assert;
                return true;
            case 1:
                kind = HelperKind.Get;
                instance = extras[0].Value;
                return true;
            case 2:
                kind = HelperKind.Write;
                instance = extras[0].Value;
                data = extras[1].Value;
                return true;
            case 3:
                kind = HelperKind.Write;
                instance = extras[0].Value;
                data = extras[1].Value;
                secondWord = extras[2].Value;
                return true;
            default:
                return false;
        }
    }

    private static bool TryFieldIndex(
        SemanticExpression expression,
        FoldContext context,
        out int index,
        out TypeKey owner)
    {
        index = -1;
        owner = default!;
        if (context.FieldInfoSize <= 0 || context.FieldsOffset < 0)
        {
            return false;
        }

        var current = PeelAdds(SemanticDefinitions.Deref(expression, context.Definitions), out var extra);
        if (!TryFieldsBase(current, context, out owner))
        {
            return false;
        }

        if (extra < 0 || extra % context.FieldInfoSize != 0)
        {
            return false;
        }

        index = (int)(extra / context.FieldInfoSize);
        return index >= 0;
    }

    private static bool TryFieldsBase(
        SemanticExpression expression,
        FoldContext context,
        out TypeKey owner)
    {
        owner = default!;
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part",
                Arguments: { Length: >= 1 } arguments
            } load)
        {
            if (load.Arguments.Length >= 2
                && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
                && offset == context.FieldsOffset
                && TryOwner(load.Arguments[0], context, out owner))
            {
                return true;
            }

            if (load.Arguments.Length == 1
                && TryAddressedFields(load.Arguments[0], context, out owner))
            {
                return true;
            }

            if (load.Arguments.Length >= 2
                && IsZero(load.Arguments[1])
                && TryAddressedFields(load.Arguments[0], context, out owner))
            {
                return true;
            }
        }

        return TryAddressedFields(current, context, out owner);
    }

    private static bool TryAddressedFields(
        SemanticExpression expression,
        FoldContext context,
        out TypeKey owner)
    {
        owner = default!;
        var current = PeelAdds(SemanticDefinitions.Deref(expression, context.Definitions), out var extra);
        return extra == context.FieldsOffset && TryOwner(current, context, out owner);
    }

    private static SemanticExpression PeelAdds(SemanticExpression expression, out long extra)
    {
        extra = 0;
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Binary { Operator: "+" } binary)
            {
                if (SemanticConstants.TryInt64(binary.Right, out var right))
                {
                    extra += right;
                    current = binary.Left;
                    continue;
                }

                if (SemanticConstants.TryInt64(binary.Left, out var left))
                {
                    extra += left;
                    current = binary.Right;
                    continue;
                }

                return current;
            }

            // AAPCS64 上 &fields[i] 经常是 add / ptr.add，不是 SSA 的 +。
            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments.Length: >= 2
                } add
                && SemanticConstants.TryInt64(add.Arguments[1], out var displacement))
            {
                extra += displacement;
                current = add.Arguments[0];
                continue;
            }

            return current;
        }

        return current;
    }

    private static bool TryOwner(
        SemanticExpression expression,
        FoldContext context,
        out TypeKey owner)
    {
        owner = default!;
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        var parentSteps = 0;
        for (var depth = 0; depth < 8; depth++)
        {
            if (TryTypeUsage(current, out owner))
            {
                return StepToParents(ref owner, parentSteps, context);
            }

            if (TryMetadataMethodOwner(current, out var calleeOwner))
            {
                owner = calleeOwner;
                return StepToParents(ref owner, parentSteps, context);
            }

            if (IsOwnMethodInfo(current))
            {
                owner = context.Method.Method.DeclaringType;
                return owner.Name is { Length: > 0 } && StepToParents(ref owner, parentSteps, context);
            }

            if (current is SemanticExpression.Parameter { Name: "this" or "this_" }
                || IsThisParameter(current, context.Method))
            {
                owner = context.Method.Method.DeclaringType;
                return owner.Name is { Length: > 0 } && StepToParents(ref owner, parentSteps, context);
            }

            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments: { Length: >= 1 } arguments
                } load)
            {
                return false;
            }

            if (load.Arguments.Length < 2
                || IsZero(load.Arguments[1])
                || load.Name == "load.compound_part"
                    && SemanticConstants.TryInt64(load.Arguments[1], out var lane)
                    && lane is 0 or 1)
            {
                var inner = SemanticDefinitions.Deref(load.Arguments[0], context.Definitions);
                if (TryRgctxSlotOwner(inner, slotOffset: 0, context, out var rgctxOwner))
                {
                    owner = rgctxOwner;
                    return StepToParents(ref owner, parentSteps, context);
                }

                // 若 inner 明确是从 rgctx_data 读出的表指针，但 RGCTX 表不存在或槽位不是当前类：
                // 仅当 RGCTX 表未绑定（极简 mock）且槽位为 0 时才回退到方法所属类；若 RGCTX 表有条目却不是类型/不是当前类则绝不乱绑。
                if (IsRgctxTableLoad(inner, context, out var isClassTable, out var tableBase))
                {
                    if (HasBoundRgctxSlot(tableBase, isClassTable, slot: 0, context))
                    {
                        return false;
                    }

                    current = tableBase;
                    continue;
                }

                current = inner;
                continue;
            }

            if (!SemanticConstants.TryInt64(load.Arguments[1], out var offset))
            {
                return false;
            }

            // 支持任意非零槽位的 rgctx_data[k]->fields[i]（先查真实 RGCTX 表项）。
            if (TryRgctxSlotOwner(SemanticDefinitions.Deref(load.Arguments[0], context.Definitions), offset, context, out var indexedRgctxOwner))
            {
                owner = indexedRgctxOwner;
                return StepToParents(ref owner, parentSteps, context);
            }

            if (offset == context.Layout.MethodInfoKlassDisplacement)
            {
                current = SemanticDefinitions.Deref(load.Arguments[0], context.Definitions);
                continue;
            }

            if (context.Layout.ClassParentDisplacement is { } parentOff
                && parentOff > 0
                && offset == parentOff)
            {
                parentSteps++;
                current = SemanticDefinitions.Deref(load.Arguments[0], context.Definitions);
                continue;
            }

            return false;
        }

        return false;
    }

    private static bool TryRgctxSlotOwner(
        SemanticExpression tableExpr,
        long slotOffset,
        FoldContext context,
        out TypeKey owner)
    {
        owner = default!;
        if (slotOffset < 0
            || !IsRgctxTableLoad(tableExpr, context, out var isClassTable, out var tableBase))
        {
            return false;
        }

        var pointer = context.Layout.PointerSize is { } ptr && ptr > 0 ? ptr : 8L;
        if (slotOffset % pointer != 0 || slotOffset / pointer > int.MaxValue)
        {
            return false;
        }

        var slot = (int)(slotOffset / pointer);
        MetadataUsageBinding? binding = null;
        if (isClassTable)
        {
            if (TryOwner(tableBase, context, out var hostType))
            {
                binding = context.Layout.FindClassRgctxSlot(hostType, slot);
            }
        }
        else if (IsOwnMethodInfo(tableBase))
        {
            binding = context.Layout.FindRgctxSlot(context.Method.Method, slot);
        }

        if (binding?.Type is { Name.Length: > 0 } resolved)
        {
            owner = resolved;
            return true;
        }

        return false;
    }

    private static bool HasBoundRgctxSlot(
        SemanticExpression tableBase,
        bool isClassTable,
        int slot,
        FoldContext context)
    {
        if (isClassTable)
        {
            return TryOwner(tableBase, context, out var hostType)
                && context.Layout.FindClassRgctxSlot(hostType, slot) is not null;
        }

        return IsOwnMethodInfo(tableBase)
            && context.Layout.FindRgctxSlot(context.Method.Method, slot) is not null;
    }

    private static bool StepToParents(ref TypeKey owner, int parentSteps, FoldContext context)
    {
        for (var i = 0; i < parentSteps; i++)
        {
            if (context.Fields.DirectBaseType(owner) is not { } baseType)
            {
                return false;
            }

            owner = baseType;
        }

        return owner.Name is { Length: > 0 };
    }

    private static bool IsRgctxTableLoad(
        SemanticExpression expression,
        FoldContext context,
        out bool isClassTable,
        out SemanticExpression tableBase)
    {
        isClassTable = false;
        tableBase = default!;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: { Length: >= 2 } args
            }
            && SemanticConstants.TryInt64(args[1], out var offset))
        {
            if (context.Layout.ClassRgctxDataDisplacement is { } cOff && offset == cOff)
            {
                isClassTable = true;
                tableBase = SemanticDefinitions.Deref(args[0], context.Definitions);
                return true;
            }

            if (context.Layout.MethodInfoRgctxDataDisplacement is { } mOff && offset == mOff)
            {
                isClassTable = false;
                tableBase = SemanticDefinitions.Deref(args[0], context.Definitions);
                return true;
            }
        }

        return false;
    }

    private static bool TryMetadataMethodOwner(SemanticExpression expression, out TypeKey owner)
    {
        owner = default!;
        const string prefix = "metadata.method:";
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !intrinsic.Name.StartsWith(prefix, StringComparison.Ordinal))
        {
            return false;
        }

        var body = intrinsic.Name[prefix.Length..];
        var sep = body.IndexOf("::", StringComparison.Ordinal);
        if (sep <= 0)
        {
            return false;
        }

        var typePart = body[..sep];
        var assembly = string.Empty;
        var colon = typePart.IndexOf(':');
        if (colon > 0)
        {
            assembly = typePart[..colon];
            typePart = typePart[(colon + 1)..];
        }

        if (FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, typePart) is not { } parsed)
        {
            return false;
        }

        owner = parsed;
        return true;
    }

    private static bool IsComputedSizeExpression(SemanticExpression expression, FoldContext context)
    {
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        return !SemanticConstants.TryInt64(current, out _) && IsHiddenSize(expression, context);
    }

    private static bool TryTypeUsage(SemanticExpression expression, out TypeKey owner)
    {
        owner = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return false;
        }

        if (FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out var assembly,
                out var fullName)
            && FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is { } parsed)
        {
            owner = parsed;
            return true;
        }

        const string typeofPrefix = "typeof:";
        if (!intrinsic.Name.StartsWith(typeofPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        if (FactDbVirtualDispatchResolver.TypeKeyFromFullName(
                "",
                intrinsic.Name[typeofPrefix.Length..]) is not { } fromTypeof)
        {
            return false;
        }

        owner = fromTypeof;
        return true;
    }

    private static bool IsOwnMethodInfo(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal);

    private static bool IsMethodInfo(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal));

    private static bool IsThisParameter(SemanticExpression expression, SemanticMethod method) =>
        expression is SemanticExpression.Parameter parameter
        && !method.IsStatic
        && parameter.Index == -1;

    private static bool TryBind(
        FoldContext context,
        SemanticExpression instance,
        TypeKey owner,
        int index,
        EvidenceSet evidence,
        out SemanticExpression.Field field)
    {
        field = null!;
        if (owner.Name is not { Length: > 0 })
        {
            owner = context.Method.Method.DeclaringType;
        }

        if (context.Fields.FindClassFieldByIndex(
                owner,
                index,
                context.Method.Method.DeclaringType) is not { } binding)
        {
            return false;
        }

        field = new SemanticExpression.Field(
            binding.Key,
            PreferReceiver(instance, context.Definitions),
            false,
            binding.Type,
            evidence.Union(instance.Evidence));
        return true;
    }

    private static SemanticExpression PreferReceiver(
        SemanticExpression instance,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var peeled = SemanticDefinitions.Deref(instance, definitions);
        return peeled is SemanticExpression.Parameter
            or SemanticExpression.Local
            or SemanticExpression.Field
            ? peeled
            : instance;
    }

    private static bool IsPointerLoad(SemanticExpression expression, out SemanticExpression address)
    {
        address = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: { Length: >= 1 } arguments
            })
        {
            return false;
        }

        if (arguments.Length >= 2 && !IsZero(arguments[1]))
        {
            return false;
        }

        address = arguments[0];
        return true;
    }

    private static bool IsUnusedSizeof(SemanticStatement statement, FoldContext context) =>
        statement is SemanticStatement.Expression { Value: { } value }
        && IsHiddenSize(value, context);

    /// <summary>
    /// <c>write_instance_field_data(obj, field, data, size)</c> 和
    /// <c>assert_field_size(field, sizeof(T))</c> 都会把
    /// <c>il2cpp_codegen_sizeof</c> 夹在 helper 实参里。源码没有这次按字节量。
    /// 2022+ 是 <c>klass-&gt;stack_slot_size</c>；2021 是
    /// <c>instance_size - sizeof(Il2CppObject)</c>。位移来自画像，量不到只认立即数。
    /// </summary>
    private static bool IsHiddenSize(SemanticExpression expression, FoldContext context)
    {
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        if (IsSizeConstant(current) || IsCodegenSizeof(current, context))
        {
            return true;
        }

        return current is SemanticExpression.Binary { Operator: "&" } mask
            && (IsAlignmentMask(mask.Right)
                && IsSizePlusPadding(mask.Left, context)
                || IsAlignmentMask(mask.Left)
                && IsSizePlusPadding(mask.Right, context));
    }

    private static bool IsSizePlusPadding(SemanticExpression expression, FoldContext context)
    {
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        if (IsHiddenSizeLeaf(current, context))
        {
            return true;
        }

        return current is SemanticExpression.Binary { Operator: "+" } add
            && (IsHiddenSizeLeaf(add.Left, context)
                && IsSizePadding(add.Right)
                || IsHiddenSizeLeaf(add.Right, context)
                && IsSizePadding(add.Left));
    }

    private static bool IsHiddenSizeLeaf(SemanticExpression expression, FoldContext context)
    {
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        return IsSizeConstant(current) || IsCodegenSizeof(current, context);
    }

    private static bool IsSizePadding(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var pad) && pad is 7 or 15;

    private static bool IsAlignmentMask(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var mask)
        && mask != 0
        && (mask & 0xF) == 0;

    private static bool IsCodegenSizeof(SemanticExpression expression, FoldContext context)
    {
        if (expression is SemanticExpression.Binary { Operator: "-" } subtract
            && context.Layout.ObjectHeaderSize is { } header
            && header > 0
            && SemanticConstants.TryInt64(subtract.Right, out var right)
            && right == header
            && IsClassWord(subtract.Left, context, context.Layout.ClassInstanceSizeDisplacement))
        {
            return true;
        }

        return IsClassWord(expression, context, context.Layout.ClassStackSlotSizeDisplacement);
    }

    private static bool IsClassWord(
        SemanticExpression expression,
        FoldContext context,
        long? offset)
    {
        if (offset is not { } displacement || displacement <= 0)
        {
            return false;
        }

        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            && SemanticConstants.TryInt64(load.Arguments[1], out var seen)
            && seen == displacement
            && IsTypeInfoRoot(load.Arguments[0], context);
    }

    private static bool IsTypeInfoRoot(SemanticExpression expression, FoldContext context)
    {
        var current = SemanticDefinitions.Deref(expression, context.Definitions);
        for (var depth = 0; depth < 8; depth++)
        {
            if (TryTypeUsage(current, out _) || IsMethodInfo(current))
            {
                return true;
            }

            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } load)
            {
                return false;
            }

            if (load.Arguments.Length < 2
                || IsZero(load.Arguments[1])
                || load.Name == "load.compound_part"
                    && SemanticConstants.TryInt64(load.Arguments[1], out var lane)
                    && lane is 0 or 1)
            {
                current = SemanticDefinitions.Deref(load.Arguments[0], context.Definitions);
                continue;
            }

            if (!SemanticConstants.TryInt64(load.Arguments[1], out var offset))
            {
                return false;
            }

            if (offset == context.Layout.MethodInfoKlassDisplacement
                || offset == context.Layout.ClassRgctxDataDisplacement
                || offset == context.Layout.MethodInfoRgctxDataDisplacement
                || offset == 0)
            {
                current = SemanticDefinitions.Deref(load.Arguments[0], context.Definitions);
                continue;
            }

            return false;
        }

        return false;
    }

    private static bool IsSizeConstant(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value)
        && value > 0
        && value <= 4096;

    private static bool IsZero(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0;

    private static bool ContainsFoldedField(SemanticStatement next, SemanticStatement previous) =>
        SemanticExpressionWalk.All(next).Any(item => item is SemanticExpression.Field)
        && SemanticExpressionWalk.All(previous).All(item => item is not SemanticExpression.Field);

    private static SemanticMethod DropDeadAddressAssigns(
        SemanticMethod method,
        FoldContext context,
        ref int folded)
    {
        var used = CollectUsedLocals(method);

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: { } value
                    }
                    && !used.Contains(local.Id)
                    && (value is SemanticExpression.Field
                        || TryGetField(value, context, out _)
                        || IsHiddenSize(value, context)))
                {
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

    private enum HelperKind
    {
        None,
        Get,
        Write,
        Assert
    }

    private sealed class FoldContext(
        SemanticMethod method,
        IInstanceFieldLookup fields,
        IStaticFieldLookup layout,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long fieldsOffset,
        long fieldInfoSize)
    {
        public SemanticMethod Method { get; } = method;

        public IInstanceFieldLookup Fields { get; } = fields;

        public IStaticFieldLookup Layout { get; } = layout;

        public IReadOnlyDictionary<int, SemanticExpression> Definitions { get; } = definitions;

        public long FieldsOffset { get; } = fieldsOffset;

        public long FieldInfoSize { get; } = fieldInfoSize;

        public long FieldInfoOffset => Layout.FieldInfoOffsetDisplacement ?? DefaultFieldInfoOffset;

        public long FieldInfoParent => Layout.FieldInfoParentDisplacement ?? DefaultFieldInfoParent;
    }

    private static HashSet<int> CollectUsedLocals(SemanticMethod method)
    {
        var used = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local
                } assign)
            {
                MarkLocals(assign.Value, used);
                continue;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                MarkLocals(expression, used);
            }
        }

        return used;
    }

    private static void MarkLocals(SemanticExpression expression, HashSet<int> used)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is SemanticExpression.Local local)
            {
                used.Add(local.Id);
            }
        }
    }
}
