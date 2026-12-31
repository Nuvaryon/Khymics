using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 残留访存里还能用方法地址或数组头对上的部分。
/// （以前还有「基址类型说不清时，一组至少三个位移只对得上全库一种布局就当那个类型」——那是猜，11-19 删掉。）
/// 调用目标要地址或 metadata 名字唯一，并且参数个数对得上：方法地址只认间接调用的跳转目标（降层把它放在实参表末尾），
/// 实参里别处的方法地址是当数据传的函数指针（委托构造）；带着运行时 helper 操作的 call.unknown（metadata_init 的 usage 槽、
/// object_new 的 typeof …）不是对那个方法的调用，不绑。
/// 位移不是常数时，只认数组元素区（头在 +32，下标按元素宽缩放）。
/// 写屏障和内存屏障源码里没有，整句删掉。对上两种解释就保持原指令。
/// </summary>
public static class ManualOpenRecovery
{
    public static LeftoverSiteChoiceResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        INamedMethodResolver? methods,
        IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(lookup);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var folded = 0;
        var nested = new int[1];
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (IsBarrier(statement))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryCopy(statement, lookup, context) is { } copy)
                {
                    statements.Add(copy);
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryCall(statement, methods) is { } call)
                {
                    statements.Add(call);
                    folded++;
                    changed = true;
                    continue;
                }

                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => FoldExpression(expression, definitions, lookup, context, nested, pointerSize));
                if (next is SemanticStatement.StoreIntrinsic store && TryStore(store, definitions, lookup, context, pointerSize) is { Count: > 0 } stored)
                {
                    statements.AddRange(stored);
                    folded += stored.Count;
                    changed = true;
                    continue;
                }

                statements.Add(next);
                changed |= !ReferenceEquals(next, statement);
            }

            folded += nested[0];
            nested[0] = 0;

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new LeftoverSiteChoiceResult(method, 0)
            : new LeftoverSiteChoiceResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static bool IsBarrier(SemanticStatement statement) =>
        statement is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic intrinsic }
        && IsBarrier(intrinsic);

    private static bool IsBarrier(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic.Name is "il2cpp.write_barrier" or "il2cpp.memory_barrier" or "write_barrier" or "memory_barrier"
        || intrinsic.Operation is RuntimeOperation.WriteBarrier or RuntimeOperation.MemoryBarrier;

    private static SemanticStatement? TryCopy(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (statement is not SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic intrinsic }
            || intrinsic.Name is not ("call.memcpy" or "call.memmove" or "il2cpp.memcpy" or "il2cpp.memmove")
            || intrinsic.Arguments.Length < 3
            || !SemanticConstants.TryInt64(intrinsic.Arguments[2], out var length)
            || length <= 0
            || !IsLValue(intrinsic.Arguments[0])
            || Owner(intrinsic.Arguments[1]) is not { } source
            || !IsDestinationValueStorage(intrinsic.Arguments[0], source)
            || lookup.IsValueType(source, context) != true
            || lookup.UnboxedInstanceSize(source, context) != length)
        {
            return null;
        }

        return new SemanticStatement.Assign(intrinsic.Arguments[0], intrinsic.Arguments[1], statement.Evidence);
    }

    private static bool IsLValue(SemanticExpression expression) =>
        expression is SemanticExpression.Local or SemanticExpression.Field or SemanticExpression.Parameter;

    private static bool IsDestinationValueStorage(SemanticExpression destination, TypeKey sourceType) =>
        destination.Type switch
        {
            TypeConstraint.Unknown => true,
            TypeConstraint.ManagedValue { Type: var dstType } => TypeKey.SameDefinition(dstType, sourceType),
            TypeConstraint.ManagedByRef { Type: null } => true,
            TypeConstraint.ManagedByRef { Type: { } byRefType } => TypeKey.SameDefinition(byRefType, sourceType),
            _ => false
        };

    private static SemanticStatement? TryCall(SemanticStatement statement, INamedMethodResolver? methods)
    {
        if (methods is null)
        {
            return null;
        }

        var intrinsic = statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic exprIntrinsic } => exprIntrinsic,
            SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic assignIntrinsic } => assignIntrinsic,
            _ => null
        };
        if (intrinsic is null
            || intrinsic.Name is not ("call.unknown" or "call.indirect")
            || intrinsic.Operation is not null
            || BindCall(intrinsic, methods) is not { } call)
        {
            return null;
        }

        return statement switch
        {
            SemanticStatement.Expression expression => expression with { Value = call },
            SemanticStatement.Assign assign => assign with { Value = call },
            _ => statement
        };
    }

    private static SemanticExpression? BindCall(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        INamedMethodResolver methods)
    {
        var hits = new List<SemanticExpression>();
        ConsiderAddress(intrinsic, methods, hits);
        ConsiderMetadata(intrinsic, methods, hits);
        return hits.Count == 1 ? hits[0] : null;
    }

    private static void ConsiderAddress(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        INamedMethodResolver methods,
        List<SemanticExpression> hits)
    {
        for (var index = intrinsic.Name == "call.indirect" ? intrinsic.Arguments.Length - 1 : intrinsic.Arguments.Length;
             index < intrinsic.Arguments.Length;
             index++)
        {
            if (!SemanticConstants.TryInt64(intrinsic.Arguments[index], out var address)
                || address <= 0
                || methods.MethodAt((ulong)address) is not { } info)
            {
                continue;
            }

            var without = new List<SemanticExpression>(intrinsic.Arguments.Length - 1);
            for (var cursor = 0; cursor < intrinsic.Arguments.Length; cursor++)
            {
                if (cursor != index)
                {
                    without.Add(intrinsic.Arguments[cursor]);
                }
            }

            AddIfShape(intrinsic, info, without, hits);
        }
    }

    private static void ConsiderMetadata(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        INamedMethodResolver methods,
        List<SemanticExpression> hits)
    {
        for (var index = 0; index < intrinsic.Arguments.Length; index++)
        {
            if (intrinsic.Arguments[index] is not SemanticExpression.RuntimeIntrinsic token
                || !token.Name.StartsWith("metadata.method", StringComparison.Ordinal))
            {
                continue;
            }

            var matches = methods.ResolveNamedMethods(token.Name);
            if (matches.Count != 1)
            {
                continue;
            }

            var without = new List<SemanticExpression>(intrinsic.Arguments.Length - 1);
            for (var cursor = 0; cursor < intrinsic.Arguments.Length; cursor++)
            {
                if (cursor != index)
                {
                    without.Add(intrinsic.Arguments[cursor]);
                }
            }

            AddIfShape(intrinsic, matches[0], without, hits);
        }
    }

    private static void AddIfShape(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        DispatchMethodInfo info,
        IReadOnlyList<SemanticExpression> arguments,
        List<SemanticExpression> hits)
    {
        if (!TryShape(arguments, info, out var receiver, out var args))
        {
            return;
        }

        var call = new SemanticExpression.Call(
            info.Method,
            info.Name,
            receiver,
            args.ToImmutableArray(),
            CallDispatch.Direct,
            info.ReturnType ?? intrinsic.Type,
            intrinsic.Evidence,
            info.ParameterTypes);
        if (hits.Exists(existing => SemanticDefinitions.StructurallyEqual(existing, call)))
        {
            return;
        }

        hits.Add(call);
    }

    private static bool TryShape(
        IReadOnlyList<SemanticExpression> raw,
        DispatchMethodInfo info,
        out SemanticExpression? receiver,
        out List<SemanticExpression> args)
    {
        receiver = null;
        args = raw.ToList();
        if (info.IsStatic == false && args.Count == info.ParameterCount + 1)
        {
            receiver = args[0];
            args = args.Skip(1).ToList();
        }

        if (args.Count != info.ParameterCount)
        {
            return false;
        }

        if (info.ParameterTypes.IsDefaultOrEmpty || info.ParameterTypes.Length != args.Count)
        {
            return true;
        }

        for (var index = 0; index < args.Count; index++)
        {
            if (args[index].Type is not TypeConstraint.Unknown
                && !Compatible(info.ParameterTypes[index], args[index].Type))
            {
                return false;
            }
        }

        return true;
    }

    private static bool Compatible(TypeConstraint expected, TypeConstraint actual) => (expected, actual) switch
    {
        (TypeConstraint.ManagedReference { Type: { } left }, TypeConstraint.ManagedReference { Type: { } right }) =>
            TypeKey.SameDefinition(left, right),
        (TypeConstraint.ManagedValue { Type: { } left }, TypeConstraint.ManagedValue { Type: { } right }) =>
            TypeKey.SameDefinition(left, right),
        (TypeConstraint.ManagedByRef { Type: { } left }, TypeConstraint.ManagedByRef { Type: { } right }) =>
            TypeKey.SameDefinition(left, right),
        (TypeConstraint.ManagedByRef { Type: { } left }, TypeConstraint.ManagedValue { Type: { } right }) =>
            TypeKey.SameDefinition(left, right),
        (TypeConstraint.NativePointer { Pointee: var left }, TypeConstraint.NativePointer { Pointee: var right }) =>
            left is null || right is null || TypeConstraintShape.Same(left, right),
        (TypeConstraint.Enum { Type: var left }, TypeConstraint.Enum { Type: var right }) =>
            TypeKey.SameDefinition(left, right),
        (TypeConstraint.Enum { Underlying.Width: var left }, TypeConstraint.Integer { Width: var right }) =>
            left == right || right == 0,
        (TypeConstraint.Integer { Width: var left }, TypeConstraint.Integer { Width: var right }) => left == right || left == 0 || right == 0,
        (TypeConstraint.Float { Width: var left }, TypeConstraint.Float { Width: var right }) => left == right,
        _ => false
    };

    private static SemanticExpression FoldExpression(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int[] folded,
        int pointerSize = 8)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
            || TryArray(intrinsic, definitions, lookup, context, pointerSize) is not { } element)
        {
            return expression;
        }

        folded[0]++;
        return element;
    }

    private static IReadOnlyList<SemanticStatement>? TryStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize = 8) =>
        store.Name is ("store.unknown" or "store.compound") && store.Arguments.Length >= 3
            ? TryArrayStore(store, definitions, lookup, context, pointerSize)
            : null;

    private static SemanticExpression? TryArray(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize = 8)
    {
        if (intrinsic.Name is not ("load.unknown" or "load.compound") || intrinsic.Arguments.Length < 2)
        {
            return null;
        }

        if (SemanticConstants.TryInt64(intrinsic.Arguments[1], out var offset))
        {
            var address = UnwrapAddress(intrinsic.Arguments[0], definitions);
            if (!IsArrayAddress(address) && !ManagedArrayType.IsArray(address.Type) && offset >= 0)
            {
                return null;
            }

            return ArrayAccess(address, offset, definitions, lookup, context, intrinsic.Evidence, intrinsic.AccessWidth, pointerSize);
        }

        var sum = new SemanticExpression.Binary(
            "+",
            intrinsic.Arguments[0],
            intrinsic.Arguments[1],
            intrinsic.Arguments[0].Type,
            intrinsic.Evidence);
        return ArrayAccess(sum, 0, definitions, lookup, context, intrinsic.Evidence, intrinsic.AccessWidth, pointerSize);
    }

    private static IReadOnlyList<SemanticStatement>? TryArrayStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize = 8)
    {
        if (store.Name is not ("store.unknown" or "store.compound")
            || store.Arguments.Length < 3
            || !SemanticConstants.TryInt64(store.Arguments[^1], out var offset))
        {
            return null;
        }

        var basis = UnwrapAddress(store.Arguments[^2], definitions);
        if (!IsArrayAddress(basis) && !ManagedArrayType.IsArray(basis.Type) && offset >= 0)
        {
            return null;
        }

        var values = store.Arguments.Take(store.Arguments.Length - 2).ToList();
        if (values.Count is < 1 or > 2
            || ArrayAccess(basis, offset, definitions, lookup, context, store.Evidence, values.Count == 1 ? store.AccessWidth : 0, pointerSize) is not { } access)
        {
            return null;
        }

        if (values.Count == 1)
        {
            if (store.AccessWidth > 0 && FieldWidth(access.Type, lookup, context, pointerSize) is > 0 and var written && written != store.AccessWidth)
            {
                return null;
            }

            return [new SemanticStatement.Assign(access, values[0], store.Evidence)];
        }

        if (access is not SemanticExpression.ArrayElement { Type: TypeConstraint.ManagedValue { Type: { } element } } elementAccess)
        {
            return null;
        }

        var cursor = 0L;
        var fields = new List<SemanticExpression>();
        foreach (var value in values)
        {
            if (Width(value.Type, 0, pointerSize) is not int width
                || lookup.FindInstanceField(element, cursor, context) is not { } field
                || FieldWidth(field.Type, lookup, context, pointerSize) != width)
            {
                return null;
            }

            fields.Add(new SemanticExpression.Field(field.Key, elementAccess, false, field.Type, store.Evidence));
            cursor += width;
        }

        return values.Select((value, index) =>
            (SemanticStatement)new SemanticStatement.Assign(fields[index], value, store.Evidence)).ToList();
    }

    /// <summary>
    /// 局部常常只是 <c>数组 + 下标 × 元素宽</c> 的抄写。负位移是指针已经停在元素内部，
    /// 往前读前一个字段。
    /// </summary>
    private static SemanticExpression UnwrapAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is not SemanticExpression.Local local
                || !seen.Add(local.Id)
                || !definitions.TryGetValue(local.Id, out var defined))
            {
                break;
            }

            if (defined is SemanticExpression.Binary or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" } or SemanticExpression.Local)
            {
                current = defined;
                continue;
            }

            break;
        }

        return current;
    }

    private static bool IsArrayAddress(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "+" or "add" }
        || expression is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" };

    /// <param name="width">
    /// 访存指令自己的宽度（0 表示不知道）。落在值类型元素起点、又比元素窄的读写（PackedLaneScalarization 拆出来的
    /// <c>str s</c> 写 Color 的 r）是元素起点那个同宽的叶子字段，不是整个元素。
    /// </param>
    private static SemanticExpression? ArrayAccess(
        SemanticExpression address,
        long offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence,
        int width = 0,
        int pointerSize = 8)
    {
        if (!ArrayAddressing.TrySlot(
                address,
                offset,
                definitions,
                lookup,
                context,
                out var array,
                out var index,
                out var fieldOffset,
                out var elementType))
        {
            return null;
        }

        // 带宽度时落点得正好那么宽：32 字节的 `ldp q1, q2` 落在 44 字节的 RaycastHit 起点不是整颗元素，16 字节的读落在 m_Distance 上也不是
        // 那一个字段（ootii RaycastExt.Sort 经栈上临时格的整颗拷贝），收成了就是读少了 / 写少了的静默错码。对不上就不收，留给按字节拼的趟。
        var element = new SemanticExpression.ArrayElement(array, index, elementType, evidence);
        if (fieldOffset == 0)
        {
            if (width <= 0)
            {
                return element;
            }

            return LeafAtStart(element, width, lookup, context, evidence, pointerSize) is { } leaf
                ? leaf
                : FieldWidth(elementType, lookup, context, pointerSize) is var whole && (whole <= 0 || whole == width) ? element : null;
        }

        if (elementType is not TypeConstraint.ManagedValue { Type: { } elementKey }
            || lookup.FindInstanceField(elementKey, fieldOffset, context) is not { } field
            || width > 0 && FieldWidth(field.Type, lookup, context, pointerSize) is > 0 and var fieldWidth && fieldWidth != width)
        {
            return null;
        }

        return new SemanticExpression.Field(field.Key, element, false, field.Type, evidence);
    }

    /// <summary>值类型元素起点处、恰好 <paramref name="width"/> 字节宽的那一层字段（沿 0 号字段往里找）；元素不比它宽就为 null。</summary>
    private static SemanticExpression.Field? LeafAtStart(
        SemanticExpression whole,
        int width,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence,
        int pointerSize = 8)
    {
        var current = whole;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: { } type }
                || lookup.UnboxedInstanceSize(type, context) is not int size
                || size <= width
                || lookup.FindInstanceField(type, 0, context) is not { } first)
            {
                return null;
            }

            var next = new SemanticExpression.Field(first.Key, current, false, first.Type, evidence);
            var leafWidth = first.Type switch
            {
                TypeConstraint.Integer integer => integer.Width / 8,
                TypeConstraint.Float floating => floating.Width / 8,
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer => pointerSize,
                TypeConstraint.ManagedValue { Type: { } nested } => lookup.UnboxedInstanceSize(nested, context) ?? 0,
                _ => 0
            };
            if (leafWidth == width)
            {
                return next;
            }

            if (leafWidth < width || first.Type is not TypeConstraint.ManagedValue)
            {
                return null;
            }

            current = next;
        }

        return null;
    }

    private static int? Width(TypeConstraint type, int accessWidth, int pointerSize = 8)
    {
        if (accessWidth > 0)
        {
            return accessWidth;
        }

        return type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => pointerSize,
            TypeConstraint.Integer { Width: > 0 } integer => integer.Width / 8,
            TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
            _ => null
        };
    }

    private static int FieldWidth(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context, int pointerSize = 8) => type switch
    {
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => pointerSize,
        TypeConstraint.Integer { Width: > 0 } integer => integer.Width / 8,
        TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
        TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key, context) ?? 0,
        _ => 0
    };

    private static TypeKey? Owner(SemanticExpression expression) => expression.Type switch
    {
        TypeConstraint.ManagedReference { Type: { } type } => type,
        TypeConstraint.ManagedValue { Type: { } type } => type,
        _ => null
    };
}
