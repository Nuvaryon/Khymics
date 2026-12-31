using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ArrayEmptyFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 <c>Array.Empty&lt;T&gt;()</c> 的 il2cpp 形状收成一次泛型调用。
///
/// 2020–6000 的 BCL 都是读缓存空数组：codegen 先拿到
/// <c>metadata.method:System.Array::Empty`1</c> 这份
/// <c>MethodInfo*</c>，再走 <c>method-&gt;rgctx_data</c> /
/// <c>method-&gt;klass-&gt;static_fields</c>。usage 槽本身没有类型实参，
/// 直接当方法组写出来编不过（<c>Array.Empty</c>），于是 leftover 停在
/// <c>Invoke("metadata.method:…Empty`1")</c> 或误收成
/// <c>array.get(Empty`1, 3)</c>。T 从这次值已经被定成的 <c>T[]</c>
/// 收回来，定不出来就用 <c>object</c>（<c>params object[]</c> 的空实参）。
/// </summary>
public static class ArrayEmptyFolding
{
    public static ArrayEmptyFoldingResult Apply(
        SemanticMethod method,
        IStaticFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup as IInstanceFieldLookup);
        var arrayType = new TypeKey(coreLib, "System", "Array");
        var objectType = new TypeKey(coreLib, "System", "Object");
        var total = 0;
        for (var round = 0; round < 4; round++)
        {
            var once = ApplyOnce(method, lookup, arrayType, objectType);
            if (once.Folded == 0)
            {
                return total == 0
                    ? once
                    : new ArrayEmptyFoldingResult(method, total);
            }

            method = once.Method;
            total += once.Folded;
        }

        return new ArrayEmptyFoldingResult(method, total);
    }

    private static ArrayEmptyFoldingResult ApplyOnce(
        SemanticMethod method,
        IStaticFieldLookup? lookup,
        TypeKey arrayType,
        TypeKey objectType)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var emptyLocals = CollectEmptyLocals(method, definitions, lookup);
        // 当前方法或它的声明类型是泛型时，裸类型形参（`Array.Empty<T>()` 的 T）才在作用域里。
        var scope = PrintedGenericTypeKeys.TypeParametersInScope(method.Method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var original in block.Statements)
            {
                // 先认「真的调了一次」的形状（见 DirectCall）：它的两个操作数都是那枚 usage，下面按「读缓存」的链去收会各收成一个 Empty()。
                var statement = SemanticExpressionRewrite.Statement(
                    original,
                    expression => DirectCall(expression, definitions, scope, lookup, method.Method, arrayType, objectType, ref folded));
                changed |= !ReferenceEquals(statement, original);
                if (statement is SemanticStatement.Expression expression
                    && (IsEmptyInitializerCall(statement, definitions)
                        || IsEmptyCallOrWalk(expression.Value, definitions, lookup, emptyLocals)))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.Assign assign)
                {
                    var value = SemanticExpressionRewrite.Expression(
                        assign.Value,
                        expression => Rewrite(expression, definitions, lookup, emptyLocals, scope, method, arrayType, objectType, ref folded));
                    if (IsEmptyCallOrWalk(assign.Target, definitions, lookup, emptyLocals)
                        && IsEmptyCallOrWalk(value, definitions, lookup, emptyLocals))
                    {
                        folded++;
                        changed = true;
                        continue;
                    }

                    // 赋给 IReadOnlyList<T> / IEnumerable<T> 这样的目标：T 就是目标的类型实参（`CachedStates = Array.Empty<IState>()`）。
                    if (value is SemanticExpression.Call { GenericArgumentsProven: false } guessed
                        && IsEmptyCall(guessed)
                        && assign.Target.Type is TypeConstraint.ManagedReference { Type: { IsConstructed: true, Arguments: [var element] } })
                    {
                        value = WithProvenElement(guessed, element, arrayType);
                        folded++;
                    }

                    if (ReferenceEquals(value, assign.Value))
                    {
                        statements.Add(statement);
                        continue;
                    }

                    statements.Add(assign with { Value = value });
                    changed = true;
                    continue;
                }

                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => Rewrite(expression, definitions, lookup, emptyLocals, scope, method, arrayType, objectType, ref folded));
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

        return folded == 0
            ? new ArrayEmptyFoldingResult(method, 0)
            : new ArrayEmptyFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// 完全共享的方法体里 <c>Array.Empty&lt;T&gt;()</c> 没有内联成读缓存：T 运行时才知道，是经 RGCTX 方法项的一次真调用
    /// <c>mi-&gt;methodPointer(mi)</c>（没有用户实参，隐藏实参就是那枚 usage）。这就是那次调用本身，元素类型是 usage 写明的实例
    /// （类型格里那一个实参）。按「读缓存空数组」的链去收，调用目标和隐藏的 MethodInfo 各成一个 <c>Empty()</c>，
    /// 剩下一条 <c>call.indirect(Empty(), Empty())</c>。
    /// </summary>
    private static SemanticExpression DirectCall(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool scope,
        IStaticFieldLookup? lookup,
        MethodKey current,
        TypeKey arrayType,
        TypeKey objectType,
        ref int folded)
    {
        // 直接调用形式 `call.unknown(EmptyUsage, ...)`（如未内联的泛型 `Array.Empty<T>()`）：
        // 唯一真参数是隐藏 MethodInfo usage，后续寄存器残留无副作用时一并折叠为 `Array.Empty<T>()`。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [var directHidden, .. var directLeftovers] } directCall
            && directLeftovers.All(IsRegisterValue)
            && SemanticDefinitions.Deref(directHidden, definitions) is SemanticExpression.RuntimeIntrinsic directUsage
            && IsEmptyUsage(directUsage))
        {
            folded++;
            var directElement = (SharedGenericUseFolding.UsageInstantiationArgument(directUsage) is { } directInstance ? Closed(directInstance, scope) : null)
                ?? Closed(RgctxInstanceElement(directUsage, definitions, lookup, current), scope);
            return EmptyCall(directElement ?? objectType, arrayType, directCall.Evidence) with
            {
                GenericArgumentsProven = directElement is not null,
                InlinedAccessor = InlinedAccessorKind.None
            };
        }

        // Array.Empty<T>() 没有用户形参，被调方只读 x0（隐藏的 MethodInfo）：按 ABI 猜进实参表、夹在中间的那几个寄存器值
        // （blr 时 x1 里留着的旧 MethodInfo，UniTask.WhenAll<T> 的 `Array.Empty<T>()`）不是实参。它们只是寄存器里的值、没有副作用时照收。
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "call.indirect", Arguments: [var hidden, .. var leftovers, var target] } call
            || !leftovers.All(IsRegisterValue)
            || SemanticDefinitions.Deref(hidden, definitions) is not SemanticExpression.RuntimeIntrinsic usage
            || !IsEmptyUsage(usage)
            || SemanticDefinitions.Deref(target, definitions) is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var owner, ..] } pointer
            || pointer.Arguments.Length > 2
            || pointer.Arguments.Length == 2 && !(SemanticConstants.TryInt64(pointer.Arguments[1], out var at) && at == 0)
            || SemanticDefinitions.Deref(owner, definitions) is not SemanticExpression.RuntimeIntrinsic pointed
            || pointed.Name != usage.Name)
        {
            return expression;
        }

        folded++;
        var element = (SharedGenericUseFolding.UsageInstantiationArgument(usage) is { } instance ? Closed(instance, scope) : null)
            ?? Closed(RgctxInstanceElement(usage, definitions, lookup, current), scope);
        // 这一条是真的调了一次（bl），不是读缓存。
        return EmptyCall(element ?? objectType, arrayType, call.Evidence) with { GenericArgumentsProven = element is not null, InlinedAccessor = InlinedAccessorKind.None };
    }

    /// <summary>
    /// usage 读自本方法的 RGCTX 表（<c>metadata.method:…Empty`1(method-&gt;rgctx_data, 槽 × 指针宽)</c>）：那一项 metadata 写明了实例
    /// （完全共享的 <c>WhenAll&lt;T&gt;</c> 里是 <c>Array.Empty&lt;T&gt;</c>，T 是本方法的类型形参），它的类型实参就是元素类型。
    /// usage 结点自己的类型说不出来时用（以前退成 <c>Array.Empty&lt;object&gt;()</c>）。
    /// </summary>
    private static TypeKey? RgctxInstanceElement(
        SemanticExpression.RuntimeIntrinsic usage,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? lookup,
        MethodKey current) =>
        lookup is { PointerSize: { } pointer, MethodInfoRgctxDataDisplacement: { } rgctxData }
        && pointer > 0
        && usage.Arguments is [var table, var at]
        && SemanticConstants.TryInt64(at, out var offset)
        && offset >= 0
        && offset % pointer == 0
        && SemanticDefinitions.Deref(table, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var owner, var displacement] }
        && SemanticConstants.TryInt64(displacement, out var tableOffset)
        && tableOffset == rgctxData
        && SemanticDefinitions.Deref(owner, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo", Arguments.IsEmpty: true }
        && lookup.FindRgctxSlot(current, checked((int)(offset / pointer))) is { Method: { Arguments: [var element] } }
            ? element
            : null;

    /// <summary>只是寄存器里的值（局部、形参、常量、说不清的占位）：求值没有副作用。</summary>
    private static bool IsRegisterValue(SemanticExpression expression) =>
        expression is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant or SemanticExpression.Unknown;

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? lookup,
        IReadOnlySet<int> emptyLocals,
        bool scope,
        SemanticMethod method,
        TypeKey arrayType,
        TypeKey objectType,
        ref int folded)
    {
        // 调用本身不是一条读缓存的链。实例与返回类型一致时保留原有签名证据和直接调用标记。
        // 外层的形参和赋值目标仍可给尚未证明的实例补充证据。
        if (expression is SemanticExpression.Call existing && IsEmptyCall(existing)
            && (existing.GenericArgumentsProven || existing.UsageInstance is not null
                || existing.Method is { Arguments: [var argument] }
                    && Closed(ElementOf(existing.Type), scope) == argument))
        {
            return expression;
        }

        if (expression is SemanticExpression.Unary
            {
                Operator: "as" or "cast" or "conv"
            } unary
            && (IsEmptyWalk(unary.Operand, definitions, lookup, emptyLocals)
                || SemanticDefinitions.Deref(unary.Operand, definitions)
                    is SemanticExpression.Field cache
                    && IsEmptyArrayCacheField(cache, arrayValue: false)))
        {
            folded++;
            return EmptyCall(
                Closed(ElementOf(unary.Type), scope)
                    ?? Closed(ElementFromCacheType(
                        SemanticDefinitions.Deref(unary.Operand, definitions) is SemanticExpression.Field cached
                            ? cached.Key.DeclaringType
                            : default,
                        method,
                        lookup,
                        arrayType.Assembly), scope)
                    ?? objectType,
                arrayType,
                unary.Evidence);
        }

        if (IsOpenEmptyCall(expression) is { } open)
        {
            folded++;
            return EmptyCall(Closed(ElementOf(open.Type), scope) ?? objectType, arrayType, open.Evidence);
        }

        if (expression is SemanticExpression.Field staticCache
            && IsEmptyArrayCacheField(staticCache, arrayValue: false))
        {
            folded++;
            return EmptyCall(
                Closed(ElementOf(staticCache.Type), scope)
                    ?? Closed(ElementFromCacheType(staticCache.Key.DeclaringType, method, lookup, arrayType.Assembly), scope)
                    ?? objectType,
                arrayType,
                staticCache.Evidence);
        }

        if (expression is SemanticExpression.Call call
            && TryReplaceEmptyCacheArguments(call, definitions, lookup, scope, method, arrayType, objectType, out var replaced))
        {
            folded++;
            return replaced;
        }

        if (!IsEmptyWalk(expression, definitions, lookup, emptyLocals))
        {
            return expression;
        }

        // 定义就是元素已证明的那次 Empty 调用（RGCTX 项写明的 `Array.Empty<T>`）：用它本身，不按用处的类型重猜——用处常是个说不清类型的
        // 寄存器局部，重猜就退成了 `Array.Empty<object>()`（UniTask.WhenAll<T> 的 `FromResult(Array.Empty<T>())`）。
        if (expression is SemanticExpression.Local
            && SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.Call { GenericArgumentsProven: true } provenDefinition
            && IsEmptyCall(provenDefinition))
        {
            folded++;
            return provenDefinition;
        }

        folded++;
        return EmptyCall(Closed(ElementOf(expression.Type), scope) ?? objectType, arrayType, expression.Evidence);
    }

    /// <summary>
    /// 推出来的元素类型是不在作用域里的裸类型形参（缓存字段 <c>EmptyArray&lt;T&gt;.Value</c> 没代换的 <c>T[]</c>）时等于没推出来，
    /// 交给下一个来源。
    /// </summary>
    private static TypeKey? Closed(TypeKey? element, bool scope) =>
        element is { } key && !scope && FactDbSemanticAdapters.IsBareTypeParameter(key) ? null : element;

    /// <summary>
    /// 类初始化折掉守卫之后，未就绪侧常留下一条
    /// <c>call.Empty()</c> 或只以 <c>EmptyUsage</c> 为实参的 <c>call.unknown</c>。源码里没有这次调用。
    /// </summary>
    private static bool IsEmptyInitializerCall(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var value = statement switch
        {
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Assign assign => assign.Value,
            _ => null
        };
        if (value is null)
        {
            return false;
        }

        if (value is SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            if (intrinsic.Name is "call.Empty" or "call.Empty`1"
                && (intrinsic.Arguments.IsDefaultOrEmpty
                    || intrinsic.Arguments.All(
                        argument => IsEmptyUsage(
                            SemanticDefinitions.Deref(argument, definitions)))))
            {
                return true;
            }

            if (intrinsic.Name == "call.unknown"
                && !intrinsic.Arguments.IsDefaultOrEmpty
                && intrinsic.Arguments.All(
                    argument => IsEmptyUsage(
                        SemanticDefinitions.Deref(argument, definitions))))
            {
                return true;
            }
        }

        return IsOpenEmptyCall(value) is { Arguments: { IsDefaultOrEmpty: true } or { Length: 0 } };
    }

    private static bool IsEmptyCallOrWalk(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? lookup,
        IReadOnlySet<int> emptyLocals) =>
        IsEmptyCall(expression)
        || IsEmptyWalk(expression, definitions, lookup, emptyLocals)
        || expression is SemanticExpression.Field cache
            && IsEmptyArrayCacheField(cache, arrayValue: false);

    internal static bool IsEmptyCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call call
        && string.Equals(call.DisplayName, "Empty", StringComparison.Ordinal)
        && call.Method is { } method
        && IsArrayType(method.DeclaringType)
        && (call.Arguments.IsDefaultOrEmpty || call.Arguments.Length == 0);

    private static SemanticExpression.Call? IsOpenEmptyCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call call
            && string.Equals(call.DisplayName, "Empty", StringComparison.Ordinal)
            && call.Method is { } key
            && IsArrayType(key.DeclaringType)
            && !key.IsConstructed
            && (call.Arguments.IsDefaultOrEmpty || call.Arguments.Length == 0)
            ? call
            : null;

    private static HashSet<int> CollectEmptyLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? lookup)
    {
        var writes = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!writes.TryGetValue(local.Id, out var values))
            {
                values = [];
                writes[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var empty = new HashSet<int>();
        foreach (var (id, values) in writes)
        {
            if (values.Count == 0
                || !values.All(value => IsEmptyRoot(value, definitions, lookup)))
            {
                continue;
            }

            empty.Add(id);
        }

        return empty;
    }

    private static bool IsEmptyRoot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? lookup) =>
        IsEmptyCall(expression)
        || IsEmptyWalk(expression, definitions, lookup, emptyLocals: null)
        || SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.Field cache
            && IsEmptyArrayCacheField(cache, arrayValue: false);

    private static bool IsEmptyWalk(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? lookup,
        IReadOnlySet<int>? emptyLocals)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Local local
            && emptyLocals is not null
            && emptyLocals.Contains(local.Id))
        {
            return true;
        }

        var sawRgctx = false;
        for (var depth = 0; depth < 10; depth++)
        {
            if (IsEmptyUsage(current))
            {
                return true;
            }

            if (current is SemanticExpression.ArrayElement element)
            {
                current = SemanticDefinitions.Deref(element.Array, definitions);
                continue;
            }

            if (IsEmptyCall(current))
            {
                return true;
            }

            if (MatchLoad(current, out var inner, out var offset))
            {
                var basis = SemanticDefinitions.Deref(inner, definitions);
                // MethodInfo 已经收成 Array.Empty() 之后，后面还挂着
                // klass/static_fields 那几枪，整条链仍是空数组。
                if (IsEmptyUsage(basis) || IsEmptyCall(basis))
                {
                    current = basis;
                    continue;
                }

                if (IsMethodOrClassTable(offset, lookup))
                {
                    sawRgctx |= IsRgctxTable(offset, lookup);
                    current = basis;
                    continue;
                }

                if (sawRgctx
                    && lookup?.PointerSize is { } pointer
                    && pointer > 0
                    && offset >= 0
                    && offset % pointer == 0
                    && offset / pointer < 16)
                {
                    current = basis;
                    continue;
                }

                return false;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var slot]
                })
            {
                current = SemanticDefinitions.Deref(slot, definitions);
                continue;
            }

            return false;
        }

        return false;
    }

    private static bool MatchLoad(
        SemanticExpression expression,
        out SemanticExpression inner,
        out long offset)
    {
        inner = expression;
        offset = 0;
        return expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && intrinsic.Name is "load.unknown" or "load.compound"
            && intrinsic.Arguments.Length >= 2
            && SemanticConstants.TryInt64(intrinsic.Arguments[1], out offset)
            && (inner = intrinsic.Arguments[0]) is not null;
    }

    private static bool IsMethodOrClassTable(long offset, IStaticFieldLookup? lookup) =>
        lookup is not null
        && (offset == lookup.MethodInfoRgctxDataDisplacement
            || offset == lookup.MethodInfoKlassDisplacement
            || offset == lookup.ClassRgctxDataDisplacement
            || offset == lookup.StaticFieldsDisplacement);

    private static bool IsRgctxTable(long offset, IStaticFieldLookup? lookup) =>
        lookup is not null
        && (offset == lookup.MethodInfoRgctxDataDisplacement
            || offset == lookup.ClassRgctxDataDisplacement);

    private static bool IsEmptyUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && FactDbVirtualDispatchResolver.TryParseUsageName(
            intrinsic.Name,
            out _,
            out var fullName,
            out var methodName)
        && string.Equals(methodName, "Empty", StringComparison.Ordinal)
        && IsArrayFullName(fullName);

    private static bool IsArrayType(TypeKey type) =>
        string.Equals(type.Name, "Array", StringComparison.Ordinal)
        && (string.Equals(type.Namespace, "System", StringComparison.Ordinal)
            || string.IsNullOrEmpty(type.Namespace));

    private static bool IsArrayFullName(string fullName) =>
        string.Equals(fullName, "System.Array", StringComparison.Ordinal)
        || string.Equals(fullName, "Array", StringComparison.Ordinal)
        || fullName.EndsWith(".Array", StringComparison.Ordinal);

    /// <summary>
    /// BCL 里空数组缓存：<c>EmptyArray&lt;T&gt;.Value</c> 就是
    /// <c>Array.Empty&lt;T&gt;()</c>。<c>EmptyInternalEnumerator&lt;T&gt;.Value</c>
    /// 是空枚举器单例，只有这次值已经被当成 <c>T[]</c> 用时才收——
    /// 那是 MethodInfo 走到了错误的静态字段，源码仍是 Empty。
    /// </summary>
    private static bool IsEmptyArrayCacheField(
        SemanticExpression.Field field,
        bool arrayValue)
    {
        if (!field.IsStatic || !IsCacheValueName(field.Key.Name))
        {
            return false;
        }

        var declaring = field.Key.DeclaringType.Name ?? "";
        if (ContainsCacheName(declaring, "EmptyArray"))
        {
            return true;
        }

        return ContainsCacheName(declaring, "EmptyInternalEnumerator")
            && (!arrayValue || ManagedArrayType.IsArray(field.Type));
    }

    private static SemanticExpression PeelCasts(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary
            {
                Operator: "as" or "cast" or "conv"
            } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    /// <summary>
    /// 被调方法<b>声明</b>的第 <paramref name="index"/> 个形参是 <c>X[]</c> 时的 X（开放签名，不代换任何实参）。签名里有类型形参时
    /// metadata 代换不了、整份为空——那一格可能是被共享实现擦成 <c>object[]</c> 的 <c>T[]</c>，不算证明；形参全是具体类型时
    /// <c>params object[]</c> 的空实参就是 <c>Array.Empty&lt;object&gt;()</c>（<c>AndroidJavaObject.Call&lt;T&gt;(string, params object[])</c>）。
    /// </summary>
    private static TypeKey? DeclaredElement(
        SemanticExpression.Call call,
        int index,
        IMethodReturnTypeLookup? signatures,
        bool scope)
    {
        if (signatures is null || call.Method is not { } method)
        {
            return null;
        }

        var open = method with
        {
            GenericArguments = default,
            DeclaringType = method.DeclaringType with { GenericArguments = default }
        };
        return signatures.MethodParameterTypes(open) is { } declared && index < declared.Length
            ? Closed(ElementOf(declared[index]), scope)
            : null;
    }

    private static bool TryReplaceEmptyCacheArguments(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? lookup,
        bool scope,
        SemanticMethod method,
        TypeKey arrayType,
        TypeKey objectType,
        out SemanticExpression.Call replaced)
    {
        var signatures = lookup as IMethodReturnTypeLookup;
        replaced = call;
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        // 每趟对每次调用的每个实参都走到这里，几乎全都不是空数组：被调签名（metadata 里逐个形参代换）只给候选实参查，
        // 实参表也等真要改时才复制。以前每个实参先查签名，这一趟占了整个导出四成多的临时分配。
        ImmutableArray<SemanticExpression>.Builder? arguments = null;
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            var argument = SemanticDefinitions.Deref(
                PeelCasts(call.Arguments[index]),
                definitions);

            // 实参已经按缓存字段的类型收成了 Array.Empty（自底向上，字段先于外层调用被改写）：T 只是按值的类型猜的，
            // 被调签名证明得出时换成证明过的那个。
            if (argument is SemanticExpression.Call { GenericArgumentsProven: false } guessed && IsEmptyCall(guessed))
            {
                if (DeclaredElement(call, index, signatures, scope) is not { } proven)
                {
                    continue;
                }

                arguments ??= call.Arguments.ToBuilder();
                arguments[index] = WithProvenElement(guessed, proven, arrayType);
                continue;
            }

            if (argument is not SemanticExpression.Field cache
                || !IsEmptyArrayCacheField(cache, arrayValue: false))
            {
                continue;
            }

            var fromSignature = DeclaredElement(call, index, signatures, scope);
            var parameter = !call.ParameterTypes.IsDefaultOrEmpty
                && index < call.ParameterTypes.Length
                    ? call.ParameterTypes[index]
                    : cache.Type;
            arguments ??= call.Arguments.ToBuilder();
            arguments[index] = EmptyCall(
                fromSignature
                    ?? Closed(ElementOf(parameter), scope)
                    ?? Closed(ElementFromCacheType(cache.Key.DeclaringType, method, lookup, arrayType.Assembly), scope)
                    ?? objectType,
                arrayType,
                cache.Evidence) with
            {
                GenericArgumentsProven = fromSignature is not null
            };
        }

        if (arguments is null)
        {
            return false;
        }

        replaced = call with { Arguments = arguments.ToImmutable() };
        return true;
    }

    private static SemanticExpression.Call WithProvenElement(SemanticExpression.Call call, TypeKey element, TypeKey arrayType)
    {
        var signature = EmptyCall(element, arrayType, call.Evidence);
        return call with
        {
            GenericArgumentsProven = true,
            Method = call.Method is { } key ? key with { GenericArguments = [element] } : signature.Method,
            Type = TypeConstraintShape.Same(call.Type, signature.Type) ? call.Type : signature.Type
        };
    }

    private static bool IsCacheValueName(string? name) =>
        name is "Value" or "value" or "_value" or "s_emptyArray" or "Empty";

    private static bool ContainsCacheName(string declaring, string token) =>
        declaring.Contains(token, StringComparison.Ordinal);

    private static TypeKey? ElementFromCacheType(
        TypeKey declaring,
        SemanticMethod method,
        IStaticFieldLookup? lookup,
        string coreLib)
    {
        if (declaring.Arguments.Length == 1)
        {
            return declaring.Arguments[0];
        }

        var name = declaring.Name ?? "";
        var open = name.IndexOf('<');
        var close = name.LastIndexOf('>');
        if (open <= 0 || close <= open + 1)
        {
            return null;
        }

        var argument = name[(open + 1)..close].Trim();
        if (string.IsNullOrEmpty(argument))
        {
            return null;
        }

        if (lookup is Analyst.IAnalystCatalog catalog
            && catalog.FindTypes(argument, method.Method.DeclaringType) is { Count: 1 } found)
        {
            return found[0];
        }

        TypeKey? matched = null;
        foreach (var expr in SemanticMethodWalk.AllExpressions(method))
        {
            TypeKey? candidate = expr.Type switch
            {
                TypeConstraint.ManagedReference r => r.Type,
                TypeConstraint.ManagedValue v => v.Type,
                TypeConstraint.ManagedByRef b => b.Type,
                TypeConstraint.Enum e => e.Type,
                _ => null
            };
            if (candidate is { } key && string.Equals(key.FullName, argument, StringComparison.Ordinal))
            {
                if (matched is not null && !matched.Value.Equals(key))
                {
                    return null;
                }

                matched = key;
            }
        }

        if (matched is not null)
        {
            return matched;
        }

        var last = argument.LastIndexOf('.');
        if (last <= 0)
        {
            return null;
        }

        var ns = argument[..last];
        var simple = argument[(last + 1)..];
        if (ns == "System")
        {
            return new TypeKey(coreLib, ns, simple);
        }

        return null;
    }

    private static TypeKey? ElementOf(TypeConstraint type)
    {
        if (ManagedArrayType.TryElement(type, out var element))
        {
            return element switch
            {
                TypeConstraint.ManagedReference { Type: { } key } => key,
                TypeConstraint.ManagedValue { Type: { } value } => value,
                TypeConstraint.Enum { Type: { } enumerated } => enumerated,
                _ => ManagedArrayType.KeyOf(element)
            };
        }

        return type is TypeConstraint.ManagedReference { Type: { } array } && ManagedArrayType.IsArray(array)
            ? array with { Name = array.Name.TrimEnd('[', ']', ',') }
            : null;
    }

    /// <summary>
    /// 收成的 <c>Array.Empty&lt;T&gt;()</c>。默认标成内联读：二进制里只是读了一次 <c>EmptyArray&lt;T&gt;.Value</c> 这个静态字段（方法体被内联了），
    /// 与折回的静态取值器同账（<see cref="InlinedAccessorPurity.IsPureStaticLoad"/>）——求值没有副作用，结果没人用就是残渣。
    /// 真调了一次的那条路（<see cref="DirectCall"/>）自己把标记清掉。
    /// </summary>
    private static SemanticExpression.Call EmptyCall(TypeKey element, TypeKey arrayType, EvidenceSet evidence)
    {
        ManagedArrayType.TryCreate(
            new TypeConstraint.ManagedReference(element, evidence),
            out var array);
        var resolvedArrayType = string.IsNullOrEmpty(array.Name)
            ? element with { Name = element.Name + "[]" }
            : array;
        return new SemanticExpression.Call(
            new MethodKey(
                arrayType,
                "Empty",
                GenericArity: 1,
                GenericArguments: [element]),
            "Empty",
            null,
            [],
            CallDispatch.Direct,
            new TypeConstraint.ManagedReference(resolvedArrayType, evidence),
            evidence)
        {
            InlinedAccessor = InlinedAccessorKind.Getter
        };
    }
}
