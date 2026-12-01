using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// jump table 常把 <c>adrp</c> 页基址和 <c>ldr [page, #off]</c> 拆到不同前驱。
/// 中段 case 里页寄存器变成 <c>Default</c>，但同一方法里别处已经出现过页常量。
///
/// 只在 usage / GOT 表对 <c>page+off</c> <b>唯一</b>命中时才恢复，不猜类型名。
/// 基址必须是未绑定的页寄存器：已经是字段、数组、TypeInfo 的接收者不动，
/// 避免把 <c>Il2CppArray.max_length@24</c> 收成某个 GOT 槽。
/// ARM64 <c>adrp</c> 的页在 4K 对齐的高地址；这里只收 <c>&gt;= 0x1000</c>
/// 的常量当候选页，循环计数不会参与。2020–6000 的 usage 槽寻址都是这套。
///
/// TypeInfo / 静态字段也常被拆到兄弟臂：<c>load.unknown(type, static_fields)</c>
/// 或 <c>load.unknown(obj, instOff)</c> 的基址是 <c>Default</c>。只在同一局部
/// 被赋过唯一一份 <c>metadata.type:</c> 或字段、且位移对得上时才补。
/// TypeInfo 只认 1 参 ldr 或画像里的 <c>Il2CppClass.static_fields</c>；
/// 字段认 1 参或多参，但 <c>page+off</c> 能唯一命中 usage 时不抢。
/// </summary>
internal static class UsagePageRecovery
{
    public const ulong MinimumPage = 0x1000;

    public static void Collect(StructuredStatement statement, ISet<ulong> pages)
    {
        ArgumentNullException.ThrowIfNull(statement);
        ArgumentNullException.ThrowIfNull(pages);
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                Collect(semantic.Statement, pages);
                return;
            case StructuredStatement.Block nested:
                foreach (var child in nested.Statements)
                {
                    Collect(child, pages);
                }

                return;
            case StructuredStatement.If conditional:
                Collect(conditional.Condition, pages);
                Collect(conditional.Then, pages);
                if (conditional.Else is { } els)
                {
                    Collect(els, pages);
                }

                return;
            case StructuredStatement.While loop:
                Collect(loop.Condition, pages);
                Collect(loop.Body, pages);
                return;
            case StructuredStatement.DoWhile loop:
                Collect(loop.Body, pages);
                Collect(loop.Condition, pages);
                return;
            case StructuredStatement.For loop:
                Collect(loop.Initializer, pages);
                Collect(loop.Condition, pages);
                Collect(loop.Iterator, pages);
                Collect(loop.Body, pages);
                return;
            case StructuredStatement.Switch selection:
                Collect(selection.Selector, pages);
                foreach (var arm in selection.Cases)
                {
                    foreach (var match in arm.Matches)
                    {
                        Collect(match, pages);
                    }

                    Collect(arm.Body, pages);
                }

                Collect(selection.Default, pages);
                return;
            case StructuredStatement.Try guarded:
                Collect(guarded.Body, pages);
                Collect(guarded.Handler, pages);
                return;
        }
    }

    public static void Collect(SemanticMethod method, ISet<ulong> pages)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(pages);
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                Collect(statement, pages);
            }
        }
    }

    public static void Seed(
        IInstanceFieldLookup lookup,
        IReadOnlySet<ulong> pages,
        Dictionary<int, SemanticExpression> reaching,
        IEnumerable<SemanticStatement> statements)
    {
        ArgumentNullException.ThrowIfNull(lookup);
        ArgumentNullException.ThrowIfNull(pages);
        ArgumentNullException.ThrowIfNull(reaching);
        ArgumentNullException.ThrowIfNull(statements);
        if (lookup is not IUsageAddressLookup usages || pages.Count == 0)
        {
            return;
        }

        foreach (var statement in statements)
        {
            Seed(statement, usages, pages, reaching, lookup);
        }
    }

    public static void Seed(
        IInstanceFieldLookup lookup,
        IReadOnlySet<ulong> pages,
        Dictionary<int, SemanticExpression> reaching,
        SemanticExpression expression)
    {
        ArgumentNullException.ThrowIfNull(expression);
        Seed(
            lookup,
            pages,
            reaching,
            [new SemanticStatement.Expression(expression, expression.Evidence)]);
    }

    public static void CollectTypeInfos(
        StructuredStatement statement,
        Dictionary<int, SemanticExpression?> unique,
        IReadOnlySet<int> lambdaWritten)
    {
        ArgumentNullException.ThrowIfNull(statement);
        ArgumentNullException.ThrowIfNull(unique);
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                CollectTypeInfos(semantic.Statement, unique, lambdaWritten);
                return;
            case StructuredStatement.Block nested:
                foreach (var child in nested.Statements)
                {
                    CollectTypeInfos(child, unique, lambdaWritten);
                }

                return;
            case StructuredStatement.If conditional:
                CollectTypeInfos(conditional.Then, unique, lambdaWritten);
                if (conditional.Else is { } els)
                {
                    CollectTypeInfos(els, unique, lambdaWritten);
                }

                return;
            case StructuredStatement.While loop:
                CollectTypeInfos(loop.Body, unique, lambdaWritten);
                return;
            case StructuredStatement.DoWhile loop:
                CollectTypeInfos(loop.Body, unique, lambdaWritten);
                return;
            case StructuredStatement.For loop:
                CollectTypeInfos(loop.Initializer, unique, lambdaWritten);
                CollectTypeInfos(loop.Iterator, unique, lambdaWritten);
                CollectTypeInfos(loop.Body, unique, lambdaWritten);
                return;
            case StructuredStatement.Switch selection:
                foreach (var arm in selection.Cases)
                {
                    CollectTypeInfos(arm.Body, unique, lambdaWritten);
                }

                CollectTypeInfos(selection.Default, unique, lambdaWritten);
                return;
            case StructuredStatement.Try guarded:
                CollectTypeInfos(guarded.Body, unique, lambdaWritten);
                CollectTypeInfos(guarded.Handler, unique, lambdaWritten);
                return;
        }
    }

    public static void SeedTypeInfos(
        IInstanceFieldLookup lookup,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> unique,
        Dictionary<int, SemanticExpression> reaching,
        IEnumerable<SemanticStatement> statements)
    {
        ArgumentNullException.ThrowIfNull(lookup);
        ArgumentNullException.ThrowIfNull(pages);
        ArgumentNullException.ThrowIfNull(unique);
        ArgumentNullException.ThrowIfNull(reaching);
        ArgumentNullException.ThrowIfNull(statements);
        if (unique.Count == 0)
        {
            return;
        }

        var staticFields = lookup is IStaticFieldLookup staticLookup
            ? staticLookup.StaticFieldsDisplacement
            : null;
        foreach (var statement in statements)
        {
            SeedBound(statement, unique, reaching, staticFields, lookup, pages);
        }
    }

    public static void SeedTypeInfos(
        IInstanceFieldLookup lookup,
        IReadOnlySet<ulong> pages,
        IReadOnlyDictionary<int, SemanticExpression?> unique,
        Dictionary<int, SemanticExpression> reaching,
        SemanticExpression expression)
    {
        ArgumentNullException.ThrowIfNull(expression);
        SeedTypeInfos(
            lookup,
            pages,
            unique,
            reaching,
            [new SemanticStatement.Expression(expression, expression.Evidence)]);
    }

    public static bool TryUniquePage(
        IUsageAddressLookup usages,
        IReadOnlyCollection<ulong> pages,
        long offset,
        out ulong page)
    {
        ArgumentNullException.ThrowIfNull(usages);
        ArgumentNullException.ThrowIfNull(pages);
        page = 0;
        if (offset < 0)
        {
            return false;
        }

        MetadataUsageBinding? hit = null;
        ulong found = 0;
        foreach (var candidate in pages)
        {
            if (usages.FindUsageAt(unchecked(candidate + (ulong)offset)) is not { } binding)
            {
                continue;
            }

            if (hit is not null && !SameUsage(hit, binding))
            {
                page = 0;
                return false;
            }

            hit = binding;
            found = candidate;
        }

        if (hit is null)
        {
            return false;
        }

        page = found;
        return true;
    }

    private static void Seed(
        SemanticStatement statement,
        IUsageAddressLookup usages,
        IReadOnlySet<ulong> pages,
        Dictionary<int, SemanticExpression> reaching,
        IInstanceFieldLookup lookup)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                Seed(assign.Target, usages, pages, reaching, lookup);
                Seed(assign.Value, usages, pages, reaching, lookup);
                return;
            case SemanticStatement.Expression expression:
                Seed(expression.Value, usages, pages, reaching, lookup);
                return;
            case SemanticStatement.Return { Value: { } value }:
                Seed(value, usages, pages, reaching, lookup);
                return;
            case SemanticStatement.Throw thrown:
                Seed(thrown.Value, usages, pages, reaching, lookup);
                return;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    Seed(argument, usages, pages, reaching, lookup);
                }

                return;
        }
    }

    private static void Seed(
        SemanticExpression expression,
        IUsageAddressLookup usages,
        IReadOnlySet<ulong> pages,
        Dictionary<int, SemanticExpression> reaching,
        IInstanceFieldLookup lookup)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            && load.Arguments[0] is SemanticExpression.Local local
            && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
            && !RuntimeStructureQueries.IsKlassPointerDisplacement(lookup, offset)
            && IsUnboundPageBase(local, reaching)
            && TryUniquePage(usages, pages, offset, out var page))
        {
            reaching[local.Id] = new SemanticExpression.Constant(
                page,
                local.Type,
                load.Evidence);
        }

        switch (expression)
        {
            case SemanticExpression.Binary binary:
                Seed(binary.Left, usages, pages, reaching, lookup);
                Seed(binary.Right, usages, pages, reaching, lookup);
                return;
            case SemanticExpression.Unary unary:
                Seed(unary.Operand, usages, pages, reaching, lookup);
                return;
            case SemanticExpression.Call call:
                if (call.Receiver is { } receiver)
                {
                    Seed(receiver, usages, pages, reaching, lookup);
                }

                foreach (var argument in call.Arguments)
                {
                    Seed(argument, usages, pages, reaching, lookup);
                }

                return;
            case SemanticExpression.Field { Receiver: { } fieldReceiver }:
                Seed(fieldReceiver, usages, pages, reaching, lookup);
                return;
            case SemanticExpression.ArrayElement element:
                Seed(element.Array, usages, pages, reaching, lookup);
                Seed(element.Index, usages, pages, reaching, lookup);
                if (element.Second is { } trailing)
                {
                    Seed(trailing, usages, pages, reaching, lookup);
                }

                return;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    Seed(argument, usages, pages, reaching, lookup);
                }

                return;
        }
    }

    private static void Collect(SemanticStatement statement, ISet<ulong> pages)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                if (TryPageConstant(assign.Value, out var assigned))
                {
                    pages.Add(assigned);
                }

                Collect(assign.Target, pages);
                Collect(assign.Value, pages);
                return;
            case SemanticStatement.Expression expression:
                Collect(expression.Value, pages);
                return;
            case SemanticStatement.Return { Value: { } value }:
                Collect(value, pages);
                return;
            case SemanticStatement.Throw thrown:
                Collect(thrown.Value, pages);
                return;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    Collect(argument, pages);
                }

                return;
        }
    }

    private static void Collect(SemanticExpression expression, ISet<ulong> pages)
    {
        // 只收「当作 load 页基址」或「赋给局部」的常量。比较立即数、
        // IEEE 比特型、调用实参不是 adrp 页，拉进来会让 page+off 误歧义。
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load
            && TryPageConstant(load.Arguments[0], out var page))
        {
            pages.Add(page);
        }

        switch (expression)
        {
            case SemanticExpression.Binary binary:
                Collect(binary.Left, pages);
                Collect(binary.Right, pages);
                return;
            case SemanticExpression.Unary unary:
                Collect(unary.Operand, pages);
                return;
            case SemanticExpression.Call call:
                if (call.Receiver is { } receiver)
                {
                    Collect(receiver, pages);
                }

                foreach (var argument in call.Arguments)
                {
                    Collect(argument, pages);
                }

                return;
            case SemanticExpression.Field { Receiver: { } fieldReceiver }:
                Collect(fieldReceiver, pages);
                return;
            case SemanticExpression.ArrayElement element:
                Collect(element.Array, pages);
                Collect(element.Index, pages);
                if (element.Second is { } trailing)
                {
                    Collect(trailing, pages);
                }

                return;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    Collect(argument, pages);
                }

                return;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    Collect(argument, pages);
                }

                return;
        }
    }

    internal static bool IsUnboundPageBase(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> reaching)
    {
        var current = SemanticDefinitions.Deref(expression, reaching);
        return current switch
        {
            SemanticExpression.Unknown => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" } => true,
            SemanticExpression.Local { Type: TypeConstraint.Unknown or TypeConstraint.Conflict } =>
                true,
            _ => false
        };
    }

    private static bool TryPageConstant(SemanticExpression expression, out ulong page)
    {
        page = 0;
        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        switch (raw)
        {
            case ulong unsigned when unsigned >= MinimumPage:
                page = unsigned;
                return true;
            case long signed when signed >= (long)MinimumPage:
                page = (ulong)signed;
                return true;
            case uint unsigned when unsigned >= MinimumPage:
                page = unsigned;
                return true;
            case int signed when signed >= (int)MinimumPage:
                page = (uint)signed;
                return true;
            default:
                return false;
        }
    }

    private static bool SameUsage(MetadataUsageBinding left, MetadataUsageBinding right) =>
        left.Kind == right.Kind
        && left.DisplayName == right.DisplayName
        && Equals(left.Type, right.Type)
        && Equals(left.Method, right.Method)
        && Equals(left.Field, right.Field)
        && Equals(left.Constant, right.Constant);

    private static void CollectTypeInfos(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression?> unique,
        IReadOnlySet<int> lambdaWritten)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            } assign)
        {
            return;
        }

        // lambda 体里还有这里看不见的写（任何一次调用都可能经委托改写它）：给它赋值、拿它赋值的这次定义都不是唯一的值。
        if (SemanticExpressionWalk.All(assign).Any(node => node is SemanticExpression.Local read && lambdaWritten.Contains(read.Id)))
        {
            unique[local.Id] = null;
            return;
        }

        if (IsBoundSeed(assign.Value))
        {
            NoteBound(unique, local.Id, assign.Value);
            return;
        }

        // 多出来的 1 参 ldr 不改对象：兄弟臂里的 TypeInfo / 字段顺着传。
        if (assign.Value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [SemanticExpression.Local source]
            }
            && unique.TryGetValue(source.Id, out var inner)
            && inner is not null)
        {
            NoteBound(unique, local.Id, inner);
        }
    }

    private static void SeedBound(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression?> unique,
        Dictionary<int, SemanticExpression> reaching,
        long? staticFields,
        IInstanceFieldLookup lookup,
        IReadOnlySet<ulong> pages)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                SeedBound(assign.Target, unique, reaching, staticFields, lookup, pages);
                SeedBound(assign.Value, unique, reaching, staticFields, lookup, pages);
                return;
            case SemanticStatement.Expression expression:
                SeedBound(expression.Value, unique, reaching, staticFields, lookup, pages);
                return;
            case SemanticStatement.Return { Value: { } value }:
                SeedBound(value, unique, reaching, staticFields, lookup, pages);
                return;
            case SemanticStatement.Throw thrown:
                SeedBound(thrown.Value, unique, reaching, staticFields, lookup, pages);
                return;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    SeedBound(argument, unique, reaching, staticFields, lookup, pages);
                }

                return;
        }
    }

    private static void SeedBound(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression?> unique,
        Dictionary<int, SemanticExpression> reaching,
        long? staticFields,
        IInstanceFieldLookup lookup,
        IReadOnlySet<ulong> pages)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound"
            } load
            && load.Arguments.Length >= 1
            && load.Arguments[0] is SemanticExpression.Local local
            && IsUnboundPageBase(local, reaching)
            && unique.TryGetValue(local.Id, out var bound)
            && bound is not null
            && BoundSeedApplies(bound, load, staticFields, lookup, pages))
        {
            reaching[local.Id] = bound;
        }

        switch (expression)
        {
            case SemanticExpression.Binary binary:
                SeedBound(binary.Left, unique, reaching, staticFields, lookup, pages);
                SeedBound(binary.Right, unique, reaching, staticFields, lookup, pages);
                return;
            case SemanticExpression.Unary unary:
                SeedBound(unary.Operand, unique, reaching, staticFields, lookup, pages);
                return;
            case SemanticExpression.Call call:
                if (call.Receiver is { } receiver)
                {
                    SeedBound(receiver, unique, reaching, staticFields, lookup, pages);
                }

                foreach (var argument in call.Arguments)
                {
                    SeedBound(argument, unique, reaching, staticFields, lookup, pages);
                }

                return;
            case SemanticExpression.Field { Receiver: { } fieldReceiver }:
                SeedBound(fieldReceiver, unique, reaching, staticFields, lookup, pages);
                return;
            case SemanticExpression.ArrayElement element:
                SeedBound(element.Array, unique, reaching, staticFields, lookup, pages);
                SeedBound(element.Index, unique, reaching, staticFields, lookup, pages);
                if (element.Second is { } trailing)
                {
                    SeedBound(trailing, unique, reaching, staticFields, lookup, pages);
                }

                return;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    SeedBound(argument, unique, reaching, staticFields, lookup, pages);
                }

                return;
        }
    }

    private static bool BoundSeedApplies(
        SemanticExpression bound,
        SemanticExpression.RuntimeIntrinsic load,
        long? staticFields,
        IInstanceFieldLookup lookup,
        IReadOnlySet<ulong> pages)
    {
        if (IsTypeInfo(bound))
        {
            return TypeInfoSeedApplies(load, staticFields);
        }

        return bound is SemanticExpression.Field
            && FieldSeedApplies(load, lookup, pages);
    }

    private static bool TypeInfoSeedApplies(
        SemanticExpression.RuntimeIntrinsic load,
        long? staticFields)
    {
        if (load.Arguments.Length == 1)
        {
            return true;
        }

        return load.Arguments.Length >= 2
            && staticFields is { } displacement
            && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
            && offset == displacement;
    }

    private static bool FieldSeedApplies(
        SemanticExpression.RuntimeIntrinsic load,
        IInstanceFieldLookup lookup,
        IReadOnlySet<ulong> pages)
    {
        if (load.Arguments.Length == 1)
        {
            return true;
        }

        return load.Arguments.Length >= 2
            && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
            && offset >= 0
            && (lookup is not IUsageAddressLookup usages
                || !TryUniquePage(usages, pages, offset, out _));
    }

    private static void NoteBound(
        Dictionary<int, SemanticExpression?> unique,
        int localId,
        SemanticExpression bound)
    {
        if (!unique.TryGetValue(localId, out var existing))
        {
            unique[localId] = bound;
            return;
        }

        if (existing is null || !SameBound(existing, bound))
        {
            unique[localId] = null;
        }
    }

    internal static bool IsBoundSeed(SemanticExpression expression) =>
        IsTypeInfo(expression) || expression is SemanticExpression.Field;

    internal static bool IsTypeInfo(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: { } name }
        && (name.StartsWith("metadata.type:", StringComparison.Ordinal)
            || name.StartsWith("typeof:", StringComparison.Ordinal));

    private static bool SameBound(SemanticExpression left, SemanticExpression right)
    {
        if (IsTypeInfo(left) && IsTypeInfo(right))
        {
            return left is SemanticExpression.RuntimeIntrinsic leftType
                && right is SemanticExpression.RuntimeIntrinsic rightType
                && leftType.Name == rightType.Name;
        }

        return left is SemanticExpression.Field leftField
            && right is SemanticExpression.Field rightField
            && leftField.Key == rightField.Key
            && leftField.IsStatic == rightField.IsStatic;
    }
}
