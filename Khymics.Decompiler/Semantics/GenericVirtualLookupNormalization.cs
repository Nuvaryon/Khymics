using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 泛型虚 / 接口调用的前奏（il2cpp <c>GenericVirtualFuncInvoker</c> / <c>GenericInterfaceFuncInvoker</c>）内联之后是
/// <c>mi = GetGenericVirtualMethod(slotMethod, M); mi-&gt;virtualMethodPointer(obj, 实参…, mi)</c>。
/// blr 的目标是从隐藏实参 mi 自己读出来的，这就证明 mi 是一个 MethodInfo*；产生 mi 的那次调用第二个实参是泛型方法 usage M，
/// 它只有这两个实参。ABI 猜实参时按寄存器活跃性会把调用前留下的 x2（接口路径上是刚算的槽号，慢路径上是被破坏的值）也算进来，
/// 这里裁掉，后面各层按「两实参的查找」认。判据只看调用协议，不看名字。
/// </summary>
public static class GenericVirtualLookupNormalization
{
    private const string MetadataMethodPrefix = "metadata.method:";

    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SingleDefinitions(method);
        var everyDefinition = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .ToLookup(assign => ((SemanticExpression.Local)assign.Target).Id, assign => assign.Value);
        var lookups = new HashSet<int>();
        foreach (var call in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.RuntimeIntrinsic>())
        {
            // 隐藏实参可以有几处定义：几条臂各查一次（同一个 M 或不同的 M）再汇合、blr 只剩一次（尾合并）。每一处都得是查找。
            if (call is { Name: "call.indirect", Arguments.Length: >= 2 }
                && IsLoadedFromHidden(call, definitions) is { } hidden
                && everyDefinition[hidden].ToList() is { Count: > 0 } producers
                && producers.All(definition => definition is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [_, var generic, ..] }
                    && IsMethodUsage(generic, definitions))
                && producers.Any(definition => definition is SemanticExpression.RuntimeIntrinsic { Arguments.Length: > 2 }))
            {
                lookups.Add(hidden);
            }
        }

        if (lookups.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements
                .Select(statement => statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments.Length: > 2 } lookup
                } assign && lookups.Contains(target.Id)
                    ? assign with { Value = lookup with { Arguments = lookup.Arguments[..2] } }
                    : statement)
                .ToImmutableArray();
            if (!statements.SequenceEqual(block.Statements))
            {
                rewritten[block.Id] = block with { Statements = statements };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>这次 blr 经 <c>mi = 查找(项, M)</c> 走泛型虚派发时给出 M（usage 本身）。</summary>
    internal static SemanticExpression.RuntimeIntrinsic? LookedUpMethod(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        IsLoadedFromHidden(call, definitions) is { } hidden
        && definitions.TryGetValue(hidden, out var definition)
        && definition is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [var entry, var generic, ..] }
        && !IsMethodUsage(entry, definitions)
        && Through(generic, definitions) is SemanticExpression.RuntimeIntrinsic { Name: var name } usage
        && name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)
            ? usage
            : null;

    /// <summary>blr 目标（最后一个实参）是从隐藏实参（可在浮点实参之前）读出来的时，给出隐藏实参的局部。</summary>
    internal static int? IsLoadedFromHidden(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (call.Arguments.Length < 2
            || Through(call.Arguments[^1], definitions) is not SemanticExpression.RuntimeIntrinsic { Arguments: [var pointer, ..] } load
            || !load.Name.StartsWith("load.", StringComparison.Ordinal)
            || Root(pointer, definitions) is not { } root)
        {
            return null;
        }

        // AAPCS64 下 MethodInfo* 走 GPR，浮点 / HFA 实参排在 GPR 之后、跳转目标之前，
        // 隐藏实参不一定位于 ^2，扫描 [1..^1) 查找与目标基址同根的局部。
        for (var index = call.Arguments.Length - 2; index >= 1; index--)
        {
            if (call.Arguments[index] is SemanticExpression.Local hidden
                && Root(hidden, definitions) == root)
            {
                return root;
            }
        }

        return null;
    }

    private static bool IsMethodUsage(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        Through(expression, definitions) is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && name.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal);

    private static int? Root(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        int? root = null;
        for (var depth = 0; depth < 8 && expression is SemanticExpression.Local local; depth++)
        {
            root = local.Id;
            if (!definitions.TryGetValue(local.Id, out var definition))
            {
                break;
            }

            expression = definition;
        }

        return root;
    }

    private static SemanticExpression Through(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var depth = 0; depth < 8 && expression is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition); depth++)
        {
            expression = definition;
        }

        return expression;
    }

    private static Dictionary<int, SemanticExpression> SingleDefinitions(SemanticMethod method)
    {
        var all = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!all.TryGetValue(target.Id, out var list))
                {
                    all[target.Id] = list = [];
                }

                list.Add(value);
            }
        }

        var definitions = new Dictionary<int, SemanticExpression>();
        foreach (var (id, list) in all)
        {
            if (list.Count == 1)
            {
                definitions[id] = list[0];
            }
        }

        for (var round = 0; round < 3; round++)
        {
            var added = false;
            foreach (var (id, list) in all)
            {
                if (list.Count < 2 || definitions.ContainsKey(id))
                {
                    continue;
                }

                var first = Through(list[0], definitions);
                var agree = true;
                for (var index = 1; index < list.Count; index++)
                {
                    var other = Through(list[index], definitions);
                    if (!SemanticDefinitions.StructurallyEqual(first, other)
                        && !(first is SemanticExpression.RuntimeIntrinsic { Name: var n1 }
                            && other is SemanticExpression.RuntimeIntrinsic { Name: var n2 }
                            && n1 == n2
                            && n1.StartsWith(MetadataMethodPrefix, StringComparison.Ordinal)))
                    {
                        agree = false;
                        break;
                    }
                }

                if (agree)
                {
                    definitions[id] = first;
                    added = true;
                }
            }

            if (!added)
            {
                break;
            }
        }

        return definitions;
    }
}
