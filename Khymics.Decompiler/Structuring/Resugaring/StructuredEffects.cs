using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化前后有副作用的语句是否还在：写了哪个字段、写数组元素、哪种 store、throw、调了哪个方法——按「种类 → 次数」记多重集签名。
/// 一种非纯副作用整份消失就说明有一段可达副作用代码被误删；严格模式下仅对真正的语法糖调用（声明类型核实过的 Monitor / PrivateImplementationDetails，
/// 以及真正产生 foreach/using/finally 语法糖的趟里的枚举/释放调用）放行，绝不把任意用户同名 <c>MoveNext</c>/<c>Dispose</c> 当语法糖放掉。
/// </summary>
internal static class StructuredEffects
{
    internal static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_EFFECTS") == "1";

    private static readonly HashSet<string> EnumeratorOrDisposableCalls =
        ["GetEnumerator", "MoveNext", "get_Current", "Dispose"];

    private static readonly HashSet<string> MonitorCalls =
        ["Enter", "Exit", "ReliableEnter"];

    public static HashSet<string> Of(StructuredStatement statement, bool allowSugar = true) =>
        [.. CountsOf(statement, allowSugar).Keys];

    public static HashSet<string> Of(SemanticMethod method, bool allowSugar = true) =>
        [.. CountsOf(method, allowSugar).Keys];

    /// <summary>按签名统计每个副作用出现的次数（多重集），可识别重复求值与部分删除。</summary>
    public static Dictionary<string, int> CountsOf(StructuredStatement statement, bool allowSugar = true)
    {
        var effects = new Dictionary<string, int>(StringComparer.Ordinal);
        Collect(statement, effects, allowSugar);
        return effects;
    }

    public static Dictionary<string, int> CountsOf(SemanticMethod method, bool allowSugar = true)
    {
        var effects = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            Add(statement, effects, allowSugar);
        }

        return effects;
    }

    /// <summary><paramref name="before"/> 里有、<paramref name="after"/> 里一份都没有的签名。</summary>
    public static List<string> Lost(HashSet<string> before, HashSet<string> after) =>
        [.. before.Where(effect => !after.Contains(effect)).Order(StringComparer.Ordinal)];

    /// <summary><paramref name="before"/> 里次数大于 0、<paramref name="after"/> 里归零的签名。</summary>
    public static List<string> Lost(Dictionary<string, int> before, Dictionary<string, int> after) =>
        [.. before.Where(pair => pair.Value > 0 && after.GetValueOrDefault(pair.Key) == 0).Select(pair => pair.Key).Order(StringComparer.Ordinal)];

    /// <summary><paramref name="after"/> 中出现次数严格多于 <paramref name="before"/> 的副作用签名。</summary>
    public static List<(string Effect, int Before, int After)> Duplicated(Dictionary<string, int> before, Dictionary<string, int> after) =>
        [.. after
            .Where(pair => before.TryGetValue(pair.Key, out var prev) && prev > 0 && pair.Value > prev)
            .OrderBy(pair => pair.Key, StringComparer.Ordinal)
            .Select(pair => (pair.Key, before[pair.Key], pair.Value))];

    private static void Increment(Dictionary<string, int> effects, string key) =>
        effects[key] = effects.GetValueOrDefault(key) + 1;

    private static void Collect(StructuredStatement statement, Dictionary<string, int> effects, bool allowSugar)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                Add(semantic.Statement, effects, allowSugar);
                break;
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    Collect(item, effects, allowSugar);
                }

                break;
            case StructuredStatement.If conditional:
                Calls(conditional.Condition, effects, allowSugar);
                Collect(conditional.Then, effects, allowSugar);
                if (conditional.Else is { } otherwise)
                {
                    Collect(otherwise, effects, allowSugar);
                }

                break;
            case StructuredStatement.While loop:
                Calls(loop.Condition, effects, allowSugar);
                Collect(loop.Body, effects, allowSugar);
                break;
            case StructuredStatement.DoWhile loop:
                Collect(loop.Body, effects, allowSugar);
                Calls(loop.Condition, effects, allowSugar);
                break;
            case StructuredStatement.For loop:
                Add(loop.Initializer, effects, allowSugar);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extraInit in loop.ExtraInitializers)
                    {
                        Add(extraInit, effects, allowSugar);
                    }
                }

                Calls(loop.Condition, effects, allowSugar);
                Add(loop.Iterator, effects, allowSugar);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extraIter in loop.ExtraIterators)
                    {
                        Add(extraIter, effects, allowSugar);
                    }
                }

                Collect(loop.Body, effects, allowSugar);
                break;
            case StructuredStatement.ForEach loop:
                Calls(loop.Collection, effects, allowSugar);
                Collect(loop.Body, effects, allowSugar);
                break;
            case StructuredStatement.Using scope:
                Calls(scope.Initializer, effects, allowSugar);
                Collect(scope.Body, effects, allowSugar);
                break;
            case StructuredStatement.GotoCase { CaseValue: { } caseValue }:
                Calls(caseValue, effects, allowSugar);
                break;
            case StructuredStatement.Switch selection:
                Calls(selection.Selector, effects, allowSugar);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        Calls(match, effects, allowSugar);
                    }

                    Collect(item.Body, effects, allowSugar);
                }

                Collect(selection.Default, effects, allowSugar);
                break;
            case StructuredStatement.Try guarded:
                Collect(guarded.Body, effects, allowSugar);
                foreach (var clause in guarded.AllCatches())
                {
                    if (clause.Filter is { } filter)
                    {
                        Calls(filter, effects, allowSugar);
                    }

                    Collect(clause.Body, effects, allowSugar);
                }

                if (guarded.EffectiveFinally is { } finallyBlock)
                {
                    Collect(finallyBlock, effects, allowSugar);
                }

                break;
        }
    }

    private static void Add(SemanticStatement statement, Dictionary<string, int> effects, bool allowSugar)
    {
        switch (statement)
        {
            case SemanticStatement.Assign { Target: SemanticExpression.Field field }:
                Increment(effects, $"W:{field.Key.DeclaringType.Name}.{field.Key.Name}");
                break;
            case SemanticStatement.Assign { Target: SemanticExpression.ArrayElement, Value: var value }:
                Increment(effects, "A");
                if (Semantics.SemanticConstants.TryInt64(value, out var arrayConst))
                {
                    Increment(effects, $"A={arrayConst}");
                }

                break;
            case SemanticStatement.Assign { Target: SemanticExpression.Dereference or SemanticExpression.Unary { Operator: "*" or "deref" }, Value: var value }:
                Increment(effects, "D");
                if (Semantics.SemanticConstants.TryInt64(value, out var derefConst))
                {
                    Increment(effects, $"D={derefConst}");
                }

                break;
            case SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef }, Value: var value }
                when value.Type is not TypeConstraint.ManagedByRef && value is not SemanticExpression.AddressOf:
                Increment(effects, "D");
                if (Semantics.SemanticConstants.TryInt64(value, out var byRefConst))
                {
                    Increment(effects, $"D={byRefConst}");
                }

                break;
            case SemanticStatement.StoreIntrinsic store:
                Increment(effects, "S:" + store.Name);
                break;
            case SemanticStatement.MemoryFence:
                Increment(effects, "FENCE");
                break;
            case SemanticStatement.Throw:
                Increment(effects, "T");
                break;
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            Calls(root, effects, allowSugar);
        }
    }

    private static void Calls(SemanticExpression? expression, Dictionary<string, int> effects, bool allowSugar)
    {
        foreach (var node in SemanticExpressionWalk.Evaluated(expression))
        {
            switch (node)
            {
                case SemanticExpression.Call call:
                {
                    if (Semantics.KnownPureCalls.IsPure(call))
                    {
                        break;
                    }

                    var name = call.Method?.Name ?? call.DisplayName;
                    if (!IsSugarCall(call, name, allowSugar))
                    {
                        var owner = call.Method?.DeclaringType.Name;
                        Increment(effects, string.IsNullOrEmpty(owner) ? "C:" + name : $"C:{owner}.{name}");
                    }

                    break;
                }
                case SemanticExpression.NewObject created when !Semantics.KnownPureCalls.IsPure(created):
                    Increment(effects, "NEW:" + created.ObjectType.Name);
                    break;
                case SemanticExpression.NewArray { Elements.IsDefaultOrEmpty: false } array:
                    Increment(effects, "A");
                    foreach (var element in array.Elements)
                    {
                        if (Semantics.SemanticConstants.TryInt64(element, out var elementConst))
                        {
                            Increment(effects, $"A={elementConst}");
                        }
                    }

                    break;
                case SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" }:
                    Increment(effects, "MUT");
                    break;
            }
        }
    }

    private static bool IsSugarCall(SemanticExpression.Call call, string name, bool allowSugar)
    {
        if (!allowSugar)
        {
            return false;
        }

        if (MonitorCalls.Contains(name))
        {
            return call.Method is { DeclaringType: { Namespace: "System.Threading", Name: "Monitor" } };
        }

        if (name == "ComputeStringHash")
        {
            return call.Method is { DeclaringType.Name: var decl }
                && decl.Contains("PrivateImplementationDetails", StringComparison.Ordinal);
        }

        if (EnumeratorOrDisposableCalls.Contains(name))
        {
            if (call.Receiver is null || !call.Arguments.IsDefaultOrEmpty)
            {
                return false;
            }

            // 严格核实声明类型，防止任意用户方法 MoveNext()/Dispose() 被误豁免。
            if (call.Method is not { DeclaringType: { } declaring })
            {
                return false;
            }

            if (declaring.Name.Contains("Enumerator", StringComparison.Ordinal)
                || declaring.Name is "IDisposable" or "IEnumerator" or "IEnumerator`1" or "IEnumerable" or "IEnumerable`1"
                    or "IAsyncDisposable" or "IAsyncEnumerator`1" or "IAsyncEnumerable`1"
                || declaring.Namespace.StartsWith("System.Collections", StringComparison.Ordinal)
                || declaring.Name.Contains("d__", StringComparison.Ordinal))
            {
                return true;
            }

            return name is "GetEnumerator" or "Dispose"
                && (declaring.Namespace.StartsWith("System", StringComparison.Ordinal)
                    || declaring.Namespace.StartsWith("Unity", StringComparison.Ordinal));
        }

        return false;
    }
}
