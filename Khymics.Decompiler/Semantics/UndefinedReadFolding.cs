using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record UndefinedReadFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 读一颗**当时还没有定义**的值：得到的仍是"未定义"。
///
/// 这一族是这么来的：某个访问的基址（或 lane 聚合）是一颗局部，它的定义在更早的趟里
/// 被当成死赋值消掉了——于是发射器按"从未定义的局部"把这个局部印成 <c>default(T)</c>，
/// 整条访存就变成
/// <c>load.unknown(default(float), 0)</c>、<c>load.compound_part(default(object), 1)</c>、
/// <c>store.unknown(value, default(float), 8)</c> 这种**凭空造出来的访存**：
/// 既不该留在产物里，也白白占着残留计数。
///
/// 判据只看语义 IR 自身（与脚本 / 类型名 / 指令形状 / Unity 版本无关）：
/// <list type="bullet">
/// <item>访问的基址路是 <c>Default</c> / <c>Uninitialized</c> 本身；</item>
/// <item>基址路是局部，而它在该点**没有到达定义**（<see cref="SemanticDefinitions.Reaching"/>
///       原样返回自己）；</item>
/// <item>基址路的到达定义或它经由的拷贝源是 <c>Default</c> / <c>Uninitialized</c>。</item>
/// </list>
/// 收法：整条读落成该读结果类型的 <c>Default</c>（与发射器对未定义局部的约定一致），
/// 于是上层表达式照常参与折叠，而不会把 <c>default(T)</c> 当基址泄进产物。
/// </summary>
public static class UndefinedReadFolding
{
    /// <summary>基址在第 0 路的读类 intrinsic。</summary>
    private static readonly ImmutableHashSet<string> ReadNames =
        ["load.unknown", "load.compound", "load.compound_part", "load.writeback"];

    public static UndefinedReadFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        // 「唯一定义是 Default」只在之后没有别的途径改写它时才说明它没定义：逐字段写、按引用交出、值类型 this 调用（构造器
        // `t..ctor(x)` 经 this 写满这颗值，g1 ItemTableObject 的 InventoryItemData）都在改写它，那样的局部不按定义判。
        var mutated = MutatedInPlace(method);
        var definitions = SemanticDefinitions.CollectSeeingThroughCopies(method)
            .Where(pair => !mutated.Contains(pair.Key))
            .ToDictionary(pair => pair.Key, pair => pair.Value);
        // 「一处赋值都没有」同理：帧上按引用交出去的那一格（`AwaitUnsafeOnCompleted(ref awaiter, …)` 的 awaiter）、访存写进它存储里的
        // （`store.unknown(source, t, 48)`）都没有整颗赋值，可它不是没定义——bd BrickStage.LoadEssentialRes 里读回 awaiter 的 source
        // 被折成 Default，`GetResult` 的那一支就永远走不到了（`IUniTaskSource<GameObject> source = null`）。
        var undefined = NeverAssigned(method);
        undefined.ExceptWith(mutated);
        undefined.ExceptWith(StoredInto(method));
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                statements.Add(Rewrite(block.Statements[index], undefined, definitions, ref folded));
            }

            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors);
        }

        return folded == 0
            ? new UndefinedReadFoldingResult(method, 0)
            : new UndefinedReadFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlySet<int> undefined,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var count = folded;
        SemanticExpression RewriteExpr(SemanticExpression expression) =>
            SemanticExpressionRewrite.Expression(expression, node =>
            {
                if (node is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments.Length: > 0 } read
                    && ReadNames.Contains(name)
                    && IsUndefinedAt(read.Arguments[0], undefined, definitions))
                {
                    count++;
                    return new SemanticExpression.RuntimeIntrinsic("Default", [], read.Type, read.Evidence);
                }

                return node;
            });

        var result = statement switch
        {
            SemanticStatement.Assign assign =>
                RewriteExpr(assign.Value) is var next && ReferenceEquals(next, assign.Value) ? statement : assign with { Value = next },
            SemanticStatement.Expression expression =>
                RewriteExpr(expression.Value) is var next && ReferenceEquals(next, expression.Value) ? statement : expression with { Value = next },
            SemanticStatement.Return { Value: { } returned } ret =>
                RewriteExpr(returned) is var next && ReferenceEquals(next, returned) ? statement : ret with { Value = next },
            SemanticStatement.Throw { Value: { } thrown } throwing =>
                RewriteExpr(thrown) is var next && ReferenceEquals(next, thrown) ? statement : throwing with { Value = next },
            SemanticStatement.StoreIntrinsic store =>
                store with { Arguments = [.. store.Arguments.Select(RewriteExpr)] },
            _ => statement
        };
        folded = count;
        return result;
    }

    /// <summary>
    /// 这颗值在该点是不是"未定义"。三道判据都**保守**（宁可说"有定义"）：
    /// <list type="bullet">
    /// <item>它本身就是 <c>Default</c> / <c>Uninitialized</c>；</item>
    /// <item>它是局部，而全方法里**一处赋值都没有**——定义被前面的趟当死赋值消掉了；</item>
    /// <item>它是局部，且它的**唯一**定义（沿拷贝链）是 <c>Default</c> / <c>Uninitialized</c>。</item>
    /// </list>
    /// 刻意不用"该点没有到达定义"这条更激进的判据：多赋值 / φ 汇合的局部也会让
    /// <see cref="SemanticDefinitions.Reaching"/> 原样返回自己，那是"算不出唯一来源"，
    /// 不是"没定义"——按它收会把帧基址上那些**真的**访存一起折成 Default（实测
    /// `Car::OnTriggerEnter` 的 4 条诚实残留会整片消失）。
    /// </summary>
    private static bool IsUndefinedAt(
        SemanticExpression expression,
        IReadOnlySet<int> undefined,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var depth = 0; depth < 6; depth++)
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" })
            {
                return true;
            }

            if (expression is not SemanticExpression.Local local)
            {
                return false;
            }

            if (undefined.Contains(local.Id))
            {
                return true;
            }

            if (!definitions.TryGetValue(local.Id, out var definition)
                || ReferenceEquals(definition, expression))
            {
                return false;
            }

            expression = definition;
        }

        return false;
    }

    /// <summary>
    /// 全方法里一处定义都没有的局部号。**定义**包括：
    /// <list type="bullet">
    /// <item>整颗赋值：<c>local = …</c>；</item>
    /// <item>字段写：<c>local.x = …</c>、<c>local.meshFilter = …</c>——游标 / 值类型局部
    ///       经常**只**按字段写（实测 `TubeGenerator` 的 `vector2_5`：
    ///       `vector2_5.x = …; vector2_5.y = …;` 之后被当基址用）。只看整颗赋值会把
    ///       这类局部误判成"从未定义"，把它们身上**真实**的访存折成 Default（已实测否掉）。</item>
    /// </list>
    /// </summary>
    /// <summary>不经整颗赋值就被改写的局部：逐字段写的根、按引用实参、值类型实例调用的接收者（this 是它的地址）。</summary>
    private static HashSet<int> MutatedInPlace(SemanticMethod method)
    {
        var mutated = SemanticDefinitions.ByRefArguments(method);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } assign)
            {
                var root = assign.Target;
                while (root is SemanticExpression.Field { Receiver: { } receiver })
                {
                    root = receiver;
                }

                if (root is SemanticExpression.Local written)
                {
                    mutated.Add(written.Id);
                }
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Call { Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } receiver })
                {
                    mutated.Add(receiver.Id);
                }
            }
        }

        return mutated;
    }

    /// <summary>访存写的地址路上直接出现的局部：写进的是它的存储（值那一路不算）。</summary>
    private static HashSet<int> StoredInto(SemanticMethod method)
    {
        var stored = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.StoreIntrinsic { Arguments: [_, .. var address] })
            {
                continue;
            }

            foreach (var operand in address)
            {
                if (operand is SemanticExpression.Local local)
                {
                    stored.Add(local.Id);
                }
            }
        }

        return stored;
    }

    private static HashSet<int> NeverAssigned(SemanticMethod method)
    {
        var assigned = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign assign)
            {
                continue;
            }

            foreach (var expression in SemanticExpressionWalk.All(assign.Target))
            {
                if (expression is SemanticExpression.Local target)
                {
                    assigned.Add(target.Id);
                }
            }
        }

        var undefined = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.Local local && !assigned.Contains(local.Id))
                    {
                        undefined.Add(local.Id);
                    }
                }
            }
        }

        return undefined;
    }
}
