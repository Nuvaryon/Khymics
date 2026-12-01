using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 嵌套 lambda 块图结构化期间，体里被写的外层局部（捕获）当内存单元。
/// <para>
/// 捕获的是变量本身：lambda / 局部函数给它写的值由外层在调用之后读，体里往后不一定再读。体内的拷贝合并、web 拆分、
/// 未读赋值删除都只看本体里的读，会把这句写删掉，或换成体内的新变量。Car.UpdateUpgrades 的局部函数
/// <c>w = Instantiate(…); …; newestWheel = w; return w;</c> 曾被并成 <c>newestWheel = Instantiate(…)</c>，
/// 发射时又在体里声明成新变量，外层那个从没被写过。
/// </para>
/// <para>
/// 结构化前把这些局部换成专用声明类型上的静态字段：对各趟来说就是一次堆读写——写不删、不合并、不拆，调用处失效。
/// 结构化完逐个换回原来的局部（编号、名字、类型不变）。只在体里读的捕获照旧是局部。
/// 判据只有编号段（<see cref="SemanticLocalRenumbering.Bucket"/>）：外层方法与外围 lambda 的段里的局部来自外层；
/// 别的嵌套段是更里层的语句并进来的，属于这个体（GeneralBasic.advancedExamples 的 lambda 里循环计数器在另一段）。
/// </para>
/// </summary>
internal static class CapturedLocalCells
{
    private static readonly TypeKey Cell = new("<captured>", string.Empty, "<captured>");

    /// <summary>
    /// 块图里直接赋过值的外层局部换成单元，返回单元名 → 原局部。
    /// 单元连同更里层 lambda 的直线体与块图一起换（同一个变量各层看到的是同一个单元）。
    /// </summary>
    public static SemanticMethod Encode(SemanticMethod graph, IReadOnlySet<int> enclosingBuckets, out IReadOnlyDictionary<string, SemanticExpression.Local> cells)
    {
        ArgumentNullException.ThrowIfNull(graph);
        var written = new Dictionary<int, SemanticExpression.Local>();
        foreach (var statement in graph.Blocks.SelectMany(block => block.Statements))
        {
            CollectWrites(statement, written);
        }

        var foreign = written
            .Where(pair => enclosingBuckets.Contains(SemanticLocalRenumbering.Bucket(pair.Key)))
            .ToDictionary(pair => Name(pair.Key), pair => pair.Value, StringComparer.Ordinal);
        cells = foreign;
        if (foreign.Count == 0)
        {
            return graph;
        }

        var ids = foreign.Values.Select(local => local.Id).ToHashSet();
        return SemanticExpressionMap.Map(graph, expression =>
            expression is SemanticExpression.Local local && ids.Contains(local.Id)
                ? new SemanticExpression.Field(new FieldKey(Cell, Name(local.Id)), null, true, local.Type, local.Evidence)
                : expression);
    }

    /// <summary>结构化体里的单元换回原局部；嵌套 lambda 的直线体、块图、结构化体都进去。</summary>
    public static StructuredStatement.Block Decode(StructuredStatement.Block body, IReadOnlyDictionary<string, SemanticExpression.Local> cells)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(cells);
        if (cells.Count == 0)
        {
            return body;
        }

        SemanticExpression Back(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Field { IsStatic: true, Receiver: null } field
                    when field.Key.DeclaringType == Cell && cells.TryGetValue(field.Key.Name, out var local) => local,
                SemanticExpression.Lambda { StructuredBody: { } structured } lambda =>
                    lambda with { StructuredBody = StructuredExpressionMap.Map(structured, Back) },
                _ => expression
            };
        return StructuredExpressionMap.Map(body, Back);
    }

    private static string Name(int id) => $"<{id}>";

    /// <summary>
    /// 这条语句直接赋值的局部。按引用 / out 实参、sret、取地址、更里层 lambda 体里的写不在此列：拷贝合并与 web 拆分本来就钉住
    /// 这些局部，未读赋值删除只删直接赋值。
    /// </summary>
    private static void CollectWrites(SemanticStatement statement, Dictionary<int, SemanticExpression.Local> written)
    {
        if (statement is SemanticStatement.Assign { Target: var target } && WrittenLocal(target) is { } local)
        {
            written.TryAdd(local.Id, local);
        }
    }

    /// <summary>
    /// 赋值写到的局部：局部本身，或值类型局部的字段（<c>sum.z = …</c> 写的也是 sum 这个变量；引用类型的字段写的是堆上的对象，不算）。
    /// g2 Extensions.GetSum 的 <c>ForEach(v =&gt; sum += v)</c> 拆成三条分量写，以前 sum 不当单元，体里往后没人读 sum.z，
    /// 那条写被当成未读赋值删掉，只剩 x、y 两条（错码）。
    /// </summary>
    private static SemanticExpression.Local? WrittenLocal(SemanticExpression target) => target switch
    {
        SemanticExpression.Local local => local,
        SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver } => WrittenLocal(receiver),
        _ => null
    };
}
