using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record LambdaCacheCellFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 无状态 lambda 的缓存单元按字段不变式整体替换，不匹配块的排布。
///
/// C# 编译器把 <c>list.Find(a =&gt; a.Kind == K)</c> 写成「读 <c>&lt;&gt;c.&lt;&gt;9__M_N</c>，空则新建并回写」。
/// 这个静态字段只有一种用途：记忆化同一个无状态 lambda。所以只要本方法里对它的所有存储写的都是
/// 同一个封闭的委托创建 E，字段的值恒等价于「null 或 E」，源码的原意就是「恒为 E」
/// （每次执行新建一个 lambda，语义等价，差别只在委托引用同一性与分配）。于是：
/// <list type="bullet">
/// <item>读字段 → E；对字段的存储是死代码；</item>
/// <item>对读出值的判空（局部沿定义流可证非空）折成常量，条件分支折成直落，不可达块清除；</item>
/// <item>折完若 E 还在多处被读，绑定到一个局部，免得 lambda 体重复。</item>
/// </list>
/// 这与 clang 怎么排布块、是否重算、是否尾合并（几个缓存共用一个汇合尾）无关：判据只看字段，不看菱形。
///
/// 保守条件：缓存字段必须在无状态容器（<c>&lt;&gt;c</c> 一族，不可言说名）里；E 必须封闭（不读局部 / 形参，
/// 即不捕获）；多处存储必须是同一个 E；被折分支留下的「仅未命中可达」的块里只能有簿记语句
/// （E 的构造、缓存回写、写屏障、纯拷贝），带副作用的整支不折；折掉的块里定义、折后仍被读的局部必须仍被每条路径定义。
/// </summary>
public static class LambdaCacheCellFolding
{
    /// <param name="includeInstanceCells">
    /// 显示类实例上的缓存单元（<c>d.&lt;&gt;9__N</c>）。它缓存的是绑定到那个实例的委托，E 里带着实例局部，
    /// 只有委托创建还是 <c>new D(d, b__N)</c> 的时候才封闭——所以只在 lambda 折叠之前开这个开关。
    /// </param>
    public static LambdaCacheCellFoldingResult Apply(SemanticMethod method, bool includeInstanceCells = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var cells = CollectCells(method, includeInstanceCells);
        if (cells.Count == 0)
        {
            return new LambdaCacheCellFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var values = new Dictionary<CellKey, SemanticExpression>();
        foreach (var (key, cell) in cells)
        {
            if (cell.HiddenOccurrences > 0 || cell.Stores == 0 || cell.HasUnresolvedStore)
            {
                Trace($"{method.Method.Name}: {key.Name} 不折：隐藏出现 {cell.HiddenOccurrences}，存储 {cell.Stores}，未解析存储 {cell.HasUnresolvedStore}");
                continue;
            }

            if (TryStoredValue(method, key, definitions, includeInstanceCells, out var value))
            {
                values[key] = value;
            }
            else
            {
                Trace($"{method.Method.Name}: {key.Name} 不折：存储值不是同一个封闭委托创建");
            }
        }

        if (values.Count == 0)
        {
            return new LambdaCacheCellFoldingResult(method, 0);
        }

        // 每个单元换成一个局部 C_k（值恒为 E_k）：先让后面的流分析与安全检查按局部工作，
        // 最后再决定把 E_k 内联进唯一的读点，还是绑定到 C_k 上。
        var nextId = NextLocalId(method);
        var cellLocals = new Dictionary<CellKey, SemanticExpression.Local>();
        foreach (var (key, value) in values)
        {
            cellLocals[key] = new SemanticExpression.Local(
                nextId++,
                CompilerGeneratedNames.UserCaptureName(key.Name),
                value.Type,
                value.Evidence);
        }

        var replaced = ReplaceReads(method, cellLocals);
        var byLocal = cellLocals.ToDictionary(pair => pair.Value.Id, pair => values[pair.Key]);
        var folded = FoldNullTests(replaced, byLocal);
        folded = RemoveDeadCopies(folded, byLocal);
        folded = Materialize(folded, cellLocals.Select(pair => (pair.Value, values[pair.Key])).ToList());
        return new LambdaCacheCellFoldingResult(folded, values.Count);
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var next = 0;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local { Id: < SemanticLocalRenumbering.NestedBase } local)
                {
                    next = Math.Max(next, local.Id + 1);
                }
            }
        }

        return next;
    }

    private static readonly bool s_trace =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_CLOSURE") == "1";

    private static void Trace(string message)
    {
        if (s_trace)
        {
            Console.Error.WriteLine("[cache-cell] " + message);
        }
    }

    /// <summary>
    /// 单元身份：容器类型名 + 字段名。同一字段经不同解析路径出现时，TypeKey 的命名空间位写法不同
    /// （有的带外层类型全名，有的为空），token 也可能一有一无，所以不用 <see cref="FieldKey"/> 整体比。
    /// 字段名里带「方法序号_lambda 序号」，一个方法里不会有两个同名单元。
    /// </summary>
    private readonly record struct CellKey(string Type, string Name, int Receiver);

    /// <summary><see cref="CellKey.Receiver"/>：静态单元是 -1，显示类自己方法里的 <c>this</c> 是 -2，其余是显示类局部的编号。</summary>
    private const int ThisReceiver = -2;

    private sealed class Cell
    {
        public int Stores;
        public int HiddenOccurrences;
        public bool HasUnresolvedStore;
        public readonly List<SemanticExpression> StoredValues = [];
    }

    private static bool IsCell(SemanticExpression expression, out CellKey key, bool includeInstanceCells = true)
    {
        key = default;
        if (expression is SemanticExpression.Field { Key: var field } candidate
            && LambdaContainerNames.IsCacheCellField(field.Name))
        {
            if (candidate is { IsStatic: true, Receiver: null }
                && LambdaContainerNames.IsContainerType(field.DeclaringType.Name))
            {
                key = new CellKey(field.DeclaringType.Name ?? "", field.Name, -1);
                return true;
            }

            // 显示类实例上的缓存：接收者是那个实例的局部，或显示类自己方法里的 this。
            if (includeInstanceCells
                && candidate is { IsStatic: false, Receiver: SemanticExpression.Local or SemanticExpression.Parameter { Index: -1 } }
                && DisplayClassLambdaFolding.IsDisplayClassName(field.DeclaringType.Name)
                && !LambdaContainerNames.IsContainerType(field.DeclaringType.Name))
            {
                key = new CellKey(
                    field.DeclaringType.Name ?? "",
                    field.Name,
                    candidate.Receiver is SemanticExpression.Local receiver ? receiver.Id : ThisReceiver);
                return true;
            }
        }

        return false;
    }

    private static Dictionary<CellKey, Cell> CollectCells(SemanticMethod method, bool includeInstanceCells)
    {
        var cells = new Dictionary<CellKey, Cell>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: var target, Value: var value }
                && IsCell(target, out var stored, includeInstanceCells))
            {
                var cell = Get(cells, stored);
                cell.Stores++;
                cell.StoredValues.Add(value);
            }

            // 嵌在 lambda 体里的出现我们不改写（那是另一个方法的簿记），整个单元放弃。
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                foreach (var child in SemanticExpressionWalk.Children(root))
                {
                    CountHidden(child, cells, insideLambda: child is SemanticExpression.Lambda);
                }

                if (IsCell(root, out var direct, includeInstanceCells))
                {
                    Get(cells, direct);
                }
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (IsCell(expression, out var key, includeInstanceCells))
                {
                    Get(cells, key);
                }
            }
        }

        return cells;
    }

    private static void CountHidden(SemanticExpression expression, Dictionary<CellKey, Cell> cells, bool insideLambda)
    {
        if (insideLambda)
        {
            foreach (var inner in SemanticExpressionWalk.All(expression))
            {
                if (IsCell(inner, out var key, includeInstanceCells: true))
                {
                    Get(cells, key).HiddenOccurrences++;
                }
            }

            return;
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            CountHidden(child, cells, child is SemanticExpression.Lambda);
        }
    }

    private static Cell Get(Dictionary<CellKey, Cell> cells, CellKey key)
    {
        if (!cells.TryGetValue(key, out var cell))
        {
            cell = new Cell();
            cells[key] = cell;
        }

        return cell;
    }

    /// <summary>所有对该单元的存储写的都是同一个封闭委托创建时，返回它。</summary>
    private static bool TryStoredValue(
        SemanticMethod method,
        CellKey key,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool includeInstanceCells,
        out SemanticExpression value)
    {
        value = null!;
        SemanticExpression? agreed = null;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: var target, Value: var written }
                || !IsCell(target, out var stored, includeInstanceCells)
                || stored != key)
            {
                continue;
            }

            if (!TryClose(written, definitions, key.Receiver, out var closed))
            {
                return false;
            }

            if (agreed is null)
            {
                agreed = closed;
            }
            else if (!SameCreation(agreed, closed))
            {
                return false;
            }
        }

        if (agreed is null)
        {
            return false;
        }

        value = agreed;
        return true;
    }

    /// <summary>
    /// 沿单赋值定义把存储值展开成封闭表达式：委托创建（lambda / new D(…)），实参只含常量、静态字段读、
    /// 元数据 usage。读到局部 / 形参（捕获外层状态）就不封闭。
    /// </summary>
    private static bool TryClose(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int receiver,
        out SemanticExpression closed)
    {
        closed = expression;
        var current = expression;
        for (var depth = 0; depth < 8 && current is SemanticExpression.Local local; depth++)
        {
            if (!definitions.TryGetValue(local.Id, out var definition))
            {
                return false;
            }

            current = definition;
        }

        switch (current)
        {
            case SemanticExpression.Lambda lambda:
                // 静态单元：lambda 必须无状态。实例单元：lambda 只能读单元所在的那个实例（及其字段）——缓存里的委托
                // 就是绑在这个实例上的同一个 E，每次新建一份读的是同样的变量，只差委托引用同一性。
                if (receiver == -1 ? !IsStateless(lambda) : !IsBoundTo(lambda, receiver))
                {
                    return false;
                }

                closed = lambda;
                return true;
            case SemanticExpression.NewObject creation:
            {
                var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(creation.Arguments.Length);
                foreach (var argument in creation.Arguments)
                {
                    if (!TryCloseOperand(argument, definitions, receiver, out var operand))
                    {
                        return false;
                    }

                    arguments.Add(operand);
                }

                closed = creation with { Arguments = arguments.MoveToImmutable() };
                return true;
            }
            default:
                return false;
        }
    }

    private static bool TryCloseOperand(
        SemanticExpression operand,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int receiver,
        out SemanticExpression closed)
    {
        closed = operand;
        // 实例单元：委托绑定的就是单元所在的那个显示类实例，保留这个局部本身。
        if (receiver >= 0 && operand is SemanticExpression.Local { } bound && bound.Id == receiver
            || receiver == ThisReceiver && operand is SemanticExpression.Parameter { Index: -1 })
        {
            return true;
        }

        // 委托目标是与接收者局部同一次定义的字段读（`d = this.<>4__this; … new D(this.<>4__this, b__N)`，寄存器分配把
        // 同一个实例读了两遍）。编译器生成的状态机 / 显示类字段（`<>` 开头）在用户代码里不会被改写，两次读是同一个实例。
        if (receiver >= 0
            && definitions.TryGetValue(receiver, out var receiverValue)
            && receiverValue is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: SemanticExpression.Parameter { Index: -1 },
                Key.Name: { } hoisted
            }
            && hoisted.StartsWith("<>", StringComparison.Ordinal)
            && SemanticDefinitions.StructurallyEqual(operand, receiverValue))
        {
            // 保留字段读本身：未命中侧那次 `new D(this.<>4__this, b__N)` 按同样的写法比等价。
            return true;
        }

        var current = operand;
        for (var depth = 0; depth < 8 && current is SemanticExpression.Local local; depth++)
        {
            if (!definitions.TryGetValue(local.Id, out var definition))
            {
                return false;
            }

            current = definition;
        }

        switch (current)
        {
            case SemanticExpression.Constant:
            case SemanticExpression.Field { IsStatic: true, Receiver: null }:
            case SemanticExpression.RuntimeIntrinsic { Arguments.Length: 0 }:
                closed = current;
                return true;
            case SemanticExpression.RuntimeIntrinsic intrinsic
                when intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal):
                var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(intrinsic.Arguments.Length);
                foreach (var argument in intrinsic.Arguments)
                {
                    if (!TryCloseOperand(argument, definitions, receiver, out var inner))
                    {
                        return false;
                    }

                    arguments.Add(inner);
                }

                closed = intrinsic with { Arguments = arguments.MoveToImmutable() };
                return true;
            default:
                return false;
        }
    }

    /// <summary>lambda 不读外层局部 / 形参（体里的局部与形参都是它自己的）。</summary>
    private static bool IsStateless(SemanticExpression.Lambda lambda)
    {
        var own = lambda.Parameters.Select(parameter => parameter.Index).ToHashSet();
        var ownBucket = lambda.Graph is { } graph ? SemanticLocalRenumbering.OwnBucket(graph) : -1;
        foreach (var statement in lambda.BodyStatements)
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.Local local
                        when SemanticLocalRenumbering.Bucket(local.Id) == 0
                            || ownBucket >= 0 && SemanticLocalRenumbering.Bucket(local.Id) != ownBucket:
                        return false;
                    case SemanticExpression.Parameter { Index: >= 0 } parameter when !own.Contains(parameter.Index):
                        return false;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// lambda 体读到的外层东西只有缓存单元所在的实例：<paramref name="receiver"/> 那个局部，或单元在 this 上时外层 this。
    /// 别的外层局部 / 形参（循环里会变的值、调用方传来的参数）都不行。
    /// </summary>
    private static bool IsBoundTo(SemanticExpression.Lambda lambda, int receiver)
    {
        var own = lambda.Parameters.Select(parameter => parameter.Index).ToHashSet();
        var ownBucket = lambda.Graph is { } graph ? SemanticLocalRenumbering.OwnBucket(graph) : -1;
        foreach (var expression in lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All))
        {
            switch (expression)
            {
                case SemanticExpression.Local local
                    when (SemanticLocalRenumbering.Bucket(local.Id) == 0
                            || ownBucket >= 0 && SemanticLocalRenumbering.Bucket(local.Id) != ownBucket)
                        && local.Id != receiver:
                    return false;
                case SemanticExpression.Parameter { Index: >= 0 } parameter when !own.Contains(parameter.Index):
                    return false;
                case SemanticExpression.Parameter { Index: -1 } when receiver != ThisReceiver:
                    return false;
            }
        }

        return true;
    }

    private static bool SameCreation(SemanticExpression left, SemanticExpression right)
    {
        if (ReferenceEquals(left, right) || left.Equals(right))
        {
            return true;
        }

        return left switch
        {
            SemanticExpression.NewObject a when right is SemanticExpression.NewObject b =>
                a.ObjectType.Equals(b.ObjectType)
                && a.Arguments.Length == b.Arguments.Length
                && a.Arguments.Zip(b.Arguments, SameOperand).All(same => same),
            SemanticExpression.Lambda a when right is SemanticExpression.Lambda b =>
                a.DelegateType.Equals(b.DelegateType)
                && a.Parameters.Length == b.Parameters.Length
                && string.Join("\n", a.BodyStatements.Select(SemanticDump.Statement))
                    == string.Join("\n", b.BodyStatements.Select(SemanticDump.Statement)),
            _ => false
        };
    }

    private static bool SameOperand(SemanticExpression left, SemanticExpression right) =>
        ReferenceEquals(left, right)
        || SemanticDump.Expression(left) == SemanticDump.Expression(right);

    // ---- 改写 -------------------------------------------------------------------------------

    private static SemanticMethod ReplaceReads(
        SemanticMethod method,
        IReadOnlyDictionary<CellKey, SemanticExpression.Local> locals)
    {
        SemanticExpression Replace(SemanticExpression expression) =>
            IsCell(expression, out var key) && locals.TryGetValue(key, out var local)
                ? local
                : expression;

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                // 缓存回写：值恒为 E，这条存储是死的。
                if (statement is SemanticStatement.Assign { Target: var target }
                    && IsCell(target, out var stored)
                    && locals.ContainsKey(stored))
                {
                    changed = true;
                    continue;
                }

                var next = SemanticExpressionMap.Map(statement, Replace);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 读出值判空的条件分支折成直落：局部沿每条路径的定义都是 E（或另一个已证非空的局部）。
    /// 折叠把程序特化到「缓存已有 E」的状态，只有命中 / 未命中两侧都不带缓存以外的效果时才与原程序等价，
    /// 所以三条保守条件：
    /// <list type="number">
    /// <item>命中侧（被保留的边所支配的块）只许直落与对 E 值局部的拷贝；</item>
    /// <item>未命中侧（折后不可达的块）只许簿记：造 E、回写缓存、写屏障、纯拷贝；</item>
    /// <item>未命中侧定义过的局部，折后每个读点的到达定义都必须与它在未命中侧的定义等价（同为 E 或同一纯表达式），且不得未定义。</item>
    /// </list>
    /// 违反任何一条的分支原样保留；缓存读已经换成 E，程序此时等价于「缓存已填充」的那次执行。
    /// </summary>
    private static SemanticMethod FoldNullTests(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> cellLocals)
    {
        var candidates = new Dictionary<int, SemanticStatement.Branch>();
        var flow = NonNullFlow.Compute(method, cellLocals.Keys.ToHashSet());
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || !TryNullTest(branch.Condition, out var tested, out var trueWhenNull)
                || !flow.IsNonNullAtEnd(block, tested))
            {
                continue;
            }

            var target = trueWhenNull ? branch.FalseBlock : branch.TrueBlock;
            candidates[block.Id] = new SemanticStatement.Branch(target, branch.Evidence);
        }

        if (candidates.Count == 0)
        {
            return method;
        }

        var context = new FoldContext(method, cellLocals);
        // 不安全的折叠逐个撤销，直到剩下的全部安全。
        while (candidates.Count > 0)
        {
            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var (id, jump) in candidates)
            {
                var block = blocks[id];
                rewritten[id] = block with { Statements = block.Statements.SetItem(block.Statements.Length - 1, jump) };
            }

            var candidate = SemanticReachability.KeepReachable(method, rewritten);
            var unsafeBranches = context.UnsafeBranches(candidate, candidates, blocks);
            if (unsafeBranches.Count == 0)
            {
                return candidate;
            }

            foreach (var id in unsafeBranches)
            {
                candidates.Remove(id);
            }
        }

        return method;
    }

    internal static bool TryNullTest(SemanticExpression condition, out SemanticExpression tested, out bool trueWhenNull)
    {
        tested = condition;
        trueWhenNull = false;
        switch (condition)
        {
            case SemanticExpression.Binary { Operator: "==" or "!=" } binary:
            {
                var isNull = binary.Operator == "==";
                if (IsNullConstant(binary.Right))
                {
                    tested = binary.Left;
                }
                else if (IsNullConstant(binary.Left))
                {
                    tested = binary.Right;
                }
                else
                {
                    return false;
                }

                trueWhenNull = isNull;
                return true;
            }
            case SemanticExpression.Unary { Operator: "!" } negation
                when TryNullTest(negation.Operand, out tested, out var inner):
                trueWhenNull = !inner;
                return true;
            default:
                return false;
        }
    }

    private static bool IsNullConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var value) && value == 0;

    /// <summary>一次折叠的安全检查所需的、不随候选集变化的事实。</summary>
    private sealed class FoldContext
    {
        private readonly SemanticMethod _method;
        private readonly SemanticDominators _dominators;
        private readonly Dictionary<int, SemanticExpression> _definitions;
        private readonly Dictionary<int, List<SemanticExpression>> _allDefinitions = [];
        private readonly HashSet<string> _cellValues;

        private readonly IReadOnlyDictionary<int, SemanticExpression> _cellLocals;
        private readonly Dictionary<int, List<int>> _predecessors;

        public FoldContext(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> cellLocals)
        {
            _method = method;
            _cellLocals = cellLocals;
            _predecessors = SemanticFlow.Predecessors(method);
            _dominators = SemanticDominators.Compute(method);
            _definitions = SemanticDefinitions.Collect(method);
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
                {
                    if (!_allDefinitions.TryGetValue(local.Id, out var list))
                    {
                        list = [];
                        _allDefinitions[local.Id] = list;
                    }

                    list.Add(value);
                }
            }

            _cellValues = cellLocals.Values.Select(Canon).ToHashSet(StringComparer.Ordinal);
        }

        /// <summary>沿单赋值定义展开后的规范形：E 的各份拷贝（含未命中侧原来的那份）得到同一个键。</summary>
        public string Canon(SemanticExpression expression)
        {
            var current = expression;
            for (var depth = 0; depth < 8 && current is SemanticExpression.Local local; depth++)
            {
                if (_cellLocals.TryGetValue(local.Id, out var cellValue))
                {
                    current = cellValue;
                    break;
                }

                if (!_definitions.TryGetValue(local.Id, out var definition))
                {
                    return "local#" + local.Id;
                }

                current = definition;
            }

            return current switch
            {
                SemanticExpression.Lambda lambda =>
                    "lambda:" + lambda.DelegateType?.FullName + "/" + lambda.Parameters.Length + "/"
                    + string.Join(";", lambda.BodyStatements.Select(SemanticDump.Statement)),
                _ => SemanticDump.Expression(current)
            };
        }

        public bool IsCellValue(SemanticExpression expression, int depth = 0)
        {
            if (_cellValues.Contains(Canon(expression)))
            {
                return true;
            }

            if (expression is SemanticExpression.Local local
                && depth < 6
                && _allDefinitions.TryGetValue(local.Id, out var definitions)
                && definitions.Count > 0)
            {
                return definitions.All(definition => IsCellValue(definition, depth + 1));
            }

            return false;
        }

        public HashSet<int> UnsafeBranches(
            SemanticMethod folded,
            IReadOnlyDictionary<int, SemanticStatement.Branch> candidates,
            IReadOnlyDictionary<int, SemanticBlock> blocks)
        {
            var bad = new HashSet<int>();
            var kept = folded.Blocks.Select(block => block.Id).ToHashSet();
            var dead = _method.Blocks.Where(block => !kept.Contains(block.Id)).ToDictionary(block => block.Id);

            // 未命中侧：只许簿记；记下它定义过的局部。
            var badDead = new HashSet<int>();
            var definedInDead = new Dictionary<int, List<SemanticExpression>>();
            foreach (var block in dead.Values)
            {
                foreach (var statement in block.Statements)
                {
                    if (!IsBookkeeping(statement))
                    {
                        Trace($"丢弃的 B{block.Id} 里有非簿记语句：{SemanticDump.Statement(statement)}");
                        badDead.Add(block.Id);
                    }

                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
                    {
                        if (!definedInDead.TryGetValue(local.Id, out var list))
                        {
                            list = [];
                            definedInDead[local.Id] = list;
                        }

                        list.Add(value);
                    }
                }
            }

            // 命中侧：只许直落，以及给「E 值局部」或「未命中侧也定义过的局部」的纯赋值。
            // 后者交给等价性检查：命中侧独有的赋值（别处再被读）会让两条路径可区分。
            foreach (var (id, jump) in candidates)
            {
                // 命中边直接进汇合块（有别的前驱）时，命中侧没有独占的块。
                if (_predecessors.GetValueOrDefault(jump.TargetBlock)?.Count > 1)
                {
                    continue;
                }

                foreach (var block in _method.Blocks.Where(item => _dominators.Dominates(jump.TargetBlock, item.Id)))
                {
                    var offending = block.Statements.FirstOrDefault(statement => !IsHitBookkeeping(statement, definedInDead.Keys));
                    if (offending is not null)
                    {
                        Trace($"B{id} 的判空不折：命中侧 B{block.Id} 有缓存以外的语句 {SemanticDump.Statement(offending)}");
                        bad.Add(id);
                        break;
                    }
                }
            }

            // 折后读点的到达定义必须等价、不得未定义。
            var violated = EquivalenceViolations(folded, definedInDead, candidates);
            if (violated.Count > 0)
            {
                Trace($"折后这些局部的读点到达定义与未命中侧不等价或未定义：{string.Join(",", violated)}");
            }

            if (badDead.Count == 0 && violated.Count == 0)
            {
                return bad;
            }

            foreach (var (id, jump) in candidates)
            {
                var block = blocks[id];
                var branch = (SemanticStatement.ConditionalBranch)block.Statements[^1];
                var droppedEdge = jump.TargetBlock == branch.TrueBlock ? branch.FalseBlock : branch.TrueBlock;
                var reach = ReachableFrom(_method, droppedEdge);
                if (reach.Overlaps(badDead)
                    || violated.Count > 0 && reach.Any(item => dead.ContainsKey(item)
                        && dead[item].Statements.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local local }
                            && violated.Contains(local.Id))))
                {
                    bad.Add(id);
                }
            }

            if (bad.Count == 0)
            {
                // 无法归因：保守地全部撤销。
                foreach (var id in candidates.Keys)
                {
                    bad.Add(id);
                }
            }

            return bad;
        }

        private bool IsHitBookkeeping(SemanticStatement statement, IEnumerable<int> definedInDead) =>
            statement switch
            {
                SemanticStatement.Branch => true,
                SemanticStatement.ConditionalBranch branch => IsPure(branch.Condition),
                SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } =>
                    IsPure(value) && (IsCellValue(value) || definedInDead.Contains(local.Id)),
                _ => false
            };

        /// <summary>
        /// 折后读到的、在未命中侧也被定义过的局部：到达定义里有未定义，或与未命中侧的定义都不等价。
        /// 未命中侧把局部定义成「未绑定的 live-in」（ABI 占位）等于没有约束，命中侧的任何值都是它的细化。
        /// 折叠只改道经过判空分支的路径：定义所在的块到不了任何一个被折的判空块时，它到读点走的是别的路
        /// （LocalizationDataSO.GetLocalizationDataByLanguage：汇合后 <c>Find(predicate)</c> 的另一条来路是捕获局部的 lambda），
        /// 折前折后一样，不必与未命中侧等价。
        /// </summary>
        private HashSet<int> EquivalenceViolations(
            SemanticMethod folded,
            IReadOnlyDictionary<int, List<SemanticExpression>> definedInDead,
            IReadOnlyDictionary<int, SemanticStatement.Branch> candidates)
        {
            var violated = new HashSet<int>();
            var throughBranch = new Dictionary<int, bool>();
            bool ThroughBranch(int block)
            {
                if (!throughBranch.TryGetValue(block, out var reaches))
                {
                    reaches = ReachableFrom(folded, block).Overlaps(candidates.Keys);
                    throughBranch[block] = reaches;
                }

                return reaches;
            }
            if (definedInDead.Count == 0)
            {
                return violated;
            }

            var deadCanons = definedInDead.ToDictionary(
                pair => pair.Key,
                pair => pair.Value
                    .Where(value => value is not SemanticExpression.Unknown)
                    .Select(Canon)
                    .ToHashSet(StringComparer.Ordinal));
            var reaching = TrackedReachingDefinitions.Compute(folded, definedInDead.Keys.ToHashSet());
            foreach (var (local, definition, block) in reaching.ReadsWithDefinitions())
            {
                if (definition is null)
                {
                    violated.Add(local);
                    continue;
                }

                if (deadCanons[local].Count > 0 && !deadCanons[local].Contains(Canon(definition)) && ThroughBranch(block))
                {
                    violated.Add(local);
                }
            }

            return violated;
        }
    }

    private static HashSet<int> ReachableFrom(SemanticMethod method, int start)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                pending.Push(successor);
            }
        }

        return seen;
    }

    /// <summary>缓存的未命中簿记：造 E、回写缓存、写屏障、纯拷贝与单例读；其余都算副作用。</summary>
    private static bool IsBookkeeping(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Branch => true,
            SemanticStatement.ConditionalBranch branch => IsPure(branch.Condition),
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } => IsPure(value),
            SemanticStatement.Assign { Target: var target, Value: var value } =>
                IsCell(target, out _) && IsPure(value),
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier" } barrier } =>
                barrier.Arguments.All(IsPure),
            _ => false
        };

    /// <summary>创建 lambda / 委托、读字段与常量、纯运算——不含调用、数组访问与数组创建。lambda 体不算：创建它没有副作用。</summary>
    private static bool IsPure(SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.Lambda:
            case SemanticExpression.Constant:
            case SemanticExpression.Local:
            case SemanticExpression.Parameter:
            case SemanticExpression.Unknown:
                return true;
            case SemanticExpression.Call or SemanticExpression.NewArray or SemanticExpression.ArrayElement
                or SemanticExpression.Await:
                return false;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                return (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
                        || intrinsic.Name is "arm64.store_writeback" or "runtime.methodinfo")
                    && intrinsic.Arguments.All(IsPure);
            default:
                return SemanticExpressionWalk.Children(expression).All(IsPure);
        }
    }

    // ---- 折后清理 ---------------------------------------------------------------------------

    /// <summary>读完缓存没人用的拷贝 <c>x = C_k</c> 删掉（折掉判空之后，原来的「读缓存」赋值常变成死的）。</summary>
    private static SemanticMethod RemoveDeadCopies(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> cellLocals)
    {
        var current = method;
        for (var round = 0; round < 8; round++)
        {
            var reads = new HashSet<int>();
            foreach (var statement in current.Blocks.SelectMany(block => block.Statements))
            {
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                        && ReferenceEquals(root, assign.Target))
                    {
                        continue;
                    }

                    foreach (var expression in SemanticExpressionWalk.All(root))
                    {
                        if (expression is SemanticExpression.Local local)
                        {
                            reads.Add(local.Id);
                        }
                    }
                }
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in current.Blocks)
            {
                var kept = block.Statements
                    .Where(statement => statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Local source
                    }
                        || reads.Contains(target.Id)
                        || !cellLocals.ContainsKey(source.Id))
                    .ToImmutableArray();
                if (kept.Length != block.Statements.Length)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, kept, block.ExceptionSuccessors);
                }
            }

            if (rewritten.Count == 0)
            {
                break;
            }

            current = SemanticReachability.KeepReachable(current, rewritten);
        }

        return current;
    }

    /// <summary>
    /// 把 C_k 落成表达式：读点只剩一处就把 E_k 内联进去；多处就绑定，<c>C_k = E_k</c> 放在所有读点的最近公共支配块里
    /// （lambda 体不重复，求值是无副作用的委托创建，提前到支配点不改变行为）。
    /// </summary>
    private static SemanticMethod Materialize(
        SemanticMethod method,
        IReadOnlyList<(SemanticExpression.Local Local, SemanticExpression Value)> cells)
    {
        var current = method;
        foreach (var (shared, value) in cells)
        {
            var localId = shared.Id;
            var sites = new List<int>();
            var total = 0;
            foreach (var block in current.Blocks)
            {
                var inBlock = block.Statements.Sum(statement => CountReads(statement, localId));
                if (inBlock > 0)
                {
                    sites.Add(block.Id);
                    total += inBlock;
                }
            }

            if (total == 0)
            {
                continue;
            }

            SemanticExpression Inline(SemanticExpression expression) =>
                expression is SemanticExpression.Local { } local && local.Id == localId ? value : expression;
            var rewritten = new Dictionary<int, SemanticBlock>();
            if (total == 1)
            {
                var block = current.Blocks.Single(item => item.Id == sites[0]);
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    [.. block.Statements.Select(statement => SemanticExpressionMap.Map(statement, Inline))],
                    block.ExceptionSuccessors);
                current = SemanticReachability.KeepReachable(current, rewritten);
                continue;
            }

            var home = CommonDominator(current, sites);
            foreach (var block in current.Blocks.Where(block => block.Id == home))
            {
                var statements = block.Statements.ToList();
                var at = statements.FindIndex(statement => CountReads(statement, localId) > 0);
                if (at < 0)
                {
                    at = statements.Count;
                    while (at > 0 && IsTerminator(statements[at - 1]))
                    {
                        at--;
                    }
                }

                var evidence = statements.Count > 0 ? statements[Math.Min(at, statements.Count - 1)].Evidence : value.Evidence;
                statements.Insert(at, new SemanticStatement.Assign(shared, value, evidence));
                rewritten[block.Id] = new SemanticBlock(block.Id, [.. statements], block.ExceptionSuccessors);
            }

            current = SemanticReachability.KeepReachable(current, rewritten);
        }

        return current;
    }

    private static int CountReads(SemanticStatement statement, int localId)
    {
        var count = 0;
        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                && ReferenceEquals(root, assign.Target))
            {
                continue;
            }

            foreach (var expression in SemanticExpressionWalk.All(root))
            {
                if (expression is SemanticExpression.Local local && local.Id == localId)
                {
                    count++;
                }
            }
        }

        return count;
    }

    private static bool IsTerminator(SemanticStatement statement) =>
        statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch
            or SemanticStatement.IndirectBranch or SemanticStatement.Return or SemanticStatement.Throw;

    private static int CommonDominator(SemanticMethod method, IReadOnlyList<int> sites)
    {
        var dominators = SemanticDominators.Compute(method);
        var candidates = method.Blocks
            .Select(block => block.Id)
            .Where(id => sites.All(site => dominators.Dominates(id, site)))
            .ToList();
        // 最深的公共支配者：被其余所有公共支配者支配的那个。
        foreach (var candidate in candidates)
        {
            if (candidates.All(other => dominators.Dominates(other, candidate)))
            {
                return candidate;
            }
        }

        return method.EntryBlockId;
    }
}
