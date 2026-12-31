using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record IntegerStrengthFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 C# 编译器在 ARM64 上的整数强度削弱收回到源码里的 <c>/</c>、<c>*</c>、<c>%</c>。
///
/// 常数除法会变成 <c>smull(n, M)</c> 再移位、再加符号修正；乘小奇数会变成
/// <c>x + (x &lt;&lt; k)</c>；取余则是 <c>n - (n/d)*d</c>。两臂都是字面量的加减比较
/// 也在这里求值：<c>csinc</c> 留下的 <c>1 + 1</c>、永不成立的 <c>0 != 0</c> 都是
/// 编译器约定，不是某个脚本的算法。ARM64 把有符号 <c>x &gt;= 0</c> 编成测符号位
/// （<c>x &amp; 0x80000000</c>、<c>x &gt;&gt;u 31</c>、<c>~x &gt;&gt;u 31</c>），
/// 这里收回比较。对不上就原样保留。
/// </summary>
public sealed class IntegerStrengthFolding
{
    private IntegerStrengthFolding()
    {
    }

    private string _coreLib = "mscorlib.dll";

    private const int MinDivisor = 2;
    /// <summary>
    /// 编译器惯用除数远大于 32：百分位 <c>/ 100</c>、<c>/ 1000</c>、一天秒数
    /// <c>/ 86400</c> 都会编成同一套 magic 乘加移位。真假由
    /// <see cref="TryRecoverDivisor"/> 的 1% 还原误差卡住，这里只挡离谱的商。
    /// </summary>
    private const int MaxDivisor = 100000;
    private const int MinMagicShift = 32;
    private const int MaxMagicShift = 62;
    private const int MaxLeaShift = 4;

    public static IntegerStrengthFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        return new IntegerStrengthFolding().ApplyCore(method);
    }

    private IntegerStrengthFoldingResult ApplyCore(SemanticMethod method)
    {
        _coreLib = SemanticLayoutHelper.CoreLibAssembly(method);
        var reachable = SemanticReachability.AssignmentReachable(method);
        var definitions = SemanticDefinitions.Collect(method, reachable);
        t_assigns = CollectAssigns(method, reachable);
        // ref / out 实参：调用也写它，不止那一次赋值。
        t_byRef = [.. SemanticDefinitions.ByRefArguments(method, reachable)];
        foreach (var id in t_byRef)
        {
            if (t_assigns.TryGetValue(id, out var values))
            {
                values.Add(values[0]);
            }
        }

        t_holders = SemanticForwarding.Holders(method, definitions);
        var captured = Captured(method, reachable);
        var scan = new Scan(Sites(method, reachable), Unstable(method, reachable, captured), captured);
        t_scan = scan;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            scan.Block = block.Id;
            scan.Statements = statements;
            scan.ResetBlockState();
            var mentionedScratch = new HashSet<int>();
            // 同一块里先前赋的常量对块尾分支是确切的到达定义，不管别处（落地点）还写不写它。
            var blockConstants = new Dictionary<int, SemanticExpression>();
            for (var index = 0; index < statements.Count; index++)
            {
                scan.Index = index;
                var next = statements[index] is SemanticStatement.ConditionalBranch && blockConstants.Count > 0
                    ? Rewrite(statements[index], new DefinitionOverlay(blockConstants, definitions), ref folded)
                    : Rewrite(statements[index], definitions, ref folded);
                TrackBlockConstant(next, blockConstants);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                    if (next is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local local
                        } assign
                        && IsSingleAssignment(local.Id)
                        && !MentionsLocal(assign.Value, local.Id))
                    {
                        // 顺序扫描没有"位置"概念：把循环初值（`i = 0`）当该局部的值写回
                        // 定义表，后面 `i < n` 就被折成常数、循环出口直接消失
                        // （实测：数组拷贝循环退化成无条件回边）。只让"整个方法里只赋过
                        // 一次值"的局部进表，与 SemanticDefinitions.Collect 同一政策。
                        definitions[local.Id] = assign.Value;
                        t_holders?.TryAdd(assign.Value, local);
                    }
                }

                scan.RecordStatementAfterIndex(statements[index], index, mentionedScratch);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var current = folded == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        var tailFolded = FoldTailMergedSignedWideMagicDiv(current, definitions, ref folded);
        return folded == 0
            ? new IntegerStrengthFoldingResult(method, 0)
            : new IntegerStrengthFoldingResult(tailFolded, folded);
    }

    /// <summary>
    /// 正在改写的那一句（块、下标、块里此刻的语句），以及证明「看穿局部定义之后值不变」要用的全局事实：
    /// 只赋值一次的局部在哪一句赋的值，哪些局部不止被写一次（见 <see cref="MayForward"/>）。
    /// </summary>
    private sealed class Scan(Dictionary<int, (int Block, int Index)> sites, HashSet<int> unstable, HashSet<int> captured)
    {
        public Dictionary<int, (int Block, int Index)> Sites { get; } = sites;

        public HashSet<int> Unstable { get; } = unstable;

        /// <summary>在 lambda 体里被赋值的外层局部：体在调用时执行，中间任何一次调用都可能改写它。</summary>
        public HashSet<int> Captured { get; } = captured;

        public int Block { get; set; } = -1;

        public int Index { get; set; } = -1;

        public IReadOnlyList<SemanticStatement>? Statements { get; set; }

        /// <summary>正在改写 lambda 体：体在调用时才执行，外层这一句的位置说明不了什么。</summary>
        public int LambdaDepth { get; set; }

        public Dictionary<int, (int Index, SemanticExpression Value)> LastAssignInBlock { get; } = [];

        public Dictionary<int, int> LastWriteInBlock { get; } = [];

        public int LastMemoryWriteIndex { get; set; } = -1;

        public void ResetBlockState()
        {
            LastAssignInBlock.Clear();
            LastWriteInBlock.Clear();
            LastMemoryWriteIndex = -1;
        }

        public void RecordStatementAfterIndex(SemanticStatement stmt, int index, HashSet<int> mentionedScratch)
        {
            mentionedScratch.Clear();
            CollectMentionedLocals(stmt, mentionedScratch);
            foreach (var candId in mentionedScratch)
            {
                if (Structuring.StructuredLocalWrites.Writes(stmt, candId))
                {
                    LastWriteInBlock[candId] = index;
                    if (stmt is not SemanticStatement.Assign { Target: SemanticExpression.Local t } || t.Id != candId)
                    {
                        LastAssignInBlock.Remove(candId);
                    }
                }
            }

            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local assignTarget, Value: var assignVal })
            {
                LastAssignInBlock[assignTarget.Id] = (index, assignVal);
            }

            if (MayWriteMemory(stmt))
            {
                LastMemoryWriteIndex = index;
            }
        }

        private static void CollectMentionedLocals(SemanticStatement stmt, HashSet<int> sink)
        {
            foreach (var node in SemanticExpressionWalk.All(stmt))
            {
                if (node is SemanticExpression.Local loc)
                {
                    sink.Add(loc.Id);
                }
                else if (node is SemanticExpression.Lambda lam)
                {
                    foreach (var bodyStmt in lam.BodyStatements)
                    {
                        CollectMentionedLocals(bodyStmt, sink);
                    }
                }
            }
        }
    }

    private Scan? t_scan;

    /// <summary>
    /// 可达块里每个局部第一次被整句赋值的位置。多处赋同一颗值的局部（定义表收了它）在使用点看到的是同一块里更晚的那次时，
    /// 从第一次算起的区间只会更长，检查只会更严。
    /// </summary>
    private static Dictionary<int, (int Block, int Index)> Sites(SemanticMethod method, IReadOnlySet<int> reachable)
    {
        var sites = new Dictionary<int, (int Block, int Index)>();
        foreach (var block in method.Blocks.Where(block => reachable.Contains(block.Id)))
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    sites.TryAdd(target.Id, (block.Id, index));
                }
            }
        }

        return sites;
    }

    /// <summary>在可达块的 lambda 体里被赋值的局部（块图体自己的局部平移到了 NestedBase 之后，外层的定义里不会出现，收进来也无妨）。</summary>
    private static HashSet<int> Captured(SemanticMethod method, IReadOnlySet<int> reachable) =>
        method.Blocks
            .Where(block => reachable.Contains(block.Id))
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => lambda.BodyStatements)
            .Select(inner => inner is SemanticStatement.Assign { Target: SemanticExpression.Local written } ? written.Id : -1)
            .Where(id => id >= 0)
            .ToHashSet();

    /// <summary>
    /// 值会在别处变的局部：整句赋值不止一次、作 ref / out 实参交给调用、按部分写过（值类型字段），或在 lambda 体里被赋值（体在调用时执行）。
    /// </summary>
    private HashSet<int> Unstable(SemanticMethod method, IReadOnlySet<int> reachable, HashSet<int> captured)
    {
        var unstable = (t_assigns ?? []).Where(pair => pair.Value.Count >= 2).Select(pair => pair.Key).ToHashSet();
        unstable.UnionWith(SemanticDefinitions.ByRefArguments(method, reachable));
        unstable.UnionWith(SemanticDefinitions.PartiallyWritten(method, reachable));
        unstable.UnionWith(captured);
        return unstable;
    }

    /// <summary>
    /// 顺着局部 <paramref name="id"/> 看穿成它的定义 <paramref name="definition"/>、当成正在改写的这一句里的值：得证明两点之间这个值没变。
    /// <list type="bullet">
    /// <item>定义只是常量、形参与值不变的局部（只赋一次）上的纯运算：单赋值局部的定义支配它的每次使用，到这里那些局部还是同一个值，哪里都成立。</item>
    /// <item>定义读了会变的局部（循环计数器）或内存：定义得在同一块里、这一句之前，中间的语句不改写那些局部（含 ref / out、值类型字段写），
    /// 定义读内存时中间也不写内存；这一句自己求值时（整句赋给局部的，目标在求值之后才写）同样不能改写它们、不能先调用。</item>
    /// </list>
    /// TextPopEffect.Update 的 64 位移位计数器：<c>x13 = x11 &gt;&gt; 32; x11 = x11 + (1L &lt;&lt; 32); x14 = x13 + (x13 &lt;&lt; 1)</c>，
    /// 把 x13 看穿成 <c>x11 &gt;&gt; 32</c> 写进 <c>* 3</c>，读到的就是步进之后的 x11——之后所有按它寻址的下标都差一。
    /// </summary>
    private bool MayForward(int id, SemanticExpression definition)
    {
        if (t_scan is not { } scan)
        {
            return true;
        }

        var changing = SemanticExpressionWalk.All(definition)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .Where(scan.Unstable.Contains)
            .ToHashSet();
        // 被 lambda 体改写的局部与内存一样：中间任何一次调用都可能执行那个体。
        var memory = !IsRegisterPure(definition) || changing.Overlaps(scan.Captured);
        if (changing.Count == 0 && !memory)
        {
            return true;
        }

        if (scan.LambdaDepth > 0
            || scan.Statements is null
            || !scan.Sites.TryGetValue(id, out var site)
            || site.Block != scan.Block
            || site.Index >= scan.Index)
        {
            return false;
        }

        return UnchangedSince(site.Index, changing, memory, scan);
    }

    /// <summary>
    /// 不止一处定义的局部在本块里最近的那次赋值，要求它的值只在寄存器上算（常量除法的积就是这样），到这一句还是同一个值。
    /// 块是顺序执行的，这次赋值就是到达这里的唯一定义；块里抛异常不影响：抛了就走不到这一句。
    /// </summary>
    private SemanticExpression? ReachingInBlock(int id)
    {
        if (t_scan is not { Statements: not null, LambdaDepth: 0 } scan
            || !scan.LastAssignInBlock.TryGetValue(id, out var entry)
            || entry.Index >= scan.Index)
        {
            return null;
        }

        var (index, value) = entry;
        // 只是又一份拷贝（`n = p`）：停在这个局部上，要写进结果的是它，不是更早的名字。
        var read = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        return value is not (SemanticExpression.Local or SemanticExpression.Parameter)
            && !read.Contains(id)
            && IsRegisterPure(value)
            && !read.Overlaps(scan.Captured)
            && UnchangedSince(index, read, memory: false, scan)
                ? value
                : null;
    }

    private static bool UnchangedSince(int site, HashSet<int> changing, bool memory, Scan scan)
    {
        if (memory && scan.LastMemoryWriteIndex > site)
        {
            return false;
        }

        foreach (var local in changing)
        {
            if (scan.LastWriteInBlock.TryGetValue(local, out var wIdx) && wIdx > site)
            {
                return false;
            }
        }

        var statements = scan.Statements!;
        var use = statements[scan.Index];
        var evaluated = use is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
            ? new SemanticStatement.Expression(assign.Value, assign.Evidence)
            : use;
        return !changing.Any(local => Structuring.StructuredLocalWrites.Writes(evaluated, local))
            && !(memory && EffectBeforeOperandsRead(evaluated));
    }

    /// <summary>
    /// 这一句求值时，在读到正在改写的那个操作数之前可能写内存吗。外层调用自己是读完实参之后才执行的（<c>x.set_sizeDelta(new Vector2(750f, n / 3 * 322))</c> 的 n 在调用之前读）；
    /// 值类型的 <c>new</c> 只是把字段排好，不碰别的内存。
    /// </summary>
    private static bool EffectBeforeOperandsRead(SemanticStatement statement)
    {
        var roots = SemanticExpressionWalk.Roots(statement)
            .SelectMany(root => root is SemanticExpression.Call call
                ? (call.Receiver is { } receiver ? [receiver] : Array.Empty<SemanticExpression>()).Concat(call.Arguments)
                : [root]);
        return roots.SelectMany(SemanticExpressionWalk.All).Any(node => HasEffect(node)
            && node is not SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue });
    }

    /// <summary>结构化之后整个除法都写在一个式子里时（积和移位在循环的两头，语义层隔着块看不穿）：只按这个式子本身认，不看任何局部的定义。</summary>
    internal static SemanticExpression RewriteConstantDivision(SemanticExpression expression) =>
        new IntegerStrengthFolding().RewriteConstantDivisionCore(expression);

    private SemanticExpression RewriteConstantDivisionCore(SemanticExpression expression)
    {
        var none = new Dictionary<int, SemanticExpression>();
        return TrySignedMagicDiv(expression, none)
            ?? TryNegativeMagicDiv(expression, none)
            ?? TryNegativeDivisorDiv(expression, none)
            ?? TryUnsignedMagicDiv(expression, none)
            ?? TryWideUnsignedMagicDiv(expression, none)
            ?? TrySignedWideMagicDiv(expression, none)
            ?? TryTruncatedSignedWideMagicDiv(expression, none)
            ?? expression;
    }

    /// <summary>只在寄存器上算：常量、形参、局部和它们的运算、寄存器上的运行时操作。字段、元素、调用、分配与访存的运行时操作都不算。</summary>
    private static bool IsRegisterPure(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node is SemanticExpression.Constant
            or SemanticExpression.Parameter
            or SemanticExpression.Local
            or SemanticExpression.Binary
            or SemanticExpression.Unary
            || node is SemanticExpression.RuntimeIntrinsic intrinsic && IsRegisterIntrinsic(intrinsic.Name));

    /// <summary>
    /// 只在寄存器上算的运行时操作：地址加减、选择，以及 ARM64 的算术 / 位域 / 车道运算（<c>arm64.smulh</c>：64 位常数除法的积）。
    /// 访存的 ld / st、地址写回、读系统寄存器除外。
    /// </summary>
    private static bool IsRegisterIntrinsic(string name) =>
        name is "ptr.add" or "ptr.subtract" or "ssa.select" or "cselect" or "abi.return_cast"
        || name.StartsWith("arm64.", StringComparison.Ordinal)
            && name is not ("arm64.ld" or "arm64.ldr" or "arm64.st" or "arm64.mrs"
                or "arm64.load_writeback" or "arm64.store_writeback" or "arm64.address_writeback");

    /// <summary>可能写内存：调用（纯的内联访问器读除外）、分配、await、lambda 与其余运行时操作（访存、未定名调用……）。</summary>
    private static bool HasEffect(SemanticExpression node) =>
        node switch
        {
            SemanticExpression.Call call => !InlinedAccessorPurity.IsPureLoad(call),
            SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.Lambda => true,
            SemanticExpression.RuntimeIntrinsic intrinsic => !IsRegisterIntrinsic(intrinsic.Name) && !intrinsic.Name.StartsWith("load.", StringComparison.Ordinal),
            _ => false
        };

    /// <summary>这一句可能写内存：只有整句赋给局部、右边不调用不分配的才不写。</summary>
    private static bool MayWriteMemory(SemanticStatement statement) =>
        statement is not SemanticStatement.Assign { Target: SemanticExpression.Local } assign
        || SemanticExpressionWalk.All(assign.Value).Any(HasEffect);

    private void TrackBlockConstant(SemanticStatement statement, Dictionary<int, SemanticExpression> constants)
    {
        foreach (var id in SemanticExpressionWalk.All(statement)
            .OfType<SemanticExpression.Call>()
            .SelectMany(call => call.Arguments)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .Where(constants.ContainsKey)
            .ToArray())
        {
            // 作实参交给调用（可能是 ref / out）之后不再确定。
            constants.Remove(id);
        }

        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
        {
            if (value is SemanticExpression.Constant)
            {
                constants[target.Id] = value;
            }
            else
            {
                constants.Remove(target.Id);
            }
        }
    }

    /// <summary>块内常量优先、其余照全局定义表。</summary>
    private Dictionary<int, List<SemanticExpression>>? t_assigns;

    /// <summary>作 ref / out 实参交出去的局部：被调方写的值看不见。</summary>
    private HashSet<int>? t_byRef;

    /// <summary>
    /// 单赋值局部的定义式 → 局部。除法 / 乘法还原要顺着定义看穿被除数，但写回时被除数若是
    /// 调用（<c>n = GetCount(); … n / 5, n % 5</c>），必须写回 <c>n</c>，不能把调用抄成三份。
    /// </summary>
    private Dictionary<SemanticExpression, SemanticExpression.Local>? t_holders;

    /// <summary>本方法里这个局部只赋过一次值（循环下标、递推都排除在外）。</summary>
    private bool IsSingleAssignment(int id) =>
        t_assigns is not { } assigns
        || !assigns.TryGetValue(id, out var values)
        || values.Count == 1;

    private static bool MentionsLocal(SemanticExpression expression, int id) =>
        SemanticExpressionWalk.All(expression)
            .OfType<SemanticExpression.Local>()
            .Any(local => local.Id == id);

    private static Dictionary<int, List<SemanticExpression>> CollectAssigns(
        SemanticMethod method,
        IReadOnlySet<int> reachable)
    {
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var block in method.Blocks)
        {
            if (!reachable.Contains(block.Id))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign)
                {
                    continue;
                }

                if (!assigns.TryGetValue(target.Id, out var values))
                {
                    values = [];
                    assigns[target.Id] = values;
                }

                values.Add(assign.Value);
            }
        }

        return assigns;
    }

    private SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded) =>
        statement switch
        {
            // `i = i + 1` 的右值不能顺着「i 只赋过 0」代入。那次 0 是循环初值，
            // 递推本身说明这个局部还会变。2020–6000 的游标步进都是这个形状。
            SemanticStatement.Assign { Target: SemanticExpression.Local local } assign => assign with
            {
                Value = Rewrite(assign.Value, definitions, ref folded, local.Id)
            },
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, definitions, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, definitions, ref folded) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, definitions, ref folded) },
            SemanticStatement.ConditionalBranch branch =>
                FoldConstantBranch(branch, definitions, ref folded),
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, definitions, ref folded)
            },
            _ => statement
        };

    private ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, ref folded);
        }

        return builder.ToImmutable();
    }

    private SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded,
        int? frozen = null)
    {
        var rewritten = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, ref folded),
                Right = Rewrite(binary.Right, definitions, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, definitions, ref folded)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, ref folded)
                    : null
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(intrinsic.Arguments, definitions, ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(created.Arguments, definitions, ref folded)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, ref folded),
                Index = Rewrite(element.Index, definitions, ref folded),
                Second = element.Second is { } second
                    ? Rewrite(second, definitions, ref folded)
                    : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambda(lambda.Body, definitions, ref folded)
            },
            _ => expression
        };

        if (TryFold(rewritten, definitions, frozen) is not { } foldedValue)
        {
            return rewritten;
        }

        folded++;
        return t_holders is { } holders
            ? SemanticForwarding.Relocalize(foldedValue, holders)
            : foldedValue;
    }

    private ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        if (t_scan is { } scan)
        {
            scan.LambdaDepth++;
        }

        try
        {
            for (var index = 0; index < builder.Count; index++)
            {
                builder[index] = Rewrite(builder[index], definitions, ref folded);
            }
        }
        finally
        {
            if (t_scan is { } done)
            {
                done.LambdaDepth--;
            }
        }

        return builder.ToImmutable();
    }

    private SemanticExpression? TryFold(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int? frozen = null) =>
        TryConstantBinary(expression, definitions, frozen)
        ?? TryTruncatedConstant(expression)
        ?? TryTruncatedMaskedZero(expression, definitions)
        ?? TryTruncatedRegisterPair(expression, definitions, frozen)
        ?? TryLowBitsRange(expression)
        ?? TryLastElementByteOffset(expression)
        ?? TryHighWordShift(expression)
        ?? TryHighWordCompare(expression)
        ?? TrySimdDup(expression)
        ?? TryFloatZeroIdentity(expression, definitions)
        ?? TryFloatScaleShift(expression, definitions)
        ?? TryFloatDoubling(expression)
        ?? TryUbfizShift(expression)
        ?? TryUbfx(expression)
        ?? TryShiftedBitTest(expression)
        ?? TryBfi(expression)
        ?? TryBitClear(expression, definitions)
        ?? TryAlgebraicIdentity(expression)
        ?? TryCoveredMask(expression, definitions)
        ?? TrySignBitCompare(expression, definitions)
        ?? TrySignedMagicDiv(expression, definitions)
        ?? TryNegativeMagicDiv(expression, definitions)
        ?? TryNegativeDivisorDiv(expression, definitions)
        ?? TryUnsignedMagicDiv(expression, definitions)
        ?? TryWideUnsignedMagicDiv(expression, definitions)
        ?? TrySignedWideMagicDiv(expression, definitions)
        ?? TryTruncatedSignedWideMagicDiv(expression, definitions)
        ?? TryLinearCombination(expression)
        ?? TryLeaMultiply(expression, definitions)
        ?? TryPowerOfTwoQuotient(expression, definitions)
        ?? TrySignClamp(expression, definitions)
        ?? TryNonNegativeZeroExtension(expression, definitions)
        ?? TryRemainder(expression, definitions)
        ?? TryNegatedRemainder(expression, definitions)
        ?? TryNestedConstantOffset(expression)
        ?? TryNormalizeSub32BinaryConstants(expression)
        ?? TryMergedNullTest(expression);

    private static SemanticExpression? TryLinearCombination(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary
            {
                Operator: "+" or "-" or "<<",
                Type: TypeConstraint.Integer { Width: (32 or 64) and var width, IsCharacter: false } resultType
            })
        {
            return null;
        }

        var rawTerms = new List<(SemanticExpression Atom, long Coeff, bool IsConst, bool HasEff)>();
        var sawNestedMul = false;

        bool Collect(SemanticExpression node, long scale, bool allowBareConst)
        {
            if (node.Type is not TypeConstraint.Integer { Width: var nw, IsCharacter: false } || nw != width)
            {
                return false;
            }

            switch (node)
            {
                case SemanticExpression.Binary { Operator: "+", Left: var l, Right: var r }:
                    return Collect(l, scale, allowBareConst: true) && Collect(r, scale, allowBareConst: true);

                case SemanticExpression.Binary { Operator: "-", Left: var l, Right: var r }:
                    return Collect(l, scale, allowBareConst: true) && Collect(r, WrapSigned(-scale, width), allowBareConst: true);

                case SemanticExpression.Unary { Operator: "-", Operand: var inner }:
                    return Collect(inner, WrapSigned(-scale, width), allowBareConst: false);

                case SemanticExpression.Binary { Operator: "<<", Left: var shL, Right: SemanticExpression.Constant shR }
                    when SemanticConstants.TryInt64(shR, out var shAmt) && shAmt >= 0 && shAmt < width:
                {
                    var factor = width == 32 ? (long)unchecked((int)(1U << (int)shAmt)) : unchecked(1L << (int)shAmt);
                    return Collect(shL, WrapSigned(unchecked(scale * factor), width), allowBareConst: false);
                }

                case SemanticExpression.Binary { Operator: "*", Left: var mL, Right: SemanticExpression.Constant mR }
                    when !ReferenceEquals(node, expression) && SemanticConstants.TryInt64(mR, out var mulR):
                {
                    sawNestedMul = true;
                    return Collect(mL, WrapSigned(unchecked(scale * mulR), width), allowBareConst: false);
                }

                case SemanticExpression.Binary { Operator: "*", Left: SemanticExpression.Constant mL, Right: var mR }
                    when !ReferenceEquals(node, expression) && SemanticConstants.TryInt64(mL, out var mulL):
                {
                    sawNestedMul = true;
                    return Collect(mR, WrapSigned(unchecked(scale * mulL), width), allowBareConst: false);
                }

                case SemanticExpression.Constant c when allowBareConst && SemanticConstants.TryInt64(c, out var cv):
                    rawTerms.Add((c, WrapSigned(unchecked(scale * cv), width), IsConst: true, HasEff: false));
                    return true;

                default:
                    rawTerms.Add((node, scale, IsConst: false, HasEff: HasEffect(node)));
                    return true;
            }
        }

        if (!Collect(expression, 1L, allowBareConst: false))
        {
            return null;
        }

        // 将无副作用的相同原子项归并，带副作用的项保持各次独立求值与相对求值顺序。
        var groups = new List<(SemanticExpression Atom, long Coeff, int Count, bool IsConst, bool HasEff)>();
        long constTotal = 0;
        var hasConst = false;
        var hasAnyEffect = false;
        var mergedAnyDuplicate = false;

        foreach (var (atom, coeff, isConst, hasEff) in rawTerms)
        {
            if (isConst)
            {
                constTotal = WrapSigned(unchecked(constTotal + coeff), width);
                hasConst = true;
                continue;
            }

            if (hasEff)
            {
                hasAnyEffect = true;
                groups.Add((atom, coeff, 1, false, true));
                continue;
            }

            var matchIdx = -1;
            for (var i = 0; i < groups.Count; i++)
            {
                if (!groups[i].HasEff && !groups[i].IsConst && SemanticDefinitions.StructurallyEqual(groups[i].Atom, atom))
                {
                    matchIdx = i;
                    break;
                }
            }

            if (matchIdx >= 0)
            {
                var prev = groups[matchIdx];
                groups[matchIdx] = (prev.Atom, WrapSigned(unchecked(prev.Coeff + coeff), width), prev.Count + 1, false, false);
                mergedAnyDuplicate = true;
            }
            else
            {
                groups.Add((atom, coeff, 1, false, false));
            }
        }

        if (!mergedAnyDuplicate && !sawNestedMul)
        {
            return null;
        }

        var ev = expression.Evidence;
        SemanticExpression MakeConst(long val) =>
            new SemanticExpression.Constant(width == 32 ? (object)unchecked((int)val) : val, resultType, ev);

        SemanticExpression MakeScaled(SemanticExpression atom, long absCoeff) =>
            absCoeff == 1L
                ? atom
                : new SemanticExpression.Binary("*", atom, MakeConst(absCoeff), resultType, ev);

        var surviving = groups.Where(g => g.Coeff != 0).ToList();
        if (!hasAnyEffect)
        {
            // 无副作用时：正合并项优先打头，其余正项次之，负项以减法跟在后面，常数项置尾。
            surviving =
            [
                .. surviving.Where(g => g.Coeff > 0 && (g.Count > 1 || sawNestedMul)),
                .. surviving.Where(g => g.Coeff > 0 && !(g.Count > 1 || sawNestedMul)),
                .. surviving.Where(g => g.Coeff < 0)
            ];
        }

        if (surviving.Count == 0)
        {
            return MakeConst(hasConst ? constTotal : 0L);
        }

        SemanticExpression? acc = null;
        foreach (var (atom, coeff, _, _, _) in surviving)
        {
            if (acc is null)
            {
                if (coeff < 0)
                {
                    var negCoeff = WrapSigned(-coeff, width);
                    acc = coeff == (width == 32 ? int.MinValue : long.MinValue)
                        ? MakeScaled(atom, coeff)
                        : new SemanticExpression.Unary("-", MakeScaled(atom, negCoeff), resultType, ev);
                }
                else
                {
                    acc = MakeScaled(atom, coeff);
                }
            }
            else if (coeff > 0)
            {
                acc = new SemanticExpression.Binary("+", acc, MakeScaled(atom, coeff), resultType, ev);
            }
            else
            {
                var absC = WrapSigned(-coeff, width);
                acc = absC > 0
                    ? new SemanticExpression.Binary("-", acc, MakeScaled(atom, absC), resultType, ev)
                    : new SemanticExpression.Binary("+", acc, MakeScaled(atom, coeff), resultType, ev);
            }
        }

        if (hasConst && constTotal != 0)
        {
            if (constTotal > 0)
            {
                acc = new SemanticExpression.Binary("+", acc!, MakeConst(constTotal), resultType, ev);
            }
            else
            {
                var absK = WrapSigned(-constTotal, width);
                acc = absK > 0
                    ? new SemanticExpression.Binary("-", acc!, MakeConst(absK), resultType, ev)
                    : new SemanticExpression.Binary("+", acc!, MakeConst(constTotal), resultType, ev);
            }
        }

        return acc;

        static long WrapSigned(long value, int bitWidth) =>
            bitWidth == 32 ? unchecked((int)value) : value;
    }

    private static SemanticExpression? TryNestedConstantOffset(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary
            {
                Operator: "+" or "-",
                Type: TypeConstraint.Integer { Width: >= 32 and (32 or 64), IsCharacter: false } outerInt,
                Left: SemanticExpression.Binary
                {
                    Operator: "+" or "-",
                    Type: TypeConstraint.Integer { Width: var innerW, IsCharacter: false },
                    Left: var baseExpr,
                    Right: SemanticExpression.Constant c1Expr
                } innerBin,
                Right: SemanticExpression.Constant c2Expr
            } outerBin
            || innerW != outerInt.Width
            || baseExpr.Type is TypeConstraint.Integer { Width: < 32 } or TypeConstraint.Integer { IsCharacter: true } or TypeConstraint.Float
            || !SemanticConstants.TryInt64(c1Expr, out var c1)
            || !SemanticConstants.TryInt64(c2Expr, out var c2))
        {
            return null;
        }

        var d1 = innerBin.Operator == "-" ? -(Int128)c1 : c1;
        var d2 = outerBin.Operator == "-" ? -(Int128)c2 : c2;
        var sum = d1 + d2;
        if (outerInt.Width == 32)
        {
            if (sum < int.MinValue || sum > int.MaxValue)
            {
                return null;
            }

            var wrapped32 = (int)sum;
            if (wrapped32 == 0)
            {
                return baseExpr;
            }

            var abs32 = wrapped32 == int.MinValue ? null : (int?)Math.Abs(wrapped32);
            if (abs32 is { } pos32)
            {
                return new SemanticExpression.Binary(
                    wrapped32 < 0 ? "-" : "+",
                    baseExpr,
                    new SemanticExpression.Constant(pos32, outerInt, c2Expr.Evidence),
                    outerInt,
                    outerBin.Evidence);
            }

            return new SemanticExpression.Binary(
                "+",
                baseExpr,
                new SemanticExpression.Constant(wrapped32, outerInt, c2Expr.Evidence),
                outerInt,
                outerBin.Evidence);
        }

        if (sum < long.MinValue || sum > long.MaxValue)
        {
            return null;
        }

        var total64 = (long)sum;
        if (total64 == 0)
        {
            return baseExpr;
        }

        if (total64 != long.MinValue)
        {
            return new SemanticExpression.Binary(
                total64 < 0 ? "-" : "+",
                baseExpr,
                new SemanticExpression.Constant(Math.Abs(total64), outerInt, c2Expr.Evidence),
                outerInt,
                outerBin.Evidence);
        }

        return new SemanticExpression.Binary(
            "+",
            baseExpr,
            new SemanticExpression.Constant(total64, outerInt, c2Expr.Evidence),
            outerInt,
            outerBin.Evidence);
    }

    private static SemanticExpression? TryNormalizeSub32BinaryConstants(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary
            {
                Operator: "+" or "-" or "*" or "&" or "|" or "^",
                Type: TypeConstraint.Integer { Width: (8 or 16) and var subW, Signedness: var sign, IsCharacter: false } subInt
            } bin)
        {
            return null;
        }

        var left = NarrowSub32Constant(bin.Left, subInt, subW, sign);
        var right = NarrowSub32Constant(bin.Right, subInt, subW, sign);
        if (left is null && right is null)
        {
            return null;
        }

        return bin with
        {
            Left = left ?? bin.Left,
            Right = right ?? bin.Right
        };

        static SemanticExpression? NarrowSub32Constant(
            SemanticExpression operand,
            TypeConstraint.Integer target,
            int width,
            Signedness signedness)
        {
            if (operand is not SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: > 16 } } c
                || !SemanticConstants.TryInt64(c, out var num))
            {
                return null;
            }

            object? narrowed = (width, signedness) switch
            {
                (8, Signedness.Unsigned) when num is >= byte.MinValue and <= byte.MaxValue => (byte)num,
                (8, _) when num is >= sbyte.MinValue and <= sbyte.MaxValue => (sbyte)num,
                (16, Signedness.Unsigned) when num is >= ushort.MinValue and <= ushort.MaxValue => (ushort)num,
                (16, _) when num is >= short.MinValue and <= short.MaxValue => (short)num,
                _ => null
            };
            return narrowed is null ? null : new SemanticExpression.Constant(narrowed, target, c.Evidence);
        }
    }

    /// <summary>
    /// <c>a == null &amp;&amp; b == null</c>：clang 把两次判空并成一次 <c>orr x8, x0, x1; cbz x8</c>，IR 里是两个托管引用按位或之后与 0 比。
    /// 引用与引用的按位或在 C# 里没有意义，只有「或起来是 0」= 两个都是 null 这一种读法；<c>!= 0</c> 是至少一个非空。
    /// 两侧只认局部 / 形参 / 字段读（判空本身没有副作用），写成短路不改变求值。
    /// </summary>
    private static SemanticExpression? TryMergedNullTest(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" } compare
            || (IsZeroLiteral(compare.Right) ? compare.Left : IsZeroLiteral(compare.Left) ? compare.Right : null)
                is not SemanticExpression.Binary { Operator: "|", Left: var first, Right: var second }
            || !IsNullTestable(first)
            || !IsNullTestable(second))
        {
            return null;
        }

        var evidence = compare.Evidence;
        var boolean = new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
        SemanticExpression Test(SemanticExpression reference) =>
            new SemanticExpression.Binary(compare.Operator, reference, new SemanticExpression.Constant(null, reference.Type, evidence), boolean, evidence);
        return new SemanticExpression.Binary(compare.Operator == "==" ? "&&" : "||", Test(first), Test(second), boolean, evidence);

        static bool IsZeroLiteral(SemanticExpression value) =>
            value is SemanticExpression.Constant constant
            && (constant.Value is null || SemanticConstants.TryInt64(constant, out var zero) && zero == 0);

        static bool IsNullTestable(SemanticExpression value) =>
            value.Type is TypeConstraint.ManagedReference { Type: not null }
            && value is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field;
    }

    /// <summary>
    /// <c>len &amp; 0xFFFFFFFF</c>：32 位值零扩展到 64 位（<c>mov w, w</c> / <c>uxtw</c>）。值已知非负时零扩展与符号扩展是同一个数，就是它本身。
    /// 非负只认 ECMA-335 保证的数组长度（<c>Il2CppArray.max_length</c>）；越界检查 <c>(ulong)i &gt;= (ulong)(len &amp; 0xFFFFFFFF)</c>
    /// 去掉掩码之后才对得上 <c>(uint)i &gt;= (uint)arr.Length</c>。
    /// </summary>
    private SemanticExpression? TryNonNegativeZeroExtension(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "&" } mask || IsFloatLike(mask))
        {
            return null;
        }

        foreach (var (value, constant) in new[] { (mask.Left, mask.Right), (mask.Right, mask.Left) })
        {
            if (TryInt64(Peel(constant, definitions), out var bits) && bits == 0xFFFFFFFFL && IsArrayLength(value, definitions, 0))
            {
                return value;
            }
        }

        return null;
    }

    /// <summary>数组长度，或已经零扩展过一次的数组长度（掩码是幂等的；装着它的局部按定义看）。</summary>
    private bool IsArrayLength(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions, int depth) =>
        depth < 4
        && Peel(expression, definitions, anywhere: true) switch
        {
            SemanticExpression.Field { Key.Name: "Length", IsStatic: false } length =>
                length.Key.DeclaringType is { Namespace: "System", Name: "Array" }
                || ManagedArrayType.RankOf(length.Key.DeclaringType.Name) >= 1,
            SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right } masked =>
                TryInt64(Peel(right, definitions, anywhere: true), out var bits) && bits == 0xFFFFFFFFL && IsArrayLength(left, definitions, depth + 1)
                || TryInt64(Peel(left, definitions, anywhere: true), out bits) && bits == 0xFFFFFFFFL && IsArrayLength(right, definitions, depth + 1),
            _ => false
        };

    /// <summary>
    /// 有符号除以 2^k。C# 的整数除法向零取整，只算术右移会把负数往负无穷取，所以负数先加 2^k - 1：
    /// <c>((x &lt; 0) ? x + (2^k - 1) : x) &gt;&gt; k</c>（ARM64 <c>add / cmp / csel lt / asr</c>，k = 1 时是 <c>cinc</c>）就是 <c>x / 2^k</c>。
    /// 判断写反（<c>x &gt;= 0 ? x : x + c</c>）一样。三处必须是同一个值，加的常数正好是 2^k - 1。
    /// 被除数是 32 位整数时商按它的类型（它的商必在 int 范围里），加宽成 64 位做的移位也是这一次除法。
    /// </summary>
    private SemanticExpression? TryPowerOfTwoQuotient(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: ">>" } shift
            || IsFloatLike(shift)
            || !TryInt64(Peel(shift.Right, definitions), out var amount)
            || amount is < 1 or > 30
            || Peel(shift.Left, definitions) is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            })
        {
            return null;
        }

        (SemanticExpression? negative, SemanticExpression? biased, SemanticExpression? plain) = Peel(condition, definitions) switch
        {
            SemanticExpression.Binary { Operator: "<", Left: var tested, Right: var zero }
                when TryInt64(Peel(zero, definitions), out var bound) && bound == 0 => (tested, whenTrue, whenFalse),
            SemanticExpression.Binary { Operator: ">=", Left: var tested, Right: var zero }
                when TryInt64(Peel(zero, definitions), out var bound) && bound == 0 => (tested, whenFalse, whenTrue),
            _ => (null, null, null)
        };
        if (negative is null
            || Peel(biased!, definitions) is not SemanticExpression.Binary { Operator: "+" } sum
            || !Same(plain!, negative, definitions))
        {
            return null;
        }

        var bias = (1L << (int)amount) - 1;
        var biasedRight = TryInt64(Peel(sum.Right, definitions), out var right) && right == bias && Same(sum.Left, negative, definitions);
        var biasedLeft = TryInt64(Peel(sum.Left, definitions), out var left) && left == bias && Same(sum.Right, negative, definitions);
        if (!biasedRight && !biasedLeft)
        {
            return null;
        }

        var dividend = Peel(negative, definitions);
        var type = dividend.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } narrow ? narrow : expression.Type;
        return new SemanticExpression.Binary(
            "/",
            dividend,
            new SemanticExpression.Constant(1L << (int)amount, type, expression.Evidence),
            type,
            expression.Evidence);
    }

    /// <summary>
    /// <c>x &amp; ~(x &gt;&gt; 31)</c>：算术右移把符号位铺满，取反做掩码，负数清成 0、非负不变——<c>Math.Max(x, 0)</c>
    /// （clang 对 smax(x, 0) 的写法 <c>bic w, w, w, asr #31</c>）；不取反（<c>x &amp; (x &gt;&gt; 31)</c>）是 <c>Math.Min(x, 0)</c>。
    /// 64 位是 <c>&gt;&gt; 63</c>。两处必须是同一个值。
    /// </summary>
    private SemanticExpression? TrySignClamp(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "&" } mask || IsFloatLike(mask))
        {
            return null;
        }

        foreach (var (value, sign) in new[] { (mask.Left, mask.Right), (mask.Right, mask.Left) })
        {
            var peeled = Peel(sign, definitions);
            var inverted = TryBitwiseNot(peeled, out var operand);
            if (!TryShift(inverted ? operand : peeled, definitions, out var shifted, out var amount, out var arithmetic)
                || !arithmetic
                || amount is not (31 or 63)
                || !Same(shifted, value, definitions))
            {
                continue;
            }

            var clamped = Peel(value, definitions);
            var type = clamped.Type is TypeConstraint.Integer { Width: 32 or 64, Signedness: Signedness.Signed } integer
                && integer.Width == (amount == 31 ? 32 : 64)
                    ? clamped.Type
                    : new TypeConstraint.Integer(amount == 31 ? 32 : 64, Signedness.Signed, expression.Evidence);
            var name = inverted ? "Max" : "Min";
            return new SemanticExpression.Call(
                new Model.MethodKey(new Model.TypeKey(_coreLib, "System", "Math"), name),
                name,
                null,
                [clamped, new SemanticExpression.Constant(0L, type, expression.Evidence)],
                CallDispatch.Direct,
                type,
                expression.Evidence);
        }

        return null;
    }

    /// <summary>
    /// <c>and wN, wM, #0xfffffffe</c> 在语义层是 <c>truncate(4294967294)</c>。
    /// 低 32 位按有符号读是 <c>-2</c>，不是那个放不进 <c>int</c> 的长整数。
    /// 截断宽度跟目标整数类型走，不绑某条对齐检查。
    /// </summary>
    private static SemanticExpression? TryTruncatedConstant(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Unary
            {
                Operator: "truncate" or "sign_extend" or "zero_extend",
                Operand: SemanticExpression.Constant constant,
                Type: TypeConstraint.Integer integer
            } unary
            || integer.Width is < 1 or > 64
            || !SemanticConstants.TryInt64(constant, out var raw))
        {
            return null;
        }

        var signed = unary.Operator switch
        {
            "zero_extend" => false,
            "sign_extend" => true,
            _ => integer.Signedness != Signedness.Unsigned
        };
        return new SemanticExpression.Constant(
            SemanticConstants.LowBits(raw, integer.Width, signed),
            integer,
            unary.Evidence);
    }

    /// <summary>
    /// <c>(int)(x &amp; 0xffffffff00000000)</c> 的低 32 位是 0。
    /// 9–16 字节整数结构体的高寄存器常被清掉这一段，字段就是 0。
    /// </summary>
    private static SemanticExpression? TryTruncatedMaskedZero(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Unary
            {
                Operator: "truncate",
                Type: TypeConstraint.Integer integer
            } unary
            || integer.Width is < 1 or > 64)
        {
            return null;
        }

        var operand = SemanticDefinitions.Deref(unary.Operand, definitions);
        if (operand is not SemanticExpression.Binary { Operator: "&" } masked)
        {
            return null;
        }

        long bits;
        if (SemanticConstants.TryInt64(masked.Left, out var left))
        {
            bits = left;
        }
        else if (SemanticConstants.TryInt64(masked.Right, out var right))
        {
            bits = right;
        }
        else
        {
            return null;
        }

        var slice = integer.Width >= 64 ? ulong.MaxValue : (1UL << integer.Width) - 1;
        if ((unchecked((ulong)bits) & slice) != 0)
        {
            return null;
        }

        return new SemanticExpression.Constant(0, integer, unary.Evidence);
    }

    /// <summary>
    /// <c>(int)(a | (b &lt;&lt; 32))</c> 是 a 的低 32 位，<c>(int)((a | (b &lt;&lt; 32)) &gt;&gt; 32)</c>
    /// 是 b 的低 32 位。a 必须是零扩展的 32 位值，高半才不会混进来。
    /// 9–16 字节整数结构体的低寄存器就是这样拼的，2020–6000 都一样。
    /// </summary>
    private SemanticExpression? TryTruncatedRegisterPair(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int? frozen)
    {
        if (expression is not SemanticExpression.Unary
            {
                Operator: "truncate",
                Type: TypeConstraint.Integer { Width: <= 32 } integer
            } unary)
        {
            return null;
        }

        var operand = Peel(unary.Operand, definitions, frozen);
        // b << 32 的低 32 位是 0，所以低半永远是 a 的低 32 位。
        if (TryLowHighPair(operand, definitions, frozen, out var low, out _))
        {
            return NarrowToWidth(Peel(low, definitions, frozen), integer, unary.Evidence);
        }

        if (operand is SemanticExpression.Binary { Operator: ">>" or ">>u", Right: var amount } shift
            && SemanticConstants.TryInt64(amount, out var bits)
            && bits == 32
            && TryLowHighPair(Peel(shift.Left, definitions, frozen), definitions, frozen, out low, out var high)
            && IsZeroExtended32(low, definitions, frozen))
        {
            return NarrowToWidth(Peel(high, definitions, frozen), integer, unary.Evidence);
        }

        return null;
    }

    private bool TryLowHighPair(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int? frozen,
        out SemanticExpression low,
        out SemanticExpression high)
    {
        low = high = null!;
        if (expression is not SemanticExpression.Binary { Operator: "|" } pair)
        {
            return false;
        }

        var left = Meaningful(pair.Left, definitions, frozen);
        var right = Meaningful(pair.Right, definitions, frozen);
        if (ShiftedBy32(right) is { } rightShift)
        {
            low = left;
            high = rightShift;
            return true;
        }

        if (ShiftedBy32(left) is { } leftShift)
        {
            low = right;
            high = leftShift;
            return true;
        }

        return false;
    }

    /// <summary>
    /// <c>x = x</c> 以外只写过一次时，那一次就是这颗局部的值。
    /// 循环回边常把同一寄存器再赋给自己，不能因此丢掉 <c>y &lt;&lt; 32</c>。
    /// </summary>
    private SemanticExpression Meaningful(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int? frozen)
    {
        var peeled = Peel(expression, definitions, frozen);
        if (peeled is not SemanticExpression.Local local
            || t_assigns is null
            || !t_assigns.TryGetValue(local.Id, out var values))
        {
            return peeled;
        }

        SemanticExpression? meaningful = null;
        foreach (var value in values)
        {
            if (value is SemanticExpression.Local { Id: var id } && id == local.Id)
            {
                continue;
            }

            if (meaningful is not null)
            {
                return peeled;
            }

            meaningful = value;
        }

        return meaningful is null ? peeled : Peel(meaningful, definitions, frozen);
    }

    private static SemanticExpression? ShiftedBy32(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Binary { Operator: "<<" or "<<u", Right: var amount } shift
            && SemanticConstants.TryInt64(amount, out var bits)
            && bits == 32)
        {
            return shift.Left;
        }

        return null;
    }

    private bool IsZeroExtended32(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int? frozen)
    {
        var peeled = Peel(expression, definitions, frozen);
        if (peeled.Type is TypeConstraint.Integer { Width: <= 32 })
        {
            return true;
        }

        if (peeled is SemanticExpression.Unary
            {
                Operator: "truncate" or "zero_extend",
                Type: TypeConstraint.Integer { Width: <= 32 }
            })
        {
            return true;
        }

        return peeled is SemanticExpression.Local local && StaysWithin32(local.Id, []);
    }

    /// <summary>
    /// 从 32 位值起步，之后只做 <c>i = i + 常数</c> 或拷贝。高 32 位保持 0。
    /// </summary>
    private bool StaysWithin32(int id, HashSet<int> seen)
    {
        if (!seen.Add(id) || t_assigns is null || !t_assigns.TryGetValue(id, out var values))
        {
            return false;
        }

        var any = false;
        foreach (var value in values)
        {
            if (value is SemanticExpression.Local { Id: var copy } && copy == id)
            {
                continue;
            }

            any = true;
            if (value.Type is TypeConstraint.Integer { Width: <= 32 })
            {
                continue;
            }

            if (value is SemanticExpression.Local other && StaysWithin32(other.Id, seen))
            {
                continue;
            }

            if (value is SemanticExpression.Binary { Operator: "+" or "+u", Left: var left, Right: var right }
                && (IsSelfOrNarrow(left, id, seen) && IsSelfOrNarrow(right, id, seen)))
            {
                continue;
            }

            return false;
        }

        return any;
    }

    private bool IsSelfOrNarrow(SemanticExpression expression, int id, HashSet<int> seen)
    {
        if (expression is SemanticExpression.Local { Id: var local } && local == id)
        {
            return true;
        }

        if (expression is SemanticExpression.Constant)
        {
            return true;
        }

        if (expression.Type is TypeConstraint.Integer { Width: <= 32 })
        {
            return true;
        }

        return expression is SemanticExpression.Local other && StaysWithin32(other.Id, seen);
    }

    private static SemanticExpression NarrowToWidth(
        SemanticExpression value,
        TypeConstraint.Integer target,
        EvidenceSet evidence)
    {
        var peeled = value;
        if (peeled.Type is TypeConstraint.Integer { Width: var width } && width == target.Width)
        {
            return peeled;
        }

        return new SemanticExpression.Unary("truncate", peeled, target, evidence);
    }

    /// <summary>
    /// <c>(x &amp; ~((1 &lt;&lt; k) - 1)) == 0</c> 就是 <c>(uint)x &lt; (1 &lt;&lt; k)</c>。
    /// il2cpp 用它做常量下标的越界检查（<c>index 1</c> 是 <c>&amp; -2</c>）。
    /// 负数的高位是 1，无符号比较才和按位与一致。
    /// </summary>
    private static SemanticExpression? TryLowBitsRange(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" } compare)
        {
            return null;
        }

        SemanticExpression value;
        if (compare.Left is SemanticExpression.Binary { Operator: "&" } masked
            && SemanticConstants.TryInt64(compare.Right, out var zero)
            && zero == 0)
        {
            value = masked;
        }
        else if (compare.Right is SemanticExpression.Binary { Operator: "&" } maskedRight
            && SemanticConstants.TryInt64(compare.Left, out var zeroLeft)
            && zeroLeft == 0)
        {
            value = maskedRight;
        }
        else
        {
            return null;
        }

        var and = (SemanticExpression.Binary)value;
        SemanticExpression operand;
        long mask;
        if (SemanticConstants.TryInt64(and.Right, out mask))
        {
            operand = and.Left;
        }
        else if (SemanticConstants.TryInt64(and.Left, out mask))
        {
            operand = and.Right;
        }
        else
        {
            return null;
        }

        var bits = unchecked((ulong)mask);
        var cleared = System.Numerics.BitOperations.TrailingZeroCount(bits);
        if (cleared is <= 0 or >= 63)
        {
            return null;
        }

        var rest = bits >> cleared;
        if (rest != ulong.MaxValue >> cleared)
        {
            return null;
        }

        var evidence = compare.Evidence;
        var limit = 1L << cleared;
        return new SemanticExpression.Binary(
            "<",
            new SemanticExpression.Unary(
                "uint_convert",
                operand,
                new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
                evidence),
            new SemanticExpression.Constant(
                limit,
                new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
                evidence),
            compare.Type,
            evidence);
    }

    /// <summary>
    /// <c>arr[len - 1]</c> 在元素宽为 2 的幂时，clang 发
    /// <c>add xd, #-1&lt;&lt;32, xlen, lsl #32</c> 再 <c>asr #(32-k)</c>。
    /// 低 k 位就是 <c>(len - 1) &lt;&lt; k</c> 的字节偏移。布局与移位跟 Unity 版本无关。
    /// </summary>
    private static SemanticExpression? TryLastElementByteOffset(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: ">>" or ">>u" } shift
            || !SemanticConstants.TryInt64(shift.Right, out var asr)
            || asr is < 28 or > 32
            || shift.Left is not SemanticExpression.Binary { Operator: "+" } sum
            || (!TryHighWordMinusOne(sum.Left, sum.Right, out var length)
                && !TryHighWordMinusOne(sum.Right, sum.Left, out length)))
        {
            return null;
        }

        var scale = 32 - (int)asr;
        var evidence = shift.Evidence;
        var decremented = new SemanticExpression.Binary(
            "-",
            length,
            new SemanticExpression.Constant(
                1L,
                new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                evidence),
            shift.Type,
            evidence);
        if (scale == 0)
        {
            return decremented;
        }

        return new SemanticExpression.Binary(
            "<<",
            decremented,
            new SemanticExpression.Constant(
                (long)scale,
                new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                evidence),
            shift.Type,
            evidence);
    }

    /// <summary>
    /// clang 在高 32 位上做 32 位运算再一次移回：<c>lsl #32</c> 后的加减常数（<c>c &lt;&lt; 32</c>）只动高字，
    /// <c>asr #(32-k)</c> 把高字符号扩展回来再乘 2^k。所以 <c>((x &lt;&lt; 32) + (c &lt;&lt; 32)) &gt;&gt; (32-k)</c> 就是
    /// <c>(long)(int)(x + c) &lt;&lt; k</c>（<c>arr[len - 2]</c> 的字节偏移、<c>(long)(int)x</c> 本身），逻辑右移对应零扩展。
    /// 高字里的加减只取两边的低 32 位（模 2^32），所以按 32 位算。外面套着 64 位到 64 位的转换也一样。
    /// <see cref="TryLastElementByteOffset"/> 认过的（常数恰为 <c>-1 &lt;&lt; 32</c>）不在这里。
    /// </summary>
    private static SemanticExpression? TryHighWordShift(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: ">>" or ">>u", Type: TypeConstraint.Integer { Width: 64 } } shift
            || !SemanticConstants.TryInt64(shift.Right, out var amount)
            || amount is < 1 or > 32
            || HighWord(PeelWideCast(shift.Left)) is not { } low)
        {
            return null;
        }

        var evidence = shift.Evidence;
        var extended = new SemanticExpression.Unary(
            shift.Operator == ">>" ? "sign_extend" : "zero_extend",
            low,
            new TypeConstraint.Integer(64, shift.Operator == ">>" ? Signedness.Signed : Signedness.Unsigned, evidence),
            evidence);
        return amount == 32
            ? extended
            : new SemanticExpression.Binary(
                "<<",
                extended,
                new SemanticExpression.Constant(32 - (int)amount, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                shift.Type,
                evidence);
    }

    /// <summary>
    /// 高字上的有符号比较：<c>(x &lt;&lt; 32) &gt;= 1</c> 就是 <c>(int)x &gt;= 1</c>。高字值是 <c>(int)x · 2^32</c>，
    /// 和常数 c 比等价于 <c>(int)x</c> 和 c / 2^32 按方向取整后比（&gt;= / &lt; 取上整，&gt; / &lt;= 取下整；相等只在整除时）。
    /// 无符号比较不收（负数的次序不同）。
    /// </summary>
    private static SemanticExpression? TryHighWordCompare(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" } compare
            || compare.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || compare.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || HighWord(PeelWideCast(compare.Left)) is not { } low
            || compare.Right is not SemanticExpression.Constant
            || !SemanticConstants.TryInt64(compare.Right, out var bound))
        {
            return null;
        }

        var floor = bound >> 32;
        var exact = (bound & 0xFFFFFFFFL) == 0;
        long? scaled = compare.Operator switch
        {
            ">=" or "<" => exact ? floor : floor + 1,
            ">" or "<=" => floor,
            _ => exact ? floor : null
        };
        if (scaled is not { } limit || limit is < int.MinValue or > int.MaxValue)
        {
            return null;
        }

        var evidence = compare.Evidence;
        return compare with
        {
            Left = low,
            Right = new SemanticExpression.Constant((int)limit, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)
        };
    }

    /// <summary>
    /// 高字表达式的 32 位本体：<c>x &lt;&lt; 32</c> 是 <c>(int)x</c>，<c>h + (c &lt;&lt; 32)</c> / <c>h - (c &lt;&lt; 32)</c> / 两个高字相加减
    /// 是本体的 32 位加减。不是这种形状时为空。
    /// </summary>
    private static SemanticExpression? HighWord(SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
                when SemanticConstants.TryInt64(shift.Right, out var bits) && bits == 32:
                return Low32(shift.Left);
            case SemanticExpression.Binary { Operator: "+" or "-" } sum:
            {
                var left = HighWord(PeelWideCast(sum.Left)) ?? HighConstant(sum.Left);
                var right = HighWord(PeelWideCast(sum.Right)) ?? HighConstant(sum.Right);
                if (left is null || right is null
                    || left is SemanticExpression.Constant && right is SemanticExpression.Constant)
                {
                    return null;
                }

                // `h + (-2 << 32)` 写成 `x - 2`。
                var negated = right is SemanticExpression.Constant { Value: int addend } && addend is < 0 and > int.MinValue;
                return new SemanticExpression.Binary(
                    negated ? (sum.Operator == "+" ? "-" : "+") : sum.Operator,
                    left,
                    negated ? ((SemanticExpression.Constant)right) with { Value = -(int)((SemanticExpression.Constant)right).Value! } : right,
                    new TypeConstraint.Integer(32, Signedness.Signed, sum.Evidence),
                    sum.Evidence);
            }

            default:
                return null;
        }
    }

    /// <summary>低 32 位全零的 64 位常数 <c>c &lt;&lt; 32</c>：它的高字 c。</summary>
    private static SemanticExpression? HighConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant
        && SemanticConstants.TryInt64(expression, out var value)
        && (value & 0xFFFFFFFFL) == 0
            ? new SemanticExpression.Constant(
                (int)(value >> 32),
                new TypeConstraint.Integer(32, Signedness.Signed, expression.Evidence),
                expression.Evidence)
            : null;

    private static SemanticExpression Low32(SemanticExpression value) =>
        value.Type is TypeConstraint.Integer { Width: <= 32 } && value.Type is not TypeConstraint.Integer { Width: 1 }
            ? value
            : new SemanticExpression.Unary(
                "truncate",
                value,
                new TypeConstraint.Integer(32, Signedness.Signed, value.Evidence),
                value.Evidence);

    /// <summary>64 位到 64 位的转换（<c>(long)(…)</c>）不改位。</summary>
    private static SemanticExpression PeelWideCast(SemanticExpression expression) =>
        expression is SemanticExpression.Unary
        {
            Operator: "cast" or "int_convert" or "uint_convert" or "sign_extend" or "zero_extend",
            Type: TypeConstraint.Integer { Width: 64 },
            Operand: { Type: TypeConstraint.Integer { Width: 64 } } inner
        }
            ? inner
            : expression;

    private static bool TryHighWordMinusOne(
        SemanticExpression constantSide,
        SemanticExpression shiftedLength,
        out SemanticExpression length)
    {
        length = null!;
        if (!SemanticConstants.TryInt64(constantSide, out var constant)
            || constant != -1L << 32
            || shiftedLength is not SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
            || !SemanticConstants.TryInt64(shift.Right, out var bits)
            || bits != 32)
        {
            return false;
        }

        length = shift.Left;
        return true;
    }

    /// <summary>
    /// <c>dup v0.2s, wn</c> / <c>dup v0.4s, wn</c> 把标量广播进 SIMD。
    /// 源码里仍是那个整数或浮点，不是一次 intrinsic。2020–6000 同一条 ISA。
    /// </summary>
    private static SemanticExpression? TrySimdDup(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "arm64.dup",
            Arguments: [var inner]
        }
            ? inner
            : null;

    /// <summary>
    /// 浮点加减 0 是空操作。整数路径的 <see cref="TryAlgebraicIdentity"/> 故意不碰 float。
    /// </summary>
    private SemanticExpression? TryFloatZeroIdentity(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary binary
            || binary.Operator is not ("+" or "+f" or "-" or "-f" or "/" or "/f")
            || !IsFloatLike(binary))
        {
            return null;
        }

        // `v = 0f; x - v` 和直接减 0f 一样。0 常常先落进局部再减。
        var left = Peel(binary.Left, definitions);
        var right = Peel(binary.Right, definitions);

        // 除法不在此列：`0f / x` 在 x 为 0 或 NaN 时是 NaN（bdg TranslateMoveAction 的 `0f / distance` 只因有 `distance > 1E-05f` 护着才恰好是 0），
        // `x / 0f` 是 ±∞ 或 NaN、不是 x（以前「右边是 0 就交出左边」对除法也生效）。
        if (binary.Operator is "/" or "/f")
        {
            return null;
        }

        // HFA 值类型与标量浮点的逐 lane 运算（如 `v +f 0.0`）保留给 HfaValuePacking 标量化，不可直接抹掉将整颗向量暴露为标量或反之。
        if ((binary.Left.Type is TypeConstraint.ManagedValue && binary.Right.Type is TypeConstraint.Float)
            || (binary.Right.Type is TypeConstraint.ManagedValue && binary.Left.Type is TypeConstraint.Float))
        {
            return null;
        }

        if (IsFloatZero(right))
        {
            return binary.Left;
        }

        if (binary.Operator is "+" or "+f" && IsFloatZero(left))
        {
            return binary.Right;
        }

        // fneg 降成 <c>0f - x</c>。源码是 <c>-x</c>，2020–6000 都是这一条。
        // x 是整颗值类型（`fneg v1.2s, v8.2s` 两条 lane 一起取反的 Vector2）时 -x 还是那颗值类型：按浮点定成标量，
        // 后面打包就把整颗向量当成 lane 0、补零成 `new Vector2(-x * s, 0f)`（tr MeleeAttack.Update 的 `-direction * moveSpeed`）。
        if (binary.Operator is "-" or "-f"
            && IsFloatZero(left)
            && !IsFloatZero(right))
        {
            var lane = binary.Right.Type is TypeConstraint.Float or TypeConstraint.ManagedValue
                ? binary.Right.Type
                : binary.Type is TypeConstraint.Float result
                    ? result
                    : new TypeConstraint.Float(32, binary.Evidence);
            return new SemanticExpression.Unary("-", binary.Right, lane, binary.Evidence);
        }

        return null;
    }

    private static bool IsFloatZero(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0f or 0d } => true,
            SemanticExpression.Constant { Value: float number } => number == 0f,
            SemanticExpression.Constant { Value: double number } => number == 0d,
            _ => false
        };

    /// <summary>
    /// C# 的 float/double 没有 <c>&lt;&lt;</c>。ARM64 把 <c>x * 2</c> 编成
    /// <c>fadd d, d</c> 或误降成 <c>lsl #1</c> 时，IR 留下 <c>x &lt;&lt; 1</c>，
    /// 发射再退化成 <c>Il2CppIntrinsics.Binary("&lt;&lt;")</c>。源码是按 2 的幂缩放。
    /// 整数下标的 <c>i &lt;&lt; k</c> 不动。
    /// </summary>
    private SemanticExpression? TryFloatScaleShift(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
            || !(IsFloatValue(Peel(shift.Left, definitions, anywhere: true)) || IsFloatValue(shift.Left))
            || !TryShiftCount(Peel(shift.Right, definitions), out var bits)
            || bits is < 1 or > 8)
        {
            return null;
        }

        var element = shift.Left.Type is TypeConstraint.Float
            ? shift.Left.Type
            : Peel(shift.Left, definitions, anywhere: true).Type is TypeConstraint.Float peeled
                ? peeled
                : new TypeConstraint.Float(32, shift.Evidence);
        return new SemanticExpression.Binary(
            "*",
            shift.Left,
            new SemanticExpression.Constant((float)(1 << bits), element, shift.Evidence),
            element,
            shift.Evidence);
    }

    private static bool IsFloatValue(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float
        || expression is SemanticExpression.Constant { Value: float or double }
        || expression is SemanticExpression.Field { Type: TypeConstraint.Float }
        || expression is SemanticExpression.Call { Type: TypeConstraint.Float };

    private static bool TryShiftCount(SemanticExpression expression, out int bits)
    {
        if (TryInt64(expression, out var integer) && integer is >= 0 and <= 31)
        {
            bits = (int)integer;
            return true;
        }

        bits = expression switch
        {
            SemanticExpression.Constant { Value: float value }
                when value is >= 0 and <= 31 && value == (int)value => (int)value,
            SemanticExpression.Constant { Value: double value }
                when value is >= 0 and <= 31 && value == (int)value => (int)value,
            _ => -1
        };
        return bits >= 0;
    }

    /// <summary>
    /// <c>ubfiz xd, xn, #lsb, #width</c> 是 <c>(xn &amp; mask) &lt;&lt; lsb</c>。
    /// il2cpp 给指针数组下标缩放时常写成 <c>ubfiz i, #3, #32</c>，源码就是
    /// <c>i &lt;&lt; 3</c>。宽度盖住 32 位索引时掩码是空操作。
    /// </summary>
    private static SemanticExpression? TryUbfizShift(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.ubfiz",
                Arguments.Length: >= 3
            } ubfiz
            || IsAddress(ubfiz.Arguments[0])
            || !TryInt64(ubfiz.Arguments[1], out var lsb)
            || !TryInt64(ubfiz.Arguments[2], out var width)
            || lsb is < 1 or > 63
            || width is < 1 or > 64)
        {
            return null;
        }

        // 仅当掩码不清除源值任何有效高位（即源值宽度 <= width，或 width >= 32 且 lsb + width >= 64）时才可折叠为纯左移，
        // 避免 `ubfiz x0, x1, #24, #8` 漏清 bits [8..39] 污染 [32..63]。
        var sourceFits = ubfiz.Arguments[0].Type is TypeConstraint.Integer { Width: > 0 and var srcWidth } && width >= srcWidth;
        if (!sourceFits && (width < 32 || width + lsb < 64))
        {
            return null;
        }

        return new SemanticExpression.Binary(
            "<<",
            ubfiz.Arguments[0],
            Integer((int)lsb, ubfiz),
            ubfiz.Type is TypeConstraint.Integer
                ? ubfiz.Type
                : new TypeConstraint.Integer(64, Signedness.Unsigned, ubfiz.Evidence),
            ubfiz.Evidence);
    }

    /// <summary>
    /// <c>((x &gt;&gt;&gt; n) &amp; 1) != 0</c> 测的就是第 n 位，写成和 <c>tbnz</c> 降层一样的 <c>(x &amp; (1 &lt;&lt; n)) != 0</c>。
    /// 只有和 0 比才可以：单看值，<c>(x &gt;&gt;&gt; n) &amp; 1</c> 是 0 / 1，<c>x &amp; (1 &lt;&lt; n)</c> 是 0 / 2^n。
    /// </summary>
    private static SemanticExpression? TryShiftedBitTest(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary
            {
                Operator: "==" or "!=",
                Left: SemanticExpression.Binary
                {
                    Operator: "&",
                    Left: SemanticExpression.Binary { Operator: ">>u", Left: var source, Right: var count },
                    Right: var mask
                } masked,
                Right: var zero
            } test
            || !TryInt64(zero, out var compared) || compared != 0
            || !TryInt64(mask, out var one) || one != 1
            || !TryInt64(count, out var bit) || bit is < 1 or > 62)
        {
            return null;
        }

        return test with
        {
            Left = masked with { Left = source, Right = UnsignedLiteral(1L << (int)bit, masked.Type, masked) }
        };
    }

    /// <summary>
    /// <c>ubfx xd, xn, #lsb, #width</c> 抽出 <c>[lsb, lsb+width)</c> 并零扩展：<c>(value &gt;&gt;&gt; lsb) &amp; mask</c>。
    /// 浮点上的 ubfx 是对位型做的，不能写成 C# 的整数移位。
    /// </summary>
    private static SemanticExpression? TryUbfx(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.ubfx",
                Arguments.Length: >= 3
            } ubfx
            || IsAddress(ubfx.Arguments[0])
            || ubfx.Arguments[0].Type is TypeConstraint.Float
            || !TryInt64(ubfx.Arguments[1], out var lsb)
            || !TryInt64(ubfx.Arguments[2], out var width)
            || lsb is < 0 or > 63
            || width is < 1 or > 64
            || lsb + width > 64)
        {
            return null;
        }

        var source = ubfx.Arguments[0];
        if (source.Type is TypeConstraint.Integer { Width: > 0 and var sourceWidth }
            && lsb == 0
            && width >= sourceWidth)
        {
            return source;
        }

        var evidence = ubfx.Evidence;
        var type = ubfx.Type is TypeConstraint.Integer
            ? ubfx.Type
            : new TypeConstraint.Integer(
                lsb + width <= 32 ? 32 : 64,
                Signedness.Unsigned,
                evidence);
        var shifted = lsb == 0
            ? source
            : new SemanticExpression.Binary(
                ">>u",
                source,
                Integer((int)lsb, ubfx),
                type,
                evidence);
        if (width == 64)
        {
            return shifted;
        }

        if (width > 63)
        {
            return null;
        }

        var mask = width == 63 ? long.MaxValue : (1L << (int)width) - 1;
        return new SemanticExpression.Binary(
            "&",
            shifted,
            UnsignedLiteral(mask, type, ubfx),
            type,
            evidence);
    }

    private static SemanticExpression UnsignedLiteral(
        long value,
        TypeConstraint type,
        SemanticExpression origin) =>
        new SemanticExpression.Constant(value, type, origin.Evidence);

    /// <summary>
    /// <c>bfi(old, src, lsb, width)</c>：把 <c>src</c> 的低 <c>width</c> 位插进
    /// <c>old</c> 的 <c>[lsb, lsb+width)</c>，其余位保留。
    /// 位域顶到寄存器边界、且不是按字节对齐的字段拼接时，就是
    /// <c>(src &lt;&lt; lsb) | (old 的低位)</c>。<c>bfi(1, n, 1, 31)</c> 即
    /// <c>(n &lt;&lt; 1) | 1</c>。字节对齐的拼接留给返回值字段拆分。
    /// </summary>
    private static SemanticExpression? TryBfi(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.bfi",
                Arguments: [var old, var source, var lsbExpression, var widthExpression]
            } bfi
            || !TryInt64(lsbExpression, out var lsb)
            || !TryInt64(widthExpression, out var width)
            || lsb is < 0 or > 63
            || width is < 1 or > 64
            || lsb + width > 64
            || (lsb % 8 == 0 && width % 8 == 0))
        {
            return null;
        }

        var register = lsb + width <= 32 ? 32 : 64;
        if (lsb + width != register)
        {
            return null;
        }

        var evidence = bfi.Evidence;
        var type = bfi.Type is TypeConstraint.Integer
            ? bfi.Type
            : new TypeConstraint.Integer(register, Signedness.Signed, evidence);
        var shiftSource = register == 64 && source.Type is not TypeConstraint.Integer { Width: 64 }
            ? new SemanticExpression.Unary("cast", source, type, evidence)
            : source;
        var shifted = lsb == 0
            ? source
            : new SemanticExpression.Binary(
                "<<",
                shiftSource,
                Integer((int)lsb, bfi),
                type,
                evidence);
        if (!TryInt64(old, out var oldBits))
        {
            if (lsb == 0)
            {
                return shifted;
            }

            var lowMask = lsb == 63 ? long.MaxValue : (1L << (int)lsb) - 1;
            return new SemanticExpression.Binary(
                "|",
                shifted,
                new SemanticExpression.Binary(
                    "&",
                    old,
                    new SemanticExpression.Constant(lowMask, type, evidence),
                    type,
                    evidence),
                type,
                evidence);
        }

        var preserved = lsb == 0 ? 0 : oldBits & ((1L << (int)lsb) - 1);
        if (preserved == 0)
        {
            return shifted;
        }

        return new SemanticExpression.Binary(
            "|",
            shifted,
            new SemanticExpression.Constant(preserved, type, evidence),
            type,
            evidence);
    }

    /// <summary>
    /// <c>bic a, a</c> / <c>a &amp; ~a</c> 是 0。il2cpp 给数组长度对齐、清标志
    /// 时常写出这个形状；源码就是 <c>0</c>。带立即数的 <c>bic a, #m</c> 是
    /// <c>a &amp; ~m</c>，2020–6000 同一条 ISA。
    /// </summary>
    /// <summary>
    /// 统一折叠 ARM64 取反源操作数逻辑指令（<c>bic</c>/<c>bics</c>/<c>orn</c>/<c>eon</c>/<c>mvn</c>）及其全部桶形移位/循环右移修饰符
    /// （<c>.lslN</c>、<c>.lsrN</c>、<c>.asrN</c>、<c>.rorN</c>）：例如 <c>arm64.bic.ror24(a, b)</c> 还原为
    /// <c>a &amp; ~((b &gt;&gt;u 24) | (b &lt;&lt; 8))</c>，<c>bic a, a</c>（无移位）还原为 <c>0</c>。
    /// </summary>
    private SemanticExpression? TryBitClear(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: var intrinsicName, Arguments: var args } intrinsic
            && TryParseNegatedLogicalIntrinsic(intrinsicName, out var logicalOp, out var isUnaryMvn, out var shiftKind, out var shiftAmount)
            && (isUnaryMvn ? args.Length == 1 : args.Length == 2))
        {
            var left = isUnaryMvn ? null : args[0];
            var right = isUnaryMvn ? args[0] : args[1];
            if (!isUnaryMvn && shiftAmount == 0 && logicalOp == "&" && Same(left!, right, definitions))
            {
                return Integer(0, intrinsic);
            }

            var width = intrinsic.Type is TypeConstraint.Integer { Width: 32 or 64 } resInt
                ? resInt.Width
                : right.Type is TypeConstraint.Integer { Width: 32 or 64 } rhsInt
                    ? rhsInt.Width
                    : left?.Type is TypeConstraint.Integer { Width: 32 or 64 } lhsInt
                        ? lhsInt.Width
                        : shiftAmount >= 32 ? 64 : 32;
            var opType = intrinsic.Type is TypeConstraint.Integer
                ? intrinsic.Type
                : new TypeConstraint.Integer(width, Signedness.Signed, intrinsic.Evidence);
            var shiftCountType = new TypeConstraint.Integer(32, Signedness.Signed, intrinsic.Evidence);

            var shiftedRight = right;
            if (shiftAmount > 0 && shiftAmount < width)
            {
                shiftedRight = shiftKind switch
                {
                    "lsl" => new SemanticExpression.Binary(
                        "<<",
                        right,
                        new SemanticExpression.Constant(shiftAmount, shiftCountType, intrinsic.Evidence),
                        opType,
                        intrinsic.Evidence),
                    "lsr" => new SemanticExpression.Binary(
                        ">>u",
                        right,
                        new SemanticExpression.Constant(shiftAmount, shiftCountType, intrinsic.Evidence),
                        opType,
                        intrinsic.Evidence),
                    "asr" => new SemanticExpression.Binary(
                        ">>",
                        right,
                        new SemanticExpression.Constant(shiftAmount, shiftCountType, intrinsic.Evidence),
                        opType,
                        intrinsic.Evidence),
                    "ror" => new SemanticExpression.Binary(
                        "|",
                        new SemanticExpression.Binary(
                            ">>u",
                            right,
                            new SemanticExpression.Constant(shiftAmount, shiftCountType, intrinsic.Evidence),
                            opType,
                            intrinsic.Evidence),
                        new SemanticExpression.Binary(
                            "<<",
                            right,
                            new SemanticExpression.Constant(width - shiftAmount, shiftCountType, intrinsic.Evidence),
                            opType,
                            intrinsic.Evidence),
                        opType,
                        intrinsic.Evidence),
                    _ => default!
                };
                if (shiftedRight is null)
                {
                    return null;
                }
            }
            else if (shiftKind.Length > 0 && shiftAmount != 0)
            {
                return null;
            }

            SemanticExpression invertedRight;
            if (shiftAmount == 0 && TryInt64(Peel(shiftedRight, definitions), out var mask))
            {
                var constType = intrinsic.Type is TypeConstraint.Integer
                    ? intrinsic.Type
                    : new TypeConstraint.Integer(mask is >= int.MinValue and <= uint.MaxValue ? 32 : 64, Signedness.Unsigned, intrinsic.Evidence);
                opType = constType;
                invertedRight = new SemanticExpression.Unary(
                    "~",
                    new SemanticExpression.Constant(mask, constType, intrinsic.Evidence),
                    constType,
                    intrinsic.Evidence);
            }
            else
            {
                var notType = shiftedRight.Type is TypeConstraint.Integer ? shiftedRight.Type : opType;
                invertedRight = new SemanticExpression.Unary("~", shiftedRight, notType, intrinsic.Evidence);
            }

            return isUnaryMvn
                ? invertedRight with { Type = opType }
                : new SemanticExpression.Binary(logicalOp, left!, invertedRight, opType, intrinsic.Evidence);
        }

        if (expression is SemanticExpression.Binary { Operator: "&" } and)
        {
            if (TryBitwiseNot(and.Right, out var negated)
                && Same(and.Left, negated, definitions))
            {
                return Integer(0, and);
            }

            if (TryBitwiseNot(and.Left, out negated)
                && Same(and.Right, negated, definitions))
            {
                return Integer(0, and);
            }
        }

        return null;
    }

    private static bool TryParseNegatedLogicalIntrinsic(
        string name,
        out string logicalOperator,
        out bool isUnaryMvn,
        out string shiftKind,
        out int shiftAmount)
    {
        logicalOperator = "";
        isUnaryMvn = false;
        shiftKind = "";
        shiftAmount = 0;
        if (!name.StartsWith("arm64.", StringComparison.Ordinal))
        {
            return false;
        }

        var rest = name.AsSpan(6);
        var dot = rest.IndexOf('.');
        var mnemonic = dot < 0 ? rest : rest[..dot];
        switch (mnemonic)
        {
            case "bic":
            case "bics":
                logicalOperator = "&";
                break;
            case "orn":
                logicalOperator = "|";
                break;
            case "eon":
                logicalOperator = "^";
                break;
            case "mvn":
                isUnaryMvn = true;
                break;
            default:
                return false;
        }

        if (dot < 0)
        {
            return true;
        }

        var mod = rest[(dot + 1)..];
        foreach (var candidate in new[] { "lsl", "lsr", "asr", "ror" })
        {
            if (mod.StartsWith(candidate, StringComparison.Ordinal))
            {
                var digits = mod[candidate.Length..];
                if (digits.Length == 0)
                {
                    shiftKind = candidate;
                    shiftAmount = 0;
                    return true;
                }

                if (int.TryParse(digits, System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out var parsed)
                    && parsed is >= 0 and <= 63)
                {
                    shiftKind = candidate;
                    shiftAmount = parsed;
                    return true;
                }

                return false;
            }
        }

        return false;
    }

    /// <summary>
    /// 浮点的 <c>x + x</c> 就是 <c>x * 2f</c>：IEEE 754 的加倍是精确的（-0、无穷、NaN 也一样）。clang 把 <c>x * 2f</c>、<c>x / 0.5f</c>
    /// 编成 <c>fadd s0, s0, s0</c>，局部因此被读两次，内联不掉（LeanTween 缓动函数的 <c>float num = val + val;</c>、FlightScreen 的 <c>Mathf.Sin(num2 + num2)</c>）。
    /// 两侧得是同一个纯读（同一个局部 / 形参，或接收者也是这样的字段读），中间没有别的求值。整数不收：地址运算里的 <c>i + i</c> 另有识别。
    /// </summary>
    private static SemanticExpression? TryFloatDoubling(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "+" or "+f", Type: TypeConstraint.Float { Width: 32 or 64 } type } sum
        && IsPlainRead(sum.Left)
        && SemanticDefinitions.StructurallyEqual(sum.Left, sum.Right)
            ? new SemanticExpression.Binary(
                sum.Operator == "+f" ? "*f" : "*",
                sum.Left,
                new SemanticExpression.Constant(type.Width == 32 ? 2f : (object)2.0, type, sum.Evidence),
                type,
                sum.Evidence)
            : null;

    /// <summary>局部、形参，或接收者也是这样的实例 / 静态字段读：读两次和读一次是同一个值。</summary>
    private static bool IsPlainRead(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsPlainRead(receiver),
            _ => false
        };

    /// <summary>
    /// 掩码盖住了另一边在 C# 里能有的每一位：从内存 / 调用 / 形参来的 bool（按一个字节存）或无符号窄整数，与低位全 1、至少同宽的掩码
    /// 按位与就是它本身（局部看它的定义，几次赋值同形也算）。DOTween.Init 汇合后只 <c>tst w20, #0xff</c> 的那颗：两路都是
    /// <c>useSafeMode.HasValue</c>，以前写成 <c>((useSafeMode.HasValue ? 1 : 0) &amp; 255) != 0</c>。
    /// 算出来的值（运算结果）不认：寄存器里高位不一定是零，类型是推断的。
    /// </summary>
    private SemanticExpression? TryCoveredMask(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "&" } and)
        {
            return null;
        }

        var (operand, mask) = TryInt64(and.Right, out var right)
            ? (and.Left, right)
            : TryInt64(and.Left, out var left)
                ? (and.Right, left)
                : (null, 0L);
        if (operand is null)
        {
            return null;
        }

        // 局部的每次赋值都得被盖住（汇合前各路各赋一次：调用折回的 HasValue 不进单一定义表）；交给被调方按引用写的不认。
        if (operand is SemanticExpression.Local { Id: var byRef } && t_byRef?.Contains(byRef) == true)
        {
            return null;
        }

        IEnumerable<SemanticExpression> values = operand is SemanticExpression.Local local
            ? t_assigns?.GetValueOrDefault(local.Id) ?? (definitions.TryGetValue(local.Id, out var single) ? [single] : [])
            : [operand];
        var any = false;
        foreach (var assigned in values)
        {
            any = true;
            var value = SemanticDefinitions.Deref(assigned, definitions);
            if (value is not SemanticExpression.Field and not SemanticExpression.Call and not SemanticExpression.ArrayElement and not SemanticExpression.Parameter)
            {
                return null;
            }

            var bits = value.Type switch
            {
                TypeConstraint.Integer { Width: 1 } => 8,
                TypeConstraint.Integer { Width: (8 or 16 or 32) and var width, Signedness: Signedness.Unsigned } => width,
                _ => 0
            };
            var covered = bits == 0 ? 0 : (1UL << bits) - 1;
            if (bits == 0 || (unchecked((ulong)mask) & covered) != covered)
            {
                return null;
            }
        }

        return any ? operand : null;
    }

    /// <summary>
    /// <c>mvn</c> 升成 <c>0 | ~x</c>；<c>0 | y</c> / <c>y | 0</c> 就是 <c>y</c>。
    /// 不碰地址运算，避免把指针算术收成整数恒等。
    /// </summary>
    private static SemanticExpression? TryAlgebraicIdentity(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary binary
            || IsFloatLike(binary)
            || IsAddress(binary.Left)
            || IsAddress(binary.Right))
        {
            return null;
        }

        var leftZero = TryInt64(binary.Left, out var left) && left == 0;
        var rightZero = TryInt64(binary.Right, out var right) && right == 0;
        var leftOnes = TryInt64(binary.Left, out left) && left == -1;
        var rightOnes = TryInt64(binary.Right, out right) && right == -1;
        return binary.Operator switch
        {
            "|" when leftZero => binary.Right,
            "|" when rightZero => binary.Left,
            "^" when leftZero => binary.Right,
            "^" when rightZero => binary.Left,
            "&" when leftZero || rightZero => Integer(0, binary),
            "&" when leftOnes => binary.Right,
            "&" when rightOnes => binary.Left,
            _ => null
        };
    }

    /// <summary>
    /// 测符号位就是有符号比较 0。只收和 0 的 <c>==</c> / <c>!=</c>，
    /// 不把裸的 <c>x &gt;&gt; 31</c> 收掉——常数除法的符号修正还要用它当 0/1。
    /// </summary>
    private SemanticExpression? TrySignBitCompare(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary binary
            || binary.Operator is not ("==" or "!=" or "eq" or "ne"))
        {
            return null;
        }

        var equal = binary.Operator is "==" or "eq";
        SemanticExpression tested;
        if (TryInt64(Peel(binary.Right, definitions), out var right) && right == 0)
        {
            tested = binary.Left;
        }
        else if (TryInt64(Peel(binary.Left, definitions), out var left) && left == 0)
        {
            tested = binary.Right;
        }
        else
        {
            return null;
        }

        if (!TrySignBit(
                Peel(tested, definitions),
                definitions,
                out var value,
                out var setMeansNegative,
                out var signWidth)
            || !CanFoldSignBitAsInteger(value, definitions))
        {
            return null;
        }

        var negative = equal ? !setMeansNegative : setMeansNegative;
        return new SemanticExpression.Binary(
            negative ? "<" : ">=",
            value,
            Integer(0, value, signWidth),
            binary.Type,
            binary.Evidence);
    }

    /// <summary>
    /// 仅对有符号整数或未知类型做符号位比较折叠；绝不对寄存器打包的复合值类型（如 <c>Nullable&lt;int&gt;</c> 的
    /// <c>tbz x, #63</c>）、浮点或枚举折叠成整颗 <c>&gt;= 0</c>（那会破坏后续 <see cref="RegisterWordFieldFolding.BitTest"/>
    /// 按字段投影符号位的机会，并触发错误的低位截断）。
    /// </summary>
    private static bool CanFoldSignBitAsInteger(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        !IsAddress(value)
        && value.Type is TypeConstraint.Integer { Signedness: not Signedness.Unsigned } or TypeConstraint.Unknown
        && !(value is SemanticExpression.Local { Id: var id }
            && definitions.TryGetValue(id, out var defined)
            && defined.Type is TypeConstraint.ManagedValue or TypeConstraint.Float or TypeConstraint.Enum);

    /// <summary>
    /// 一个整数当 bool 用（装箱成 Boolean、写进 bool 的槽）：真值就是「不为 0」。裸的符号位提取（<c>(uint)x &gt;&gt; 31</c>、
    /// <c>(uint)~x &gt;&gt; 31</c>、<c>x &amp; 0x80000000</c>）不为 0 就是有符号比较 0（<c>x &lt; 0</c> / <c>x &gt;= 0</c>）——
    /// <see cref="TrySignBitCompare"/> 只收和 0 比的那种，这里是真值语境里的同一件事；别的写成 <c>x != 0</c>。
    /// </summary>
    internal static SemanticExpression AsBoolean(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        new IntegerStrengthFolding().AsBooleanCore(value, definitions);

    private SemanticExpression AsBooleanCore(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var boolean = new TypeConstraint.Integer(1, Signedness.Unsigned, value.Evidence);
        if (TryInt64(value, out var constant))
        {
            return new SemanticExpression.Constant(constant != 0, boolean, value.Evidence);
        }

        return TrySignBit(Peel(value, definitions), definitions, out var tested, out var setMeansNegative, out var signWidth)
            && CanFoldSignBitAsInteger(tested, definitions)
                ? new SemanticExpression.Binary(setMeansNegative ? "<" : ">=", tested, Integer(0, tested, signWidth), boolean, value.Evidence)
                : new SemanticExpression.Binary("!=", value, Integer(0, value), boolean, value.Evidence);
    }

    private bool TrySignBit(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value,
        out bool setMeansNegative,
        out int width)
    {
        value = expression;
        setMeansNegative = true;
        width = 32;
        expression = Peel(expression, definitions);
        if (expression is SemanticExpression.Binary { Operator: "&" } mask)
        {
            if (IsSignMask(mask.Right) && !TryInt64(Peel(mask.Left, definitions), out _))
            {
                width = MaskWidth(mask.Right);
                value = Materialize(mask.Left, width, definitions);
                setMeansNegative = true;
                return true;
            }

            if (IsSignMask(mask.Left) && !TryInt64(Peel(mask.Right, definitions), out _))
            {
                width = MaskWidth(mask.Left);
                value = Materialize(mask.Right, width, definitions);
                setMeansNegative = true;
                return true;
            }
        }

        if (expression is SemanticExpression.Binary { Operator: ">>u" or ">>" } shift
            && TryInt64(Peel(shift.Right, definitions), out var bits)
            && bits is 31 or 63)
        {
            width = bits == 31 ? 32 : 64;
            var operand = Peel(shift.Left, definitions);
            if (TryBitwiseNot(operand, out var inverted))
            {
                value = Materialize(inverted, width, definitions);
                setMeansNegative = false;
                return true;
            }

            value = Materialize(shift.Left, width, definitions);
            setMeansNegative = true;
            return true;
        }

        return false;
    }

    private static int MaskWidth(SemanticExpression mask) =>
        TryInt64(mask, out var bitsValue) && bitsValue == (1L << 31) ? 32 : 64;

    /// <summary>
    /// 比较里真正要写的操作数。<see cref="Peel"/> 是用来认形状的，它会一路穿到局部的定义；
    /// 定义若是调用 / 分配 / 访存这类有副作用或有开销的表达式，代进比较就等于把它求值两遍
    /// （<c>num = text.IndexOf(…)</c> 之后又 <c>if (text.IndexOf(…) &lt; 0)</c>）。这里只穿过
    /// 拷贝、位宽转换和纯读（局部 / 形参 / 常量 / 字段），停在第一个不透明的定义上、保留那个局部。
    /// 停下来的局部若比被测的符号位宽（64 位寄存器里装着 32 位结果），补一层截断，
    /// 让 <c>&lt; 0</c> 仍然测的是第 31 位。
    /// </summary>
    private SemanticExpression Materialize(
        SemanticExpression expression,
        int width,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var visited = new HashSet<int>();
        while (true)
        {
            if (expression is SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "zero_extend" or "truncate" or "copy"
                        or "int_convert" or "uint_convert" or "cast"
                } unary)
            {
                expression = unary.Operand;
                continue;
            }

            if (expression is SemanticExpression.Local local
                && visited.Add(local.Id)
                && definitions.TryGetValue(local.Id, out var next)
                && IsTransparent(next)
                && MayForward(local.Id, next))
            {
                expression = next;
                continue;
            }

            break;
        }

        if (expression.Type is TypeConstraint.Integer { Width: var actual } && actual > width)
        {
            return new SemanticExpression.Unary(
                "truncate",
                expression,
                new TypeConstraint.Integer(width, Signedness.Signed, expression.Evidence),
                expression.Evidence);
        }

        return expression;
    }

    /// <summary>代进比较也不会多算一次副作用的表达式：局部、形参、常量、字段读，以及它们的位宽转换。</summary>
    private static bool IsTransparent(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsTransparent(receiver),
            SemanticExpression.Unary
            {
                Operator: "sign_extend" or "zero_extend" or "truncate" or "copy"
                    or "int_convert" or "uint_convert" or "cast" or "~" or "-",
                Operand: var operand
            } => IsTransparent(operand),
            _ => false
        };

    private static bool IsSignMask(SemanticExpression expression) =>
        TryInt64(expression, out var mask)
        && mask is (1L << 31) or unchecked((long)(1UL << 63));

    private static bool TryBitwiseNot(SemanticExpression expression, out SemanticExpression operand)
    {
        operand = expression;
        switch (expression)
        {
            case SemanticExpression.Unary { Operator: "~" } unary:
                operand = unary.Operand;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.mvn",
                Arguments.Length: 1
            } mvn:
                operand = mvn.Arguments[0];
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 条件已经是常数 0/1：收成直落，死臂交给可达性删掉。
    /// Class::Init 走完常留下 <c>x8 = 0; if (x8 == 0) skip; else new T + store</c>。
    /// </summary>
    private SemanticStatement FoldConstantBranch(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var condition = Rewrite(branch.Condition, definitions, ref folded);
        if (TryInt64(Peel(condition, definitions), out var taken))
        {
            folded++;
            return new SemanticStatement.Branch(
                taken != 0 ? branch.TrueBlock : branch.FalseBlock,
                branch.Evidence);
        }

        return ReferenceEquals(condition, branch.Condition)
            ? branch
            : branch with { Condition = condition };
    }

    /// <summary>
    /// 两臂都是整数字面量的运算直接求值。<c>csinc</c> 会留下 <c>1 + 1</c>，
    /// 永不成立的比较会留下 <c>0 != 0</c>——都是编译器约定，不是脚本算法。
    /// 局部若只有一次赋值且是常数，<c>x8 = 0; if (x8 == 0)</c> 也是同一类残段
    /// （Class::Init 走完之后写回的就绪旗标）。
    /// </summary>
    private SemanticExpression? TryConstantBinary(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int? frozen = null)
    {
        if (expression is not SemanticExpression.Binary binary
            || IsFloatLike(binary)
            || IsAddress(binary.Left)
            || IsAddress(binary.Right)
            || !TryInt64(Peel(binary.Left, definitions, frozen), out var left)
            || !TryInt64(Peel(binary.Right, definitions, frozen), out var right)
            || !TryEvaluateInteger(binary, left, right, out var value))
        {
            return null;
        }

        return new SemanticExpression.Constant(value, binary.Type, binary.Evidence);
    }

    private static bool TryEvaluateInteger(SemanticExpression.Binary binary, long left, long right, out long value)
    {
        value = 0;
        var unsigned = binary.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || binary.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
        var isComparison = binary.Operator is "==" or "!=" or "<" or ">" or "<=" or ">=";
        var isLogical = binary.Operator is "&&" or "||";
        var operandsFit32 = left is >= int.MinValue and <= uint.MaxValue
            && right is >= int.MinValue and <= uint.MaxValue;
        // 比较运算的结果类型 binary.Type 恒为 bool（Width=1 <= 32），绝不能用 binary.Type 决定比较宽度，
        // 否则所有 64 位 long/ulong 常量比较都会被截断成 32 位！
        var width32 = isComparison
            ? binary.Left.Type is not TypeConstraint.Integer { Width: 64 }
                && binary.Right.Type is not TypeConstraint.Integer { Width: 64 }
                && (binary.Left.Type is TypeConstraint.Integer { Width: <= 32 } || binary.Right.Type is TypeConstraint.Integer { Width: <= 32 })
                && operandsFit32
            : !isLogical && binary.Type is TypeConstraint.Integer { Width: <= 32 };
        var uLeft = width32 ? (ulong)(uint)left : unchecked((ulong)left);
        var uRight = width32 ? (ulong)(uint)right : unchecked((ulong)right);
        var sLeft = width32 ? (long)(int)left : left;
        var sRight = width32 ? (long)(int)right : right;
        switch (binary.Operator)
        {
            case "+":
                value = width32 ? (unsigned ? (long)(uint)(left + right) : (int)(left + right)) : unchecked(left + right);
                return true;
            case "-":
                value = width32 ? (unsigned ? (long)(uint)(left - right) : (int)(left - right)) : unchecked(left - right);
                return true;
            case "*":
                value = width32 ? (unsigned ? (long)(uint)(left * right) : (int)(left * right)) : unchecked(left * right);
                return true;
            case "&":
                value = width32 ? (unsigned ? (long)((uint)left & (uint)right) : (int)(left & right)) : (left & right);
                return true;
            case "|":
                value = width32 ? (unsigned ? (long)((uint)left | (uint)right) : (int)(left | right)) : (left | right);
                return true;
            case "^":
                value = width32 ? (unsigned ? (long)((uint)left ^ (uint)right) : (int)(left ^ right)) : (left ^ right);
                return true;
            case "<<":
                if (right is < 0 or > 63 || (width32 && right > 31))
                {
                    return false;
                }

                value = width32 ? (unsigned ? (long)((uint)left << (int)right) : ((int)left << (int)right)) : (left << (int)right);
                return true;
            case ">>":
                if (right is < 0 or > 63 || (width32 && right > 31))
                {
                    return false;
                }

                value = width32 ? ((int)left >> (int)right) : (left >> (int)right);
                return true;
            case ">>u":
                if (right is < 0 or > 63 || (width32 && right > 31))
                {
                    return false;
                }

                value = width32 ? (long)((uint)left >> (int)right) : (long)((ulong)left >> (int)right);
                return true;
            case "==":
                value = (unsigned ? uLeft == uRight : sLeft == sRight) ? 1 : 0;
                return true;
            case "!=":
                value = (unsigned ? uLeft != uRight : sLeft != sRight) ? 1 : 0;
                return true;
            case "<":
                value = (unsigned ? uLeft < uRight : sLeft < sRight) ? 1 : 0;
                return true;
            case ">":
                value = (unsigned ? uLeft > uRight : sLeft > sRight) ? 1 : 0;
                return true;
            case "<=":
                value = (unsigned ? uLeft <= uRight : sLeft <= sRight) ? 1 : 0;
                return true;
            case ">=":
                value = (unsigned ? uLeft >= uRight : sLeft >= sRight) ? 1 : 0;
                return true;
            case "&&":
                value = left != 0 && right != 0 ? 1 : 0;
                return true;
            case "||":
                value = left != 0 || right != 0 ? 1 : 0;
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// <c>(smull(n, M) >> s) + (product >>u 63)</c> 或 <c>+ (n >> 31)</c>，还原成 <c>n / d</c>。
    /// </summary>
    private SemanticExpression? TrySignedMagicDiv(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // SIMD 寄存器常把 smull 的 64 位积标成 float；符号修正仍是整数 >>u。
        // 不能因结果类型是 Float 就放弃，否则 leftover `>>u` 会漏出去。
        if (expression is not SemanticExpression.Binary { Operator: "+" } binary)
        {
            return null;
        }

        if (!TrySplitSignAndQuotient(
                binary.Left,
                binary.Right,
                definitions,
                out var product,
                out var dividend,
                out var shift)
            && !TrySplitSignAndQuotient(
                binary.Right,
                binary.Left,
                definitions,
                out product,
                out dividend,
                out shift))
        {
            return null;
        }

        if (!TryMagicProduct(product, definitions, out var fromProduct, out var magic)
            || !Same(fromProduct, dividend, definitions)
            || !TryRecoverDivisor(magic, shift + HighProductShift(product, definitions), signed: true, out var divisor))
        {
            return null;
        }

        return Divide(dividend, divisor, signed: true, expression);
    }

    /// <summary>
    /// 负数魔数的有符号除法：先取 64 位积的高 32 位，再加上被除数，
    /// 再 <c>asr</c>，最后用被加之前那个和的符号位做向零修正。
    /// <c>smull; lsr #32; add n; asr #k; add lsr #31</c>。2020–6000 的 clang 都是这样除以 60 / 3600。
    /// </summary>
    private SemanticExpression? TryNegativeMagicDiv(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" } binary
            || !TryAdjustedQuotient(binary.Left, binary.Right, definitions, out var sum, out var extra)
                && !TryAdjustedQuotient(binary.Right, binary.Left, definitions, out sum, out extra)
            || !TryAddedHighHalf(sum, definitions, out var dividend, out var magic))
        {
            return null;
        }

        var bits = magic & 0xFFFF_FFFFL;
        if (bits < 0x8000_0000L
            || !TryRecoverDivisor(bits, 32 + extra, signed: true, out var divisor))
        {
            return null;
        }

        return Divide(dividend, divisor, signed: true, expression);
    }

    /// <summary>
    /// 除数是负的（<c>-(j / 3)</c> 被 InstCombine 写成 <c>j / -3</c>）。魔数和移位按 Hacker's Delight 10-1（LLVM 的 SignedDivisionByConstantInfo）算回来逐位对上才算：
    /// <list type="bullet">
    /// <item>魔数为正：<c>h = 高半(n·M) - n; q = (h &gt;&gt; s) + (h &gt;&gt;&gt; 31)</c>（-3：<c>0x55555555</c>，s = 1）；</item>
    /// <item>魔数为负：<c>p = n·M; q = (p &gt;&gt; 32+s) + (p &gt;&gt;&gt; 63)</c>（-12：<c>0xD5555555</c>，s = 1）。</item>
    /// </list>
    /// </summary>
    private SemanticExpression? TryNegativeDivisorDiv(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" } binary)
        {
            return null;
        }

        if ((TryAdjustedQuotient(binary.Left, binary.Right, definitions, out var sum, out var extra)
                || TryAdjustedQuotient(binary.Right, binary.Left, definitions, out sum, out extra)
                || (extra = 0) == 0 && IsSelfSign(binary.Left, binary.Right, definitions, out sum)
                || IsSelfSign(binary.Right, binary.Left, definitions, out sum))
            && TrySubtractedHighHalf(sum, definitions, out var dividend, out var magic)
            && TryNegativeDivisor(magic, extra, out var divisor))
        {
            return Divide(dividend, divisor, signed: true, expression);
        }

        if ((TrySplitSignAndQuotient(binary.Left, binary.Right, definitions, out var product, out dividend, out var shift, signExtended: true)
                || TrySplitSignAndQuotient(binary.Right, binary.Left, definitions, out product, out dividend, out shift, signExtended: true))
            && shift >= 32
            && TryMagicProduct(product, definitions, out var fromProduct, out magic, signExtended: true)
            && magic < 0
            && Same(fromProduct, dividend, definitions)
            && TryNegativeDivisor(magic, shift - 32, out divisor))
        {
            return Divide(dividend, divisor, signed: true, expression);
        }

        return null;
    }

    /// <summary><c>h + (h &gt;&gt;&gt; 31)</c>：不用再移位的那种（s = 0）。</summary>
    private bool IsSelfSign(
        SemanticExpression maybeSum,
        SemanticExpression maybeSign,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression sum)
    {
        sum = Peel(maybeSum, definitions);
        return TryShift(maybeSign, definitions, out var signed, out var bits, out var arithmetic)
            && !arithmetic
            && bits == 31
            && Same(sum, signed, definitions);
    }

    private bool TrySubtractedHighHalf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dividend,
        out long magic)
    {
        dividend = null!;
        magic = 0;
        return Peel(expression, definitions) is SemanticExpression.Binary { Operator: "-" } difference
            && TryHighHalf(difference.Left, difference.Right, definitions, out dividend, out magic);
    }

    /// <summary>这对魔数和移位是不是某个负除数的：先按大小估出除数，再把它的魔数算出来逐位比。</summary>
    private static bool TryNegativeDivisor(long magic, int shift, out int divisor)
    {
        divisor = 0;
        var bits = unchecked((uint)magic);
        if (shift is < 0 or > 30 || bits == 0)
        {
            return false;
        }

        // 负除数的魔数是 -(2^(32+s) / |d| + 1)（模 2^32）。
        var scale = Math.Pow(2, 32 + shift);
        var estimate = Math.Round(scale / (4294967296.0 - bits));
        if (estimate is < MinDivisor or > int.MaxValue)
        {
            return false;
        }

        var candidate = -(int)estimate;
        var (expected, expectedShift) = SignedMagic(candidate);
        if (expected != unchecked((int)bits) || expectedShift != shift)
        {
            return false;
        }

        divisor = candidate;
        return true;
    }

    /// <summary>Hacker's Delight 图 10-1：32 位有符号除以常数 d（|d| ≥ 2）的魔数和移位。</summary>
    private static (int Magic, int Shift) SignedMagic(int d)
    {
        const uint two31 = 0x80000000;
        var ad = (uint)Math.Abs((long)d);
        var t = two31 + ((uint)d >> 31);
        var anc = t - 1 - t % ad;
        var p = 31;
        var q1 = two31 / anc;
        var r1 = two31 - q1 * anc;
        var q2 = two31 / ad;
        var r2 = two31 - q2 * ad;
        uint delta;
        do
        {
            p++;
            q1 *= 2;
            r1 *= 2;
            if (r1 >= anc)
            {
                q1++;
                r1 -= anc;
            }

            q2 *= 2;
            r2 *= 2;
            if (r2 >= ad)
            {
                q2++;
                r2 -= ad;
            }

            delta = ad - r2;
        }
        while (q1 < delta || q1 == delta && r1 == 0);
        var magic = unchecked((int)(q2 + 1));
        return (d < 0 ? unchecked(-magic) : magic, p - 32);
    }

    private bool TryAdjustedQuotient(
        SemanticExpression maybeShift,
        SemanticExpression maybeSign,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression sum,
        out int extra)
    {
        sum = null!;
        extra = 0;
        if (!TryShift(maybeShift, definitions, out sum, out extra, out _)
            || extra is < 1 or > 30
            || !TryShift(maybeSign, definitions, out var signSum, out var signBits, out var signArithmetic)
            || signArithmetic
            || signBits != 31
            || !Same(sum, signSum, definitions))
        {
            return false;
        }

        return true;
    }

    private bool TryAddedHighHalf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dividend,
        out long magic)
    {
        dividend = null!;
        magic = 0;
        var peeled = Peel(expression, definitions);
        SemanticExpression left;
        SemanticExpression right;
        if (peeled is SemanticExpression.Binary { Operator: "+" } binary)
        {
            left = binary.Left;
            right = binary.Right;
        }
        else if (peeled is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.add" or "ptr.add",
                Arguments.Length: >= 2
            } add)
        {
            left = add.Arguments[0];
            right = add.Arguments[1];
        }
        else
        {
            return false;
        }

        return TryHighHalf(left, right, definitions, out dividend, out magic)
            || TryHighHalf(right, left, definitions, out dividend, out magic);
    }

    private bool TryHighHalf(
        SemanticExpression maybeHigh,
        SemanticExpression maybeDividend,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dividend,
        out long magic)
    {
        dividend = null!;
        magic = 0;
        if (!TryShift(maybeHigh, definitions, out var product, out var amount, out var arithmetic)
            || arithmetic
            || amount != 32
            || !TryMagicProduct(product, definitions, out dividend, out magic, signExtended: true)
            || !Same(dividend, maybeDividend, definitions))
        {
            return false;
        }

        return true;
    }

    /// <summary>
    /// 无符号常数除法常常没有符号修正，只剩 <c>umull(n, M) >>u s</c>。
    /// </summary>
    private SemanticExpression? TryUnsignedMagicDiv(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TryShift(expression, definitions, out var product, out var shift, out var arithmetic)
            || arithmetic
            || !TryMagicProduct(product, definitions, out var dividend, out var magic)
            || !IsUnsignedProduct(product, definitions)
            || !TryRecoverDivisor(magic, shift, signed: false, out var divisor))
        {
            return null;
        }

        return Divide(dividend, divisor, signed: false, expression);
    }

    /// <summary>
    /// 64 位无符号常数除法：<c>umulh(n, M) &gt;&gt;u s</c>；魔数要 65 位时是加移修正 <c>t = umulh(n, M); q = (((n - t) &gt;&gt;u 1) + t) &gt;&gt;u (s - 1)</c>，
    /// 它等于 ⌊n·(2^64 + M) / 2^(64+s)⌋（⌊(n + t) / 2^s⌋ 与 t = ⌊n·M / 2^64⌋ 嵌套的整除可以合并）。
    /// 按 Granlund–Montgomery 定理 4.2 逐位证，不按误差估：总移位 k、魔数 m、被除数有效位数 N（零扩展的 32 位值是 32，否则 64），
    /// 取 d = ⌈2^k / m⌉，2^k ≤ m·d ≤ 2^k + 2^(k−N) 成立时对所有 0 ≤ n &lt; 2^N 都有 ⌊n·m / 2^k⌋ = ⌊n / d⌋——式子就是这个除法，与源码怎么写无关。
    /// 以前只认 32 位的 umull、64 位有符号的 smulh：game_10 LiveEventSystem.GetCurrentDayIndex 的 <c>umulh(num, 0xC22E450672894AB7) &gt;&gt;u 16</c>
    /// （<c>num / 86400</c>，num 已知为正，clang 用无符号除）留成了残留。
    /// </summary>
    private SemanticExpression? TryWideUnsignedMagicDiv(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var amount = 0;
        var value = Peel(expression, definitions);
        if (TryShift(expression, definitions, out var shifted, out var shift, out var arithmetic))
        {
            if (arithmetic)
            {
                return null;
            }

            value = shifted;
            amount = shift;
        }

        // 直接取高半：k = 64 + 移位；也覆盖预移位形 `umulh(n >>u pre, M) >>u post`（Hacker's Delight 10-8：
        // 偶数除数 d = 2^pre * d_odd 先对被除数逻辑右移 pre 位再乘奇数魔数，⌊⌊n / 2^pre⌋ / d_odd⌋ = ⌊n / (2^pre · d_odd)⌋）。
        if (TryWideMagicProduct(value, definitions, out var dividend, out var magic))
        {
            if (TryShift(dividend, definitions, out var unshifted, out var preShift, out var preArithmetic)
                && !preArithmetic
                && preShift is > 0 and < 64
                && WideQuotient(unshifted, magic, 64 + amount, expression, definitions, preShift) is { } preShifted)
            {
                return preShifted;
            }

            return WideQuotient(dividend, magic, 64 + amount, expression, definitions);
        }

        // 加移修正：((n - t) >>u 1) + t，t = umulh(n, M)；有效魔数 2^64 + M，k = 64 + 1 + 移位。
        if (value is SemanticExpression.Binary { Operator: "+" } sum
            && (TryRoundUpHalf(sum.Left, sum.Right, definitions, out dividend, out magic)
                || TryRoundUpHalf(sum.Right, sum.Left, definitions, out dividend, out magic)))
        {
            return WideQuotient(dividend, (System.Numerics.BigInteger.One << 64) + magic, 65 + amount, expression, definitions);
        }

        return null;
    }

    /// <summary>
    /// 64 位有符号常数除法（LLVM 按 Hacker's Delight 10-1 生成）：H = <c>smulh(n, M)</c>（魔数为负、除数为正时是 <c>n + smulh(n, M)</c>），
    /// Q = <c>H &gt;&gt; s</c>（s 可以是 0），商 = <c>Q + (Q &gt;&gt;&gt; 63)</c>（符号位修正也可以取 H 的，同号）。按候选除数把魔数和移位重算一遍、逐位对上
    /// （含「要不要加 n」）才算，不按误差估。game_10 LevelChestFormula 的 <c>/ 9</c>（s = 0）、WeaponArmoryFormula 的 <c>/ 100</c>（加 n 的那种）。
    /// Q 用逻辑右移（<c>lsr</c>）时只在结果截成 ≤ 32 位里认：那时与算术右移的低 32 位相同（<paramref name="truncated"/>）。
    /// </summary>
    private SemanticExpression? TrySignedWideMagicDiv(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool truncated = false)
    {
        if (Peel(expression, definitions) is not SemanticExpression.Binary { Operator: "+" } sum)
        {
            return null;
        }

        foreach (var (quotientSide, signSide) in new[] { (sum.Left, sum.Right), (sum.Right, sum.Left) })
        {
            if (!TryShift(signSide, definitions, out var signOf, out var signShift, out var signArithmetic)
                || signArithmetic
                || signShift != 63)
            {
                continue;
            }

            // Q = H >> s，或 s = 0 时 Q 就是 H。
            var effectiveTruncated = truncated || sum.Type is TypeConstraint.Integer { Width: <= 32 };
            var high = Peel(quotientSide, definitions);
            var shift = 0;
            if (TryShift(quotientSide, definitions, out var shifted, out var amount, out var arithmetic))
            {
                // 逻辑右移只在与算术右移相同的时候认：结果截成 ≤ 32 位，或被移的值证得出非负（区间分析）。
                if (!arithmetic
                    && !(effectiveTruncated && amount <= 32)
                    && !(ValueRange(shifted, definitions, 0) is { } range && range.Min >= 0))
                {
                    continue;
                }

                high = shifted;
                shift = amount;
            }

            if (!Same(signOf, high, definitions) && !Same(signOf, Peel(quotientSide, definitions), definitions)
                || !TrySignedHigh(high, definitions, out var dividend, out var magic, out var adjustment)
                || SignedWideDivisor(magic, shift, adjustment) is not { } divisor)
            {
                continue;
            }

            var type = dividend.Type is TypeConstraint.Integer { Width: 64 } ? dividend.Type : new TypeConstraint.Integer(64, Signedness.Signed, expression.Evidence);
            return new SemanticExpression.Binary(
                "/",
                dividend,
                new SemanticExpression.Constant(divisor, type, expression.Evidence),
                expression.Type is TypeConstraint.Integer ? expression.Type : type,
                expression.Evidence);
        }

        return null;
    }

    /// <summary>
    /// 整数值的区间（闭区间，按数学整数算，超出 64 位有符号范围就当不知道）：常量、按类型宽度的形参 / 没有单一定义的局部、加减乘、按常数右移、
    /// 符号 / 零扩展、<c>Math.Max</c> / <c>Math.Min</c>、选择，以及乘高半——<c>smulh(n, M)</c> 与 <c>n + smulh(n, M)</c> 都是 n 的单调函数
    /// ⌊n·m / 2^64⌋，按端点算（不拆成两项，否则丢掉 n 的相关性）。只用来证「这颗值非负」之类的事实，证不出为 null。
    /// </summary>
    private (System.Numerics.BigInteger Min, System.Numerics.BigInteger Max)? ValueRange(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 12)
        {
            return null;
        }

        // 只判值的性质：单赋值局部在哪里都持有定义的值（anywhere），不必证明定义在这里还能照抄。
        var peeled = Peel(expression, definitions, anywhere: true);
        (System.Numerics.BigInteger, System.Numerics.BigInteger)? result = peeled switch
        {
            SemanticExpression.Constant when SemanticConstants.TryInt64(peeled, out var constant) => (constant, constant),
            SemanticExpression.Local or SemanticExpression.Parameter => TypeRange(peeled.Type),
            SemanticExpression.Unary { Operator: "sign_extend" or "cast" or "int_convert" or "uint_convert" or "truncate", Type: var castType, Operand: var operand } =>
                CastRange(ValueRange(operand, definitions, depth + 1) ?? TypeRange(operand.Type), castType),
            SemanticExpression.Unary { Operator: "zero_extend", Type: var castType, Operand: var operand } =>
                CastRange(
                    ValueRange(operand, definitions, depth + 1) is { } inner && inner.Min >= 0
                        ? inner
                        : UnsignedRange(operand.Type),
                    castType),
            SemanticExpression.Binary { Operator: "+" } plus when HighProductOf(plus, definitions) is var (dividend, magic) && dividend is not null =>
                MonotoneHigh(ValueRange(dividend, definitions, depth + 1), (System.Numerics.BigInteger.One << 64) + magic),
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } =>
                Combine(ValueRange(left, definitions, depth + 1), ValueRange(right, definitions, depth + 1), (a, b) => a + b),
            SemanticExpression.Binary { Operator: "-", Left: var left, Right: var right } =>
                ValueRange(left, definitions, depth + 1) is { } l && ValueRange(right, definitions, depth + 1) is { } r ? (l.Min - r.Max, l.Max - r.Min) : null,
            SemanticExpression.Binary { Operator: "*", Left: var left, Right: var right } =>
                ValueRange(left, definitions, depth + 1) is { } l && ValueRange(right, definitions, depth + 1) is { } r
                    ? Corners(l.Min * r.Min, l.Min * r.Max, l.Max * r.Min, l.Max * r.Max)
                    : null,
            SemanticExpression.Binary { Operator: ">>" or ">>u", Left: var left, Right: var right } binary
                when TryInt64(Peel(right, definitions), out var bits) && bits is >= 0 and < 64
                && ValueRange(left, definitions, depth + 1) is { } shiftedRange
                && (binary.Operator == ">>" || shiftedRange.Min >= 0) =>
                (FloorShift(shiftedRange.Min, (int)bits), FloorShift(shiftedRange.Max, (int)bits)),
            SemanticExpression.Call { Method.DeclaringType: { Namespace: "System", Name: "Math" }, DisplayName: "Max" or "Min", Arguments: [var first, var second] } call =>
                ValueRange(first, definitions, depth + 1) is { } a && ValueRange(second, definitions, depth + 1) is { } b
                    ? call.DisplayName == "Max"
                        ? (System.Numerics.BigInteger.Max(a.Min, b.Min), System.Numerics.BigInteger.Max(a.Max, b.Max))
                        : (System.Numerics.BigInteger.Min(a.Min, b.Min), System.Numerics.BigInteger.Min(a.Max, b.Max))
                    : null,
            SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [_, var whenTrue, var whenFalse] } =>
                ValueRange(whenTrue, definitions, depth + 1) is { } t && ValueRange(whenFalse, definitions, depth + 1) is { } f
                    ? (System.Numerics.BigInteger.Min(t.Min, f.Min), System.Numerics.BigInteger.Max(t.Max, f.Max))
                    : null,
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.smulh" } when TrySignedHighProduct(peeled, definitions, out var factor, out var high) =>
                MonotoneHigh(ValueRange(factor, definitions, depth + 1), high),
            _ => null
        };
        var maxBound = peeled.Type is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned }
            ? (System.Numerics.BigInteger)ulong.MaxValue
            : (System.Numerics.BigInteger)long.MaxValue;
        return result is { } range && range.Item1 >= long.MinValue && range.Item2 <= maxBound ? range : null;

        static (System.Numerics.BigInteger, System.Numerics.BigInteger)? CastRange(
            (System.Numerics.BigInteger Min, System.Numerics.BigInteger Max)? inner,
            TypeConstraint targetType)
        {
            var target = TypeRange(targetType);
            if (target is null)
            {
                return null;
            }

            return inner is { } range && range.Min >= target.Value.Item1 && range.Max <= target.Value.Item2
                ? range
                : target;
        }

        static (System.Numerics.BigInteger, System.Numerics.BigInteger)? Combine(
            (System.Numerics.BigInteger Min, System.Numerics.BigInteger Max)? left,
            (System.Numerics.BigInteger Min, System.Numerics.BigInteger Max)? right,
            Func<System.Numerics.BigInteger, System.Numerics.BigInteger, System.Numerics.BigInteger> combine) =>
            left is { } l && right is { } r ? (combine(l.Min, r.Min), combine(l.Max, r.Max)) : null;

        static (System.Numerics.BigInteger, System.Numerics.BigInteger) Corners(params System.Numerics.BigInteger[] values) =>
            (values.Min(), values.Max());

        static System.Numerics.BigInteger FloorShift(System.Numerics.BigInteger value, int bits) =>
            value >= 0 ? value >> bits : -((-value + (System.Numerics.BigInteger.One << bits) - 1) >> bits);

        // ⌊n·m / 2^64⌋ 对 n 单调（m 的符号定方向），端点即上下界。
        static (System.Numerics.BigInteger, System.Numerics.BigInteger)? MonotoneHigh(
            (System.Numerics.BigInteger Min, System.Numerics.BigInteger Max)? input,
            System.Numerics.BigInteger magic)
        {
            if (input is not { } n)
            {
                return null;
            }

            var a = FloorDivide(n.Min * magic, System.Numerics.BigInteger.One << 64);
            var b = FloorDivide(n.Max * magic, System.Numerics.BigInteger.One << 64);
            return (System.Numerics.BigInteger.Min(a, b), System.Numerics.BigInteger.Max(a, b));
        }

        static System.Numerics.BigInteger FloorDivide(System.Numerics.BigInteger value, System.Numerics.BigInteger by) =>
            value >= 0 ? value / by : -((-value + by - 1) / by);
    }

    /// <summary><c>n + smulh(n, M)</c>（M 为负）里的 n 与 M；不是这种和为 (null, 0)。</summary>
    private (SemanticExpression? Dividend, long Magic) HighProductOf(
        SemanticExpression.Binary plus,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        TrySignedHigh(plus, definitions, out var dividend, out var magic, out var adjustment)
        && adjustment == SignedHighAdjustment.AddDividend
        && magic < 0
            ? (dividend, magic)
            : (null, 0);

    private static (System.Numerics.BigInteger, System.Numerics.BigInteger)? TypeRange(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: > 0 and <= 64 and var width, Signedness: Signedness.Signed } =>
                (-(System.Numerics.BigInteger.One << (width - 1)), (System.Numerics.BigInteger.One << (width - 1)) - 1),
            TypeConstraint.Integer { Width: > 0 and <= 64 and var width, Signedness: Signedness.Unsigned } =>
                (System.Numerics.BigInteger.Zero, (System.Numerics.BigInteger.One << width) - 1),
            _ => null
        };

    private static (System.Numerics.BigInteger, System.Numerics.BigInteger)? UnsignedRange(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 0 and < 64 and var width }
            ? (System.Numerics.BigInteger.Zero, (System.Numerics.BigInteger.One << width) - 1)
            : null;

    /// <summary><c>(int)(…)</c> 截成 ≤ 32 位的有符号 64 位常数除法：商的移位可以是逻辑右移（见 <see cref="TrySignedWideMagicDiv"/>）。</summary>
    private SemanticExpression? TryTruncatedSignedWideMagicDiv(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is SemanticExpression.Unary { Operator: "truncate" or "int_convert" or "cast", Type: TypeConstraint.Integer { Width: <= 32 }, Operand: var operand } narrowing
            && TrySignedWideMagicDiv(operand, definitions, truncated: true) is { } quotient)
        {
            return narrowing with { Operand = quotient };
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned], Type: TypeConstraint.Integer { Width: <= 32 } } retCast
            && TrySignedWideMagicDiv(returned, definitions, truncated: true) is { } retQuotient)
        {
            return retCast with { Arguments = [retQuotient] };
        }

        return null;
    }

    /// <summary>
    /// 尾合并的 64 位有符号魔数除法：各分支分别计算 <c>h = smulh(x_i, M_i); q = h &gt;&gt;u s_i; sign = h &gt;&gt;u 63</c>，
    /// 汇合块只剩共同的 <c>q + sign</c>（含返回/截断到 ≤32 位）。若每条入边前驱均在块内为 <c>q</c>、<c>sign</c> 赋值
    /// 且按该前驱的到达定义可证为合法的 64 位常数除法，则在各前驱终结语句前各自写入商局部，汇合块改为读该商局部。
    /// </summary>
    private SemanticMethod FoldTailMergedSignedWideMagicDiv(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> singleDefinitions,
        ref int folded)
    {
        if (!method.Blocks.Any(b => b.Statements.Any(s =>
                SemanticExpressionWalk.All(s).Any(e => e is SemanticExpression.RuntimeIntrinsic { Name: "arm64.smulh" }))))
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var succ in SemanticReachability.Successors(block))
            {
                if (!predecessors.TryGetValue(succ, out var list))
                {
                    predecessors[succ] = list = [];
                }

                list.Add(block.Id);
            }
        }

        var dominators = SemanticDominators.Compute(method);
        var nextLocal = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Where(l => l.Id < SemanticLocalRenumbering.NestedBase)
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var returnTruncates = method.ReturnType is TypeConstraint.Integer { Width: <= 32 };
        var rewritten = new Dictionary<int, SemanticBlock>();
        var insertions = new Dictionary<int, List<SemanticStatement>>();
        var localFolded = 0;

        foreach (var block in method.Blocks)
        {
            if (!predecessors.TryGetValue(block.Id, out var rawIncoming))
            {
                continue;
            }

            var incoming = rawIncoming.Distinct().ToList();
            if (incoming.Count is < 2 or > 8
                || incoming.Contains(block.Id)
                || incoming.Any(pred => !blocks.ContainsKey(pred) || dominators.Dominates(block.Id, pred)))
            {
                continue;
            }

            var statements = block.Statements.ToBuilder();
            var blockChanged = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = statements[index];
                var stmtTruncates = statement is SemanticStatement.Return && returnTruncates;
                var next = SemanticExpressionRewrite.Statement(statement, expr =>
                {
                    SemanticExpression.Binary? candidateSum = null;
                    var truncated = stmtTruncates;
                    Func<SemanticExpression, SemanticExpression> rewrap = x => x;
                    switch (expr)
                    {
                        case SemanticExpression.Unary { Operator: "truncate" or "int_convert" or "cast", Type: TypeConstraint.Integer { Width: <= 32 }, Operand: SemanticExpression.Binary { Operator: "+" } uSum } narrowing:
                            candidateSum = uSum;
                            truncated = true;
                            rewrap = x => narrowing with { Operand = x };
                            break;
                        case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Binary { Operator: "+" } rSum] } retCast:
                            candidateSum = rSum;
                            truncated = truncated || retCast.Type is TypeConstraint.Integer { Width: <= 32 };
                            rewrap = x => retCast with { Arguments = [x] };
                            break;
                        case SemanticExpression.Binary { Operator: "+" } bareSum:
                            candidateSum = bareSum;
                            break;
                    }

                    if (candidateSum is not { Left: SemanticExpression.Local leftLocal, Right: SemanticExpression.Local rightLocal }
                        || leftLocal.Id == rightLocal.Id
                        || singleDefinitions.ContainsKey(leftLocal.Id)
                        || singleDefinitions.ContainsKey(rightLocal.Id))
                    {
                        return expr;
                    }

                    var perPred = new List<(int PredId, SemanticExpression Quotient)>(incoming.Count);
                    foreach (var predId in incoming)
                    {
                        var predBlock = blocks[predId];
                        if (!TryFindTailDivInPredecessor(predBlock, leftLocal, rightLocal, candidateSum, singleDefinitions, truncated, out var quotient))
                        {
                            return expr;
                        }

                        perPred.Add((predId, quotient));
                    }

                    var quotientType = perPred[0].Quotient.Type is TypeConstraint.Integer ? perPred[0].Quotient.Type : new TypeConstraint.Integer(64, Signedness.Signed, candidateSum.Evidence);
                    var phiLocal = new SemanticExpression.Local(nextLocal++, null, quotientType, candidateSum.Evidence);
                    foreach (var (predId, quotient) in perPred)
                    {
                        if (!insertions.TryGetValue(predId, out var list))
                        {
                            insertions[predId] = list = [];
                        }

                        list.Add(new SemanticStatement.Assign(phiLocal, quotient, candidateSum.Evidence));
                    }

                    localFolded++;
                    return rewrap(phiLocal);
                });
                if (!ReferenceEquals(next, statement))
                {
                    statements[index] = next;
                    blockChanged = true;
                }
            }

            if (blockChanged)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        if (localFolded == 0)
        {
            return method;
        }

        foreach (var (predId, assigns) in insertions)
        {
            var source = rewritten.GetValueOrDefault(predId, blocks[predId]);
            var builder = source.Statements.ToBuilder();
            var insertAt = builder.Count > 0 && builder[^1] is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch or SemanticStatement.Return or SemanticStatement.Throw
                ? builder.Count - 1
                : builder.Count;
            foreach (var assign in assigns)
            {
                builder.Insert(insertAt++, assign);
            }

            rewritten[predId] = source with { Statements = builder.ToImmutable() };
        }

        folded += localFolded;
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    private bool TryFindTailDivInPredecessor(
        SemanticBlock predBlock,
        SemanticExpression.Local leftLocal,
        SemanticExpression.Local rightLocal,
        SemanticExpression.Binary joinSum,
        IReadOnlyDictionary<int, SemanticExpression> singleDefinitions,
        bool truncated,
        out SemanticExpression quotient)
    {
        quotient = null!;
        var localDefs = new Dictionary<int, SemanticExpression>();
        var lastSite = new Dictionary<int, int>();
        for (var i = 0; i < predBlock.Statements.Length; i++)
        {
            if (predBlock.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                localDefs[target.Id] = value;
                lastSite[target.Id] = i;
            }
        }

        if (!localDefs.TryGetValue(leftLocal.Id, out var leftExpr)
            || !localDefs.TryGetValue(rightLocal.Id, out var rightExpr))
        {
            return false;
        }

        // 确保被除数等操作数在两条定义之后到前驱块尾之间未被改写。
        var overlay = new DefinitionOverlay(localDefs, singleDefinitions);
        var synthetic = new SemanticExpression.Binary("+", leftExpr, rightExpr, joinSum.Type, joinSum.Evidence);
        if (TrySignedWideMagicDiv(synthetic, overlay, truncated) is not SemanticExpression.Binary { Operator: "/" } division)
        {
            return false;
        }

        var earliestSite = Math.Min(lastSite[leftLocal.Id], lastSite[rightLocal.Id]);
        var dividendLocals = SemanticExpressionWalk.All(division.Left).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        for (var i = earliestSite + 1; i < predBlock.Statements.Length; i++)
        {
            if (dividendLocals.Any(id => Structuring.StructuredLocalWrites.Writes(predBlock.Statements[i], id)))
            {
                return false;
            }
        }

        quotient = division;
        return true;
    }

    private enum SignedHighAdjustment
    {
        None,
        AddDividend,
        SubtractDividend
    }

    /// <summary><c>smulh(n, M)</c>、<c>n + smulh(n, M)</c>（正除数溢出修正）或 <c>smulh(n, M) - n</c>（负除数溢出修正）。</summary>
    private bool TrySignedHigh(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dividend,
        out long magic,
        out SignedHighAdjustment adjustment)
    {
        dividend = null!;
        magic = 0;
        adjustment = SignedHighAdjustment.None;
        var peeled = Peel(expression, definitions);
        if (peeled is SemanticExpression.Binary { Operator: "+" } plus)
        {
            foreach (var (product, other) in new[] { (plus.Left, plus.Right), (plus.Right, plus.Left) })
            {
                if (TrySignedHighProduct(product, definitions, out dividend, out magic)
                    && Same(Peel(other, definitions), dividend, definitions))
                {
                    adjustment = SignedHighAdjustment.AddDividend;
                    return true;
                }
            }

            return false;
        }

        if (peeled is SemanticExpression.Binary { Operator: "-" } minus
            && TrySignedHighProduct(minus.Left, definitions, out dividend, out magic)
            && Same(Peel(minus.Right, definitions), dividend, definitions))
        {
            adjustment = SignedHighAdjustment.SubtractDividend;
            return true;
        }

        return TrySignedHighProduct(peeled, definitions, out dividend, out magic);
    }

    private bool TrySignedHighProduct(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dividend,
        out long magic)
    {
        dividend = null!;
        magic = 0;
        if (Peel(expression, definitions) is not SemanticExpression.RuntimeIntrinsic { Name: "arm64.smulh", Arguments: [var left, var right] })
        {
            return false;
        }

        if (SemanticConstants.TryInt64(Peel(right, definitions), out magic))
        {
            dividend = Peel(left, definitions);
            return true;
        }

        if (SemanticConstants.TryInt64(Peel(left, definitions), out magic))
        {
            dividend = Peel(right, definitions);
            return true;
        }

        return false;
    }

    /// <summary>按 (M, s, 加减修正) 估出正或负除数，再按 Hacker's Delight 图 10-1（LLVM SignedDivisionByConstantInfo）重算魔数逐位比；对不上为 null。</summary>
    private static long? SignedWideDivisor(long magic, int shift, SignedHighAdjustment adjustment)
    {
        if (shift is < 0 or > 63 || magic == 0)
        {
            return null;
        }

        var positive = adjustment switch
        {
            SignedHighAdjustment.None => magic > 0,
            SignedHighAdjustment.AddDividend when magic < 0 => true,
            SignedHighAdjustment.SubtractDividend when magic > 0 => false,
            _ => (bool?)null
        };
        if (positive is not { } isPositive)
        {
            return null;
        }

        var two64 = System.Numerics.BigInteger.One << 64;
        var effective = adjustment switch
        {
            SignedHighAdjustment.AddDividend => two64 + magic,
            SignedHighAdjustment.SubtractDividend => two64 - magic,
            _ => isPositive ? new System.Numerics.BigInteger(magic) : -new System.Numerics.BigInteger(magic)
        };
        if (effective <= 1)
        {
            return null;
        }

        var power = System.Numerics.BigInteger.One << (64 + shift);
        var estimate = (power + effective / 2) / effective;
        for (var absCandidate = estimate - 1; absCandidate <= estimate + 1; absCandidate++)
        {
            if (absCandidate < 2 || absCandidate > long.MaxValue)
            {
                continue;
            }

            var candidate = isPositive ? (long)absCandidate : -(long)absCandidate;
            var (expected, expectedShift) = SignedMagic64(candidate);
            if (expected == magic && expectedShift == shift)
            {
                return candidate;
            }
        }

        return null;
    }

    /// <summary>Hacker's Delight 图 10-1 的 64 位版（LLVM SignedDivisionByConstantInfo）：有符号除以常数 d（|d| ≥ 2）的魔数和移位。</summary>
    private static (long Magic, int Shift) SignedMagic64(long d)
    {
        const ulong two63 = 0x8000000000000000UL;
        var ad = d < 0 ? unchecked((ulong)(-d)) : (ulong)d;
        var t = two63 + (d < 0 ? 1UL : 0UL);
        var anc = t - 1 - t % ad;
        var p = 63;
        var q1 = two63 / anc;
        var r1 = two63 - q1 * anc;
        var q2 = two63 / ad;
        var r2 = two63 - q2 * ad;
        ulong delta;
        do
        {
            p++;
            q1 *= 2;
            r1 *= 2;
            if (r1 >= anc)
            {
                q1++;
                r1 -= anc;
            }

            q2 *= 2;
            r2 *= 2;
            if (r2 >= ad)
            {
                q2++;
                r2 -= ad;
            }

            delta = ad - r2;
        }
        while (q1 < delta || q1 == delta && r1 == 0);
        var raw = unchecked((long)(q2 + 1));
        return (d < 0 ? unchecked(-raw) : raw, p - 64);
    }

    /// <summary><c>umulh(n, M)</c>：一侧是常数（按 64 位无符号读），另一侧是被除数。</summary>
    private bool TryWideMagicProduct(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dividend,
        out System.Numerics.BigInteger magic)
    {
        dividend = null!;
        magic = default;
        if (Peel(expression, definitions) is not SemanticExpression.RuntimeIntrinsic { Name: "arm64.umulh", Arguments: [var left, var right] })
        {
            return false;
        }

        if (SemanticConstants.TryInt64(Peel(right, definitions), out var bits))
        {
            dividend = Peel(left, definitions);
        }
        else if (SemanticConstants.TryInt64(Peel(left, definitions), out bits))
        {
            dividend = Peel(right, definitions);
        }
        else
        {
            return false;
        }

        magic = new System.Numerics.BigInteger(unchecked((ulong)bits));
        return magic > 1;
    }

    /// <summary><c>((n - t) &gt;&gt;u 1)</c> 与 <c>t</c>：t 是 umulh(n, M)，减号左边是同一个 n。</summary>
    private bool TryRoundUpHalf(
        SemanticExpression halved,
        SemanticExpression high,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dividend,
        out System.Numerics.BigInteger magic)
    {
        dividend = null!;
        magic = default;
        return TryShift(halved, definitions, out var difference, out var one, out var arithmetic)
            && !arithmetic
            && one == 1
            && difference is SemanticExpression.Binary { Operator: "-" } minus
            && TryWideMagicProduct(high, definitions, out dividend, out magic)
            && Same(Peel(minus.Right, definitions), Peel(high, definitions), definitions)
            && Same(Peel(minus.Left, definitions), dividend, definitions);
    }

    /// <summary>按定理 4.2 证出除数并写成 <c>n /u d</c>；证不出为 null。<paramref name="preShift"/> &gt; 0 时表示被除数先逻辑右移过该位数，总除数为 <c>d_odd &lt;&lt; preShift</c>。</summary>
    private SemanticExpression? WideQuotient(
        SemanticExpression dividend,
        System.Numerics.BigInteger magic,
        int totalShift,
        SemanticExpression origin,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int preShift = 0)
    {
        var rawBits = IsZeroExtendedWord(Peel(dividend, definitions)) ? 32 : 64;
        var bits = rawBits - preShift;
        if (bits <= 0 || totalShift < bits || totalShift > 128 + bits)
        {
            return null;
        }

        var power = System.Numerics.BigInteger.One << totalShift;
        var oddDivisor = (power + magic - 1) / magic;
        var product = magic * oddDivisor;
        var divisor = oddDivisor << preShift;
        if (oddDivisor < 2
            || divisor > ulong.MaxValue
            || product < power
            || product > power + (System.Numerics.BigInteger.One << (totalShift - bits)))
        {
            return null;
        }

        var type = new TypeConstraint.Integer(64, Signedness.Unsigned, origin.Evidence);
        return new SemanticExpression.Binary(
            "/u",
            dividend,
            new SemanticExpression.Constant(unchecked((long)(ulong)divisor), type, origin.Evidence),
            origin.Type is TypeConstraint.Integer ? origin.Type : type,
            origin.Evidence);
    }

    /// <summary>
    /// <c>x + (x &lt;&lt; k)</c> → <c>x * (1 + 2^k)</c>。k=1 是 ×3，k=2 是 ×5。
    /// </summary>
    private SemanticExpression? TryLeaMultiply(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" } binary
            || IsFloatLike(binary)
            || IsAddress(binary.Left)
            || IsAddress(binary.Right))
        {
            return null;
        }

        if (expression.Type is TypeConstraint.Integer { Width: var outerW }
            && ((binary.Left.Type is TypeConstraint.Integer { Width: var lw } && lw != outerW)
                || (binary.Right.Type is TypeConstraint.Integer { Width: var rw } && rw != outerW)))
        {
            return null;
        }

        if (!TryShiftedAddend(binary.Left, binary.Right, definitions, out var value, out var shift)
            && !TryShiftedAddend(binary.Right, binary.Left, definitions, out value, out shift))
        {
            return null;
        }

        if (EvaluationEffects.AnyObservable(value))
        {
            return null;
        }

        var factor = 1 + (1 << shift);
        return new SemanticExpression.Binary(
            "*",
            value,
            Integer(factor, expression),
            expression.Type,
            expression.Evidence);
    }

    /// <summary>
    /// <c>n - (n/d)*d</c> → <c>n % d</c>。
    /// </summary>
    private SemanticExpression? TryRemainder(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "-" } binary
            || IsFloatLike(binary)
            || !TryScaledQuotient(binary.Right, definitions, out var quotient, out var divisor)
            || !TryDivision(quotient, definitions, out var dividend, out var dividedBy)
            || dividedBy != divisor
            || !Same(binary.Left, dividend, definitions) && !IsLowWordOf(binary, quotient, dividend, definitions))
        {
            return null;
        }

        return new SemanticExpression.Binary(
            "%",
            Peel(binary.Left, definitions),
            Integer(divisor, expression),
            expression.Type,
            expression.Evidence);
    }

    /// <summary>
    /// <c>n + (q - (q &lt;&lt; k))</c>：<c>n - q·3</c> 里的 <c>-3q</c> 算成 <c>sub x, q, q, lsl #2</c> 再加回 n，乘数是负的 2^k - 1；<c>n + q * -d</c> 同理。
    /// </summary>
    private SemanticExpression? TryNegatedRemainder(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" } binary || IsFloatLike(binary))
        {
            return null;
        }

        foreach (var (value, scaled) in new[] { (binary.Left, binary.Right), (binary.Right, binary.Left) })
        {
            if (TryNegativelyScaledQuotient(scaled, definitions, out var quotient, out var divisor)
                && TryDivision(quotient, definitions, out var dividend, out var dividedBy)
                && dividedBy == divisor
                && Same(value, dividend, definitions))
            {
                return new SemanticExpression.Binary(
                    "%",
                    Peel(value, definitions),
                    Integer(divisor, expression),
                    expression.Type,
                    expression.Evidence);
            }
        }

        return null;
    }

    private bool TryNegativelyScaledQuotient(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression quotient,
        out int divisor)
    {
        quotient = null!;
        divisor = 0;
        switch (Peel(expression, definitions))
        {
            case SemanticExpression.Binary { Operator: "-" } difference
                when Peel(difference.Right, definitions) is SemanticExpression.Binary { Operator: "<<" } shifted
                    && TryInt64(Peel(shifted.Right, definitions), out var bits)
                    && bits is >= 2 and <= 30
                    && Same(shifted.Left, difference.Left, definitions):
                quotient = Peel(difference.Left, definitions);
                divisor = (1 << (int)bits) - 1;
                return true;
            case SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(Peel(product.Right, definitions), out var factor)
                    && factor is <= -MinDivisor and >= int.MinValue + 1:
                quotient = Peel(product.Left, definitions);
                divisor = (int)-factor;
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 32 位的 <c>n - (n / d) * d</c> 只看 n 的低 32 位；无符号除法的被除数是 umull 读的那个字，常带着前面 <c>mov w, w</c> 的零扩展
    /// （<c>n &amp; 0xFFFFFFFF</c>，n 是 64 位寄存器局部）。两边是同一个字，余数照收（trench 的 <c>switch (i % 3)</c>
    /// 原来是 <c>i - (int)((ulong)(i &amp; 4294967295L) / 3UL * 3)</c>）。
    /// </summary>
    private bool IsLowWordOf(
        SemanticExpression.Binary remainder,
        SemanticExpression quotient,
        SemanticExpression dividend,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        remainder.Type is TypeConstraint.Integer { Width: 32 }
        && Peel(quotient, definitions) is SemanticExpression.Binary { Operator: "/u" }
        && dividend is SemanticExpression.Binary { Operator: "&" } masked
        && (IsLowWordMask(masked.Right) && Same(remainder.Left, masked.Left, definitions)
            || IsLowWordMask(masked.Left) && Same(remainder.Left, masked.Right, definitions));

    private static bool IsLowWordMask(SemanticExpression operand) => TryInt64(operand, out var mask) && mask == uint.MaxValue;

    private bool TrySplitSignAndQuotient(
        SemanticExpression maybeSign,
        SemanticExpression maybeQuotient,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression product,
        out SemanticExpression dividend,
        out int shift,
        bool signExtended = false)
    {
        product = null!;
        dividend = null!;
        shift = 0;
        if (!TryShift(maybeQuotient, definitions, out product, out shift, out _)
            || !TryMagicProduct(product, definitions, out dividend, out _, signExtended))
        {
            return false;
        }

        return IsProductSign(maybeSign, product, definitions)
            || IsOperandSign(maybeSign, dividend, definitions);
    }

    private bool TryShift(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value,
        out int amount,
        out bool arithmetic)
    {
        value = null!;
        amount = 0;
        arithmetic = false;
        if (Peel(expression, definitions) is not SemanticExpression.Binary binary
            || binary.Operator is not (">>" or ">>u")
            || !TryInt64(Peel(binary.Right, definitions), out var bits)
            || bits is < 0 or > 63)
        {
            return false;
        }

        value = Peel(binary.Left, definitions);
        amount = (int)bits;
        arithmetic = binary.Operator == ">>";
        // 先取高半再在 w 寄存器上移（<c>lsr x, #32; asr w, #5</c>）和一次移够（<c>asr x, #37</c>）是同一个值，往下认积的时候算总移位。
        while (value is SemanticExpression.Binary { Operator: ">>" or ">>u" } inner
            && TryInt64(Peel(inner.Right, definitions), out var more)
            && more is > 0 and < 64
            && amount + more <= 63)
        {
            value = Peel(inner.Left, definitions);
            amount += (int)more;
        }

        return true;
    }

    /// <param name="signExtended">
    /// 负魔数（低 32 位 ≥ 0x80000000）那条路：<c>smull</c> 把 w 寄存器里的魔数按有符号读，IR 里这个立即数有时是
    /// 零扩展的 32 位位型（2443359173），有时是符号扩展后的 64 位值（<c>0xFFFFFFFF88888889</c>，即 -2004318071）。
    /// 两种都是同一个 w 寄存器值，后者也收（ViewActive 的 <c>need / 60</c> 曾留成 <c>need + (need * -2004318071L &gt;&gt;u 32)</c>）。
    /// 正魔数的那几条路不收负值：那里负的乘数就真是负的。
    /// </param>
    private bool TryMagicProduct(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dividend,
        out long magic,
        bool signExtended = false)
    {
        dividend = null!;
        magic = 0;
        var peeled = Peel(expression, definitions);
        if (peeled is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.smull" or "arm64.umull" or "arm64.smulh",
                Arguments.Length: 2
            } intrinsic)
        {
            return TryMagicPair(intrinsic.Arguments[0], intrinsic.Arguments[1], definitions, out dividend, out magic, signExtended);
        }

        if (peeled is SemanticExpression.Binary { Operator: "*" } binary)
        {
            return TryMagicPair(binary.Left, binary.Right, definitions, out dividend, out magic, signExtended);
        }

        return false;
    }

    /// <summary>
    /// 无符号常数除法在 ARM64 上是 <c>umull</c>。有符号 <c>smull</c> / 普通
    /// <c>*</c> 的 <c>&gt;&gt;u 32</c> 是取 64 位积的高半，还要加符号修正，
    /// 不能先被收成无符号商。
    /// </summary>
    private bool IsUnsignedProduct(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        Peel(expression, definitions) switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.umull" } => true,
            // 降层把 umull 写成两侧零扩展的 64 位无符号积（常数那侧之后可能已折成 64 位常数）。
            SemanticExpression.Binary
            {
                Operator: "*",
                Type: TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned }
            } product => IsZeroExtendedWord(product.Left) && IsZeroExtendedWord(product.Right),
            _ => false
        };

    private static bool IsZeroExtendedWord(SemanticExpression operand) =>
        operand is SemanticExpression.Unary { Operator: "zero_extend" }
        || TryInt64(operand, out var value) && value is >= 0 and <= uint.MaxValue;

    /// <summary>
    /// 64 位有符号常数除法在 ARM64 上是 <c>smulh</c>：直接给 128 位积的高 64 位，等于 32 位那条路（64 位积再 <c>&gt;&gt; 32</c> 之上）
    /// 多移了 64。Yodo1 的 <c>GetUniqueTicks</c>：<c>smulh(n, 0x346DC5D63886594B) &gt;&gt; 11</c> 加符号修正就是 <c>n / 10000</c>。
    /// </summary>
    private int HighProductShift(
        SemanticExpression product,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        Peel(product, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "arm64.smulh" } ? 64 : 0;

    private bool TryMagicPair(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dividend,
        out long magic,
        bool signExtended = false)
    {
        dividend = null!;
        magic = 0;
        if (Magic(Peel(right, definitions), out magic))
        {
            dividend = Peel(left, definitions);
            return true;
        }

        if (Magic(Peel(left, definitions), out magic))
        {
            dividend = Peel(right, definitions);
            return true;
        }

        return false;

        // 符号扩展的那种多半装箱成 ulong（18446744071705233545），按补码读回才是 32 位范围里的负数。
        bool Magic(SemanticExpression operand, out long value) =>
            TryInt64(operand, out value) && IsPlausibleMagic(value)
            || signExtended && SemanticConstants.TryInt64(operand, out value) && value is >= int.MinValue and < 0;
    }

    private bool TryShiftedAddend(
        SemanticExpression maybeShift,
        SemanticExpression maybeBase,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value,
        out int shift)
    {
        value = null!;
        shift = 0;
        if (Peel(maybeShift, definitions) is not SemanticExpression.Binary
            {
                Operator: "<<"
            } binary
            || !TryInt64(Peel(binary.Right, definitions), out var bits)
            || bits is < 1 or > MaxLeaShift
            || !Same(binary.Left, maybeBase, definitions))
        {
            return false;
        }

        shift = (int)bits;
        var peeledBase = Peel(maybeBase, definitions);
        if (EvaluationEffects.AnyObservable(peeledBase))
        {
            return false;
        }

        value = SemanticDefinitions.StructurallyEqual(binary.Left, maybeBase)
            && maybeBase is SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" }
                ? maybeBase
                : peeledBase;
        return true;
    }

    private bool TryScaledQuotient(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression quotient,
        out int divisor)
    {
        quotient = null!;
        divisor = 0;
        var peeled = Peel(expression, definitions);
        if (peeled is SemanticExpression.Binary { Operator: "*" } product
            && TryInt64(Peel(product.Right, definitions), out var factor)
            && factor is >= MinDivisor and <= int.MaxValue)
        {
            quotient = Peel(product.Left, definitions);
            divisor = (int)factor;
            return true;
        }

        if (peeled is SemanticExpression.Binary { Operator: "*" } flipped
            && TryInt64(Peel(flipped.Left, definitions), out factor)
            && factor is >= MinDivisor and <= int.MaxValue)
        {
            quotient = Peel(flipped.Right, definitions);
            divisor = (int)factor;
            return true;
        }

        if (peeled is SemanticExpression.Binary { Operator: "+" } lea
            && TryShiftedAddend(lea.Left, lea.Right, definitions, out quotient, out var shift))
        {
            divisor = 1 + (1 << shift);
            return true;
        }

        if (peeled is SemanticExpression.Binary { Operator: "+" } leaFlipped
            && TryShiftedAddend(leaFlipped.Right, leaFlipped.Left, definitions, out quotient, out shift))
        {
            divisor = 1 + (1 << shift);
            return true;
        }

        return false;
    }

    private bool TryDivision(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression dividend,
        out int divisor)
    {
        dividend = null!;
        divisor = 0;
        if (Peel(expression, definitions) is not SemanticExpression.Binary
            {
                Operator: "/" or "/u"
            } binary
            || !TryInt64(Peel(binary.Right, definitions), out var bits)
            || bits is < MinDivisor or > int.MaxValue)
        {
            return false;
        }

        dividend = Peel(binary.Left, definitions);
        divisor = (int)bits;
        return true;
    }

    private bool IsProductSign(
        SemanticExpression expression,
        SemanticExpression product,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        TryShift(expression, definitions, out var value, out var amount, out var arithmetic)
        && !arithmetic
        && amount == 63
        && Same(value, product, definitions);

    private bool IsOperandSign(
        SemanticExpression expression,
        SemanticExpression operand,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        TryShift(expression, definitions, out var value, out var amount, out _)
        && amount is 31 or 63
        && Same(value, operand, definitions);

    private static SemanticExpression Divide(
        SemanticExpression dividend,
        int divisor,
        bool signed,
        SemanticExpression origin) =>
        new SemanticExpression.Binary(
            signed ? "/" : "/u",
            dividend,
            Integer(divisor, origin),
            origin.Type,
            origin.Evidence);

    private static SemanticExpression Integer(int value, SemanticExpression origin, int fallbackWidth = 32) =>
        new SemanticExpression.Constant(
            (long)value,
            origin.Type is TypeConstraint.Integer
                ? origin.Type
                : new TypeConstraint.Integer(fallbackWidth, Signedness.Signed, origin.Evidence),
            origin.Evidence);

    /// <summary>
    /// Granlund-Montgomery / Henry Warren (Hacker's Delight §10-3/§10-8) 精确魔数验证：
    /// 编译器为除数 d 生成的乘法魔数 M 满足 <c>M = ceil(2^shift / d)</c>（或恰好整除时等于 <c>floor(2^shift / d)</c>），
    /// 用高精度 <see cref="System.Numerics.BigInteger"/> 严格校验 <c>|floor(2^shift / d) - M| &lt;= 1</c> 且
    /// <c>M * d &gt;= 2^shift</c>（或整除），彻底移除不健全的 1% 相对误差启发式（防止把普通乘法常数误折为整除）。
    /// </summary>
    private static bool TryRecoverDivisor(long magic, int shift, bool signed, out int divisor)
    {
        divisor = 0;
        if (!IsPlausibleMagic(magic) || shift is < MinMagicShift or > MaxMagicShift and < 64 or > 127)
        {
            return false;
        }

        var twoPow = System.Numerics.BigInteger.One << shift;
        var bigMagic = new System.Numerics.BigInteger(magic);
        var floorDiv = twoPow / bigMagic;
        // 候选除数只能在 floor(2^shift / M) 或 floor(2^shift / M) + 1 之间（精确整数求商，无浮点舍入误差）。
        // 有符号 32/64 位整数上限为 2^(N-1)（31/63 位），无符号上限为 2^N（32/64 位）。
        var operandBits = signed
            ? (shift >= 64 ? 63 : 31)
            : (shift >= 64 ? 64 : 32);
        var slack = System.Numerics.BigInteger.One << Math.Max(0, shift - operandBits);
        for (var delta = 0; delta <= 1; delta++)
        {
            var candidate = floorDiv + delta;
            if (candidate < MinDivisor || candidate > int.MaxValue)
            {
                continue;
            }

            var exactQuotient = System.Numerics.BigInteger.DivRem(twoPow, candidate, out var rem);
            var expectedCeil = rem.IsZero ? exactQuotient : exactQuotient + 1;
            // Granlund-Montgomery 上界校验：M * d - 2^shift <= 2^(shift - operandBits)，防止普通小乘法（如 umull(n, 3) >> 32）误折成整除！
            if (bigMagic == expectedCeil
                && (rem.IsZero || (bigMagic * candidate - twoPow) <= slack))
            {
                divisor = (int)candidate;
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>0x55555556</c>（<c>/ 3</c>）是偶数。真假靠还原误差，不要求奇数。
    /// </summary>
    private static bool IsPlausibleMagic(long magic) => magic > 1;

    /// <summary>
    /// 顺着拷贝、宽度转换和局部定义看穿到值本身。看到的表达式（或它的部件）要写进结果、或拿来判两个值相同时，每一步都得
    /// 证明定义在这里仍是同一个值（<see cref="MayForward"/>）。<paramref name="anywhere"/>：只判值的性质（是不是数组长度、是不是浮点），
    /// 结果里写的仍是原来的局部——单赋值局部在哪里都持有定义的值，不用证明。
    /// </summary>
    private SemanticExpression Peel(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int? frozen = null,
        bool anywhere = false)
    {
        var visited = new HashSet<int>();
        while (true)
        {
            if (frozen is { } held
                && expression is SemanticExpression.Local heldLocal
                && heldLocal.Id == held)
            {
                return expression;
            }

            if (expression is SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "zero_extend" or "truncate" or "copy"
                        or "int_convert" or "uint_convert" or "cast"
                } unary)
            {
                expression = unary.Operand;
                continue;
            }

            // 看穿成定义之前先证明它在这一句里还是同一个值（见 MayForward）；证不出就停在这个局部上。
            if (expression is SemanticExpression.Local local
                && visited.Add(local.Id)
                && definitions.TryGetValue(local.Id, out var next)
                && (anywhere || MayForward(local.Id, next)))
            {
                expression = next;
                continue;
            }

            // 不止一处定义的局部（尾巴抄过的臂、循环里的 φ）：同一块里这一句之前刚赋过，用的就是那次的值。
            if (expression is SemanticExpression.Local repeated
                && !definitions.ContainsKey(repeated.Id)
                && visited.Contains(repeated.Id) | visited.Add(repeated.Id)
                && ReachingInBlock(repeated.Id) is { } reaching)
            {
                expression = reaching;
                continue;
            }

            return expression;
        }
    }

    private bool Same(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        left = Peel(left, definitions);
        right = Peel(right, definitions);
        return (left, right) switch
        {
            (SemanticExpression.Local x, SemanticExpression.Local y) => x.Id == y.Id,
            (SemanticExpression.Parameter x, SemanticExpression.Parameter y) =>
                x.Index == y.Index,
            (SemanticExpression.Field x, SemanticExpression.Field y) =>
                Model.FieldKey.TokenCompatibleEquals(x.Key, y.Key)
                && x.IsStatic == y.IsStatic
                && (x.Receiver is null && y.Receiver is null
                    || x.Receiver is { } leftReceiver
                    && y.Receiver is { } rightReceiver
                    && Same(leftReceiver, rightReceiver, definitions)),
            (SemanticExpression.Constant x, SemanticExpression.Constant y) =>
                TryInt64(x, out var a) && TryInt64(y, out var b) && a == b,
            _ => left.Equals(right)
        };
    }

    private static bool TryInt64(SemanticExpression expression, out long value)
    {
        value = 0;
        return expression is SemanticExpression.Constant { Value: { } raw }
            && TryInt64(raw, out value);
    }

    private static bool TryInt64(object value, out long number)
    {
        switch (value)
        {
            case sbyte i:
                number = i;
                return true;
            case byte i:
                number = i;
                return true;
            case short i:
                number = i;
                return true;
            case ushort i:
                number = i;
                return true;
            case int i:
                number = i;
                return true;
            case uint i:
                number = i;
                return true;
            case long i:
                number = i;
                return true;
            case ulong i when i <= long.MaxValue:
                number = (long)i;
                return true;
            default:
                number = 0;
                return false;
        }
    }

    private static bool IsFloatLike(SemanticExpression.Binary binary) =>
        binary.Operator is "+f" or "-f" or "*f" or "/f"
        || binary.Type is TypeConstraint.Float
        || binary.Left.Type is TypeConstraint.Float
        || binary.Right.Type is TypeConstraint.Float;

    private static bool IsAddress(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedReference
            or TypeConstraint.ManagedByRef
            or TypeConstraint.NativePointer;
}
