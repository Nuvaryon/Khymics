using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 被 clang 缓存进局部、每次可能改它之后再重读一遍的字段读，收回源码里的那次读：
/// <c>var items = this.chainItems; do { for (…; i &lt; items[n].Count; …) { items[n][i].Refresh(); items = this.chainItems; } n++; } while (n &lt; items.Length);</c>
/// → 各处直接读 <c>this.chainItems</c>（MenuChainOffers / SkinsManager / BombManager 的双层循环），
/// <c>if (n &gt;= 1) { do { …; num = vertices.Length; } while (i &lt; num); } else { num = vertices.Length; } … num …</c> → 各处读 <c>vertices.Length</c>
/// （MeshUtility.MakeDoublesided 的回边重读；循环后那份缓存还被下一段循环接着用）。
/// 源码每圈都读一次字段；机器码把它留在寄存器里，只在调用之后（被调方可能改了它）或回边上重读。拷贝挡住了 for 的识别，留下 do-while。
/// <para>
/// 判据（一个局部 L、一个读式 P 一组）：L 的每次写都是整句的 <c>L = P</c>（至少两句——有重读，才是机器码的缓存；只写一次时 P 只许一层），
/// 或者 L 整颗存进过 P（<c>P = L</c>：存进去的值留在寄存器里接着用）；P 是字段链
/// （根是局部 / 形参 / 静态字段，没有调用、下标、运算）。从方法开头（L 还不可用）顺着语句往下走，记「此刻 L 的值是不是就是 P」：
/// <c>L = P</c> 置真；可能改到 P 的语句之后置假——调用 / 构造 / 未知存储 / 未知内建，写 P 链上任一字段（任何接收者，可能别名），写 P 的根；
/// 数组 <c>Length</c> 不会变，只看数组引用本身。分支取交，循环迭代到不动点（break / continue 并进出口 / 回边），foreach 每圈有 MoveNext 调用。
/// <c>L = e</c> 紧跟着 <c>P = L</c>（把刚算出的值存进字段）这一对之后也为真，收成 <c>P = e</c>。
/// 每次读 L 时都为真，才把所有读换成 P、删掉所有 <c>L = P</c>；一处不成立就整组不动。一句里既读 L 又可能改 P 时只许有一个调用
/// （读先求值）。try、标签 / goto、dispatcher 里提到 L 就不动。判据只看数据流与语句结构，不按名字。
/// </para>
/// </summary>
public sealed class StructuredReloadedReadPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        // 候选：某个局部的整句写都是同一个读式 P（至少两句）。整段方法体从头走一遍数据流（开头 L 不可用）。
        // 别的写（紧挨着一句同值的字段存储：`L = v; P = v`）交给数据流认，认不出就整组不动。
        // 只写一次、P 只有一层（`this.f`、`v.x`、静态字段）的拷贝也收：clang 把源码里每处都写的字段读留在寄存器里接着用
        // （RopeVisual 的 `int[] tris = _tris; … tris[index] = …` ×6，源码是 `_tris[t++] = …`）；P 多于一层（`track._XZVertexPath.length`）的源码多半就有这个局部、
        // 展开成长链反而难读，不收。用到它的每一处 P 都还没变，由数据流判。
        // 整颗存进过字段的局部（`L = e; P = L`）归下面「存回字段」那一类：读 L 改读刚存的 P；这里先把 L 换成 e 会让那句存储没人读。
        var captured = Captured(body);
        var stored = StoredLocals(body).Select(pair => pair.Local).ToHashSet();
        var candidates = Assignments(body)
            .GroupBy(pair => pair.Local)
            .Where(group => group.Count() >= 2
                || !stored.Contains(group.Key) && group.First().Read is SemanticExpression.Field { Receiver: null or SemanticExpression.Local or SemanticExpression.Parameter })
            .Select(group => (Local: group.Key, Read: group.Select(pair => pair.Read).FirstOrDefault(IsRead)))
            .Where(pair => pair.Read is not null
                && !SemanticExpressionWalk.All(pair.Read).Any(node => node is SemanticExpression.Local { Id: var id } && id == pair.Local))
            .Select(pair => (Locals: new[] { pair.Local }, Read: pair.Read!))
            .ToList();
        // 存进字段的局部（`L = e; P = L`，只写这一次）：LLVM 把刚存进字段的值留在寄存器里接着用，源码读的是字段
        // （MenuShop.RefreshShop：`tempText = this.tempText.Replace(…); this.tempText = tempText; textX.text = tempText;`）。
        // P 取那句存储的字段链；是不是紧跟在写之后、之后能不能把读 L 换成读 P，都由数据流判（P 可能被改之后再读 L 的，整组不动）。
        candidates.AddRange(StoredLocals(body).Select(pair => (Locals: new[] { pair.Local }, pair.Read)));
        // 经拷贝相连的一组局部：循环条件每圈重读 P，clang 只在中间有调用的那条路上重读、另一条路沿用旧值，出 SSA 时 φ 落成两个局部互相拷贝
        // （RFParticles 的 `length2 = c ? array.Length : length; length = length2;`，RFPhysic 的 `count2 = … shards.Count : count`）。
        candidates.AddRange(CopyGroups(body));
        var access = context.FieldLookup as Semantics.IDeclaredFieldAccessibility;
        var owner = context.Semantic.Method.DeclaringType;
        foreach (var (locals, read) in candidates)
        {
            // lambda 里读 L 是回调时读——那时 P 可能已经变了；值类型的 L 当可能改 this 的接收者或按地址交出去，换成 P 就改到了原处。
            // P 链上有源码读不到的字段（别的程序集里非公开的，如 foreach 没收回时露出的 List<T>.Enumerator._list）：多读几处只是多几处编不过。
            if (locals.Any(local => captured.Contains(local) || HandedOut(body, local)) || !Readable(read, owner, access))
            {
                continue;
            }

            // P 整条落在一个值类型局部的存储里（`worldToLocalMatrix.m00`）、这个局部没被 lambda 捕获也没按地址交出去（作接收者、按 ref 传）：
            // 调用改不到它，只有对它本身或它的字段的写才改（clang 把循环里每圈读的矩阵元素提到循环外，读回转发之后成了 `float m00 = M.m00;`）。
            var privateStorage = StructuredLocalWrites.StackRoot(read) is SemanticExpression.Local root
                && !captured.Contains(root.Id)
                && !HandedOut(body, root.Id);
            var flow = new Flow(locals, read, privateStorage);
            flow.Statements(body.Statements, 0UL);
            if (flow.Failed || flow.Reads == 0)
            {
                continue;
            }

            body = (StructuredStatement.Block)StructuredExpressionMap.Map(
                RemoveDefinitions(body, flow),
                node => node is SemanticExpression.Local { Id: var id } && locals.Contains(id) ? read : node);
        }

        return body;
    }

    /// <summary>
    /// P 链上每个字段源码里都读得到：与方法同一个程序集，或者对外是 public / protected（FieldAttributes 的访问位 4–6）；元数据查不到时不挡。
    /// </summary>
    /// <remarks>
    /// 按 FieldAttributes 的访问位（ECMA-335 II.23.1.5）：private / family 只在声明它的类型里读得到（UniTask 把 UniTaskCompletionSourceCore 的私有 <c>error</c>
    /// 内联进别的类型，缓存它的局部换成多处直读就多出几处 CS0122）；同一程序集里 assembly / famorassem / public 读得到；别的程序集按 family 以上。
    /// 掩码查不到时不挡。
    /// </remarks>
    private static bool Readable(SemanticExpression read, Model.TypeKey owner, Semantics.IDeclaredFieldAccessibility? access) =>
        access is null
        || SemanticExpressionWalk.All(read).OfType<SemanticExpression.Field>().All(field =>
            access.FieldAccessMask(field.Key.DeclaringType, field.Key.Name) is not { } mask
            || Model.TypeKey.SameDefinition(field.Key.DeclaringType, owner)
            || (field.Key.DeclaringType.Assembly == owner.Assembly ? mask is 3 or 5 or 6 : mask >= 4));

    /// <summary>方法体里各 lambda（局部函数也是）提到的局部。</summary>
    private static HashSet<int> Captured(StructuredStatement.Block body) =>
        [.. StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
            .Select(local => local.Id)];

    /// <summary>值类型局部 <paramref name="local"/> 在哪一句被按地址交出去（<see cref="StructuredLocalWrites.HandsOut"/>）。</summary>
    private static bool HandedOut(StructuredStatement.Block body, int local)
    {
        var occurrence = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Local>()
            .FirstOrDefault(node => node.Id == local && node.Type is TypeConstraint.ManagedValue);
        if (occurrence is null)
        {
            return false;
        }

        bool ExprHandsOut(SemanticExpression expr) =>
            StructuredLocalWrites.HandsOut(new SemanticStatement.Expression(expr, expr.Evidence), occurrence);

        return StructuredStatementsOf(body).Any(statement => statement switch
        {
            StructuredStatement.Semantic semantic => StructuredLocalWrites.HandsOut(semantic.Statement, occurrence),
            StructuredStatement.If conditional => ExprHandsOut(conditional.Condition),
            StructuredStatement.While loop => ExprHandsOut(loop.Condition),
            StructuredStatement.DoWhile loop => ExprHandsOut(loop.Condition),
            StructuredStatement.For loop =>
                StructuredLocalWrites.HandsOut(loop.Initializer, occurrence)
                || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(e => StructuredLocalWrites.HandsOut(e, occurrence)))
                || ExprHandsOut(loop.Condition)
                || StructuredLocalWrites.HandsOut(loop.Iterator, occurrence)
                || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(e => StructuredLocalWrites.HandsOut(e, occurrence))),
            StructuredStatement.ForEach loop => ExprHandsOut(loop.Collection),
            StructuredStatement.Using scoped => ExprHandsOut(scoped.Initializer),
            StructuredStatement.Switch selection => ExprHandsOut(selection.Selector),
            StructuredStatement.Try guarded => !guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c => c.Filter is { } f && ExprHandsOut(f)),
            _ => false
        });
    }

    /// <summary>
    /// 经整句拷贝 <c>L = M</c> 相连的几个局部，每个局部的整句写只有三种：同一个读式 P、组里另一个局部、声明占位；组里写 P 的至少两句（有重读）。
    /// 能不能把它们一起换成 P，由数据流对每处读判。
    /// </summary>
    private static IEnumerable<(int[] Locals, SemanticExpression Read)> CopyGroups(StructuredStatement.Block body)
    {
        var writes = Assignments(body).GroupBy(pair => pair.Local).ToDictionary(group => group.Key, group => group.Select(pair => pair.Read).ToList());
        var parent = new Dictionary<int, int>();
        int Find(int id)
        {
            while (parent.TryGetValue(id, out var up) && up != id)
            {
                id = up;
            }

            return id;
        }

        static bool Placeholder(SemanticExpression value) =>
            value is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.Length: 0 };
        var eligible = writes
            .Where(pair => pair.Value.All(value => Placeholder(value) || IsRead(value) || value is SemanticExpression.Local { Id: var source } && source != pair.Key && writes.ContainsKey(source))
                && pair.Value.Any(value => value is SemanticExpression.Local))
            .Select(pair => pair.Key)
            .ToHashSet();
        foreach (var id in eligible)
        {
            parent[id] = id;
        }

        // 拷贝的来源只写 P / 占位也算组员；来源还有别的写，整组不收。
        var spoiled = new HashSet<int>();
        foreach (var id in eligible)
        {
            foreach (var value in writes[id])
            {
                if (value is SemanticExpression.Local { Id: var source })
                {
                    if (!eligible.Contains(source) && !writes[source].All(item => Placeholder(item) || IsRead(item)))
                    {
                        spoiled.Add(id);
                        continue;
                    }

                    parent.TryAdd(source, source);
                    var (left, right) = (Find(id), Find(source));
                    if (left != right)
                    {
                        parent[left] = right;
                    }
                }
            }
        }

        foreach (var group in parent.Keys.GroupBy(Find).Where(group => group.Count() >= 2 && !group.Any(spoiled.Contains)))
        {
            var locals = group.ToArray();
            var paths = locals.SelectMany(local => writes[local]).Where(IsRead).ToList();
            if (paths.Count >= 2
                && paths.All(path => StructuralEquality.Equal(path, paths[0]))
                && !SemanticExpressionWalk.All(paths[0]).Any(node => node is SemanticExpression.Local { Id: var id } && locals.Contains(id)))
            {
                yield return (locals, paths[0]);
            }
        }
    }

    /// <summary>树里每一句把局部整个存进字段链的 <c>P = L</c>。</summary>
    private static IEnumerable<(int Local, SemanticExpression Read)> StoredLocals(StructuredStatement statement) =>
        StructuredStatementsOf(statement)
            .Select(item => item is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Field path, Value: SemanticExpression.Local stored }
                }
                && IsPath(path)
                    ? (stored.Id, (SemanticExpression)path)
                    : ((int, SemanticExpression)?)null)
            .OfType<(int, SemanticExpression)>();

    private static IEnumerable<StructuredStatement> StructuredStatementsOf(StructuredStatement statement)
    {
        yield return statement;
        var children = new List<StructuredStatement.Block>();
        StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
        {
            children.Add(child);
            return child;
        });
        foreach (var item in statement is StructuredStatement.Block block ? block.Statements.AsEnumerable() : children)
        {
            foreach (var nested in StructuredStatementsOf(item))
            {
                yield return nested;
            }
        }
    }

    /// <summary>树里每一句整句赋给局部的 <c>L = e</c>。</summary>
    private static IEnumerable<(int Local, SemanticExpression Read)> Assignments(StructuredStatement statement)
    {
        if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } })
        {
            yield return (target.Id, value);
            yield break;
        }

        var children = new List<StructuredStatement.Block>();
        if (statement is StructuredStatement.Block block)
        {
            foreach (var item in block.Statements)
            {
                foreach (var found in Assignments(item))
                {
                    yield return found;
                }
            }

            yield break;
        }

        StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
        {
            children.Add(child);
            return child;
        });
        foreach (var child in children)
        {
            foreach (var found in Assignments(child))
            {
                yield return found;
            }
        }
    }

    private static StructuredStatement RemoveDefinitions(StructuredStatement statement, Flow flow)
    {
        if (statement is StructuredStatement.Block block)
        {
            // 收进来的 `P = L` 删掉；它前面那句 `L = e` 经下面的整体替换写成 `P = e`。
            return StructuredStatementFactory.Block(block.Statements
                .Where(item => !flow.IsDefinition(item) && !flow.IsFoldedStore(item) && !flow.IsPlaceholder(item) && !flow.IsCopy(item))
                .Select(item => RemoveDefinitions(item, flow)));
        }

        return StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => (StructuredStatement.Block)RemoveDefinitions(child, flow));
    }

    /// <summary>
    /// 读式：字段链，根是局部 / 形参 / 静态字段。内联访问器折回的 getter（<c>targets.Count</c> 是一次 <c>_size</c> 读）在二进制里就是那次字段读，
    /// 同样算一节。
    /// </summary>
    private static bool IsPath(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Field { IsStatic: true, Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsRoot(receiver) || IsPath(receiver),
            SemanticExpression.Call { InlinedField: not null, Receiver: { } receiver } call when Semantics.InlinedAccessorPurity.IsPureLoad(call) =>
                IsRoot(receiver) || IsPath(receiver),
            _ => false
        };

    private static bool IsRoot(SemanticExpression expression) =>
        expression is SemanticExpression.Local or SemanticExpression.Parameter;

    /// <summary>
    /// 能收回去的读式：字段链（<see cref="IsPath"/>），或两边都是字段链 / 局部 / 形参 / 常量的比较。后者是标志位收成布尔之后的循环条件：
    /// 进循环前比一次、圈尾再比一次，汇合处读的是两次之一（Cinemachine ClipperLib.SetWindingCount 的
    /// <c>bool f = e != edge; while (f) { …; e = e.NextInAEL; f = e != edge; }</c>）。每处读时它都等于此刻再比一次，由数据流判（改写任一根就不再是）。
    /// </summary>
    private static bool IsRead(SemanticExpression expression) =>
        IsPath(expression)
        || expression is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" } comparison
            && IsComparedOperand(comparison.Left)
            && IsComparedOperand(comparison.Right);

    private static bool IsComparedOperand(SemanticExpression expression) =>
        IsRoot(expression) || IsPath(expression) || expression is SemanticExpression.Constant;

    /// <summary>
    /// 「此刻 L 的值就是 P」的前向数据流，一组局部各占一位（组里只有一个局部时就是布尔格）。走完一段返回出口处的值；
    /// 没有路落到出口时返回 null（之后取交时不参与）。组内拷贝 <c>L = M</c>：M 此刻是 P，L 就是 P，否则 L 不是 P；拷贝随定义一起删，不算读。
    /// </summary>
    private sealed class Flow(IReadOnlyList<int> group, SemanticExpression read, bool privateStorage = false)
    {
        private readonly HashSet<Model.FieldKey> _keys = MutableKeys(read);

        /// <summary>存进 P 的那几种只认单个局部。</summary>
        private readonly int local = group.Count == 1 ? group[0] : int.MinValue;

        private readonly Dictionary<int, int> _bits = group.Select((id, index) => (id, index)).ToDictionary(pair => pair.id, pair => pair.index);

        private readonly ulong _full = group.Count >= 64 ? ulong.MaxValue : (1UL << group.Count) - 1;

        private ulong Bit(int id) => 1UL << _bits[id];

        private bool InGroup(int id) => _bits.ContainsKey(id);

        private bool MentionsGroup(StructuredStatement statement) => group.Any(id => StructuredLiveness.Mentions(statement, id));

        private readonly HashSet<int> _roots = [.. SemanticExpressionWalk.All(read).OfType<SemanticExpression.Local>().Select(item => item.Id)];

        private readonly HashSet<int> _parameters = [.. SemanticExpressionWalk.All(read).OfType<SemanticExpression.Parameter>().Select(item => item.Index)];

        /// <summary>break / continue 落到的层：循环收两种，switch 只收 break（continue 穿过它落到外层循环）。</summary>
        private sealed class Frame(bool isLoop)
        {
            public bool IsLoop { get; } = isLoop;

            public ulong? Break { get; set; }

            public ulong? Continue { get; set; }
        }

        private readonly Stack<Frame> _frames = new();

        private bool _recording = true;

        /// <summary>
        /// 不记读数的试算轮里，一个循环在某个入口值下走出来的结果。循环里的 break / continue 只落到它自己这一层，结果只取决于入口值；
        /// 不记下来，嵌套循环每层求不动点都把内层重走一遍，层数一深就是指数级（goto 消掉之后的标志循环层层嵌套，bdg 的一个 MoveNext 走不完）。
        /// </summary>
        private readonly Dictionary<StructuredStatement, Dictionary<ulong, ulong?>> _settled = new(ReferenceEqualityComparer.Instance);

        public bool Failed { get; private set; }

        /// <summary>IL2CPP_TRACE_RELOAD=1：报出哪一组在哪条判据（源码行）上放弃。</summary>
        private void Fail(string? detail = null, [System.Runtime.CompilerServices.CallerLineNumber] int line = 0)
        {
            if (!Failed && Environment.GetEnvironmentVariable("IL2CPP_TRACE_RELOAD") == "1")
            {
                Console.Error.WriteLine($"[reload] [{string.Join(",", group)}] = {Semantics.SemanticDump.Expression(read)} 放弃于第 {line} 行 {detail}");
            }

            Failed = true;
        }

        public int Reads { get; private set; }

        /// <summary>P 链上有会变的字段时，调用（被调方能改任何字段）之后 L 就不再是 P；P 在没交出去的值类型局部里时调用改不到。</summary>
        private bool CallKills => _keys.Count > 0 && !privateStorage;

        /// <summary>和相邻一句同值的 P 存储成对的 <c>L = v</c>（<c>v = new T[n]; L = v; this.f = v</c>）：这一对走完 L 就是 P。</summary>
        private readonly HashSet<StructuredStatement> _paired = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// 紧跟在 <c>L = e</c> 之后、把 L 本身存进 P 的那句（<c>L = e; P = L</c>，ProgressItem.RevertRewards 的
        /// <c>cards = rewardTransform.GetComponentsInChildren(); this.cards = cards;</c>）：两句走完 L 就是 P，合起来是 <c>P = e</c>。
        /// </summary>
        private readonly HashSet<StructuredStatement> _storing = new(ReferenceEqualityComparer.Instance);

        public bool IsFoldedStore(StructuredStatement statement) => _storing.Contains(statement);

        /// <summary>
        /// <c>L = e</c> 之后紧跟 <c>P = L</c>。合成 <c>P = e</c> 后先求 P 的接收者、再求 e：P 的接收者只能是 this（不会被改写）或 e 不提的局部 / 形参，
        /// 或者 P 是静态字段；e 不读 L。
        /// </summary>
        private static bool NarrowsStoredField(TypeConstraint localType, TypeConstraint fieldType) =>
            localType is TypeConstraint.Integer { Width: > 0 and var lw }
            && fieldType is TypeConstraint.Integer { Width: > 0 and var fw }
            && fw < lw;

        private bool StoredRightAfter(IReadOnlyList<StructuredStatement> statements, int index) =>
            statements[index] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
            }
            && target.Id == local
            && read is SemanticExpression.Field { Receiver: null or SemanticExpression.Local or SemanticExpression.Parameter }
            && !NarrowsStoredField(target.Type, read.Type)
            && !SemanticExpressionWalk.All(value).Any(node =>
                node is SemanticExpression.Local { Id: var id } && (id == local || _roots.Contains(id))
                || node is SemanticExpression.Parameter { Index: not -1 and var root } && _parameters.Contains(root))
            && index + 1 < statements.Count
            && statements[index + 1] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: var stored, Value: SemanticExpression.Local { Id: var storedLocal } }
            }
            && storedLocal == local
            && StructuralEquality.Equal(stored, read);

        public bool IsPlaceholder(StructuredStatement statement) => PlaceholderOf(statement) is not null;

        private int? PlaceholderOf(StructuredStatement statement) =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.Length: 0 }
                }
            }
            && InGroup(target.Id)
                ? target.Id
                : null;

        public bool IsDefinition(StructuredStatement statement) => DefinedBy(statement) is not null;

        /// <summary><c>L = P</c>（或与相邻存储成对的那句）写的局部。</summary>
        private int? DefinedBy(StructuredStatement statement) =>
            _paired.Contains(statement)
                ? local
                : statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                    && InGroup(target.Id)
                    && StructuralEquality.Equal(value, read)
                    ? target.Id
                    : null;

        public bool IsCopy(StructuredStatement statement) => CopyOf(statement) is not null;

        /// <summary>组内拷贝 <c>L = M</c>（L、M 都在组里）。</summary>
        private (int Target, int Source)? CopyOf(StructuredStatement statement) =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local source }
            }
            && InGroup(target.Id)
            && InGroup(source.Id)
                ? (target.Id, source.Id)
                : null;

        /// <summary>
        /// <c>L = v</c> 前后紧挨着 <c>P = v</c>（同一个值存进 P 的那条字段链）：把 L 的这次写也当成 <c>L = P</c>。v 只能是局部 / 形参 / 常量——
        /// 两句之间不会变。
        /// </summary>
        private bool PairsWithStore(IReadOnlyList<StructuredStatement> statements, int index)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                }
                || target.Id != local
                || NarrowsStoredField(target.Type, read.Type)
                || value is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant))
            {
                return false;
            }

            bool Stores(int at) =>
                at >= 0 && at < statements.Count
                && statements[at] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var stored, Value: var storedValue } }
                && StructuralEquality.Equal(stored, read)
                && StructuralEquality.Equal(storedValue, value);

            return Stores(index - 1) || Stores(index + 1);
        }

        public ulong? Statements(IEnumerable<StructuredStatement> statements, ulong? available)
        {
            var list = statements as IReadOnlyList<StructuredStatement> ?? [.. statements];
            for (var index = 0; index < list.Count; index++)
            {
                var statement = list[index];
                if (available is null)
                {
                    // 前一句已经跳走：这一句只经由标签可达，而标签一律不收。
                    if (MentionsGroup(statement) || statement is StructuredStatement.Label)
                    {
                        Fail();
                    }

                    continue;
                }

                if (StoredRightAfter(list, index))
                {
                    if (_recording)
                    {
                        _storing.Add(list[index + 1]);
                    }

                    index++;
                    available = _full;
                    continue;
                }

                if (PairsWithStore(list, index))
                {
                    if (_recording)
                    {
                        _paired.Add(statement);
                    }

                    // 成对的那句存储写了 P：存储在前时它已经走过（置假），在后时这里先跳过它；两句之后 L 都是 P。
                    if (index + 1 < list.Count && !PairedBefore(list, index))
                    {
                        index++;
                    }

                    available = _full;
                    continue;
                }

                available = Statement(statement, available.Value);
            }

            return available;
        }

        private bool PairedBefore(IReadOnlyList<StructuredStatement> statements, int index) =>
            index > 0
            && statements[index - 1] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var stored } }
            && StructuralEquality.Equal(stored, read);

        private ulong? Statement(StructuredStatement statement, ulong available)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    return Semantic(semantic, available);
                case StructuredStatement.Block block:
                    return Statements(block.Statements, available);
                case StructuredStatement.If conditional:
                {
                    var after = Expression(conditional.Condition, available);
                    var then = Statements(conditional.Then.Statements, after);
                    var otherwise = conditional.Else is { } other ? Statements(other.Statements, after) : after;
                    return Meet(then, otherwise);
                }
                case StructuredStatement.While loop:
                    return Loop(loop, available, head => Expression(loop.Condition, head), (afterTest, _) => afterTest, loop.Body, testFirst: true);
                case StructuredStatement.DoWhile loop:
                    return Loop(loop, available, head => head, (afterBody, _) => Expression(loop.Condition, afterBody), loop.Body, testFirst: false);
                case StructuredStatement.For loop:
                {
                    if (Writes(loop.Initializer) || Writes(loop.Iterator))
                    {
                        Fail();
                        return 0;
                    }

                    var entry = Assign(loop.Initializer, available);
                    return Loop(
                        loop,
                        entry,
                        head => Expression(loop.Condition, head),
                        (afterBody, _) => Assign(loop.Iterator, afterBody),
                        loop.Body,
                        testFirst: true);
                }
                case StructuredStatement.ForEach loop:
                {
                    if (loop.Item is { Id: var item } && InGroup(item))
                    {
                        Fail();
                        return 0;
                    }

                    // 每圈开头 MoveNext / Current、出口之后的 Dispose 都是调用。
                    var entry = Expression(loop.Collection, available);
                    return Loop(loop, entry, head => CallKills ? 0 : head, (afterBody, _) => afterBody, loop.Body, testFirst: true) is { } exit
                        ? CallKills ? 0 : exit
                        : null;
                }
                case StructuredStatement.Switch selection:
                {
                    var after = Expression(selection.Selector, available);
                    var frame = new Frame(isLoop: false);
                    _frames.Push(frame);
                    ulong? exit = null;
                    foreach (var arm in selection.Cases)
                    {
                        foreach (var match in arm.Matches)
                        {
                            Expression(match, after);
                        }

                        exit = Meet(exit, Statements(arm.Body.Statements, after));
                    }

                    exit = Meet(exit, Statements(selection.Default.Statements, after));
                    _frames.Pop();
                    return Meet(exit, frame.Break);
                }
                case StructuredStatement.Break:
                    Jump(available, isBreak: true);
                    return null;
                case StructuredStatement.Continue:
                    Jump(available, isBreak: false);
                    return null;
                case StructuredStatement.Label or StructuredStatement.Goto or StructuredStatement.Try:
                    if (MentionsGroup(statement) || statement is StructuredStatement.Label or StructuredStatement.Goto)
                    {
                        Fail(statement.GetType().Name);
                    }

                    return statement is StructuredStatement.Goto ? null : 0;
                default:
                    if (MentionsGroup(statement))
                    {
                        Fail();
                    }

                    return 0;
            }
        }

        /// <summary>
        /// 循环：头上的值 = 进来的值 ∧ 回边的值，只减不增，至多组大小加一轮就稳定；先空跑求不动点，再按定下来的头上值记一遍读。
        /// </summary>
        private ulong? Loop(
            StructuredStatement owner,
            ulong available,
            Func<ulong, ulong> test,
            Func<ulong, ulong?, ulong> latch,
            StructuredStatement.Block body,
            bool testFirst)
        {
            if (!_recording && _settled.TryGetValue(owner, out var known) && known.TryGetValue(available, out var settled))
            {
                return settled;
            }

            var head = available;
            var recording = _recording;
            _recording = false;
            for (var round = 0; round < group.Count + 2; round++)
            {
                var back = Round(head, test, latch, body, testFirst).Back;
                var next = available & (back ?? _full);
                if (next == head)
                {
                    break;
                }

                head = next;
            }

            _recording = recording;
            var (exit, _) = Round(head, test, latch, body, testFirst);
            if (!recording)
            {
                if (!_settled.TryGetValue(owner, out var entries))
                {
                    _settled[owner] = entries = [];
                }

                entries[available] = exit;
            }

            return exit;
        }

        private (ulong? Exit, ulong? Back) Round(ulong head, Func<ulong, ulong> test, Func<ulong, ulong?, ulong> latch, StructuredStatement.Block body, bool testFirst)
        {
            var frame = new Frame(isLoop: true);
            _frames.Push(frame);
            var afterTest = testFirst ? test(head) : head;
            var afterBody = Statements(body.Statements, afterTest);
            _frames.Pop();
            var reachesLatch = Meet(afterBody, frame.Continue);
            ulong? back = reachesLatch is { } value ? latch(value, null) : null;
            // 先测后做：出口在头上（测完不成立）；先做后测：出口在体尾那次测之后，值与回边相同。
            var exit = testFirst ? afterTest : back;
            return (Meet(exit, frame.Break), back);
        }

        private void Jump(ulong available, bool isBreak)
        {
            var target = _frames.FirstOrDefault(frame => isBreak || frame.IsLoop);
            if (target is null)
            {
                Fail();
                return;
            }

            if (isBreak)
            {
                target.Break = Meet(target.Break, available);
            }
            else
            {
                target.Continue = Meet(target.Continue, available);
            }
        }

        private static ulong? Meet(ulong? left, ulong? right) =>
            left is null ? right : right is null ? left : left.Value & right.Value;

        private ulong? Semantic(StructuredStatement.Semantic semantic, ulong available)
        {
            if (DefinedBy(semantic) is { } defined)
            {
                return available | Bit(defined);
            }

            if (CopyOf(semantic) is var (target, source))
            {
                return (available & Bit(source)) != 0 ? available | Bit(target) : available & ~Bit(target);
            }

            // 声明占位（作用域整理补的 `L = Default()`，之后必被覆盖）：此刻 L 不是 P，但不算别的写（RFShard.SetShardNeibs 的
            // `count = Default(); … count = shards.Count; …`，以前整组放弃）。替换之后 L 没人读，占位随定义一起删。
            if (PlaceholderOf(semantic) is { } placeholder)
            {
                return available & ~Bit(placeholder);
            }

            switch (semantic.Statement)
            {
                case SemanticStatement.Return or SemanticStatement.Throw:
                    Check(semantic.Statement, available);
                    return null;
                default:
                    if (Writes(semantic.Statement))
                    {
                        Fail();
                        return 0;
                    }

                    return Check(semantic.Statement, available);
            }
        }

        private bool Writes(SemanticStatement statement) =>
            group.Any(id => StructuredLocalWrites.Writes(new StructuredStatement.Semantic(statement, statement.Evidence), id));

        private ulong Assign(SemanticStatement.Assign assign, ulong available) => Check(assign, available);

        private ulong Expression(SemanticExpression expression, ulong available) =>
            Check(new SemanticStatement.Expression(expression, expression.Evidence), available);

        /// <summary>一句的读与改：读 L 时须可用；可能改 P 时之后不可用（同句里的读须都在第一个调用之前求值）。</summary>
        private ulong Check(SemanticStatement statement, ulong available)
        {
            var nodes = SemanticStatementWalk(statement).ToList();
            var groupReads = nodes.OfType<SemanticExpression.Local>().Where(node => InGroup(node.Id)).ToList();
            if (groupReads.Count > 0)
            {
                if (_recording)
                {
                    Reads += groupReads.Count;
                    if (groupReads.Any(node => (available & Bit(node.Id)) == 0))
                    {
                        Fail();
                    }
                }

                if (MayModify(statement, nodes) && ReadsAfterACall(statement))
                {
                    Fail();
                }
            }

            return MayModify(statement, nodes) ? 0 : available;
        }

        private bool MayModify(SemanticStatement statement, List<SemanticExpression> nodes)
        {
            if (statement is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence)
            {
                return true;
            }

            if (statement is SemanticStatement.Assign assign)
            {
                switch (assign.Target)
                {
                    // 同名、同一泛型定义上的字段就算同一个：内联的 List.Add 写的 `_size` 在开放的 List`1 上，getter 记的在构造后的 List<T> 上。
                    // 值类型字段里的一段（`this.position.x`）也写了那颗值：L 是整颗 `this.position` 的拷贝时不能再读回去（SplinePoint.SetPosition 先读旧值再写）。
                    case SemanticExpression.Field field when WrittenFields(field).Any(written => _keys.Any(key => key.Name == written.Name && Model.TypeKey.SameDefinition(key.DeclaringType, written.DeclaringType))):
                        return true;
                    case SemanticExpression.Local target when _roots.Contains(target.Id):
                        return true;
                    case SemanticExpression.Parameter target when _parameters.Contains(target.Index):
                        return true;
                    case SemanticExpression.Dereference:
                        return true;
                }
            }

            foreach (var node in nodes)
            {
                // `++x` / `--x`、`&x`、`ref`/`out` 实参、以及值类型接收者上的调用都会直接修改根变量或私有结构体存储，
                // 即使 `!CallKills`（如数组 Length 或私有结构体字段）也必须失效。
                if (node is SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec", Operand: var mutated }
                    && TouchesTrackedLocation(mutated))
                {
                    return true;
                }

                if (node is SemanticExpression.AddressOf addr && TouchesTrackedLocation(addr.Target))
                {
                    return true;
                }

                if (node is SemanticExpression.Call call)
                {
                    if (call.Receiver is { Type: TypeConstraint.ManagedValue } receiver
                        && !Semantics.KnownPureCalls.IsPure(call)
                        && !Semantics.KnownPureCalls.IsReadOnly(call)
                        && TouchesTrackedLocation(receiver))
                    {
                        return true;
                    }

                    if (!call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef && TouchesTrackedLocation(call.Arguments[i]))
                            {
                                return true;
                            }
                        }
                    }
                }
                else if (node is SemanticExpression.NewObject created && !created.ParameterTypes.IsDefaultOrEmpty)
                {
                    for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                    {
                        if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef && TouchesTrackedLocation(created.Arguments[i]))
                        {
                            return true;
                        }
                    }
                }
            }

            // 只剩不变的数组长度（根是局部 / 形参上的数组）时，普通调用改不了它。
            return CallKills && nodes.Any(IsCall);
        }

        private bool TouchesTrackedLocation(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Local local => _roots.Contains(local.Id),
                SemanticExpression.Parameter param => _parameters.Contains(param.Index),
                SemanticExpression.Field field =>
                    WrittenFields(field).Any(written => _keys.Any(key => key.Name == written.Name && Model.TypeKey.SameDefinition(key.DeclaringType, written.DeclaringType)))
                    || field.Receiver is { } receiver && TouchesTrackedLocation(receiver),
                SemanticExpression.Unary unary => TouchesTrackedLocation(unary.Operand),
                _ => false
            };

        /// <summary>
        /// 按 C# 的求值次序（接收者、实参从左到右，运算数先于运算；赋值先算目标里的接收者 / 下标、再算右边）排出这一句的节点，
        /// 看有没有哪次读 L 落在某个调用之后——那次调用可能已经改了 P。
        /// </summary>
        private bool ReadsAfterACall(SemanticStatement statement)
        {
            var called = false;
            var late = false;
            void Visit(SemanticExpression? expression)
            {
                switch (expression)
                {
                    case null:
                        return;
                    case SemanticExpression.Local { Id: var id } when InGroup(id):
                        late |= called;
                        return;
                    case SemanticExpression.Field field:
                        Visit(field.Receiver);
                        return;
                    case SemanticExpression.ArrayElement element:
                        Visit(element.Array);
                        Visit(element.Index);
                        Visit(element.Second);
                        if (!element.ExtraIndices.IsDefaultOrEmpty)
                        {
                            foreach (var extra in element.ExtraIndices)
                            {
                                Visit(extra);
                            }
                        }

                        return;
                    case SemanticExpression.Binary binary:
                        Visit(binary.Left);
                        Visit(binary.Right);
                        return;
                    case SemanticExpression.Unary unary:
                        Visit(unary.Operand);
                        return;
                    case SemanticExpression.Call call:
                        Visit(call.Receiver);
                        foreach (var argument in call.Arguments)
                        {
                            Visit(argument);
                        }

                        called |= IsCall(call);
                        return;
                    case SemanticExpression.NewObject created:
                        foreach (var argument in created.Arguments)
                        {
                            Visit(argument);
                        }

                        called = true;
                        return;
                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        foreach (var argument in intrinsic.Arguments)
                        {
                            Visit(argument);
                        }

                        called |= IsCall(intrinsic);
                        return;
                    default:
                        // 别的节点（lambda、常量……）按整颗算：里面有读、而前面已有调用就算晚。
                        if (SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local { Id: var inner } && InGroup(inner)))
                        {
                            late |= called;
                        }

                        called |= SemanticExpressionWalk.All(expression).Any(IsCall);
                        return;
                }
            }

            switch (statement)
            {
                case SemanticStatement.Assign assign:
                    // 目标本身（字段 / 元素）的读写在右边算完之后才发生，先走它的接收者与下标。
                    switch (assign.Target)
                    {
                        case SemanticExpression.Field field:
                            Visit(field.Receiver);
                            break;
                        case SemanticExpression.ArrayElement element:
                            Visit(element.Array);
                            Visit(element.Index);
                            Visit(element.Second);
                            if (!element.ExtraIndices.IsDefaultOrEmpty)
                            {
                                foreach (var extra in element.ExtraIndices)
                                {
                                    Visit(extra);
                                }
                            }

                            break;
                    }

                    Visit(assign.Value);
                    break;
                case SemanticStatement.Expression expression:
                    Visit(expression.Value);
                    break;
                case SemanticStatement.Return { Value: { } returned }:
                    Visit(returned);
                    break;
                case SemanticStatement.Throw thrown:
                    Visit(thrown.Value);
                    break;
                default:
                    return true;
            }

            return late;
        }

        /// <summary>可能改到托管字段的求值：调用（按契约纯的库函数、只读的引擎调用除外——<c>Time.deltaTime</c> 改不了字段）、构造、未建模的内建。</summary>
        private static bool IsCall(SemanticExpression node) =>
            node is SemanticExpression.Call { InlinedAccessor: not InlinedAccessorKind.Getter } call
                && !Semantics.KnownPureCalls.IsPure(call) && !Semantics.KnownPureCalls.IsReadOnly(call)
            || node is SemanticExpression.NewObject
            || node is SemanticExpression.RuntimeIntrinsic intrinsic
                && !intrinsic.Name.StartsWith("arm64.", StringComparison.Ordinal)
                && !intrinsic.Name.StartsWith("ssa.", StringComparison.Ordinal);

        private static IEnumerable<SemanticExpression> SemanticStatementWalk(SemanticStatement statement) =>
            StructuredExpressionWalk.All(new StructuredStatement.Semantic(statement, statement.Evidence));

        /// <summary>P 链上会变的字段键：数组的 <c>Length</c> 不会变，不算。</summary>
        /// <summary>写这个字段碰到的存储：它自己，以及沿值类型接收者往上的外层字段。</summary>
        private static IEnumerable<Model.FieldKey> WrittenFields(SemanticExpression.Field field)
        {
            yield return field.Key;
            for (var owner = field.Receiver; owner is SemanticExpression.Field { Type: TypeConstraint.ManagedValue } outer; owner = outer.Receiver)
            {
                yield return outer.Key;
            }
        }

        private static HashSet<Model.FieldKey> MutableKeys(SemanticExpression read)
        {
            // 比较的两边各是一条链（或局部 / 常量）：两边会变的字段都算。
            if (read is SemanticExpression.Binary comparison)
            {
                var combined = new HashSet<Model.FieldKey>(Model.FieldKey.ByDeclaringAndName);
                combined.UnionWith(MutableKeys(comparison.Left));
                combined.UnionWith(MutableKeys(comparison.Right));
                return combined;
            }

            var keys = new HashSet<Model.FieldKey>(Model.FieldKey.ByDeclaringAndName);
            var current = read;
            while (true)
            {
                if (current is SemanticExpression.Field field)
                {
                    if (!(field.Key.Name == "Length"
                        && (field.Key.DeclaringType is { Namespace: "System", Name: "Array" } || ManagedArrayType.RankOf(field.Key.DeclaringType.Name) >= 1)))
                    {
                        keys.Add(field.Key);
                    }

                    current = field.Receiver;
                }
                else if (current is SemanticExpression.Call { InlinedField: { } inlined } getter)
                {
                    keys.Add(inlined);
                    current = getter.Receiver;
                }
                else
                {
                    break;
                }
            }

            return keys;
        }
    }
}
