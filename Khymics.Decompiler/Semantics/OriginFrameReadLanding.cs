using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 帧上的读落到它读到的值上（docs/ORIGIN_ENGINE.md §8，帧模型接管的第一步）。
///
/// 事实来自帧模型（<see cref="FrameContents"/>）：这次读执行之前，那几个字节上唯一到达的定义是一条存储指令、范围正好——读到的就是存进去的那颗值。
/// 这一步只落「那颗值的线性形正好是一颗入口值」的：this、整颗占一颗寄存器的形参、隐藏的 MethodInfo（降层对入口值的命名，见
/// <see cref="OriginScope.BindEntry"/>）。入口值在整个方法里不变，落成它的结点在任何位置都成立；别的值（要靠语义局部承载）留给后面的步骤。
///
/// 两种读：
/// <list type="bullet">
/// <item>宿主方法自己的读：结点的证据对上机器 SSA 里唯一一处帧上的读（地址线性形与那处访存一致），位置就是那条指令。</item>
/// <item>并进来的原生被调函数体里的读（FinallyHelper / Fault 的 lambda 经捕获的指针读宿主的局部）：它们在那条调用指令执行期间读宿主的帧，
/// 位置按调用指令算——前提是读发生在被调函数自己的任何写、任何调用之前（之后帧可能已被它改过）。地址由实参代进来的宿主帧地址和读回来的地址逐层算，
/// 不看写法：<c>*(*捕获格)</c> 先在帧上读出被捕获局部的地址（存进去的那颗值是 <c>入口 sp + c</c>），再读那一格。</item>
/// </list>
///
/// 以前这类读由按写法认的几趟分头处理（FrameAddressSlotFolding、帧变量恢复、槽转发），认不出的写法留成 <c>load.unknown</c>；
/// 被并进来的尾调用以前又被整句丢掉（结果没人读），这些读连同调用一起消失——调用留下来之后，完全共享迭代器的 fault lambda
/// 里 <c>*捕获的 method</c> 一路没人认，状态机折不回去。
/// </summary>
public static class OriginFrameReadLanding
{
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

    private static readonly IReadOnlyDictionary<int, SsaOperation> s_none = new Dictionary<int, SsaOperation>();

    public static (SemanticMethod Method, int Landed) Apply(SemanticMethod method, IReadOnlyDictionary<int, SsaOperation>? inlinedAt = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (OriginScope.Current is not { } facts
            || OriginScope.CurrentTypes is not { } types
            || !method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).Any(IsRead))
        {
            return (method, 0);
        }

        var frame = OriginSemanticFrame.For(facts, types, method);
        return frame.IsUsable ? new Session(method, facts, frame, inlinedAt ?? s_none).Run() : (method, 0);
    }

    private static bool IsRead(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" };

    private static bool IsAccess(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" };

    private sealed class Session(SemanticMethod method, OriginFacts facts, FrameContents frame, IReadOnlyDictionary<int, SsaOperation> inlinedAt)
    {
        private readonly Dictionary<int, int> _assignments = [];
        private readonly HashSet<int> _assignedParameters = [];

        private readonly OriginFrameNodes _nodes2 = new(facts, method, frame);

        /// <summary>经指针的写改成字面上的帧访问之后的那一句。</summary>
        private readonly Dictionary<(int Block, int Index), SemanticStatement.StoreIntrinsic> _stores = [];
        private (SemanticExpression.Local Base, long Offset)? _frameBase;
        private bool _frameBaseKnown;

        /// <summary>并进来的体里只赋值一次的局部 → 它的值的线性形（按调用点的帧内容算出来的）。</summary>
        private readonly Dictionary<int, LinearForm> _known = [];

        /// <summary>并进来的体里的成对读令牌 → 调用指令、读的帧位移（两路各 8 字节）。</summary>
        private readonly Dictionary<int, (SsaOperation Site, long Offset)> _pairs = [];

        private readonly Dictionary<(int Block, int Index), Dictionary<string, SemanticExpression>> _nodes = [];
        private readonly Dictionary<(int Block, int Index), SemanticExpression> _values = [];
        private int _landed;

        public (SemanticMethod Method, int Landed) Run()
        {
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is not SemanticStatement.Assign assign)
                {
                    continue;
                }

                switch (assign.Target)
                {
                    case SemanticExpression.Local local:
                        _assignments[local.Id] = _assignments.GetValueOrDefault(local.Id) + 1;
                        break;
                    case SemanticExpression.Parameter parameter:
                        _assignedParameters.Add(parameter.Index);
                        break;
                }
            }

            foreach (var block in method.Blocks)
            {
                if (inlinedAt.ContainsKey(block.Id))
                {
                    continue;
                }

                for (var index = 0; index < block.Statements.Length; index++)
                {
                    Host(block.Id, index, block.Statements[index]);
                }
            }

            Inlined();
            if (_landed == 0)
            {
                return (method, 0);
            }

            var blocks = new List<SemanticBlock>(method.Blocks.Count);
            foreach (var block in method.Blocks)
            {
                var statements = block.Statements;
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    if (_stores.TryGetValue((block.Id, index), out var direct))
                    {
                        statement = direct;
                    }

                    if (_nodes.TryGetValue((block.Id, index), out var nodes))
                    {
                        statement = SemanticExpressionMap.Map(statement, expression =>
                            expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" }
                            && nodes.TryGetValue(SemanticDump.Expression(expression), out var replacement)
                                ? replacement
                                : expression);
                    }

                    if (_values.TryGetValue((block.Id, index), out var value) && statement is SemanticStatement.Assign assign)
                    {
                        statement = assign with { Value = value };
                    }

                    if (!ReferenceEquals(statement, block.Statements[index]))
                    {
                        statements = statements.SetItem(index, statement);
                    }
                }

                blocks.Add(ReferenceEquals(statements, block.Statements) ? block : block with { Statements = statements });
            }

            if (s_trace)
            {
                Console.Error.WriteLine($"[origin-frame-read] {method.Method} landed={_landed}");
            }

            return (AccessPathFolding.WithBlocks(method, blocks), _landed);
        }

        /// <summary>宿主自己的读：结点 → 读指令与读到的字节（<see cref="OriginFrameNodes"/>）→ 那几个字节上唯一到达的存储值。</summary>
        private void Host(int block, int index, SemanticStatement statement)
        {
            HashSet<SemanticExpression>? covered = null;
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (covered is not null && covered.Contains(expression))
                {
                    continue;
                }

                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound_part" }
                    && _nodes2.Read(expression) is var (position, start, end)
                    && frame.StoredValueAt(position, start, end) is { } value
                    && Name(value) is { } named)
                {
                    Register(block, index, expression, named);
                    // 里面的结点随它一起换掉，不再单独认。
                    covered ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                    covered.UnionWith(SemanticExpressionWalk.All(expression));
                }
                else if (expression is SemanticExpression.RuntimeIntrinsic through && IsAccess(through) && Direct(through) is { } literal)
                {
                    // 经指针的读，指针必然等于某个帧地址：写成字面上的帧访问（读的字节、位置都不变），后面按 sp+N 认格子的各趟才看得见它读的是哪一格。
                    Register(block, index, expression, literal);
                    covered ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                    covered.UnionWith(SemanticExpressionWalk.All(expression));
                }
            }

            // 经指针的写同理：地址那几个实参换成字面上的帧地址。
            if (statement is SemanticStatement.StoreIntrinsic { KnownAddressStart: { } addressAt } store
                && store.Arguments.Length - addressAt is 1 or 2
                && OriginScope.FormOf(store.Arguments[addressAt]) is { } pointer
                && (store.Arguments.Length - addressAt == 1
                    || SemanticConstants.TryInt64(store.Arguments[addressAt + 1], out var displacement) && (pointer = pointer.Offset(displacement)) is not null)
                && facts.Classify(pointer).Kind != AddressKind.Frame
                && frame.ExactAddress(pointer) is { } storedAt
                && FrameAddress(storedAt, store.Evidence) is { } address)
            {
                _stores[(block, index)] = store with { Arguments = [.. store.Arguments.Take(addressAt), .. address] };
                _landed++;
            }

            // `x8 = 令牌`：令牌局部直接赋给一颗寄存器局部，那颗局部正好是那次读的第 0 路输出时，它就是第 0 路。
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local source }
                && _nodes2.FirstLane(target, source) is var (at, low, high)
                && frame.StoredValueAt(at, low, high) is { } first
                && Name(first) is { } whole0)
            {
                _values[(block, index)] = whole0;
                _landed++;
            }
        }

        /// <summary>
        /// 经指针的读（结点的地址不是字面上的帧地址、却必然等于某个帧地址——指针是几路相同帧地址的汇合、从只存过那个地址的帧格里读回来的）
        /// 写成字面上的帧访问 <c>load(基址[, 位移])</c>。只换地址：读的是同样的字节，求值的位置不动。
        /// </summary>
        private SemanticExpression? Direct(SemanticExpression.RuntimeIntrinsic load) =>
            _nodes2.Address(load) is { } address
            && facts.Classify(address).Kind != AddressKind.Frame
            && frame.ExactAddress(address) is { } target
            && FrameAddress(target, load.Evidence) is { } literal
                ? load with { Arguments = literal }
                : null;

        /// <summary>帧地址 <c>入口 sp + target</c> 的字面写法：<c>(基址[, 位移])</c>，基址取方法里字面上的帧访问最常用的那颗。</summary>
        private System.Collections.Immutable.ImmutableArray<SemanticExpression>? FrameAddress(long target, Evidence.EvidenceSet evidence)
        {
            if (FrameBase() is not var (local, offset))
            {
                return null;
            }

            var displacement = target - offset;
            return displacement == 0
                ? [local]
                : [local, new SemanticExpression.Constant(displacement, new TypeConstraint.Integer(64, Signedness.Unknown, evidence), evidence)];
        }

        /// <summary>
        /// 入口块里只赋值一次、值正好是 <c>入口 sp + k</c> 的局部（序言之后的 sp、帧指针）里，被用得最多的那颗：
        /// 字面上的帧访问都拿它当基址，按 sp+N 认格子的各趟认的也是它。
        /// </summary>
        private (SemanticExpression.Local Base, long Offset)? FrameBase()
        {
            if (_frameBaseKnown)
            {
                return _frameBase;
            }

            _frameBaseKnown = true;
            var candidates = new Dictionary<int, (SemanticExpression.Local Local, long Offset)>();
            foreach (var statement in method.Blocks.FirstOrDefault(block => block.Id == method.EntryBlockId)?.Statements ?? [])
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local }
                    && _assignments.GetValueOrDefault(local.Id) == 1
                    && OriginScope.FormOf(local) is { } form
                    && facts.Classify(form) is { Kind: AddressKind.Frame, Offset: var offset })
                {
                    candidates[local.Id] = (local, offset);
                }
            }

            if (candidates.Count == 0)
            {
                return null;
            }

            var uses = new Dictionary<int, int>();
            foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                if (expression is SemanticExpression.Local used && candidates.ContainsKey(used.Id))
                {
                    uses[used.Id] = uses.GetValueOrDefault(used.Id) + 1;
                }
            }

            var best = candidates.Keys.OrderByDescending(id => uses.GetValueOrDefault(id)).ThenBy(id => id).First();
            return _frameBase = candidates[best];
        }

        /// <summary>
        /// 这颗 SSA 值在语义层叫什么：线性形正好是一颗入口值（经寄存器抄来抄去都一样），降层给它起过名（this / 形参 / MethodInfo），
        /// 宽度是整颗寄存器、或正好是那个形参自己的宽度（<c>int</c> 形参的低 32 位）。方法里给这个形参赋过值的不落（结点不再只指入口值）。
        /// </summary>
        private SemanticExpression? Name(SsaValueId value)
        {
            var form = facts.FormOf(value);
            if (!form.TrySingleRoot(out var root, out var offset)
                || offset != 0
                || root.Kind != OriginRootKind.Entry
                || OriginScope.EntryExpression(root.Value) is not { } expression
                || !facts.Method.Values.TryGetValue(root.Value, out var entry))
            {
                return null;
            }

            if (form.Width != entry.Width && form.Width != Bits(expression.Type))
            {
                return null;
            }

            return expression is SemanticExpression.Parameter parameter && _assignedParameters.Contains(parameter.Index) ? null : expression;
        }

        private static int Bits(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 64,
                TypeConstraint.Integer { Width: var bits } => bits,
                TypeConstraint.Float { Width: var bits } => bits,
                TypeConstraint.Enum { Underlying.Width: var bits } => bits,
                _ => 0
            };

        private void Register(int block, int index, SemanticExpression node, SemanticExpression replacement)
        {
            if (!_nodes.TryGetValue((block, index), out var nodes))
            {
                _nodes[(block, index)] = nodes = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
            }

            // 按写法记：改写是自底向上重建的，结点对象换了；同一句里写法相同的读是同一次读的同一路，值相同。
            if (nodes.TryAdd(SemanticDump.Expression(node), replacement))
            {
                _landed++;
            }
        }

        /// <summary>
        /// 并进来的被调函数体：按块的先后（体无环）逐句走，记住每颗只赋值一次的局部的值的线性形；「干净」= 从体的入口到这一句之前，
        /// 被调函数自己没有写过内存、没有调用过别的函数——这时它读到的宿主帧就是那条调用指令执行之前的帧。
        /// </summary>
        private void Inlined()
        {
            if (inlinedAt.Count == 0)
            {
                return;
            }

            var blocks = method.Blocks.Where(block => inlinedAt.ContainsKey(block.Id)).ToDictionary(block => block.Id);
            var predecessors = blocks.Keys.ToDictionary(id => id, _ => new List<int>());
            foreach (var block in blocks.Values)
            {
                foreach (var successor in SemanticReachability.StatementSuccessors(block))
                {
                    if (predecessors.TryGetValue(successor, out var list) && ReferenceEquals(inlinedAt[successor], inlinedAt[block.Id]))
                    {
                        list.Add(block.Id);
                    }
                }
            }

            // 前驱都走过了才走这一块（体无环；真有环的剩下那些按「不干净」处理，只是落不了地）。
            var cleanAfter = new Dictionary<int, bool>();
            var pending = blocks.Keys.Order().ToList();
            while (pending.Count > 0)
            {
                var ready = pending.FirstOrDefault(id => predecessors[id].All(cleanAfter.ContainsKey), -1);
                var id = ready >= 0 ? ready : pending[0];
                pending.Remove(id);
                var clean = ready >= 0 && predecessors[id].All(predecessor => cleanAfter[predecessor]);
                var block = blocks[id];
                var site = inlinedAt[id];
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var effects = Effects(statement);
                    // 这一句里的读都在它自己的那一处写 / 调用之前求值；一句里有两处以上说不清先后，不认。
                    Body(id, index, statement, clean && effects <= 1 ? site : null);
                    clean &= effects == 0;
                }

                cleanAfter[id] = clean;
            }
        }

        private static int Effects(SemanticStatement statement)
        {
            var count = statement is SemanticStatement.StoreIntrinsic or SemanticStatement.Assign { Target: not SemanticExpression.Local } ? 1 : 0;
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Lambda
                    or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or ['s', 't', 'o', 'r', 'e', '.', ..] })
                {
                    count++;
                }
            }

            return count;
        }

        /// <param name="reads">这一句里的读按哪条调用指令的位置问帧模型；为空表示这一句不干净，只能用已经记下的值。</param>
        private void Body(int block, int index, SemanticStatement statement, SsaOperation? reads)
        {
            HashSet<SemanticExpression>? covered = null;
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (covered is not null && covered.Contains(expression))
                {
                    continue;
                }

                // 单颗 8 字节的读；成对读的一路只认直接赋给 64 位通用寄存器局部的（见下），不在这里认。
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                    && Read(load, reads) is { } value
                    && Name(value) is { } named)
                {
                    Register(block, index, expression, named);
                    covered ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
                    covered.UnionWith(SemanticExpressionWalk.All(expression));
                }
            }

            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                || _assignments.GetValueOrDefault(target.Id) != 1)
            {
                return;
            }

            // 成对读（ldp x, x：16 字节两路）的令牌。
            if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: 16 } pair
                && reads is not null
                && Address(pair, reads) is { } address
                && facts.Classify(address) is { Kind: AddressKind.Frame, Offset: var offset })
            {
                _pairs[target.Id] = (reads, offset);
                return;
            }

            // 令牌的一路赋给 64 位通用寄存器局部：那颗局部就是那 8 个字节。
            var lane = target.PreferredName is ['x', ..]
                ? assign.Value switch
                {
                    SemanticExpression.Local token when _pairs.ContainsKey(token.Id) => Lane(token.Id, 0),
                    SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local token, SemanticExpression.Constant part] }
                        when _pairs.ContainsKey(token.Id) && SemanticConstants.TryInt64(part, out var number) && number is 0 or 1 => Lane(token.Id, (int)number),
                    _ => null
                }
                : null;
            if (lane is { } stored)
            {
                Remember(target.Id, facts.FormOf(stored));
                if (Name(stored) is { } named)
                {
                    _values[(block, index)] = named;
                    _landed++;
                }

                return;
            }

            if (Value(assign.Value, reads) is { } form)
            {
                Remember(target.Id, form);
            }
        }

        private void Remember(int local, LinearForm form)
        {
            if (form.Width == 64)
            {
                _known[local] = form;
            }
        }

        private SsaValueId? Lane(int token, int lane)
        {
            var (site, offset) = _pairs[token];
            var start = offset + lane * 8L;
            return frame.StoredValueAt(site, start, start + 8);
        }

        /// <summary>并进来的体里一次 8 字节的读读到的那颗存储值（地址是宿主帧上的一格、位置是调用指令）。</summary>
        private SsaValueId? Read(SemanticExpression.RuntimeIntrinsic load, SsaOperation? reads) =>
            reads is not null
            && load.AccessWidth == 8
            && Address(load, reads) is { } address
            && facts.Classify(address) is { Kind: AddressKind.Frame, Offset: var offset }
                ? frame.StoredValueAt(reads, offset, offset + 8)
                : null;

        /// <summary>读结点的地址线性形：<c>(基址[, 常数位移])</c>；带下标的问不出。</summary>
        private LinearForm? Address(SemanticExpression.RuntimeIntrinsic load, SsaOperation? reads)
        {
            if (load.Arguments.Length is 0 or > 2 || Value(load.Arguments[0], reads) is not { } form)
            {
                return null;
            }

            if (load.Arguments.Length == 2)
            {
                if (!SemanticConstants.TryInt64(load.Arguments[1], out var displacement))
                {
                    return null;
                }

                form = form.Offset(displacement);
            }

            return form;
        }

        /// <summary>
        /// 一颗表达式的值的线性形（64 位）：宿主的 SSA 局部、形参、常数、加减；并进来的体里记下的局部、令牌的第 0 路（当地址用就是低 8 字节）；
        /// <paramref name="reads"/> 不为空时还有按那条调用指令的位置读帧读回来的值。问不出为空。
        /// </summary>
        private LinearForm? Value(SemanticExpression expression, SsaOperation? reads)
        {
            switch (expression)
            {
                case SemanticExpression.Local local when _known.TryGetValue(local.Id, out var known):
                    return known;
                case SemanticExpression.Local local when _pairs.ContainsKey(local.Id):
                    return Lane(local.Id, 0) is { } first ? Wide(facts.FormOf(first)) : null;
                case SemanticExpression.Local or SemanticExpression.Parameter:
                    return OriginScope.FormOf(expression);
                case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var bits):
                    return LinearForm.Const(bits, 64);
                case SemanticExpression.Binary { Operator: "+" or "-" } binary:
                {
                    var left = Value(binary.Left, reads);
                    var right = Value(binary.Right, reads);
                    return left is null || right is null ? null : binary.Operator == "+" ? left.Plus(right) : left.Minus(right);
                }

                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load when reads is not null:
                    return Read(load, reads) is { } value ? Wide(facts.FormOf(value)) : null;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: 16 } pair when reads is not null:
                    return Address(pair, reads) is { } address
                        && facts.Classify(address) is { Kind: AddressKind.Frame, Offset: var offset }
                        && frame.StoredValueAt(reads, offset, offset + 8) is { } low
                            ? Wide(facts.FormOf(low))
                            : null;
                default:
                    return null;
            }

            static LinearForm? Wide(LinearForm form) => form.Width == 64 ? form : null;
        }
    }
}
