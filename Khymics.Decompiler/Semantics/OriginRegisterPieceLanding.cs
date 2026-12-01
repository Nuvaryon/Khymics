using System.Collections.Immutable;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 拼在一颗寄存器里的几颗标量（docs/ORIGIN_ENGINE.md §8.3，寄存器字节模型的第一块）。
///
/// 相邻的几个小字段，编译器常用一条宽指令一起搬：<c>ldr d0, [常量池]; str d0, [obj, #0x10]</c> 一次写下两个 int 字段
/// （迭代器的 <c>&lt;&gt;1__state = n; &lt;&gt;2__current = k;</c>），各条路只把自己的那 8 个字节装进同一颗寄存器再汇到同一条 <c>str</c>。
/// 那颗寄存器里不是「一个 64 位的值」，是几颗标量并排放着；每颗标量是什么、多宽，由**写它的那条存储**落在哪几个字段上定（消费者切片）。
///
/// 事实只有三样：存储地址的线性形与根的定性（是哪个对象的哪段字节）、metadata 的字段布局（这段字节正好是哪几个标量字段）、
/// 各处定义的字节内容（只读段上的读——那里的字节运行时不会变，读到的就是编译期常量；按排列广播的立即数）。
/// 做法：这颗局部的每一次使用都是这样一条整颗存储（切法相同）、每一次赋值都说得出每一片是什么时，把它按片拆成几颗局部——
/// 赋值各拆成几句，存储换成逐字段赋值。常量按字段的类型读（int 是整数、float 是 IEEE 位型、枚举是成员），不看位型「像不像」。
/// 有一处说不出就整颗不动。放在降层刚出来的地方：语句与指令还一一对应，汇合的各路都还是对同一颗局部的赋值。
/// </summary>
public static class OriginRegisterPieceLanding
{
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

    /// <summary>一片：在那颗值里的位移、字节数、落在哪个字段上。</summary>
    private sealed record Piece(int Offset, int Width, InstanceFieldBinding Field);

    /// <summary>一条整颗存储：在哪一块第几句、写到哪个对象上、切成哪几片。</summary>
    private sealed record Store(int Block, int Index, SemanticExpression Receiver, ImmutableArray<Piece> Pieces);

    public static (SemanticMethod Method, int Landed) Apply(SemanticMethod method, IInstanceFieldLookup? lookup, IConstantMemoryReader? memory)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null
            || OriginScope.Current is not { } facts
            || OriginScope.CurrentTypes is not { } types
            || !method.Blocks.SelectMany(block => block.Statements).Any(IsWholeStore))
        {
            return (method, 0);
        }

        var context = method.Method.DeclaringType;
        var stores = new Dictionary<int, List<Store>>();
        var assignments = new Dictionary<int, List<(int Block, int Index)>>();
        var reads = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                IEnumerable<SemanticExpression> read;
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var assigned })
                {
                    Add(assignments, target.Id, (block.Id, index));
                    read = SemanticExpressionWalk.All(assigned);
                }
                else
                {
                    read = SemanticExpressionWalk.All(statement);
                }

                foreach (var node in read)
                {
                    if (node is SemanticExpression.Local used)
                    {
                        reads[used.Id] = reads.GetValueOrDefault(used.Id) + 1;
                    }
                }

                if (IsWholeStore(statement)
                    && statement is SemanticStatement.StoreIntrinsic { Arguments: [SemanticExpression.Local carrier, ..] } store
                    && Layout(store, facts, types, lookup, context) is var (receiver, pieces))
                {
                    Add(stores, carrier.Id, new Store(block.Id, index, receiver, pieces));
                }
            }
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var replaced = new Dictionary<(int Block, int Index), ImmutableArray<SemanticStatement>>();
        var next = HfaReturnUseFolding.NextLocalId(method);
        var landed = 0;
        foreach (var (id, uses) in stores.OrderBy(pair => pair.Key))
        {
            // 每一次使用都是一条整颗存储（存储那一句里它只出现一次：当值），切法都一样；至少有一次赋值。
            if (reads.GetValueOrDefault(id) != uses.Count
                || !assignments.TryGetValue(id, out var defined)
                || uses.Any(use => !SameCut(use.Pieces, uses[0].Pieces)))
            {
                continue;
            }

            var cut = uses[0].Pieces;
            var total = cut[^1].Offset + cut[^1].Width;
            var carrier = (SemanticExpression.Local)((SemanticStatement.StoreIntrinsic)blocks[uses[0].Block].Statements[uses[0].Index]).Arguments[0];
            var locals = cut
                .Select((piece, order) => new SemanticExpression.Local(next + order, piece.Field.Key.Name, piece.Field.Type, carrier.Evidence))
                .ToImmutableArray();
            var rewritten = new Dictionary<(int Block, int Index), ImmutableArray<SemanticStatement>>();
            var complete = true;
            foreach (var (block, index) in defined)
            {
                var assign = (SemanticStatement.Assign)blocks[block].Statements[index];
                if (Slices(Undefined(assign.Value), cut, total, facts, lookup, memory, context) is not { } values)
                {
                    complete = false;
                    break;
                }

                rewritten[(block, index)] = [.. values.Select((value, order) => (SemanticStatement)new SemanticStatement.Assign(locals[order], value, assign.Evidence))];
            }

            if (!complete)
            {
                if (s_trace)
                {
                    Console.Error.WriteLine($"[origin-pieces?] {method.Method.Name} {carrier.PreferredName}#{id}：{uses.Count} 条整颗存储（{string.Join("+", cut.Select(piece => piece.Field.Key.Name))}），有一处赋值说不出各片是什么");
                }

                continue;
            }

            foreach (var use in uses)
            {
                var store = blocks[use.Block].Statements[use.Index];
                rewritten[(use.Block, use.Index)] =
                [
                    .. use.Pieces.Select((piece, order) => (SemanticStatement)new SemanticStatement.Assign(
                        new SemanticExpression.Field(piece.Field.Key, use.Receiver, false, piece.Field.Type, store.Evidence),
                        locals[order],
                        store.Evidence))
                ];
            }

            foreach (var (at, statements) in rewritten)
            {
                replaced[at] = statements;
            }

            next += cut.Length;
            landed++;
            if (s_trace)
            {
                Console.Error.WriteLine($"[origin-pieces] {method.Method.Name} {carrier.PreferredName}#{id} 按 {string.Join(" + ", cut.Select(piece => $"{piece.Field.Key.Name}:{piece.Width}"))} 拆开：{defined.Count} 处赋值、{uses.Count} 条存储");
            }
        }

        if (landed == 0)
        {
            return (method, 0);
        }

        // 赋进来的是另一颗局部、而那颗局部每一次赋的都是「没有定义」的占位（被调用破坏的寄存器经汇合抄过来）：它也没有定义。
        SemanticExpression Undefined(SemanticExpression value) =>
            value is SemanticExpression.Local copied
            && assignments.TryGetValue(copied.Id, out var sources)
            && sources.Select(at => ((SemanticStatement.Assign)blocks[at.Block].Statements[at.Index]).Value).ToList() is { Count: > 0 } origins
            && origins.All(origin => origin is SemanticExpression.Unknown)
                ? origins[0]
                : value;

        var result = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            if (!Enumerable.Range(0, block.Statements.Length).Any(index => replaced.ContainsKey((block.Id, index))))
            {
                result.Add(block);
                continue;
            }

            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (replaced.TryGetValue((block.Id, index), out var instead))
                {
                    statements.AddRange(instead);
                }
                else
                {
                    statements.Add(block.Statements[index]);
                }
            }

            result.Add(block with { Statements = statements.ToImmutable() });
        }

        return (AccessPathFolding.WithBlocks(method, result), landed);

        static void Add<T>(Dictionary<int, List<T>> map, int key, T item)
        {
            if (!map.TryGetValue(key, out var list))
            {
                map[key] = list = [];
            }

            list.Add(item);
        }
    }

    /// <summary>一条指令把一颗局部整颗写进内存（降层记了值的个数是 1、宽度至少 2 字节）。</summary>
    private static bool IsWholeStore(SemanticStatement statement) =>
        statement is SemanticStatement.StoreIntrinsic
        {
            Name: "store.unknown",
            ValueCount: 1,
            AccessWidth: >= 2,
            Arguments: [SemanticExpression.Local, _, ..]
        };

    private static bool SameCut(ImmutableArray<Piece> left, ImmutableArray<Piece> right) =>
        left.Length == right.Length
        && left.Zip(right).All(pair => pair.First.Offset == pair.Second.Offset
            && pair.First.Width == pair.Second.Width
            && TypeConstraintShape.Same(pair.First.Field.Type, pair.Second.Field.Type));

    /// <summary>
    /// 这条存储写的那段字节正好是某个对象上连着的几个标量字段（至少两个，中间没有空档，首尾对齐）：对象的写法与切法。
    /// 对象是入口时就有名字的（this / 形参），或者存储的基址实参本身就是它。
    /// </summary>
    private static (SemanticExpression Receiver, ImmutableArray<Piece> Pieces)? Layout(
        SemanticStatement.StoreIntrinsic store,
        OriginFacts facts,
        OriginTypes types,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (OriginFrameNodes.StoreOperation(facts, store) is not { } operation
            || facts.SiteOfOperation(operation) is not { Values.Length: 1 } site
            || site.Size != store.AccessWidth
            || facts.Classify(types.Through(site.Address)) is not { Kind: AddressKind.Rooted, Base: var root, Offset: var start }
            || types.TypeOf(root).Object is not { } owner
            || lookup.IsValueType(owner, context) is not false)
        {
            return null;
        }

        var receiver = root.Kind == OriginRootKind.Entry
            ? OriginScope.EntryExpression(root.Value)
            : store.Arguments[1] is var named
              && OriginScope.FormOf(named) is { } form
              && form.TrySingleRoot(out var held, out var moved)
              && moved == 0
              && held == root
                ? named
                : null;
        if (receiver is null)
        {
            return null;
        }

        var pieces = ImmutableArray.CreateBuilder<Piece>();
        var cursor = start;
        var end = start + site.Size;
        while (cursor < end)
        {
            if (lookup.FindInstanceField(owner, cursor, context) is not { } field
                || ScalarWidth(field.Type, lookup, context) is not (> 0 and var width)
                || cursor + width > end)
            {
                return null;
            }

            pieces.Add(new Piece((int)(cursor - start), width, field));
            cursor += width;
        }

        return pieces.Count >= 2 ? (receiver, pieces.ToImmutable()) : null;
    }

    /// <summary>
    /// 标量字段占几个字节：整数 / 浮点 / 枚举 / 引用按类型；写成值类型键的基元与枚举（布局只有一个 <c>value__</c>）按体积——
    /// 认法是「这几个字节按它的类型解得成一颗字面量」（<see cref="ValueImageDecoding.Literal"/>）。结构体不是标量。
    /// </summary>
    private static int? ScalarWidth(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) =>
        FrameSlotPromotion.Width(type)
        ?? (type is TypeConstraint.ManagedValue { Type: { } key }
            && lookup.UnboxedInstanceSize(key, context) is > 0 and <= 8 and var size
            && ValueImageDecoding.Literal(type, new byte[size], lookup, context, EvidenceSet.Empty) is not null
                ? size
                : null);

    /// <summary>赋进来的这颗值按 <paramref name="cut"/> 切出来的各片；有一片说不出为空。</summary>
    private static ImmutableArray<SemanticExpression>? Slices(
        SemanticExpression value,
        ImmutableArray<Piece> cut,
        int total,
        OriginFacts facts,
        IInstanceFieldLookup lookup,
        IConstantMemoryReader? memory,
        TypeKey context)
    {
        // 没有定义的值（入口时寄存器里的残值、被调用破坏的）：各片也没有定义。这种赋值只在到不了那条存储的路上。
        if (value is SemanticExpression.Unknown undefined)
        {
            return [.. cut.Select(piece => (SemanticExpression)(undefined with { Type = piece.Field.Type }))];
        }

        if (Image(value, total, facts, memory) is not { } image)
        {
            return null;
        }

        var slices = ImmutableArray.CreateBuilder<SemanticExpression>(cut.Length);
        foreach (var piece in cut)
        {
            if (ValueImageDecoding.Literal(piece.Field.Type, image.AsSpan(piece.Offset, piece.Width), lookup, context, value.Evidence) is not { } literal)
            {
                return null;
            }

            slices.Add(literal);
        }

        return slices.MoveToImmutable();
    }

    /// <summary>
    /// 这颗值的前 <paramref name="total"/> 个字节是编译期就定下的：只读段上的读（地址按来源是镜像里的常数地址，那一段不可写），
    /// 或立即数 / 按排列广播的立即数。
    /// </summary>
    private static byte[]? Image(SemanticExpression value, int total, OriginFacts facts, IConstantMemoryReader? memory)
    {
        if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" }
            && memory is not null
            && OriginScope.FormOf(value) is { } form
            && form.TrySingleRoot(out var root, out var offset)
            && offset == 0
            && root.Kind == OriginRootKind.Memory
            && facts.LoadOf(root.Value) is { Values.Length: 1 } site
            && site.Size >= total
            && facts.Classify(site.Address) is { Kind: AddressKind.Image, Offset: var address }
            && memory.IsReadOnly(unchecked((ulong)address), total)
            && memory.TryRead(unchecked((ulong)address), total, out var data)
            && data.Length >= total)
        {
            return data;
        }

        return ValueImageDecoding.TryImage(value, out var image, out var defined) && defined >= total && image.Length >= total ? image : null;
    }
}
