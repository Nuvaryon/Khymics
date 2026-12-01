using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义层的读结点对回机器事实：这颗结点是哪条读指令执行时读的、读的是帧上哪几个字节。
///
/// 「帧上的读」有两种：地址字面上是 <c>入口 sp + c</c> 的，和经一颗必然等于某个帧地址的指针的（帧模型 <see cref="FrameContents.AccessOf"/>：
/// 指针是几路相同帧地址的汇合、从只存过那个地址的帧格里读回来的——finally 里经「枚举器那一格的地址」读枚举器就是这种）。
///
/// 位置来自证据（结点带着原指令的地址，那条指令在机器 SSA 里正好一处读访存）；范围来自结点自己的地址线性形与访问宽度，
/// 并且必须落在那条指令读过的字节之内——旧的各趟会借同一条指令的证据另造结点（把一次 16 字节的读拆成两次 8 字节的读、
/// 只取其中一段），那样的结点读的是那条指令读过的一部分，位置仍然是它；地址落到那条指令没读过的地方的不认。
/// 成对读的令牌（<c>t = load.compound(…)</c>）的第 k 路（<c>load.compound_part(t, k)</c>）是那条指令的第 k 个输出。
/// </summary>
internal sealed class OriginFrameNodes
{
    private readonly OriginFacts _facts;
    private readonly FrameContents? _frame;

    /// <summary>只赋值一次、值是一次读的局部（成对读的令牌）→ 那次读。</summary>
    private readonly Dictionary<int, SemanticExpression.RuntimeIntrinsic> _tokens = [];

    public OriginFrameNodes(OriginFacts facts, SemanticMethod method, FrameContents? frame = null)
    {
        _facts = facts;
        _frame = frame;
        var assignments = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                continue;
            }

            assignments[local.Id] = assignments.GetValueOrDefault(local.Id) + 1;
            if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } token)
            {
                _tokens[local.Id] = token;
            }
        }

        foreach (var id in _tokens.Keys.Where(id => assignments[id] != 1).ToList())
        {
            _tokens.Remove(id);
        }

        Assignments = assignments;
    }

    /// <summary>每颗局部被赋值的次数。</summary>
    public IReadOnlyDictionary<int, int> Assignments { get; }

    /// <summary>这颗局部是一次读的令牌（只赋值一次）：那次读的结点。</summary>
    public SemanticExpression.RuntimeIntrinsic? TokenOf(SemanticExpression.Local local) => _tokens.GetValueOrDefault(local.Id);

    /// <summary>
    /// 宿主方法自己的一次帧上的读：<c>load.unknown(地址[, 位移])</c>、整颗的 <c>load.compound</c>、或令牌的第 k 路。
    /// 给出读指令（位置）和读到的字节范围 <c>[入口 sp + Start, 入口 sp + End)</c>；不是帧上的读、对不回唯一一条读指令、范围说不清的为空。
    /// </summary>
    public (SsaOperation Position, long Start, long End)? Read(SemanticExpression node)
    {
        switch (node)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var whole, SemanticExpression.Constant lane] }
                when SemanticConstants.TryInt64(lane, out var number):
            {
                var token = whole switch
                {
                    SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } inline => inline,
                    SemanticExpression.Local local => TokenOf(local),
                    _ => null
                };
                return token is not null
                    && Site(token) is { } site
                    && number >= 0
                    && number < site.Values.Length
                    && Address(token) is { } address
                    && address.Equals(site.Address)
                        ? Lane(site, (int)number)
                        : null;
            }

            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load:
            {
                if (Site(load) is not { } site
                    || Address(load) is not { } address
                    || StartOf(site) is not { } low
                    || StartOf(address, site, low) is not { } start)
                {
                    return null;
                }

                // 结点没记宽度时只认「就是那条指令的那一次读」（地址相同、读出一颗值）。
                var width = load.AccessWidth > 0 ? load.AccessWidth : address.Equals(site.Address) && site.Values.Length == 1 ? site.Size : 0;
                if (width <= 0 || start < low || start + width > low + site.Size)
                {
                    return null;
                }

                // 成对读（一条指令读出几颗值）：结点得落在其中一路之内，横跨两路的是「那一对」，不是一颗值。
                var lane = site.Size / site.Values.Length;
                return site.Values.Length == 1 || (start - low) / lane == (start + width - 1 - low) / lane ? (site.Operation, start, start + width) : null;
            }

            default:
                return null;
        }
    }

    /// <summary>令牌局部直接赋给一颗寄存器局部（<c>x8 = 令牌</c>），那颗局部正好是那次读的第 0 个输出：第 0 路。</summary>
    public (SsaOperation Position, long Start, long End)? FirstLane(SemanticExpression.Local target, SemanticExpression.Local source) =>
        TokenOf(source) is { } token
        && Site(token) is { Values.Length: > 1 } site
        && Address(token) is { } address
        && address.Equals(site.Address)
        && OriginScope.TryValue(target, out _, out var output)
        && site.Values[0] == output
            ? Lane(site, 0)
            : null;

    private (SsaOperation Position, long Start, long End) Lane(MemorySite site, int lane)
    {
        var width = site.Size / site.Values.Length;
        var start = StartOf(site)!.Value + (long)lane * width;
        return (site.Operation, start, start + width);
    }

    /// <summary>这处访存落在帧上的起点：地址字面上是帧地址，或（帧模型说）经必然等于某个帧地址的指针。</summary>
    private long? StartOf(MemorySite site) =>
        _facts.Classify(site.Address) is { Kind: AddressKind.Frame, Offset: var offset }
            ? offset
            : _frame is not null && _frame.IsThroughPointer(site.Operation) && _frame.AccessOf(site.Operation) is [var first, ..]
                ? first.Start
                : null;

    /// <summary>
    /// 结点自己的地址落在帧上哪里：字面上是帧地址的直接读出；否则它得是那条读指令的地址本身挪一个常数（经同一颗指针），
    /// 落点就是那条指令的落点挪同一个常数。
    /// </summary>
    private long? StartOf(LinearForm address, MemorySite site, long siteStart)
    {
        if (_facts.Classify(address) is { Kind: AddressKind.Frame, Offset: var direct })
        {
            return direct;
        }

        return address.Width == site.Address.Width && address.Minus(site.Address) is { IsConstant: true, Constant: var delta }
            ? siteStart + delta
            : null;
    }

    /// <summary>读结点的证据对上的那处帧上的读：指令地址上正好一处读访存、落在帧上、每路等宽。</summary>
    private MemorySite? Site(SemanticExpression.RuntimeIntrinsic load)
    {
        MemorySite? found = null;
        foreach (var item in load.Evidence.Items)
        {
            if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
            {
                continue;
            }

            foreach (var site in _facts.SitesAt(address))
            {
                if (site.IsStore)
                {
                    continue;
                }

                if (found is not null && !ReferenceEquals(found, site))
                {
                    return null;
                }

                found = site;
            }
        }

        return found is { Size: > 0, Values.Length: > 0 }
            && found.Size % found.Values.Length == 0
            && StartOf(found) is not null
                ? found
                : null;
    }

    /// <summary>
    /// 一句帧上的写（<c>store.*</c>）落在哪几个字节上：证据里的指令地址上正好一处写访存、地址线性形是 <c>入口 sp + c</c>。对不回唯一一条写指令的为空。
    /// </summary>
    public static (long Start, long End)? StoredRange(OriginFacts facts, SemanticStatement statement)
    {
        if (statement is not SemanticStatement.StoreIntrinsic)
        {
            return null;
        }

        MemorySite? found = null;
        foreach (var item in statement.Evidence.Items)
        {
            if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
            {
                continue;
            }

            foreach (var site in facts.SitesAt(address))
            {
                if (!site.IsStore)
                {
                    continue;
                }

                if (found is not null && !ReferenceEquals(found, site))
                {
                    return null;
                }

                found = site;
            }
        }

        return found is { Size: > 0 } && facts.Classify(found.Address) is { Kind: AddressKind.Frame, Offset: var offset }
            ? (offset, offset + found.Size)
            : null;
    }

    /// <summary>一句帧上的写（<c>store.*</c>）对上的那条存储指令：证据里的指令地址上正好一处写访存。对不回唯一一条的为空。</summary>
    public static SsaOperation? StoreOperation(OriginFacts facts, SemanticStatement statement)
    {
        if (statement is not SemanticStatement.StoreIntrinsic)
        {
            return null;
        }

        MemorySite? found = null;
        foreach (var item in statement.Evidence.Items)
        {
            if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
            {
                continue;
            }

            foreach (var site in facts.SitesAt(address))
            {
                if (!site.IsStore)
                {
                    continue;
                }

                if (found is not null && !ReferenceEquals(found, site))
                {
                    return null;
                }

                found = site;
            }
        }

        return found?.Operation;
    }

    /// <summary>
    /// 语义方法里还按「经指针」的写法留着的读对上的读指令：读结点（<c>load.*</c>、字段读）自己的地址不是字面上的帧地址——
    /// 它读的是哪一格，语义层的帧分析（按 <c>sp + N</c> 认格子）看不出来。地址字面上已是帧地址的读不在此列。
    /// </summary>
    public static HashSet<SsaOperation> PointerFormReads(OriginFacts facts, SemanticMethod method)
    {
        var result = new HashSet<SsaOperation>(ReferenceEqualityComparer.Instance);
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            switch (expression)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load:
                    if (AddressOf(load) is { } address && facts.Classify(address).Kind == AddressKind.Frame)
                    {
                        continue;
                    }

                    break;
                case SemanticExpression.Field { IsStatic: false }:
                    break;
                default:
                    continue;
            }

            foreach (var item in expression.Evidence.Items)
            {
                if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } at)
                {
                    continue;
                }

                foreach (var site in facts.SitesAt(at))
                {
                    if (!site.IsStore && facts.Classify(site.Address).Kind != AddressKind.Frame)
                    {
                        result.Add(site.Operation);
                    }
                }
            }
        }

        return result;
    }

    /// <summary>读结点的地址线性形：<c>(基址[, 常数位移])</c>；带下标的、基址问不出的为空。</summary>
    public LinearForm? Address(SemanticExpression.RuntimeIntrinsic load) => AddressOf(load);

    public static LinearForm? AddressOf(SemanticExpression.RuntimeIntrinsic load)
    {
        if (load.Arguments.Length is 0 or > 2 || OriginScope.FormOf(load.Arguments[0]) is not { } form)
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
}
