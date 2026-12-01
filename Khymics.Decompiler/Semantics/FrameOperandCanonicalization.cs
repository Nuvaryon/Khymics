using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record FrameOperandCanonicalizationResult(SemanticMethod Method, int Folded);

/// <summary>
/// 访存的帧地址只留一种写法：<c>(栈指针局部, 位移)</c>。
///
/// 位移装不进一条访存指令时地址分两步算：<c>sub x13, x29, #8; stur x10, [x13, #-256]</c>（<c>stur</c> 的位移只到 ±256；
/// 有 alloca 的方法 sp 不定、只能从帧指针往下数，帧一过 256 字节就全是这种写法），<c>add x8, sp, #1, lsl #12; str x9, [x8, #784]</c> 同理。
/// 降层后基址是另一个局部（<c>x13 = sp - 8</c>），单次使用的还会被代成 <c>load((sp - 8), -256)</c>。帧上的各趟按
/// (基址局部, 位移) 记格子：同一格的写记在 x13 名下、读顺着定义记在 sp 名下，两边对不上——读前递不了，那次写还被当成
/// 没人读的死写删掉（UniTask 的 <c>WhenAllPromise&lt;T1…T11&gt;</c>：溢出到帧上的 alloca 指针没了，读它的地方留成 load.unknown）。
///
/// 基址顺着「单定义局部 = 局部 ± 常数」和内联的 ± 常数一路回到栈指针局部时（摊法与别处认帧地址用的 <see cref="FrameAddresses"/> 是同一份），
/// 把常数并进位移。只改访存操作数：交给调用、存进内存的地址值本来就按值看，不动。途中每个局部都只赋值一次，栈指针局部自己也是，
/// 所以算式在用处的值就是定义处的值。
/// </summary>
public static class FrameOperandCanonicalization
{
    public static FrameOperandCanonicalizationResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        // 栈指针的各版是锚点，不往它们的定义里走（两步开帧的 `sp2 = sp1 - N`）：直接访存写的是哪一版，派生地址就并到哪一版上。
        var anchors = method.Blocks.SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .Where(IsStackPointer)
            .Select(local => local.Id)
            .ToHashSet();
        var definitions = SemanticDefinitions.Collect(method)
            .Where(pair => !anchors.Contains(pair.Key))
            .ToDictionary(pair => pair.Key, pair => pair.Value);
        var reassigned = Reassigned(method);
        // 基址局部除了当访存基址之外还按值用过（交给调用、存进内存、拷给别的局部、当上新的栈指针）：别处就是凭这颗局部认那块存储的——
        // alloca 出来的缓冲 `sub x19, sp, #16; mov sp, x19; mov x2, x19; bl UnBoxNullable; ldr x0, [x19]`，读写成 (sp, -16) 之后
        // 和交给调用的 x19 对不上，结果读不回来（Newtonsoft JsonTextReader.ReadAsInt32）。这样的基址不动。
        var values = UsedAsValues(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                var next = SemanticExpressionRewrite.Statement(statements[index], Load);
                if (next is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
                {
                    next = Store(store);
                }

                if (!ReferenceEquals(next, statements[index]))
                {
                    statements = statements.SetItem(index, next);
                }
            }

            if (!statements.Equals(block.Statements))
            {
                rewritten[block.Id] = block with { Statements = statements };
            }
        }

        return folded == 0
            ? new FrameOperandCanonicalizationResult(method, 0)
            : new FrameOperandCanonicalizationResult(SemanticReachability.KeepReachable(method, rewritten), folded);

        SemanticExpression Load(SemanticExpression node)
        {
            if (node is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: { Length: 1 or 2 } arguments } load)
            {
                return node;
            }

            var displacement = 0L;
            if (arguments.Length == 2 && !SemanticConstants.TryInt64(arguments[1], out displacement)
                || arguments[0] is SemanticExpression.Local { Id: var basis } && values.Contains(basis)
                || !TryStackPointerOffset(arguments[0], definitions, reassigned, out var root, out var delta))
            {
                return node;
            }

            folded++;
            return load with { Arguments = Operand([], root, displacement + delta, arguments.Length == 2 ? arguments[1] : null, load.Evidence) };
        }

        SemanticStatement Store(SemanticStatement.StoreIntrinsic store)
        {
            if (DestinationIndex(store) is not { } at)
            {
                return store;
            }

            var displaced = at + 1 < store.Arguments.Length ? store.Arguments[at + 1] : null;
            var displacement = 0L;
            if (displaced is not null && !SemanticConstants.TryInt64(displaced, out displacement)
                || store.Arguments[at] is SemanticExpression.Local { Id: var basis } && values.Contains(basis)
                || !TryStackPointerOffset(store.Arguments[at], definitions, reassigned, out var root, out var delta))
            {
                return store;
            }

            folded++;
            return store with { Arguments = Operand(store.Arguments[..at], root, displacement + delta, displaced, store.Evidence) };
        }
    }

    /// <summary>
    /// <paramref name="expression"/> 是不是「栈指针局部 ± 常数」的派生地址（本身就是栈指针局部的不算）：给出那个栈指针局部和总位移。
    /// 地址算式照 <see cref="FrameAddresses.TryFlatten"/> 摊（单定义局部、± 常数、ptr.add 一族）；<paramref name="definitions"/> 里没有栈指针局部自己的定义，
    /// 所以摊到最近的那一版栈指针就停。
    /// </summary>
    internal static bool TryStackPointerOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> reassigned,
        out SemanticExpression.Local root,
        out long offset)
    {
        root = null!;
        if (!FrameAddresses.TryFlatten(expression, definitions, null, chaseLoads: false, out var flattened, out offset)
            || flattened is not SemanticExpression.Local anchor
            || !IsStackPointer(anchor)
            || expression is SemanticExpression.Local { Id: var direct } && direct == anchor.Id
            || reassigned.Contains(anchor.Id))
        {
            return false;
        }

        root = anchor;
        return true;
    }

    /// <summary>
    /// 基址实参的下标：<c>store.unknown(值, 基址[, 位移])</c>；<c>store.compound(值, 基址[, 位移])</c> / <c>(值, 值, 基址[, 位移])</c>。
    /// 末参不是常数的三 / 四个实参（寄存器当位移）不认。
    /// </summary>
    private static int? DestinationIndex(SemanticStatement.StoreIntrinsic store)
    {
        var displaced = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _);
        return (store.Name, store.Arguments.Length) switch
        {
            (_, 2) => 1,
            ("store.unknown", 3) when displaced => 1,
            ("store.compound", 3) => displaced ? 1 : 2,
            ("store.compound", 4) when displaced => 2,
            _ => null
        };
    }

    /// <summary>栈指针的某一版。</summary>
    private static bool IsStackPointer(SemanticExpression.Local local) => local.PreferredName is "sp" or "wsp";

    private static ImmutableArray<SemanticExpression> Operand(
        ImmutableArray<SemanticExpression> values,
        SemanticExpression.Local root,
        long displacement,
        SemanticExpression? displaced,
        EvidenceSet evidence)
    {
        var operand = values.Add(root);
        return displaced is null && displacement == 0
            ? operand
            : operand.Add(new SemanticExpression.Constant(
                displacement,
                displaced?.Type ?? new TypeConstraint.Integer(64, Signedness.Signed, evidence),
                displaced?.Evidence ?? evidence));
    }

    /// <summary>除了当访存基址（和被赋值）之外还出现过的局部：它的值在别处按值用了。</summary>
    private static HashSet<int> UsedAsValues(SemanticMethod method)
    {
        var uses = new Dictionary<int, int>();
        var bases = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.Local local:
                        uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local basis, ..] }:
                        bases[basis.Id] = bases.GetValueOrDefault(basis.Id) + 1;
                        break;
                }
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
            {
                uses[target.Id] = uses.GetValueOrDefault(target.Id) - 1;
            }

            if (statement is SemanticStatement.StoreIntrinsic store
                && DestinationIndex(store) is { } at
                && store.Arguments[at] is SemanticExpression.Local destination)
            {
                bases[destination.Id] = bases.GetValueOrDefault(destination.Id) + 1;
            }
        }

        return [.. uses.Where(pair => pair.Value > bases.GetValueOrDefault(pair.Key)).Select(pair => pair.Key)];
    }

    /// <summary>赋值不止一次的局部（<c>x = x</c> 不算赋值，口径同 <see cref="SemanticDefinitions.Collect(SemanticMethod)"/>）。</summary>
    private static HashSet<int> Reassigned(SemanticMethod method)
    {
        var once = new HashSet<int>();
        var reassigned = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && !(value is SemanticExpression.Local { Id: var copied } && copied == target.Id)
                && !once.Add(target.Id))
            {
                reassigned.Add(target.Id);
            }
        }

        return reassigned;
    }
}
