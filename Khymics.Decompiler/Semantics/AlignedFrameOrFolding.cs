using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record AlignedFrameOrFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// clang 知道帧地址的低 4 位：入口 sp 按 16 字节对齐（AAPCS64 的公共接口约束），开槽和槽位移也都是已知常量。
/// 取「帧地址 + 小常量」时它常用按位或代替加法：<c>add x8, sp, #0x50; orr x23, x8, #4</c> 是 <c>&amp;position.y</c>，
/// <c>mov x9, sp; orr x21, x9, #4</c> 是帧上那颗结构体偏移 4 的字段。按位或认不出是地址算术，帧上的各趟都对不上这一格，
/// 留成 <c>(num + 80) | 4L</c>，还会按用法被当成 float / int 值写出来。
///
/// 基址相对入口 sp 的位移已知，常量的位全落在低 4 位、且和位移的低 4 位没有共同的位时，或就是加：换成 <c>基址 + c</c>。
/// 更高的位取决于入口 sp 本身，不认。
///
/// 基址也可以是「空指针或帧地址」二选一（<c>csel x8, xzr, x9, lt; orr x21, x8, #4</c>：LLVM 把后面一条分支的条件提前算进地址，
/// 走到这次写的那条路上选中的总是帧地址）。结果只拿来当读写的基址时，选中空指针那一臂就是往 4 号地址写、必然出错，
/// 编译出来的代码不会这样走：这个地址就是帧地址 + c。
/// </summary>
public static class AlignedFrameOrFolding
{
    private const long StackAlignment = 16;

    public static AlignedFrameOrFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var (occurrences, addressOnly) = AddressUses(method);
        var folded = 0;
        var result = method;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Binary { Operator: "|" } or
                    } assign
                    && addressOnly.Contains(target.Id)
                    && Split(or) is ({ } constant, SemanticExpression.Local chosen)
                    && occurrences.GetValueOrDefault(chosen.Id) == 1
                    && definitions.TryGetValue(chosen.Id, out var selected)
                    && FrameArm(selected) is { } frame
                    && Aligned(frame, constant, definitions))
                {
                    statements = statements.SetItem(index, assign with
                    {
                        Value = or with { Operator = "+", Left = ReferenceEquals(or.Left, chosen) ? frame : or.Left, Right = ReferenceEquals(or.Right, chosen) ? frame : or.Right }
                    });
                    folded++;
                }
            }

            if (!statements.Equals(block.Statements))
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements, block.ExceptionSuccessors);
            }
        }

        if (rewritten.Count > 0)
        {
            result = SemanticReachability.KeepReachable(method, rewritten);
        }

        result = SemanticExpressionMap.Map(result, expression =>
        {
            if (expression is not SemanticExpression.Binary { Operator: "|" } or
                || Split(or) is not ({ } constant, { } basis)
                || !Aligned(basis, constant, definitions))
            {
                return expression;
            }

            folded++;
            return or with { Operator = "+" };
        });

        return folded == 0
            ? new AlignedFrameOrFoldingResult(method, 0)
            : new AlignedFrameOrFoldingResult(result, folded);
    }

    private static (long? Constant, SemanticExpression? Basis) Split(SemanticExpression.Binary or) =>
        SemanticConstants.TryInt64(or.Left, out var left)
            ? (left, or.Right)
            : SemanticConstants.TryInt64(or.Right, out var right) ? (right, or.Left) : (null, null);

    /// <summary>基址相对入口 sp 的位移已知，常量只落在低 4 位、且和位移的低 4 位不相交：或就是加。</summary>
    private static bool Aligned(SemanticExpression basis, long constant, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        constant is > 0 and < StackAlignment
        && FramePointerAddressFolding.TryOffsetFromLostFrame(basis, definitions, out var offset)
        && ((offset & (StackAlignment - 1)) & constant) == 0;

    /// <summary><c>select(c, 0, 帧地址)</c> / <c>select(c, 帧地址, 0)</c> 里帧地址那一臂。</summary>
    private static SemanticExpression? FrameArm(SemanticExpression selected) =>
        selected is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }
            ? IsNull(whenTrue) ? whenFalse : IsNull(whenFalse) ? whenTrue : null
            : null;

    private static bool IsNull(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0;

    /// <summary>
    /// 写的地址实参：<c>store.unknown(值, 基址[, 位移])</c>；<c>store.compound(值, 值, 基址, 位移)</c>；三个实参的 compound 是
    /// <c>(值, 基址, 位移)</c>（<c>str q</c>）或 <c>(值, 值, 基址)</c>，末参是常量才是位移。
    /// </summary>
    private static SemanticExpression? StoreBase(string store, ImmutableArray<SemanticExpression> arguments) =>
        store == "store.compound"
            ? arguments.Length switch
            {
                >= 4 => arguments[2],
                3 => SemanticConstants.TryInt64(arguments[2], out _) ? arguments[1] : arguments[2],
                2 => arguments[1],
                _ => null
            }
            : arguments.Length >= 2 ? arguments[1] : null;

    /// <summary>
    /// 每个局部出现了几次（赋值目标不算），以及哪些局部每次出现都是读写的基址（<c>load.*</c> 的首个实参、<c>store.*</c> 的地址实参）。
    /// </summary>
    private static (Dictionary<int, int> Occurrences, HashSet<int> AddressOnly) AddressUses(SemanticMethod method)
    {
        var occurrences = new Dictionary<int, int>();
        var asAddress = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local local
                    && !(statement is SemanticStatement.Assign { Target: var assigned } && ReferenceEquals(assigned, local)))
                {
                    occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
                }

                if (expression is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [SemanticExpression.Local loaded, ..] }
                    && name.StartsWith("load.", StringComparison.Ordinal)
                    && name != "load.compound_part")
                {
                    asAddress[loaded.Id] = asAddress.GetValueOrDefault(loaded.Id) + 1;
                }
            }

            if (statement is SemanticStatement.StoreIntrinsic { Name: var store, Arguments: var arguments }
                && store.StartsWith("store.", StringComparison.Ordinal)
                && StoreBase(store, arguments) is SemanticExpression.Local stored)
            {
                asAddress[stored.Id] = asAddress.GetValueOrDefault(stored.Id) + 1;
            }
        }

        return (occurrences, occurrences
            .Where(entry => entry.Value > 0 && asAddress.GetValueOrDefault(entry.Key) == entry.Value)
            .Select(entry => entry.Key)
            .ToHashSet());
    }
}
