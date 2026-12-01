using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// <c>ldp d1, d2, [x0, #0x10]</c> 接着按 lane 算（<c>fsub v2.2s, v2.2s, v4.2s</c>）：每一路就是一次 <c>ldr d</c>，读的是相邻的两个 float，不是一颗 double。
/// 成对读的令牌把这件事挡住了：<see cref="PackedLaneScalarization"/> 只认整颗的 <c>ldr d</c>，这一路的向量运算留下来，
/// 后面的趟把寄存器当 f64 打包成 <c>(Vector2)(load.compound_part(a.color, 1) - load.compound_part(b.color, 1))</c>。
/// 只拆有 lane 用法的那种；两路都只是整颗搬运或整颗当 double 用的不动。
/// </summary>
public static class VectorPairLoadSplitting
{
    private const string LaneRead = "load.compound_part";
    private const string LaneWrite = "insert.compound_part";

    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var mentions = new Dictionary<int, int>();
        var laneUsed = new HashSet<int>();
        var copies = new List<(int Target, int Source)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: SemanticExpression.Local src })
            {
                copies.Add((dst.Id, src.Id));
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.Local local:
                        mentions[local.Id] = mentions.GetValueOrDefault(local.Id) + 1;
                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: LaneRead or LaneWrite, Arguments: [SemanticExpression.Local source, ..] }:
                        laneUsed.Add(source.Id);
                        break;
                }
            }
        }

        // 局部经 φ 拷贝流到按 lane 读 / 写的后继局部时（如 ldp d0, d17 读出 Rect 后跨块汇合再按 lane 拆），
        // 源局部同样属于按 lane 使用的向量。
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (dst, src) in copies)
            {
                if (laneUsed.Contains(dst) && laneUsed.Add(src))
                {
                    changed = true;
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = statements.Length - 1; index >= 0; index--)
            {
                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local token,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: 16, Arguments: var addressing } load
                    }
                    && Parts(statements, index + 1, token.Id) is { Count: > 0 } parts
                    && mentions.GetValueOrDefault(token.Id) == parts.Count + 1
                    && Address(addressing) is var (address, displacement)
                    && parts.Any(part => laneUsed.Contains(part.Target.Id))
                    && parts.All(part => mentions.GetValueOrDefault(part.Target.Id) > 0))
                {
                    var builder = statements.ToBuilder();
                    foreach (var (at, target, lane, part) in parts)
                    {
                        var offset = new SemanticExpression.Constant(displacement + lane * 8, new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence), load.Evidence);
                        builder[at] = new SemanticStatement.Assign(
                            target,
                            new SemanticExpression.RuntimeIntrinsic("load.unknown", [address, offset], part.Type, part.Evidence) { AccessWidth = 8 },
                            part.Evidence);
                    }

                    builder.RemoveAt(index);
                    statements = builder.ToImmutable();
                    rewritten[block.Id] = block with { Statements = statements };
                }
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>紧跟在令牌后面的各路（降层就是这么排的）：一路 8 字节，读进 v 寄存器（定型成浮点或还没定型）。</summary>
    private static List<(int At, SemanticExpression.Local Target, long Lane, SemanticExpression.RuntimeIntrinsic Part)> Parts(
        ImmutableArray<SemanticStatement> statements,
        int start,
        int token)
    {
        var parts = new List<(int, SemanticExpression.Local, long, SemanticExpression.RuntimeIntrinsic)>();
        for (var index = start; index < statements.Length; index++)
        {
            if (statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: LaneRead,
                        AccessWidth: 8,
                        Arguments: [SemanticExpression.Local { Id: var source }, var laneArgument]
                    } part
                }
                || !IsVectorLanePart(target, part.Type)
                || source != token
                || !SemanticConstants.TryInt64(laneArgument, out var lane))
            {
                break;
            }

            parts.Add((index, target, lane, part));
        }

        return parts;
    }

    /// <summary>读进 FP/SIMD d 寄存器的 8 字节一路：标成浮点 / 未知，或被位置上的宿主结构体临时标成 ManagedValue 的 v 寄存器（绝不是通用寄存器 x/w）。</summary>
    private static bool IsVectorLanePart(SemanticExpression.Local target, TypeConstraint partType) =>
        partType is TypeConstraint.Float or TypeConstraint.Unknown
        || partType is TypeConstraint.ManagedValue
            && Analysis.Origins.OriginScope.IsGeneralRegisterWord(target) != true
            && target.PreferredName is ['v', _, ..] name
            && name[1..].All(char.IsAsciiDigit);

    private static (SemanticExpression Address, long Displacement)? Address(ImmutableArray<SemanticExpression> arguments)
    {
        var displacement = 0L;
        return arguments switch
        {
            [SemanticExpression.Local or SemanticExpression.Parameter] => (arguments[0], 0L),
            [SemanticExpression.Local or SemanticExpression.Parameter, var offset] when SemanticConstants.TryInt64(offset, out displacement) => (arguments[0], displacement),
            _ => null
        };
    }
}
