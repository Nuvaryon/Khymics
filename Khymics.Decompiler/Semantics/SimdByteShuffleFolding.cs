using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>向量指令的排布（<c>v1.4h</c> 是 4 条 2 字节的元素），降层时从操作数文本取，记在证据上。</summary>
internal static class VectorFormatEvidence
{
    private const string Rule = "lowering.vector-format";

    public static EvidenceSet Tag(EvidenceSet evidence, int elementBytes, int count) =>
        evidence.Union(new EvidenceSet(
        [
            new EvidenceRef(
                EvidenceSourceKind.Derived,
                EvidenceConfidence.Fact,
                Rule,
                string.Create(CultureInfo.InvariantCulture, $"{elementBytes}x{count}"))
        ]));

    public static (int ElementBytes, int Count)? Read(EvidenceSet evidence)
    {
        if (evidence.Items.IsDefaultOrEmpty)
        {
            return null;
        }

        foreach (var item in evidence.Items)
        {
            if (item.RuleId == Rule
                && item.Note.IndexOf('x', StringComparison.Ordinal) is > 0 and var at
                && int.TryParse(item.Note.AsSpan(0, at), NumberStyles.Integer, CultureInfo.InvariantCulture, out var element)
                && int.TryParse(item.Note.AsSpan(at + 1), NumberStyles.Integer, CultureInfo.InvariantCulture, out var count))
            {
                return (element, count);
            }
        }

        return null;
    }

    /// <summary>操作数文本打头的目的寄存器的排布：<c>v0.8h, v0.8b, #0</c> → (2, 8)。</summary>
    public static (int ElementBytes, int Count)? Parse(string? operandText)
    {
        if (operandText is null)
        {
            return null;
        }

        var dot = operandText.IndexOf('.', StringComparison.Ordinal);
        if (dot < 0)
        {
            return null;
        }

        var end = dot + 1;
        while (end < operandText.Length && char.IsAsciiDigit(operandText[end]))
        {
            end++;
        }

        if (end >= operandText.Length
            || !int.TryParse(operandText.AsSpan(dot + 1, end - dot - 1), NumberStyles.Integer, CultureInfo.InvariantCulture, out var count))
        {
            return null;
        }

        return operandText[end] switch
        {
            'b' => (1, count),
            'h' => (2, count),
            's' => (4, count),
            'd' => (8, count),
            _ => null
        };
    }
}

/// <summary>
/// clang 的 SLP 向量化把几次相邻字段的拷贝并成一次宽读 + 一串重排 + 一次宽写：
/// <c>ldur s0, [x8, #0x15]; ushll v0.8h, v0.8b, #0; rev32 v1.4h, v0.4h; ext v0.8b, v1.8b, v0.8b, #4; xtn v0.8b, v0.8h; str s0, [x9]</c>
/// 就是四个 bool 按另一种次序写进另一个对象（colordots GameManager.SetABBehaviour）。这串指令不做算术，只搬字节：逐字节求出结果的每条 lane
/// 来自那次读的哪个字节，lane 是读里连续的一段时，它就是对那个位置的一次窄读。窄读放在原来那次宽读的位置（读的时机不变），之后按字段照常折。
/// 逐字节的按位运算（<c>eor / and / orr</c> 与一个每条 lane 都相同的常数：<c>movi v0.8b, #1; eor v0.8b, v1.8b, v0.8b</c> 是 SLP 把相邻 8 个 bool
/// 的取反并成一次）每个结果字节只取决于两个操作数同一位置的字节，同样逐字节跟：异或的常数记在字节上，窄读之后再异或回去。
/// 只要有一个字节说不清（不是这几种指令、读没有宽度、两边都是读来的字节），这条 lane 不动。
/// 整颗写回内存的（<c>stur q0, [x0, #0x24]</c> 一次写 16 个 bool）没有 lane 读可换：每个字节都来自同一次宽读的连续一段时，
/// 按目标对象的字段布局切成逐字段的写，每个字段的值是那次宽读里对应位置的窄读（再异或回常数）。字段要从切口处正好开始，盖不齐就不切。
/// </summary>
public static class SimdByteShuffleFolding
{
    /// <summary>
    /// 字节的来历：<see cref="Leaf"/> 是那次宽读的第 <see cref="Offset"/> 个字节再异或 <see cref="Mask"/>；
    /// <see cref="Leaf"/> 为 null 是常数字节 <see cref="Mask"/>（写 s / d 寄存器把高位清零的是 0）。
    /// </summary>
    private readonly record struct Piece(int? Leaf, int Offset, byte Mask = 0);

    private const int RegisterBytes = 16;

    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? fields = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.Roots).SelectMany(SemanticExpressionWalk.All)
                .Any(expression => expression is SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
                    && (IsShuffle(name) || name == "arm64.lane_splat" || name == "load.compound_part" && intrinsic.AccessWidth is 1 or 2)))
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var next = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.Roots)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var reads = new Dictionary<(int Leaf, int Offset, int Width), SemanticExpression.Local>();
        var constants = 0;
        var mapped = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local vector, var laneIndex]
                } part
                || !definitions.TryGetValue(vector.Id, out var definition)
                || !SemanticConstants.TryInt64(laneIndex, out var lane)
                || lane < 0
                || LaneWidth(part) is not { } width
                // 宽读本身按 1 / 2 字节一条取（8 字节常量池读切给四个 bool 字段）：第 k 条就是那次读第 k·宽 处的窄读。
                // 4 / 8 字节的 lane 读整颗宽读的，归按 lane 标量化的那几趟（浮点向量）。
                || !(definition is SemanticExpression.RuntimeIntrinsic { Name: var shuffle } && (IsShuffle(shuffle) || shuffle == "arm64.lane_splat")
                    || IsBytewise(definition)
                    || width is 1 or 2 && IsWideRead(definition, out _))
                || lane > RegisterBytes
                || (lane + 1) * width > RegisterBytes
                || Evaluate(vector, definitions, 0) is not { } bytes)
            {
                return expression;
            }

            var pieces = bytes.AsSpan((int)lane * width, width);
            // 这条 lane 每个字节都是常数（splat 的一条元素、和常数算过的那几个字节）：就是那个数。
            if (ConstantLane(pieces) is { } bits)
            {
                constants++;
                return new SemanticExpression.Constant(bits, part.Type is TypeConstraint.Integer ? part.Type : new TypeConstraint.Integer(width * 8, Signedness.Unknown, part.Evidence), part.Evidence);
            }

            if (pieces[0] is not { Leaf: { } leaf, Offset: var offset })
            {
                return expression;
            }

            var mask = 0UL;
            for (var index = 0; index < width; index++)
            {
                if (pieces[index] is not { Leaf: { } same } piece || same != leaf || piece.Offset != offset + index)
                {
                    return expression;
                }

                mask |= (ulong)piece.Mask << (index * 8);
            }

            var read = Read(leaf, offset, width, part.Type, part.Evidence);
            return mask == 0
                ? read
                : new SemanticExpression.Binary(
                    "^",
                    read,
                    new SemanticExpression.Constant(mask, new TypeConstraint.Integer(width * 8, Signedness.Unknown, part.Evidence), part.Evidence),
                    part.Type,
                    part.Evidence);
        });
        SemanticExpression.Local Read(int leaf, int offset, int width, TypeConstraint type, EvidenceSet evidence)
        {
            if (!reads.TryGetValue((leaf, offset, width), out var read))
            {
                reads[(leaf, offset, width)] = read = new SemanticExpression.Local(next++, null, type, evidence);
            }

            return read;
        }

        var split = new Dictionary<SemanticStatement, ImmutableArray<SemanticStatement>>(ReferenceEqualityComparer.Instance);
        if (fields is not null)
        {
            foreach (var statement in mapped.Blocks.SelectMany(block => block.Statements))
            {
                if (WholeStoreFields(statement, definitions, fields, method.Method.DeclaringType, Read) is { } assignments)
                {
                    split[statement] = assignments;
                }
            }
        }

        if (reads.Count == 0 && constants == 0)
        {
            return method;
        }

        var blocks = mapped.Blocks.Select(block =>
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (split.TryGetValue(statement, out var assignments))
                {
                    if (statements is null)
                    {
                        statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + reads.Count + assignments.Length);
                        statements.AddRange(block.Statements.Take(index));
                    }

                    statements.AddRange(assignments);
                    continue;
                }

                statements?.Add(statement);
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    || !reads.Keys.Any(key => key.Leaf == target.Id))
                {
                    continue;
                }

                if (statements is null)
                {
                    statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + reads.Count);
                    statements.AddRange(block.Statements.Take(index + 1));
                }

                foreach (var (key, read) in reads.Where(pair => pair.Key.Leaf == target.Id))
                {
                    statements.Add(new SemanticStatement.Assign(read, NarrowRead(definitions[key.Leaf], key.Offset, key.Width, read), read.Evidence));
                }
            }

            return statements is null ? block : block with { Statements = statements.ToImmutable() };
        });
        return AccessPathFolding.WithBlocks(mapped, blocks);
    }

    /// <summary>
    /// 整颗写回对象的 8 / 16 字节（<c>store.compound(v, obj, off)</c>，v 是重排 / 逐字节运算算出来的）：每个字节都来自同一次宽读的连续一段时，
    /// 按 <paramref name="fields"/> 给的布局从 off 起逐个字段切开——每个字段必须正好从切口开始、整个落在这次写里，宽 1 / 2 / 4 / 8 字节。
    /// 字段的值是宽读里对应位置的窄读，异或掩码非零再异或回去。盖不齐、有说不清的字节都返回 null。
    /// </summary>
    private static ImmutableArray<SemanticStatement>? WholeStoreFields(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup fields,
        TypeKey context,
        Func<int, int, int, TypeConstraint, EvidenceSet, SemanticExpression.Local> read)
    {
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.compound" or "store.unknown",
                AccessWidth: (8 or 16) and var total,
                Arguments: [SemanticExpression.Local vector, { Type: TypeConstraint.ManagedReference { Type: { } owner } } container, var displacement]
            } store
            || !SemanticConstants.TryInt64(displacement, out var start)
            || !definitions.TryGetValue(vector.Id, out var definition)
            || !(definition is SemanticExpression.RuntimeIntrinsic { Name: var shuffle } && IsShuffle(shuffle) || IsBytewise(definition))
            || Evaluate(definition, definitions, 0) is not { } bytes
            || bytes[0] is not { Leaf: { } leaf, Offset: var origin })
        {
            return null;
        }

        for (var index = 0; index < total; index++)
        {
            if (bytes[index] is not { Leaf: { } same } piece || same != leaf || piece.Offset != origin + index)
            {
                return null;
            }
        }

        var evidence = store.Evidence;
        var assignments = ImmutableArray.CreateBuilder<SemanticStatement>();
        for (var at = 0; at < total;)
        {
            if (fields.FindInstanceField(owner, start + at, context) is not { } field
                || FieldBytes(field.Type) is not ((1 or 2 or 4 or 8) and var width)
                || at + width > total)
            {
                return null;
            }

            var mask = 0UL;
            for (var index = 0; index < width; index++)
            {
                mask |= (ulong)bytes[at + index]!.Value.Mask << (index * 8);
            }

            SemanticExpression value = read(leaf, origin + at, width, field.Type, evidence);
            if (mask != 0)
            {
                value = new SemanticExpression.Binary(
                    "^",
                    value,
                    new SemanticExpression.Constant(mask, new TypeConstraint.Integer(width * 8, Signedness.Unknown, evidence), evidence),
                    field.Type,
                    evidence);
            }

            assignments.Add(new SemanticStatement.Assign(new SemanticExpression.Field(field.Key, container, false, field.Type, evidence), value, evidence));
            at += width;
        }

        return assignments.ToImmutable();
    }

    /// <summary>标量字段占几个字节；值类型、引用说不清（不在这里切）。</summary>
    private static int? FieldBytes(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Enum { Underlying.Width: var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Float { Width: (32 or 64) and var bits } => bits / 8,
            _ => null
        };

    /// <summary>一段字节全是常数时按小端拼成的数；有一个不是常数（或说不清）就是 null。</summary>
    private static ulong? ConstantLane(ReadOnlySpan<Piece?> pieces)
    {
        var bits = 0UL;
        for (var index = 0; index < pieces.Length; index++)
        {
            if (pieces[index] is not { Leaf: null, Mask: var value })
            {
                return null;
            }

            bits |= (ulong)value << (index * 8);
        }

        return bits;
    }

    /// <summary>逐字节的按位运算：结果的每个字节只取决于两个操作数同一位置的字节。</summary>
    private static bool IsBytewise(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "^" or "&" or "|" };

    private static bool IsShuffle(string name) =>
        name is "arm64.ushll" or "arm64.uxtl" or "arm64.xtn" or "arm64.ext"
            or "arm64.rev16" or "arm64.rev32" or "arm64.rev64"
            or "arm64.zip1" or "arm64.zip2" or "arm64.uzp1" or "arm64.uzp2" or "arm64.trn1" or "arm64.trn2";

    private static int? LaneWidth(SemanticExpression.RuntimeIntrinsic part)
    {
        if (part.AccessWidth > 0)
        {
            return part.AccessWidth;
        }

        return part.Type switch
        {
            TypeConstraint.Integer { Width: 1 or 8 } => 1,
            TypeConstraint.Integer { Width: 16 } => 2,
            TypeConstraint.Integer { Width: 32 } or TypeConstraint.Float { Width: 32 } => 4,
            TypeConstraint.Integer { Width: 64 } or TypeConstraint.Float { Width: 64 } => 8,
            _ => null
        };
    }

    /// <summary>那次宽读上偏移 <paramref name="offset"/> 处的一次窄读。</summary>
    private static SemanticExpression NarrowRead(SemanticExpression leaf, int offset, int width, SemanticExpression.Local read)
    {
        var evidence = read.Evidence;
        var (basis, start) = leaf switch
        {
            SemanticExpression.Field { Receiver: { } receiver } field when WideAccessEvidence.Read(field.Evidence) is { Offset: var at } => (receiver, at),
            SemanticExpression.RuntimeIntrinsic { Arguments: [var whole, var at] } when SemanticConstants.TryInt64(at, out var known) => (whole, known),
            SemanticExpression.RuntimeIntrinsic { Arguments: [var whole] } => (whole, 0L),
            _ => throw new InvalidOperationException("不是宽读")
        };
        return new SemanticExpression.RuntimeIntrinsic(
            "load.unknown",
            [basis, new SemanticExpression.Constant(start + offset, new TypeConstraint.Integer(64, Signedness.Unknown, evidence), evidence)],
            read.Type,
            evidence)
        {
            AccessWidth = width
        };
    }

    /// <summary>一颗 16 字节寄存器逐字节的来历；数组里 null 是说不清的字节。整颗都不认识就是 null。</summary>
    private static Piece?[]? Evaluate(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 16)
        {
            return null;
        }

        if (expression is SemanticExpression.Local local)
        {
            if (!definitions.TryGetValue(local.Id, out var definition))
            {
                return null;
            }

            return IsWideRead(definition, out var width)
                ? LeafBytes(local.Id, width)
                : Evaluate(definition, definitions, depth + 1);
        }

        // 降层把 `ext v.8b, #4` 一类的整格搬运写成 lane 的插入 / 取出（dv164 起）：同样只搬字节。
        // 插入：底座那几个字节换成插进来的值的头几个字节；取出：那一格的字节搬到最低位，其余为零（写标量寄存器清高位）；零常量 / Default 全是零。
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }:
            case SemanticExpression.Constant zero when IsZeroBits(zero):
            {
                var cleared = new Piece?[RegisterBytes];
                Array.Fill(cleared, new Piece(null, 0));
                return cleared;
            }

            case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var host, var laneArgument, var inserted] } insert
                when SemanticConstants.TryInt64(laneArgument, out var insertedLane) && insertedLane >= 0
                    && InsertUnit(insert, inserted) is { } unit
                    && (insertedLane + 1) * unit <= RegisterBytes:
            {
                if (Evaluate(host, definitions, depth + 1) is not { } below
                    || Evaluate(inserted, definitions, depth + 1) is not { } value)
                {
                    return null;
                }

                var merged = (Piece?[])below.Clone();
                Array.Copy(value, 0, merged, (int)insertedLane * unit, unit);
                return merged;
            }

            // 每条 lane 都是同一个整数常数（`movi v0.8b, #1`，元素宽是降层按排列记的）：寄存器总宽内逐元素铺开，之上是 0。
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.lane_splat",
                    Arguments: [SemanticExpression.Constant splatElement],
                    AccessWidth: (1 or 2 or 4 or 8) and var elementBytes,
                    Type: var splatType
                }
                when splatElement.Value is not (float or double)
                    && SemanticConstants.TryInt64(splatElement, out var elementValue)
                    && splatType switch
                    {
                        TypeConstraint.Float { Width: var floatBits } => floatBits,
                        TypeConstraint.Integer { Width: var integerBits } => integerBits,
                        _ => 0
                    } is (64 or 128) and var splatBits:
            {
                var splatted = new Piece?[RegisterBytes];
                for (var index = 0; index < RegisterBytes; index++)
                {
                    splatted[index] = new Piece(null, 0, index < splatBits / 8 ? (byte)((ulong)elementValue >> (index % elementBytes * 8)) : (byte)0);
                }

                return splatted;
            }

            case SemanticExpression.Binary { Operator: var bitwise, Left: var left, Right: var right } when IsBytewise(expression):
            {
                if (Evaluate(left, definitions, depth + 1) is not { } leftBytes
                    || Evaluate(right, definitions, depth + 1) is not { } rightBytes)
                {
                    return null;
                }

                var combined = new Piece?[RegisterBytes];
                for (var index = 0; index < RegisterBytes; index++)
                {
                    combined[index] = Combine(bitwise, leftBytes[index], rightBytes[index]);
                }

                return combined;
            }

            case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", AccessWidth: > 0 and var partWidth, Arguments: [var vector, var partLane] }
                when SemanticConstants.TryInt64(partLane, out var taken) && taken >= 0 && (taken + 1) * partWidth <= RegisterBytes:
            {
                if (Evaluate(vector, definitions, depth + 1) is not { } source)
                {
                    return null;
                }

                var lowered = new Piece?[RegisterBytes];
                Array.Fill(lowered, new Piece(null, 0));
                Array.Copy(source, (int)taken * partWidth, lowered, 0, partWidth);
                return lowered;
            }
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var arguments } intrinsic
            || !IsShuffle(name)
            || arguments.IsDefaultOrEmpty
            || VectorFormatEvidence.Read(intrinsic.Evidence) is not var (element, count))
        {
            return null;
        }

        var total = element * count;
        if (Evaluate(arguments[0], definitions, depth + 1) is not { } first || total > RegisterBytes)
        {
            return null;
        }

        var result = new Piece?[RegisterBytes];
        Array.Fill(result, new Piece(null, 0));
        switch (name)
        {
            case "arm64.ushll" or "arm64.uxtl":
                if (arguments.Length >= 2 && !(SemanticConstants.TryInt64(arguments[1], out var shift) && shift == 0))
                {
                    return null;
                }

                for (var index = 0; index < count; index++)
                {
                    Array.Copy(first, index * element / 2, result, index * element, element / 2);
                }

                break;
            case "arm64.xtn":
                for (var index = 0; index < count; index++)
                {
                    Array.Copy(first, index * element * 2, result, index * element, element);
                }

                break;
            case "arm64.rev16" or "arm64.rev32" or "arm64.rev64":
            {
                var group = name switch { "arm64.rev16" => 2, "arm64.rev32" => 4, _ => 8 };
                for (var start = 0; start < total; start += group)
                {
                    for (var index = 0; index < group / element; index++)
                    {
                        Array.Copy(first, start + group - (index + 1) * element, result, start + index * element, element);
                    }
                }

                break;
            }

            case "arm64.ext":
            {
                if (arguments.Length != 3
                    || !SemanticConstants.TryInt64(arguments[2], out var from)
                    || from < 0
                    || from > total
                    || Evaluate(arguments[1], definitions, depth + 1) is not { } second)
                {
                    return null;
                }

                for (var index = 0; index < total; index++)
                {
                    var at = (int)from + index;
                    result[index] = at < total ? first[at] : second[at - total];
                }

                break;
            }

            default:
            {
                if (arguments.Length < 2 || Evaluate(arguments[1], definitions, depth + 1) is not { } second)
                {
                    return null;
                }

                void Put(int to, Piece?[] source, int at) => Array.Copy(source, at * element, result, to * element, element);
                for (var index = 0; index < count / 2; index++)
                {
                    switch (name)
                    {
                        case "arm64.zip1":
                            Put(2 * index, first, index);
                            Put(2 * index + 1, second, index);
                            break;
                        case "arm64.zip2":
                            Put(2 * index, first, count / 2 + index);
                            Put(2 * index + 1, second, count / 2 + index);
                            break;
                        case "arm64.uzp1":
                            Put(index, first, 2 * index);
                            Put(count / 2 + index, second, 2 * index);
                            break;
                        case "arm64.uzp2":
                            Put(index, first, 2 * index + 1);
                            Put(count / 2 + index, second, 2 * index + 1);
                            break;
                        case "arm64.trn1":
                            Put(2 * index, first, 2 * index);
                            Put(2 * index + 1, second, 2 * index);
                            break;
                        case "arm64.trn2":
                            Put(2 * index, first, 2 * index + 1);
                            Put(2 * index + 1, second, 2 * index + 1);
                            break;
                    }
                }

                break;
            }
        }

        return result;
    }

    /// <summary>
    /// 一个字节上的按位运算：常数与常数直接算；读来的字节异或常数把常数并进异或掩码，与 0xFF / 或 0 不变，与 0 / 或 0xFF 是常数；
    /// 其余（两边都是读来的字节、与 / 或一个部分掩码）说不清。
    /// </summary>
    private static Piece? Combine(string bitwise, Piece? left, Piece? right)
    {
        if (left is not { } a || right is not { } b)
        {
            return null;
        }

        if (a.Leaf is null && b.Leaf is null)
        {
            return new Piece(null, 0, bitwise switch
            {
                "^" => (byte)(a.Mask ^ b.Mask),
                "&" => (byte)(a.Mask & b.Mask),
                _ => (byte)(a.Mask | b.Mask)
            });
        }

        if (a.Leaf is not null && b.Leaf is not null)
        {
            return null;
        }

        var (read, constant) = a.Leaf is not null ? (a, b.Mask) : (b, a.Mask);
        return bitwise switch
        {
            "^" => read with { Mask = (byte)(read.Mask ^ constant) },
            "&" when constant == 0xFF => read,
            "&" when constant == 0 => new Piece(null, 0),
            "|" when constant == 0 => read,
            "|" when constant == 0xFF => new Piece(null, 0, 0xFF),
            _ => null
        };
    }

    /// <summary>一次记着宽度的读：比字段宽的字段读（宽度在证据上），或还没解析的 <c>ldr s / d / q</c>。</summary>
    /// <summary>插入的一格多宽：记在插入上的听它；没记的按插进来的值（记了宽度的 lane 读 / 访存，或 32 / 64 位浮点）。</summary>
    private static int? InsertUnit(SemanticExpression.RuntimeIntrinsic insert, SemanticExpression inserted) =>
        insert.AccessWidth > 0
            ? insert.AccessWidth
            : inserted switch
            {
                SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 and var read } => read,
                { Type: TypeConstraint.Float { Width: 32 } } => 4,
                { Type: TypeConstraint.Float { Width: 64 } } => 8,
                _ => null
            };

    private static bool IsZeroBits(SemanticExpression.Constant constant) =>
        SemanticConstants.TryInt64(constant, out var bits) && bits == 0
        || constant.Value is float single && BitConverter.SingleToInt32Bits(single) == 0
        || constant.Value is double wide && BitConverter.DoubleToInt64Bits(wide) == 0;

    private static bool IsWideRead(SemanticExpression definition, out int width)
    {
        switch (definition)
        {
            case SemanticExpression.Field { Receiver: not null } field when WideAccessEvidence.Read(field.Evidence) is { Width: var wide }:
                width = wide;
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", AccessWidth: > 0 and var bytes, Arguments: [_] or [_, SemanticExpression.Constant] }:
                width = bytes;
                return true;
            default:
                width = 0;
                return false;
        }
    }

    private static Piece?[] LeafBytes(int leaf, int width)
    {
        var bytes = new Piece?[RegisterBytes];
        for (var index = 0; index < RegisterBytes; index++)
        {
            bytes[index] = index < width ? new Piece(leaf, index) : new Piece(null, 0);
        }

        return bytes;
    }
}
