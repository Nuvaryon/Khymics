using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 向量寄存器整颗装着同一个标量（<c>fmov v0.2s, #1.0</c> / <c>movi</c> / <c>dup v0.4s, w8</c>，降层记成 <c>arm64.lane_splat(s)</c>，
/// 结果宽度记下几条 lane：64 位两条、128 位四条）。SLP 把成对的 float 打包进一个向量时常见：ScreenSpaceOutline.ComputeComposeRect 的
/// <c>minX = minY = float.MaxValue; maxX = maxY = float.MinValue</c> 进循环前各是一个两 lane 的广播，循环里再逐 lane 取 min / max。
/// HFA 打包把那颗局部定成同构聚合之后，广播本身还是一个标量，发射时只能写成 <c>FromPointer&lt;Vector4&gt;((long)float.MaxValue)</c>。
///
/// 局部是 n 个单精度分量的同构聚合（按 ABI 分类，不看类型名）时，按 lane 写成构造：前几个分量是那个标量，其余是 0
/// （写 d 寄存器会把高 64 位清零；HFA 打包里两 lane 的运算也是这样写成 <c>new Vector4(x, y, 0f, 0f)</c>）。
/// 标量是整数位型的常量时按 IEEE 单精度还原。
/// </summary>
internal static class LaneSplatConstruction
{
    public static SemanticMethod Apply(SemanticMethod method, IAbiLayoutClassifier? abi, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (abi is null && lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            List<SemanticStatement>? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var stmt = block.Statements[index];
                // 目标也可以是字段 / 元素（`str d0, [x19, #0x98]` 写 Ped.m_cameraClampValue，降层已经认成字段赋值），值也可以是只赋值一次、
                // 定义就是这次广播的局部（`v0 = lane_splat(60f); this.m_cameraClampValue = v0`）。
                if (stmt is not SemanticStatement.Assign
                    {
                        Target: { Type: TypeConstraint.ManagedValue { Type: { } aggregate } managed } and (SemanticExpression.Local or SemanticExpression.Field or SemanticExpression.ArrayElement),
                        Value: var assigned
                    } assign
                    || (assigned is SemanticExpression.Local { Id: var carrier } && definitions.TryGetValue(carrier, out var defined) ? defined : assigned)
                        is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "arm64.lane_splat",
                            Arguments: [var scalar]
                        } splat)
                {
                    statements?.Add(stmt);
                    continue;
                }

                if (abi is not null
                    && splat.Type is TypeConstraint.Float { Width: 64 or 128 } width
                    && HfaValuePacking.HomogeneousCount(managed, abi) is > 1 and var count
                    && (abi is not IConstructorSignatureLookup ctors || ctors.HasInstanceConstructor(aggregate, count) != false))
                {
                    var elemKind = abi.Classify(managed).HomogeneousElementKind;
                    if (elemKind is Aapcs64TypeKind.Float32 or Aapcs64TypeKind.Float64)
                    {
                        var elemWidth = elemKind == Aapcs64TypeKind.Float64 ? 64 : 32;
                        if (width.Width >= elemWidth && Lane(scalar, elemWidth, splat.Evidence) is { } lane)
                        {
                            var lanes = width.Width / elemWidth;
                            SemanticExpression zero = elemWidth == 64
                                ? new SemanticExpression.Constant(0d, new TypeConstraint.Float(64, splat.Evidence), splat.Evidence)
                                : new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, splat.Evidence), splat.Evidence);
                            statements ??= [.. block.Statements.Take(index)];
                            statements.Add(assign with
                            {
                                Value = new SemanticExpression.NewObject(
                                    aggregate,
                                    [.. Enumerable.Range(0, count).Select(component => component < lanes ? lane : zero)],
                                    managed,
                                    splat.Evidence)
                            });
                            continue;
                        }
                    }
                }

                // 非 HFA 同构整数结构体（如 Vector2Int / Vector3Int / Vector3i）：LLVM 用 `movi v0.2s, #1` 广播两个 32 位整数槽
                // 写入结构体前两个字段（随后 `str w8, [one + 8]` 写 z）。按结构体布局还原为构造或逐字段赋值，避免被当成单标量退化成 FromPointer。
                if (lookup is not null
                    && TryLowerHomogeneousIntegerSplat(assign, aggregate, managed, splat, scalar, abi, lookup, context) is { Count: > 0 } intExpanded)
                {
                    statements ??= [.. block.Statements.Take(index)];
                    statements.AddRange(intExpanded);
                    continue;
                }

                statements?.Add(stmt);
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = [.. statements] };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static List<SemanticStatement>? TryLowerHomogeneousIntegerSplat(
        SemanticStatement.Assign assign,
        TypeKey aggregate,
        TypeConstraint.ManagedValue managed,
        SemanticExpression.RuntimeIntrinsic splat,
        SemanticExpression scalar,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var splatBits = splat.Type switch
        {
            TypeConstraint.Float { Width: 128 } or TypeConstraint.Integer { Width: 128 } => 128,
            TypeConstraint.Float { Width: 64 } or TypeConstraint.Integer { Width: 64 } => 64,
            TypeConstraint.Unknown => 64,
            _ => 0
        };
        if (splatBits == 0
            || lookup.ValueTypeInstanceFields(aggregate, context) is not { IsDefaultOrEmpty: false, Length: >= 2 } rawFields)
        {
            return null;
        }

        var fields = rawFields.OrderBy(f => f.Offset).ToArray();
        if (fields[0].Offset != 0
            || fields[0].Type is not TypeConstraint.Integer { Width: 32 or 64 } firstInt)
        {
            return null;
        }

        var elemBits = firstInt.Width;
        var elemBytes = elemBits / 8;
        for (var i = 0; i < fields.Length; i++)
        {
            if (fields[i].Offset != i * elemBytes
                || fields[i].Type is not TypeConstraint.Integer { Width: var w }
                || w != elemBits)
            {
                return null;
            }
        }

        var lanes = Math.Min(splatBits / elemBits, fields.Length);
        if (lanes < 2)
        {
            return null;
        }

        SemanticExpression laneExpr;
        if (SemanticConstants.TryInt64(scalar, out var rawBits))
        {
            var normalized = elemBits == 32 ? unchecked((long)(int)rawBits) : rawBits;
            laneExpr = new SemanticExpression.Constant(normalized, firstInt, splat.Evidence);
        }
        else if (scalar.Type is TypeConstraint.Integer { Width: var sw } && sw <= elemBits)
        {
            laneExpr = sw == elemBits ? scalar : new SemanticExpression.Unary("cast", scalar, firstInt, splat.Evidence);
        }
        else
        {
            return null;
        }

        if (lanes == fields.Length
            && (abi is IConstructorSignatureLookup ctors ? ctors.HasInstanceConstructor(aggregate, fields.Length) != false
                : lookup is IConstructorSignatureLookup lookupCtors && lookupCtors.HasInstanceConstructor(aggregate, fields.Length) != false))
        {
            return
            [
                assign with
                {
                    Value = new SemanticExpression.NewObject(
                        aggregate,
                        [.. Enumerable.Repeat(laneExpr, fields.Length)],
                        managed,
                        splat.Evidence)
                }
            ];
        }

        if (SemanticExpressionWalk.All(assign.Target).Any(n => n is SemanticExpression.Call or SemanticExpression.NewObject))
        {
            return null;
        }

        var expanded = new List<SemanticStatement>(lanes);
        for (var i = 0; i < lanes; i++)
        {
            var fieldExpr = new SemanticExpression.Field(fields[i].Key, assign.Target, false, fields[i].Type, splat.Evidence);
            expanded.Add(new SemanticStatement.Assign(fieldExpr, laneExpr, assign.Evidence));
        }

        return expanded;
    }

    /// <summary>每条 lane 上的那个浮点值：浮点式子原样用；整数常量是位型（<c>movi</c> 的立即数、literal pool 的字节）。</summary>
    private static SemanticExpression? Lane(SemanticExpression scalar, int elemWidth, EvidenceSet evidence) => elemWidth switch
    {
        64 => scalar switch
        {
            SemanticExpression.Constant { Value: double } => scalar,
            SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var bits) =>
                new SemanticExpression.Constant(BitConverter.Int64BitsToDouble(bits), new TypeConstraint.Float(64, evidence), evidence),
            { Type: TypeConstraint.Float { Width: 64 } } => scalar,
            _ => null
        },
        _ => scalar switch
        {
            SemanticExpression.Constant { Value: float } => scalar,
            SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var bits) && bits is >= int.MinValue and <= uint.MaxValue =>
                new SemanticExpression.Constant(BitConverter.Int32BitsToSingle(unchecked((int)bits)), new TypeConstraint.Float(32, evidence), evidence),
            { Type: TypeConstraint.Float { Width: 32 } } => scalar,
            _ => null
        }
    };
}
