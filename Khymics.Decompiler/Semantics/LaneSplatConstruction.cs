using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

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
    public static SemanticMethod Apply(SemanticMethod method, IAbiLayoutClassifier? abi)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (abi is null)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                // 目标也可以是字段 / 元素（`str d0, [x19, #0x98]` 写 Ped.m_cameraClampValue，降层已经认成字段赋值），值也可以是只赋值一次、
                // 定义就是这次广播的局部（`v0 = lane_splat(60f); this.m_cameraClampValue = v0`）。
                if (block.Statements[index] is not SemanticStatement.Assign
                    {
                        Target: { Type: TypeConstraint.ManagedValue { Type: { } aggregate } managed } and (SemanticExpression.Local or SemanticExpression.Field or SemanticExpression.ArrayElement),
                        Value: var assigned
                    } assign
                    || (assigned is SemanticExpression.Local { Id: var carrier } && definitions.TryGetValue(carrier, out var defined) ? defined : assigned)
                        is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "arm64.lane_splat",
                            Arguments: [var scalar],
                            Type: TypeConstraint.Float { Width: 64 or 128 } width
                        } splat
                    || HfaValuePacking.HomogeneousCount(managed, abi) is not (> 1 and var count)
                    || abi.Classify(managed).HomogeneousElementKind is not Aapcs64TypeKind.Float32
                    || Lane(scalar, splat.Evidence) is not { } lane)
                {
                    continue;
                }

                var lanes = width.Width / 32;
                var zero = new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, splat.Evidence), splat.Evidence);
                statements ??= block.Statements.ToBuilder();
                statements[index] = assign with
                {
                    Value = new SemanticExpression.NewObject(
                        aggregate,
                        [.. Enumerable.Range(0, count).Select(component => component < lanes ? lane : zero)],
                        managed,
                        splat.Evidence)
                };
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>每条 lane 上的那个单精度值：浮点式子原样用；整数常量是位型（<c>movi</c> 的立即数、literal pool 的那四个字节）。</summary>
    private static SemanticExpression? Lane(SemanticExpression scalar, EvidenceSet evidence) => scalar switch
    {
        SemanticExpression.Constant { Value: float } => scalar,
        SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var bits) && bits is >= int.MinValue and <= uint.MaxValue =>
            new SemanticExpression.Constant(BitConverter.Int32BitsToSingle(unchecked((int)bits)), new TypeConstraint.Float(32, evidence), evidence),
        { Type: TypeConstraint.Float { Width: 32 } } => scalar,
        _ => null
    };
}
