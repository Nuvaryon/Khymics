using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

public sealed record UnifiedJointSolveResult(
    SemanticMethod Method,
    int Folded,
    int Rounds);

/// <summary>
/// 统一 SSA / 语义联立不动点求解引擎（Phase 2C）：
/// 将先前分散在 <see cref="Pipeline.DefaultSemanticAnalysisStage"/> 中的：
/// <list type="bullet">
/// <item>线性地址与动态 Alloca 域（<see cref="JointAnalysisState"/>）</item>
/// <item>字节精确栈帧 / FGS 指针实参 / 链式 Alloca 前递（<see cref="ByteExactFrameAndAllocaForwarder"/>）</item>
/// <item>调用结果寄存器与第二字返回绑定（<see cref="CallResultRegisterBinding"/> + <see cref="LateSecondReturnLaneFolding"/>）</item>
/// <item>位切片寄存器格与小结构体构造/投影/首字不动点（<see cref="BitSliceRegisterLattice"/>）</item>
/// </list>
/// 收拢为单调收敛的联立不动点求解器，在每次改写后按不变量门控推进，彻底消除“顺序依赖 + 反复补跑”的瀑布流。
/// </summary>
public static class UnifiedJointSolver
{
    private const int MaxRounds = 4;

    public static UnifiedJointSolveResult Solve(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi,
        BytePartitionedMemorySsa? memorySsa = null,
        bool includeFirstWord = true,
        bool finalizeLateReturns = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var current = method;
        var totalFolded = 0;
        var rounds = 0;

        for (var round = 0; round < MaxRounds; round++)
        {
            rounds++;
            var roundFolded = 0;

            // 1. 线性地址与动态 alloca 域 + 字节精确帧/alloca 前递
            var state = JointAnalysisState.Build(current, fields, abi, memorySsa);
            var (afterFrame, frameFolded) = ByteExactFrameAndAllocaForwarder.Apply(state);
            if (frameFolded > 0)
            {
                current = DeadLocalElimination.Apply(afterFrame).Method;
                roundFolded += frameFolded;
            }

            // 2. 调用结果寄存器与第二返回字（HFA / 9-16B 双寄存器返回值）绑定
            var newRegisterReturns = 0;
            var boundCalls = CallResultRegisterBinding.Apply(current, abi, fields);
            if (boundCalls.Bound > 0)
            {
                current = boundCalls.Method;
                roundFolded += boundCalls.Bound;
                newRegisterReturns += boundCalls.Bound;
            }

            var lateReturns = LateSecondReturnLaneFolding.Apply(
                current,
                abi,
                final: finalizeLateReturns && round == MaxRounds - 1);
            if (lateReturns.Folded > 0)
            {
                current = lateReturns.Method;
                roundFolded += lateReturns.Folded;
                newRegisterReturns += lateReturns.Folded;
            }

            // 3. 位切片寄存器格（load.compound_part 标量归约 + Nullable 位切片 + 仅在需要时构造/字段投影 + 首字投影）
            var (afterBits, bitsFolded) = BitSliceRegisterLattice.Apply(
                current,
                fields,
                includeFirstWord: includeFirstWord && round == 0,
                hasNewRegisterReturns: newRegisterReturns > 0);
            if (bitsFolded > 0)
            {
                current = DeadLocalElimination.Apply(afterBits).Method;
                roundFolded += bitsFolded;
            }

            totalFolded += roundFolded;
            if (roundFolded == 0)
            {
                break;
            }
        }

        // 收尾：若要求终结剩余未绑定的第二返回字记号，执行一次终态清理
        if (finalizeLateReturns)
        {
            var finalLate = LateSecondReturnLaneFolding.Apply(current, abi, final: true);
            if (finalLate.Folded > 0 || !ReferenceEquals(finalLate.Method, current))
            {
                current = finalLate.Method;
                if (finalLate.Folded > 0)
                {
                    var (postFinal, postFolded) = BitSliceRegisterLattice.Apply(
                        current,
                        fields,
                        includeFirstWord: false,
                        hasNewRegisterReturns: true);
                    current = postFolded > 0 ? DeadLocalElimination.Apply(postFinal).Method : postFinal;
                    totalFolded += finalLate.Folded + postFolded;
                }
            }
        }

        return new UnifiedJointSolveResult(current, totalFolded, rounds);
    }
}
