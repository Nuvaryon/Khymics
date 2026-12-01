using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Pipeline;

/// <param name="Export">
/// 这次分析的结果会结构化并发射出来。为反内联模板、访问器、闭包等取被调方语义 IR 的分析为假：
/// 那些方法体不出现在导出里，残留不必交给本地模型。
/// </param>
public sealed record MethodAnalysisRequest(
    MethodKey Method,
    ulong EntryAddress,
    ReadOnlyMemory<byte> Bytes,
    TargetAbi Abi,
    object? FactContext = null,
    bool Export = true)
{
    /// <summary>
    /// 这一次分析的来源事实与定性（管线在分析开始时建，各阶段共用同一份）。没有（不经管线直接调某个阶段）时各阶段现算。
    /// </summary>
    public Analysis.Origins.MethodOriginState? Origins { get; init; }
}

public interface IMachineAnalysisStage
{
    MachineMethod Analyze(MethodAnalysisRequest request, CancellationToken cancellationToken);
}

public interface ISsaAnalysisStage
{
    SsaMethod Build(MachineMethod method, CancellationToken cancellationToken);
}

public interface ISemanticAnalysisStage
{
    SemanticMethod Lower(
        SsaMethod method,
        MethodAnalysisRequest request,
        CancellationToken cancellationToken);
}

public interface IStructuringStage
{
    StructuredMethod Structure(
        SemanticMethod method,
        CancellationToken cancellationToken);
}

public sealed record MethodAnalysisResult(
    MethodUnit Unit,
    CSharpEmission Emission);
