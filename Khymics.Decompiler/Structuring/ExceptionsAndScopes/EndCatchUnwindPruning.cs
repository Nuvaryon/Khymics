using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化之前去掉 <c>__cxa_end_catch</c> 的异常边。
///
/// clang 不把 <c>__cxa_end_catch</c> 当 nounwind，每个 catch 落地点在 end_catch 处又登记一个调用点：
/// 「end_catch 抛了」的落地点再跑一遍清理、再抛，最后 terminate。end_catch 只在异常对象的析构函数抛出时才会抛，
/// 而 il2cpp（2020–6000）在 C++ 层抛接的只有 <c>Il2CppExceptionWrapper</c>（一个指针字段，析构平凡），这条边永远走不到。
/// 它却让每个 catch 臂自己又成了受保护段：嵌套 using / try-finally（2021+ 的 FinallyHelper：catch 里存下异常、
/// 跑自己那份 Dispose、再抛给外层）的几个 catch 互相套着第二层落地点，区域归约退回 goto
/// （AndroidThermalStateProvider.GetThermalState 的三层 using 写成满屏 flag）。
///
/// 只动「块里会抛的只有 end_catch」的块：其余语句只能是局部之间的拷贝与跳转。因此再也到不了的落地点一并剪掉，
/// 报 <c>STR_CFG_DEAD_END_CATCH</c>。
/// </summary>
internal static class EndCatchUnwindPruning
{
    public static SemanticMethod Apply(SemanticMethod method, JumpTableRegistry? jumpTables = null, bool deferPruning = false)
    {
        ArgumentNullException.ThrowIfNull(method);

        var rewritten = method.Blocks
            .Where(block => !block.ExceptionSuccessors.IsDefaultOrEmpty && OnlyEndCatchThrows(block))
            .ToDictionary(block => block.Id, block => block with { ExceptionSuccessors = [] });
        if (rewritten.Count == 0)
        {
            return method;
        }

        if (deferPruning)
        {
            // 外部 switch 提供器的边只有 CFG 看得到，留给 DeadBlockPruning 判可达性。
            return SemanticReachability.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
        }

        SemanticMethod pruned;
        if (jumpTables is not null)
        {
            using (SemanticReachability.UseJumpTables(jumpTables))
            {
                pruned = SemanticReachability.KeepReachable(method, rewritten);
            }
        }
        else
        {
            pruned = SemanticReachability.KeepReachable(method, rewritten);
        }
        var kept = pruned.Blocks.Select(block => block.Id).ToHashSet();
        foreach (var block in method.Blocks.Where(block => !kept.Contains(block.Id)))
        {
            pruned.Diagnostics.Add(new DecompilerDiagnostic(
                "STR_CFG_DEAD_END_CATCH",
                DiagnosticSeverity.Info,
                $"基本块 B{block.Id} 只经 __cxa_end_catch 的异常边可达；il2cpp 的异常包装析构平凡，end_catch 不会抛，结构化前已剪掉。"));
        }

        return pruned;
    }

    private static bool OnlyEndCatchThrows(SemanticBlock block)
    {
        if (block.Statements.IsDefaultOrEmpty)
        {
            return false;
        }

        // 基本块里所有语句在 C# / Itanium ABI 语义下均不可能抛出托管异常，且块里确有可剪的编译器残迹：
        // - __cxa_end_catch（il2cpp 的 Il2CppExceptionWrapper 析构平凡，不会抛）
        // - 对局部 / 常量 / 形参做 `as T` 类型检查（由 catch 分派的 il2cpp_codegen_class_is_assignable_from 折成，ECMA-335 isinst 永不抛出）
        // - 纯无条件跳转 Branch（原块里的元数据初始化 / 簿记已被前趟折空，块内无任何其他语句）
        // 留着这类不可达异常边会把 catch 头部（as T）或已折空的初始化块切碎成内层 try/catch，破坏外层 try/catch/finally 归约；
        // 但含普通局部赋值且无上述标记的受保护块（包括仅用于 CFG 归约验证的合成 try 块）不在此列。
        var hasPrunableMarker = false;
        var hasNonBranch = false;
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Expression { Value: var value } when StructuredCxxPersonality.IsEndCatch(value):
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var result } when StructuredCxxPersonality.IsEndCatch(result):
                    hasPrunableMarker = true;
                    hasNonBranch = true;
                    continue;
                case SemanticStatement.Branch:
                    continue;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Parameter
                }:
                    hasNonBranch = true;
                    continue;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.Unary
                    {
                        Operator: "as",
                        Operand: SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Parameter
                    }
                }:
                    hasPrunableMarker = true;
                    hasNonBranch = true;
                    continue;
                default:
                    return false;
            }
        }

        return hasPrunableMarker || !hasNonBranch;
    }
}
