using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化之前把块尾规范好，让一处解不开的跳转只影响它自己：
/// <list type="bullet">
/// <item>块中间就到了终结符（折叠把一句写回换成 return，后面的跳转还留着）：之后的语句走不到，截掉。</item>
/// <item>没有已验证跳转表的间接分支：去向不明的出口，换成显式失败的 throw。方法其余部分照常结构化；以前这一处就让整个方法退回分发器，
/// 跳转表指向的 case 体全部丢失。</item>
/// </list>
/// </summary>
internal static class TerminatorNormalization
{
    public static SemanticMethod Apply(SemanticMethod method, ISwitchStructureProvider? switches)
    {
        var changed = false;
        var unresolved = new List<int>();
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var normalized = Normalize(method, block, switches);
            changed |= !ReferenceEquals(normalized, block);
            if (normalized.Statements.LastOrDefault() is SemanticStatement.Throw
                && block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch))
            {
                unresolved.Add(block.Id);
            }

            blocks.Add(normalized);
        }

        if (!changed)
        {
            return method;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        foreach (var block in blocks)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        foreach (var id in unresolved)
        {
            result.Diagnostics.Add(new DecompilerDiagnostic(
                "STR_CFG_INDIRECT_UNRESOLVED",
                DiagnosticSeverity.Warning,
                $"B{id} 的间接分支没有已验证 jump table，那里写成显式失败，它的去向不在输出里。"));
        }

        return result;
    }

    private static SemanticBlock Normalize(SemanticMethod method, SemanticBlock block, ISwitchStructureProvider? switches)
    {
        var statements = block.Statements;
        var terminator = -1;
        for (var index = 0; index < statements.Length; index++)
        {
            if (StructuredStatementFactory.IsTerminator(statements[index]))
            {
                terminator = index;
                break;
            }
        }

        if (terminator < 0)
        {
            return block;
        }

        var truncated = terminator == statements.Length - 1 ? block : block with { Statements = statements[..(terminator + 1)] };
        if (statements[terminator] is not SemanticStatement.IndirectBranch indirect
            || switches?.GetSwitch(method, truncated) is not null)
        {
            return truncated;
        }

        var failure = StructuredStatementFactory.Failure($"B{block.Id} 的间接分支目标未解析", indirect.Evidence.Union(indirect.Target.Evidence));
        return truncated with { Statements = statements[..terminator].Add(failure.Statement) };
    }
}
