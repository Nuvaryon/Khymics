using System.Text;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// <c>IL2CPP_TRACE_RESIDUE=1</c>：语义阶段结束时，把每一处还是运行时指令的访存 / 调用打到 stderr，
/// 连同它实参里各局部的定义链和产生它的机器指令地址。只做观测，不改 IR。
/// </summary>
internal static class ResidueCensus
{
    private static readonly bool Enabled = Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESIDUE") == "1";

    public static SemanticMethod Report(SemanticMethod method)
    {
        if (!Enabled)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var output = new StringBuilder();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store)
                {
                    Line(output, method, store.Name, store.AccessWidth, store.Evidence, SemanticDump.Statement(store), store.Arguments, definitions);
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic intrinsic)
                    {
                        Line(output, method, intrinsic.Name, intrinsic.AccessWidth, intrinsic.Evidence, SemanticDump.Expression(intrinsic), intrinsic.Arguments, definitions);
                    }
                }
            }
        }

        if (output.Length > 0)
        {
            Console.Error.Write(output.ToString());
        }

        return method;
    }

    private static void Line(
        StringBuilder output,
        SemanticMethod method,
        string name,
        int width,
        EvidenceSet evidence,
        string text,
        IEnumerable<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var address = evidence.Items
            .Where(item => item.SourceKind == EvidenceSourceKind.Instruction && item.AddressStart is not null)
            .Select(item => item.AddressStart!.Value)
            .DefaultIfEmpty(0UL)
            .Min();
        output.Append("[residue]\t").Append(method.Method.DeclaringType.FullName).Append("::").Append(method.Method.Name)
            .Append('\t').Append(name)
            .Append('\t').Append(width)
            .Append("\t0x").Append(address.ToString("X"))
            .Append('\t').Append(Clip(text, 400));
        var seen = new HashSet<int>();
        foreach (var argument in arguments)
        {
            Definitions(output, argument, definitions, seen, 0);
        }

        output.AppendLine();
    }

    private static void Definitions(
        StringBuilder output,
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> seen,
        int depth)
    {
        foreach (var local in SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>())
        {
            if (depth > 3 || !seen.Add(local.Id) || !definitions.TryGetValue(local.Id, out var defined))
            {
                continue;
            }

            output.Append("\t#").Append(local.Id).Append('=').Append(Clip(SemanticDump.Expression(defined), 240));
            Definitions(output, defined, definitions, seen, depth + 1);
        }
    }

    private static string Clip(string text, int limit) =>
        (text.Length <= limit ? text : text[..limit] + "…").Replace('\t', ' ').Replace('\n', ' ');
}
