using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// 残留普查：每个没收掉的 <c>load/store.unknown</c> 打一行
    /// <c>[access] 方法 \t 种类 \t 原因码 \t 地址</c>。按原因码聚合就知道下一步该补哪一层，
    /// 而不是再按表面形状加规则。
    /// </summary>
    private static void Census(SemanticMethod method, AccessPathResolver resolver)
    {
        var facts = new AccessPathFacts(method);
        var evaluator = new AddressEvaluator(facts);
        foreach (var (statement, position) in method.Blocks.SelectMany(block =>
                     block.Statements.Select((statement, index) => (statement, (block.Id, index)))))
        {
            evaluator.Use = position;
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store)
            {
                var address = StoreAddress(store, evaluator, out var value, out var failure);
                var reason = failure
                    ?? Reason(address!, value.Type, store.Evidence, resolver)
                    ?? "resolved-late";
                var storeReason = PhiReason(store.Arguments.Length > 1 ? store.Arguments[1] : null, facts) ?? reason;
                if (storeReason.StartsWith("base-missing", StringComparison.Ordinal))
                {
                    storeReason += "|" + Origin(store.Arguments.Length > 1 ? store.Arguments[1] : null, facts);
                }

                Report(method, "store", storeReason, store.Arguments, store.Evidence, resolver.Lookup);
            }

            // 成对 / 宽写：按 lane 拆不开的原因（地址、某条 lane 的值形状、解析失败码）。
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" } compound)
            {
                Report(
                    method,
                    "store.compound",
                    SpanStore(compound, evaluator, resolver, out var spanFailure) is null ? spanFailure ?? "span" : "resolved-late",
                    compound.Arguments,
                    compound.Evidence,
                    resolver.Lookup);
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                // lane 读：按操作数的根来源分类（无类型地址 / SIMD 运算 / 相邻标量字段 / 值类型局部……）。
                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part" or "load.register_lane" or "load.compound" or "store.compound",
                        Arguments: [var operand, ..]
                    } lane)
                {
                    var kind = operand switch
                    {
                        SemanticExpression.Field { Type: TypeConstraint.Float or TypeConstraint.Integer } => "adjacent-scalar-field",
                        SemanticExpression.RuntimeIntrinsic { Name: var n } when n.StartsWith("arm64.", StringComparison.Ordinal) => "simd:" + n,
                        { Type: TypeConstraint.ManagedValue } => "typed-value",
                        _ => Origin(operand, facts)
                    };
                    // 一条 lane 多宽（指令记的）、读出来按多宽用（结果定的型）：下标的单位和「取的是这一格的哪几个字节」都靠它们。
                    var used = lane.Type switch
                    {
                        TypeConstraint.Float { Width: var bits } => bits / 8,
                        TypeConstraint.Integer { Width: var bits } => bits / 8,
                        _ => 0
                    };
                    Report(method, lane.Name, $"lane|{kind}|w{lane.AccessWidth}|t{used}", lane.Arguments, lane.Evidence, resolver.Lookup);
                }

                if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load)
                {
                    continue;
                }

                var address = LoadAddress(load, evaluator, out var failure);
                var reason = failure
                    ?? Reason(address!, load.Type, load.Evidence, resolver)
                    ?? "resolved-late";
                var loadReason = PhiReason(load.Arguments.FirstOrDefault(), facts) ?? reason;
                if (loadReason.StartsWith("base-missing", StringComparison.Ordinal))
                {
                    loadReason += "|" + Origin(load.Arguments.FirstOrDefault(), facts);
                }

                Report(method, "load", loadReason, load.Arguments, load.Evidence, resolver.Lookup);
            }
        }
    }

    private static string? Reason(
        LinearAddress address,
        TypeConstraint access,
        Evidence.EvidenceSet evidence,
        AccessPathResolver resolver)
    {
        resolver.Resolve(address, access, evidence, out var failure);
        return failure;
    }

    /// <summary>地址是写多次的局部：多半是尾合并，单独计数，看提回前驱那一步还差什么。</summary>
    private static string? PhiReason(SemanticExpression? address, AccessPathFacts facts) =>
        address is SemanticExpression.Local local && facts.AssignCount(local.Id) >= 2
            ? "phi-address"
            : null;

    /// <summary>无类型基址局部的来源：它的（唯一）定义是什么种类的表达式。</summary>
    private static string Origin(SemanticExpression? address, AccessPathFacts facts)
    {
        var current = address;
        for (var depth = 0; depth < 12 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local when facts.AssignCount(local.Id) == 0:
                    return "local:undefined";
                case SemanticExpression.Local local when facts.AssignCount(local.Id) > 1:
                    return "local:multi";
                case SemanticExpression.Local local:
                    current = facts.SingleDefinition(local.Id);
                    continue;
                case SemanticExpression.Binary { Left: var left }:
                    current = left;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a, var b] }:
                    current = a is SemanticExpression.Constant ? b : a;
                    continue;
                // 基址本身是另一次没解开的读：顺着它的地址找根。
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var inner, ..] }:
                    current = inner;
                    continue;
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    return "intrinsic:" + intrinsic.Name.Split(':')[0];
                case SemanticExpression.Unknown unknown:
                    return unknown.Reason.Contains("sp", StringComparison.Ordinal) ? "unknown:lost-sp" : "unknown:other";
                case SemanticExpression.Field { Type: TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.NativePointer }:
                    return "field:untyped-pointer";
                case SemanticExpression.Field:
                    return "field:typed";
                case SemanticExpression.Parameter { Type: TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.NativePointer }:
                    return "param:untyped";
                case SemanticExpression.Parameter:
                    return "param:typed";
                case SemanticExpression.Call call:
                    return call.Method is null ? "call:unresolved" : "call:resolved";
                default:
                    return current.GetType().Name;
            }
        }

        return "deep";
    }

    private static void Report(
        SemanticMethod method,
        string kind,
        string reason,
        IEnumerable<SemanticExpression> arguments,
        Evidence.EvidenceSet? evidence = null,
        IInstanceFieldLookup? lookup = null)
    {
        // 只读对照：来源引擎（docs/ORIGIN_ENGINE.md）认为这处访存的地址是什么，接在后面两栏。
        var origin = evidence is null
            ? null
            : Analysis.Origins.OriginTrace.Describe(method.Method, evidence, kind.StartsWith("store", StringComparison.Ordinal), lookup);
        Console.Error.WriteLine(
            $"[access] {method.Method}\t{kind}\t{reason}\t{string.Join(", ", arguments.Select(SemanticDump.Expression))}"
            + (Analysis.Origins.OriginTrace.Enabled ? "\t" + (origin ?? "no-site\t\t") : string.Empty));
    }
}
