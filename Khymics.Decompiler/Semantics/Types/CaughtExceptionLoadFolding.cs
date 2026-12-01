using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// il2cpp 2020–6000 都是 <c>throw Il2CppExceptionWrapper(ex)</c>，包装只有一个成员 <c>Il2CppException* ex</c>（偏移 0）。
/// <c>__cxa_begin_catch</c> 返回包装地址，所以 <c>load(w, 0)</c> 就是被捕获的托管异常本身。
/// 发射侧已经把包装与 caught.exception 都写成 catch 变量 <c>e</c>；这里把那次读改成 caught.exception，
/// 不再留成 <c>load.unknown(x0)</c>。w 必须是 begin_catch 本身，或每次定义都是 begin_catch 的局部。
/// 要在落地点识别之后跑：早期的落地点趟按"包装是无类型局部"认 rethrow 形状。
/// </summary>
public static class CaughtExceptionLoadFolding
{
    public static AccessPathFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var unsafeLocals = SemanticDefinitions.ByRefArguments(method);
        foreach (var expr in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            switch (expr)
            {
                case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed }:
                    unsafeLocals.Add(addressed.Id);
                    break;
                case SemanticExpression.Lambda lambda:
                    foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        unsafeLocals.Add(captured.Id);
                    }

                    break;
            }
        }

        // 流敏感前向必达（MUST）数据流：
        // 仅当某局部在读取点处沿所有到达路径均必为 __cxa_begin_catch 包装指针（或经拷贝链传来的包装指针）时，
        // 才把 load.unknown(w, 0) 折成 caught.exception。
        // 这样既防止复用寄存器在 __cxa_begin_catch 之前的无关读被误改，也不因 catch 块复用了 x0 而错失折叠。
        var cfg = SemanticCfg.Build(method);
        var preds = new Dictionary<int, List<int>>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            foreach (var succ in cfg.SuccessorsOf(block.Id, includeExceptions: true))
            {
                if (!preds.TryGetValue(succ, out var list))
                {
                    preds[succ] = list = [];
                }

                list.Add(block.Id);
            }
        }

        var inWrappers = new Dictionary<int, HashSet<int>>(method.Blocks.Count);
        var outWrappers = new Dictionary<int, HashSet<int>>(method.Blocks.Count);
        var entryId = method.EntryBlockId;
        inWrappers[entryId] = [];

        var changed = true;
        for (var round = 0; round < 64 && changed; round++)
        {
            changed = false;
            foreach (var block in method.Blocks)
            {
                HashSet<int> entrySet;
                if (block.Id == entryId || cfg.HasUnresolvedIndirectBranch && block.Id != entryId && !preds.ContainsKey(block.Id))
                {
                    entrySet = [];
                }
                else if (preds.TryGetValue(block.Id, out var incoming) && incoming.Count > 0)
                {
                    HashSet<int>? inter = null;
                    foreach (var pred in incoming)
                    {
                        if (!outWrappers.TryGetValue(pred, out var predOut))
                        {
                            continue;
                        }

                        if (inter is null)
                        {
                            inter = new HashSet<int>(predOut);
                        }
                        else
                        {
                            inter.IntersectWith(predOut);
                        }
                    }

                    entrySet = inter ?? [];
                }
                else
                {
                    entrySet = [];
                }

                if (!inWrappers.TryGetValue(block.Id, out var prevIn) || !prevIn.SetEquals(entrySet))
                {
                    inWrappers[block.Id] = entrySet;
                    changed = true;
                }

                var current = new HashSet<int>(entrySet);
                foreach (var statement in block.Statements)
                {
                    TransferStatement(statement, current, unsafeLocals);
                }

                if (!outWrappers.TryGetValue(block.Id, out var prevOut) || !prevOut.SetEquals(current))
                {
                    outWrappers[block.Id] = current;
                    changed = true;
                }
            }
        }

        var folded = 0;
        var blocks = method.Blocks.Select(block =>
        {
            var current = new HashSet<int>(inWrappers.GetValueOrDefault(block.Id) ?? []);
            var nextStatements = new SemanticStatement[block.Statements.Length];
            var blockChanged = false;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var statement = block.Statements[i];
                var rewritten = SemanticExpressionRewrite.Statement(statement, expression =>
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                        && IsOffsetZero(load)
                        && (IsWrapperSource(load.Arguments[0])
                            || (load.Arguments[0] is SemanticExpression.Local { Id: var id } && current.Contains(id))))
                    {
                        folded++;
                        return StructuredCxxPersonality.CaughtException(load.Evidence);
                    }

                    return expression;
                });
                nextStatements[i] = rewritten;
                blockChanged |= !ReferenceEquals(rewritten, statement);
                TransferStatement(statement, current, unsafeLocals);
            }

            return blockChanged ? block with { Statements = [.. nextStatements] } : block;
        }).ToList();
        return folded == 0
            ? new AccessPathFoldingResult(method, 0)
            : new AccessPathFoldingResult(AccessPathFolding.WithBlocks(method, blocks), folded);
    }

    private static void TransferStatement(
        SemanticStatement statement,
        HashSet<int> current,
        HashSet<int> unsafeLocals)
    {
        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            foreach (var byRefId in SemanticFlow.ByRefLocals(expr))
            {
                current.Remove(byRefId);
            }
        }

        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
        {
            if (unsafeLocals.Contains(target.Id))
            {
                current.Remove(target.Id);
            }
            else if (IsWrapperSource(value)
                || (value is SemanticExpression.Local src && current.Contains(src.Id)))
            {
                current.Add(target.Id);
            }
            else
            {
                current.Remove(target.Id);
            }
        }
    }

    private static bool IsWrapperSource(SemanticExpression expression) =>
        StructuredCxxPersonality.IsBeginCatch(expression) || StructuredCxxPersonality.IsCaughtWrapper(expression);

    private static bool IsNullOrZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || AccessPathFacts.TryInteger(expression, out var zero) && zero == 0;

    private static bool IsOffsetZero(SemanticExpression.RuntimeIntrinsic load) =>
        load.Arguments.Length == 1
        || load.Arguments.Length == 2 && AccessPathFacts.TryInteger(load.Arguments[1], out var offset) && offset == 0;
}
