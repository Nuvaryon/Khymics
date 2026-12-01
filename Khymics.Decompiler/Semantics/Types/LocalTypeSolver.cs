using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 引擎二：局部的托管引用类型按定义求解，一个局部一个类型事实。
///
/// 语义 IR 里类型挂在每次出现上、由几百趟各自改写，同一局部常常这里是 <c>T[,]</c>、那里是 <c>System.Array</c>，
/// 调用结果停在 Unknown——按使用点类型查布局 / 派发的趟就各自失败，表现成形形色色的 invoke。
/// 这里只从硬来源取事实：形参签名、字段类型、<c>new T</c> / <c>new T[]</c>（数组类型按元素与维数重建）、
/// metadata 里已解析调用的返回类型、元素类型、以及已解出的局部（拷贝 / φ）。运行时 intrinsic 上的 <c>ref T</c>
/// （<c>metadata.type:T</c> 是 klass 指针）不算事实。各定义取最近公共基类，不动点迭代；定义里出现整数算术、
/// 浮点、值类型等确定不是引用的值就判冲突。没有定义事实时，才用使用点（已解析调用的 this / 实参声明类型）
/// 取最派生的那个——值必然可赋给这些声明类型，按它解布局是可靠的。
/// 只把弱的出现（Unknown、64 位整数、原生指针、object / Array）改成解；已有硬类型的出现不动。
/// </summary>
public static partial class LocalTypeSolver
{
    private const int MaxRounds = 32;

    private static readonly TypeKey SystemException = new("mscorlib.dll", "System", "Exception");

    private static bool IsBeginCatch(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.EndsWith("__cxa_begin_catch", StringComparison.Ordinal);

    public static AccessPathFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup, bool useCatchFact = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var context = method.Method.DeclaringType;
        var returns = lookup as IMethodReturnTypeLookup;
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        var addressTaken = new HashSet<int>();
        foreach (var statement in AllStatements(method))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                if (!definitions.TryGetValue(local.Id, out var list))
                {
                    definitions[local.Id] = list = [];
                }

                list.Add(value);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed })
                {
                    addressTaken.Add(addressed.Id);
                }
                else if (expr is SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary
                    && (unary.Operator.Contains("addr", StringComparison.OrdinalIgnoreCase)
                        || unary.Operator is "&" or "ref" or "out"))
                {
                    addressTaken.Add(operand.Id);
                }
            }
        }

        // 非严格 SSA：有使用没被定义覆盖的局部、out/ref 写入与取地址局部，不能按定义定型。
        var excluded = DefinitionCoverage.Uncovered(method);
        excluded.UnionWith(SemanticDefinitions.ByRefArguments(method));
        excluded.UnionWith(addressTaken);

        // C++ 异常包装：il2cpp 2020–6000 都是 throw Il2CppExceptionWrapper(ex)，__cxa_begin_catch 返回包装地址，
        // 包装只有一个成员 Il2CppException* ex（偏移 0）。只由它定义的局部是包装指针。
        var wrappers = definitions
            .Where(entry => !excluded.Contains(entry.Key) && entry.Value.Count > 0 && entry.Value.All(IsBeginCatch))
            .Select(entry => entry.Key)
            .ToHashSet();
        var solver = new Solver(lookup, returns, context) { Wrappers = wrappers, UseCatchFact = useCatchFact };
        solver.Exclude(excluded);
        for (var round = 0; round < MaxRounds; round++)
        {
            var changed = false;
            foreach (var (id, values) in definitions)
            {
                changed |= solver.Update(id, values);
            }

            if (!changed && !solver.Verify(definitions))
            {
                break;
            }
        }

        // 使用点（调用 this / 实参的声明类型）是软来源：早定型会改变后面解析 load 的路线
        // （Settings.lut 首字段投影被跳过，读成 model.settings.width）。只用定义上的硬事实。
        solver.IndexUseConstraints(method);
        var folded = new int[1];
        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement =>
                SemanticExpressionRewrite.Statement(statement, expression => solver.Rewrite(expression, folded), descendIntoLambdas: true))]
        }).ToList();
        return folded[0] == 0
            ? new AccessPathFoldingResult(method, 0)
            : new AccessPathFoldingResult(AccessPathFolding.WithBlocks(method, blocks), folded[0]);
    }

    private static IEnumerable<SemanticStatement> AllStatements(SemanticMethod method)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            yield return statement;
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.Lambda lambda)
                {
                    foreach (var bodyStmt in lambda.Body)
                    {
                        yield return bodyStmt;
                    }

                    if (lambda.Graph is { } graph)
                    {
                        foreach (var graphStmt in graph.Blocks.SelectMany(b => b.Statements))
                        {
                            yield return graphStmt;
                        }
                    }
                }
            }
        }
    }
}
