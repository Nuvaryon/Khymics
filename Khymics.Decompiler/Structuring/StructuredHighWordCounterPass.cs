using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// LLVM 的高半字计数器写回 int 计数器。int 下标要符号扩展成 64 位去寻址时，IndVars / LSR 常不留 i 本身，改留 <c>w = (long)i &lt;&lt; 32</c>：
/// 每圈 <c>w += 1L &lt;&lt; 32</c>，用到下标的地方读 <c>w &gt;&gt; 32</c>（算术右移恰好是 <c>(long)i</c>）。
/// TMP_TextSelector_A 的 <c>long num7 = (long)firstCharacterIndex &lt;&lt; 32; for (…) { … characterInfo[num7 &gt;&gt; 32] …; num7 += 4294967296L; }</c>，
/// 源码 <c>characterInfo[wInfo.firstCharacterIndex + i]</c>；CameraBloom 倒着走的 <c>w = (n &lt;&lt; 32) + (1L &lt;&lt; 32)</c>、<c>w += -4294967296L</c>。
///
/// 判据只看整份体里这个 64 位局部的读写：每次写都是整句赋值，值是 <c>x &lt;&lt; 32</c>（x 是 32 位整数）、<c>(x &lt;&lt; 32) ± c·2^32</c>、
/// <c>w ± c·2^32</c> 或常数 <c>c·2^32</c>；每次读都是 <c>w &gt;&gt; 32</c>（步进里读自己除外）；不作实参交出去、不在 lambda 里出现、
/// 不是 foreach / using / catch 声明的变量。于是任何时刻 w 的低 32 位都是 0、高 32 位是一个 int v——左移 32 位把模 2^32 的加减原样搬进高半字——
/// 写成 <c>v = x</c>、<c>v = x ± c</c>、<c>v = v ± c</c>、<c>v = c</c>，读成 <c>(long)v</c>。改写是精确的，不看名字、类型名或版本。
/// </summary>
public sealed class StructuredHighWordCounterPass : IStructuredResugaringPass
{
    private const int HalfBits = 32;

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var assignments = new Dictionary<int, List<SemanticStatement.Assign>>();
        Collect(body, assignments);
        var counts = StructuredExpressionWalk.CountLocals(body);
        var reads = new Dictionary<int, int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (HighWordOf(node) is { } id)
            {
                reads[id] = reads.GetValueOrDefault(id) + 1;
            }
        }

        var narrowed = new Dictionary<int, SemanticExpression.Local>();
        foreach (var (id, assigned) in assignments)
        {
            var target = (SemanticExpression.Local)assigned[0].Target;
            if (target.Type is not TypeConstraint.Integer { Width: 64, IsCharacter: false })
            {
                continue;
            }

            var word = target with { Type = new TypeConstraint.Integer(HalfBits, Signedness.Signed, target.Evidence) };
            var steps = assigned.Count(assign => IsStep(assign.Value, id));
            // 每次出现都得是上面几种之一：整句赋值的目标、步进里读自己、`w >> 32`。多出来的（实参、比较、别的运算）说明它不只是高半字。
            if (assigned.Any(assign => Narrowed(assign.Value, word) is null)
                || counts.GetValueOrDefault(id) != assigned.Count + steps + reads.GetValueOrDefault(id))
            {
                continue;
            }

            narrowed[id] = word;
        }

        if (narrowed.Count == 0)
        {
            return body;
        }

        // 先改读（`w >> 32` → `(long)v`，外面紧跟截回 32 位的直接是 v），再改赋值：值里不会有自己的 `w >> 32`（那样就不是上面几种写法）。
        var mapped = StructuredExpressionMap.Map(body, node => node switch
        {
            _ when HighWordOf(node) is { } id && narrowed.TryGetValue(id, out var word) =>
                new SemanticExpression.Unary("sign_extend", word, node.Type, node.Evidence),
            SemanticExpression.Unary
            {
                Operator: "truncate" or "cast" or "int_convert",
                Type: TypeConstraint.Integer { Width: HalfBits },
                Operand: SemanticExpression.Unary { Operator: "sign_extend", Operand: SemanticExpression.Local inner }
            } when narrowed.TryGetValue(inner.Id, out var word) && ReferenceEquals(inner, word) => word,
            _ => node
        });
        return (StructuredStatement.Block)MapAssignments(mapped, assign =>
            assign.Target is SemanticExpression.Local local && narrowed.TryGetValue(local.Id, out var word)
                ? assign with { Target = word, Value = Narrowed(assign.Value, word)! }
                : assign);
    }

    /// <summary><c>w &gt;&gt; 32</c>（算术右移、移位数是常数 32）里的 w。</summary>
    private static int? HighWordOf(SemanticExpression node) =>
        node is SemanticExpression.Binary { Operator: ">>", Left: SemanticExpression.Local local, Right: var bits }
        && SemanticConstants.TryInt64(bits, out var count)
        && count == HalfBits
            ? local.Id
            : null;

    /// <summary>步进 <c>w ± c·2^32</c>（读自己一次）。</summary>
    private static bool IsStep(SemanticExpression value, int id) =>
        value is SemanticExpression.Binary { Operator: "+" or "-" } sum
        && (sum.Left is SemanticExpression.Local { Id: var left } && left == id && High(sum.Right) is not null
            || sum.Operator == "+" && sum.Right is SemanticExpression.Local { Id: var right } && right == id && High(sum.Left) is not null);

    /// <summary>
    /// 赋给 w 的值换成赋给 v 的值：<c>x &lt;&lt; 32</c> → x；<c>(x &lt;&lt; 32) ± c·2^32</c> → <c>x ± c</c>；<c>w ± c·2^32</c> → <c>v ± c</c>；
    /// <c>c·2^32</c> → c。认不出给 null。
    /// </summary>
    private static SemanticExpression? Narrowed(SemanticExpression value, SemanticExpression.Local word)
    {
        if (High(value) is { } constant)
        {
            return new SemanticExpression.Constant(constant, word.Type, value.Evidence);
        }

        if (Base(value, word) is { } shifted)
        {
            return shifted;
        }

        if (value is not SemanticExpression.Binary { Operator: "+" or "-" } sum)
        {
            return null;
        }

        if (High(sum.Right) is { } right && Base(sum.Left, word) is { } left)
        {
            return Offset(left, sum.Operator == "+" ? right : unchecked(-right), word.Type, sum.Evidence);
        }

        return sum.Operator == "+" && High(sum.Left) is { } first && Base(sum.Right, word) is { } second
            ? Offset(second, first, word.Type, sum.Evidence)
            : null;
    }

    /// <summary>步进或初值的「底」：w 自己（换成 v），或 32 位整数左移 32 位（取那个整数）。</summary>
    private static SemanticExpression? Base(SemanticExpression expression, SemanticExpression.Local word) =>
        expression switch
        {
            SemanticExpression.Local local when local.Id == word.Id => word,
            SemanticExpression.Binary { Operator: "<<", Left: var x, Right: var bits }
                when SemanticConstants.TryInt64(bits, out var count)
                    && count == HalfBits
                    && x.Type is TypeConstraint.Integer { Width: HalfBits, IsCharacter: false } => x,
            _ => null
        };

    /// <summary>低 32 位全 0 的整数常量 <c>c·2^32</c> 的高半字 c（按 int 读）。</summary>
    private static int? High(SemanticExpression expression) =>
        expression is SemanticExpression.Constant
        && SemanticConstants.TryInt64(expression, out var value)
        && (value & 0xFFFF_FFFFL) == 0
            ? unchecked((int)(value >> HalfBits))
            : null;

    /// <summary><c>root ± |c|</c>，模 2^32；c 是 int.MinValue 时照写加法（两种写法同值）。</summary>
    private static SemanticExpression Offset(SemanticExpression root, int offset, TypeConstraint type, EvidenceSet evidence) =>
        offset == 0
            ? root
            : new SemanticExpression.Binary(
                offset < 0 && offset != int.MinValue ? "-" : "+",
                root,
                new SemanticExpression.Constant(offset < 0 && offset != int.MinValue ? -offset : offset, type, evidence),
                type,
                evidence);

    /// <summary>整句赋给局部的语句（含 for 的初值 / 步进），按目标分组。</summary>
    private static void Collect(StructuredStatement statement, Dictionary<int, List<SemanticStatement.Assign>> assignments)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local } assign }:
                Add(assign);
                break;
            case StructuredStatement.For loop:
                Add(loop.Initializer);
                Add(loop.Iterator);
                Collect(loop.Body, assignments);
                break;
            default:
                foreach (var child in Children(statement))
                {
                    Collect(child, assignments);
                }

                break;
        }

        void Add(SemanticStatement.Assign assign)
        {
            if (assign.Target is not SemanticExpression.Local local)
            {
                return;
            }

            if (!assignments.TryGetValue(local.Id, out var list))
            {
                assignments[local.Id] = list = [];
            }

            list.Add(assign);
        }
    }

    private static IEnumerable<StructuredStatement> Children(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements,
            StructuredStatement.If conditional => conditional.Else is { } otherwise ? [conditional.Then, otherwise] : [conditional.Then],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Using scope => [scope.Body],
            StructuredStatement.Switch selection => [.. selection.Cases.Select(arm => arm.Body), selection.Default],
            StructuredStatement.Try guarded => [guarded.Body, guarded.Handler],
            _ => []
        };

    /// <summary>把树里每句整句赋值（含 for 的初值 / 步进）交给 <paramref name="map"/>，其余形状不变。</summary>
    private static StructuredStatement MapAssignments(StructuredStatement statement, Func<SemanticStatement.Assign, SemanticStatement.Assign> map) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } semantic => semantic with { Statement = map(assign) },
            StructuredStatement.Block block => block with { Statements = [.. block.Statements.Select(item => MapAssignments(item, map))] },
            StructuredStatement.If conditional => conditional with
            {
                Then = (StructuredStatement.Block)MapAssignments(conditional.Then, map),
                Else = conditional.Else is { } otherwise ? (StructuredStatement.Block)MapAssignments(otherwise, map) : null
            },
            StructuredStatement.While loop => loop with { Body = (StructuredStatement.Block)MapAssignments(loop.Body, map) },
            StructuredStatement.DoWhile loop => loop with { Body = (StructuredStatement.Block)MapAssignments(loop.Body, map) },
            StructuredStatement.For loop => loop with
            {
                Initializer = map(loop.Initializer),
                Iterator = map(loop.Iterator),
                Body = (StructuredStatement.Block)MapAssignments(loop.Body, map)
            },
            StructuredStatement.ForEach loop => loop with { Body = (StructuredStatement.Block)MapAssignments(loop.Body, map) },
            StructuredStatement.Using scope => scope with { Body = (StructuredStatement.Block)MapAssignments(scope.Body, map) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(arm => arm with { Body = (StructuredStatement.Block)MapAssignments(arm.Body, map) })],
                Default = (StructuredStatement.Block)MapAssignments(selection.Default, map)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = (StructuredStatement.Block)MapAssignments(guarded.Body, map),
                Handler = (StructuredStatement.Block)MapAssignments(guarded.Handler, map)
            },
            _ => statement
        };
}
