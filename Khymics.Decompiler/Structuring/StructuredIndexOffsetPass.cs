using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 下标偏移写回下标。clang 把源码里每处写的 <c>i + 1</c> 合成一个寄存器（公共子表达式），又常把循环下标的步进排到体的中间，
/// 于是出了一串只在下标里用的偏移局部：Dreamteck 的网格复制（game_3）
/// <c>while (num3 &lt; triangles.Length) { int index = num3; int index3 = num3 + 2; int num4 = num3 + 1; num3 = num4 + 2; … triangles[index] … triangles2[num4] … }</c>，
/// 源码 <c>for (int i = 0; i &lt; triangles.Length; i += 3) { newTris[i] = triangles[i]; newTris[i + 1] = triangles[i + 1]; … }</c>；
/// CameraBloom 的 <c>int index = i + 1; … bloomPyramid[index] …</c>（源码三处都写 <c>bloomPyramid[num5 + 1]</c>）。两步：
/// <list type="number">
/// <item>（先合链）偏移局部的偏移局部合到同一个基上：<c>L = B ± d1; …; M = L ± d2</c>，L 全方法只定义一次、其间同一层不写 B、没有标签，
/// 合出来正好是 B（M 是 B 的拷贝）或 M 就是 B（B 自己的步进）时，M 的值换成 <c>B ± (d1 + d2)</c>（模运算下精确，不看 L 别处怎么用）。GameAnalytics Studio.GetGameNames 的
/// <c>a = x + 1; b = a - 1; x = b + 1; … ToString(a) … Games[b]</c> 里 b 就是 x，之后两步才认得出步进和下标。</item>
/// <item>循环体里的归纳步进 <c>B = E</c>（E 只在寄存器上算，读 B 本身或体里先前由 B 算出的偏移局部）：之后同一层的语句不读写 B、不写 E 读的局部，
/// 没有离开这一圈的跳转（break / continue / return / throw / goto，内层循环、switch 自己的 break 不算）和标签，B 不在 try 里赋值、
/// 不在 lambda 里出现——挪到体的末尾（进下一圈、求循环条件之前，B 的值与原来一样）。</item>
/// <item>只定义一次的偏移局部 <c>L = B</c> / <c>L = B ± d</c>（B 是局部，d 是整数常数或寄存器里的不变量，见 <see cref="Base"/>；L 与 B 同宽）：
/// 读都在定义之后同一层的语句里，每处都在下标里（数组元素的下标、索引器的第一个实参，可隔着 ± 偏移与数值转换）或在 B 自己的步进
/// <c>B = L ± k</c> 里；其间值读的局部都不变（B 的步进那句只能是最后一处读）、没有标签——每处换成值（与外层的常数偏移合并），删掉定义。</item>
/// </list>
/// 判据只看数据流与用法，不看名字。
/// </summary>
public sealed class StructuredIndexOffsetPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var counts = StructuredExpressionWalk.CountLocals(body);

        // 在 try 体里赋值的局部（抛出时 catch 与之后的代码看得到它赋没赋上）、在 lambda 里出现的局部（回调时读写）都不动。
        var pinned = Statements(body)
            .OfType<StructuredStatement.Try>()
            .SelectMany(guarded => Statements(guarded.Body))
            .Select(statement => statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } } ? target.Id : -1)
            .Concat(StructuredExpressionWalk.All(body)
                .OfType<SemanticExpression.Lambda>()
                .SelectMany(lambda => SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                .Select(local => local.Id))
            .Where(id => id >= 0)
            .ToHashSet();
        var definitions = new Dictionary<int, int>();
        var rewriter = new Rewriter(counts, pinned, id => definitions.TryGetValue(id, out var known) ? known : definitions[id] = ScalarizedValueMerge.Writes(body, id));
        var rewritten = rewriter.Block(body, loopBody: false);
        return rewriter.Changed ? rewritten : body;
    }

    /// <summary>
    /// <paramref name="counts"/>：全方法里各局部的出现次数（读写都算），每次改写后增量更新。L 的出现除了这次定义都得在区间里、换完一处不剩，
    /// 别处的定义、自己读自己（<c>L = L + 1</c>）、lambda 里的出现就都排除了。
    /// </summary>
    private sealed class Rewriter(Dictionary<int, int> counts, IReadOnlySet<int> pinned, Func<int, int> writes)
    {
        public bool Changed { get; private set; }

        public StructuredStatement.Block Block(StructuredStatement.Block block, bool loopBody)
        {
            var statements = block.Statements.Select(Nested).ToList();
            // 每句里各局部的出现次数，建一次、改写过的那句再重算（一句可能是整条循环，候选多时反复走子树太贵）。
            var occurrences = statements.Select(StructuredExpressionWalk.CountLocals).ToList();
            Rebase(statements, occurrences);
            if (loopBody)
            {
                Sink(statements, occurrences);
            }

            Expand(statements, occurrences);
            return block with { Statements = [.. statements] };
        }

        private StructuredStatement Nested(StructuredStatement statement) => statement switch
        {
            StructuredStatement.While loop => loop with { Body = Block(loop.Body, loopBody: true) },
            StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body, loopBody: true) },
            StructuredStatement.For loop => loop with { Body = Block(loop.Body, loopBody: true) },
            _ => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => Block(child, loopBody: false))
        };

        /// <summary>偏移链合到同一个基上（见类说明第 0 步）。</summary>
        private void Rebase(List<StructuredStatement> statements, List<Dictionary<int, int>> occurrences)
        {
            for (var index = 1; index < statements.Count; index++)
            {
                if (statements[index] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Binary { Operator: "+" or "-" } value } assign
                    } semantic
                    || ConstantOffset(value) is not { } offset
                    || offset.Id == target.Id
                    || pinned.Contains(offset.Id)
                    || !SameWidth(target.Type, offset.Type)
                    || writes(offset.Id) != 1)
                {
                    continue;
                }

                var definition = statements.FindLastIndex(index - 1, statement => StructuredLocalWrites.Writes(statement, offset.Id));
                if (definition < 0
                    || statements[definition] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var defined }, Value: var shifted }
                    }
                    || defined != offset.Id
                    || (shifted is SemanticExpression.Local ? shifted : shifted is SemanticExpression.Binary { Operator: "+" or "-" } inner ? ConstantOffset(inner) : null)
                        is not SemanticExpression.Local root
                    || root.Id == offset.Id
                    || pinned.Contains(root.Id)
                    || !SameWidth(offset.Type, root.Type)
                    || Enumerable.Range(definition + 1, index - definition - 1).Any(position =>
                        StructuredLocalWrites.Writes(statements[position], root.Id)
                        || Statements(statements[position]).Any(item => item is StructuredStatement.Label))
                    || Folded(value with
                        {
                            Left = value.Left is SemanticExpression.Local { Id: var left } && left == offset.Id ? shifted : value.Left,
                            Right = value.Right is SemanticExpression.Local { Id: var right } && right == offset.Id ? shifted : value.Right
                        }) is not { } rebased
                    || SemanticExpressionWalk.All(rebased).Any(node => node is SemanticExpression.Local { Id: var id } && id == offset.Id)
                    // 只合两种：合完正好是基本身（M 是 B 的拷贝），或者 M 就是 B（B 自己的步进）。别的值用途（k = index + 5）留着那个中间局部。
                    || !(rebased is SemanticExpression.Local { Id: var copied } && copied == root.Id || target.Id == root.Id))
                {
                    continue;
                }

                statements[index] = semantic with { Statement = assign with { Value = rebased } };
                occurrences[index] = StructuredExpressionWalk.CountLocals(statements[index]);
                counts[offset.Id] = counts.GetValueOrDefault(offset.Id) - 1;
                counts[root.Id] = counts.GetValueOrDefault(root.Id) + 1;
                Changed = true;
            }
        }

        /// <summary><c>L + c</c> / <c>c + L</c> / <c>L - c</c>（c 是整数常数）里的 L。</summary>
        private static SemanticExpression.Local? ConstantOffset(SemanticExpression.Binary value) => value switch
        {
            { Left: SemanticExpression.Local local, Right: SemanticExpression.Constant constant } when IsIntegerConstant(constant) => local,
            { Operator: "+", Left: SemanticExpression.Constant constant, Right: SemanticExpression.Local local } when IsIntegerConstant(constant) => local,
            _ => null
        };

        private static bool IsIntegerConstant(SemanticExpression.Constant constant) =>
            constant is { Value: not (null or bool or char or float or double or decimal or string), Type: not TypeConstraint.Float }
            && SemanticConstants.TryInt64(constant, out _);

        /// <summary>循环体里的归纳步进沉到体的末尾（见类说明第 1 步）；体尾一句 continue 什么也不改，步进放在它前面。</summary>
        private void Sink(List<StructuredStatement> statements, List<Dictionary<int, int>> occurrences)
        {
            var end = statements.Count > 0 && statements[^1] is StructuredStatement.Continue ? statements.Count - 1 : statements.Count;
            for (var index = end - 2; index >= 0; index--)
            {
                if (statements[index] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local counter, Value: var step }
                    } update
                    || pinned.Contains(counter.Id)
                    || !IsRegisterValue(step)
                    || !Steps(step, counter.Id, statements.Take(index)))
                {
                    continue;
                }

                var reads = SemanticExpressionWalk.All(step).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
                if (Enumerable.Range(index + 1, end - index - 1).Any(position => occurrences[position].ContainsKey(counter.Id)
                        || reads.Any(read => StructuredLocalWrites.Writes(statements[position], read))
                        || LeavesTheIteration(statements[position], breakNested: false, continueNested: false)))
                {
                    continue;
                }

                var counted = occurrences[index];
                statements.RemoveAt(index);
                occurrences.RemoveAt(index);
                statements.Insert(end - 1, update);
                occurrences.Insert(end - 1, counted);
                Changed = true;
            }
        }

        /// <summary>步进的值读计数器本身，或读体里先前由计数器算出的偏移局部（<c>num4 = num3 + 1; num3 = num4 + 2</c>）。</summary>
        private static bool Steps(SemanticExpression step, int counter, IEnumerable<StructuredStatement> before)
        {
            var offsets = before
                .Select(statement => statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                }
                    && Base(value) is { } root && root.Id == counter
                    ? local.Id
                    : -1)
                .Where(id => id >= 0)
                .ToHashSet();
            return SemanticExpressionWalk.All(step).Any(node => node is SemanticExpression.Local { Id: var id } && (id == counter || offsets.Contains(id)));
        }

        /// <summary>只定义一次、只在下标与步进里读的偏移局部换回 <c>B ± c</c>（见类说明第 2 步）。</summary>
        private void Expand(List<StructuredStatement> statements, List<Dictionary<int, int>> occurrences)
        {
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                    }
                    || Base(value) is not { } root
                    || !SameWidth(local.Type, root.Type)
                    || pinned.Contains(root.Id))
                {
                    continue;
                }

                var uses = occurrences.Select(map => map.GetValueOrDefault(local.Id)).ToList();
                var last = uses.FindLastIndex(count => count > 0);
                if (uses.Skip(index + 1).Sum() != counts.GetValueOrDefault(local.Id) - 1)
                {
                    continue;
                }

                var operands = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(read => read.Id).Where(id => id != root.Id).ToList();
                var rewritten = new List<StructuredStatement>();
                for (var position = index + 1; position <= last; position++)
                {
                    var statement = statements[position];
                    if (Statements(statement).Any(item => item is StructuredStatement.Label)
                        || operands.Any(operand => pinned.Contains(operand) || StructuredLocalWrites.Writes(statement, operand))
                        || StructuredLocalWrites.Writes(statement, root.Id) && !(position == last && IsStep(statement, root.Id))
                        || Replace(statement, local.Id, root.Id, value) is not { } replaced)
                    {
                        rewritten = null;
                        break;
                    }

                    rewritten.Add(replaced);
                }

                if (rewritten is null)
                {
                    continue;
                }

                for (var position = index + 1; position <= last; position++)
                {
                    statements[position] = rewritten[position - index - 1];
                    occurrences[position] = StructuredExpressionWalk.CountLocals(statements[position]);
                }

                // 定义里的那次 B 没了，每处 L 换成了一次 B。
                counts[root.Id] = counts.GetValueOrDefault(root.Id) + uses.Skip(index + 1).Sum() - 1;
                counts.Remove(local.Id);
                statements.RemoveAt(index);
                occurrences.RemoveAt(index);
                index--;
                Changed = true;
            }
        }

        private static SemanticExpression Folded(SemanticExpression expression) => StructuredConstantOffsetFoldPass.Fold(expression) ?? expression;

        /// <summary>B 自己的步进 <c>B = E</c>：E 只在寄存器上算（求值时不会经 ref / out 先改了 B 再读 L 换成的 <c>B ± c</c>）。</summary>
        private static bool IsStep(StructuredStatement statement, int root) =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var step }
            }
            && target == root
            && IsRegisterValue(step);

        /// <summary>把下标里、B 的步进右边的 L 换成它的值；还剩别处的 L（当值用、当实参传）时为 null。</summary>
        private static StructuredStatement? Replace(StructuredStatement statement, int local, int root, SemanticExpression value)
        {
            SemanticExpression Offset(SemanticExpression index) => index switch
            {
                SemanticExpression.Local { Id: var id } when id == local => value,
                SemanticExpression.Binary { Operator: "+" or "-" } offset => Folded(offset with { Left = Offset(offset.Left), Right = Offset(offset.Right) }),
                SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend" or "truncate" } converted =>
                    converted with { Operand = Offset(converted.Operand) },
                _ => index
            };

            // 区间里写 B 的只有最后那句步进（Expand 已按 IsStep 查过）。
            var stepped = statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var step } assign
            } semantic
                && target == root
                ? semantic with { Statement = assign with { Value = Offset(step) } }
                : statement;
            var replaced = StructuredExpressionMap.Map(stepped, node => node switch
            {
                SemanticExpression.ArrayElement element => element with
                {
                    Index = Offset(element.Index),
                    Second = element.Second is { } second ? Offset(second) : null
                },
                SemanticExpression.Call { Method.Name: "get_Item" or "set_Item", Receiver: not null, Arguments: [var first, ..] } indexer =>
                    indexer with { Arguments = indexer.Arguments.SetItem(0, Offset(first)) },
                _ => node
            });
            return StructuredExpressionWalk.CountLocals(replaced).ContainsKey(local) ? null : replaced;
        }
    }

    /// <summary>
    /// 偏移局部的基准 B：值是 <c>B</c>、<c>B ± d</c> 或 <c>d + B</c>，d 是寄存器里的不变量——整数常数、整数局部 / 形参，或局部数组的 <c>Length</c>
    /// （数组建好长度就不变；<c>triangles.Length + i</c>，源码 <c>newTris[i + triangles.Length]</c>）。别的为 null。
    /// </summary>
    private static SemanticExpression.Local? Base(SemanticExpression value) => value switch
    {
        SemanticExpression.Local local => local,
        SemanticExpression.Binary { Operator: "+" or "-", Left: SemanticExpression.Local local, Right: var offset } when IsOffset(offset) => local,
        SemanticExpression.Binary { Operator: "+", Left: var offset, Right: SemanticExpression.Local local } when IsOffset(offset) => local,
        _ => null
    };

    private static bool IsOffset(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Constant { Value: not (null or bool or char or float or double or decimal or string), Type: not TypeConstraint.Float } =>
            SemanticConstants.TryInt64(expression, out _),
        SemanticExpression.Local { Type: TypeConstraint.Integer } or SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.Integer } => true,
        SemanticExpression.Field { Key.Name: "Length", Receiver: SemanticExpression.Local or SemanticExpression.Parameter { Index: >= 0 } } => true,
        _ => false
    };

    private static bool SameWidth(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Integer { Width: > 1 } a && right is TypeConstraint.Integer b && a.Width == b.Width;

    /// <summary>只在寄存器上算：局部、形参、常数与它们的整数 / 浮点运算、选择（不读内存、不调用）。</summary>
    private static bool IsRegisterValue(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
        SemanticExpression.Binary binary => IsRegisterValue(binary.Left) && IsRegisterValue(binary.Right),
        SemanticExpression.Unary unary => IsRegisterValue(unary.Operand),
        SemanticExpression.RuntimeIntrinsic select when SemanticSubstitution.IsSelect(select.Name) => select.Arguments.All(IsRegisterValue),
        _ => false
    };

    /// <summary>
    /// 离开这一圈或从别处进来：标签、goto、return、throw，以及属于这一层循环的 break / continue
    /// （内层循环里的、switch 里的 break 只离开它们自己）。
    /// </summary>
    private static bool LeavesTheIteration(StructuredStatement statement, bool breakNested, bool continueNested) => statement switch
    {
        StructuredStatement.Break => !breakNested,
        StructuredStatement.Continue => !continueNested,
        StructuredStatement.Label or StructuredStatement.Goto => true,
        StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => true,
        StructuredStatement.While loop => LeavesTheIteration(loop.Body, true, true),
        StructuredStatement.DoWhile loop => LeavesTheIteration(loop.Body, true, true),
        StructuredStatement.For loop => LeavesTheIteration(loop.Body, true, true),
        StructuredStatement.ForEach loop => LeavesTheIteration(loop.Body, true, true),
        StructuredStatement.Switch selection => selection.Cases.Any(item => LeavesTheIteration(item.Body, true, continueNested))
            || LeavesTheIteration(selection.Default, true, continueNested),
        _ => Children(statement).Any(child => LeavesTheIteration(child, breakNested, continueNested))
    };

    private static IEnumerable<StructuredStatement> Children(StructuredStatement statement) => statement switch
    {
        StructuredStatement.Block block => block.Statements,
        StructuredStatement.If conditional => conditional.Else is null ? [conditional.Then] : [conditional.Then, conditional.Else],
        StructuredStatement.While loop => [loop.Body],
        StructuredStatement.DoWhile loop => [loop.Body],
        StructuredStatement.For loop => [loop.Body],
        StructuredStatement.ForEach loop => [loop.Body],
        StructuredStatement.Using scoped => [scoped.Body],
        StructuredStatement.Switch selection => selection.Cases.Select(item => (StructuredStatement)item.Body).Append(selection.Default),
        StructuredStatement.Try guarded => [guarded.Body, guarded.Handler],
        _ => []
    };

    private static IEnumerable<StructuredStatement> Statements(StructuredStatement statement) =>
        Children(statement).SelectMany(Statements).Prepend(statement);
}
