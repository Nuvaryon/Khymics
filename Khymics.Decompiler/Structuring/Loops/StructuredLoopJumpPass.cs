using System.Collections.Immutable;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把能写成 <c>break</c> / <c>continue</c> 的 goto 写回去。判据只看结构位置：
/// <c>goto L</c> 之后接着执行的语句，与在同一处写 <c>break</c>（跳出最内层的循环 / switch）或
/// <c>continue</c>（最内层循环的下一圈）之后接着执行的语句是同一个位置，就用后者。
///
/// 「接着执行的位置」：跳过标签与不可见语句的下一条语句；落到语句表末尾就往外走——if 臂、块、try、using
/// 之后的语句；while 体末尾是回到头部测条件（与 continue、跳到 while 前标签同一处）；for / do-while / foreach
/// 体末尾是走步进 / 条件（只与 continue 同一处，跳到它们前面的标签会重新初始化，不算）；switch 分支末尾不算任何位置。
/// 支配树结构化为了下游抄写安全，跨循环的 continue / 跳出循环的 break 一律写成 goto；
/// 跳到外层循环头的 goto 若最内层循环正好是外层循环体的最后一句，就是 break。
///
/// 再一种：最内层循环 / switch 里某条路的尾巴（以跳转收尾），与这个循环 / switch 之后接着执行的那几句逐句相同
/// （跳转按实际落点比，<c>goto L</c> 与外面的 <c>break</c> 落到同一处也算同一句）——尾巴复制把循环出口的代码
/// 抄进了内层。那条尾巴就是 <c>break</c>。
/// </summary>
public sealed class StructuredLoopJumpPass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var index = new PositionIndex();
        index.Visit(body.Statements, "", ListKind.Root, null, null, -1);
        if (index.Labels.Count == 0)
        {
            return body;
        }

        var rewriter = new Rewriter(index);
        var rewritten = rewriter.List(body.Statements, "", []);
        return rewriter.Changed ? StructuredStatementFactory.Block(rewritten) : body;
    }

    private enum ListKind
    {
        Root,
        Through,
        WhileBody,
        StepBody,
        SwitchArm,
        Opaque
    }

    private sealed record ListInfo(
        ImmutableArray<StructuredStatement> Statements,
        ListKind Kind,
        string? ContainerPath,
        string? ParentList,
        int ParentIndex);

    private sealed class PositionIndex
    {
        public Dictionary<string, ListInfo> Lists { get; } = new(StringComparer.Ordinal);

        public Dictionary<string, (string List, int Index)> Labels { get; } = new(StringComparer.Ordinal);

        public HashSet<string> Duplicated { get; } = new(StringComparer.Ordinal);

        public void Visit(
            ImmutableArray<StructuredStatement> statements,
            string path,
            ListKind kind,
            string? container,
            string? parentList,
            int parentIndex)
        {
            Lists[path] = new ListInfo(statements, kind, container, parentList, parentIndex);
            for (var index = 0; index < statements.Length; index++)
            {
                var statementPath = $"{path}/{index}";
                switch (statements[index])
                {
                    case StructuredStatement.Label label:
                        if (!Labels.TryAdd(label.Name, (path, index)))
                        {
                            Duplicated.Add(label.Name);
                        }

                        break;
                    case StructuredStatement.Block block:
                        Visit(block.Statements, statementPath + "N", ListKind.Through, statementPath, path, index);
                        break;
                    case StructuredStatement.If conditional:
                        Visit(conditional.Then.Statements, statementPath + "T", ListKind.Through, statementPath, path, index);
                        if (conditional.Else is { } otherwise)
                        {
                            Visit(otherwise.Statements, statementPath + "E", ListKind.Through, statementPath, path, index);
                        }

                        break;
                    case StructuredStatement.While loop:
                        Visit(loop.Body.Statements, statementPath + "B", ListKind.WhileBody, statementPath, path, index);
                        break;
                    case StructuredStatement.DoWhile loop:
                        Visit(loop.Body.Statements, statementPath + "B", ListKind.StepBody, statementPath, path, index);
                        break;
                    case StructuredStatement.For loop:
                        Visit(loop.Body.Statements, statementPath + "B", ListKind.StepBody, statementPath, path, index);
                        break;
                    case StructuredStatement.ForEach loop:
                        Visit(loop.Body.Statements, statementPath + "B", ListKind.StepBody, statementPath, path, index);
                        break;
                    case StructuredStatement.Using scope:
                        Visit(scope.Body.Statements, statementPath + "U", ListKind.Through, statementPath, path, index);
                        break;
                    case StructuredStatement.Switch selection:
                        for (var arm = 0; arm < selection.Cases.Length; arm++)
                        {
                            Visit(selection.Cases[arm].Body.Statements, statementPath + "C" + arm, ListKind.SwitchArm, statementPath, path, index);
                        }

                        Visit(selection.Default.Statements, statementPath + "D", ListKind.SwitchArm, statementPath, path, index);
                        break;
                    case StructuredStatement.Try guarded:
                        Visit(guarded.Body.Statements, statementPath + "TB", ListKind.Through, statementPath, path, index);
                        if (!guarded.Catches.IsDefaultOrEmpty)
                        {
                            for (var clauseIndex = 0; clauseIndex < guarded.Catches.Length; clauseIndex++)
                            {
                                Visit(guarded.Catches[clauseIndex].Body.Statements, statementPath + "TC" + clauseIndex, ListKind.Through, statementPath, path, index);
                            }
                        }
                        else if (!guarded.IsFinally)
                        {
                            Visit(guarded.Handler.Statements, statementPath + "TH", guarded.IsFault ? ListKind.Opaque : ListKind.Through, statementPath, path, index);
                        }

                        if (guarded.EffectiveFinally is { } finallyBlock)
                        {
                            Visit(finallyBlock.Statements, statementPath + "TF", ListKind.Opaque, statementPath, path, index);
                        }

                        break;
                }
            }
        }

        /// <summary>从语句表 <paramref name="list"/> 的第 <paramref name="index"/> 处起，接着执行的位置。</summary>
        public string Next(string list, int index)
        {
            for (var guard = 0; guard < 4096; guard++)
            {
                var info = Lists[list];
                var statements = info.Statements;
                while (index < statements.Length
                    && (statements[index] is StructuredStatement.Label || StructuredContinuation.IsInvisible(statements[index])))
                {
                    index++;
                }

                if (index < statements.Length)
                {
                    var path = $"{list}/{index}";
                    return statements[index] is StructuredStatement.While ? "head:" + path : "stmt:" + path;
                }

                switch (info.Kind)
                {
                    case ListKind.Root:
                        return "end";
                    case ListKind.WhileBody:
                        return "head:" + info.ContainerPath;
                    case ListKind.StepBody:
                        return "step:" + info.ContainerPath;
                    case ListKind.Through:
                        list = info.ParentList!;
                        index = info.ParentIndex + 1;
                        continue;
                    default:
                        return "none:" + list;
                }
            }

            return "none:" + list;
        }

        /// <summary>
        /// 语句之后接着执行的那段语句表与起点（跳过标签 / 不可见语句；落到 if 臂、块、try 末尾就到外层接着找）。
        /// 落到循环体末尾、switch 分支末尾、方法末尾则没有。
        /// </summary>
        public (string List, int Index)? Following(string statementPath)
        {
            var cut = statementPath.LastIndexOf('/');
            var list = statementPath[..cut];
            var index = int.Parse(statementPath[(cut + 1)..], System.Globalization.CultureInfo.InvariantCulture) + 1;
            for (var guard = 0; guard < 4096; guard++)
            {
                var info = Lists[list];
                while (index < info.Statements.Length
                    && (info.Statements[index] is StructuredStatement.Label || StructuredContinuation.IsInvisible(info.Statements[index])))
                {
                    index++;
                }

                if (index < info.Statements.Length)
                {
                    return (list, index);
                }

                if (info.Kind != ListKind.Through)
                {
                    return null;
                }

                list = info.ParentList!;
                index = info.ParentIndex + 1;
            }

            return null;
        }

        public string AfterStatement(string statementPath)
        {
            var cut = statementPath.LastIndexOf('/');
            return Next(statementPath[..cut], int.Parse(statementPath[(cut + 1)..], System.Globalization.CultureInfo.InvariantCulture) + 1);
        }
    }

    /// <param name="Statement">循环 / switch；try 体的标记帧为空（break / continue 可以穿过，尾巴比较不行）。</param>
    private sealed record Frame(string Path, StructuredStatement? Statement);

    private sealed class Rewriter(PositionIndex index)
    {
        public bool Changed { get; private set; }

        public ImmutableArray<StructuredStatement> List(
            ImmutableArray<StructuredStatement> statements,
            string path,
            ImmutableList<Frame> frames)
        {
            var builder = new List<StructuredStatement>(statements.Length);
            for (var position = 0; position < statements.Length; position++)
            {
                var rewritten = Statement(statements[position], $"{path}/{position}", frames);
                builder.Add(rewritten);
                if (!StructuredContinuation.CanCompleteNormally(statements[position])
                    && StructuredContinuation.CanCompleteNormally(rewritten))
                {
                    while (position + 1 < statements.Length
                        && StructuredContinuation.IsInvisible(statements[position + 1])
                        && !StructuredContinuation.CanCompleteNormally(statements[position + 1]))
                    {
                        position++;
                    }
                }
            }

            if (TailBreak(statements, path, frames) is { } start)
            {
                var evidence = statements[start].Evidence;
                builder.RemoveRange(start, builder.Count - start);
                builder.Add(new StructuredStatement.Break(evidence));
                Changed = true;
            }

            return [.. builder];
        }

        private const int MaximumTail = 16;

        /// <summary>本表从哪一句起的尾巴与最内层循环 / switch 之后接着执行的那几句相同（取最长的）。</summary>
        private int? TailBreak(ImmutableArray<StructuredStatement> statements, string path, ImmutableList<Frame> frames)
        {
            if (frames.IsEmpty || frames[^1].Statement is null || statements.IsEmpty)
            {
                return null;
            }

            var owner = frames[^1];
            if (index.Following(owner.Path) is not var (parentPath, start))
            {
                return null;
            }

            var parent = index.Lists[parentPath].Statements;

            var outer = frames.RemoveRange(frames.Count - 1, 1);
            var last = statements.Length - 1;
            if (StructuredContinuation.CanCompleteNormally(statements[last]))
            {
                return null;
            }

            for (var from = Math.Max(0, statements.Length - MaximumTail); from <= last; from++)
            {
                var length = statements.Length - from;
                if (start + length > parent.Length)
                {
                    continue;
                }

                var same = true;
                for (var offset = 0; offset < length && same; offset++)
                {
                    same = Same(
                        statements[from + offset], $"{path}/{from + offset}", frames,
                        parent[start + offset], $"{parentPath}/{start + offset}", outer);
                }

                if (same)
                {
                    return from;
                }
            }

            return null;
        }

        /// <summary>两句执行起来一样：普通语句结构相同；跳转落到同一处；if / 块逐句比。别的复合语句不比。</summary>
        private bool Same(
            StructuredStatement left, string leftPath, ImmutableList<Frame> leftFrames,
            StructuredStatement right, string rightPath, ImmutableList<Frame> rightFrames)
        {
            if (IsJump(left) && IsJump(right))
            {
                return Target(left, leftPath, leftFrames) is { } leftTarget
                    && leftTarget == Target(right, rightPath, rightFrames);
            }

            switch (left, right)
            {
                case (StructuredStatement.Semantic a, StructuredStatement.Semantic b):
                    return StructuralEquality.Equal(a.Statement, b.Statement);
                case (StructuredStatement.Block a, StructuredStatement.Block b):
                    return SameList(a.Statements, leftPath + "N", leftFrames, b.Statements, rightPath + "N", rightFrames);
                case (StructuredStatement.If a, StructuredStatement.If b):
                    return StructuralEquality.Equal(a.Condition, b.Condition)
                        && SameList(a.Then.Statements, leftPath + "T", leftFrames, b.Then.Statements, rightPath + "T", rightFrames)
                        && (a.Else, b.Else) switch
                        {
                            (null, null) => true,
                            ({ } x, { } y) => SameList(x.Statements, leftPath + "E", leftFrames, y.Statements, rightPath + "E", rightFrames),
                            _ => false
                        };
                default:
                    return false;
            }
        }

        private bool SameList(
            ImmutableArray<StructuredStatement> left, string leftPath, ImmutableList<Frame> leftFrames,
            ImmutableArray<StructuredStatement> right, string rightPath, ImmutableList<Frame> rightFrames)
        {
            if (left.Length != right.Length)
            {
                return false;
            }

            for (var position = 0; position < left.Length; position++)
            {
                if (!Same(left[position], $"{leftPath}/{position}", leftFrames, right[position], $"{rightPath}/{position}", rightFrames))
                {
                    return false;
                }
            }

            return true;
        }

        private static bool IsJump(StructuredStatement statement) =>
            statement is StructuredStatement.Goto or StructuredStatement.Break or StructuredStatement.Continue;

        /// <summary>跳转实际落到的位置（与 <see cref="PositionIndex.Next"/> 同一套记号）。</summary>
        private string? Target(StructuredStatement jump, string path, ImmutableList<Frame> frames)
        {
            var breakable = frames.LastOrDefault(frame => frame.Statement is not null);
            var loop = frames.LastOrDefault(frame => frame.Statement is not null and not StructuredStatement.Switch);
            return jump switch
            {
                StructuredStatement.Goto go when !index.Duplicated.Contains(go.TargetLabel)
                    && index.Labels.TryGetValue(go.TargetLabel, out var label) => index.Next(label.List, label.Index),
                StructuredStatement.Break when breakable is not null => index.AfterStatement(breakable.Path),
                StructuredStatement.Continue when loop is not null =>
                    (loop.Statement is StructuredStatement.While ? "head:" : "step:") + loop.Path,
                _ => null
            };
        }

        private StructuredStatement.Block Block(StructuredStatement.Block block, string path, ImmutableList<Frame> frames) =>
            block with { Statements = List(block.Statements, path, frames) };

        private StructuredStatement Statement(StructuredStatement statement, string path, ImmutableList<Frame> frames)
        {
            switch (statement)
            {
                case StructuredStatement.Goto jump:
                    return Jump(jump, frames) ?? jump;
                case StructuredStatement.Block block:
                    return Block(block, path + "N", frames);
                case StructuredStatement.If conditional:
                    return conditional with
                    {
                        Then = Block(conditional.Then, path + "T", frames),
                        Else = conditional.Else is { } otherwise ? Block(otherwise, path + "E", frames) : null
                    };
                case StructuredStatement.While loop:
                    return loop with { Body = Block(loop.Body, path + "B", frames.Add(new Frame(path, loop))) };
                case StructuredStatement.DoWhile loop:
                    return loop with { Body = Block(loop.Body, path + "B", frames.Add(new Frame(path, loop))) };
                case StructuredStatement.For loop:
                    return loop with { Body = Block(loop.Body, path + "B", frames.Add(new Frame(path, loop))) };
                case StructuredStatement.ForEach loop:
                    return loop with { Body = Block(loop.Body, path + "B", frames.Add(new Frame(path, loop))) };
                case StructuredStatement.Using scope:
                    return scope with { Body = Block(scope.Body, path + "U", frames.Add(new Frame(path, null))) };
                case StructuredStatement.Switch selection:
                {
                    var inner = frames.Add(new Frame(path, selection));
                    return selection with
                    {
                        Cases = [.. selection.Cases.Select((item, arm) => item with { Body = Block(item.Body, path + "C" + arm, inner) })],
                        Default = Block(selection.Default, path + "D", inner)
                    };
                }

                case StructuredStatement.Try guarded:
                {
                    var marked = frames.Add(new Frame(path, null));
                    return guarded with
                    {
                        Body = Block(guarded.Body, path + "TB", marked),
                        Catches = guarded.Catches.IsDefaultOrEmpty
                            ? guarded.Catches
                            : guarded.Catches
                                .Select((clause, clauseIndex) => clause with { Body = Block(clause.Body, path + "TC" + clauseIndex, marked) })
                                .ToImmutableArray(),
                        // finally / fault 里的跳转另有规矩，不动。
                        Handler = guarded.IsFinally || guarded.IsFault || !guarded.Catches.IsDefaultOrEmpty
                            ? guarded.Handler
                            : Block(guarded.Handler, path + "TH", marked)
                    };
                }
                default:
                    return statement;
            }
        }

        private StructuredStatement? Jump(StructuredStatement.Goto jump, ImmutableList<Frame> frames)
        {
            if (frames.All(frame => frame.Statement is null)
                || index.Duplicated.Contains(jump.TargetLabel)
                || !index.Labels.TryGetValue(jump.TargetLabel, out var label))
            {
                return null;
            }

            var target = index.Next(label.List, label.Index);
            var breakable = frames.LastOrDefault(frame => frame.Statement is not null);
            if (breakable is not null && index.AfterStatement(breakable.Path) == target)
            {
                Changed = true;
                return new StructuredStatement.Break(jump.Evidence);
            }

            var loop = frames.LastOrDefault(frame => frame.Statement is not null and not StructuredStatement.Switch);
            if (loop is not null
                && target == (loop.Statement is StructuredStatement.While ? "head:" : "step:") + loop.Path)
            {
                Changed = true;
                return new StructuredStatement.Continue(jump.Evidence);
            }

            return null;
        }
    }
}
