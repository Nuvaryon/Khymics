using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把 IL2CPP 内联的 <c>Math.Round</c> 收回去。
///
/// mscorlib 的 banker's rounding 在 ARM64 上是：负半边 <c>frintp(x-0.5)</c>、
/// 正半边 <c>frintm(x+0.5)</c>，恰为 ±0.5 时用整数奇偶决定方向，最后
/// <c>NaN → INT_MIN</c>。源码只是 <c>(int)Math.Round(x)</c>。
/// </summary>
public sealed class MathRoundResugarPass : IStructuredResugaringPass
{
    private static readonly TypeKey MathType = new("mscorlib.dll", "System", "Math");

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var nextLocalId = StructuredLocalNumbering.NextOuterId(
            StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>().Select(local => local.Id));
        return DropUnreadRoundFractions(RewriteBlock(body, ref nextLocalId));
    }

    /// <summary>
    /// banker's rounding 内联先算 x 的小数部分，只为 ±0.5 那两支判奇偶：<c>r = modf(&amp;ip, x)</c>
    /// （libm 把小数部分放在 d0）或 <see cref="ModfFolding"/> 写开的 <c>r = x - Truncate(x)</c>。
    /// 那两支折成 <c>Round(x)</c> 之后整个方法里再没人读 r，这句就是内联留下的临时，
    /// 和表达式语句形的 modf 一样删掉；r 还有人读时不动。<c>x - Truncate(x)</c> 本身无副作用、不抛：x 是局部、形参、常数
    /// 或 this 上的字段（CoinsScreen 的 <c>displayedValue - Math.Truncate(displayedValue)</c>；Round 的实参没绑成同一个值时 x 还会是别的，
    /// CurrencyCounterUI 的 <c>num - Math.Truncate(num)</c>）就删，不再要求 x 是某个 Round 的局部实参——用户写的未读小数部分 clang 早已删掉，
    /// 留到这里的只有内联的临时。modf 形还经指针写整数部分，仍只认 Round 的局部实参。
    /// </summary>
    private static StructuredStatement.Block DropUnreadRoundFractions(StructuredStatement.Block body)
    {
        var sources = new HashSet<int>();
        var truncates = false;
        foreach (var expression in StructuredExpressionWalk.All(body))
        {
            if (expression is SemanticExpression.Call { Arguments.IsDefault: false, Arguments.Length: 1 } roundCall
                && (roundCall.DisplayName is "Round" or "Math.Round" or "MathF.Round"
                    || roundCall.Method is { Name: "Round", DeclaringType.Name: "Math" or "MathF" })
                && PeelConvert(roundCall.Arguments[0]) is SemanticExpression.Local local)
            {
                sources.Add(local.Id);
            }

            truncates |= expression is SemanticExpression.Call { DisplayName: "Truncate" }
                || expression is SemanticExpression.Call { Method: { Name: "Truncate", DeclaringType.Name: "Math" or "MathF" } };
        }

        if (sources.Count == 0 && !truncates)
        {
            return body;
        }

        var mentions = StructuredExpressionWalk.CountLocals(body);
        return WithoutStatements(body, statement =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local fraction,
                    Value: var value
                }
            }
            && mentions.GetValueOrDefault(fraction.Id) == 1
            && IsFractionOfRoundSource(value, sources));
    }

    private static bool IsFractionOfRoundSource(SemanticExpression value, IReadOnlySet<int> sources) =>
        value switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var arguments } when IsModfName(name) =>
                arguments.Any(argument => PeelConvert(argument) is SemanticExpression.Local local && sources.Contains(local.Id)),
            SemanticExpression.Binary
            {
                Operator: "-",
                Left: var whole,
                Right: SemanticExpression.Call { DisplayName: "Truncate", Arguments: [var truncated] }
            } => PeelConvert(whole) is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                    or SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } }
                && StructuralEquality.Equal(PeelConvert(whole), PeelConvert(truncated)),
            _ => false
        };

    /// <summary>删掉满足 <paramref name="drop"/> 的语句；哪一层都没删时原样返回那一层。</summary>
    private static StructuredStatement.Block WithoutStatements(
        StructuredStatement.Block block,
        Func<StructuredStatement, bool> drop) =>
        (StructuredStatement.Block)StructuredRewrite.MapBlocks(
            block,
            inner =>
            {
                var kept = ImmutableArray.CreateBuilder<StructuredStatement>(inner.Statements.Length);
                var changed = false;
                foreach (var statement in inner.Statements)
                {
                    if (drop(statement))
                    {
                        changed = true;
                        continue;
                    }

                    kept.Add(statement);
                }

                return changed ? inner with { Statements = kept.ToImmutable() } : inner;
            });

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, ref int nextLocalId)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            if (statement is StructuredStatement.If conditional
                && TryRound(conditional, block.Statements, index) is { } rounded)
            {
                output.Add(RewriteStatement(rounded, ref nextLocalId));
                continue;
            }

            if (TryTailRound(block.Statements, index) is { } tail)
            {
                output.Add(tail);
                break;
            }

            output.Add(RewriteStatement(statement, ref nextLocalId));
        }

        return StructuredStatementFactory.Block(
            RecoverModfInIfsUsingLaterUse(
                RecoverCollapsedModfRound(DropRoundSpills(output), ref nextLocalId),
                ref nextLocalId));
    }

    private static StructuredStatement RewriteStatement(StructuredStatement statement, ref int nextLocalId)
    {
        if (statement is StructuredStatement.Semantic semantic)
        {
            return semantic with
            {
                Statement = RewriteSemantic(semantic.Statement)
            };
        }

        var localId = nextLocalId;
        var rewritten = StructuredRewrite.MapBlocks(statement, inner => RewriteBlock(inner, ref localId));
        nextLocalId = localId;
        return rewritten;
    }

    private static StructuredStatement? TryRound(
        StructuredStatement.If conditional,
        ImmutableArray<StructuredStatement> blockStatements,
        int ifIndex)
    {
        if (conditional.Else is null
            || !LooksLikeSignSplit(conditional.Condition, out var testedSource, out var thenIsNegative)
            || !IsRoundingOnly(conditional.Then)
            || !IsRoundingOnly(conditional.Else)
            || !TryRoundedSource(conditional.Then, out var thenFound)
            || !TryRoundedSource(conditional.Else, out var elseFound)
            || !SameSource(thenFound.Source, elseFound.Source)
            || !SameSource(PeelConvert(testedSource), PeelConvert(thenFound.Source))
            || thenFound.Target.Id != elseFound.Target.Id)
        {
            return null;
        }

        var negativeArm = thenIsNegative ? thenFound : elseFound;
        var positiveArm = thenIsNegative ? elseFound : thenFound;
        if (!MatchesPolarity(negativeArm, isNegative: true) || !MatchesPolarity(positiveArm, isNegative: false))
        {
            return null;
        }

        var outsideReads = new HashSet<int>();
        for (var i = ifIndex + 1; i < blockStatements.Length; i++)
        {
            foreach (var expr in StructuredExpressionWalk.All(blockStatements[i]))
            {
                if (expr is SemanticExpression.Local local)
                {
                    outsideReads.Add(local.Id);
                }
            }
        }

        if (WritesOtherLiveLocal(conditional.Then, thenFound.Target.Id, outsideReads)
            || WritesOtherLiveLocal(conditional.Else, thenFound.Target.Id, outsideReads))
        {
            return null;
        }

        var evidence = conditional.Evidence;
        var rounded = new SemanticExpression.Call(
            new MethodKey(MathType, "Round"),
            "Round",
            null,
            [thenFound.Source],
            CallDispatch.Direct,
            new TypeConstraint.Float(64, evidence),
            evidence);
        return new StructuredStatement.Semantic(
            new SemanticStatement.Assign(thenFound.Target, rounded, evidence),
            evidence);
    }

    private static bool MatchesPolarity(
        (SemanticExpression.Local Target, SemanticExpression Source, string Op, int HalfSign) arm,
        bool isNegative)
    {
        if (isNegative)
        {
            if (arm.Op is "arm64.frintm" or "frintm" or "Floor" || arm.HalfSign > 0)
            {
                return false;
            }
        }
        else
        {
            if (arm.Op is "arm64.frintp" or "frintp" or "Ceiling" || arm.HalfSign < 0)
            {
                return false;
            }
        }

        return true;
    }

    private static bool WritesOtherLiveLocal(StructuredStatement.Block arm, int targetId, HashSet<int> outsideReads)
    {
        foreach (var statement in Walk(arm))
        {
            if (statement is StructuredStatement.Semantic { Statement: var semantic })
            {
                foreach (var written in StructuredLocalWrites.MutatedVariablesOf(semantic).Locals)
                {
                    if (written != targetId && outsideReads.Contains(written))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    /// <summary>
    /// Round 是方法的最后一步时（<c>return Math.Round(x)</c>），内联进来的几个出口直接就是方法的 return：
    /// <c>if (x &gt;= 0) { if (r != 0.5) return frintm(x + 0.5); s = 1; } else { if (r != -0.5) return frintp(x - 0.5); s = -1; }
    /// t = Truncate(x); return cselect(((long)t &amp; 1) == 0, t, t + s);</c>（Dreamteck 的 DMath.Round、GameManager 的
    /// <c>return Mathf.Round(…)</c>）。两臂的早返回取整的是同一个 x、恰为 ±0.5 的那一支只给同一个 s 赋常量、末尾按 Truncate(x)
    /// 的奇偶在 t 与 t ± s 里选：从这条 if 到块尾整段就是 <c>return Math.Round(x)</c>，末句里包在选择外面的转换原样留着。
    /// float 版（<c>Mathf.Round</c>）先把 x 转成 double 再 Truncate、选之前又转回来：两次比较剥掉转换，中间的纯转换局部顺着走。
    /// 小数部分 r 随之没人读，由 <see cref="DropUnreadRoundFractions"/> 删掉。
    /// </summary>
    private static StructuredStatement? TryTailRound(ImmutableArray<StructuredStatement> statements, int index)
    {
        if (index + 3 > statements.Length
            || statements[index] is not StructuredStatement.If { Else: { } otherwise } split
            || !LooksLikeSignSplit(split.Condition, out var splitSource, out _)
            || TailArm(split.Then) is not { } first
            || TailArm(otherwise) is not { } second
            || first.Step.Id != second.Step.Id
            || !SameSource(first.Source, second.Source)
            || !SameSource(PeelConvert(splitSource), PeelConvert(first.Source))
            || statements[index + 1] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local truncated,
                    Value: SemanticExpression.Call { DisplayName: "Truncate", Arguments: [var whole] }
                }
            }
            || !SameSource(PeelReturn(whole), PeelReturn(first.Source))
            || statements[^1] is not StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } value } returned } tail)
        {
            return null;
        }

        // Truncate 的结果在选之前可能又转了几次型（double → float）：选择读的是最后那颗。
        var parityLocal = truncated.Id;
        for (var cursor = index + 2; cursor < statements.Length - 1; cursor++)
        {
            if (statements[cursor] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local converted,
                        Value: SemanticExpression.Unary { Operator: "cast" or "float_convert" or "float_extend" or "float_truncate", Operand: SemanticExpression.Local { Id: var from } }
                    }
                }
                || from != parityLocal)
            {
                return null;
            }

            parityLocal = converted.Id;
        }

        var evidence = split.Evidence;
        var round = new SemanticExpression.Call(
            new MethodKey(MathType, "Round"),
            "Round",
            null,
            [first.Source],
            CallDispatch.Direct,
            new TypeConstraint.Float(64, evidence),
            evidence);
        var replaced = false;
        var rewritten = SemanticExpressionRewrite.Expression(value, node =>
        {
            if (!replaced && IsParitySelect(node, parityLocal, first.Step.Id))
            {
                replaced = true;
                return node.Type is TypeConstraint.Float { Width: 32 }
                    ? new SemanticExpression.Unary("cast", round, node.Type, evidence)
                    : round;
            }

            return node;
        });
        return replaced ? tail with { Statement = returned with { Value = rewritten } } : null;
    }

    /// <summary>
    /// 一侧符号的臂：<c>if (r != ±0.5) return 取整(x ± 0.5); s = 常数;</c>。返回取整的源 x 与 s。
    /// </summary>
    private static (SemanticExpression Source, SemanticExpression.Local Step)? TailArm(StructuredStatement.Block arm)
    {
        var none = new Dictionary<int, SemanticExpression>();
        return arm.Statements is
            [
                StructuredStatement.If
                {
                    Else: null,
                    Condition: SemanticExpression.Binary { Operator: "!=" } test,
                    Then.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } early } }]
                },
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local step, Value: SemanticExpression.Constant } }
            ]
            && (IsHalf(test.Left) || IsHalf(test.Right))
            && (TryRoundInput(PeelReturn(early), none, out var source, out _, out _) || TryRoundCall(PeelReturn(early), none, out source, out _, out _))
                ? (source, step)
                : null;
    }

    /// <summary>返回值外面的 <c>abi.return_cast</c> 与转换。</summary>
    private static SemanticExpression PeelReturn(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } => PeelReturn(inner),
            SemanticExpression.Unary { Operator: "cast" or "float_convert" or "float_extend" or "float_truncate" } unary => PeelReturn(unary.Operand),
            _ => value
        };

    /// <summary>恰为一半时按整数部分的奇偶选：<c>cselect((… t … &amp; 1) == 0, t, t ± s)</c>。</summary>
    private static bool IsParitySelect(SemanticExpression node, int truncated, int step) =>
        node is SemanticExpression.RuntimeIntrinsic
        {
            Name: "cselect" or "ssa.select",
            Arguments: [var parity, var even, var odd]
        }
        && SemanticExpressionWalk.All(parity).Any(part => part is SemanticExpression.Binary { Operator: "&" } mask
            && (SemanticConstants.TryInt64(mask.Right, out var bit) && bit == 1 || SemanticConstants.TryInt64(mask.Left, out bit) && bit == 1))
        && PeelReturn(even) is SemanticExpression.Local { Id: var kept } && kept == truncated
        && PeelReturn(odd) is SemanticExpression.Binary { Operator: "+" or "+f" or "-" or "-f" } adjusted
        && new[] { PeelReturn(adjusted.Left), PeelReturn(adjusted.Right) } is var operands
        && operands.Any(operand => operand is SemanticExpression.Local { Id: var moved } && moved == truncated)
        && operands.Any(operand => operand is SemanticExpression.Local { Id: var stepped } && stepped == step);

    /// <summary>
    /// 臂里只有取整本身：局部赋值（frint / Truncate 之类的纯算术）和嵌套的同类 if。尾巴复制把后续的调用、await、
    /// continue 抄进了臂时不收——整颗 if 换成一句 Round 会把那些一起扔掉。
    /// </summary>
    private static bool IsRoundingOnly(StructuredStatement.Block block) =>
        block.Statements.All(statement => statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } assign } =>
                !StructuredLocalWrites.TouchesMemory(assign)
                && !SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await
                    or SemanticExpression.Dereference or SemanticExpression.AddressOf
                    or SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "&" or "ref" or "address_of" or "addressof" }
                    || node is SemanticExpression.Call call && call.DisplayName is not ("Truncate" or "Floor" or "Ceiling" or "Round" or "frintp" or "frintm" or "frintn")),
            StructuredStatement.If nested => IsRoundingOnly(nested.Then) && (nested.Else is null || IsRoundingOnly(nested.Else)),
            StructuredStatement.Block nested => IsRoundingOnly(nested),
            _ => StructuredContinuation.IsInvisible(statement)
        });

    private static SemanticStatement RewriteSemantic(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with { Value = RewriteExpression(assign.Value) },
            SemanticStatement.Expression expression =>
                expression with { Value = RewriteExpression(expression.Value) },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = RewriteExpression(value) },
            SemanticStatement.Throw thrown => thrown with { Value = RewriteExpression(thrown.Value) },
            SemanticStatement.ConditionalBranch branch =>
                branch with { Condition = RewriteExpression(branch.Condition) },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = [.. store.Arguments.Select(RewriteExpression)]
            },
            _ => statement
        };

    private static SemanticExpression RewriteExpression(SemanticExpression expression)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [_, var whenTrue, var whenFalse]
            }
            && FloatToIntSentinel.IsSelect(expression, out var unwrapped))
        {
            // fcvtzs 到 X 寄存器时哨兵是 long.MinValue，转换必须是 (long)，不是 (int)。
            var width = IsLongMin(whenTrue) || IsLongMin(whenFalse) || ConversionWidth(whenFalse) == 64
                ? 64
                : 32;
            return new SemanticExpression.Unary(
                "float_convert",
                RewriteExpression(unwrapped),
                new TypeConstraint.Integer(width, Signedness.Signed, expression.Evidence),
                expression.Evidence);
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteExpression(receiver)
                    : null,
                Arguments = [.. call.Arguments.Select(RewriteExpression)]
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteExpression(binary.Left),
                Right = RewriteExpression(binary.Right)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = RewriteExpression(unary.Operand) },
            SemanticExpression.NewObject created =>
                created with { Arguments = [.. created.Arguments.Select(RewriteExpression)] },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = [.. intrinsic.Arguments.Select(RewriteExpression)]
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? RewriteExpression(receiver)
                    : null
            },
            _ => expression
        };
    }

    /// <summary>
    /// banker's rounding 会先 <c>modf(x, &amp;iptr)</c> 或把 double 打到栈槽
    /// （<c>call.unknown(sp+K, x)</c>）。2020–6000 的 mscorlib 都这样。
    /// 折成 <c>Math.Round</c> 之后那次写和被破坏的寄存器都没人用了。
    /// <c>Round</c> 常嵌在 <c>(acc + (float)Round(x))</c> 里，不能只认独立赋值。
    /// </summary>
    private static List<StructuredStatement> DropRoundSpills(List<StructuredStatement> statements)
    {
        var sources = new HashSet<int>();
        foreach (var statement in statements.OfType<StructuredStatement.Semantic>())
        {
            CollectRoundSources(statement.Statement, sources);
        }

        if (sources.Count == 0)
        {
            return statements;
        }

        var readLocals = new HashSet<int>();
        foreach (var s in statements)
        {
            foreach (var expr in StructuredExpressionWalk.All(s))
            {
                if (expr is SemanticExpression.Local local && !StructuredLocalWrites.Writes(s, local.Id))
                {
                    readLocals.Add(local.Id);
                }
            }
        }

        var result = new List<StructuredStatement>(statements.Count);
        var prevDroppedSpill = false;
        foreach (var statement in statements)
        {
            if (statement is StructuredStatement.Semantic { Statement: var semantic }
                && IsRoundSpill(semantic, sources, prevDroppedSpill, readLocals))
            {
                prevDroppedSpill = semantic is SemanticStatement.Expression;
                continue;
            }

            prevDroppedSpill = false;
            result.Add(statement);
        }

        return result;
    }

    private static void CollectRoundSources(SemanticStatement statement, ISet<int> sources)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Call
                {
                    DisplayName: "Round",
                    Arguments: [SemanticExpression.Local local]
                })
            {
                sources.Add(local.Id);
            }
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: SemanticExpression.Call { DisplayName: "Round" }
            })
        {
            sources.Add(target.Id);
        }
    }

    private static bool IsRoundSpill(
        SemanticStatement statement,
        IReadOnlySet<int> sources,
        bool afterDroppedSpill,
        IReadOnlySet<int> readLocals)
    {
        if (afterDroppedSpill
            && statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local clobberTarget,
                Value: SemanticExpression.Unknown { Reason: var reason }
            }
            && reason.StartsWith("调用破坏了 caller-saved", StringComparison.Ordinal)
            && !readLocals.Contains(clobberTarget.Id))
        {
            return true;
        }

        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var arguments }
            })
        {
            return false;
        }

        if (IsModfName(name)
            && arguments.Any(argument => argument is SemanticExpression.Local local
                && sources.Contains(local.Id)))
        {
            return true;
        }

        return name is "call.unknown"
            && arguments is [var address, SemanticExpression.Local spilled]
            && IsStackAddress(address)
            && sources.Contains(spilled.Id);
    }

    private static bool IsModfName(string name)
    {
        var leaf = name.StartsWith("call.", StringComparison.Ordinal)
            ? name["call.".Length..]
            : name;
        return leaf is "modf" or "modff";
    }

    /// <summary>
    /// 共享的 banker-round 尾被收成 <c>if (x&gt;=0) goto L else L</c> 之后，
    /// 结构化里只剩 <c>modf(tmp, x)</c>，真正的 <c>Round</c> 结果局部还是 Default。
    /// 2020–6000 的 <c>Mathf.RoundToInt</c> 都是这次 <c>modf</c> 加后面的 frint 树；
    /// 树丢了就把 <c>modf</c> 收成对那个未赋值浮点局部的 <c>Round(x)</c>。
    /// </summary>
    private static List<StructuredStatement> RecoverCollapsedModfRound(
        List<StructuredStatement> statements,
        ref int nextLocalId)
    {
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            var statement = statements[index];
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: var name,
                            Arguments: var arguments,
                            Evidence: var evidence
                        }
                    }
                }
                && IsModfName(name)
                && TryModfValue(arguments, out var value)
                && TryBindFloatHole(statements, index, ref nextLocalId, out var target))
            {
                output.Add(new StructuredStatement.Semantic(
                    new SemanticStatement.Assign(
                        target,
                        new SemanticExpression.Call(
                            new MethodKey(MathType, "Round"),
                            "Round",
                            null,
                            [PeelConvert(value)],
                            CallDispatch.Direct,
                            target.Type,
                            evidence),
                        evidence),
                    evidence));
                continue;
            }

            output.Add(statement);
        }

        return output;
    }

    private static bool TryModfValue(
        ImmutableArray<SemanticExpression> arguments,
        out SemanticExpression value)
    {
        value = null!;
        var skippedDestination = false;
        foreach (var argument in arguments)
        {
            if (!skippedDestination && IsModfDestination(argument))
            {
                skippedDestination = true;
                continue;
            }

            if (argument is SemanticExpression.RuntimeIntrinsic
                {
                    Name: var name
                }
                && (name.StartsWith("runtime.methodinfo", StringComparison.Ordinal)
                    || name.StartsWith("metadata.method", StringComparison.Ordinal)))
            {
                continue;
            }

            value = argument;
            return true;
        }

        return false;
    }

    private static bool IsModfDestination(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized"
        }
        || expression is SemanticExpression.Local
        || expression is SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub" };

    private static SemanticExpression PeelConvert(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "float_convert" } convert
            ? convert.Operand
            : expression;

    private static bool IsCompilerTemp(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized"
        };

    private static bool TryUnassignedFloatUse(
        List<StructuredStatement> statements,
        int after,
        out SemanticExpression.Local target)
    {
        target = null!;
        var assigned = new HashSet<int>();
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: var value
                    }
                }
                || IsCompilerTemp(value))
            {
                continue;
            }

            if (index < after)
            {
                assigned.Add(local.Id);
            }
        }

        for (var index = after + 1; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.Semantic { Statement: var semantic })
            {
                continue;
            }

            if (semantic is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local written,
                    Value: var assignedValue
                }
                && !IsCompilerTemp(assignedValue))
            {
                assigned.Add(written.Id);
            }

            foreach (var expression in SemanticExpressionWalk.All(semantic))
            {
                if (expression is SemanticExpression.Local local
                    && local.Type is TypeConstraint.Float
                    && !assigned.Contains(local.Id))
                {
                    target = local;
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 丢失的 frint 结果要么还是未赋值浮点局部，要么发射成
    /// <c>Format(..., default(float))</c> 这种 Default 洞。后者要先抬一个局部再绑。
    /// 2020–6000 的 <c>Mathf.RoundToInt</c> 都是这次 <c>modf</c> 加后面的结果使用点。
    /// </summary>
    private static bool TryBindFloatHole(
        List<StructuredStatement> statements,
        int after,
        ref int nextLocalId,
        out SemanticExpression.Local target) =>
        TryUnassignedFloatUse(statements, after, out target)
        || TryReplaceDefaultFloatUse(statements, after, ref nextLocalId, out target);

    private static bool TryReplaceDefaultFloatUse(
        List<StructuredStatement> statements,
        int after,
        ref int nextLocalId,
        out SemanticExpression.Local target)
    {
        target = null!;
        for (var index = after + 1; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: var semantic
                } wrapper
                || !TryFirstDefaultFloatHole(semantic, out var holeType, out var evidence))
            {
                continue;
            }

            var type = holeType is TypeConstraint.Float
                ? holeType
                : new TypeConstraint.Float(64, evidence);
            target = new SemanticExpression.Local(nextLocalId++, null, type, evidence);
            if (!TryReplaceDefaultFloatInStatement(semantic, target, out var rewritten))
            {
                continue;
            }

            statements[index] = wrapper with { Statement = rewritten };
            return true;
        }

        return false;
    }

    private static bool TryFirstDefaultFloatHole(
        SemanticStatement statement,
        out TypeConstraint type,
        out EvidenceSet evidence)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is not SemanticExpression.Call call)
            {
                continue;
            }

            foreach (var argument in call.Arguments)
            {
                if (IsDefaultFloatHole(argument))
                {
                    type = argument.Type;
                    evidence = argument.Evidence;
                    return true;
                }
            }
        }

        type = null!;
        evidence = null!;
        return false;
    }

    private static bool IsDefaultFloatHole(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized",
            Type: TypeConstraint.Float
        };

    private static bool TryReplaceDefaultFloatInStatement(
        SemanticStatement statement,
        SemanticExpression.Local target,
        out SemanticStatement rewritten)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign
                when TryReplaceDefaultFloat(assign.Value, target, out var value):
                rewritten = assign with { Value = value };
                return true;
            case SemanticStatement.Expression expression
                when TryReplaceDefaultFloat(expression.Value, target, out var value):
                rewritten = expression with { Value = value };
                return true;
            case SemanticStatement.Return { Value: { } value } returned
                when TryReplaceDefaultFloat(value, target, out var next):
                rewritten = returned with { Value = next };
                return true;
            default:
                rewritten = statement;
                return false;
        }
    }

    private static bool TryReplaceDefaultFloat(
        SemanticExpression expression,
        SemanticExpression.Local target,
        out SemanticExpression rewritten)
    {
        rewritten = expression;
        if (expression is not SemanticExpression.Call call)
        {
            return false;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            var argument = call.Arguments[index];
            if (IsDefaultFloatHole(argument))
            {
                builder ??= call.Arguments.ToBuilder();
                builder[index] = target;
                rewritten = call with { Arguments = builder.ToImmutable() };
                return true;
            }

            if (TryReplaceDefaultFloat(argument, target, out var inner))
            {
                builder ??= call.Arguments.ToBuilder();
                builder[index] = inner;
                rewritten = call with { Arguments = builder.ToImmutable() };
                return true;
            }
        }

        return false;
    }

    private static bool ContainsModf(StructuredStatement.If conditional) =>
        HasModf(conditional.Then)
        || conditional.Else is { } otherwise && HasModf(otherwise);

    private static bool HasModf(StructuredStatement.Block block)
    {
        foreach (var statement in Walk(block))
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: var name }
                    }
                }
                && IsModfName(name))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>if (…) { modf(x); 格式串 } Format(…, 未赋值浮点)</c>：
    /// Round 结果在 if 之后才用，两臂里的 <c>modf</c> 要一起收。
    /// </summary>
    private static List<StructuredStatement> RecoverModfInIfsUsingLaterUse(
        List<StructuredStatement> statements,
        ref int nextLocalId)
    {
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            var statement = statements[index];
            if (statement is StructuredStatement.If conditional
                && ContainsModf(conditional)
                && TryBindFloatHole(statements, index, ref nextLocalId, out var target))
            {
                output.Add(conditional with
                {
                    Then = ReplaceModfWithRound(conditional.Then, target),
                    Else = conditional.Else is { } otherwise
                        ? ReplaceModfWithRound(otherwise, target)
                        : null
                });
                continue;
            }

            output.Add(statement);
        }

        return output;
    }

    private static StructuredStatement.Block ReplaceModfWithRound(
        StructuredStatement.Block block,
        SemanticExpression.Local target) =>
        (StructuredStatement.Block)StructuredRewrite.MapBlocks(
            block,
            inner =>
            {
                var statements = new List<StructuredStatement>(inner.Statements.Length);
                var changed = false;
                foreach (var statement in inner.Statements)
                {
                    if (statement is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Expression
                            {
                                Value: SemanticExpression.RuntimeIntrinsic
                                {
                                    Name: var name,
                                    Arguments: var arguments,
                                    Evidence: var evidence
                                }
                            }
                        }
                        && IsModfName(name)
                        && TryModfValue(arguments, out var value))
                    {
                        statements.Add(new StructuredStatement.Semantic(
                            new SemanticStatement.Assign(
                                target,
                                new SemanticExpression.Call(
                                    new MethodKey(MathType, "Round"),
                                    "Round",
                                    null,
                                    [PeelConvert(value)],
                                    CallDispatch.Direct,
                                    target.Type,
                                    evidence),
                                evidence),
                            evidence));
                        changed = true;
                        continue;
                    }

                    statements.Add(statement);
                }

                return changed ? StructuredStatementFactory.Block(statements) : inner;
            });

    private static bool IsStackAddress(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "+" or "-" or "add" } binary
        && (binary.Left is SemanticExpression.Local || binary.Right is SemanticExpression.Local)
        && (binary.Left is SemanticExpression.Constant || binary.Right is SemanticExpression.Constant);

    private static bool LooksLikeSignSplit(SemanticExpression condition, out SemanticExpression tested, out bool thenIsNegative)
    {
        tested = null!;
        thenIsNegative = false;
        if (condition is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } binary)
        {
            return false;
        }

        if (IsZero(binary.Right))
        {
            tested = binary.Left;
            thenIsNegative = binary.Operator is "<" or "<=";
            return true;
        }

        if (IsZero(binary.Left))
        {
            tested = binary.Right;
            thenIsNegative = binary.Operator is ">" or ">=";
            return true;
        }

        return false;
    }

    private static bool TryRoundedSource(
        StructuredStatement.Block block,
        out (SemanticExpression.Local Target, SemanticExpression Source, string Op, int HalfSign) found)
    {
        found = default;
        var definitions = new Dictionary<int, SemanticExpression>();
        foreach (var statement in Walk(block))
        {
            if (statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var value
                    }
                })
            {
                continue;
            }

            if (TryRoundInput(value, definitions, out var source, out var op, out var halfSign)
                || TryRoundCall(value, definitions, out source, out op, out halfSign))
            {
                found = (target, source, op, halfSign);
                return true;
            }

            definitions[target.Id] = value;
        }

        return false;
    }

    private static bool TryRoundInput(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression source,
        out string op,
        out int halfSign)
    {
        source = value;
        op = string.Empty;
        halfSign = 0;
        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: ("arm64.frintp" or "arm64.frintm" or "arm64.frintn" or "arm64.frinta") and var intrinsicName,
                Arguments: [var rounded]
            })
        {
            op = intrinsicName;
            source = StripThrough(rounded, definitions, out halfSign);
            return true;
        }

        return false;
    }

    private static bool TryRoundCall(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression source,
        out string op,
        out int halfSign)
    {
        source = value;
        op = string.Empty;
        halfSign = 0;
        if (value is SemanticExpression.Call
            {
                DisplayName: ("Ceiling" or "Floor" or "Round" or "frintp" or "frintm" or "frintn") and var methodName,
                Arguments: [var rounded]
            })
        {
            op = methodName;
            source = StripThrough(rounded, definitions, out halfSign);
            return true;
        }

        return false;
    }

    /// <summary>
    /// 先把 <c>±0.5</c> 剥掉；剥不动而实参是颗局部时，看它**用到这里为止**的定义再剥一次。
    /// 只看一层、只在第一次剥不动时兜底——不会把已经剥好的表达式改坏。
    /// </summary>
    private static SemanticExpression StripThrough(
        SemanticExpression rounded,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int halfSign)
    {
        var stripped = StripHalfAdjustment(rounded, out halfSign);
        if (!ReferenceEquals(stripped, rounded))
        {
            return stripped;
        }

        if (rounded is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var definition)
            && !ReferenceEquals(StripHalfAdjustment(definition, out var defSign), definition))
        {
            halfSign = defSign;
            return StripHalfAdjustment(definition, out _);
        }

        return rounded;
    }

    private static SemanticExpression StripHalfAdjustment(SemanticExpression expression, out int halfSign)
    {
        halfSign = 0;
        if (expression is SemanticExpression.Binary { Operator: "+" or "+f" or "-" or "-f" } binary
            && TryHalfSign(binary.Right, out var rightSign))
        {
            halfSign = binary.Operator is "-" or "-f" ? -rightSign : rightSign;
            return binary.Left;
        }

        if (expression is SemanticExpression.Binary { Operator: "+" or "+f" } swapped
            && TryHalfSign(swapped.Left, out var leftSign))
        {
            halfSign = leftSign;
            return swapped.Right;
        }

        return expression;
    }

    private static bool TryHalfSign(SemanticExpression expression, out int sign)
    {
        sign = 0;
        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        switch (raw)
        {
            case float number when number == 0.5f:
                sign = 1;
                return true;
            case float number when number == -0.5f:
                sign = -1;
                return true;
            case double number when number == 0.5:
                sign = 1;
                return true;
            case double number when number == -0.5:
                sign = -1;
                return true;
            case uint bits when bits == 0x3F000000:
                sign = 1;
                return true;
            case uint bits when bits == 0xBF000000:
                sign = -1;
                return true;
            case int bits when unchecked((uint)bits) == 0x3F000000:
                sign = 1;
                return true;
            case int bits when unchecked((uint)bits) == 0xBF000000:
                sign = -1;
                return true;
            case ulong bits when bits == 0x3FE0000000000000UL:
                sign = 1;
                return true;
            case ulong bits when bits == 0xBFE0000000000000UL:
                sign = -1;
                return true;
            case long bits when unchecked((ulong)bits) == 0x3FE0000000000000UL:
                sign = 1;
                return true;
            case long bits when unchecked((ulong)bits) == 0xBFE0000000000000UL:
                sign = -1;
                return true;
            default:
                return false;
        }
    }

    private static bool IsLongMin(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        return raw switch
        {
            long value => value == long.MinValue,
            ulong value => value == 0x8000000000000000UL,
            _ => false
        };
    }

    private static int ConversionWidth(SemanticExpression expression) =>
        expression is SemanticExpression.Unary
        {
            Operator: "float_convert" or "int_convert" or "uint_convert" or "cast",
            Type: TypeConstraint.Integer { Width: >= 64 }
        }
            ? 64
            : 32;

    private static bool IsHalf(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } raw }
        && raw switch
        {
            float number => Math.Abs(number) == 0.5f,
            double number => Math.Abs(number) == 0.5,
            uint bits => bits is 0x3F000000 or 0xBF000000,
            int bits => unchecked((uint)bits) is 0x3F000000 or 0xBF000000,
            ulong bits => bits is 0x3FE0000000000000UL or 0xBFE0000000000000UL,
            long bits => unchecked((ulong)bits) is 0x3FE0000000000000UL or 0xBFE0000000000000UL,
            _ => false
        };

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } raw }
        && raw switch
        {
            float number => number == 0,
            double number => number == 0,
            int number => number == 0,
            long number => number == 0,
            uint number => number == 0,
            ulong number => number == 0,
            _ => false
        };

    private static bool SameSource(SemanticExpression left, SemanticExpression right) =>
        FloatToIntSentinel.SameValue(left, right);

    private static IEnumerable<StructuredStatement> Walk(StructuredStatement.Block block)
    {
        foreach (var statement in block.Statements)
        {
            yield return statement;
            if (statement is StructuredStatement.Block nestedBlock)
            {
                foreach (var child in Walk(nestedBlock))
                {
                    yield return child;
                }
            }
            else if (statement is StructuredStatement.If nested)
            {
                foreach (var child in Walk(nested.Then))
                {
                    yield return child;
                }

                if (nested.Else is { } otherwise)
                {
                    foreach (var child in Walk(otherwise))
                    {
                        yield return child;
                    }
                }
            }
        }
    }
}
