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
        return DropUnreadRoundFractions(RewriteBlock(body));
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
            if (expression is SemanticExpression.Call { DisplayName: "Round", Arguments: [var argument] }
                && PeelConvert(argument) is SemanticExpression.Local local)
            {
                sources.Add(local.Id);
            }

            truncates |= expression is SemanticExpression.Call { DisplayName: "Truncate" };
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
        Func<StructuredStatement, bool> drop)
    {
        var kept = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        var changed = false;
        foreach (var statement in block.Statements)
        {
            if (drop(statement))
            {
                changed = true;
                continue;
            }

            var next = WithoutStatements(statement, drop);
            changed |= !ReferenceEquals(next, statement);
            kept.Add(next);
        }

        return changed ? block with { Statements = kept.ToImmutable() } : block;
    }

    private static StructuredStatement WithoutStatements(
        StructuredStatement statement,
        Func<StructuredStatement, bool> drop)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return WithoutStatements(nested, drop);
            case StructuredStatement.If conditional:
                var then = WithoutStatements(conditional.Then, drop);
                var otherwise = conditional.Else is { } elseBlock ? WithoutStatements(elseBlock, drop) : null;
                return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? conditional
                    : conditional with { Then = then, Else = otherwise };
            case StructuredStatement.While loop:
                var whileBody = WithoutStatements(loop.Body, drop);
                return ReferenceEquals(whileBody, loop.Body) ? loop : loop with { Body = whileBody };
            case StructuredStatement.DoWhile loop:
                var doBody = WithoutStatements(loop.Body, drop);
                return ReferenceEquals(doBody, loop.Body) ? loop : loop with { Body = doBody };
            case StructuredStatement.For loop:
                var forBody = WithoutStatements(loop.Body, drop);
                return ReferenceEquals(forBody, loop.Body) ? loop : loop with { Body = forBody };
            case StructuredStatement.Switch selection:
                var cases = selection.Cases.Select(item => item with { Body = WithoutStatements(item.Body, drop) }).ToImmutableArray();
                var fallback = WithoutStatements(selection.Default, drop);
                return cases.Select(item => item.Body).SequenceEqual(selection.Cases.Select(item => item.Body), ReferenceEqualityComparer.Instance)
                    && ReferenceEquals(fallback, selection.Default)
                    ? selection
                    : selection with { Cases = cases, Default = fallback };
            case StructuredStatement.Try guarded:
                var body = WithoutStatements(guarded.Body, drop);
                var handler = WithoutStatements(guarded.Handler, drop);
                return ReferenceEquals(body, guarded.Body) && ReferenceEquals(handler, guarded.Handler)
                    ? guarded
                    : guarded with { Body = body, Handler = handler };
            default:
                return statement;
        }
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block)
    {
        var output = new List<StructuredStatement>(block.Statements.Length);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            if (statement is StructuredStatement.If conditional
                && TryRound(conditional) is { } rounded)
            {
                output.Add(RewriteStatement(rounded));
                continue;
            }

            if (TryTailRound(block.Statements, index) is { } tail)
            {
                output.Add(tail);
                break;
            }

            output.Add(RewriteStatement(statement));
        }

        return StructuredStatementFactory.Block(
            RecoverModfInIfsUsingLaterUse(
                RecoverCollapsedModfRound(DropRoundSpills(output))));
    }

    private static StructuredStatement RewriteStatement(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested),
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = RewriteSemantic(semantic.Statement)
            },
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then),
                Else = conditional.Else is { } otherwise ? RewriteBlock(otherwise) : null
            },
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = RewriteBlock(item.Body) })],
                Default = RewriteBlock(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body),
                Handler = RewriteBlock(guarded.Handler)
            },
            _ => statement
        };

    private static StructuredStatement? TryRound(StructuredStatement.If conditional)
    {
        if (conditional.Else is null
            || !LooksLikeSignSplit(conditional.Condition)
            || !IsRoundingOnly(conditional.Then)
            || !IsRoundingOnly(conditional.Else)
            || !TryRoundedSource(conditional.Then, out var negative)
            || !TryRoundedSource(conditional.Else, out var positive)
            || !SameSource(negative.Source, positive.Source)
            || negative.Target.Id != positive.Target.Id)
        {
            return null;
        }

        var evidence = conditional.Evidence;
        var rounded = new SemanticExpression.Call(
            new MethodKey(MathType, "Round"),
            "Round",
            null,
            [negative.Source],
            CallDispatch.Direct,
            new TypeConstraint.Float(64, evidence),
            evidence);
        return new StructuredStatement.Semantic(
            new SemanticStatement.Assign(negative.Target, rounded, evidence),
            evidence);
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
            || !LooksLikeSignSplit(split.Condition)
            || TailArm(split.Then) is not { } first
            || TailArm(otherwise) is not { } second
            || first.Step.Id != second.Step.Id
            || !SameSource(first.Source, second.Source)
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
            && (TryRoundInput(PeelReturn(early), none, out var source) || TryRoundCall(PeelReturn(early), none, out source))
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
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } } =>
                SemanticExpressionWalk.All(value).All(node => node is not (SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await)
                    && !(node is SemanticExpression.Call call && call.DisplayName is not ("Truncate" or "Floor" or "Ceiling" or "Round" or "frintp" or "frintm" or "frintn"))),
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

        return statements.Where(statement =>
            statement is not StructuredStatement.Semantic { Statement: var semantic }
            || !IsRoundSpill(semantic, sources)).ToList();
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
        IReadOnlySet<int> sources)
    {
        if (statement is SemanticStatement.Assign
            {
                Value: SemanticExpression.Unknown { Reason: var reason }
            }
            && reason.StartsWith("调用破坏了 caller-saved", StringComparison.Ordinal))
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
        List<StructuredStatement> statements)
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
                && TryBindFloatHole(statements, index, out var target))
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
        out SemanticExpression.Local target) =>
        TryUnassignedFloatUse(statements, after, out target)
        || TryReplaceDefaultFloatUse(statements, after, out target);

    private static bool TryReplaceDefaultFloatUse(
        List<StructuredStatement> statements,
        int after,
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
            target = new SemanticExpression.Local(NextLocalId(statements), null, type, evidence);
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

    private static int NextLocalId(IEnumerable<StructuredStatement> statements) =>
        StructuredLocalNumbering.NextOuterId(
            statements.SelectMany(LocalsIn).Select(local => local.Id));

    private static IEnumerable<SemanticExpression.Local> LocalsIn(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: var semantic }:
                foreach (var expression in SemanticExpressionWalk.All(semantic))
                {
                    if (expression is SemanticExpression.Local local)
                    {
                        yield return local;
                    }
                }

                break;
            case StructuredStatement.If conditional:
                foreach (var expression in SemanticExpressionWalk.All(conditional.Condition))
                {
                    if (expression is SemanticExpression.Local local)
                    {
                        yield return local;
                    }
                }

                foreach (var nested in conditional.Then.Statements.SelectMany(LocalsIn))
                {
                    yield return nested;
                }

                if (conditional.Else is { } otherwise)
                {
                    foreach (var nested in otherwise.Statements.SelectMany(LocalsIn))
                    {
                        yield return nested;
                    }
                }

                break;
            case StructuredStatement.Block block:
                foreach (var nested in block.Statements.SelectMany(LocalsIn))
                {
                    yield return nested;
                }

                break;
        }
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
        List<StructuredStatement> statements)
    {
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            var statement = statements[index];
            if (statement is StructuredStatement.If conditional
                && ContainsModf(conditional)
                && TryBindFloatHole(statements, index, out var target))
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
        SemanticExpression.Local target)
    {
        var statements = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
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
                continue;
            }

            if (statement is StructuredStatement.If nested)
            {
                statements.Add(nested with
                {
                    Then = ReplaceModfWithRound(nested.Then, target),
                    Else = nested.Else is { } otherwise
                        ? ReplaceModfWithRound(otherwise, target)
                        : null
                });
                continue;
            }

            statements.Add(statement);
        }

        return StructuredStatementFactory.Block(statements);
    }

    private static bool IsStackAddress(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "+" or "-" or "add" } binary
        && (binary.Left is SemanticExpression.Local || binary.Right is SemanticExpression.Local)
        && (binary.Left is SemanticExpression.Constant || binary.Right is SemanticExpression.Constant);

    private static bool LooksLikeSignSplit(SemanticExpression condition) =>
        condition is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } binary
        && (IsZero(binary.Left) || IsZero(binary.Right));

    private static bool TryRoundedSource(
        StructuredStatement.Block block,
        out (SemanticExpression.Local Target, SemanticExpression Source) found)
    {
        found = default;
        // `frintp(v)` 里的 `v` 常常是一颗**单独的局部**：`v = x - 0.5` 被降层分成两条语句
        // （实测 `SeaWaterPlane::ComputeSettingsHash`：`v0#448 = v8#377 + (-0.5)` 与
        // `v9#450 = frintp(v0#448)`），`StripHalfAdjustment` 看不见 ±0.5，源就落成那颗
        // 局部——它随后跟分支一起消失，发射层只能印 `Round(Default())`。
        // 顺序遍历时把赋值记下来，取用点之前的那一版。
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

            if (TryRoundInput(value, definitions, out var source)
                || TryRoundCall(value, definitions, out source))
            {
                found = (target, source);
                return true;
            }

            definitions[target.Id] = value;
        }

        return false;
    }

    private static bool TryRoundInput(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression source)
    {
        source = value;
        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.frintp" or "arm64.frintm" or "arm64.frintn" or "arm64.frinta",
                Arguments: [var rounded]
            })
        {
            source = StripThrough(rounded, definitions);
            return true;
        }

        return false;
    }

    private static bool TryRoundCall(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression source)
    {
        source = value;
        if (value is SemanticExpression.Call
            {
                DisplayName: "Ceiling" or "Floor" or "Round" or "frintp" or "frintm" or "frintn",
                Arguments: [var rounded]
            })
        {
            source = StripThrough(rounded, definitions);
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
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var stripped = StripHalfAdjustment(rounded);
        if (!ReferenceEquals(stripped, rounded))
        {
            return stripped;
        }

        if (rounded is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var definition)
            && !ReferenceEquals(StripHalfAdjustment(definition), definition))
        {
            return StripHalfAdjustment(definition);
        }

        return rounded;
    }

    private static SemanticExpression StripHalfAdjustment(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Binary { Operator: "+" or "+f" or "-" or "-f" } binary
            && IsHalf(binary.Right))
        {
            return binary.Left;
        }

        if (expression is SemanticExpression.Binary { Operator: "+" or "+f" or "-" or "-f" } swapped
            && IsHalf(swapped.Left))
        {
            return swapped.Right;
        }

        return expression;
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
            if (statement is StructuredStatement.If nested)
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
