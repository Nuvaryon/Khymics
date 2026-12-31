using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 局部 v 在循环里是不是「每圈现写现用」：循环开始前留下的值（方法头的清零），循环里读不到与「每圈开头重新清零」不同的东西。
///
/// il2cpp 在方法头给值类型局部清零一次，循环里再逐字段写（TrackSection.FillZoneWithSegments：
/// <c>Vector3 v = default; do { v.x = …; v.y = …; v.z = …; Use(v); } while (…);</c>，源码是循环里的 <c>new Vector3(…)</c>）。
/// 清零挪到每圈开头，读到的值不变，当且仅当每圈里每次读 v 的字段 f 时：f 本圈已经整句写过，或者 f 在整个循环里从没被写过
/// （每圈都还是那个零）；整颗读 v（传值、拷贝、getter）时，循环里写过的字段本圈都已写过。整句写整颗 v（右边不读 v、out v）之后本圈不再受限。
///
/// 按语句顺序走循环体；嵌套的 if / 循环 / switch / try 里的读按进去之前已写的字段判，里面的写不带出来（保守）。
/// 循环头（条件、for 的初值 / 步进、foreach 的集合）提到 v、标签 / goto、以 v 为接收者的方法调用、ref / 取址、内建实参里直接是 v、
/// lambda 里提到 v，都不算。v 在循环之外还有没有别的提及由调用方判。只看语句与表达式结构，与类型名、Unity 版本无关。
/// </summary>
internal static class StructuredIterationFreshness
{
    public static bool FreshEachIteration(StructuredStatement loop, int id)
    {
        if (Body(loop) is not { } body
            || Count(loop, id) != Count(body, id))
        {
            return false;
        }

        var written = Written(body, id);
        return new Scanner(id, written).Sequence(body, new HashSet<string>(StringComparer.Ordinal)) != Outcome.Fail;
    }

    private static StructuredStatement.Block? Body(StructuredStatement loop) =>
        loop switch
        {
            StructuredStatement.While item => item.Body,
            StructuredStatement.DoWhile item => item.Body,
            StructuredStatement.For item => item.Body,
            StructuredStatement.ForEach item => item.Body,
            _ => null
        };

    private static int Count(StructuredStatement statement, int id) =>
        StructuredExpressionWalk.All(statement).Count(expression => expression is SemanticExpression.Local local && local.Id == id);

    /// <summary>循环里被写到（整句或部分）的字段；有整颗写或看不清的用法时为 null（每个字段都可能被写）。</summary>
    private static HashSet<string>? Written(StructuredStatement statement, int id)
    {
        var written = new HashSet<string>(StringComparer.Ordinal);
        foreach (var semantic in Semantics(statement))
        {
            var effects = Effects.Of(semantic, id);
            if (effects.Opaque || effects.WholeWrite)
            {
                return null;
            }

            if (effects.FieldWrite is { } field)
            {
                written.Add(field);
            }

            if (effects.PartialWrite is { } partial)
            {
                written.Add(partial);
            }
        }

        return written;
    }

    /// <summary>树里所有的语义语句（含 for 的初值 / 步进、try 的 catch / finally）。</summary>
    private static IEnumerable<SemanticStatement> Semantics(StructuredStatement statement) =>
        StructuredExpressionWalk.Semantics(statement);

    private enum Outcome
    {
        /// <summary>走完了，没出问题，接着往下走。</summary>
        Open,

        /// <summary>整颗 v 被写了：本圈之后的读都是本圈的值。</summary>
        Killed,

        /// <summary>可能读到循环开始前（或上一圈）留下的值。</summary>
        Fail
    }

    private sealed class Scanner(int id, HashSet<string>? written)
    {
        /// <summary>按语句顺序走一个块；<paramref name="done"/> 是本圈到这里已整句写过的字段（会被改）。</summary>
        public Outcome Sequence(StructuredStatement.Block block, HashSet<string> done)
        {
            foreach (var statement in block.Statements)
            {
                var outcome = Statement(statement, done);
                if (outcome != Outcome.Open)
                {
                    return outcome;
                }
            }

            return Outcome.Open;
        }

        private Outcome Statement(StructuredStatement statement, HashSet<string> done)
        {
            if (StructuredLabels.ContainsJumpOrLabel(statement))
            {
                return Outcome.Fail;
            }

            if (Count(statement, id) == 0)
            {
                return Outcome.Open;
            }

            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    var effects = Effects.Of(semantic.Statement, id);
                    if (effects.Opaque || !Readable(effects, done))
                    {
                        return Outcome.Fail;
                    }

                    if (effects.WholeWrite)
                    {
                        return Outcome.Killed;
                    }

                    if (effects.FieldWrite is { } field)
                    {
                        done.Add(field);
                    }

                    return Outcome.Open;
                case StructuredStatement.Block inner:
                    return Sequence(inner, done);
                default:
                    return Nested(statement, done) ? Outcome.Open : Outcome.Fail;
            }
        }

        /// <summary>嵌套语句：头上的表达式与每个子块里的读都按进去之前已写的字段判，子块里的写不带出来。</summary>
        private bool Nested(StructuredStatement statement, HashSet<string> done)
        {
            var (headers, blocks) = Parts(statement);
            if (headers is null)
            {
                return false;
            }

            foreach (var header in headers)
            {
                var effects = new Effects();
                effects.Visit(header, id);
                if (effects.Opaque || effects.WholeWrite || !Readable(effects, done))
                {
                    return false;
                }
            }

            return blocks.All(block => Sequence(block, new HashSet<string>(done, StringComparer.Ordinal)) != Outcome.Fail);
        }

        private bool Readable(Effects effects, HashSet<string> done) =>
            effects.Reads.All(field => done.Contains(field) || written is not null && !written.Contains(field))
            && (!effects.WholeRead || written is not null && written.All(done.Contains));

        /// <summary>
        /// 嵌套语句的头表达式与子块。for 的初值 / 步进是语句：提到 v 就不认（headers 为 null）。
        /// </summary>
        private (IEnumerable<SemanticExpression?>? Headers, IEnumerable<StructuredStatement.Block> Blocks) Parts(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.If conditional => ([conditional.Condition], conditional.Else is { } otherwise ? [conditional.Then, otherwise] : [conditional.Then]),
                StructuredStatement.While loop => ([loop.Condition], [loop.Body]),
                StructuredStatement.DoWhile loop => ([loop.Condition], [loop.Body]),
                StructuredStatement.For loop when (loop.Initializer is null || !SemanticExpressionWalk.All(loop.Initializer).Any(Is))
                    && (loop.ExtraInitializers.IsDefaultOrEmpty || !loop.ExtraInitializers.SelectMany(SemanticExpressionWalk.All).Any(Is))
                    && (loop.Iterator is null || !SemanticExpressionWalk.All(loop.Iterator).Any(Is))
                    && (loop.ExtraIterators.IsDefaultOrEmpty || !loop.ExtraIterators.SelectMany(SemanticExpressionWalk.All).Any(Is)) => ([loop.Condition], [loop.Body]),
                StructuredStatement.ForEach loop => ([loop.Item, loop.Collection], [loop.Body]),
                StructuredStatement.Using scope => ([scope.Resource, scope.Initializer], [scope.Body]),
                StructuredStatement.Switch selection => (
                    [selection.Selector, .. selection.Cases.SelectMany(item => item.Matches)],
                    [.. selection.Cases.Select(item => item.Body), selection.Default]),
                StructuredStatement.Try guarded => (
                    [guarded.Exception, .. guarded.AllCatches().SelectMany(clause => new SemanticExpression?[] { clause.Exception, clause.Filter })],
                    StructuredBlocks.Children(guarded)),
                _ => (null, [])
            };

        private bool Is(SemanticExpression expression) => expression is SemanticExpression.Local local && local.Id == id;
    }

    /// <summary>一条语句（或一个表达式）里 v 的提及：读到的字段、整颗读、整句写的字段、部分写的字段、整颗写、看不清的用法。</summary>
    private sealed class Effects
    {
        public HashSet<string> Reads { get; } = new(StringComparer.Ordinal);

        public bool WholeRead { get; private set; }

        /// <summary>以 v 为接收者的方法调用、ref / 取址、内建实参里直接是 v、lambda 里提到 v：可能读也可能改写整颗。</summary>
        public bool Opaque { get; private set; }

        /// <summary><c>v.f = x</c>（x 不读 v）写的 f。</summary>
        public string? FieldWrite { get; private set; }

        /// <summary><c>v.f.g = x</c> 这类只改了 f 一部分的写。</summary>
        public string? PartialWrite { get; private set; }

        /// <summary><c>v = x</c>（x 不读 v）或 <c>out v</c>：语句里的读之后整颗被写。</summary>
        public bool WholeWrite { get; private set; }

        public static Effects Of(SemanticStatement statement, int id)
        {
            var effects = new Effects();
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target } assign when target.Id == id:
                    effects.Visit(assign.Value, id);
                    effects.WholeWrite = true;
                    break;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local receiver } field
                } assign when receiver.Id == id:
                    effects.Visit(assign.Value, id);
                    effects.FieldWrite = field.Key.Name;
                    break;
                case SemanticStatement.Assign assign:
                    effects.PartialWrite = Root(assign.Target, id);
                    effects.Visit(assign.Target, id);
                    effects.Visit(assign.Value, id);
                    break;
                case SemanticStatement.StoreIntrinsic store:
                    foreach (var argument in store.Arguments)
                    {
                        effects.Argument(argument, id);
                    }

                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        effects.Visit(root, id);
                    }

                    break;
            }

            return effects;
        }

        /// <summary>写目标 <c>v.f.….g</c> 的最外层字段 f（不以 v 起头为 null）。</summary>
        private static string? Root(SemanticExpression target, int id)
        {
            var current = target;
            while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
            {
                if (receiver is SemanticExpression.Local local && local.Id == id)
                {
                    return field.Key.Name;
                }

                current = receiver;
            }

            return null;
        }

        public void Visit(SemanticExpression? expression, int id)
        {
            switch (expression)
            {
                case null:
                    return;
                case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local receiver } field when receiver.Id == id:
                    Reads.Add(field.Key.Name);
                    return;
                case SemanticExpression.Local local:
                    WholeRead |= local.Id == id;
                    return;
                case SemanticExpression.AddressOf addr:
                    if ((addr.Target is SemanticExpression.Local addrTaken && addrTaken.Id == id) || Root(addr.Target, id) is not null)
                    {
                        Opaque = true;
                    }
                    else
                    {
                        Visit(addr.Target, id);
                    }

                    return;
                case SemanticExpression.Unary unary
                    when SemanticAliasing.IsAddressTakenUnary(unary) || SemanticAliasing.IsMutatingUnary(unary):
                    if ((unary.Operand is SemanticExpression.Local unaryTaken && unaryTaken.Id == id)
                        || Root(unary.Operand, id) is not null)
                    {
                        Opaque = true;
                    }
                    else
                    {
                        Visit(unary.Operand, id);
                    }

                    return;
                case SemanticExpression.Call call:
                    if (call.Receiver is SemanticExpression.Local self && self.Id == id)
                    {
                        // 内联 getter 只读；别的实例方法可能改写值类型的 this。
                        WholeRead = true;
                        Opaque |= call.InlinedAccessor != InlinedAccessorKind.Getter;
                    }
                    else if (call.Receiver is not null
                        && call.InlinedAccessor != InlinedAccessorKind.Getter
                        && Root(call.Receiver, id) is not null)
                    {
                        Opaque = true;
                    }
                    else
                    {
                        Visit(call.Receiver, id);
                    }

                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        var arg = call.Arguments[index];
                        var declared = !call.ParameterTypes.IsDefault && index < call.ParameterTypes.Length ? call.ParameterTypes[index] : null;
                        if (arg is SemanticExpression.Local passed && passed.Id == id)
                        {
                            Pass(declared);
                        }
                        else if (Root(arg, id) is not null
                            && (declared is TypeConstraint.ManagedByRef
                                || (declared is null or TypeConstraint.Unknown
                                    && arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown)))
                        {
                            Opaque = true;
                        }
                        else
                        {
                            Visit(arg, id);
                        }
                    }

                    Argument(call.StructureReturn, id);
                    return;
                case SemanticExpression.NewObject created:
                    for (var index = 0; index < created.Arguments.Length; index++)
                    {
                        var arg = created.Arguments[index];
                        var declared = !created.ParameterTypes.IsDefault && index < created.ParameterTypes.Length ? created.ParameterTypes[index] : null;
                        if (arg is SemanticExpression.Local passed && passed.Id == id)
                        {
                            Pass(declared);
                        }
                        else if (Root(arg, id) is not null
                            && (declared is TypeConstraint.ManagedByRef
                                || (declared is null or TypeConstraint.Unknown
                                    && arg.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown)))
                        {
                            Opaque = true;
                        }
                        else
                        {
                            Visit(arg, id);
                        }
                    }

                    return;
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    Argument(intrinsic.StructureReturn, id);
                    var pureIntrinsic = SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic)
                        && !SemanticAliasing.IsCallIntrinsic(intrinsic);
                    foreach (var argument in intrinsic.Arguments)
                    {
                        if (!pureIntrinsic || argument.Type is TypeConstraint.ManagedByRef)
                        {
                            Argument(argument, id);
                        }
                        else
                        {
                            Visit(argument, id);
                        }
                    }

                    if (!intrinsic.FloatRegisters.IsDefaultOrEmpty)
                    {
                        foreach (var reg in intrinsic.FloatRegisters)
                        {
                            Visit(reg, id);
                        }
                    }

                    return;
                case SemanticExpression.Lambda lambda:
                    Opaque |= SemanticExpressionWalk.All(lambda).Any(item => item is SemanticExpression.Local local && local.Id == id);
                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        Visit(child, id);
                    }

                    return;
            }
        }

        /// <summary>实参位上直接是 v：按声明的传法定读写；声明不明一律看不清。</summary>
        private void Pass(TypeConstraint? declared)
        {
            switch (declared)
            {
                case TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out }:
                    WholeWrite = true;
                    break;
                case TypeConstraint.ManagedByRef { Direction: ByRefDirection.In }:
                    WholeRead = true;
                    break;
                case TypeConstraint.ManagedByRef or null or TypeConstraint.Unknown:
                    Opaque = true;
                    break;
                default:
                    WholeRead = true;
                    break;
            }
        }

        /// <summary>内建 / sret 槽的实参：直接是 v 或以 v 为根的字段链时可能被写进去，看不清；否则照常找读。</summary>
        private void Argument(SemanticExpression? argument, int id)
        {
            if (argument is not null
                && ((argument is SemanticExpression.Local local && local.Id == id)
                    || Root(argument, id) is not null))
            {
                Opaque = true;
                return;
            }

            Visit(argument, id);
        }
    }

    /// <summary>标签 / goto / 分派器：别处可能跳进来，顺序走读不准。</summary>
}
