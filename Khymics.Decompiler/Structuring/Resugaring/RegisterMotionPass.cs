using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把"只在寄存器上算"的赋值往前挪，挪到它的操作数刚算出来的地方。
///
/// 编译器排指令时会把无关的运算往后拖（填流水线、复用寄存器），源码里紧挨着的一句于是被
/// 别的语句隔开：
/// <code>
/// v1 = _pauseDurationCrit;
/// _pauseDurationCrit = 0f;      // 源码里这句在最后
/// v8 = v509 - v1;               // 源码里这句紧跟着上面的读
/// </code>
/// 中间隔着一条语句，"定义紧邻使用"就不成立，表达式代入一句也折不动，读者只能自己把
/// 三行拼回一行。
///
/// 只挪纯寄存器运算：操作数全是局部、形参、常量，不读堆也不写任何东西。这种表达式挪到哪里
/// 都观察不出差别——前提是别越过对它的操作数的写，也别越过对它目标的读写。整数除法与取余
/// 例外：它们会抛，越过一次可能抛的调用就改变了先抛哪个。
/// </summary>
public sealed class RegisterMotionPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var captured = StructuredLiveness.CollectCaptured(body);
        var aliasedLocals = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(
            body,
            AliasPinOptions.ForStructuringAliasPinning,
            aliasedLocals,
            aliasedParams);
        return RewriteBlock(body, captured, aliasedLocals, aliasedParams, inTry: false);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        HashSet<int> captured,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams,
        bool inTry)
    {
        var statements = block.Statements.Select(stmt => RewriteNested(stmt, captured, aliasedLocals, aliasedParams, inTry)).ToList();
        var suspensionResults = SuspensionResults(statements);
        for (var index = 1; index < statements.Count; index++)
        {
            var copyOfLocalDefinedAbove = CopiedLocal(statements[index]) is { } copied
                && statements.Take(index).Any(statement => statement
                    is StructuredStatement.Semantic { Statement: { } inner }
                    && Defined(inner) == copied);
            var moved = index;
            while (moved > 0
                && !ReadsSuspensionResult(statements[moved - 1], suspensionResults)
                && CanSwap(statements[moved - 1], statements[moved], copyOfLocalDefinedAbove, captured, aliasedLocals, aliasedParams, inTry))
            {
                (statements[moved - 1], statements[moved]) =
                    (statements[moved], statements[moved - 1]);
                moved--;
            }
        }

        return StructuredStatementFactory.Block(statements);
    }

    /// <summary>
    /// 存着 await 结果的局部（以及由它算出来的局部）。<c>x = await …; Use(x)</c> 把 x 代回去之后 Use 那句就是挂起点，
    /// 越过它和越过 await 是一回事：循环尾的自增会排到挂起之前。
    /// </summary>
    private static HashSet<int> SuspensionResults(List<StructuredStatement> statements)
    {
        var results = new HashSet<int>();
        foreach (var statement in statements)
        {
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                && (SemanticExpressionWalk.All(value).Any(IsSuspension) || Reads(value).Overlaps(results)))
            {
                results.Add(target.Id);
            }
        }

        return results;
    }

    private static bool ReadsSuspensionResult(StructuredStatement statement, HashSet<int> results) =>
        results.Count > 0
        && statement is StructuredStatement.Semantic { Statement: { } inner }
        && Reads(inner).Overlaps(results);

    /// <summary><c>field = t</c> / <c>u = t</c> 里被抄出去的那个 t。</summary>
    private static int? CopiedLocal(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Value: SemanticExpression.Local source
            } assign
        }
        && IsPureLocation(assign.Target)
            ? source.Id
            : null;

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        HashSet<int> captured,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams,
        bool inTry) =>
        statement switch
        {
            StructuredStatement.Block block => RewriteBlock(block, captured, aliasedLocals, aliasedParams, inTry),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then, captured, aliasedLocals, aliasedParams, inTry),
                Else = conditional.Else is null ? null : RewriteBlock(conditional.Else, captured, aliasedLocals, aliasedParams, inTry)
            },
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, captured, aliasedLocals, aliasedParams, inTry) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, captured, aliasedLocals, aliasedParams, inTry) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, captured, aliasedLocals, aliasedParams, inTry) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, captured, aliasedLocals, aliasedParams, inTry: true) },
            StructuredStatement.Using scope => scope with { Body = RewriteBlock(scope.Body, captured, aliasedLocals, aliasedParams, inTry: true) },
            StructuredStatement.Switch selection => selection with
            {
                Cases =
                [
                    .. selection.Cases.Select(item => item with
                    {
                        Body = RewriteBlock(item.Body, captured, aliasedLocals, aliasedParams, inTry)
                    })
                ],
                Default = RewriteBlock(selection.Default, captured, aliasedLocals, aliasedParams, inTry)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, captured, aliasedLocals, aliasedParams, inTry: true),
                Handler = RewriteBlock(guarded.Handler, captured, aliasedLocals, aliasedParams, inTry: inTry || guarded.Finally is not null),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = RewriteBlock(c.Body, captured, aliasedLocals, aliasedParams, inTry: inTry || guarded.Finally is not null) })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, captured, aliasedLocals, aliasedParams, inTry) : null
            },
            _ => statement
        };

    /// <summary>
    /// <paramref name="later"/> 能不能挪到 <paramref name="earlier"/> 之前。
    /// 两种可以动的语句：纯寄存器运算赋给局部（往操作数旁边靠），以及
    /// <c>field = t</c> / <c>u = t</c> 这种把拷贝写出去的句子（往 <c>t = …</c> 旁边靠）。
    /// 后者是编译器在覆写字段之前先把旧值抄进寄存器；挪到覆写之前，后面的代入就能
    /// 写成源码里的 <c>LastInputWasDrag = isDragging; isDragging = false</c>。
    /// 拷贝只在 <c>t = …</c> 就在这个块里更早处时才往上靠（<paramref name="copyDefinedAbove"/>）：
    /// t 定义在别处（循环里算出来的结果）时挪上去靠不到任何东西，只会把
    /// <c>r.a = x; r.b = t; r.c = y</c> 这种按字段顺序写好的句子打乱。
    /// </summary>
    private static bool CanSwap(
        StructuredStatement earlier,
        StructuredStatement later,
        bool copyDefinedAbove,
        HashSet<int> captured,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams,
        bool inTry)
    {
        if (later is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            }
            || earlier is not StructuredStatement.Semantic previous)
        {
            return false;
        }

        // 绝不可把语句挪到 return / throw / branch 之前。
        if (previous.Statement is SemanticStatement.Return
            or SemanticStatement.Throw
            or SemanticStatement.Branch
            or SemanticStatement.ConditionalBranch
            or SemanticStatement.IndirectBranch)
        {
            return false;
        }

        // await / yield return 是挂起点（await 还可能在那里抛出）：越过它，循环体尾的自增就挪到了挂起之前，
        // 源码的语句次序变了，await 异常路上看到的局部值也变了。
        if (SemanticExpressionWalk.All(previous.Statement).Any(IsSuspension))
        {
            return false;
        }

        var targetLocal = assign.Target as SemanticExpression.Local;
        var writesLocalRegister = targetLocal is not null && targetLocal.Type is not TypeConstraint.ManagedByRef;
        // try/using/foreach 体内，绝不可把对局部/字段的写提前挪到可能抛异常的语句之前（catch/finally 会观察到提前写入的值）。
        if (inTry && MayThrowInTry(earlier, previous.Statement))
        {
            return false;
        }

        // 在 try 之外，对堆/静态字段/引用等非局部存储的写若提前越过可能抛异常的语句，异常抛出时堆状态会改变。
        if (!writesLocalRegister && MayThrowOutsideTry(previous.Statement))
        {
            return false;
        }

        var reads = Reads(assign.Value);
        // 被 lambda 捕获的局部（读或写）不可越过调用（回调可能读到或改写它）。
        if (HasCall(previous.Statement)
            && ((writesLocalRegister && captured.Contains(targetLocal!.Id))
                || reads.Any(captured.Contains)
                || (!writesLocalRegister && RootLocal(assign.Target) is { } capturedRoot && captured.Contains(capturedRoot.Id))))
        {
            return false;
        }

        var writesAliasedTarget = (targetLocal is not null
                && (targetLocal.Type is TypeConstraint.ManagedByRef || aliasedLocals.Contains(targetLocal.Id)))
            || (targetLocal is null
                && ((RootLocal(assign.Target) is { } rootLocal
                        && (rootLocal.Type is TypeConstraint.ManagedByRef || aliasedLocals.Contains(rootLocal.Id)))
                    || (RootParameterNode(assign.Target) is { } rootParam
                        && (rootParam.Type is TypeConstraint.ManagedByRef || aliasedParams.Contains(rootParam.Index)))));
        // 读或写别名/按引用（ManagedByRef / 取址）变量时，不可越过写内存语句（如 obj.f = 99、arr[0] = 99、Call）；
        // 写别名/按引用目标时，亦不可越过读内存或读别名变量语句（如 u = *ptr、u = load.unknown(ptr)、obj.f、copy = r、u = s）。
        if ((ReadsAliasedVariable(assign.Value, aliasedLocals, aliasedParams) || writesAliasedTarget)
            && StructuredLocalWrites.TouchesMemory(previous.Statement))
        {
            return false;
        }

        if (writesAliasedTarget
            && (ReadsMemory(previous.Statement)
                || ReadsAliasedVariable(previous.Statement, aliasedLocals, aliasedParams)))
        {
            return false;
        }

        // 值类型形参的字段写 `p.x = t` 不能越过对 `p` 的读/写（引用类型形参包括 `this` 的字段写改的是堆对象字段而非形参本身，
        // 同字段别名已由 TouchesStorage 守住，不能因此拦住 `this.b = copy` 越过 `this.a = x`）。
        if (targetLocal is null
            && RootParameterNode(assign.Target) is { Type: not TypeConstraint.ManagedReference } targetParam
            && (WritesParameter(previous.Statement, targetParam.Index)
                || SemanticExpressionWalk.All(previous.Statement).OfType<SemanticExpression.Parameter>().Any(p => p.Index == targetParam.Index)))
        {
            return false;
        }
        var moveCopyUse = assign.Value is SemanticExpression.Local && IsPureLocation(assign.Target);
        if (moveCopyUse && !copyDefinedAbove)
        {
            // 抄的是别处算出来的值：既不按拷贝往定义靠，也不能当纯寄存器运算往上飘——
            // 那会把 `r.b = t` 一路推到块顶，越过前面的 `r.a = x`。
            return false;
        }

        var moveRegister = writesLocalRegister && IsRegisterPure(assign.Value);
        if (!moveRegister && !moveCopyUse)
        {
            return false;
        }

        if (moveCopyUse
            && (HasCall(previous.Statement) || TouchesStorage(previous.Statement, assign.Target)))
        {
            return false;
        }

        var defined = Defined(previous.Statement);
        // 后面的写不能越过前面的读：`Use(i); i = i + 1` 若对调，循环体就先改 i。
        // 以前只在「前面也是给局部赋值」时检查，纯调用 / 表达式当 earlier 就被放过了。
        if (targetLocal is not null
            && (defined is { } written && written == targetLocal.Id
                || Reads(previous.Statement).Contains(targetLocal.Id)))
        {
            return false;
        }

        // 目标位置本身读到前一句写的局部（如 `t = p; t.z = lane;`），不能越过整体定义。
        if (!writesLocalRegister
            && defined is { } prevDefined
            && Reads(assign.Target).Contains(prevDefined))
        {
            return false;
        }

        // 字段写 `t.z = w` 写的是 t 的存储：越过 `t = v` 就被整体赋值盖掉（引用类型则改到了旧对象上）；
        // 值类型的 t 还不能越过对 t 的整体读（`u = t` 抄走的是旧的 z）。
        if (targetLocal is null
            && RootLocal(assign.Target) is { } root
            && (defined == root.Id || IsValueStorage(root) && Reads(previous.Statement).Contains(root.Id)))
        {
            return false;
        }

        // 反过来，读值类型 t 的寄存器运算不能越过前面对 t 某个字段或元素的写。
        if (previous.Statement is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement } partialAssign
            && RootLocal(partialAssign.Target) is { } partial
            && IsValueStorage(partial)
            && reads.Contains(partial.Id))
        {
            return false;
        }

        // 形参也是存储（被重新赋值的形参、写调用方变量的 out / ref 形参）：读它的运算不能越过对它的写
        // （TextureDetector.GetTextureIndex：`terrain = GetComponent(); x21 = terrain;` 对调之后测的是 out 形参的旧值）。
        if (SemanticExpressionWalk.All(assign.Value).OfType<SemanticExpression.Parameter>()
            .Any(read => WritesParameter(previous.Statement, read.Index)))
        {
            return false;
        }

        // 局部同理：按 out / ref 交给调用的局部在调用里被写（`TryParse(s, out r); o = (object)r` 对调之后装的是旧的 r）。
        if (reads.Any(read => PassesLocalByReference(previous.Statement, read)))
        {
            return false;
        }

        return defined is not { } source || !reads.Contains(source);
    }

    private static bool ReadsAliasedVariable(
        SemanticStatement statement,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams) =>
        SemanticExpressionWalk.Evaluated(statement).Any(node => IsAliasedVariableNode(node, aliasedLocals, aliasedParams));

    private static bool ReadsAliasedVariable(
        SemanticExpression expression,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams) =>
        SemanticExpressionWalk.All(expression).Any(node => IsAliasedVariableNode(node, aliasedLocals, aliasedParams));

    private static bool IsAliasedVariableNode(
        SemanticExpression node,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams) =>
        (node is SemanticExpression.Local local
            && (local.Type is TypeConstraint.ManagedByRef || aliasedLocals.Contains(local.Id)))
        || (node is SemanticExpression.Parameter param
            && (param.Type is TypeConstraint.ManagedByRef || aliasedParams.Contains(param.Index)));

    /// <summary>
    /// 语句有没有把局部 <paramref name="id"/> 按地址交给调用、取址或自增/自减。
    /// </summary>
    private static bool PassesLocalByReference(SemanticStatement statement, int id) =>
        (statement is SemanticStatement.StoreIntrinsic store
            && !store.Arguments.IsDefaultOrEmpty
            && (store.KnownAddressStart is { } addrStart ? store.Arguments.Skip(addrStart) : store.Arguments)
                .Any(arg => SemanticAliasing.UnwrapAddressRoot(arg) is SemanticExpression.Local sl && sl.Id == id))
        || SemanticExpressionWalk.All(statement).Any(node =>
        {
            switch (node)
            {
                case SemanticExpression.Unary unary
                    when (SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary))
                         && SemanticAliasing.UnwrapAddressRoot(unary.Operand) is SemanticExpression.Local ul
                         && ul.Id == id:
                    return true;
                case SemanticExpression.AddressOf addr
                    when SemanticAliasing.UnwrapAddressRoot(addr.Target) is SemanticExpression.Local al
                         && al.Id == id:
                    return true;
                case SemanticExpression.Call call:
                    if (call.StructureReturn is { } sret
                        && SemanticAliasing.UnwrapAddressRoot(sret) is SemanticExpression.Local sl
                        && sl.Id == id)
                    {
                        return true;
                    }

                    if (call.Receiver is { } recv
                        && call.InlinedAccessor != InlinedAccessorKind.Getter
                        && SemanticAliasing.UnwrapInPlaceRoot(recv) is SemanticExpression.Local rl
                        && rl.Id == id)
                    {
                        return true;
                    }

                    return MatchesByRefArg(call.Arguments, call.ParameterTypes, expr =>
                        SemanticAliasing.UnwrapAddressRoot(expr) is SemanticExpression.Local l && l.Id == id);
                case SemanticExpression.NewObject created:
                    return MatchesByRefArg(created.Arguments, created.ParameterTypes, expr =>
                        SemanticAliasing.UnwrapAddressRoot(expr) is SemanticExpression.Local l && l.Id == id);
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    if (intrinsic.StructureReturn is { } isret
                        && SemanticAliasing.UnwrapAddressRoot(isret) is SemanticExpression.Local isl
                        && isl.Id == id)
                    {
                        return true;
                    }

                    return MatchesIntrinsicArg(intrinsic, expr =>
                        SemanticAliasing.UnwrapAddressRoot(expr) is SemanticExpression.Local l && l.Id == id);
            }

            return false;
        });

    /// <summary>
    /// 语句会不会改写形参 <paramref name="index"/>：整句赋给它或它上面的字段、自增/自减、取址或按地址交给调用。
    /// </summary>
    private static bool WritesParameter(SemanticStatement statement, int index) =>
        (statement is SemanticStatement.Assign { Target: var target } && RootParameter(target) == index)
        || (statement is SemanticStatement.StoreIntrinsic store
            && !store.Arguments.IsDefaultOrEmpty
            && (store.KnownAddressStart is { } addrStart ? store.Arguments.Skip(addrStart) : store.Arguments)
                .Any(arg => SemanticAliasing.UnwrapAddressRoot(arg) is SemanticExpression.Parameter sp && sp.Index == index))
        || SemanticExpressionWalk.All(statement).Any(node =>
        {
            switch (node)
            {
                case SemanticExpression.Unary unary
                    when (SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary))
                         && SemanticAliasing.UnwrapAddressRoot(unary.Operand) is SemanticExpression.Parameter up
                         && up.Index == index:
                    return true;
                case SemanticExpression.AddressOf addr
                    when SemanticAliasing.UnwrapAddressRoot(addr.Target) is SemanticExpression.Parameter ap
                         && ap.Index == index:
                    return true;
                case SemanticExpression.Call call:
                    if (call.StructureReturn is { } sret
                        && SemanticAliasing.UnwrapAddressRoot(sret) is SemanticExpression.Parameter sp
                        && sp.Index == index)
                    {
                        return true;
                    }

                    if (call.Receiver is { } recv
                        && call.InlinedAccessor != InlinedAccessorKind.Getter
                        && SemanticAliasing.UnwrapInPlaceRoot(recv) is SemanticExpression.Parameter rp
                        && rp.Index == index)
                    {
                        return true;
                    }

                    return MatchesByRefArg(call.Arguments, call.ParameterTypes, expr =>
                        SemanticAliasing.UnwrapAddressRoot(expr) is SemanticExpression.Parameter p && p.Index == index);
                case SemanticExpression.NewObject created:
                    return MatchesByRefArg(created.Arguments, created.ParameterTypes, expr =>
                        SemanticAliasing.UnwrapAddressRoot(expr) is SemanticExpression.Parameter p && p.Index == index);
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    if (intrinsic.StructureReturn is { } isret
                        && SemanticAliasing.UnwrapAddressRoot(isret) is SemanticExpression.Parameter isp
                        && isp.Index == index)
                    {
                        return true;
                    }

                    return MatchesIntrinsicArg(intrinsic, expr =>
                        SemanticAliasing.UnwrapAddressRoot(expr) is SemanticExpression.Parameter p && p.Index == index);
            }

            return false;
        });

    private static bool MatchesByRefArg(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameters,
        Func<SemanticExpression, bool> matches)
    {
        for (var at = 0; !arguments.IsDefaultOrEmpty && at < arguments.Length; at++)
        {
            if (matches(arguments[at])
                && (!parameters.IsDefault && at < parameters.Length && parameters[at] is not TypeConstraint.Unknown
                    ? parameters[at] is TypeConstraint.ManagedByRef
                    : arguments[at].Type is not TypeConstraint.ManagedReference))
            {
                return true;
            }
        }

        return false;
    }

    private static bool MatchesIntrinsicArg(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        Func<SemanticExpression, bool> matches)
    {
        if (intrinsic.Arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        if (intrinsic.Name == "address_of"
            || intrinsic.Name.StartsWith("atomic.", StringComparison.Ordinal))
        {
            return intrinsic.Arguments.Any(matches);
        }

        if (SemanticAliasing.IsCallIntrinsic(intrinsic))
        {
            return intrinsic.Arguments.Any(arg => matches(arg) && arg.Type is not TypeConstraint.ManagedReference);
        }

        if (SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic))
        {
            return intrinsic.Arguments.Any(arg => matches(arg) && arg.Type is TypeConstraint.ManagedByRef);
        }

        return intrinsic.Arguments.Any(arg => matches(arg) && arg.Type is not TypeConstraint.ManagedReference);
    }

    private static int? RootParameter(SemanticExpression expression) =>
        RootParameterNode(expression)?.Index;

    private static SemanticExpression.Parameter? RootParameterNode(SemanticExpression expression) =>
        SemanticAliasing.UnwrapAddressRoot(expression) as SemanticExpression.Parameter;

    private static bool IsSuspension(SemanticExpression expression) =>
        expression is SemanticExpression.Await
            or SemanticExpression.RuntimeIntrinsic { Name: "yield.return" or "yield.break" };

    /// <summary>字段访问沿接收者一路走到的局部（遇到 ManagedReference 停下）：<c>t.a.z</c> 的 t。</summary>
    private static SemanticExpression.Local? RootLocal(SemanticExpression expression) =>
        SemanticAliasing.UnwrapAddressRoot(expression) as SemanticExpression.Local;

    /// <summary>字段就长在局部自己的存储里：不是已知的引用类型都按值类型算。</summary>
    private static bool IsValueStorage(SemanticExpression.Local local) =>
        local.Type is not TypeConstraint.ManagedReference;

    private static bool IsPureLocation(SemanticExpression expression) =>
        expression is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }
            or SemanticExpression.Field { Receiver: null }
        || expression is SemanticExpression.Field { Receiver: { } receiver }
            && (receiver is SemanticExpression.Local or SemanticExpression.Parameter || IsRegisterPure(receiver));

    private static bool HasCall(SemanticStatement statement) =>
        statement is SemanticStatement.MemoryFence or SemanticStatement.StoreIntrinsic
        || SemanticExpressionWalk.All(statement).Any(item => item switch
        {
            SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Lambda
                or SemanticExpression.Await
                or SemanticExpression.Dereference
                or SemanticExpression.AddressOf
                or SemanticExpression.StackAlloc
                or SemanticExpression.RuntimeIntrinsic => true,
            SemanticExpression.Unary unary =>
                ClassifyUnary(unary) is UnaryKind.Dereference or UnaryKind.AddressTaken
                || unary.Operator == "box",
            SemanticExpression.Unknown unknown => !SemanticAbi.IsPlaceholder(unknown),
            _ => false
        });

    private static bool TouchesStorage(SemanticStatement statement, SemanticExpression target)
    {
        if (statement is SemanticStatement.MemoryFence or SemanticStatement.StoreIntrinsic)
        {
            return true;
        }

        if ((target is not SemanticExpression.Local || target is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef })
            && ReadsByRefValue(statement))
        {
            return true;
        }

        if (statement is SemanticStatement.Assign assign
            && (assign.Target is SemanticExpression.Dereference
                || (assign.Target is SemanticExpression.Unary targetUnary && ClassifyUnary(targetUnary) == UnaryKind.Dereference)
                || IsIndirectByRefStore(assign)
                || OverlapsStorage(assign.Target, target)))
        {
            return true;
        }

        return SemanticExpressionWalk.All(statement).Any(item =>
            item is SemanticExpression.Dereference
            || (item is SemanticExpression.Unary itemUnary && ClassifyUnary(itemUnary) == UnaryKind.Dereference)
            || OverlapsStorage(item, target));
    }

    /// <summary>两处存储相等，或一处是另一处值类型前缀字段（如 <c>this.pos</c> 与 <c>this.pos.x</c>）的祖先。</summary>
    private static bool OverlapsStorage(SemanticExpression left, SemanticExpression right)
    {
        if (SameStorage(left, right))
        {
            return true;
        }

        for (var cur = left; cur is SemanticExpression.Field { Receiver: SemanticExpression.Field r }; cur = r)
        {
            if (SameStorage(r, right))
            {
                return true;
            }
        }

        for (var cur = right; cur is SemanticExpression.Field { Receiver: SemanticExpression.Field r }; cur = r)
        {
            if (SameStorage(left, r))
            {
                return true;
            }
        }

        return false;
    }

    private static bool SameStorage(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                Model.FieldKey.TokenCompatibleEquals(first.Key, second.Key)
                && first.IsStatic == second.IsStatic
                && (first.IsStatic || MayAliasReceivers(first.Receiver, second.Receiver)),
            _ => false
        };

    /// <summary>
    /// 两个实例字段接收者是否可能指向同一内存：引用类型局部/形参之间（如 <c>p.x</c> 与 <c>q.x</c>）在运行时完全可能
    /// <c>p == q</c> 互为别名；只有两个明确的、互不相同的按值栈局部才可判定不重叠。
    /// </summary>
    private static bool MayAliasReceivers(SemanticExpression? left, SemanticExpression? right)
    {
        if (left is null && right is null)
        {
            return true;
        }

        if (left is SemanticExpression.Local a && right is SemanticExpression.Local b)
        {
            if (a.Id == b.Id)
            {
                return true;
            }

            if (a.Type is TypeConstraint.ManagedValue && b.Type is TypeConstraint.ManagedValue)
            {
                return false;
            }

            return true;
        }

        if (left is SemanticExpression.Parameter pa && right is SemanticExpression.Parameter pb)
        {
            if (pa.Index == pb.Index)
            {
                return true;
            }

            if (pa.Index >= 0 && pb.Index >= 0
                && pa.Type is TypeConstraint.ManagedValue
                && pb.Type is TypeConstraint.ManagedValue)
            {
                return false;
            }

            return true;
        }

        return true;
    }

    private enum UnaryKind
    {
        PureValue,
        Dereference,
        Mutating,
        AddressTaken,
        ThrowingOrAllocating
    }

    private enum BinaryKind
    {
        PureValue,
        DivisionOrModulo,
        UnknownOrThrowing
    }

    private static UnaryKind ClassifyUnary(SemanticExpression.Unary unary) =>
        unary.Operator switch
        {
            "!" or "lnot" or "not"
                or "~" or "invert"
                or "-" or "neg" or "negate" or "fneg" or "neg.f"
                or "+"
                or "abs" or "abs.f" or "sqrt"
                or "sign_extend" or "sext"
                or "zero_extend" or "zext"
                or "truncate" or "trunc"
                or "int_convert" or "uint_convert"
                or "float_convert" or "float_truncate" or "float_extend"
                or "bit_cast" or "bitcast" or "reinterpret"
                or "to_pointer" or "from_pointer"
                or "copy"
                or "signed_view" or "unsigned_view"
                or "as" or "is" => UnaryKind.PureValue,
            "*" or "deref" => UnaryKind.Dereference,
            var op when SemanticAliasing.IsMutatingUnaryOperator(op) => UnaryKind.Mutating,
            var op when SemanticAliasing.IsAddressUnaryOperator(op) => UnaryKind.AddressTaken,
            _ => UnaryKind.ThrowingOrAllocating
        };

    private static BinaryKind ClassifyBinary(SemanticExpression.Binary binary) =>
        binary.Operator switch
        {
            "+" or "+u" or "+f" or "add" or "fadd"
                or "-" or "-f" or "sub" or "subtract" or "fsub"
                or "*" or "*i" or "*f" or "mul" or "fmul"
                or "/f" or "fdiv" or "frem" or "%f"
                or "&" or "and" or "|" or "or" or "^" or "xor"
                or "<<" or "<<u" or "lsl" or "shl"
                or ">>" or ">>>" or ">>u" or "lsr" or "asr" or "ushr" or "logical_shift_right"
                or "&&" or "||" or "??"
                or "==" or "eq" or "ceq"
                or "!=" or "ne" or "cne"
                or "<" or "lt" or "<u" or "<f"
                or "<=" or "le" or "<=u" or "<=f"
                or ">" or "gt" or ">u" or ">f"
                or ">=" or "ge" or ">=u" or ">=f"
                or "compare" or "compare.f" or "compare.u" => BinaryKind.PureValue,
            "/" or "%" or "/u" or "%u"
                or "div" or "rem" or "udiv" or "urem"
                or "sdiv" or "srem" or "div.un" or "rem.un" => BinaryKind.DivisionOrModulo,
            _ => BinaryKind.UnknownOrThrowing
        };

    private static bool IsPureFloatDiv(SemanticExpression.Binary binary) =>
        binary.Operator is "/" or "%" or "div" or "rem"
        && binary.Type is TypeConstraint.Float
        && binary.Left.Type is not TypeConstraint.Integer
        && binary.Right.Type is not TypeConstraint.Integer;

    private static bool IsByRefPointerForwarding(SemanticStatement.Assign assign) =>
        assign.Target is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
        && assign.Value is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
            or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef };

    private static bool IsIndirectByRefStore(SemanticStatement.Assign assign) =>
        assign.Target is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
            or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef }
        && !IsByRefPointerForwarding(assign);

    /// <summary>
    /// 只在寄存器上算的表达式：非按引用局部/形参、常量，以及它们之间的纯运算。读字段、读数组、
    /// 调用、分配、可能抛出的转型与自增自减都不算——那些依赖堆的状态或改变异常顺序。
    /// </summary>
    private static bool IsRegisterPure(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }
            or SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef }
            or SemanticExpression.Constant => true,
        SemanticExpression.Binary binary =>
            (ClassifyBinary(binary) == BinaryKind.PureValue
                || (ClassifyBinary(binary) == BinaryKind.DivisionOrModulo && IsPureFloatDiv(binary)))
            && IsRegisterPure(binary.Left)
            && IsRegisterPure(binary.Right),
        SemanticExpression.Unary unary =>
            ClassifyUnary(unary) == UnaryKind.PureValue && IsRegisterPure(unary.Operand),
        _ => false
    };

    private static bool ReadsMemory(SemanticStatement statement) =>
        statement is SemanticStatement.MemoryFence or SemanticStatement.StoreIntrinsic
        || ReadsByRefValue(statement)
        || SemanticExpressionWalk.Evaluated(statement).Any(node => node switch
        {
            SemanticExpression.Dereference
                or SemanticExpression.Field
                or SemanticExpression.ArrayElement
                or SemanticExpression.Unknown
                or SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Await
                or SemanticExpression.StackAlloc => true,
            SemanticExpression.Unary unary =>
                ClassifyUnary(unary) == UnaryKind.Dereference
                || unary.Operator is "unbox" or "unbox_any",
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                !SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic)
                || (intrinsic.Operation is { } op
                    && (Semantics.HelperOperationMap.DefaultEffects(op) & Semantics.HelperEffect.ReadsMemory) != 0)
                || intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("truncateload.", StringComparison.Ordinal)
                || Semantics.SemanticValueStability.IsArm64MemoryLoadIntrinsic(intrinsic.Name)
                || intrinsic.Name is "ReadGlobal" or "stack.argument" or "frame.reloaded_pointer" or "analyst.read",
            _ => false
        });

    private static bool ReadsByRefValue(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign assign)
        {
            if (IsByRefPointerForwarding(assign))
            {
                return false;
            }

            return ContainsEvaluatedByRefRead(assign.Target, isAssignTarget: true)
                || ContainsEvaluatedByRefRead(assign.Value, isAssignTarget: false);
        }

        return SemanticExpressionWalk.Roots(statement)
            .Any(root => ContainsEvaluatedByRefRead(root, isAssignTarget: false));
    }

    private static bool ContainsEvaluatedByRefRead(SemanticExpression expression, bool isAssignTarget)
    {
        if (isAssignTarget && expression is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            return false;
        }

        var stack = new Stack<SemanticExpression>();
        var children = new List<SemanticExpression>(4);
        stack.Push(expression);
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            if (current is SemanticExpression.Lambda
                or SemanticExpression.RuntimeIntrinsic { Name: "address_of" })
            {
                continue;
            }

            if (current is SemanticExpression.AddressOf { Target: var addrTarget })
            {
                if (addrTarget is not (SemanticExpression.Local
                    or SemanticExpression.Parameter
                    or SemanticExpression.Field { Receiver: SemanticExpression.Local or SemanticExpression.Parameter }))
                {
                    stack.Push(addrTarget);
                }

                continue;
            }

            if (current is SemanticExpression.Unary unary && ClassifyUnary(unary) == UnaryKind.AddressTaken)
            {
                if (unary.Operand is not (SemanticExpression.Local
                    or SemanticExpression.Parameter
                    or SemanticExpression.Field { Receiver: SemanticExpression.Local or SemanticExpression.Parameter }))
                {
                    stack.Push(unary.Operand);
                }

                continue;
            }

            if (current is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef })
            {
                return true;
            }

            children.Clear();
            children.AddRange(SemanticExpressionWalk.Children(current));
            for (var i = children.Count - 1; i >= 0; i--)
            {
                stack.Push(children[i]);
            }
        }

        return false;
    }

    private static bool MayThrowInTry(StructuredStatement statement, SemanticStatement semantic) =>
        StructuredTryScope.MayThrow(statement) || MayThrowOutsideTry(semantic);

    /// <summary>try 之外非局部写不可越过的可能抛异常语句：调用、分配、下标、指针/byref 解引用、非确认非空的字段访问、整数/未知除余、可抛强转/拆箱/装箱/自增、未知与有效果的内建。</summary>
    private static bool MayThrowOutsideTry(SemanticStatement statement) =>
        statement is SemanticStatement.Throw or SemanticStatement.StoreIntrinsic
        || (statement is SemanticStatement.Assign assign && IsIndirectByRefStore(assign))
        || ReadsByRefValue(statement)
        || SemanticExpressionWalk.All(statement).Any(MayThrowOutsideTryNode);

    private static bool MayThrowOutsideTryNode(SemanticExpression node) =>
        node switch
        {
            SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Await
                or SemanticExpression.StackAlloc
                or SemanticExpression.ArrayElement
                or SemanticExpression.Dereference => true,
            SemanticExpression.Field { IsStatic: false, Receiver: var receiver } =>
                receiver is null || !IsNonNullReceiver(receiver),
            SemanticExpression.Binary binary =>
                ClassifyBinary(binary) switch
                {
                    BinaryKind.PureValue => false,
                    BinaryKind.DivisionOrModulo => !IsPureFloatDiv(binary),
                    _ => true
                },
            SemanticExpression.Unary unary =>
                ClassifyUnary(unary) is UnaryKind.Dereference or UnaryKind.Mutating or UnaryKind.ThrowingOrAllocating,
            SemanticExpression.RuntimeIntrinsic intrinsic => MayThrowIntrinsic(intrinsic),
            SemanticExpression.Unknown unknown => !SemanticAbi.IsPlaceholder(unknown),
            _ => false
        };

    private static bool MayThrowIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Operation is { } op)
        {
            return (Semantics.HelperOperationMap.DefaultEffects(op)
                & (Semantics.HelperEffect.WritesMemory
                    | Semantics.HelperEffect.Allocates
                    | Semantics.HelperEffect.InitializesRuntime
                    | Semantics.HelperEffect.DispatchesCall
                    | Semantics.HelperEffect.InvokesManagedCode
                    | Semantics.HelperEffect.NoReturn
                    | Semantics.HelperEffect.MayThrow)) != 0;
        }

        var name = intrinsic.Name;
        if (!Semantics.SemanticValueStability.IsPureIntrinsic(name))
        {
            return true;
        }

        return (name.StartsWith("load.", StringComparison.Ordinal)
                && name is not ("load.compound_part" or "load.register_lane"))
            || name.StartsWith("truncateload.", StringComparison.Ordinal)
            || Semantics.SemanticValueStability.IsArm64MemoryLoadIntrinsic(name)
            || name == "cast";
    }

    private static bool IsNonNullReceiver(SemanticExpression receiver) =>
        receiver is SemanticExpression.Parameter { Index: -1 }
        || receiver is SemanticExpression.Parameter { Name: "this" }
        || (receiver is SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.ManagedValue })
        || (receiver is SemanticExpression.Local local && local.Type is TypeConstraint.ManagedValue)
        || (receiver is SemanticExpression.Field { IsStatic: false, Receiver: { } inner } && inner.Type is TypeConstraint.ManagedValue && IsNonNullReceiver(inner));

    /// <summary>这条语句写的局部；不写局部时为 null。</summary>
    private static int? Defined(SemanticStatement statement) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local local }
            ? local.Id
            : null;

    private static HashSet<int> Reads(SemanticStatement statement)
    {
        var uses = new Dictionary<int, int>();
        Semantics.SemanticSubstitution.CountUses(statement, uses);
        return [.. uses.Keys];
    }

    private static HashSet<int> Reads(SemanticExpression expression)
    {
        var uses = new Dictionary<int, int>();
        Semantics.SemanticSubstitution.CountUses(expression, uses);
        return [.. uses.Keys];
    }
}
