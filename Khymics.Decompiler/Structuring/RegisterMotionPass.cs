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
        var captured = ExpressionInliningPass.CapturedWrites(body);
        return RewriteBlock(body, captured, inTry: false);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        HashSet<int> captured,
        bool inTry)
    {
        var statements = block.Statements.Select(stmt => RewriteNested(stmt, captured, inTry)).ToList();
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
                && CanSwap(statements[moved - 1], statements[moved], copyOfLocalDefinedAbove, captured, inTry))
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

    private static StructuredStatement RewriteNested(StructuredStatement statement, HashSet<int> captured, bool inTry) =>
        statement switch
        {
            StructuredStatement.Block block => RewriteBlock(block, captured, inTry),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then, captured, inTry),
                Else = conditional.Else is null ? null : RewriteBlock(conditional.Else, captured, inTry)
            },
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, captured, inTry) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, captured, inTry) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, captured, inTry) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, captured, inTry: true) },
            StructuredStatement.Using scope => scope with { Body = RewriteBlock(scope.Body, captured, inTry: true) },
            StructuredStatement.Switch selection => selection with
            {
                Cases =
                [
                    .. selection.Cases.Select(item => item with
                    {
                        Body = RewriteBlock(item.Body, captured, inTry)
                    })
                ],
                Default = RewriteBlock(selection.Default, captured, inTry)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, captured, inTry: true),
                Handler = RewriteBlock(guarded.Handler, captured, inTry: inTry || guarded.Finally is not null),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = RewriteBlock(c.Body, captured, inTry: inTry || guarded.Finally is not null) })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, captured, inTry) : null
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
        // try/using/foreach 体内，绝不可把对局部/字段的写提前挪到可能抛异常的语句之前（catch/finally 会观察到提前写入的值）。
        if (inTry && StructuredTryScope.MayThrow(earlier))
        {
            return false;
        }

        // 被 lambda 捕获的局部写不可越过调用（回调可能读到它）。
        if (targetLocal is not null && captured.Contains(targetLocal.Id) && HasCall(previous.Statement))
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

        var moveRegister = targetLocal is not null && IsRegisterPure(assign.Value);
        if (!moveRegister && !moveCopyUse)
        {
            return false;
        }

        if (moveCopyUse
            && (HasCall(previous.Statement) || TouchesStorage(previous.Statement, assign.Target)))
        {
            return false;
        }

        var reads = Reads(assign.Value);
        var defined = Defined(previous.Statement);
        // 后面的写不能越过前面的读：`Use(i); i = i + 1` 若对调，循环体就先改 i。
        // 以前只在「前面也是给局部赋值」时检查，纯调用 / 表达式当 earlier 就被放过了。
        if (targetLocal is not null
            && (defined is { } written && written == targetLocal.Id
                || Reads(previous.Statement).Contains(targetLocal.Id)))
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

        // 反过来，读值类型 t 的寄存器运算不能越过前面对 t 某个字段的写。
        if (previous.Statement is SemanticStatement.Assign { Target: SemanticExpression.Field fieldWritten }
            && RootLocal(fieldWritten) is { } partial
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

    /// <summary>
    /// 语句有没有把局部 <paramref name="id"/> 按地址交给调用：形参类型是 ByRef；不知道形参类型时，
    /// 不是引用类型的局部保守按会写算（帧槽恢复把 <c>&amp;t</c> 写成了 t 本身）。
    /// </summary>
    private static bool PassesLocalByReference(SemanticStatement statement, int id) =>
        SemanticExpressionWalk.All(statement).Any(node =>
        {
            var (arguments, parameters) = node switch
            {
                SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
                SemanticExpression.NewObject created => (created.Arguments, created.ParameterTypes),
                SemanticExpression.RuntimeIntrinsic intrinsic => (intrinsic.Arguments, default),
                _ => (default, default)
            };
            for (var at = 0; !arguments.IsDefaultOrEmpty && at < arguments.Length; at++)
            {
                if (arguments[at] is SemanticExpression.Local passed
                    && passed.Id == id
                    && (!parameters.IsDefault && at < parameters.Length && parameters[at] is not TypeConstraint.Unknown
                        ? parameters[at] is TypeConstraint.ManagedByRef
                        : passed.Type is not TypeConstraint.ManagedReference))
                {
                    return true;
                }
            }

            return false;
        });

    /// <summary>
    /// 语句会不会改写形参 <paramref name="index"/>：整句赋给它或它上面的字段，或把它按地址交给调用
    /// （形参类型是 ByRef；不知道时不是引用类型的形参保守按会写算）。
    /// </summary>
    private static bool WritesParameter(SemanticStatement statement, int index) =>
        statement is SemanticStatement.Assign { Target: var target } && RootParameter(target) == index
        || SemanticExpressionWalk.All(statement).Any(node =>
        {
            var (arguments, parameters) = node switch
            {
                SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
                SemanticExpression.NewObject created => (created.Arguments, created.ParameterTypes),
                SemanticExpression.RuntimeIntrinsic intrinsic => (intrinsic.Arguments, default),
                _ => (default, default)
            };
            for (var at = 0; !arguments.IsDefaultOrEmpty && at < arguments.Length; at++)
            {
                if (arguments[at] is SemanticExpression.Parameter passed
                    && passed.Index == index
                    && (!parameters.IsDefault && at < parameters.Length && parameters[at] is not TypeConstraint.Unknown
                        ? parameters[at] is TypeConstraint.ManagedByRef
                        : passed.Type is not TypeConstraint.ManagedReference))
                {
                    return true;
                }
            }

            return false;
        });

    private static int? RootParameter(SemanticExpression expression) =>
        RootParameterNode(expression)?.Index;

    private static SemanticExpression.Parameter? RootParameterNode(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Parameter parameter => parameter,
            SemanticExpression.Field { Receiver: { } receiver } => RootParameterNode(receiver),
            _ => null
        };

    private static bool IsSuspension(SemanticExpression expression) =>
        expression is SemanticExpression.Await
            or SemanticExpression.RuntimeIntrinsic { Name: "yield.return" or "yield.break" };

    /// <summary>字段访问沿接收者一路走到的局部：<c>t.a.z</c> 的 t。</summary>
    private static SemanticExpression.Local? RootLocal(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local => local,
            SemanticExpression.Field { Receiver: { } receiver } => RootLocal(receiver),
            _ => null
        };

    /// <summary>字段就长在局部自己的存储里：不是已知的引用类型都按值类型算。</summary>
    private static bool IsValueStorage(SemanticExpression.Local local) =>
        local.Type is not TypeConstraint.ManagedReference;

    private static bool IsPureLocation(SemanticExpression expression) =>
        expression is SemanticExpression.Local
            or SemanticExpression.Field { Receiver: null }
        || expression is SemanticExpression.Field { Receiver: { } receiver }
            && IsRegisterPure(receiver);

    private static bool HasCall(SemanticStatement statement) =>
        statement is SemanticStatement.MemoryFence or SemanticStatement.StoreIntrinsic
        || SemanticExpressionWalk.All(statement).Any(item => item
            is SemanticExpression.Call
            or SemanticExpression.NewObject
            or SemanticExpression.NewArray
            or SemanticExpression.Lambda
            or SemanticExpression.Await
            or SemanticExpression.Dereference
            or SemanticExpression.AddressOf
            or SemanticExpression.RuntimeIntrinsic);

    private static bool TouchesStorage(SemanticStatement statement, SemanticExpression target)
    {
        if (statement is SemanticStatement.MemoryFence or SemanticStatement.StoreIntrinsic)
        {
            return true;
        }

        if (statement is SemanticStatement.Assign { Target: { } written }
            && (written is SemanticExpression.Dereference || OverlapsStorage(written, target)))
        {
            return true;
        }

        return SemanticExpressionWalk.All(statement).Any(item =>
            item is SemanticExpression.Dereference || OverlapsStorage(item, target));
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
                first.Key == second.Key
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

    /// <summary>
    /// 只在寄存器上算的表达式：局部、形参、常量，以及它们之间的运算。读字段、读数组、
    /// 调用、分配、可能抛出的转型与自增自减都不算——那些依赖堆的状态或改变异常顺序。
    /// </summary>
    private static bool IsRegisterPure(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local or SemanticExpression.Parameter
            or SemanticExpression.Constant => true,
        // 整数除法与取余会抛，越过一次可能抛的语句就改变了先抛哪个。
        SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" } binary =>
            binary.Type is TypeConstraint.Float
            && IsRegisterPure(binary.Left)
            && IsRegisterPure(binary.Right),
        SemanticExpression.Binary binary =>
            IsRegisterPure(binary.Left) && IsRegisterPure(binary.Right),
        SemanticExpression.Unary unary =>
            unary.Operator is not ("++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "cast" or "unbox")
            && IsRegisterPure(unary.Operand),
        _ => false
    };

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
