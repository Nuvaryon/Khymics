using System.Collections.Generic;
using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ClassInitGuardFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 折掉类初始化守卫。
///
/// 每次访问静态成员前，il2cpp 生成的代码都会先确认那个类初始化过（形状见 libil2cpp
/// <c>Class::Init</c> 的内联快路径，判的是 <c>Il2CppClass</c> 里的
/// <c>initialized_and_no_error</c> 位）：
///
/// <code>
/// if (klass->initialized_and_no_error) { p = klass; }
/// else                                 { p = il2cpp_codegen_initialize_runtime_class(klass); }
/// </code>
///
/// 源码里没有这个分支，它是运行期簿记。照实翻出来，每一次静态字段访问都要先摆一个
/// <c>if/else</c>，语料里 707 个方法都是这样开头的。
///
/// 折的方向是「按已初始化那条走」——二进制自己在类初始化后就走这条，所以它是程序真实
/// 会走的路径，不是我们编出来的。判据全是结构性的，不写死任何偏移：
///
/// 1. 条件是「读某个指针加常量偏移处的值，测最低位」；
/// 2. 未初始化那侧只有一次目标没解出来的调用；实参是守卫测的那个指针，或者实参表
///    是空的（klass 已经出现在那次 load 里，ABI 没把同一个指针再记进
///    <c>call.unknown</c>）；
/// 3. 另一侧只有拷贝；
/// 4. 两侧汇到同一处。
///
/// 第 2 条是关键：源码里的 <c>if</c> 不会长成「测 p 某个固定偏移上的位，一侧拿 p 调一个
/// 认不出名字的函数」。位偏移具体是多少随 Unity 版本变，所以判据只认这个形状。
///
/// 共享泛型还有 <c>InitRgctxFromCodegen</c>：测 <c>method-&gt;rgctx_data</c> 是否
/// 为空。隐藏 <c>MethodInfo*</c> 没绑上时基址是未绑定 live-in，未就绪侧是
/// <c>call.unknown(metadata.method:…)</c>。这同样不是源码分支。
/// </summary>
public static class ClassInitGuardFolding
{
    /// <summary>
    /// 未就绪侧以 <c>return</c> 结束、没有汇合块时的哨兵。不能用负数块号当「没找到」，
    /// 否则方法末尾的 <c>if (!ready) Init(klass); return;</c> 永远折不掉。
    /// </summary>
    private const int TerminalJoin = int.MinValue;

    /// <summary>
    /// 未就绪侧在 <c>Class::Init</c> / <c>new T()</c> 之后还跟着用户语句。
    /// codegen 把用户代码复制到冷路径；折向已就绪侧。
    /// </summary>
    private const int InitThenBody = int.MaxValue;

    private const int MaximumRounds = 32;

    /// <summary>
    /// 完全共享的泛型代码每取一个 RGCTX 槽就确认一次所属类初始化过，一个方法里一连串守卫测的是同一个类、同一个标志局部。
    /// 后一道守卫读的标志在前一道的两臂上各有一次赋值（未就绪侧调完初始化重读了一遍），前一道折掉、只剩一条来路之后才认得出：
    /// 一趟只折得动一道，折到不动为止。只折一趟的话 15 个类型形参的方法要等流水线后面八九次调用才折完，
    /// 中间依赖 RGCTX 槽的趟（sizeof(T)、按 T 开的栈块）全都错过了。
    /// </summary>
    public static ClassInitGuardFoldingResult Apply(SemanticMethod method, IStaticFieldLookup? layout = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;
        for (var round = 0; round < MaximumRounds; round++)
        {
            var once = ApplyOnce(method, layout);
            if (once.Folded == 0)
            {
                break;
            }

            folded += once.Folded;
            method = once.Method;
        }

        return new ClassInitGuardFoldingResult(method, folded);
    }

    private static ClassInitGuardFoldingResult ApplyOnce(SemanticMethod method, IStaticFieldLookup? layout)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method);
        var definitions = SemanticDefinitions.Collect(method);
        var from = PredecessorLists(method);
        BindCopiedDataPages(method, definitions);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var finishedFlags = new List<(long Page, long Offset)>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault()
                is not SemanticStatement.ConditionalBranch branch
                || !TryReadBitGuard(
                    branch,
                    definitions,
                    block,
                    out var guarded,
                    out var ready,
                    out var subject,
                    out var klassHint,
                    local => ReachingAssignment(blocks, from, block.Id, local),
                    layout))
            {
                continue;
            }

            TryConstantPageSlot(branch.Condition, definitions, out var pageBase, out var flagOffset);
            var guardBlockInitializes = GuardBlockAlreadyInitialized(block, definitions, subject);
            var rereads = SubjectRereads(block, definitions, subject);
            var initializes = IsInitializerCall(
                blocks,
                predecessors,
                definitions,
                guarded,
                subject,
                out var join,
                klassHint: klassHint,
                pageBase: pageBase,
                rereads: rereads);
            if (!initializes
                && guardBlockInitializes
                && IsTrivialSide(blocks, predecessors, guarded, ready))
            {
                // 初始化调用已经**提到守卫块里**：守卫测的那一位就是那次调用的结果，
                // 未就绪侧只剩一句拷贝 + goto。il2cpp 对字符串字面量 / 泛型元数据的
                // 惰性槽就是这样（实测 `GameManager::LocalizeSlingshotUpgradeName`：
                // `x0 = Empty(); x8 = load(x0 + 309); if ((x8 & 1) == 0) …`，
                // 冷路径是 `x0 = x0; goto …`）。判据要三条一起：本块调用喂出 subject、
                // 未就绪侧平凡、已就绪侧有用户体——只有编译器流水线会这样长。
                initializes = true;
                join = ready;
            }
            if (!initializes
                && pageBase is { } flagPage
                && IsCctorFlagStoreOnly(
                    blocks,
                    predecessors,
                    definitions,
                    guarded,
                    flagPage,
                    flagOffset,
                    out join))
            {
                initializes = true;
            }

            // 数据页上的 cctor 标志：初始化调用先被收掉，冷路径只剩它冲掉的
            // caller-saved 寄存器（未绑定的 SSA live-in）。源码没有这条分支。
            if (!initializes
                && pageBase is not null
                && IsClobberedFlagSide(blocks, predecessors, guarded, out join))
            {
                initializes = true;
            }

            // 类初始化调用已被先前的趟消除、只剩空分支 `if (typeof(T)->cctor_finished != 0) {}` 或两侧是完全相同的纯局部拷贝并汇到同一块：无任何副作用。
            if (!initializes
                && klassHint is { Length: > 0 }
                && (IsEmptyGoto(blocks, guarded, out var emptyJoin) && emptyJoin == ready
                    || AreIdenticalCopyOnlySides(blocks, guarded, ready, out emptyJoin)))
            {
                initializes = true;
                join = emptyJoin;
            }
            if (initializes && subject == 0 && join != TerminalJoin)
            {
                var seen = new HashSet<int> { guarded };
                while (join != ready && join != TerminalJoin && seen.Add(join))
                {
                    if (IsInitializerCall(
                        blocks,
                        predecessors,
                        definitions,
                        join,
                        subject,
                        out var next,
                        klassHint: klassHint,
                        pageBase: pageBase,
                        rereads: rereads))
                    {
                        join = next;
                        continue;
                    }

                    if (IsEmptyGoto(blocks, join, out var skip))
                    {
                        join = skip;
                        continue;
                    }

                    break;
                }
            }
            // 常见写法是 `if (!klass->cctor_finished) Class::Init(klass);` 然后直落：
            // 未就绪那侧跳进已就绪块，已就绪块本身就是汇合点，里面是随后的真代码。
            // 不能再要求已就绪侧「只有拷贝」——那是两侧各经 φ 边块再汇合的另一种形状。
            // 方法末尾则是 `if (!ready) Init(klass); return;`：两侧都返回，没有汇合块。
            var joined = initializes
                && (join == ready
                    || join == InitThenBody && HasUserBody(blocks, ready)
                    || join == TerminalJoin && IsTerminalReady(blocks, ready)
                    || join != TerminalJoin
                        && join != InitThenBody
                        && IsCopyOnly(blocks, predecessors, ready, join)
                    || join != TerminalJoin
                        && join != InitThenBody
                        && SameConvergence(blocks, join, ready));
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_GUARD") == "1")
            {
                Console.Error.WriteLine($"[guard] B{block.Id} v{subject} 未就绪 B{guarded} 已就绪 B{ready} 初始化 {initializes} 汇合 {joined}（B{join}） 条件 {SemanticDump.Expression(branch.Condition)} 被测 {DescribeSubject(method, subject)}");
            }

            if (!joined)
            {
                // 形状对上却没折，是这套判据里最值得追的一类；如实记下来，
                // 免得下一次又只能靠猜。
                method.Diagnostics.Info(
                    "SEM_CLASS_INIT_KEPT",
                    $"B{block.Id} 测的是 v{subject} 某个偏移上的位，但 B{guarded}（未就绪）"
                    + $"或 B{ready}（已就绪）不像类初始化守卫："
                    + (initializes
                        ? join == TerminalJoin
                            ? "未就绪那侧以 return 结束，已就绪侧不是同样的返回；"
                            : $"两侧不汇到一处（未就绪汇到 B{SemanticReachability.Converge(blocks, join)}"
                                + $"，已就绪汇到 B{ReadySide(blocks, ready)}）；"
                        : "未就绪那侧不是「只调一次初始化」；")
                    + Describe(blocks, predecessors, definitions, guarded, ready, subject));
                continue;
            }

            folded++;
            if (pageBase is { } page
                && SemanticConstants.TryInt64(page, out var pageValue)
                && IsMappedDataPage(pageValue))
            {
                finishedFlags.Add((pageValue, flagOffset));
            }

            rewritten[block.Id] = block with
            {
                Statements =
                [
                    .. block.Statements[..^1],
                    new SemanticStatement.Branch(ready, branch.Evidence)
                ]
            };
        }

        var rewrittenMethod = rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        if (finishedFlags.Count > 0)
        {
            rewrittenMethod = DropCctorFinishedStores(
                rewrittenMethod,
                finishedFlags,
                definitions,
                ref folded);
        }

        return folded == 0
            ? new ClassInitGuardFoldingResult(method, 0)
            : new ClassInitGuardFoldingResult(rewrittenMethod, folded);
    }

    /// <summary>
    /// 条件是不是「读 <paramref name="subject"/> 加常量偏移处的值，测最低位」。返回位为 0
    /// （还没初始化）走的块、位为 1（已就绪）走的块，以及被测的那个指针。
    /// </summary>
    private static bool TryReadBitGuard(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SemanticBlock block,
        out int guarded,
        out int ready,
        out int subject,
        out string? klassHint,
        Func<int, SemanticExpression?>? reaching = null,
        IStaticFieldLookup? layout = null)
    {
        guarded = 0;
        ready = 0;
        subject = 0;
        klassHint = null;
        if (branch.Condition is not SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } comparison
            || TryReadConstant(comparison.Right) != 0)
        {
            return false;
        }

        var loaded = Read(comparison.Left, definitions);
        // 取位写成 `(x & 1) != 0` 时 Left 是二元运算。未就绪侧常把同一局部再读一次
        // initialized 位，Collect 因此不记定义，Read 只能落到那个局部。必须拿剥开后
        // 的局部去本块里找赋值，不能把还带着 `& 1` 的比较式交给 SameBlockLoad。
        if (!TryBitLoad(loaded, definitions, out subject, layout))
        {
            var probe = loaded is SemanticExpression.Local ? loaded : comparison.Left;
            loaded = SameBlockLoad(block, probe, definitions)
                // 标志变量有两处定义：初次读和初始化之后的重读（webs 把两个 SSA 版本合成一个变量），Collect 不记它。
                // 守卫看到的是沿唯一前驱走回去最近的那一次。
                ?? (probe is SemanticExpression.Local flag && reaching?.Invoke(flag.Id) is { } reached ? Read(reached, definitions) : null);
            if (!TryBitLoad(loaded, definitions, out subject, layout))
            {
                return false;
            }
        }

        klassHint = TypeNameFrom(loaded, definitions);
        var readyIsTrue = comparison.Operator is "!=" or "ne";
        ready = readyIsTrue ? branch.TrueBlock : branch.FalseBlock;
        guarded = readyIsTrue ? branch.FalseBlock : branch.TrueBlock;
        return guarded != ready;
    }

    /// <summary>诊断用：被测的那颗局部按来源是什么（Origin 的定性）。</summary>
    private static string DescribeSubject(SemanticMethod method, int subject)
    {
        var local = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .FirstOrDefault(candidate => candidate.Id == subject);
        if (local is null)
        {
            return "（没有局部）";
        }

        var kind = Analysis.Origins.OriginScope.KindOf(local);
        return $"{SemanticDump.Expression(local)} 来源={(kind is { } known ? known.Runtime?.ToString() ?? (known.Object is { } key ? "对象:" + key.Name : known.Type?.GetType().Name ?? "不明:" + known.Reason) : "问不出")}";
    }

    private static bool TryBitLoad(
        SemanticExpression? expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int subject,
        IStaticFieldLookup? layout = null)
    {
        subject = 0;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments: var arguments
            }
            && name.StartsWith("load.", StringComparison.Ordinal)
            && TrySubject(arguments, definitions, out subject))
        {
            if (arguments.Length >= 2
                && layout is not null
                && SemanticConstants.TryInt64(arguments[1], out var disp)
                && (disp == layout.InterfaceOffsetsCountDisplacement
                    || disp == layout.InterfaceOffsetsDisplacement))
            {
                return false;
            }

            // CLR / libil2cpp 第一性原理不变量：已分配托管对象实例头部的 obj->klass（Origin == ObjectKlass）
            // 在对象分配前必定已完成 Class::Init，codegen 绝不会对实例的 obj->klass 发 cctor 守卫；
            // 对 obj->klass 常量偏移的判零（如 interface_offsets_count == 0）属于接口/虚派发快路径。
            if (!arguments.IsDefaultOrEmpty && IsInstanceObjectKlass(arguments[0], definitions))
            {
                return false;
            }

            return arguments.IsDefaultOrEmpty || !PointsIntoManagedData(arguments[0], definitions);
        }

        // TypeInfo / MethodInfo 被误收成 <c>array.get(typeof(T), 24)</c> /
        // <c>array.get(Empty`1, 3)</c>：下标其实是运行时域
        // （cctor_finished=224、rgctx_data=56），不是用户数组。
        return expression is SemanticExpression.ArrayElement element
            && TrySubject([element.Array], definitions, out subject)
            && !IsInstanceObjectKlass(element.Array, definitions)
            && !PointsIntoManagedData(element.Array, definitions);
    }

    private static bool IsInstanceObjectKlass(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (Analysis.Origins.OriginScope.KindOf(address)?.Runtime == Analysis.Origins.RuntimeKind.ObjectKlass)
        {
            return true;
        }

        var deref = SemanticDefinitions.Deref(address, definitions);
        if (Analysis.Origins.OriginScope.KindOf(deref)?.Runtime == Analysis.Origins.RuntimeKind.ObjectKlass)
        {
            return true;
        }

        return deref is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: var loadArgs
            }
            && (loadArgs.Length == 1
                || loadArgs.Length == 2 && SemanticConstants.TryInt64(loadArgs[1], out var zero) && zero == 0)
            && PointsIntoManagedData(loadArgs[0], definitions);
    }

    /// <summary>
    /// 这个地址指进的是托管数据：对象的字段、数组的元素、静态字段块、一颗值类型的值。
    ///
    /// 运行时簿记（类的初始化位、rgctx 槽、惰性元数据槽）只放在运行时结构里——<c>Il2CppClass</c>、<c>MethodInfo</c>、rgctx、
    /// 元数据的数据页；托管数据里没有。所以一条分支测的那次读若落在托管数据里，它测的就是用户的数据，不论两侧长得多像
    /// 「没就绪就调一次初始化」：<c>if (arr[i] == null) arr[i] = new T();</c> 的未就绪侧正好是「new T() 之后跟着用户语句」，
    /// 以前会被当成守卫折掉，整段循环体无声无息地没了。
    ///
    /// 身份先问来源（Origin 对地址的根的定性）；来源说不出时，基址是一处存储（局部、形参、字段、元素）而且语义层已经把它
    /// 定成了具名的托管引用，就按那个类型。元数据结点（typeof、metadata.*，含经单定义局部暂存的 typeof(T)）不是存储，不在此列。
    /// </summary>
    private static bool PointsIntoManagedData(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (IsTypeOrMethodUsage(address, definitions))
        {
            return false;
        }

        if (Analysis.Origins.OriginScope.ContainerOf(address) is { IsKnown: true } container)
        {
            return container.Runtime is Analysis.Origins.RuntimeKind.StaticStorage or Analysis.Origins.RuntimeKind.ValuePointer
                || container.Runtime is null && container.Type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } } or TypeConstraint.ManagedValue;
        }

        return address switch
        {
            SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } sum =>
                PointsIntoManagedData(sum.Left, definitions) || PointsIntoManagedData(sum.Right, definitions),
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement =>
                address.Type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } },
            _ => false
        };
    }

    private static SemanticExpression? SameBlockLoad(
        SemanticBlock block,
        SemanticExpression compared,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (compared is not SemanticExpression.Local local)
        {
            return null;
        }

        for (var index = block.Statements.Length - 2; index >= 0; index--)
        {
            if (block.Statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign
                && target.Id == local.Id)
            {
                return Read(assign.Value, definitions);
            }
        }

        return null;
    }

    /// <summary>只含一条 <c>goto</c> 的边块，InitRgctx 拆块之后常拿它串起来。</summary>
    private static bool IsEmptyGoto(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int id,
        out int target)
    {
        target = -1;
        return blocks.TryGetValue(id, out var block)
            && block.Statements.Length == 1
            && block.Statements[0] is SemanticStatement.Branch jump
            && (target = jump.TargetBlock) >= 0;
    }

    /// <summary>
    /// 守卫两侧都是纯局部/常量拷贝且语句逐条完全相同、并跳往同一个汇合块（例如未就绪侧的初始化调用已被前序趟删掉，
    /// 两侧只剩 φ 出 SSA 留下的相同边拷贝）：不论条件真假，可观察行为完全等价。
    /// </summary>
    private static bool AreIdenticalCopyOnlySides(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int leftId,
        int rightId,
        out int target)
    {
        target = -1;
        if (leftId == rightId
            || !blocks.TryGetValue(leftId, out var left)
            || !blocks.TryGetValue(rightId, out var right)
            || left.Statements.Length != right.Statements.Length
            || left.Statements.Length == 0
            || left.Statements[^1] is not SemanticStatement.Branch leftJump
            || right.Statements[^1] is not SemanticStatement.Branch rightJump
            || leftJump.TargetBlock != rightJump.TargetBlock)
        {
            return false;
        }

        for (var index = 0; index < left.Statements.Length - 1; index++)
        {
            if (left.Statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local leftTarget,
                    Value: SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                } leftAssign
                || right.Statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local rightTarget,
                    Value: SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                } rightAssign
                || leftTarget.Id != rightTarget.Id
                || !SemanticDefinitions.StructurallyEqual(leftAssign.Value, rightAssign.Value))
            {
                return false;
            }
        }

        target = leftJump.TargetBlock;
        return true;
    }

    /// <summary>
    /// 已就绪侧也有用户语句，不是 φ 拷贝 / 空 goto。这时未就绪侧多出来的
    /// <c>new T()</c> 只是 Class::Init，后面的用户代码是冷路径复制。
    /// </summary>
    private static bool HasUserBody(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int ready)
    {
        if (!blocks.TryGetValue(ready, out var block) || block.Statements.IsDefaultOrEmpty)
        {
            return false;
        }

        if (IsEmptyGoto(blocks, ready, out _))
        {
            return false;
        }

        if (block.Statements[^1] is SemanticStatement.Return
            && block.Statements.Length == 1)
        {
            return false;
        }

        return block.Statements[^1] is not SemanticStatement.Branch
            || !block.Statements[..^1].All(
                statement => statement is SemanticStatement.Assign
                {
                    Value: SemanticExpression.Local
                });
    }

    /// <summary>
    /// 已就绪侧同样落到 <c>return</c>（可经空 goto）。方法末尾的类初始化没有汇合块。
    /// </summary>
    private static bool IsTerminalReady(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int id)
    {
        var current = id;
        var seen = new HashSet<int>();
        while (seen.Add(current) && IsEmptyGoto(blocks, current, out var next))
        {
            current = next;
        }

        return blocks.TryGetValue(current, out var block)
            && block.Statements.Length >= 1
            && block.Statements[^1] is SemanticStatement.Return
            && block.Statements[..^1].All(
                statement => statement is SemanticStatement.Assign
                {
                    Value: SemanticExpression.Local
                });
    }

    /// <summary>
    /// 访存地址里唯一的那个局部就是被测的指针，其余部分必须都是常量——位在结构体里的偏移
    /// 随版本变，但它一定是个常量。
    /// </summary>
    private static bool TrySubject(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int subject)
    {
        subject = 0;
        var found = false;
        foreach (var local in arguments.SelectMany(
            argument => Roots(argument, definitions, [])))
        {
            if (local < 0)
            {
                return false;
            }

            if (found && local != subject)
            {
                return false;
            }

            subject = local;
            found = true;
        }

        // 没有局部根：基址是未绑定的 MethodInfo* / 常量。共享泛型的隐藏
        // `const MethodInfo* method` 没绑上时，`load.unknown(default, rgctx_data)`
        // 就是这个形状（libil2cpp `InitRgctxFromCodegen`）。
        return found || !arguments.IsDefaultOrEmpty;
    }

    /// <summary>
    /// 剥掉整数宽窄转换与单比特位掩码（如 <c>initialized_and_no_error</c> 的 <c>&amp; 1</c> 或 Unity 2020 <c>cctor_finished</c> 的 <c>&amp; 4</c>），
    /// 落到真正那次标志读上。
    /// </summary>
    private static SemanticExpression Read(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        static SemanticExpression PeelIntegerConversions(
            SemanticExpression current,
            IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            var seen = new HashSet<int>();
            while (true)
            {
                if (current is SemanticExpression.Local loc
                    && seen.Add(loc.Id)
                    && defs.TryGetValue(loc.Id, out var rhs))
                {
                    current = rhs;
                    continue;
                }

                if (current is SemanticExpression.Unary
                    {
                        Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "uint_convert" or "int_convert",
                        Operand: var inner
                    })
                {
                    current = inner;
                    continue;
                }

                return current;
            }
        }

        var value = PeelIntegerConversions(expression, definitions);
        return value is SemanticExpression.Binary { Operator: "&" } masked
            && TryReadConstant(masked.Right) is > 0 and var mask
            && (mask & (mask - 1)) == 0
            ? PeelIntegerConversions(masked.Left, definitions)
            : value;
    }

    /// <summary>
    /// 地址表达式落到的那个根局部。
    ///
    /// 地址往往是先算进一个临时局部再读的（<c>t = klass + 偏移; load(t)</c>），所以要顺着
    /// 定义往回走，把加常量这一层剥掉。常量与加减之外的任何形状都记一个哨兵，让判据落空。
    /// </summary>
    private static IEnumerable<int> Roots(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> visited)
    {
        switch (expression)
        {
            case SemanticExpression.Local local:
                if (definitions.TryGetValue(local.Id, out var definition)
                    && visited.Add(local.Id))
                {
                    if (IsTypeOrMethodUsage(definition, definitions))
                    {
                        break;
                    }

                    if (definition is SemanticExpression.Local
                        or SemanticExpression.Binary
                        {
                            Operator: "+" or "add" or "-" or "sub"
                        })
                    {
                        foreach (var root in Roots(definition, definitions, visited))
                        {
                            yield return root;
                        }

                        break;
                    }
                }

                yield return local.Id;
                break;
            case SemanticExpression.Constant:
            case SemanticExpression.Unknown:
                break;
            // TypeInfo / MethodInfo 槽是常量地址，不是 klass 局部。
            // `if (typeof(T)->cctor_finished == null) new T()` 没有 vKlass。
            case SemanticExpression.RuntimeIntrinsic { Name: var name }
                when name.StartsWith("metadata.", StringComparison.Ordinal)
                    || name.StartsWith("runtime.methodinfo", StringComparison.Ordinal)
                    || name.StartsWith("got.", StringComparison.Ordinal)
                    || name.StartsWith("typeof:", StringComparison.Ordinal):
                break;
            case SemanticExpression.RuntimeIntrinsic { Name: var loadName } load
                when loadName.StartsWith("load.", StringComparison.Ordinal)
                    && load.Arguments.Length >= 1:
                foreach (var root in Roots(load.Arguments[0], definitions, visited))
                {
                    yield return root;
                }

                break;
            case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary:
                foreach (var root in Roots(binary.Left, definitions, visited)
                    .Concat(Roots(binary.Right, definitions, visited)))
                {
                    yield return root;
                }

                break;
            case SemanticExpression.ArrayElement element:
                foreach (var root in Roots(element.Array, definitions, visited))
                {
                    yield return root;
                }

                break;
            default:
                // 认不出的形状：给两个互不相等的哨兵，TrySubject 一定失败。
                yield return -1;
                yield return -2;
                break;
        }
    }

    /// <summary>
    /// 未初始化那一侧：只有一次目标没解出来的调用，实参正好是被测的那个指针。
    /// </summary>
    private static bool IsInitializerCall(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int id,
        int subject,
        out int join,
        string? klassHint = null,
        SemanticExpression? pageBase = null,
        IReadOnlySet<int>? rereads = null) =>
        IsInitializerCall(
            blocks,
            predecessors,
            definitions,
            id,
            subject,
            out join,
            [],
            klassHint,
            pageBase,
            rereads);

    private static bool IsInitializerCall(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int id,
        int subject,
        out int join,
        HashSet<int> visiting,
        string? klassHint = null,
        SemanticExpression? pageBase = null,
        IReadOnlySet<int>? rereads = null)
    {
        join = -1;
        // Class::Init 本身会抛，所以这块常带着 LSDA 异常边。异常边不是源码控制流，
        // 不能因此把守卫整段留下。
        if (!visiting.Add(id)
            || predecessors.GetValueOrDefault(id, 0) != 1
            || !blocks.TryGetValue(id, out var block))
        {
            return false;
        }

        var calls = 0;
        var nested = false;
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Assign assign
                    when IsInitializerOf(assign.Value, definitions, subject, klassHint, rereads):
                    calls++;
                    break;
                case SemanticStatement.Expression expression
                    when IsInitializerOf(expression.Value, definitions, subject, klassHint, rereads):
                    calls++;
                    break;
                // 常量数据页上的 cctor_finished：未就绪侧经常只剩一次
                // load.unknown(page, otherOff)，是 Class::Init / TypeInfo 被收成
                // 访存。结果丢掉，源码里的 if 不会长成「测同一页某个偏移是不是
                // 空，一侧再读同一页另一个偏移、结果不用」。
                case SemanticStatement.Expression expression
                    when pageBase is { } page
                        && IsLoadFromConstantPage(expression.Value, page, definitions):
                    calls++;
                    break;
                // 拷贝是 SSA 记账，随它去。
                case SemanticStatement.Assign { Value: SemanticExpression.Local }:
                    break;
                case SemanticStatement.Assign assign when IsRead(assign.Value):
                    break;
                // 按 ABI，调用会破坏 caller-saved 寄存器，跨这次调用的 φ 拷贝因此是未定义的。
                // 折向已就绪那侧时这条路整段消失，这些赋值本来就不带信息。
                case SemanticStatement.Assign { Value: SemanticExpression.Unknown }:
                    break;
                // 调用会破坏 v0..v7，il2cpp 常在 Class::Init 前把还活着的 HFA 分量
                // 或 try/finally 状态槽（经 StackSlotAnalysis 提升后成为局部常量赋值）溅到栈上。
                // 那是 ABI / 异常处理记账，不是未就绪路径上的程序逻辑。
                case SemanticStatement.StoreIntrinsic:
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Constant }:
                    break;
                case SemanticStatement.ConditionalBranch branch
                    when TryReadBitGuard(
                        branch,
                        definitions,
                        block,
                        out var nestedGuarded,
                        out var nestedReady,
                        out var nestedSubject,
                        out var nestedHint)
                    && (subject == 0 || nestedSubject == 0 || nestedSubject == subject)
                    && IsInitializerCall(
                        blocks,
                        predecessors,
                        definitions,
                        nestedGuarded,
                        nestedSubject == 0 ? subject : nestedSubject,
                        out var nestedJoin,
                        visiting,
                        nestedHint ?? klassHint,
                        pageBase,
                        nestedSubject == 0 || nestedSubject == subject ? rereads : null)
                    && (nestedJoin == nestedReady
                        || nestedJoin == InitThenBody
                        || IsCopyOnly(blocks, predecessors, nestedReady, nestedJoin)):
                    join = nestedReady;
                    nested = true;
                    break;
                case SemanticStatement.Branch jump:
                    join = jump.TargetBlock;
                    break;
                case SemanticStatement.Return returned:
                    // 方法末尾：`if (!ready) Init(klass); return;`。外提的小函数里初始化是尾调用（`b Class::Init`）：
                    // `return Init(klass)`，结果就是 klass，和已就绪侧返回的是同一个指针。
                    if (returned.Value is { } tail && IsInitializerOf(tail, definitions, subject, klassHint, rereads))
                    {
                        calls++;
                    }

                    join = TerminalJoin;
                    break;
                default:
                    // Class::Init 之后接着用户 if / 赋值：冷路径复制了用户代码。
                    if (calls >= 1 || nested)
                    {
                        join = InitThenBody;
                        return true;
                    }

                    return false;
            }
        }

        if (join == InitThenBody)
        {
            return calls >= 1 || nested;
        }

        if (join == TerminalJoin)
        {
            return subject == 0
                ? calls >= 1 || nested
                : calls == 1 && !nested;
        }

        if (join < 0)
        {
            return false;
        }

        // 初始化调用切了块：调用冲掉了寄存器，下一块从元数据槽位重读类指针和标志位（`klass = method->klass; flag = klass->bits`）。
        // 那一块只有这一个前驱、只有重读和拷贝时仍是未就绪侧——槽位里还是同一个指针（见 IsRead）。
        for (var hop = 0;
            hop < 4
                && (calls >= 1 || nested)
                && join != id
                && predecessors.GetValueOrDefault(join, 0) == 1
                && blocks.TryGetValue(join, out var reload)
                && reload.Statements is [_, .., SemanticStatement.Branch onward]
                && reload.Statements[..^1].All(statement => statement is SemanticStatement.Assign { Value: var reread } && (reread is SemanticExpression.Local || IsRead(reread)));
            hop++)
        {
            join = onward.TargetBlock;
        }

        // clang 把同一个类的几处冷路径尾部合并成一块：各未就绪侧只把 klass 拷进约定的寄存器、跳进共用的
        // `klass = Class::Init(klass); goto 续`。共用块有多个前驱，跟进去只认这条路：它的初始化调用收的正是本侧
        // 拷进去的那个指针。
        if (subject != 0
            && calls == 0
            && !nested
            && SharedInitializer(blocks, block, join, subject, out var continuation))
        {
            join = continuation;
            return true;
        }

        // 指针还在时维持「只调一次初始化」：两次 call.unknown(同一 klass) 是源码里
        // 真有的分支。MethodInfo* 丢失时（subject == 0），未就绪侧常连续 InitRgctx
        // 几个共享方法，再套一层同类守卫，都是运行期簿记。
        return subject == 0
            ? calls >= 1 || nested
            : calls == 1 && !nested;
    }

    /// <summary>
    /// 一次没解出目标的调用，头一个实参正好是被测的那个指针。<c>Class::Init</c> 收的就是它，
    /// 而源码里的 <c>if</c> 不会长成这样。
    ///
    /// 只看头一个实参：调用点的实参个数是按 ABI 猜的（哪些寄存器在调用前被写过），寄存器
    /// 里凑巧还活着别的值时会多猜出几个，多出来的不该让这条判据落空。
    ///
    /// Unity 的 <c>Object.op_Inequality</c> 前奏常把 <c>Class::Init(typeof(Object))</c>
    /// 收成 <c>new Object()</c>：cctor 跑在那个类型上。类型名对得上才认，免得把真
    /// <c>if (!ready) x = new Foo()</c> 折掉。
    /// </summary>
    /// <summary>
    /// 未就绪块 <paramref name="cold"/> 跳进的 <paramref name="shared"/> 是尾部合并出来的初始化块：只有拷贝、一次
    /// 初始化调用（头一个实参是这条路上从 <paramref name="subject"/> 拷过去、途中没被改写的局部），再直跳到
    /// <paramref name="continuation"/>。
    /// </summary>
    private static bool SharedInitializer(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticBlock cold,
        int shared,
        int subject,
        out int continuation)
    {
        continuation = -1;
        if (shared == cold.Id || !blocks.TryGetValue(shared, out var block))
        {
            return false;
        }

        var holders = new HashSet<int> { subject };
        foreach (var statement in cold.Statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                TrackHolder(holders, target, assign.Value);
            }
        }

        var initialized = false;
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic call } assign
                    when !initialized && IsHolderInitializer(call, holders):
                    initialized = true;
                    if (assign.Target is SemanticExpression.Local result)
                    {
                        holders.Remove(result.Id);
                    }

                    break;
                case SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic call }
                    when !initialized && IsHolderInitializer(call, holders):
                    initialized = true;
                    break;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.Local or SemanticExpression.Unknown
                } assign:
                    TrackHolder(holders, target, assign.Value);
                    break;
                case SemanticStatement.StoreIntrinsic:
                    break;
                case SemanticStatement.Branch jump when initialized:
                    continuation = jump.TargetBlock;
                    return continuation != shared && continuation != cold.Id;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>拷贝自持有者的局部也持有被测指针；被别的值改写就不再持有。</summary>
    private static void TrackHolder(HashSet<int> holders, SemanticExpression.Local target, SemanticExpression value)
    {
        if (value is SemanticExpression.Local source && holders.Contains(source.Id))
        {
            holders.Add(target.Id);
        }
        else
        {
            holders.Remove(target.Id);
        }
    }

    private static bool IsHolderInitializer(SemanticExpression.RuntimeIntrinsic call, HashSet<int> holders) =>
        call.Name is "call.unknown" or "call.indirect"
        && !IsAnotherProtocol(call)
        && (call.Arguments.Length == 0
            || call.Arguments[0] is SemanticExpression.Local { Id: var argument } && holders.Contains(argument));

    /// <summary>
    /// 全程序 helper 识别已经按调用协议认出来、而且不是初始化那一族的调用（接口 / 虚方法查槽、装箱、类型检查、写屏障、抛异常……）：
    /// 它做的是别的事，不是 <c>Class::Init</c>。「没解出目标的调用」这条判据只该落在真的没认出来的调用上——
    /// 内联的接口查找里 <c>if (klass-&gt;interface_offsets_count == 0) GetInterfaceInvokeDataFromVTableSlowPath(obj, itf, slot)</c>
    /// 也是「测 klass 某个偏移是不是 0、一侧只调一次 helper」，以前被当成守卫折向扫描那一侧。
    /// </summary>
    /// <summary>
    /// 守卫块里与被测指针读同一个地址、两次读之间没有调用也没有写的其他局部：两次读出的是同一个指针。
    /// 共享泛型把 <c>&amp;method-&gt;klass</c> 留在写回的基址寄存器里时，每次用 klass 都重读一遍（<c>ldr x0, [x19]</c>），
    /// 守卫测的是一次读、未就绪侧交给 <c>InitFromCodegenSlow</c> 的是另一次（UIElements <c>PointerEventBase&lt;T&gt;.GetPooled</c>）。
    /// 只认单赋值的局部、只认本块里的两次读：到调用那里局部里还是这次读出的值。
    /// </summary>
    private static HashSet<int>? SubjectRereads(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int subject)
    {
        if (subject == 0
            || !definitions.TryGetValue(subject, out var tested)
            || tested is not SemanticExpression.RuntimeIntrinsic { Name: var name }
            || !name.StartsWith("load.", StringComparison.Ordinal))
        {
            return null;
        }

        var statements = block.Statements;
        var at = -1;
        for (var index = 0; index < statements.Length; index++)
        {
            if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } && id == subject)
            {
                at = index;
                break;
            }
        }

        if (at < 0)
        {
            return null;
        }

        HashSet<int>? found = null;
        for (var index = 0; index < statements.Length; index++)
        {
            if (index == at
                || statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local reread }
                || reread.Id == subject
                || !definitions.TryGetValue(reread.Id, out var defined)
                || !SemanticDefinitions.StructurallyEqual(defined, tested))
            {
                continue;
            }

            var (from, to) = index < at ? (index, at) : (at, index);
            var quiet = true;
            for (var between = from + 1; between < to && quiet; between++)
            {
                quiet = statements[between] is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                    && SemanticExpressionWalk.All(value).All(IsQuietNode);
            }

            if (quiet)
            {
                (found ??= []).Add(reread.Id);
            }
        }

        return found;
    }

    /// <summary>不调用、不写内存、不分配的结点：局部、常量、算术、读。</summary>
    private static bool IsQuietNode(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Unknown => true,
            SemanticExpression.Binary or SemanticExpression.Unary => true,
            SemanticExpression.Field or SemanticExpression.ArrayElement => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.StartsWith("load.", StringComparison.Ordinal)
                || name.StartsWith("metadata.", StringComparison.Ordinal)
                || name is "runtime.methodinfo" or "cselect" or "ssa.select",
            _ => false
        };

    private static bool IsAnotherProtocol(SemanticExpression.RuntimeIntrinsic call) =>
        call.Operation is { } operation
        && operation is not (RuntimeOperation.ClassInit or RuntimeOperation.TypeInit or RuntimeOperation.MetadataInit or RuntimeOperation.Rgctx);

    private static bool IsInitializerOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int subject,
        string? klassHint = null,
        IReadOnlySet<int>? rereads = null)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && intrinsic.Name.StartsWith("call.", StringComparison.Ordinal))
        {
            if (IsAnotherProtocol(intrinsic))
            {
                return false;
            }

            // codegen 是 `if (!klass->cctor_finished_or_no_cctor) ClassInit(klass)`。
            // klass 已经在守卫的那次 load 里，调用点的实参表经常是空的——ABI 没把
            // 同一个指针再记进 call.unknown。源码里的 if 不会长成「测某个常量偏移
            // 是不是 0，一侧再调一次没名字、也没实参的函数」。
            if (intrinsic.Arguments.Length == 0)
            {
                return intrinsic.Name is "call.unknown" or "call.indirect";
            }

            // 被测指针直接来自元数据槽（没有局部根）时，Class::Init 的实参在
            // ABI 猜测下经常带着还活着的形参残留，klass 不再是第一个实参；但
            // codegen 调用必带隐藏 MethodInfo*（runtime.methodinfo / metadata
            // usage），源码 if 写不出这种调用。任意实参位对上就认。
            if (subject == 0
                && intrinsic.Arguments.Any(
                    argument => IsTypeOrMethodUsage(argument, definitions)))
            {
                return true;
            }

            if (IsTypeOrMethodUsage(intrinsic.Arguments[0], definitions)
                && SubjectLoadedFrom(
                    subject,
                    intrinsic.Arguments[0],
                    definitions))
            {
                return true;
            }

            var roots = Roots(intrinsic.Arguments[0], definitions, []).ToArray();
            if (roots is [var root] && (root == subject || rereads?.Contains(root) == true) && subject != 0)
            {
                return true;
            }

            return subject == 0 && roots.Length == 0;
        }

        return expression is SemanticExpression.NewObject created
            && (TypeNameOf(subject, definitions) ?? klassHint) is { Length: > 0 } typeName
            && TypeNameMatches(created.ObjectType, typeName);
    }

    private static string? TypeNameFrom(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.ArrayElement element)
        {
            current = SemanticDefinitions.Deref(element.Array, definitions);
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments.Length: >= 1
            } load
            && name.StartsWith("load.", StringComparison.Ordinal))
        {
            current = SemanticDefinitions.Deref(load.Arguments[0], definitions);
        }

        // 地址表达式里指针加上常量偏移（如 `309 + metadata.type:System.EmptyArray`1()`）：剥掉常量偏移再看基址类型。
        while (current is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub", Left: var left, Right: var right })
        {
            if (SemanticConstants.TryInt64(left, out _))
            {
                current = SemanticDefinitions.Deref(right, definitions);
            }
            else if (SemanticConstants.TryInt64(right, out _))
            {
                current = SemanticDefinitions.Deref(left, definitions);
            }
            else
            {
                break;
            }
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: var usage })
        {
            const string typeofPrefix = "typeof:";
            const string typePrefix = "metadata.type:";
            if (usage.StartsWith(typeofPrefix, StringComparison.Ordinal))
            {
                return usage[typeofPrefix.Length..];
            }

            if (usage.StartsWith(typePrefix, StringComparison.Ordinal))
            {
                return usage[typePrefix.Length..];
            }
        }

        return current.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key.Name,
            TypeConstraint.ManagedValue { Type: { } key } => key.Name,
            _ => null
        };
    }

    private static string? TypeNameOf(
        int subject,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!definitions.TryGetValue(subject, out var value))
        {
            return null;
        }

        return TypeNameFrom(value, definitions);
    }

    private static bool IsTypeOrMethodUsage(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("metadata.candidate:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal));
    }

    /// <summary>
    /// 共享泛型测的是 <c>method-&gt;klass-&gt;initialized_and_no_error</c>，未就绪侧却把
    /// <c>MethodInfo*</c> 交给 <c>Class::Init</c> / <c>InitRgctxFromCodegen</c>
    /// （libil2cpp 里两条入口都收 <c>const MethodInfo*</c>）。位偏移随版本变，
    /// 但这条「从 MethodInfo 读出被测指针」的形状是源码约定。
    /// </summary>
    private static bool SubjectLoadedFrom(
        int subject,
        SemanticExpression source,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (subject == 0 || !definitions.TryGetValue(subject, out var defined))
        {
            return false;
        }

        var loaded = SemanticDefinitions.Deref(defined, definitions);

        // 被测指针本身就是类型用法（`x0 = metadata.type:T(…)`，守卫读的是它的 cctor 标志），冷路径的 Class::Init
        // 收的是另一个局部、定义是同一个用法：同一个 klass。
        if (IsTypeOrMethodUsage(loaded, definitions)
            && EqualUsage(loaded, SemanticDefinitions.Deref(source, definitions)))
        {
            return true;
        }

        if (loaded is not SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments.Length: >= 1
            } intrinsic
            || !name.StartsWith("load.", StringComparison.Ordinal))
        {
            return false;
        }

        var basis = SemanticDefinitions.Deref(intrinsic.Arguments[0], definitions);
        var origin = SemanticDefinitions.Deref(source, definitions);
        return EqualUsage(basis, origin);
    }

    private static bool EqualUsage(SemanticExpression left, SemanticExpression right)
    {
        if (left is SemanticExpression.Local leftLocal
            && right is SemanticExpression.Local rightLocal)
        {
            return leftLocal.Id == rightLocal.Id;
        }

        return left is SemanticExpression.RuntimeIntrinsic leftName
            && right is SemanticExpression.RuntimeIntrinsic rightName
            && string.Equals(leftName.Name, rightName.Name, StringComparison.Ordinal);
    }

    private static bool TypeNameMatches(TypeKey constructed, string usage)
    {
        if (string.IsNullOrEmpty(constructed.Name))
        {
            return false;
        }

        return usage.Contains(constructed.Name, StringComparison.Ordinal)
            || !string.IsNullOrEmpty(constructed.Namespace)
                && usage.Contains(
                    constructed.Namespace + "." + constructed.Name,
                    StringComparison.Ordinal);
    }

    /// <summary>
    /// 未就绪那侧初始化完往往会把类指针再读一遍（它原本就是从元数据槽位里读出来的），
    /// 初始化之后槽位里还是同一个指针，所以这次重读与已就绪侧的拷贝等价。
    /// </summary>
    private static bool IsRead(SemanticExpression expression) =>
        expression is SemanticExpression.ArrayElement
        || expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal));

    /// <summary>已就绪那一侧只许有拷贝，且跟另一侧汇到同一处。</summary>
    /// <summary>
    /// 守卫测的那颗值是不是**本块里一次调用的结果**（调用在守卫之前、同一块内）。
    /// il2cpp 把 <c>il2cpp_codegen_initialize_*</c> 提到块首、只留一位标记时就是这样。
    /// </summary>
    private static bool GuardBlockAlreadyInitialized(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int subject)
    {
        if (subject == 0)
        {
            return false;
        }

        for (var index = block.Statements.Length - 2; index >= 0; index--)
        {
            if (block.Statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                }
                || target.Id != subject)
            {
                continue;
            }

            var peeled = Read(value, definitions);
            if (IsCallLike(peeled))
            {
                // subject 本身就是那次调用的结果（调用把槽基址喂进 x0 之后又被读了一次）。
                return true;
            }

            // 或者读的是 `load(调用结果 + 偏移)`：调用产出槽基址，subject 是槽里的值。
            return peeled is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part"
                } load
                && load.Arguments.Length >= 1
                && IsCallLike(SemanticDefinitions.Deref(load.Arguments[0], definitions));
        }

        return false;
    }

    private static bool IsCallLike(SemanticExpression expression) =>
        expression is SemanticExpression.Call
            or SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect" };

    /// <summary>这一侧只有拷贝/空跳，没有用户语句——编译器生成的冷路径。</summary>
    private static bool IsTrivialSide(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> predecessors,
        int guarded,
        int ready)
    {
        if (!blocks.TryGetValue(guarded, out var block))
        {
            return false;
        }

        if (block.Statements.LastOrDefault() is SemanticStatement.Branch jump
            && jump.TargetBlock == ready)
        {
            return true;
        }

        return block.Statements.LastOrDefault() is SemanticStatement.Branch
            && block.Statements[..^1].All(statement => statement is SemanticStatement.Assign)
            && predecessors.GetValueOrDefault(guarded, 0) == 1;
    }

    private static bool IsCopyOnly(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> predecessors,
        int id,
        int join)
    {
        // 守卫落在 try 里时这一块也挂着异常后继（UniTask WhenAny 续延里 `try { result = awaiter.GetResult(); }` 前的 RGCTX 取方法）：
        // 只把局部 / 常数搬来搬去的块抛不出东西，异常边只是区域归属。
        if (predecessors.GetValueOrDefault(id, 0) != 1
            || !blocks.TryGetValue(id, out var block)
            || !block.ExceptionSuccessors.IsEmpty
                && !block.Statements[..^1].All(statement => statement is SemanticStatement.Assign { Value: SemanticExpression.Local or SemanticExpression.Constant }))
        {
            return false;
        }

        // 两侧各经一个只做拷贝的 φ 边块再汇合，所以比的是汇合点而不是直接后继。
        return block.Statements.LastOrDefault() is SemanticStatement.Branch jump
            && block.Statements[..^1].All(statement => statement is SemanticStatement.Assign)
            && SemanticReachability.Converge(blocks, jump.TargetBlock)
                == SemanticReachability.Converge(blocks, join);
    }

    /// <summary>
    /// 未就绪侧跳到汇合、已就绪侧只是空跳或同样落到那一点。
    /// <c>if (!cctor) { new T(); } 用户代码</c> 没有拷贝 φ。
    /// </summary>
    private static bool SameConvergence(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int left,
        int right) =>
        SemanticReachability.Converge(blocks, left)
        == SemanticReachability.Converge(blocks, right);

    /// <summary>已就绪那侧汇到哪；不以跳转结尾就报它自己，好在诊断里看出差别。</summary>
    private static int ReadySide(IReadOnlyDictionary<int, SemanticBlock> blocks, int ready) =>
        blocks.TryGetValue(ready, out var block)
        && block.Statements.LastOrDefault() is SemanticStatement.Branch jump
            ? SemanticReachability.Converge(blocks, jump.TargetBlock)
            : ready;

    private static string Describe(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int guarded,
        int ready,
        int subject)
    {
        var parts = new List<string>();
        foreach (var (id, label) in new[] { (guarded, "未就绪"), (ready, "已就绪") })
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                parts.Add($"B{id}({label}) 不在方法里");
                continue;
            }

            parts.Add(
                $"B{id}({label}) 前驱 {predecessors.GetValueOrDefault(id, 0)} 个，语句 ["
                + string.Join(
                    "; ",
                    block.Statements.Select(
                        statement => Render(statement, definitions, subject)))
                + "]");
        }

        return string.Join("，", parts);
    }

    private static string Render(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int subject) => statement switch
    {
        SemanticStatement.Assign { Target: SemanticExpression.Local target } assign =>
            $"v{target.Id} = {Render(assign.Value, definitions, subject)}",
        SemanticStatement.Assign assign => $"存 {Render(assign.Value, definitions, subject)}",
        SemanticStatement.Expression expression =>
            Render(expression.Value, definitions, subject),
        SemanticStatement.Branch jump => $"到 B{jump.TargetBlock}",
        SemanticStatement.ConditionalBranch => "条件分支",
        _ => statement.GetType().Name
    };

    private static string Render(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int subject) => expression switch
    {
        SemanticExpression.RuntimeIntrinsic intrinsic =>
            $"{intrinsic.Name}(实参根 "
            + string.Join(
                ",",
                intrinsic.Arguments.Select(
                    argument => string.Join("|", Roots(argument, definitions, []))))
            + $"；被测 v{subject})",
        SemanticExpression.Local local => $"v{local.Id}",
        SemanticExpression.Constant constant => $"{constant.Value}",
        SemanticExpression.Call call => $"调用 {call.DisplayName}",
        _ => expression.GetType().Name
    };

    private static ulong? TryReadConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant
            ? constant.Value switch
            {
                // 指针形状的读会与空引用比而不是与整数 0 比，是同一个测试。
                null => 0UL,
                long number => unchecked((ulong)number),
                int number => unchecked((ulong)number),
                ulong number => number,
                uint number => number,
                bool flag => flag ? 1UL : 0UL,
                _ => null
            }
            : null;

    private static Dictionary<int, List<int>> PredecessorLists(SemanticMethod method)
    {
        var lists = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!lists.TryGetValue(successor, out var list))
                {
                    lists[successor] = list = [];
                }

                list.Add(block.Id);
            }
        }

        return lists;
    }

    /// <summary>从 <paramref name="start"/> 块的分支之前往回、再沿唯一前驱往上，最近一次给 <paramref name="local"/> 的赋值。</summary>
    private static SemanticExpression? ReachingAssignment(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        int start,
        int local)
    {
        // 沿唯一前驱的链上找到的赋值就是唯一的到达定义，链有多长都一样：折掉的守卫每道留下三四个只有跳转 / 拷贝的块，
        // 一连串守卫（完全共享代码里每取一个 RGCTX 槽一道）的第四道离那次读标志已经不止八块。只防绕回来。
        var current = start;
        for (var visited = new HashSet<int>(); visited.Add(current) && blocks.TryGetValue(current, out var block);)
        {
            for (var index = block.Statements.Length - 1; index >= 0; index--)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } assign
                    && target == local)
                {
                    return assign.Value;
                }
            }

            if (!predecessors.TryGetValue(current, out var from) || from is not [var only])
            {
                return null;
            }

            current = only;
        }

        return null;
    }

    private static Dictionary<int, int> Predecessors(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                counts[successor] = counts.GetValueOrDefault(successor) + 1;
            }
        }

        return counts;
    }

    /// <summary>
    /// 映像里的数据页，不是小整数 / 枚举。klass 指针或 static_fields
    /// 被收成常量之后就是这个形状；位偏移随 Unity 版本变，页地址本身不写死。
    /// </summary>
    private static bool IsMappedDataPage(long address) =>
        address >= 0x10000;

    /// <summary>
    /// 同一枚数据页地址被抄进别的局部、又在循环里再赋一次时，全局定义是空的。
    /// 每次赋值都落到同一张页，就把它记成那张页。循环下标一类小整数不记。
    /// </summary>
    private static void BindCopiedDataPages(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> definitions)
    {
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign)
            {
                continue;
            }

            if (!assigns.TryGetValue(target.Id, out var values))
            {
                values = [];
                assigns[target.Id] = values;
            }

            values.Add(assign.Value);
        }

        foreach (var id in assigns.Keys)
        {
            if (definitions.ContainsKey(id))
            {
                continue;
            }

            SemanticExpression? page = null;
            if (TrySoleDataPage(id, assigns, definitions, [], ref page) && page is not null)
            {
                definitions[id] = page;
            }
        }
    }

    /// <summary>
    /// 沿着拷贝走。环里只要出现过同一张数据页、没有别的值，这一圈局部都是那张页。
    /// </summary>
    private static bool TrySoleDataPage(
        int id,
        IReadOnlyDictionary<int, List<SemanticExpression>> assigns,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> seen,
        ref SemanticExpression? page)
    {
        if (!seen.Add(id))
        {
            return true;
        }

        if (definitions.TryGetValue(id, out var defined))
        {
            return AcceptDataPage(defined, assigns, definitions, seen, ref page);
        }

        if (!assigns.TryGetValue(id, out var values))
        {
            return false;
        }

        foreach (var value in values)
        {
            if (!AcceptDataPage(value, assigns, definitions, seen, ref page))
            {
                return false;
            }
        }

        return page is not null;
    }

    private static bool AcceptDataPage(
        SemanticExpression expression,
        IReadOnlyDictionary<int, List<SemanticExpression>> assigns,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> seen,
        ref SemanticExpression? page)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (SemanticConstants.TryInt64(current, out var address))
        {
            if (!IsMappedDataPage(address))
            {
                return false;
            }

            if (page is { } existing && !SameConstant(existing, current))
            {
                return false;
            }

            page ??= current;
            return true;
        }

        return current is SemanticExpression.Local local
            && TrySoleDataPage(local.Id, assigns, definitions, seen, ref page);
    }

    private static bool TryConstantPageSlot(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression? page,
        out long offset)
    {
        page = null;
        offset = 0;
        var value = condition;
        if (value is SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } comparison)
        {
            value = comparison.Left;
        }

        return TryPageLoad(Read(value, definitions), definitions, out page, out offset)
            && page is { }
            && SemanticConstants.TryInt64(page, out var address)
            && IsMappedDataPage(address);
    }

    private static bool TryPageLoad(
        SemanticExpression? expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression? page,
        out long offset)
    {
        page = null;
        offset = 0;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments.Length: >= 1
            } load
            || !name.StartsWith("load.", StringComparison.Ordinal))
        {
            return false;
        }

        var basis = SemanticDefinitions.Deref(load.Arguments[0], definitions);
        if (load.Arguments.Length >= 2
            && SemanticConstants.TryInt64(load.Arguments[1], out offset)
            && SemanticConstants.TryInt64(basis, out _))
        {
            page = basis;
            return true;
        }

        if (basis is SemanticExpression.Binary { Operator: "+" or "add" } binary
            && SemanticConstants.TryInt64(binary.Right, out offset)
            && SemanticConstants.TryInt64(binary.Left, out _))
        {
            page = binary.Left;
            return true;
        }

        if (basis is SemanticExpression.Binary { Operator: "+" or "add" } swapped
            && SemanticConstants.TryInt64(swapped.Left, out offset)
            && SemanticConstants.TryInt64(swapped.Right, out _))
        {
            page = swapped.Right;
            return true;
        }

        return false;
    }

    private static bool IsLoadFromConstantPage(
        SemanticExpression expression,
        SemanticExpression page,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments.Length: >= 1
            } load
            || !name.StartsWith("load.", StringComparison.Ordinal))
        {
            return false;
        }

        var basis = SemanticDefinitions.Deref(load.Arguments[0], definitions);
        if (SameConstant(basis, page))
        {
            return true;
        }

        return basis is SemanticExpression.Binary { Operator: "+" or "add" } binary
            && (SameConstant(binary.Left, page) || SameConstant(binary.Right, page));
    }

    private static bool SameConstant(SemanticExpression left, SemanticExpression right) =>
        SemanticConstants.TryInt64(left, out var a)
        && SemanticConstants.TryInt64(right, out var b)
        && a == b;

    /// <summary>
    /// <c>klass-&gt;cctor_finished = 1</c> 被收成 <c>store.unknown(1, page, off)</c>。
    /// 源码没有这句，跟守卫一起丢掉。
    /// </summary>
    private static SemanticMethod DropCctorFinishedStores(
        SemanticMethod method,
        IReadOnlyList<(long Page, long Offset)> flags,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements
                .Where(statement => !IsCctorFinishedStore(statement, flags, definitions))
                .ToImmutableArray();
            if (kept.Length == block.Statements.Length)
            {
                continue;
            }

            folded += block.Statements.Length - kept.Length;
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                kept,
                block.ExceptionSuccessors);
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool IsCctorFinishedStore(
        SemanticStatement statement,
        IReadOnlyList<(long Page, long Offset)> flags,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown" or "store.compound",
                Arguments.Length: >= 3
            } store
            || !IsFinishedFlagValue(store.Arguments[0]))
        {
            return false;
        }

        var basis = SemanticDefinitions.Deref(store.Arguments[1], definitions);
        if (!SemanticConstants.TryInt64(basis, out var page)
            || !SemanticConstants.TryInt64(store.Arguments[^1], out var offset))
        {
            return false;
        }

        return flags.Any(flag => flag.Page == page && flag.Offset == offset);
    }

    private static bool IsFinishedFlagValue(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 1
        || expression is SemanticExpression.Constant { Value: true };

    /// <summary>
    /// 未就绪侧只把 <c>cctor_finished</c> 写成 1，没有 Class::Init 调用
    /// （调用已被收成这次 store，或旁路进了异常边）。两侧汇合，源码里没有这句。
    /// </summary>
    private static bool IsCctorFlagStoreOnly(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int id,
        SemanticExpression page,
        long flagOffset,
        out int join)
    {
        join = -1;
        if (!SemanticConstants.TryInt64(page, out var pageValue) || !IsMappedDataPage(pageValue))
        {
            return false;
        }

        // Class::Init 可抛：codegen 常把写 cctor_finished 拆到下一块，
        // 未就绪入口只剩带 LSDA 边的空 goto。源码没有这个 if。
        var current = id;
        var seen = new HashSet<int>();
        var stored = false;
        while (seen.Add(current))
        {
            if (predecessors.GetValueOrDefault(current, 0) != 1
                || !blocks.TryGetValue(current, out var block))
            {
                return false;
            }

            var next = -1;
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.StoreIntrinsic store
                        when IsCctorFinishedStore(store, [(pageValue, flagOffset)], definitions):
                        stored = true;
                        break;
                    case SemanticStatement.Assign { Value: SemanticExpression.Local }:
                    case SemanticStatement.Assign { Value: SemanticExpression.Unknown }:
                    case SemanticStatement.Assign assign when IsRead(assign.Value):
                        break;
                    case SemanticStatement.Expression expression
                        when IsLoadFromConstantPage(expression.Value, page, definitions):
                        break;
                    case SemanticStatement.Branch jump:
                        next = jump.TargetBlock;
                        break;
                    case SemanticStatement.Return:
                        join = TerminalJoin;
                        next = TerminalJoin;
                        break;
                    default:
                        return false;
                }
            }

            if (next == TerminalJoin)
            {
                return stored;
            }

            if (next < 0)
            {
                return false;
            }

            if (stored)
            {
                join = next;
                return true;
            }

            current = next;
        }

        return false;
    }

    /// <summary>
    /// 冷路径只给被初始化调用冲掉的寄存器补 live-in，然后汇进已就绪侧。
    /// 中间不能有调用、写内存或用户赋值。
    /// </summary>
    private static bool IsClobberedFlagSide(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> predecessors,
        int id,
        out int join)
    {
        join = -1;
        var current = id;
        var seen = new HashSet<int>();
        var sawLiveIn = false;
        while (seen.Add(current))
        {
            if (current != id && predecessors.GetValueOrDefault(current) != 1)
            {
                join = current;
                return sawLiveIn;
            }

            if (!blocks.TryGetValue(current, out var block))
            {
                return false;
            }

            var next = -1;
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Assign { Value: SemanticExpression.Unknown unknown }
                        when unknown.Reason.StartsWith("未绑定的 SSA live-in ", StringComparison.Ordinal):
                        sawLiveIn = true;
                        break;
                    case SemanticStatement.Assign { Value: SemanticExpression.Local }:
                        break;
                    case SemanticStatement.Branch jump:
                        next = jump.TargetBlock;
                        break;
                    default:
                        return false;
                }
            }

            if (next < 0)
            {
                return false;
            }

            current = next;
        }

        return false;
    }
}
