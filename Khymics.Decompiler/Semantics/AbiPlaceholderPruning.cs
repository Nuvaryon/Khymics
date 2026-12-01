using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record AbiPlaceholderPruningResult(SemanticMethod Method, int Pruned);

/// <summary>
/// 删掉"按构造就不携带信息"的值在 ABI 账目上的传播。
///
/// 目标未知的调用（<c>call.unknown</c>）不知道自己有几个参数，于是把 AAPCS64 的全部参数
/// 寄存器都列成实参。其中大多数在本方法里从没被写过（渲染成"未绑定的 live-in"）或者只是
/// 上一次调用破坏 caller-saved 留下的占位。lowering 已经在使用点直接省略了这类实参，但
/// 一旦它们中间经过 φ——调用把控制流切成两半，两条边上的同一个寄存器要汇合——就变成了
/// "有定义"的局部，省略规则不再认得它们。方法越长、调用越多，这种 φ 链就越夸张：
/// 一个三十行的源码方法能发出上百行 phi_tmp 赋值，可读性和结构化都被它压死。
///
/// 这里在语义层做一次传递闭包：占位值的 φ 汇合仍是占位值。用最大不动点（先假设都是占位，
/// 遇到反证再剔除），因为循环里 φ 会自引用，最小不动点永远收不到。
///
/// 序言里保存 callee-saved 寄存器的存储同理：操作数全是占位或常量偏移，写的是 ABI 的账，
/// 不是程序数据；与之配对的恢复读早已作为死局部消失。
/// </summary>
public static class AbiPlaceholderPruning
{
    /// <summary>栈帧算术：只把占位地址搬来搬去，本身不产生程序数据。</summary>
    private static readonly string[] FrameIntrinsics =
        ["arm64.store_writeback", "arm64.load_writeback"];

    /// <summary>
    /// 由栈指针派生地址的算术 intrinsic。<c>sp - N</c> 在类型上不是托管引用时会落成
    /// <c>Binary("-")</c>，但寄存器带回写、或提升层认成指针加法时会走这些 intrinsic。
    /// </summary>
    private static readonly string[] FrameAddressIntrinsics =
        [
            "arm64.store_writeback",
            "arm64.load_writeback",
            "arm64.add",
            "arm64.sub",
            "ptr.add",
            "ptr.subtract"
        ];

    private const string LiveInPrefix = "未绑定的 SSA live-in ";

    public static AbiPlaceholderPruningResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var placeholders = Placeholders(method);
        var floatReturnLocals = CollectFloatReturnPlaceholders(method);

        // 分配了栈帧的方法里，callee-saved 保存的目标地址是 `sp - N`（一个算出来的局部），
        // 不再是裸的 live-in `sp`。先把"根在入口 sp 上的纯地址算术"这条链认出来，序言里
        // 那些 `store(寄存器 live-in, sp-N, 偏移)` 才能和真正写程序数据的存储区分开。
        var frameBases = StackFrameBases(method);
        // 没有占位可删、没有任何栈存储可剥、也没有能剪实参的抛出块时才早退。不能拿 frameBases
        // 是否为空当条件——被复用过的栈帧基址是多赋值局部，进不了全方法单赋值集合，却仍要靠块内
        // 顺序认出来。
        var undefinedSomewhere = UndefinedSomewhereLocals(method);
        if (placeholders.Count == 0 && !HasSpillableStore(method) && undefinedSomewhere.Count == 0)
        {
            return new AbiPlaceholderPruningResult(method, 0);
        }

        var programSlots = ProgramStackSlots(method, placeholders, frameBases);
        var loadedSlots = LoadedStackSlots(method);
        var result = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        var pruned = 0;
        foreach (var block in method.Blocks)
        {
            // 栈帧基址在块内会被寄存器复用覆盖——循环方法尤其常见：同一个局部开头是 `sp-N`，
            // 循环里又被装上别的值。只靠全方法单赋值会漏掉这种被复用过的序言存储，所以在块内
            // 按语句顺序跟踪"当前还持有栈帧地址的局部"：遇到栈帧地址赋值就加入，被别的值覆盖
            // 就移除。全方法单赋值结果作为跨块的初始种子。
            var frameLocals = new HashSet<int>(frameBases);
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var noreturnTail = block.Statements.Length > 0
                && SyntheticNoreturn.IsTerminator(block.Statements[^1]);
            foreach (var statement in block.Statements)
            {
                if (IsRegisterSpill(statement, placeholders, frameLocals)
                    && !KeepSpill(statement, programSlots, loadedSlots))
                {
                    pruned++;
                    if (ConstantLaneOfSpill(statement, placeholders) is { } kept)
                    {
                        statements.Add(kept);
                    }

                    continue;
                }

                if (noreturnTail && TrimNoreturnHelperArguments(statement, undefinedSomewhere, ref pruned) is { } trimmed)
                {
                    statements.Add(Rewrite(trimmed, placeholders, floatReturnLocals, ref pruned));
                    continue;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local assigned
                    } frameAssignment)
                {
                    if (IsFrameAddress(frameAssignment.Value, frameLocals))
                    {
                        frameLocals.Add(assigned.Id);
                    }
                    else
                    {
                        frameLocals.Remove(assigned.Id);
                    }
                }

                statements.Add(Rewrite(statement, placeholders, floatReturnLocals, ref pruned));
            }

            result.AddBlock(new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors));
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return new AbiPlaceholderPruningResult(result, pruned);
    }

    /// <summary>
    /// 以已证不返回的调用收尾的块里，那次目标未知的 <c>call.unknown</c> 是运行时的抛出助手，
    /// 实参个数不明，lowering 只能按 ABI 上限把 x0–x2 都列成实参。共享的抛出块从很多分支点汇入，
    /// 每个实参寄存器都是一个 φ；其中有哪条边送来的是「调用后未定义」或「入口就没写过」的寄存器，
    /// 就证明被调方根本不读这个位置——编译器知道被调方的签名，真实实参在每条路上都会被写好。
    /// 这样的实参剪掉，主路上专为这条边拷贝的值（两寄存器返回的高字 lane 之类）才会随之变成死赋值。
    /// 别的实参不动：它们参与了各条边上的 φ 拷贝，无凭无据地砍会让共享的失败边块变空、改变结构化的汇合判断。
    /// </summary>
    private static SemanticStatement? TrimNoreturnHelperArguments(
        SemanticStatement statement,
        IReadOnlySet<int> undefinedSomewhere,
        ref int pruned)
    {
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments.Length: > 1 } call
            } expression)
        {
            return null;
        }

        var kept = ImmutableArray.CreateBuilder<SemanticExpression>(call.Arguments.Length);
        kept.Add(call.Arguments[0]);
        for (var index = 1; index < call.Arguments.Length; index++)
        {
            var argument = call.Arguments[index];
            if (argument is not SemanticExpression.Local local || !undefinedSomewhere.Contains(local.Id))
            {
                kept.Add(argument);
            }
        }

        if (kept.Count == call.Arguments.Length)
        {
            return null;
        }

        pruned += call.Arguments.Length - kept.Count;
        return expression with { Value = call with { Arguments = kept.ToImmutable() } };
    }

    /// <summary>
    /// 至少有一次赋值是 ABI 占位（调用破坏的 caller-saved、从未写过的入口寄存器）或另一个这样的局部的局部：
    /// 沿某条路走到它的读点时，值是未定义的。
    /// </summary>
    private static HashSet<int> UndefinedSomewhereLocals(SemanticMethod method)
    {
        var assignments = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                if (!assignments.TryGetValue(local.Id, out var values))
                {
                    values = [];
                    assignments[local.Id] = values;
                }

                values.Add(assign.Value);
            }
        }

        var undefined = new HashSet<int>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (id, values) in assignments)
            {
                if (undefined.Contains(id))
                {
                    continue;
                }

                var tainted = values.Any(value =>
                    value is SemanticExpression.Unknown unknown && IsAbiUnknown(unknown)
                    || value is SemanticExpression.Local source && undefined.Contains(source.Id));
                if (tainted)
                {
                    undefined.Add(id);
                    changed = true;
                }
            }
        }

        return undefined;
    }

    private static HashSet<int> Placeholders(SemanticMethod method)
    {
        var assignments = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!assignments.TryGetValue(local.Id, out var values))
            {
                values = [];
                assignments[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var placeholders = assignments.Keys.ToHashSet();

        // 用点也是反证：占位值的前提是"lowering 在使用点已经直接省略了它"，而
        // **lane 提取（`load.compound_part(聚合体, k)`）没有被省略**——它是真正在读数据。
        // HFA 返回值（Vector3 之类）落在向量寄存器上时，聚合体常常正是"没有定义"的
        // 入口寄存器值；只看赋值就会把它当占位删掉，读它的 lane 于是变成
        // `compound_part(default(double), 0)`——源码里的 `v.y` / `v.z` 丢了，语义还是错的。
        // 判据只有"这个值被当作 lane 聚合体读过"，与脚本、类型名、Unity 版本无关。
        var consumedAsData = LocalsConsumedAsLaneAggregate(method);
        foreach (var id in consumedAsData)
        {
            placeholders.Remove(id);
        }

        foreach (var id in ReturnLaneCopies(method))
        {
            placeholders.Remove(id);
        }

        foreach (var id in PendingFloatArguments(method))
        {
            placeholders.Remove(id);
        }

        foreach (var id in FloatArgumentsBelowARealOne(method, assignments))
        {
            placeholders.Remove(id);
        }

        // 上一次调用的 x1 搬进了别的寄存器（`mov x4, x1`，接着当实参传；或经 φ 后在 `call.indirect` 里坐进了非 x1/w1 的通用实参槽，
        // 如 `mov x4, x1; mov x2, x4` 被 SSA 合并进 x2 槽）：机器码特意留下的是那次两寄存器返回值的第二格，不是调用破坏的残值。
        // 分派解出之后 LateSecondReturnLaneFolding 接上。
        var secondReturnLocals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { PreferredName: var moved, Id: var movedId },
                    Value: SemanticExpression.Unknown { Reason: var why }
                }
                && why.Contains(LateSecondReturnLaneFolding.MarkerStart, StringComparison.Ordinal))
            {
                secondReturnLocals.Add(movedId);
                if (moved is not null
                    && !why.StartsWith(LiveInPrefix + moved + "#", StringComparison.Ordinal))
                {
                    placeholders.Remove(movedId);
                }
            }
        }

        if (secondReturnLocals.Count > 0)
        {
            foreach (var call in method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.RuntimeIntrinsic>()
                .Where(call => call.Name == "call.indirect"
                    && !call.ArgumentRegisters.IsDefaultOrEmpty
                    && call.ArgumentRegisters.Length == call.Arguments.Length))
            {
                for (var index = 0; index < call.Arguments.Length; index++)
                {
                    if (call.Arguments[index] is SemanticExpression.Local { Id: var id }
                        && secondReturnLocals.Contains(id)
                        && call.ArgumentRegisters[index] is ['x' or 'w', >= '0' and <= '7'] slot
                        && slot is not ("x1" or "w1"))
                    {
                        placeholders.Remove(id);
                    }
                }
            }
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments.Length: >= 2 } store)
                {
                    var valueCount = store.Name == "store.compound" && store.Arguments.Length >= 4
                        ? 2
                        : store.Name == "store.compound" && store.Arguments.Length == 3 && !SemanticConstants.TryInt64(store.Arguments[2], out _)
                            ? 2
                            : 1;
                    for (var valueIndex = 0; valueIndex < valueCount; valueIndex++)
                    {
                        foreach (var read in SemanticExpressionWalk.All(store.Arguments[valueIndex]).OfType<SemanticExpression.Local>())
                        {
                            if (secondReturnLocals.Contains(read.Id))
                            {
                                placeholders.Remove(read.Id);
                            }
                        }
                    }
                }
            }
        }

        // 程序在用的值：判过空、写进了字段 / 数组元素（<c>mov x26, x1</c> 接两寄存器返回值的第二格，降层时还是「未绑定的 live-in」）。
        // 当成占位删掉，<c>IsInst(x26, elementClass)</c> 就没了第一实参，数组写入检查认不出来。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var data = statement switch
            {
                SemanticStatement.ConditionalBranch branch => branch.Condition,
                SemanticStatement.Assign { Target: not SemanticExpression.Local, Value: var stored } => stored,
                _ => null
            };
            foreach (var read in data is null ? [] : SemanticExpressionWalk.All(data).OfType<SemanticExpression.Local>())
            {
                placeholders.Remove(read.Id);
            }
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (id, values) in assignments)
            {
                if (!placeholders.Contains(id)
                    || values.All(value => IsPlaceholder(value, placeholders)))
                {
                    continue;
                }

                placeholders.Remove(id);
                changed = true;
            }
        }

        return placeholders;
    }

    /// <summary>
    /// 把调用之后没再定义过的 v1..v3（SSA 里是未绑定的 live-in）搬进另一个寄存器的局部（<c>mov v8.16b, v1.16b</c>）。
    /// AAPCS64 的 HFA 返回值占 v0..v3：v1..v3 是上一次调用返回值的后几个 lane，编译器把它挪进 callee-saved 寄存器是为了跨调用留着用，
    /// 不是 ABI 账目。同一寄存器的 φ 拷贝（<c>v1 ← v1</c>）不算——那才是汇合出来的占位。
    /// </summary>
    private static HashSet<int> ReturnLaneCopies(SemanticMethod method)
    {
        var copies = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { PreferredName: { } target } local,
                    Value: SemanticExpression.Unknown unknown
                }
                && unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal)
                && unknown.Reason[LiveInPrefix.Length..].Split('#')[0] is var source
                && source is "v1" or "v2" or "v3"
                && target != source)
            {
                copies.Add(local.Id);
            }
        }

        return copies;
    }

    private const string ClobberPrefix = "调用破坏了 caller-saved 寄存器";

    /// <summary>
    /// 上一次调用留在 v0 的值（可能就是它的 float 返回）被下一次还没解出目标的间接调用（虚调用）原样当实参：
    /// getter 的结果不经搬运就喂给虚 setter。先留着，等虚分派解出签名再按形参类型决定它是不是实参。
    /// 只认唯一的定义就是那次调用留下的 v0：汇合了几条路径的 v0（φ 拷贝）不是哪一次调用的返回，照旧是占位。
    /// </summary>
    private static HashSet<int> PendingFloatArguments(SemanticMethod method)
    {
        var assignments = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToDictionary(group => group.Key, group => group.Count());
        var clobbers = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign is { Target: SemanticExpression.Local, Value: SemanticExpression.Unknown unknown }
                && unknown.Reason.StartsWith(ClobberPrefix, StringComparison.Ordinal)
                && unknown.Reason[ClobberPrefix.Length..].Trim() == "v0")
            .Select(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(id => assignments.GetValueOrDefault(id) == 1)
            .ToHashSet();
        if (clobbers.Count == 0)
        {
            return [];
        }

        return method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.RuntimeIntrinsic>()
            .Where(call => call.Name == "call.indirect")
            .SelectMany(call => call.Arguments)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .Where(clobbers.Contains)
            .ToHashSet();
    }

    /// <summary>
    /// v 寄存器按编号连续分配（AAPCS64 的 NSRN）：间接调用的 v3 是实打实的值（<c>ldr s3, [val]</c>），v0–v2 也一定是实参，哪怕它们是上一次调用留下、又经过了汇合（
    /// <c>Color c = img.color; c.a = v; img.color = c;</c>，两条臂各读一次 color、汇合后才写）。当成占位删掉，分派解出之后只剩 v3 一格，按位置落到 r 上：<c>new Color(v, 0f, 0f, 0f)</c>。
    /// </summary>
    private static IEnumerable<int> FloatArgumentsBelowARealOne(SemanticMethod method, Dictionary<int, List<SemanticExpression>> assignments)
    {
        bool Real(SemanticExpression argument) =>
            argument is SemanticExpression.Local { Id: var id }
            && assignments.TryGetValue(id, out var values)
            && values.All(value => value is not (SemanticExpression.Unknown or SemanticExpression.Local));

        foreach (var call in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.RuntimeIntrinsic>()
            .Where(call => call.Name == "call.indirect" && !call.ArgumentRegisters.IsDefaultOrEmpty && call.ArgumentRegisters.Length == call.Arguments.Length))
        {
            var highest = -1;
            for (var index = 0; index < call.Arguments.Length; index++)
            {
                if (call.ArgumentRegisters[index] is ['v', var digit] && Real(call.Arguments[index]))
                {
                    highest = Math.Max(highest, digit - '0');
                }
            }

            for (var index = 0; index < call.Arguments.Length; index++)
            {
                if (call.ArgumentRegisters[index] is ['v', var digit] && digit - '0' < highest && call.Arguments[index] is SemanticExpression.Local { Id: var below })
                {
                    yield return below;
                }
            }
        }
    }

    /// <summary>
    /// 被当作 lane 聚合体读过的局部（<c>load.compound_part(局部, k)</c> / <c>load.compound</c>）。
    /// 这些局部承载的是真数据，不能按"ABI 账目"删掉。
    /// </summary>
    private static HashSet<int> LocalsConsumedAsLaneAggregate(SemanticMethod method)
    {
        var consumed = new HashSet<int>();
        foreach (var expression in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or "load.compound",
                    Arguments: [SemanticExpression.Local aggregate, ..]
                })
            {
                continue;
            }

            consumed.Add(aggregate.Id);
        }

        return consumed;
    }

    private static bool IsPlaceholder(
        SemanticExpression expression,
        IReadOnlySet<int> placeholders) =>
        expression switch
        {
            SemanticExpression.Unknown unknown => IsAbiUnknown(unknown),
            SemanticExpression.Local local => placeholders.Contains(local.Id),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                FrameIntrinsics.Contains(intrinsic.Name)
                && intrinsic.Arguments.All(argument =>
                    IsNeutral(argument, placeholders)),
            _ => false
        };

    /// <summary>
    /// 只有 caller-saved 被破坏、以及从未写入的入口寄存器才是 ABI 占位。
    /// 其它 <c>Unknown</c>（缺 ABI 分类、未建模操作）是降层失败，不是序言里的寄存器初值。
    /// </summary>
    private static bool IsAbiUnknown(SemanticExpression.Unknown unknown) =>
        unknown.Reason.StartsWith("调用破坏了 caller-saved", StringComparison.Ordinal)
        || unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal);

    /// <summary>常量本身不携带 ABI 之外的信息，但也不能单靠它判定占位。</summary>
    private static bool IsNeutral(
        SemanticExpression expression,
        IReadOnlySet<int> placeholders) =>
        expression is SemanticExpression.Constant
        || IsPlaceholder(expression, placeholders);

    /// <summary>
    /// 序言里保存 callee-saved 寄存器的那条存储。它写的是「入口就没定义过的寄存器初值」
    /// （x19–x28 / x29 / x30 / d8–d15 的 live-in）到一处栈帧地址，纯粹是 ABI 的账，源码里
    /// 没有；与之配对的恢复读早已作为死局部消失。判据是：地址和位移是栈帧或常量，被写入的
    /// 值里至少有一个 live-in 寄存器。帧指针自己也是占位，不能把它算成被保存的寄存器。
    ///
    /// 关键在于只要有一个操作数是真实算出来的值（load 结果、字段读、调用返回……），这条存储就
    /// 在写程序数据，必须原样保留——所以栈帧地址的识别只用在这里，绝不并入 <see cref="IsPlaceholder"/>，
    /// 否则会把 <c>Raycast(ray*, hit*)</c> 这类真实的栈指针实参也一起抹掉。
    /// </summary>
    private static bool IsRegisterSpill(
        SemanticStatement statement,
        IReadOnlySet<int> placeholders,
        IReadOnlySet<int> frameBases)
    {
        if (statement is not SemanticStatement.StoreIntrinsic store
            || !store.Name.StartsWith("store.", StringComparison.Ordinal)
            || store.Arguments.Length == 0)
        {
            return false;
        }

        var savedRegister = false;
        foreach (var argument in store.Arguments)
        {
            // 帧指针本身也是占位（store_writeback(live-in sp) 沿 FrameIntrinsics 传下来）。
            // 它是地址，不是被保存的寄存器。先认地址，否则 strb wzr/wN, [sp, #off]
            // 这种往帧上写的程序常量会被当成序言 spill 删掉，后面的 value_box 只剩地址。
            if (argument is SemanticExpression.Constant
                || IsFrameAddress(argument, frameBases))
            {
                continue;
            }

            if (IsPlaceholder(argument, placeholders))
            {
                savedRegister = true;
                continue;
            }

            return false;
        }

        return savedRegister;
    }

    /// <summary>
    /// 序言 <c>stp x19, x20</c> 仍然该删；但 AAPCS64 的 caller-saved SIMD
    ///（<c>v0–v7</c> / <c>v16–v31</c>）溅到帧上再读回来，是编译器在跨调用保
    /// 活值，不是 ABI 账。HFA 后几个 lane 在 SSA 里常是「未绑定 live-in」，
    /// 形状像序言，剪掉之后只剩 <c>load.unknown(sp, off)</c>，点积对不上 .z。
    /// 同一槽上只要还有后续 load，就留着这次写，后面的 HFA / 栈转发才能接上。
    /// </summary>
    private static bool KeepSpill(
        SemanticStatement statement,
        IReadOnlySet<(int Local, long Offset)> programSlots,
        IReadOnlySet<(int Local, long Offset)> loadedSlots)
    {
        if (!TryStackSlot(statement, out var slot))
        {
            return false;
        }

        if (programSlots.Contains(slot))
        {
            return true;
        }

        // v0..v3 是 AAPCS64 的浮点 / HFA 返回寄存器，x1 则是两寄存器值类型返回值的第二返回字（带 LateSecondReturnLaneFolding 记号）：
        // 没再定义就直接写进帧（如 `str w1, [sp, #12]` 为 `box(int)` 落栈，`stp s2, s3, [sp, #0xd4]` 存 get_color 的 b/a），
        // 写的是调用返回值的后续分量，绝不是序言 callee-saved 保存。
        return StoresSecondReturnMarker(statement)
            || IsCallerSavedSimdSpill(statement) && (SlotHasLoad(slot, loadedSlots) || StoresReturnLane(statement));
    }

    private static bool StoresSecondReturnMarker(SemanticStatement statement) =>
        statement is SemanticStatement.StoreIntrinsic store
        && store.Arguments.Any(argument => argument is SemanticExpression.Unknown { Reason: var why }
            && why.Contains(LateSecondReturnLaneFolding.MarkerStart, StringComparison.Ordinal));

    private static bool StoresReturnLane(SemanticStatement statement) =>
        statement is SemanticStatement.StoreIntrinsic store
        && store.Arguments.Any(argument => argument is SemanticExpression.Unknown unknown
            && IsAbiUnknown(unknown)
            && TryLiveInRegister(unknown.Reason, out var bank, out var index)
            && bank is 'v' or 's' or 'd' or 'q'
            && index is >= 0 and <= 3);

    private static bool IsCallerSavedSimdSpill(SemanticStatement statement)
    {
        if (statement is not SemanticStatement.StoreIntrinsic store)
        {
            return false;
        }

        foreach (var argument in store.Arguments)
        {
            if (IsCallerSavedSimdLiveIn(argument))
            {
                return true;
            }
        }

        // 值的那几路（基址和位移排在最后）。
        var values = store.Arguments.Length >= 3 && TryConstant(store.Arguments[^1], out _)
            ? store.Arguments[..^2]
            : store.Arguments[..^1];
        return values.Any(IsCallerSavedSimdLocal);
    }

    /// <summary>
    /// 调用之后的 v0 这一刻还是占位（调用没解析出来，不知道它返回 HFA），写进帧的却是真值：
    /// 序言只保存 callee-saved，<c>str q0, [sp, #16]</c> 之后又读回来的只能是程序数据。
    /// </summary>
    private static bool IsCallerSavedSimdLocal(SemanticExpression expression) =>
        expression is SemanticExpression.Local { PreferredName: ['v', .. var digits] }
        && int.TryParse(digits, out var index)
        && index is >= 0 and <= 31 and not (>= 8 and <= 15);

    private static bool IsCallerSavedSimdLiveIn(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Unknown unknown
            || !IsAbiUnknown(unknown)
            || !TryLiveInRegister(unknown.Reason, out var bank, out var index))
        {
            return false;
        }

        // v8–v15（以及 s/d/q 的 8–15）是 callee-saved，序言保存仍应剪掉。
        return bank is 'v' or 's' or 'd' or 'q' && index is >= 0 and <= 31 and not (>= 8 and <= 15);
    }

    private static bool TryLiveInRegister(string reason, out char bank, out int index)
    {
        bank = '\0';
        index = -1;
        string name;
        if (reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
        {
            name = reason[LiveInPrefix.Length..];
        }
        else if (reason.StartsWith("调用破坏了 caller-saved 寄存器", StringComparison.Ordinal))
        {
            name = reason["调用破坏了 caller-saved 寄存器".Length..].TrimStart();
        }
        else
        {
            return false;
        }

        var hash = name.IndexOf('#');
        if (hash >= 0)
        {
            name = name[..hash];
        }

        name = name.Trim();
        if (name.Length < 2 || !char.IsAsciiLetter(name[0]))
        {
            return false;
        }

        bank = name[0];
        return int.TryParse(name.AsSpan(1), out index);
    }

    private static bool SlotHasLoad(
        (int Local, long Offset) slot,
        IReadOnlySet<(int Local, long Offset)> loadedSlots)
    {
        if (loadedSlots.Contains(slot))
        {
            return true;
        }

        // stp s1, s0 的写地址是较低那一槽；随后 ldp 也会读 +4。
        return loadedSlots.Contains((slot.Local, slot.Offset + 4))
            || loadedSlots.Contains((slot.Local, slot.Offset + 8));
    }

    private static HashSet<(int Local, long Offset)> LoadedStackSlots(SemanticMethod method)
    {
        var slots = new HashSet<(int Local, long Offset)>();
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
                || intrinsic.Arguments.Length < 1
                || intrinsic.Arguments[0] is not SemanticExpression.Local local)
            {
                continue;
            }

            if (intrinsic.Name is not ("load.unknown" or "load.compound"))
            {
                continue;
            }

            var offset = 0L;
            if (intrinsic.Arguments.Length >= 2 && !TryConstant(intrinsic.Arguments[1], out offset))
            {
                continue;
            }

            slots.Add((local.Id, offset));
        }

        return slots;
    }

    /// <summary>
    /// 方法里已经被程序写过的栈槽。il2cpp 内联大值类型时先
    /// <c>store.compound(0, 0, sp, K)</c> 清槽，再把字段拷进同一地址；
    /// 后一次写的源寄存器若还没绑上，形状会像序言 <c>stp x19, x20</c>，
    /// 但不能删——槽已经是局部，不是 callee-saved 保存区。
    /// </summary>
    private static HashSet<(int Local, long Offset)> ProgramStackSlots(
        SemanticMethod method,
        IReadOnlySet<int> placeholders,
        IReadOnlySet<int> frameBases)
    {
        var slots = new HashSet<(int Local, long Offset)>();
        foreach (var block in method.Blocks)
        {
            var frameLocals = new HashSet<int>(frameBases);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local assigned
                    } assignment)
                {
                    if (IsFrameAddress(assignment.Value, frameLocals))
                    {
                        frameLocals.Add(assigned.Id);
                    }
                    else
                    {
                        frameLocals.Remove(assigned.Id);
                    }
                }

                if (TryStackSlot(statement, out var slot)
                    && !IsRegisterSpill(statement, placeholders, frameLocals))
                {
                    slots.Add(slot);
                }
            }
        }

        return slots;
    }

    /// <summary>
    /// 序言把保存寄存器和给紧挨着的帧槽写常量并成一条成对写：<c>stp x30, xzr, [sp, #0x10]</c> 保存 x30，同时把 sp+0x18 的 out 槽清零。
    /// 保存那一路是 ABI 的账，常量那一路是程序数据（out / ref 实参的初值），整条删掉之后那一格就成了没有写过的槽。
    /// 只剩常量那一路时给出它的单写（位移按每路宽度算）；两路都是保存、或说不清每路多宽时为空。
    /// </summary>
    private static SemanticStatement.StoreIntrinsic? ConstantLaneOfSpill(
        SemanticStatement statement,
        IReadOnlySet<int> placeholders)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.compound", Arguments: [var first, var second, var address, var displacement] } store
            || !TryConstant(displacement, out var offset))
        {
            return null;
        }

        var lane = store.AccessWidth > 0 ? store.AccessWidth / 2 : 8;
        var (value, at) = first is SemanticExpression.Constant && IsPlaceholder(second, placeholders)
            ? (first, offset)
            : second is SemanticExpression.Constant && IsPlaceholder(first, placeholders)
                ? (second, offset + lane)
                : (null, 0L);
        return value is null
            ? null
            : new SemanticStatement.StoreIntrinsic(
                "store.unknown",
                [value, address, new SemanticExpression.Constant(at, displacement.Type, displacement.Evidence)],
                store.Evidence)
            {
                AccessWidth = lane
            };
    }

    private static bool TryStackSlot(
        SemanticStatement statement,
        out (int Local, long Offset) slot)
    {
        slot = default;
        if (statement is not SemanticStatement.StoreIntrinsic store
            || !store.Name.StartsWith("store.", StringComparison.Ordinal)
            || store.Arguments.Length < 2)
        {
            return false;
        }

        var offset = 0L;
        SemanticExpression? address = null;
        if (store.Name == "store.compound" && store.Arguments.Length >= 4)
        {
            // stp：两个值，然后才是地址和位移。
            address = store.Arguments[2];
            if (!TryConstant(store.Arguments[3], out offset))
            {
                return false;
            }
        }
        else if (store.Name == "store.compound" && store.Arguments.Length == 3)
        {
            // str q 是 16 字节，降层标成 compound，但只有一个值：
            // store.compound(值, 地址, 位移)。地址在第二格，不是第三格。
            if (store.Arguments[1] is SemanticExpression.Local && TryConstant(store.Arguments[2], out offset))
            {
                address = store.Arguments[1];
            }
            else if (store.Arguments[2] is SemanticExpression.Local)
            {
                address = store.Arguments[2];
            }
            else
            {
                return false;
            }
        }
        else if (store.Arguments.Length >= 2)
        {
            address = store.Arguments[1];
            if (store.Arguments.Length >= 3 && !TryConstant(store.Arguments[2], out offset))
            {
                return false;
            }
        }

        if (address is not SemanticExpression.Local local)
        {
            return false;
        }

        slot = (local.Id, offset);
        return true;
    }

    private static bool TryConstant(SemanticExpression expression, out long value) =>
        SemanticConstants.TryInt64(expression, out value);

    private static bool HasSpillableStore(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .Any(statement => statement is SemanticStatement.StoreIntrinsic store
                && store.Name.StartsWith("store.", StringComparison.Ordinal));

    /// <summary>
    /// 只被赋值一次的局部才能安全代回其定义式，用来顺着 `num = sp - 160` 这样的地址链回溯。
    /// </summary>
    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                values[local.Id] = assign.Value;
            }
        }

        return values
            .Where(entry => counts[entry.Key] == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }

    /// <summary>
    /// 哪些单赋值局部是「根在入口 sp 上的纯地址算术」。用最小不动点：从直接等于 live-in
    /// <c>sp</c>/<c>wsp</c> 的定义起步，再把 `frame ± 常量`、`arm64.add(frame, …)` 之类逐步吸收进来。
    /// </summary>
    private static HashSet<int> StackFrameBases(SemanticMethod method)
    {
        var singleAssignments = SingleAssignments(method);
        var frameBases = new HashSet<int>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (id, definition) in singleAssignments)
            {
                if (!frameBases.Contains(id) && IsFrameAddress(definition, frameBases))
                {
                    frameBases.Add(id);
                    changed = true;
                }
            }
        }

        return frameBases;
    }

    private static bool IsFrameAddress(
        SemanticExpression expression,
        IReadOnlySet<int> frameBases) =>
        expression switch
        {
            SemanticExpression.Unknown unknown => IsStackPointerLiveIn(unknown.Reason),
            SemanticExpression.Local local => frameBases.Contains(local.Id),
            SemanticExpression.Binary { Operator: "+" or "-" } binary =>
                (IsFrameAddress(binary.Left, frameBases)
                    && binary.Right is SemanticExpression.Constant)
                || (IsFrameAddress(binary.Right, frameBases)
                    && binary.Left is SemanticExpression.Constant),
            SemanticExpression.RuntimeIntrinsic intrinsic
                when FrameAddressIntrinsics.Contains(intrinsic.Name) =>
                intrinsic.Arguments.Any(argument => IsFrameAddress(argument, frameBases)),
            _ => false
        };

    /// <summary>这个未绑定 live-in 是不是入口栈指针 <c>sp</c>/<c>wsp</c>。</summary>
    private static bool IsStackPointerLiveIn(string reason)
    {
        if (!reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        var rest = reason.AsSpan(LiveInPrefix.Length);
        var hash = rest.IndexOf('#');
        var register = hash >= 0 ? rest[..hash] : rest;
        return register.SequenceEqual("sp") || register.SequenceEqual("wsp");
    }

    /// <summary>
    /// 所有定义都来自前序未命名调用的浮点返回值（<c>v0</c> caller-saved 占位或 <c>v1..v3</c> HFA 通道 live-in）的局部：
    /// 它们跨接口快/慢路径汇合后仍可能被后续间接调用（如尾调用 <c>Rotate(bool, Vector2)</c>）作为 HFA 实参消费。
    /// 从实参表剪掉时转存到 <see cref="SemanticExpression.RuntimeIntrinsic.FloatRegisters"/>，交由虚分派按签名按需取用。
    /// </summary>
    private static HashSet<int> CollectFloatReturnPlaceholders(SemanticMethod method)
    {
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            if (!definitions.TryGetValue(target.Id, out var list))
            {
                definitions[target.Id] = list = [];
            }

            list.Add(value);
        }

        // 迭代不动点：接口快/慢路径汇合时，各臂把自己的 v0 / HFA 占位拷贝进同一个汇合局部（`v0#3162 = v0#3091; v0#3162 = v0#2947`）。
        // 只要某个局部的每一次定义要么直接是 v0 / HFA 占位、要么拷贝自已认定的浮点返回占位局部，它本身同样承载浮点返回占位。
        var result = new HashSet<int>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (id, values) in definitions)
            {
                if (result.Contains(id) || values.Count == 0)
                {
                    continue;
                }

                var allFloat = true;
                foreach (var value in values)
                {
                    var isDirect = value is SemanticExpression.Unknown { Reason: var reason }
                        && (reason.StartsWith(ClobberPrefix, StringComparison.Ordinal) && reason[ClobberPrefix.Length..].Trim() == "v0"
                            || LateHfaReturnElementFolding.Producer(reason) is not null);
                    var isCopy = value is SemanticExpression.Local copied && result.Contains(copied.Id);
                    if (!isDirect && !isCopy)
                    {
                        allFloat = false;
                        break;
                    }
                }

                if (allFloat)
                {
                    result.Add(id);
                    changed = true;
                }
            }
        }

        return result;
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlySet<int> placeholders,
        IReadOnlySet<int> floatReturnLocals,
        ref int pruned)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                var value = Rewrite(assign.Value, placeholders, floatReturnLocals, ref pruned);
                return ReferenceEquals(value, assign.Value)
                    ? assign
                    : assign with { Value = value };
            case SemanticStatement.Expression expression:
                var rewritten = Rewrite(expression.Value, placeholders, floatReturnLocals, ref pruned);
                return ReferenceEquals(rewritten, expression.Value)
                    ? expression
                    : expression with { Value = rewritten };
            case SemanticStatement.Return returned:
                if (returned.Value is null)
                {
                    return returned;
                }

                var returnedValue = Rewrite(returned.Value, placeholders, floatReturnLocals, ref pruned);
                return ReferenceEquals(returnedValue, returned.Value)
                    ? returned
                    : returned with { Value = returnedValue };
            default:
                return statement;
        }
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlySet<int> placeholders,
        IReadOnlySet<int> floatReturnLocals,
        ref int pruned)
    {
        expression = RewriteChildren(expression, placeholders, floatReturnLocals, ref pruned);
        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && intrinsic.Name.StartsWith("call.", StringComparison.Ordinal))
        {
            var keep = intrinsic.Arguments
                .Select(argument => !IsPlaceholder(argument, placeholders))
                .ToArray();
            var kept = intrinsic.Arguments
                .Where((_, index) => keep[index])
                .ToImmutableArray();
            if (kept.Length == intrinsic.Arguments.Length)
            {
                return expression;
            }

            pruned += intrinsic.Arguments.Length - kept.Length;
            var hasRegisters = !intrinsic.ArgumentRegisters.IsDefault && intrinsic.ArgumentRegisters.Length == intrinsic.Arguments.Length;
            var floatRegisters = intrinsic.FloatRegisters;
            if (intrinsic.Name == "call.indirect" && hasRegisters && floatReturnLocals.Count > 0)
            {
                List<SemanticExpression>? updated = null;
                for (var index = 0; index < intrinsic.Arguments.Length; index++)
                {
                    if (keep[index]
                        || intrinsic.Arguments[index] is not SemanticExpression.Local droppedLocal
                        || !floatReturnLocals.Contains(droppedLocal.Id)
                        || intrinsic.ArgumentRegisters[index] is not ['v', >= '0' and <= '7' and var digit])
                    {
                        continue;
                    }

                    var slot = digit - '0';
                    updated ??= floatRegisters.IsDefaultOrEmpty ? [] : [.. floatRegisters];
                    while (updated.Count <= slot)
                    {
                        updated.Add(SemanticExpression.Unknown.FloatRegisterHole);
                    }

                    if (SemanticExpression.Unknown.IsFloatRegisterHole(updated[slot]))
                    {
                        updated[slot] = droppedLocal;
                    }
                }

                if (updated is not null)
                {
                    floatRegisters = [.. updated];
                }
            }

            // 每个实参来自哪个寄存器与实参表一一对齐：删实参就删同一格的寄存器名，按寄存器绑定才认得出剩下的是谁。
            var registers = hasRegisters
                ? intrinsic.ArgumentRegisters.Where((_, index) => keep[index]).ToImmutableArray()
                : default;
            return intrinsic with { Arguments = kept, ArgumentRegisters = registers, FloatRegisters = floatRegisters };
        }

        if (expression is SemanticExpression.Call call
            && TryDropTrailingResidue(call.Arguments, placeholders, out var remaining, out var dropped))
        {
            pruned += dropped;
            return call with { Arguments = remaining };
        }

        return expression;
    }

    private static SemanticExpression RewriteChildren(
        SemanticExpression expression,
        IReadOnlySet<int> placeholders,
        IReadOnlySet<int> floatReturnLocals,
        ref int pruned) =>
        expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, placeholders, floatReturnLocals, ref pruned)
                    : null,
                Arguments = RewriteAll(call.Arguments, placeholders, floatReturnLocals, ref pruned)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteAll(intrinsic.Arguments, placeholders, floatReturnLocals, ref pruned)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, placeholders, floatReturnLocals, ref pruned),
                Right = Rewrite(binary.Right, placeholders, floatReturnLocals, ref pruned)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, placeholders, floatReturnLocals, ref pruned)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, placeholders, floatReturnLocals, ref pruned)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, placeholders, floatReturnLocals, ref pruned),
                Index = Rewrite(element.Index, placeholders, floatReturnLocals, ref pruned),
                Second = element.Second is { } second
                    ? Rewrite(second, placeholders, floatReturnLocals, ref pruned)
                    : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteAll(created.Arguments, placeholders, floatReturnLocals, ref pruned)
            },
            _ => expression
        };

    private static ImmutableArray<SemanticExpression> RewriteAll(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlySet<int> placeholders,
        IReadOnlySet<int> floatReturnLocals,
        ref int pruned)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(arguments.Length);
        foreach (var argument in arguments)
        {
            builder.Add(Rewrite(argument, placeholders, floatReturnLocals, ref pruned));
        }

        return builder.MoveToImmutable();
    }

    /// <summary>
    /// 已绑定调用的尾部：整宽掩码 / 与 0 比较过的占位寄存器是 AAPCS64 多出来的
    /// W 视图，不是用户实参。至少留一个实参，避免把 <c>Foo(残留)</c> 收成
    /// <c>Foo()</c>。裸占位不剥——那可能是丢失的枚举或对象。
    /// </summary>
    private static bool TryDropTrailingResidue(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlySet<int> placeholders,
        out ImmutableArray<SemanticExpression> remaining,
        out int dropped)
    {
        remaining = arguments;
        dropped = 0;
        if (arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        var kept = arguments;
        while (kept.Length > 1
            && SemanticAbi.IsRegisterResidue(
                kept[^1],
                value => IsPlaceholder(value, placeholders)))
        {
            kept = kept.RemoveAt(kept.Length - 1);
            dropped++;
        }

        remaining = kept;
        return dropped > 0;
    }
}
