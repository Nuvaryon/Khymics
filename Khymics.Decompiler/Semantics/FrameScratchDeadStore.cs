using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 帧暂存上的「宽访存死写」消除。
///
/// clang 把 sret 结果缓冲、按值结构体实参、HFA 成对寄存器搬运都落在栈上，一路
/// <c>ldp/stp</c> 对拷。这些对拷常常**只是转发**：目的区再没人读，值本身已经由语义语句
/// （<c>slot.set_x(结果局部)</c>、<c>list.Add(结果局部)</c>）带走 —— 于是整条链只剩字节搬运，
/// 每条却都落成一个 <c>Il2CppIntrinsics.Invoke</c> 残留。
///
/// 判据全部落在帧偏移 / 宽度 / 语句级读写上，与脚本、类型名、metadata 版本、Unity 版本无关：
/// <list type="number">
/// <item>基址必须能摊成「本帧地址」：<see cref="FrameAddresses.TryFlatten"/> 一路剥到
/// 丢失的入口 <c>sp</c> 开槽（<see cref="FramePointerAddressFolding.TryLostStackPointer"/>）；
/// 摊不出来的访存一律不碰，而且只有**常量位移**才参与区间比较。</item>
/// <item>待删的写区段 <c>[a, a+w)</c> 上不能有**任何**别的帧访存 —— 别的写算、读更算；
/// 区段宽度一律按 <c>stp q, q</c> 的上界 32 字节估大，估大只会少删、不会错删。</item>
/// <item>整个方法里不许有**逃逸的帧地址**：任何不在已登记访存地址操作数里的帧地址表达式
/// （传进调用、存进内存、参与别的算术）都算逃逸，一有就整方法放弃。地址没外流，
/// 别人就拿不到这段内存，删掉「没人读的写」不改变任何可观测值。</item>
/// <item>删除是单调的：写没了，只为它取值的读也成死读；下一轮再删，跑到不动点。</item>
/// </list>
/// 转发的链越长（sret → 临时 → 实参槽），这条规则一次收掉的就越多。
/// </summary>
public static class FrameScratchDeadStore
{
    /// <summary>删掉了几条语句。</summary>
    public readonly record struct Outcome(SemanticMethod Method, int Removed);

    /// <summary>单条宽访存的区段上界：<c>stp q, q</c> / <c>ldp q, q</c> = 32 字节。</summary>
    private const int WideWidth = 32;

    private static readonly bool Trace =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1";

    public static Outcome Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var removed = 0;
        while (true)
        {
            var definitions = SemanticDefinitions.Collect(method);
            var plan = Plan(method, definitions);
            if (plan.Count == 0)
            {
                return new Outcome(method, removed);
            }

            method = Rewrite(method, plan);
            removed += plan.Count;
        }
    }

    private static List<(int Block, int Statement)> Plan(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> definitions)
    {
        var empty = new List<(int Block, int Statement)>();
        var frameAddressSets = CollectFrameAddressSets(method, definitions);
        var scopes = new List<Scope>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                // 帧地址参与了别的东西（传进调用 / 存进内存 / 参与别的算术）：整方法放弃。
                if (!Describe(block.Statements[index], definitions, frameAddressSets, out var scope))
                {
                    return empty;
                }

                scope.Site = (block.Id, index);
                scopes.Add(scope);
            }
        }

        if (scopes.Count == 0)
        {
            return empty;
        }

        // ① 每个帧区段都被哪些访存碰过。宽度按上界估，估大只少删。
        var touched = new List<(Access Access, (int Block, int Statement) Site)>();
        foreach (var scope in scopes)
        {
            foreach (var access in scope.Accesses)
            {
                touched.Add((access, scope.Site));
            }
        }

        var outgoingRanges = StackArgumentBinding.OutgoingReads(method, definitions);

        // 一条语句若经多定义帧指针 phi 覆盖多个常量帧地址，必须所有候选目标区间都可删且不与任何读/不可删写/出参区重叠，该语句才可删。
        var dead = new HashSet<(int Block, int Statement)>();
        foreach (var scope in scopes)
        {
            if (scope.Accesses.Count == 0)
            {
                continue;
            }

            var storeAccesses = scope.Accesses.Where(a => a.IsStore).ToList();
            if (storeAccesses.Count > 0 && storeAccesses.All(access =>
                    access.CanDelete
                    && !outgoingRanges.Any(range => access.Start < range.End && range.Start < access.Start + access.Width)
                    && !touched.Any(other =>
                        !ReferenceEquals(other.Access, access)
                        && (!other.Access.IsStore || !other.Access.CanDelete)
                        && Overlaps(access, other.Access))))
            {
                dead.Add(scope.Site);
            }
        }

        if (dead.Count == 0)
        {
            return empty;
        }

        // ② 只为死写取值的读：`t = load(...)` 且所有引用 t 的语句都在要删的清单里。
        var uses = new Dictionary<int, List<(int Block, int Statement)>>();
        var readsFrame = new Dictionary<(int Block, int Statement), bool>();
        foreach (var scope in scopes)
        {
            readsFrame[scope.Site] = scope.Accesses.Any(access => !access.IsStore);
            foreach (var local in AllNodes(scope.Statement).OfType<SemanticExpression.Local>())
            {
                if (!uses.TryGetValue(local.Id, out var referenced))
                {
                    referenced = [];
                    uses[local.Id] = referenced;
                }

                referenced.Add(scope.Site);
            }
        }

        foreach (var scope in scopes)
        {
            if (dead.Contains(scope.Site)
                || !readsFrame.GetValueOrDefault(scope.Site)
                || scope.Statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } target,
                    Value: var rhs
                }
                || EvaluationEffects.AnyObservable(rhs))
            {
                continue;
            }

            if (uses.TryGetValue(target.Id, out var referenced)
                && referenced.All(site => site == scope.Site || dead.Contains(site)))
            {
                dead.Add(scope.Site);
            }
        }

        var plan = new List<(int Block, int Statement)>(dead);
        plan.Sort(static (left, right) => left.Block != right.Block
            ? left.Block.CompareTo(right.Block)
            : left.Statement.CompareTo(right.Statement));
        if (Trace)
        {
            Console.Error.WriteLine(
                $"[framedse] {method.Method.DeclaringType.Name}::{method.Method.Name}"
                + $" 删除 {plan.Count} 条语句（帧暂存上的死宽写）");
        }

        return plan;
    }

    /// <summary>两条区段有没有交叠。宽度都已按上界估大。</summary>
    private static bool Overlaps(Access left, Access right) =>
        left.Start < right.Start + right.Width && right.Start < left.Start + left.Width;

    private static SemanticMethod Rewrite(
        SemanticMethod method,
        List<(int Block, int Statement)> plan)
    {
        var doomed = plan.ToLookup(item => item.Block, item => item.Statement);
        var result = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            var drop = doomed[block.Id].ToHashSet();
            if (drop.Count == 0)
            {
                result.AddBlock(block);
                continue;
            }

            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(
                block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (!drop.Contains(index))
                {
                    statements.Add(block.Statements[index]);
                }
            }

            result.AddBlock(new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors));
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        return result;
    }

    /// <summary>
    /// 一条语句里的帧访存：登记区段、把地址操作数标成「已消费」，其余出现的帧地址算逃逸。
    /// 返回 false 表示这份方法不能做删除。
    /// </summary>
    private static bool Describe(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression> definitions,
        Dictionary<int, ImmutableArray<long>> frameAddressSets,
        out Scope scope)
    {
        scope = new Scope(statement);

        // 局部定义不算逃逸：`num = sp - 688`、`num2 = num + 8` 及仅由帧地址赋值的 phi 局部是算地址，不是把地址交出去。
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
            && TryFrameAddresses(target, definitions, frameAddressSets, out _))
        {
            return true;
        }

        var operands = new List<SemanticExpression>();

        // 语句级写：store.unknown / store.compound
        if (statement is SemanticStatement.StoreIntrinsic store && IsAddressAccess(store.Name))
        {
            var storeShape = AddressShapeOf(
                store.Name,
                store.Arguments,
                out var storeRoot,
                out var storeOffset);
            if (storeShape == AddressShape.Variable)
            {
                if (TryFrameAddresses(storeRoot, definitions, frameAddressSets, out _))
                {
                    return false;
                }
            }
            else if (storeShape == AddressShape.Constant)
            {
                operands.Add(storeRoot);
                scope.Accesses.Add(new Access(
                    IsStore: true,
                    CanDelete: !HasSideEffect(store),
                    Root: storeRoot,
                    Offset: storeOffset,
                    Width: WidthOf(store.AccessWidth)));
            }
        }

        // 表达式级访存：load.unknown / load.compound（lane 读的操作数是值，不是地址）。
        foreach (var node in AllNodes(statement))
        {
            if (node is not SemanticExpression.RuntimeIntrinsic intrinsic
                || !IsAddressAccess(intrinsic.Name))
            {
                continue;
            }

            var shape = AddressShapeOf(
                intrinsic.Name,
                intrinsic.Arguments,
                out var root,
                out var offset);
            if (shape == AddressShape.Variable)
            {
                if (TryFrameAddresses(root, definitions, frameAddressSets, out _))
                {
                    return false;
                }

                continue;
            }

            if (shape != AddressShape.Constant)
            {
                continue;
            }

            operands.Add(root);
            scope.Accesses.Add(new Access(
                IsStore: false,
                CanDelete: false,
                Root: root,
                Offset: offset,
                Width: WidthOf(intrinsic.AccessWidth)));
        }

        Resolve(scope, operands, definitions, frameAddressSets);

        // 逃逸扫描：除了已登记访存的地址操作数，别处都不许出现本帧地址。
        foreach (var node in AllNodes(statement))
        {
            if (scope.Consumed.Contains(node))
            {
                continue;
            }

            if (TryFrameAddresses(node, definitions, frameAddressSets, out var addresses))
            {
                if (Trace)
                {
                    Console.Error.WriteLine(
                        $"[framedse] 逃逸 @{addresses[0]}：{node.GetType().Name}"
                        + (node is SemanticExpression.Local escaping
                            ? $"#{escaping.Id}:{escaping.PreferredName}:{escaping.Type}"
                            : string.Empty)
                        + $"（语句 {statement.GetType().Name}）");
                }

                return false;
            }
        }

        return true;
    }

    /// <summary>把地址操作数算成绝对帧地址（多定义帧指针 phi 展开为其有限候选集）；摊不出来的访存丢掉（不是本帧，不能算逃逸）。</summary>
    private static void Resolve(
        Scope scope,
        List<SemanticExpression> operands,
        Dictionary<int, SemanticExpression> definitions,
        Dictionary<int, ImmutableArray<long>> frameAddressSets)
    {
        foreach (var operand in operands)
        {
            scope.Consume(operand);
        }

        var keep = new List<Access>(scope.Accesses.Count);
        foreach (var access in scope.Accesses)
        {
            if (TryFrameAddresses(access.Root, definitions, frameAddressSets, out var addresses))
            {
                foreach (var address in addresses)
                {
                    keep.Add(access with { Start = address + access.Offset });
                }
            }
        }

        scope.Accesses.Clear();
        scope.Accesses.AddRange(keep);
    }

    private enum AddressShape
    {
        /// <summary>不是带地址的访存。</summary>
        Absent,

        /// <summary>基址 + 常量位移。</summary>
        Constant,

        /// <summary>位移不是常量：区间说不清。</summary>
        Variable
    }

    private static AddressShape AddressShapeOf(
        string name,
        ImmutableArray<SemanticExpression> arguments,
        out SemanticExpression root,
        out long offset)
    {
        root = null!;
        offset = 0;
        SemanticExpression? displacement = null;

        if (name == "store.compound")
        {
            // (值低位, 值高位, 目标[, 位移]) 或 1 值 + (目标, 常量位移) 如 store.compound(q0, sp, 16)
            if (arguments.Length == 4)
            {
                root = arguments[2];
                displacement = arguments[3];
            }
            else if (arguments.Length == 3)
            {
                if (SemanticConstants.TryInt64(arguments[2], out _))
                {
                    root = arguments[1];
                    displacement = arguments[2];
                }
                else
                {
                    root = arguments[2];
                }
            }
            else
            {
                return AddressShape.Absent;
            }
        }
        else if (name is "load.unknown" or "load.compound" or "store.unknown")
        {
            // (…, 基址[, 位移])：读的基址在 0，store.unknown 的值在 0、基址在 1。
            var baseIndex = name.StartsWith("store.", StringComparison.Ordinal) ? 1 : 0;            if (arguments.Length <= baseIndex || arguments.Length > baseIndex + 2)
            {
                return AddressShape.Absent;
            }

            root = arguments[baseIndex];
            if (arguments.Length == baseIndex + 2)
            {
                displacement = arguments[baseIndex + 1];
            }
        }
        else
        {
            return AddressShape.Absent;
        }

        if (displacement is null)
        {
            return AddressShape.Constant;
        }

        if (!SemanticConstants.TryInt64(displacement, out offset))
        {
            return AddressShape.Variable;
        }

        return AddressShape.Constant;
    }

    private static bool IsAddressAccess(string name) =>
        name is "load.unknown" or "load.compound" or "store.unknown" or "store.compound";

    private static bool HasSideEffect(SemanticStatement.StoreIntrinsic store) =>
        AllNodes(store).Any(node => node is SemanticExpression.Call
            or SemanticExpression.NewObject
            or SemanticExpression.NewArray
            or SemanticExpression.RuntimeIntrinsic
            {
                Name: not ("load.unknown" or "load.compound" or "load.compound_part" or "load.register_lane"
                    or "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub" or "Default" or "Uninitialized")
            });

    private static int WidthOf(int accessWidth) =>
        accessWidth > WideWidth ? accessWidth : WideWidth;

    /// <summary>
    /// 为多定义帧指针局部（例如两条分支分别赋 <c>p = sp + 48</c> 与 <c>p = sp + 64</c>，汇合后 <c>store(0, p)</c>）
    /// 做有限集合不动点求解：只有全部赋值右值都是常量本帧地址（且不经 byref 修改）的局部才入表。
    /// </summary>
    private static Dictionary<int, ImmutableArray<long>> CollectFrameAddressSets(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> definitions)
    {
        var assignsByLocal = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!assignsByLocal.TryGetValue(target.Id, out var list))
                {
                    assignsByLocal[target.Id] = list = [];
                }

                list.Add(value);
            }
        }

        var byRefLocals = SemanticDefinitions.ByRefArguments(method);
        var sets = new Dictionary<int, ImmutableArray<long>>();
        for (var round = 0; round < 8; round++)
        {
            var changed = false;
            foreach (var (id, values) in assignsByLocal)
            {
                if (sets.ContainsKey(id) || byRefLocals.Contains(id) || values.Count == 0)
                {
                    continue;
                }

                var combined = new HashSet<long>();
                var allFrame = true;
                foreach (var value in values)
                {
                    if (!TryFrameAddresses(value, definitions, sets, out var addrs))
                    {
                        allFrame = false;
                        break;
                    }

                    foreach (var addr in addrs)
                    {
                        combined.Add(addr);
                        if (combined.Count > 16)
                        {
                            allFrame = false;
                            break;
                        }
                    }

                    if (!allFrame)
                    {
                        break;
                    }
                }

                if (allFrame && combined.Count > 0)
                {
                    sets[id] = [.. combined.Order()];
                    changed = true;
                }
            }

            if (!changed)
            {
                break;
            }
        }

        return sets;
    }

    private static bool TryFrameAddresses(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression> definitions,
        Dictionary<int, ImmutableArray<long>> frameAddressSets,
        out ImmutableArray<long> addresses)
    {
        if (TryFrameAddress(expression, definitions, out var single))
        {
            addresses = [single];
            return true;
        }

        if (FrameAddresses.TryFlatten(
                expression,
                definitions,
                null,
                chaseLoads: false,
                out var root,
                out var offset)
            && root is SemanticExpression.Local local
            && frameAddressSets.TryGetValue(local.Id, out var baseAddresses))
        {
            addresses = [.. baseAddresses.Select(addr => addr + offset)];
            return true;
        }

        addresses = default;
        return false;
    }

    /// <summary>表达式是不是「本帧地址」。摊到丢失的入口 <c>sp</c> 开槽才算。</summary>
    private static bool TryFrameAddress(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression> definitions,
        out long address)
    {
        address = 0;
        if (!FrameAddresses.TryFlatten(
                expression,
                definitions,
                null,
                chaseLoads: false,
                out var root,
                out var offset))
        {
            return false;
        }

        long baseOffset;
        if (root is SemanticExpression.Local local)
        {
            if (!definitions.TryGetValue(local.Id, out var defined)
                || !FramePointerAddressFolding.TryLostStackPointer(defined, out baseOffset))
            {
                return false;
            }
        }
        else if (!ReferenceEquals(root, expression)
            && FramePointerAddressFolding.IsZeroLikeBase(root))
        {
            // 必须真的剥过一层：光秃秃的 `Default()` / `0` 是一颗值，不是帧地址。
            baseOffset = 0;
        }
        else
        {
            return false;
        }

        address = baseOffset + offset;
        return true;
    }

    /// <summary>整棵表达式树（含 lambda 体里的语句）的先序展开。</summary>
    private static IEnumerable<SemanticExpression> AllNodes(SemanticStatement statement) =>
        SemanticExpressionWalk.Roots(statement).SelectMany(AllNodes);

    private static IEnumerable<SemanticExpression> AllNodes(SemanticExpression expression)
    {
        yield return expression;
        if (expression is SemanticExpression.Lambda lambda)
        {
            foreach (var body in lambda.BodyStatements)
            {
                foreach (var node in AllNodes(body))
                {
                    yield return node;
                }
            }

            yield break;
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            foreach (var node in AllNodes(child))
            {
                yield return node;
            }
        }
    }

    private sealed record Access(
        bool IsStore,
        bool CanDelete,
        SemanticExpression Root,
        long Offset,
        int Width)
    {
        public long Start { get; init; }
    }

    private sealed class Scope(SemanticStatement statement)
    {
        public (int Block, int Statement) Site { get; set; }

        public SemanticStatement Statement { get; } = statement;

        public List<Access> Accesses { get; } = [];

        /// <summary>已登记访存的地址操作数里的节点：出现在这里不算逃逸。</summary>
        public HashSet<SemanticExpression> Consumed { get; } =
            new(ReferenceEqualityComparer.Instance);

        public void Consume(SemanticExpression expression)
        {
            foreach (var node in AllNodes(expression))
            {
                Consumed.Add(node);
            }
        }
    }
}
