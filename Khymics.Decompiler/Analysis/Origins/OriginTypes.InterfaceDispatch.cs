using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>
/// 虚派发 / 接口派发的定性：沿运行时的两张表（libil2cpp 的不变量，位移来自画像）把
/// 「对象的类 → 接口位移表 → 虚表里的那一格 → MethodInfo」一路说清。
/// <list type="bullet">
/// <item><c>klass-&gt;interfaceOffsets</c> 是一列 <c>Il2CppRuntimeInterfaceOffsetPair { interfaceType, offset }</c>：表头加整数对还在表里
/// （循环里往前挪的指针、按下标算的地址都是）；</item>
/// <item>一对的 <c>offset</c> 是哪个接口的，由读它的地方受哪次「同一对的 <c>interfaceType</c> == 接口类」的判断支配定——表在类初始化之后不再变，
/// 判断成立的那条边之后同一个地址上还是那一对；</item>
/// <item><c>klass-&gt;vtable[offset + n]</c> 是那个接口第 n 个方法在这个类上的实现（<c>VirtualInvokeData { methodPtr, method }</c>）。</item>
/// </list>
/// 每一步都是「这颗值是什么」的事实，不看指令怎么排：查找写成循环、展开成几段、按下标还是按指针走、慢路径在不在，结论一样。
/// </summary>
public sealed partial class OriginTypes
{
    private SsaDominance? _dominance;
    private List<(SsaValueId Left, SsaValueId Right, BlockId Entered)>? _equalities;

    /// <summary>接口位移表与虚表的布局：表头在类里的位移、一对 / 一格的字节数、用到的成员在一对 / 一格里的位移。</summary>
    private readonly record struct DispatchTables(
        long Offsets,
        long PairSize,
        long PairOffset,
        long Table,
        long EntrySize,
        long PointerMember,
        long MethodMember);

    private DispatchTables? DispatchLayout()
    {
        if (runtime?.RuntimeLayout is not { InterfaceDispatch: { InterfaceOffsetPairSize: > 0 } dispatch } layout)
        {
            return null;
        }

        var pair = layout.Structures?.Find("Il2CppRuntimeInterfaceOffsetPair")
            ?? layout.Structures?.Find("Il2CppRuntimeInterfaceData");
        var entry = layout.Structures?.Find("VirtualInvokeData");
        return new DispatchTables(
            dispatch.InterfaceOffsets,
            dispatch.InterfaceOffsetPairSize,
            pair?.Member("offset")?.Offset ?? layout.PointerSize,
            dispatch.Vtable,
            entry is { Size: > 0 } ? entry.Size : 2 * layout.PointerSize,
            entry?.Member("methodPtr")?.Offset ?? 0,
            entry?.Member("method")?.Offset ?? layout.PointerSize);
    }

    private static long Modulo(long value, long size) => ((value % size) + size) % size;

    /// <summary>
    /// 指针挪 <paramref name="offset"/> 之后还是不是同一种东西：接口位移表里的位置挪了还在表里（落在一对里的位移跟着变），别的只有不挪才是。
    /// </summary>
    private RootType? Shifted(RootType type, long offset)
    {
        if (offset == 0)
        {
            return type;
        }

        return type.Runtime == RuntimeKind.InterfaceOffsets && DispatchLayout() is { } layout
            ? type with { Address = (ulong)Modulo(unchecked((long)type.Address + offset), layout.PairSize) }
            : null;
    }

    /// <summary>
    /// 地址落在哪个类的接口位移表里：恰有一个根是表里的位置、系数是 1，其余各项都是整数对（下标 × 一对的字节数）。
    /// 给出那个类的根，以及地址落在一对里的位移。
    /// </summary>
    private (OriginRoot Klass, long Inner)? InterfacePairAt(LinearForm address)
    {
        if (address.Width != 64 || address.IsConstant || DispatchLayout() is not { } layout)
        {
            return null;
        }

        (OriginRoot Klass, long Inner)? found = null;
        foreach (var (root, coefficient) in address.Terms)
        {
            if (coefficient == 1
                && found is null
                && root.Kind is OriginRootKind.Memory or OriginRootKind.Phi or OriginRootKind.Select
                && TypeOf(root) is { Runtime: RuntimeKind.InterfaceOffsets, Anchor: { } klass, Address: var inner })
            {
                found = (klass, unchecked((long)inner));
                continue;
            }

            if (coefficient % layout.PairSize != 0)
            {
                return null;
            }
        }

        return found is var (anchor, within) ? (anchor, Modulo(within + address.Constant, layout.PairSize)) : null;
    }

    /// <summary>
    /// 这颗根是不是「某个接口在某个类的虚表里的起始槽号」：读出来的那一格本身，或者它（32 位）经线性缩放与非负小偏移
    /// （如 <c>add w9, w9, #slot</c> 后 <c>add x8, klass, w9, uxtw #4</c>）扩展到 64 位的结果。
    /// 给出接口位移定性、内部系数与内部常量偏移（在扩展前的值域里）。
    /// </summary>
    private (RootType Typed, long InnerScale, long InnerConstant)? InterfaceOffsetOf(OriginRoot root)
    {
        var source = root;
        var innerScale = 1L;
        var innerConstant = 0L;
        if (root.Kind is OriginRootKind.SignExtended or OriginRootKind.ZeroExtended)
        {
            var form = facts.FormOf(root.Value);
            if (form.Terms.Count != 1)
            {
                return null;
            }

            var term = form.Terms.First();
            source = term.Key;
            innerScale = term.Value;
            innerConstant = form.Constant;
            // pair->offset 与接口槽号都是很小的非负槽号（< 65536），32 位加法 / 左移不会回绕。
            if (innerScale <= 0 || innerConstant < 0)
            {
                return null;
            }
        }

        return source.Kind == OriginRootKind.Memory && TypeOf(source) is { Runtime: RuntimeKind.InterfaceOffset } typed
            ? (typed, innerScale, innerConstant)
            : null;
    }

    /// <summary>
    /// 地址落在虚表的哪一格里（<c>VirtualInvokeData</c>）、那一格声明的是哪个方法：
    /// <list type="bullet">
    /// <item>根本身就是指向一格的指针（查询 helper 交回的、汇合出来的）；</item>
    /// <item>对象的类 + 虚表位移 + 槽号 × 格宽：槽号按静态类型的虚表数（派生类的虚表以基类的为前缀）；</item>
    /// <item>对象的类 + 虚表位移 +（接口在这个类里的起始槽号 + n）× 格宽：那个接口的第 n 个方法。起始槽号必须是从同一个类的接口位移表里读的。</item>
    /// </list>
    /// 给出方法和地址落在格里的位移。
    /// </summary>
    private (MethodKey Method, long Inner)? InvokeDataAt(LinearForm address)
    {
        if (address.Width != 64 || address.IsConstant || DispatchLayout() is not { } layout)
        {
            return null;
        }

        if (address.TrySingleRoot(out var single, out var offset))
        {
            var owner = TypeOf(single);
            if (owner is { Runtime: RuntimeKind.InvokeData, Method: { } held })
            {
                return offset >= 0 && offset < layout.EntrySize ? (held, offset) : null;
            }

            return owner is { Runtime: RuntimeKind.ObjectKlass, Subject: { } receiver }
                   && offset >= layout.Table
                   && virtualMethodAt?.Invoke(receiver, (int)((offset - layout.Table) / layout.EntrySize)) is { } slotted
                ? (slotted, (offset - layout.Table) % layout.EntrySize)
                : null;
        }

        if (address.Terms.Count != 2 || address.Constant < layout.Table || interfaceMethodAt is null)
        {
            return null;
        }

        foreach (var (root, coefficient) in address.Terms)
        {
            if (coefficient != 1 || root.Kind == OriginRootKind.EntryStack || TypeOf(root).Runtime != RuntimeKind.ObjectKlass)
            {
                continue;
            }

            var (other, scale) = address.Terms.First(term => term.Key != root);
            if (InterfaceOffsetOf(other) is not var (offsetType, innerScale, innerConstant)
                || offsetType is not { Subject: { } itf, Anchor: { } anchor }
                || anchor != root
                || scale * innerScale != layout.EntrySize
                || (scale * innerConstant) % layout.EntrySize != 0)
            {
                return null;
            }

            var addedSlots = (scale * innerConstant) / layout.EntrySize;
            var slot = ((address.Constant - layout.Table) / layout.EntrySize) + addedSlots;
            return slot is >= 0 and < ushort.MaxValue
                   && interfaceMethodAt(itf, (int)slot) is { } declared
                ? (declared, (address.Constant - layout.Table) % layout.EntrySize)
                : null;
        }

        return null;
    }

    /// <summary>
    /// 读的是这两张表里按下标算出来的一格时的定性；地址不在这两张表里为空（照常规走）。
    /// </summary>
    private RootType? DispatchCell(MemorySite site, LinearForm address)
    {
        if (DispatchLayout() is not { } layout)
        {
            return null;
        }

        if (InterfacePairAt(address) is var (klass, inner))
        {
            // 一对的 offset：是哪个接口的，看读它的地方受哪次判断支配。interfaceType 那一格是表里的某个接口类，静态说不出是哪个。
            if (inner != layout.PairOffset)
            {
                return RootType.Unknown("via:interface-pair");
            }

            return GuardingInterface(site, address.Offset(-layout.PairOffset)) is { } itf
                ? RootType.OfRuntime(RuntimeKind.InterfaceOffset, itf, anchor: klass)
                : RootType.Unknown("via:interface-offset-unguarded");
        }

        if (address.Terms.Count == 2 && InvokeDataAt(address) is var (method, within))
        {
            return within == layout.MethodMember
                ? RootType.OfRuntime(RuntimeKind.VirtualMethod, method: method)
                : RootType.Unknown("via:invoke-data");
        }

        return null;
    }

    /// <summary>
    /// 读一对的 <c>offset</c> 的地方受「这一对的 <c>interfaceType</c> == 某个接口类」支配时，那个接口。
    /// 判断是一次相等比较：一边是从这一对的起点（<paramref name="pair"/>，线性形相同就是同一个地址）整格读出来的值，另一边定性为接口的 <c>Il2CppClass</c>；
    /// 相等时进的那个块只有这一条入边、并且支配读的地方。表在类初始化之后不变，所以从判断到读之间不必再看有没有写。
    /// 找不到、或者几次判断说的不是同一个接口时为空。
    /// </summary>
    private TypeKey? GuardingInterface(MemorySite read, LinearForm pair)
    {
        _equalities ??= Equalities();
        if (_equalities.Count == 0)
        {
            return null;
        }

        _dominance ??= new SsaDominance(facts.Method);
        TypeKey? found = null;
        foreach (var (left, right, entered) in _equalities)
        {
            if (!_dominance.Dominates(entered, read.Block)
                || (ComparedPairType(left, right, pair) ?? ComparedPairType(right, left, pair)) is not { } itf)
            {
                continue;
            }

            if (found is { } seen && !seen.Equals(itf))
            {
                return null;
            }

            found = itf;
        }

        return found;
    }

    private TypeKey? ComparedPairType(SsaValueId loaded, SsaValueId klass, LinearForm pair) =>
        facts.FormOf(loaded).TrySingleRoot(out var cell, out var moved)
        && moved == 0
        && cell.Kind == OriginRootKind.Memory
        && facts.LoadOf(cell.Value) is { Values.Length: 1, Size: 8 } site
        && Through(site.Address).Equals(pair)
        && facts.Classify(Through(facts.FormOf(klass))) is { Kind: AddressKind.Rooted, Offset: 0 } compared
        && TypeOf(compared.Base) is { Runtime: RuntimeKind.Klass, Subject: { } itf }
            ? itf
            : null;

    /// <summary>
    /// 方法里所有「两颗 64 位值相等时进某个块」的边：块以 <c>b.eq</c> / <c>b.ne</c> 结尾、标志来自一次 <c>cmp</c>，相等时去的那个块只有这一条入边
    /// （进了那个块就是判断成立）。
    /// </summary>
    private List<(SsaValueId Left, SsaValueId Right, BlockId Entered)> Equalities()
    {
        var found = new List<(SsaValueId Left, SsaValueId Right, BlockId Entered)>();
        foreach (var block in facts.Method.Blocks.Values)
        {
            var branch = block.Operations.LastOrDefault(operation => operation.Opcode is not (MachineOpcode.Nop or MachineOpcode.Phi));
            var mnemonic = branch?.Attributes?.GetValueOrDefault("mnemonic");
            if (branch is not { Opcode: MachineOpcode.ConditionalBranch, Inputs.Length: >= 1 }
                || block.Edges.IsDefaultOrEmpty
                || mnemonic is not ("b.eq" or "b.ne")
                || facts.DefinitionOf(branch.Inputs[0]) is not ({ Opcode: MachineOpcode.Compare, Inputs.Length: 2 } compare, _)
                || compare.Attributes?.GetValueOrDefault("mnemonic") != "cmp"
                || compare.Attributes?.GetValueOrDefault("comparison-operation") is not null
                || compare.Inputs.Any(input => !facts.Method.Values.TryGetValue(input, out var value) || value.Width != 64))
            {
                continue;
            }

            var taken = block.Edges.Where(edge => edge.Kind == ControlFlowEdgeKind.True).Select(edge => edge.Target).ToArray();
            var fallthrough = block.Edges.Where(edge => edge.Kind == ControlFlowEdgeKind.False).Select(edge => edge.Target).ToArray();
            if (taken is not [{ } whenTrue] || fallthrough is not [{ } whenFalse] || whenTrue == whenFalse)
            {
                continue;
            }

            var entered = mnemonic == "b.eq" ? whenTrue : whenFalse;
            if (facts.Method.Blocks.TryGetValue(entered, out var target) && target.Predecessors.Length == 1)
            {
                found.Add((compare.Inputs[0], compare.Inputs[1], entered));
            }
        }

        return found;
    }

    /// <summary>
    /// 接口派发的查询 helper（<c>Class::GetInterfaceInvokeDataFromVTable(obj, itf, slot)</c>，内联查找没找到时走的慢路径）交回的那一格声明的方法：
    /// 接口类实参定性为 <c>Il2CppClass</c>、槽号是常数。连查带调的 invoker 不是查询，不答。
    /// </summary>
    private MethodKey? InterfaceLookupResult(SsaOperation call)
    {
        if (interfaceMethodAt is null
            || helperOf?.Invoke(call) is not { Operation: RuntimeOperation.Interface, ArgumentMap: { IsDefaultOrEmpty: false, Length: >= 3 } map } helper
            || helper.Name == HelperWrapperBinder.InterfaceInvokerName
            || CallSlots.Registers(call) is not { } slots
            || Argument(map[1]) is not { } klass
            || Argument(map[2]) is not { } slot)
        {
            return null;
        }

        var number = facts.FormOf(slot);
        return number.IsConstant
               && number.Constant is >= 0 and < ushort.MaxValue
               && facts.Classify(Through(facts.FormOf(klass))) is { Kind: AddressKind.Rooted, Offset: 0 } passed
               && TypeOf(passed.Base) is { Runtime: RuntimeKind.Klass, Subject: { } itf }
            ? interfaceMethodAt(itf, (int)number.Constant)
            : null;

        SsaValueId? Argument(int register) =>
            register is >= 0 and <= 7
            && Array.IndexOf(slots, "x" + register) is >= 0 and var index
            && index < call.Inputs.Length
                ? call.Inputs[index]
                : null;
    }

    /// <summary>这次调用是接口派发的查询 helper（交回虚表里的一格）。</summary>
    public bool IsDispatchLookup(SsaOperation call) => InterfaceLookupResult(call) is not null;

    /// <summary>
    /// 经 invoker 协议调的方法是从虚表的一格里取的，而那一格的地址是汇合出来的（内联查找与查询 helper 各算一份）时，那个汇合。
    /// </summary>
    public SsaValueId? InvokedThroughJoin(SsaOperation call) =>
        CallSlots.TargetInput(call) is { } target
        && MemberRead(call.Inputs[target]) is var (holder, _)
        && holder.Kind == OriginRootKind.Memory
        && facts.LoadOf(holder.Value) is { } site
        && Through(site.Address).TrySingleRoot(out var entry, out _)
        && entry.Kind == OriginRootKind.Phi
        && TypeOf(entry).Runtime == RuntimeKind.InvokeData
            ? entry.Value
            : null;

    /// <summary>
    /// 这个访存点读的是运行时自己的结构（类、接口位移表、虚表、MethodInfo、RGCTX……）里的一格：不会出错，源码里也看不见。
    /// 托管的存储（静态字段、值类型的值）不算。
    /// </summary>
    public bool ReadsRuntimeStructure(MemorySite site)
    {
        var address = Through(site.Address);
        if (site.IsStore || address.Width != 64)
        {
            return false;
        }

        foreach (var (root, coefficient) in address.Terms)
        {
            if (coefficient == 1
                && root.Kind != OriginRootKind.EntryStack
                && TypeOf(root).Runtime is not (null or RuntimeKind.StaticStorage or RuntimeKind.ValuePointer))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 间接调用的目标是虚表一格里的 <c>methodPtr</c>（<c>VirtualInvokeData.methodPtr</c>，虚调用 / 接口调用的标准写法）：那一格声明的方法。
    /// 跑的是接收者的类上的实现，签名按声明的这个。
    /// </summary>
    private MethodKey? CalledThroughInvokeData(SsaOperation call) =>
        DispatchLayout() is { } layout
        && CallSlots.TargetInput(call) is { } target
        && facts.FormOf(call.Inputs[target]).TrySingleRoot(out var pointer, out var moved)
        && moved == 0
        && pointer.Kind == OriginRootKind.Memory
        && facts.LoadOf(pointer.Value) is { } site
        && InvokeDataAt(Through(site.Address).Offset(LaneOffset(site, pointer.Value))) is var (method, inner)
        && inner == layout.PointerMember
            ? method
            : null;
}
