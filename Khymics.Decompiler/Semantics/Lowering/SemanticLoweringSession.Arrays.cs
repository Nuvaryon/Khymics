using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// il2cpp 数组访问的惯用式还原。
///
/// <c>Il2CppArray</c> 的布局是运行时的硬事实（il2cpp 源码 <c>il2cpp-object-internals.h</c>：
/// <c>Il2CppObject{klass, monitor}</c> 之后是 <c>bounds</c>、<c>max_length</c>，再往后是
/// <c>Il2CppArraySize.vector[]</c>），64 位下即 klass@0、monitor@8、bounds@16、
/// max_length@24、元素区@32。于是编译器发出的
/// <c>ldr w9, [x8, #24]</c> 就是 <c>array.Length</c>，
/// <c>ldr x0, [x8, xi, lsl #3]</c> 就是 <c>array[i - 4]</c>（下标带 32/元素宽 的头部偏置）。
///
/// 不认这两条，一个 <c>for</c> 循环里的每次元素访问都会留下两条 <c>load.unknown</c> 和一个
/// 看不出含义的偏置常量——这是产物与源码结构差距最大的一处。前提是基址确实带数组类型，
/// 类型不确定时一律不猜。
/// </summary>
internal sealed partial class SemanticLoweringSession
{
    private Dictionary<SsaValueId, SsaOperation>? _definitions;

    /// <summary>
    /// 把"读字段"这一处已知的托管类型顺着拷贝与 φ 铺开。
    ///
    /// SSA 的类型只到寄存器宽度，托管类型的唯一来源是元数据绑定（字段类型、调用签名），
    /// 而绑定发生在 lowering 里、逐条进行；于是 <c>arr = this._items</c> 拿到了
    /// <c>Transform[]</c>，循环头部 φ 汇合出来的那个值却仍是 64 位整数，数组惯用式在真正
    /// 用它的地方就认不出来了。这里先把字段读的类型播散到不动点，再开始 lowering。
    ///
    /// 只沿"更具体"的方向走，且 φ 的各条边必须给出同一个类型；有分歧就不定型，宁可留下
    /// 未建模的读，也不冒充一个类型。
    /// </summary>
    /// <summary>
    /// 一次读每一路的字节数（<c>ldp</c> 是 size 的一半）比标量字段（整数、浮点、枚举、引用、指针）的存储宽度大。
    /// 值类型字段不在此列：按字段整颗读、读宽于值本身的拷贝另有折叠认。
    /// </summary>
    private bool IsWiderThanScalarField(SsaOperation operation, TypeConstraint fieldType)
    {
        if (operation.Attributes?.GetValueOrDefault("size") is not { } text
            || !int.TryParse(text, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture, out var size)
            || size <= 0)
        {
            return false;
        }

        var lane = operation.Attributes.ContainsKey("pair") ? size / 2 : size;
        int? storage = fieldType switch
        {
            TypeConstraint.Integer { Width: var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.Float { Width: var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Enum { Underlying.Width: var bits } => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => _abi.PointerSize,
            _ => null
        };
        return storage is { } bytes && lane > bytes;
    }

    /// <summary>
    /// 不超过 4 字节的读落在值类型字段的起点（<c>ldr s0, [x8, #currentPosition]</c>）：读出来的是起点上恰好那么宽的标量
    /// （<c>currentPosition.x</c>），不是整颗值类型；按字段类型定成 Vector3，这个局部的每次比较 / 运算都会被写成 <c>(int)vector3</c>。
    /// 起点上没有恰好那么宽的叶子时不定型。8 字节的读起点上恰好有一个 8 字节的叶子（引用 / long / double）时读的也是它
    /// （g4 ConfMgr.ParseJson：`ldr x8, [this, #h5Config]` 读的是 H5Config 首字段 Urls 那个 List 引用，定成整颗 H5Config 之后
    /// 内联 List.Clear / Add 的 `_size`、`_version` 都按 H5Config 的字段解，成了 `urls2.RvCanCloseTime = …`，错码）；
    /// 起点上的叶子不是 8 字节（HFA 的 x、y 按一个 d 寄存器读）时惯例上就是那颗值类型，照旧。
    /// </summary>
    private TypeConstraint? NarrowReadType(SsaOperation operation, TypeConstraint fieldType)
    {
        if (fieldType is not TypeConstraint.ManagedValue { Type: { } valueType }
            || !TryAttributeInt(operation, "size", out var size)
            || size is <= 0 or > 8
            || _resolvers.Fields is not IInstanceFieldLookup lookup
            || lookup.UnboxedInstanceSize(valueType) is not int whole)
        {
            return fieldType;
        }

        // `ldp s0, s1`（pair=true、每路 4 字节 32 位标量浮点）读出的是 HFA 的第 0 / 第 1 条标量通道；
        // Outputs[0] 装的是单条 32 位 float（如 .x），不是整颗 8 字节 Vector2。
        // 把它种成 val Vector2 会顺着 fcsel / phi 污染标量通道，导致调用打包把 s1（.y）整路丢掉。
        if (operation.Attributes?.ContainsKey("pair") == true)
        {
            var laneSize = size / 2;
            if (laneSize == 4
                && whole > 4
                && operation.Outputs.Length >= 1
                && _source.Values.TryGetValue(operation.Outputs[0], out var firstOut)
                && firstOut.Width == 32)
            {
                var pairProbe = new SemanticExpression.Field(new FieldKey(valueType, string.Empty), null, true, fieldType, EvidenceSet.Empty);
                return LeafAtStart(pairProbe, 4)?.Type;
            }

            return fieldType;
        }

        if (whole <= size)
        {
            return fieldType;
        }

        var probe = new SemanticExpression.Field(new FieldKey(valueType, string.Empty), null, true, fieldType, EvidenceSet.Empty);
        return size == 8
            ? LeafAtStart(probe, size)?.Type ?? fieldType
            : LeafAtStart(probe, size)?.Type;
    }

    private void InferManagedTypes()
    {
        var operations = _source.Blocks.Values
            .SelectMany(block => block.Operations)
            .ToArray();

        // 一到冲突就永久作废：同一个 SSA 值从两条边收到不同托管类型时，谁都不比谁更硬，
        // 继续让它定型只会把一条错误的类型顺着 φ 链撒满整个方法。
        var conflicts = new HashSet<SsaValueId>();

        // IL2CPP_TRACE_SEEDS=1：每颗种子（哪颗 SSA 值、什么类型）。
        var traceSeeds = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SEEDS") == "1";
        void Seed(SsaValueId id, TypeConstraint? type)
        {
            if (type is null or TypeConstraint.Unknown || conflicts.Contains(id))
            {
                return;
            }

            if (traceSeeds)
            {
                Console.Error.WriteLine($"[seed] {(_source.Values.TryGetValue(id, out var seeded) ? seeded.Variable : "?")}#{id.Id} {SemanticDump.Type(type)}");
            }

            if (_inferred.TryGetValue(id, out var existing))
            {
                if (!TypeConstraintShape.Same(existing, type))
                {
                    _inferred.Remove(id);
                    conflicts.Add(id);
                }

                return;
            }

            _inferred[id] = type;
        }

        // 入口寄存器承载的 this / 形参类型是签名里的硬事实，和字段读的类型一样硬。以前这里
        // 只有"字段读 + 调用返回"两个种子，于是任何一处 `ldr x8, [this, #off]` 之后
        // `ldr x9, [x8, #off2]`（字段读链）的宿主类型都得靠 ReceiverDeclaringType 那套
        // 单跳拷贝链回溯，φ 汇合过、寄存器搬过一次就断——而实测字段解析失败里 3/4 的
        // 接收者正是"某次字段读的结果"。把签名当种子播出去，链才接得上。
        // 签名种子（this / 形参）可整体关掉做 A/B。
        if (SignatureSeedsEnabled())
        {
            if (!_methodModel.IsStatic && _methodModel.ReceiverValue is { } receiverValue)
            {
                Seed(receiverValue, ReceiverConstraint());
            }

            foreach (var parameter in _methodModel.Parameters)
            {
                // 多寄存器的形参是 struct/HFA 摊在几个寄存器上的分量，逐个标成整颗值类型会
                // 把 lane 当成对象；只给"单寄存器"的形参定型。单寄存器里既可能是指针语义
                // （类实例引用、ref/out、大结构体按指针传递），也可能是一颗**小值类型**
                // （枚举、8 字节以内的结构体）——后者同样要播：不播它，后面读它的字段 /
                // 分量 / 整颗拷贝全都因为"宿主类型未知"落成 invoke（实测宽访存失败点
                // 全是 `owner=?Integer`）。
                if (parameter.ComponentValues.IsDefault
                    || parameter.ComponentValues.Length != 1
                    || parameter.Type is not (TypeConstraint.ManagedReference
                        or TypeConstraint.ManagedByRef
                        or TypeConstraint.ManagedValue
                        or TypeConstraint.Enum))
                {
                    continue;
                }

                Seed(parameter.ComponentValues[0], parameter.Type);
            }
        }

        // 读内存的种子放到后面按接收者定型的先后问（见 SeedLoads）：字段解析器看得见会话推出来的类型时答案才是闭合的。
        foreach (var operation in operations)
        {
            if (operation.Opcode == MachineOpcode.Load)
            {
                continue;
            }

            // 调用的返回类型同样是硬事实。`arr = s.ToCharArray()` 的结果不定型，后面那条
            // `ldr w9, [arr, #24]` 就认不出是 `arr.Length`——判据要求基址带数组类型。
            //
            // **值类型返回也要播**：`Vector3 v = transform.position` 这种属性调用在产物里
            // 就是"返回值寄存器（HFA 时 v0）+ 按 lane 取分量"。结果值没有托管类型时，
            // 后面每一条 `.x/.y/.z`（或结构体字段读/整颗拷贝）都因为"聚合体类型未知"
            // 而留在 `load.compound_part` / `load.unknown` 里——Unity 项目里属性返回
            // Vector2/3/4、Color、Rect 的地方遍地都是。ABI 分类由 ReturnRegister 决定，
            // 与脚本、类型名、Unity 版本无关。
            //
            // 共享泛型实现的声明返回是 T 代换成 object 的那一份（GetComponentsInChildren<object> 返回 object[]）；
            // 隐藏 MethodInfo 说明的实例返回才是这次调用的类型，与调用结点上的类型同一来源（InstanceReturnType）。
            if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall
                && _resolvers.Calls?.ResolveCall(_source, operation) is { CanRewrite: true, Value: { } target }
                && (InstanceReturnType(operation, target) ?? target.ReturnType)
                    is TypeConstraint.ManagedReference { Type: not null } returnType
                && ResultValue(operation, returnType) is { } result)
            {
                Seed(result, returnType);
                continue;
            }

            // 分配：Object::New(klass) 返回 klass 的一个实例。clang 把几处分配的同一段构造尾巴合并时，
            // 汇合的那颗值只能从这里得到类型，尾巴里的字段写才解得出来。
            if (AllocatedObjectType(operation) is { } allocated
                && ResultValue(operation, allocated) is { } instance)
            {
                Seed(instance, allocated);
            }
        }

        SeedLoads(operations, conflicts, Seed);
        if (_inferred.Count == 0)
        {
            return;
        }

        PropagateInferred(operations, conflicts);

        // 栈槽上的类型传递要等第一轮铺完（存进槽的值得先有类型）再补一轮，
        // 补到东西就再铺一次：`str x8,[sp,#k]` 之后 `ldr x9,[sp,#k]` 才有类型。
        if (SeedStackSlotReloads(operations, Seed))
        {
            PropagateInferred(operations, conflicts);
        }
    }

    /// <summary>按「接收者已经有类型」一轮一轮问字段的上限：一条 <c>a.b.c.d</c> 链每轮往前走一跳以上，到没有进展就停。</summary>
    private const int LoadSeedRounds = 16;

    /// <summary>
    /// 读内存的种子：字段读按字段类型，经 ref / out 形参的读按被指类型。
    ///
    /// 字段解析器是逐条查询的，接收者是什么类型它只看得见会话已经推出来的那些
    /// （<see cref="FactDbSemanticAdapters.InstallValueTypeHints"/>）。以前这些读和调用返回、分配在同一遍里问，那时提示还没装上：
    /// <c>world.Resize(n).Items</c> 的接收者是调用结果 <c>ExposedList&lt;float&gt;</c>，解析器看不见这个闭合类型，只能自己从调用的声明
    /// 返回类型反推出泛型定义，字段类型给的是定义上的 <c>T[]</c>；降层再问同一条读时提示装上了，答案是 <c>float[]</c>——同一次读，
    /// 局部按种子定成 <c>T[]</c>、值是 <c>float[]</c>。那颗 T 在这个方法里没有意义：元素读成了「T 的引用」，<c>stp s0, s1</c> 按 4 字节
    /// 存进帧的 float 读回来时说不出它多宽（spine PathConstraint.ComputeWorldPositions 的 <c>load.compound_part(item, 0)</c>）。
    ///
    /// 所以先把不靠解析器的种子（签名、调用返回、分配）铺开，再按接收者已经有类型的先后一轮一轮问：每轮先把类型沿拷贝 / φ 铺一遍、
    /// 作废解析器按旧提示记下的答案，再问这一轮接收者有了类型的那些读。没有进展时，接收者始终没有类型的读照旧问一遍
    /// （解析器自己沿字段链 / 调用结果反推，与以前相同）。
    /// </summary>
    private void SeedLoads(
        IReadOnlyList<SsaOperation> operations,
        HashSet<SsaValueId> conflicts,
        Action<SsaValueId, TypeConstraint?> seed)
    {
        var pending = operations
            .Where(operation => operation.Opcode == MachineOpcode.Load && operation.Outputs.Length > 0)
            .ToList();
        if (pending.Count == 0)
        {
            return;
        }

        var adapters = _resolvers.Fields as FactDbSemanticAdapters;
        void Ask(SsaOperation operation)
        {
            if (_resolvers.Fields?.ResolveField(_source, operation) is { CanRewrite: true } binding
                && binding.Value.FieldType is not TypeConstraint.Unknown)
            {
                // 读进来的这一路比字段宽（`ldp q0, q1, [entry]` 的第一路是 16 字节，偏移 0 上的 int 只是它的前 4 字节）：
                // 这一路是整段字节，不是那个字段，按字段定型会把同一路里后面的字段丢掉。
                if (!IsWiderThanScalarField(operation, binding.Value.FieldType))
                {
                    seed(operation.Outputs[0], NarrowReadType(operation, binding.Value.FieldType));
                }

                return;
            }

            // ref/out 形参在机器码里是一枚指针：`ldr x8, [x0]` 读出来的是**被指的那个值**。
            // 被指类型是引用类型（T[]、类、字符串）时结果就是那枚托管引用——这是 ABI 事实，
            // 2020–6000 一致。不铺这一跳，`ref int[] triangles` 里的 `triangles.Length`
            // （`ldr x8,[x0]` 接 `ldr w9,[x8,#24]`）在 lowering 阶段永远看不到数组类型，
            // 数组长度 / 元素寻址 / 字段链 / 字符串长度这些规则**全都**因为"基址没有托管
            // 类型"而对不上——它们要的判据就是基址带类型。判据只看被指类型，与脚本、类型
            // 名、指令形状都无关。
            if (operation.Outputs.Length == 1 && DereferencedManagedType(operation) is { } referent)
            {
                seed(operation.Outputs[0], referent);
            }
        }

        bool AddressTyped(SsaOperation operation)
        {
            var index = TryAttributeInt(operation, "addressInput", out var addressInput) ? addressInput : 0;
            return index >= 0 && index < operation.Inputs.Length && _inferred.ContainsKey(operation.Inputs[index]);
        }

        for (var round = 0; round < LoadSeedRounds && pending.Count > 0 && _inferred.Count > 0; round++)
        {
            PropagateInferred(operations, conflicts);
            var ready = pending.Where(AddressTyped).ToHashSet();
            if (ready.Count == 0)
            {
                break;
            }

            adapters?.InstallValueTypeHints(_source, _inferred);
            var before = _inferred.Count;
            foreach (var operation in pending)
            {
                if (ready.Contains(operation))
                {
                    Ask(operation);
                }
            }

            // 这一轮问过的（问的时候才有了类型的留到下一轮：它们的接收者是这一轮刚定的）。
            pending.RemoveAll(ready.Contains);
            if (_inferred.Count == before)
            {
                break;
            }
        }

        adapters?.InstallValueTypeHints(_source, _inferred);
        foreach (var operation in pending)
        {
            Ask(operation);
        }
    }

    /// <summary>
    /// 栈槽上的类型传递：<c>str x8, [sp, #k]</c>（值有托管类型）之后 <c>ldr x9, [sp, #k]</c>
    /// 读到的还是那个类型。
    ///
    /// il2cpp 的 C++ 后端很爱把"某个引用"在帧里转一圈（寄存器不够用、跨分支、或者
    /// 参数/返回值要落栈），转完那一跳之后 SSA 上就只剩一枚 64 位整数——后面所有
    /// 字段 / 数组 / 字符串规则都因为"基址没有托管类型"而对不上，表现就是一个个 invoke。
    ///
    /// 判据只有两条：**同一个栈槽**（基寄存器 + 位移），**同槽各次存入的类型一致**；
    /// 不一致就不铺（宁可留着未建模的读，也不能冒充一个类型）。与脚本、类型名、
    /// Unity 版本都无关。
    /// </summary>
    private ManagedArrayType.ManagedArrayLayout ArrayLayout => ManagedArrayType.LayoutFor(_abi.PointerSize);

    private bool SeedStackSlotReloads(
        IReadOnlyList<SsaOperation> operations,
        Action<SsaValueId, TypeConstraint?> seed)
    {
        var traced = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SLOTSEED") == "1";
        var recordedLanes = new List<(string Base, long Start, long End, TypeConstraint? Type)>();
        var stores = 0;
        foreach (var operation in operations)
        {
            if (operation.Opcode != MachineOpcode.Store
                || StackSlotKey(operation) is not { } key)
            {
                continue;
            }

            var rawSize = AccessSize(operation);
            var isPair = operation.Attributes?.GetValueOrDefault("pair") == "true"
                || (TryAttributeInt(operation, "addressInput", out var addrIdx) && addrIdx >= 2);
            if (isPair)
            {
                var laneSize = rawSize > 1 ? rawSize / 2 : _abi.PointerSize;
                for (var lane = 0; lane < 2; lane++)
                {
                    TypeConstraint? laneType = lane < operation.Inputs.Length
                        ? ManagedTypeOf(operation.Inputs[lane])
                        : null;
                    if (laneType is not null)
                    {
                        stores++;
                    }

                    recordedLanes.Add((key.Base, key.Offset + lane * laneSize, key.Offset + (lane + 1) * laneSize, laneType));
                }

                continue;
            }

            var valueId = ValueInput(operation);
            var type = valueId is { } id ? ManagedTypeOf(id) : null;
            if (type is not null)
            {
                stores++;
            }

            var byteWidth = rawSize > 0
                ? rawSize
                : type is not null && ByteSize(type) > 0
                    ? ByteSize(type)
                    : _abi.PointerSize;
            recordedLanes.Add((key.Base, key.Offset, key.Offset + byteWidth, type));
        }

        if (recordedLanes.Count == 0)
        {
            return false;
        }

        static bool IsNarrowPrefixUntypedReuse(
            TypeConstraint? slotType,
            long slotStart,
            long slotEnd,
            (string Base, long Start, long End, TypeConstraint? Type) other) =>
            slotType is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            && other.Type is null
            && other.Start == slotStart
            && other.End < slotEnd;

        var stored = new Dictionary<(string Base, long Start, long End), TypeConstraint?>();
        foreach (var lane in recordedLanes)
        {
            var slotKey = (lane.Base, lane.Start, lane.End);
            if (lane.Type is null)
            {
                stored[slotKey] = null;
                continue;
            }

            var overlapsConflict = false;
            foreach (var other in recordedLanes)
            {
                if (!string.Equals(other.Base, lane.Base, StringComparison.Ordinal))
                {
                    continue;
                }

                if (!(other.Start < lane.End && lane.Start < other.End))
                {
                    continue;
                }

                if (IsNarrowPrefixUntypedReuse(lane.Type, lane.Start, lane.End, other))
                {
                    continue;
                }

                if (other.Type is null
                    || other.Start != lane.Start
                    || other.End != lane.End
                    || !TypeConstraintShape.Same(other.Type, lane.Type))
                {
                    overlapsConflict = true;
                    break;
                }
            }

            if (overlapsConflict)
            {
                stored[slotKey] = null;
            }
            else if (!stored.TryGetValue(slotKey, out var existing))
            {
                stored[slotKey] = lane.Type;
            }
            else if (existing is null || !TypeConstraintShape.Same(existing, lane.Type))
            {
                stored[slotKey] = null;
            }
        }

        if (stored.Count == 0)
        {
            return false;
        }

        var seeded = false;
        var candidates = 0;
        foreach (var operation in operations)
        {
            if (operation.Opcode != MachineOpcode.Load
                || operation.Outputs.Length != 1
                || StackSlotKey(operation) is not { } key)
            {
                continue;
            }

            var loadSize = AccessSize(operation);
            var loadEnd = key.Offset + (loadSize > 0 ? loadSize : _abi.PointerSize);
            TypeConstraint? slotType = null;
            var slotEnd = loadEnd;
            if (stored.TryGetValue((key.Base, key.Offset, loadEnd), out var exactType))
            {
                slotType = exactType;
            }
            else
            {
                foreach (var entry in stored)
                {
                    if (string.Equals(entry.Key.Base, key.Base, StringComparison.Ordinal)
                        && entry.Key.Start == key.Offset
                        && entry.Value is TypeConstraint.ManagedValue
                        && (loadSize == 0 || entry.Key.End >= loadEnd))
                    {
                        slotType = entry.Value;
                        slotEnd = entry.Key.End;
                        break;
                    }
                }
            }

            if (slotType is null)
            {
                continue;
            }

            var overlapsOtherStore = false;
            foreach (var other in recordedLanes)
            {
                if (!string.Equals(other.Base, key.Base, StringComparison.Ordinal))
                {
                    continue;
                }

                if (other.Start < loadEnd && key.Offset < other.End)
                {
                    if (IsNarrowPrefixUntypedReuse(slotType, key.Offset, slotEnd, other))
                    {
                        continue;
                    }

                    if (other.Type is null || other.Start != key.Offset || other.End != slotEnd || !TypeConstraintShape.Same(other.Type, slotType))
                    {
                        overlapsOtherStore = true;
                        break;
                    }
                }
            }

            if (overlapsOtherStore
                // 槽里是值类型时，读宽说了算：8 字节读 16 字节的 UniTask.Awaiter 读的是起点上的叶子（source），不是整颗 awaiter。
                || NarrowReadType(operation, slotType) is not { } type
                || !FitsSlotAccess(type, operation))
            {
                continue;
            }

            candidates++;
            var before = _inferred.Count;
            seed(operation.Outputs[0], type);
            seeded |= _inferred.Count > before;
        }

        if (traced)
        {
            Console.Error.WriteLine(
                $"[slotseed] 有类型存储={stores} 槽={stored.Count}"
                + $" 命中重载={candidates} 已铺={seeded}");
        }

        return seeded;
    }

    /// <summary>
    /// 引用只以指针宽度存取。同一个帧槽常被几个变量轮流用（MeshUtility.MakeDoublesided 的 <c>sp+0x38</c> 先 <c>str x26</c> 溢出一个
    /// Color[]，后来 <c>str w8</c> 放一个 int、<c>ldr w10</c> 读回）：窄读不接收槽上的引用类型——以前 4 字节的重读定成
    /// <c>ref Color[]</c>，紧接着的整数加法就降成了指针加，写出 <c>(Color[])(vertices.Length + num16)</c>。访问宽度不详时照旧。
    /// 标量同理，只给同宽的重读：N 字节的读只读出 N 字节，别的宽度的标量类型说不了它。AdDisplayConditions 的 <c>sp+8</c> 先装 8 字节的
    /// <c>float?</c>、后来 <c>str s0</c> 放一颗装箱用的 float，<c>ldr x8</c> 读回那颗 <c>float?</c> 时定成了 f32，紧接着整颗写回
    /// （<c>str x8, [sp, #0x18]</c>）就被当成只写了首字段 hasValue，value 那半丢了。
    /// </summary>
    private bool FitsSlotAccess(TypeConstraint type, SsaOperation operation) =>
        type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            ? AccessSize(operation) is var ptrAccess && (ptrAccess == 0 || ptrAccess == _abi.PointerSize)
            : ByteSize(type) is 0 || AccessSize(operation) is var size && (size == 0 || size == ByteSize(type));

    /// <summary>
    /// 栈访问的槽身份：基寄存器 + 位移。写回（pre-index）寻址的位移字段就是槽偏移。
    /// 只认帧基（<c>sp</c>/<c>x29</c>/<c>fp</c>）——别的寄存器是普通对象/数组访问。
    /// </summary>
    private (string Base, long Offset)? StackSlotKey(SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("base-register") is not { } register
            || !TryAttributeInt(operation, "displacement", out var offset))
        {
            return null;
        }

        if (_abi.IsStackPointerRegister(register))
        {
            return (_abi.StackPointerRegister, offset);
        }

        if (string.Equals(register, _abi.FramePointerRegister, StringComparison.OrdinalIgnoreCase)
            || register is "x29" or "fp" or "x30" or "lr")
        {
            return (register.ToLowerInvariant(), offset);
        }

        return null;
    }

    /// <summary>某个 SSA 值现在已知的托管类型：推断表优先，其次 SSA 事实（只认引用）。</summary>
    private TypeConstraint? ManagedTypeOf(SsaValueId id)
    {
        if (_inferred.TryGetValue(id, out var inferred)
            && inferred is not TypeConstraint.Unknown)
        {
            return inferred;
        }

        return _source.Values.TryGetValue(id, out var value)
            && value.Type is TypeConstraint.ManagedReference { Type: not null }
                ? value.Type
                : null;
    }

    /// <summary>存进这个槽的值（<c>valueInput</c> 指哪个输入）。</summary>
    private SsaValueId? ValueInput(SsaOperation operation)
    {
        var index = TryAttributeInt(operation, "valueInput", out var valueInput)
            ? valueInput
            : -1;
        return index >= 0 && index < operation.Inputs.Length
            ? operation.Inputs[index]
            : null;
    }

    /// <summary>签名种子（this / 形参）的 A/B 开关：<c>IL2CPP_NO_SIGNATURE_SEEDS=1</c> 关掉。</summary>
    private static bool SignatureSeedsEnabled() =>
        Environment.GetEnvironmentVariable("IL2CPP_NO_SIGNATURE_SEEDS") != "1";

    /// <summary>
    /// <c>ldr</c> 打在 <c>ref/out</c> 槽上时，被指类型就是这次读出来的托管类型。
    /// 槽的类型先取 <see cref="_inferred"/>（签名种子已经铺进来的），再退到 SSA 自带类型。
    ///
    /// 只有**能证明是引用类型**的被指类型才铺：数组按名字后缀判（<c>T[]</c>），
    /// <c>string</c>/<c>object</c> 是已知引用类型，其余类/接口按元数据判
    /// （<c>IsValueType</c> 明确为假才算）。值类型被指类型不在这里铺——那一路由
    /// <c>CSharpView</c> 的按值视图负责，铺错会把结构体当对象去对实例字段。
    /// </summary>
    private TypeConstraint? DereferencedManagedType(SsaOperation operation)
    {
        var index = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        if (index < 0 || index >= operation.Inputs.Length)
        {
            return null;
        }

        var address = operation.Inputs[index];
        if (!_inferred.TryGetValue(address, out var addressType)
            && (!_source.Values.TryGetValue(address, out var addressValue)
                || (addressType = addressValue.Type) is null))
        {
            return null;
        }

        if (addressType is not TypeConstraint.ManagedByRef { Type: { } referent }
            || !IsProvenReferenceType(referent))
        {
            return null;
        }

        return new TypeConstraint.ManagedReference(referent, addressType.Evidence);
    }

    /// <summary>
    /// 引用类型的三条判据：数组名（<c>T[]</c> 后缀）、<c>string</c>/<c>object</c>、
    /// 以及元数据上明确不是值类型的类/接口。判不出来的（<c>null</c>）一律不算——
    /// 宁可留着未建模的读，也不能把结构体当对象去对字段。
    /// </summary>
    private bool IsProvenReferenceType(TypeKey key) =>
        ManagedArrayType.IsArray(key)
        || key.FullName is "System.String" or "System.Object"
        || _resolvers.Fields is IInstanceFieldLookup lookup
            && lookup.IsValueType(key, _source.Method.DeclaringType) == false;

    /// <summary>方法的 <c>this</c>：SSA 里是 x0 的入口版本，类型就是本方法的声明类型。</summary>
    private TypeConstraint? ReceiverConstraint() =>
        _source.Method.DeclaringType is { } owner
            // **结构体方法**的 `this` 在 ABI 上是指针（byref），不是对象引用。
            // 播成 ManagedReference 会让后面每一次 `this + off` 的字段读按"对象"去解，
            // 读不出字段就把宿主类型退化成整型——实测宽访存失败点全是 `owner=?Integer`。
            // 判据只有"声明类型是不是值类型"（元数据事实），与脚本、Unity 版本无关。
            ? IsValueTypeOwner(owner)
                ? new TypeConstraint.ManagedByRef(owner, EvidenceSet.Empty)
                : new TypeConstraint.ManagedReference(owner, EvidenceSet.Empty)
            : null;

    /// <summary>声明类型是不是值类型（结构体方法 / 枚举都算）。判不出来按"不是"处理。</summary>
    private bool IsValueTypeOwner(TypeKey owner) =>
        _resolvers.Fields is IInstanceFieldLookup lookup
        && lookup.IsValueType(owner, _source.Method.DeclaringType) is true;

    /// <summary>
    /// 把已定型的值顺着"值到值"的纯搬移边播散到不动点：拷贝、φ 汇合、定值传送
    /// （<c>csel</c>）。各来源给出的类型必须一致，有分歧就不定型——宁可留下未建模的读，
    /// 也不冒充一个类型。没有已知类型的那几路被忽略（另一臂常常是零 / 空引用）。
    /// </summary>
    private void PropagateInferred(
        IReadOnlyList<SsaOperation> operations,
        HashSet<SsaValueId> conflicts)
    {
        // 值 → 读它的纯搬移操作。没有这张表只能每轮重扫全方法：上层方法动辄上万条操作，
        // 这也是上一版把轮数硬限成 8 的原因。
        var readers = new Dictionary<SsaValueId, List<SsaOperation>>();
        // 只被调用 / 返回推测性地当 x8 读的 φ 不铺：各臂里 x8 装的是不相干的值，一臂的类型铺到 φ 上，
        // 并进 φ 变量的另一臂的值也跟着成了这个类型（见 TypeConstraintPropagationPass.SpeculativeResultRegisterWebs）。
        var speculative = Khymics.Decompiler.Analysis.TypeConstraintPropagationPass.SpeculativeResultRegisterWebs(_source);
        foreach (var operation in operations)
        {
            if (operation.Outputs.Length != 1 || !IsPureTransfer(operation) || speculative.Contains(operation.Outputs[0]))
            {
                continue;
            }

            foreach (var input in TransferInputs(operation))
            {
                if (!readers.TryGetValue(input, out var list))
                {
                    list = [];
                    readers[input] = list;
                }

                list.Add(operation);
            }
        }

        // 两条边交替跑到都不动：帧槽的读拿到型之后还要再被纯搬移带走，而纯搬移新定的型
        // 又会定下某个槽里存的值。
        // 帧槽往返那条边已停用：它按【残留计数】量到"中性"（g1 212→212），但逐文件比对
        // 显示 export_fix 之后树里多了 16 个有差异的文件、+4 条残留。计数验收不足以证明
        // 中性——要用它必须先给出逐文件零差异的证据。相关方法留在下面待用。
        PropagateThroughTransfers(readers, conflicts);
        _ = operations;
    }

    private bool PropagateThroughTransfers(
        Dictionary<SsaValueId, List<SsaOperation>> readers,
        HashSet<SsaValueId> conflicts)
    {
        var changed = false;
        var worklist = new Queue<SsaValueId>(_inferred.Keys);
        var maxSteps = Math.Max(4096, readers.Count * 16);
        var steps = 0;
        while (worklist.Count > 0 && ++steps <= maxSteps)
        {
            var source = worklist.Dequeue();
            if (!readers.TryGetValue(source, out var users))
            {
                continue;
            }

            foreach (var operation in users)
            {
                var output = operation.Outputs[0];
                if (conflicts.Contains(output))
                {
                    continue;
                }

                var type = AgreedTransferType(operation);
                if (type is null)
                {
                    continue;
                }

                if (_inferred.TryGetValue(output, out var existing))
                {
                    if (!TypeConstraintShape.Same(existing, type))
                    {
                        // 严格泛化守卫（Generalizes(type, existing) && !Generalizes(existing, type)）：
                        // 防止仅 Assembly 字符串不同、互为子类的等价类（如不同程序集键下的 System.Object）在循环 Phi 上周期振荡死循环。
                        if (Generalizes(type, existing))
                        {
                            if (!Generalizes(existing, type))
                            {
                                _inferred[output] = type;
                                worklist.Enqueue(output);
                                changed = true;
                            }

                            continue;
                        }

                        // 后到的另一路给出了不相干的类型：整条作废，别让错误的类型继续往下撒。
                        _inferred.Remove(output);
                        conflicts.Add(output);
                    }

                    continue;
                }

                _inferred[output] = type;
                worklist.Enqueue(output);
                changed = true;
            }
        }

        return changed;
    }

    /// <summary>
    /// 帧槽往返：<c>str x8, [sp, #16]</c> … <c>ldr x9, [sp, #16]</c>。
    ///
    /// ARM64 产物里指针被溢出到帧上再读回来是常态（跨调用保活、寄存器不够用、临时换手），
    /// 不接这一段，"this / 形参 / 字段读"推出来的类型在第一次 spill 就断链——而实测里
    /// 字段解析失败的接收者绝大多数正是"某个读回来的值"。槽位键取（帧槽局部，常量位移）；
    /// 同一个槽被多处写过时，只有所有<b>已知</b>写值同型才认，有分歧就不定型。
    /// </summary>
    private bool PropagateThroughSlots(
        IReadOnlyList<SsaOperation> operations,
        HashSet<SsaValueId> conflicts)
    {
        Dictionary<(string Variable, int Delta), List<SsaValueId>>? writes = null;
        Dictionary<(string Variable, int Delta), List<SsaValueId>>? reads = null;
        foreach (var operation in operations)
        {
            if (operation.Opcode is not (MachineOpcode.Store or MachineOpcode.Load)
                || operation.Attributes?.ContainsKey("compound") == true
                || operation.Attributes?.ContainsKey("writeback") == true
                || !TryFrameSlot(operation, out var slot))
            {
                continue;
            }

            if (operation.Opcode == MachineOpcode.Store)
            {
                var index = TryAttributeInt(operation, "valueInput", out var valueInput)
                    ? valueInput
                    : 0;
                if (index < 0 || index >= operation.Inputs.Length)
                {
                    continue;
                }

                writes ??= [];
                Append(writes, slot, operation.Inputs[index]);
                continue;
            }

            if (operation.Outputs.Length == 1)
            {
                reads ??= [];
                Append(reads, slot, operation.Outputs[0]);
            }
        }

        if (writes is null || reads is null)
        {
            return false;
        }

        var changed = false;
        foreach (var (slot, slots) in reads)
        {
            if (!writes.TryGetValue(slot, out var sources))
            {
                continue;
            }

            TypeConstraint? common = null;
            foreach (var source in sources)
            {
                if (!_inferred.TryGetValue(source, out var type))
                {
                    continue;
                }

                if (common is null)
                {
                    common = type;
                    continue;
                }

                if (!TypeConstraintShape.Same(common, type))
                {
                    common = null;
                    break;
                }
            }

            if (common is null)
            {
                continue;
            }

            foreach (var value in slots)
            {
                if (conflicts.Contains(value) || _inferred.ContainsKey(value))
                {
                    continue;
                }

                _inferred[value] = common;
                changed = true;
            }
        }

        return changed;
    }

    private static void Append(
        Dictionary<(string Variable, int Delta), List<SsaValueId>> index,
        (string Variable, int Delta) slot,
        SsaValueId value)
    {
        if (!index.TryGetValue(slot, out var list))
        {
            list = [];
            index[slot] = list;
        }

        list.Add(value);
    }

    /// <summary>
    /// 访存的地址是不是"帧槽局部 + 常量位移"。地址常先算成局部再访存
    /// （<c>x8 = sp#7 + 16</c> 之后 <c>ldr x9, [x8]</c>），所以按拷贝与常量加减一路剥到底。
    /// </summary>
    private bool TryFrameSlot(SsaOperation operation, out (string Variable, int Delta) slot)
    {
        slot = default;
        var index = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        if (index < 0 || index >= operation.Inputs.Length)
        {
            return false;
        }

        var delta = TryAttributeInt(operation, "displacement", out var displacement)
            ? displacement
            : 0;
        var current = operation.Inputs[index];
        for (var hops = 0; hops < 8; hops++)
        {
            if (!_source.Values.TryGetValue(current, out var value))
            {
                return false;
            }

            if (value.Variable.StartsWith("sp#", StringComparison.Ordinal)
                || value.Variable.StartsWith("wsp#", StringComparison.Ordinal))
            {
                slot = (value.Variable, delta);
                return true;
            }

            if (Definition(current) is not { } definition)
            {
                return false;
            }

            if (definition.Opcode == MachineOpcode.Copy && definition.Inputs.Length == 1)
            {
                current = definition.Inputs[0];
                continue;
            }

            if (definition.Opcode is not (MachineOpcode.Add or MachineOpcode.Subtract)
                || definition.Inputs.Length != 2)
            {
                return false;
            }

            var left = FrameConstant(definition.Inputs[0]);
            var right = FrameConstant(definition.Inputs[1]);
            if (left is null && right is null)
            {
                return false;
            }

            var magnitude = left ?? right!.Value;
            delta += definition.Opcode == MachineOpcode.Add ? magnitude : -magnitude;
            current = left is null ? definition.Inputs[0] : definition.Inputs[1];
        }

        return false;
    }

    /// <summary>帧内的位移常量：只认小正数，避免把地址型的立即数当成偏移。</summary>
    private int? FrameConstant(SsaValueId id) =>
        _source.Values.TryGetValue(id, out var value)
        && value.Constant is { } bits
        && bits <= 0x8000
            ? (int)bits
            : null;

    private static bool IsPureTransfer(SsaOperation operation) =>
        operation.Opcode is MachineOpcode.Copy or MachineOpcode.Phi or MachineOpcode.Select;

    private static IEnumerable<SsaValueId> TransferInputs(SsaOperation operation)
    {
        if (operation.Opcode == MachineOpcode.Select)
        {
            // 第 0 个是条件，不承载被传送的值。
            return operation.Inputs.Skip(1);
        }

        return operation.Opcode == MachineOpcode.Phi
            ? operation.Inputs.Concat(operation.PhiInputs.Select(input => input.Value))
            : operation.Inputs;
    }

    /// <summary>各来源一致时返回该类型；没有任何来源已知、或来源互相矛盾时返回 null。</summary>
    private TypeConstraint? AgreedTransferType(SsaOperation operation)
    {
        TypeConstraint? common = null;
        var known = false;
        int? narrowLoad = null;
        var hasOffsetPointer = false;
        foreach (var input in TransferInputs(operation))
        {
            if (!_inferred.TryGetValue(input, out var type))
            {
                if (NarrowScalarWidth(input) is { } width)
                {
                    narrowLoad = Math.Min(narrowLoad ?? width, width);
                }

                if (IsOffsetPointerArithmetic(input))
                {
                    hasOffsetPointer = true;
                }

                continue;
            }

            if (common is null)
            {
                common = type;
                known = true;
                continue;
            }

            if (TypeConstraintShape.Same(common, type))
            {
                continue;
            }

            // φ / csel 汇合两个不同的引用（各臂 new 出不同的子类、返回同一个变量）：汇合出来的值是它们在继承链上的最近公共
            // 基类；没有更近的就是 object。不能让先到的那一臂的类型代表整个变量。
            if (operation.Opcode is MachineOpcode.Phi or MachineOpcode.Select && JoinedReference(common, type) is { } joined)
            {
                common = joined;
                continue;
            }

            return null;
        }

        // ARM64 `fcsel sD/dD` 永远只产出单条标量浮点通道（写 s 会清高 96 位、写 d 会清高 64 位），
        // 绝不可能产出多通道 HFA（Vector2/3/4、Quaternion、Color）或比目的寄存器宽的值类型。
        if (known
            && operation.Opcode == MachineOpcode.Select
            && operation.Attributes?.GetValueOrDefault("mnemonic") == "fcsel"
            && common is TypeConstraint.ManagedValue { Type: { } selectedType }
            && (HfaValuePacking.HomogeneousCount(common, _resolvers.Abi) > 1
                || operation.Outputs.Length == 1
                    && _source.Values.TryGetValue(operation.Outputs[0], out var selectedOut)
                    && selectedOut.Width > 0
                    && (_resolvers.Fields as IInstanceFieldLookup)?.UnboxedInstanceSize(selectedType) is { } selectedSize
                    && selectedOut.Width < selectedSize * 8))
        {
            return null;
        }

        // 没定型的那一路是一次不超过 4 字节的读（ldr s / ldr w / ldp s）或 32 位标量浮点运算（fdiv s / fadd s / fcsel s）：
        // 它装不下更大的值类型，汇合出的不是那个值类型。
        if (known
            && narrowLoad is { } narrow
            && common is TypeConstraint.ManagedValue { Type: { } valueType }
            && (_resolvers.Fields as IInstanceFieldLookup)?.UnboxedInstanceSize(valueType) is { } size
            && narrow < size)
        {
            return null;
        }

        // 一路是整颗对象/结构体的引用或 byref，另一路是经加减/按位或算出非零偏移的内部指针（`csel(c, &v, &v + 4)`）：
        // 汇合出的指针可能落在字段内部，不能沿用外层对象/结构体开头的 ManagedByRef / ManagedReference。
        if (known
            && hasOffsetPointer
            && common is TypeConstraint.ManagedByRef or TypeConstraint.ManagedReference)
        {
            return null;
        }

        return known ? common : null;
    }

    private bool IsOffsetPointerArithmetic(SsaValueId value, int depth = 0)
    {
        if (depth > 4 || Definition(value) is not { } definition)
        {
            return false;
        }

        return definition.Opcode switch
        {
            MachineOpcode.Add or MachineOpcode.Subtract or MachineOpcode.Or => true,
            MachineOpcode.Copy when definition.Inputs.Length == 1 => IsOffsetPointerArithmetic(definition.Inputs[0], depth + 1),
            MachineOpcode.Select => definition.Inputs.Skip(1).Any(arm => IsOffsetPointerArithmetic(arm, depth + 1)),
            _ => false
        };
    }

    /// <summary>这个值是不是单通道窄标量（不超过 4 字节的普通读 / ldp s 通道 / 32 位浮点算术与 fcsel）：如果是，返回字节宽。</summary>
    private int? NarrowScalarWidth(SsaValueId value)
    {
        if (Definition(value) is not { } definition)
        {
            return null;
        }

        if (definition.Opcode == MachineOpcode.Load
            && TryAttributeInt(definition, "size", out var size)
            && size > 0)
        {
            if (definition.Attributes?.ContainsKey("pair") == true)
            {
                var lane = size / 2;
                return lane is > 0 and <= 4 ? lane : null;
            }

            if (definition.Outputs.Length == 1
                && definition.Attributes?.ContainsKey("compound") != true
                && size <= 4)
            {
                return size;
            }
        }

        if (definition.Opcode is MachineOpcode.FloatAdd
                or MachineOpcode.FloatSubtract
                or MachineOpcode.FloatNegate
                or MachineOpcode.FloatMultiply
                or MachineOpcode.FloatDivide
                or MachineOpcode.FloatConvert
            || definition.Opcode == MachineOpcode.Select
                && definition.Attributes?.GetValueOrDefault("mnemonic") == "fcsel")
        {
            if (_source.Values.TryGetValue(value, out var ssaVal) && ssaVal.Width is > 0 and <= 32)
            {
                return Math.Max(1, ssaVal.Width / 8);
            }
        }

        return null;
    }

    /// <summary>
    /// 两个托管引用的最近公共超类型：一方可赋给另一方时就是另一方，否则取继承链上的最近公共基类，都没有就是 object
    /// （引用类型的格顶；它在后面的类型引擎里是弱类型，还能按用法细化）。不是两个引用时返回 null。
    /// </summary>
    private TypeConstraint? JoinedReference(TypeConstraint left, TypeConstraint right)
    {
        if (left is not TypeConstraint.ManagedReference { Type: { } first }
            || right is not TypeConstraint.ManagedReference { Type: { } second })
        {
            return null;
        }

        var evidence = left.Evidence.Union(right.Evidence);
        if (_resolvers.Fields is IInstanceFieldLookup lookup)
        {
            var context = _source.Method.DeclaringType;
            if (lookup.IsAssignableTo(first, second, context) is true)
            {
                return right;
            }

            if (lookup.IsAssignableTo(second, first, context) is true)
            {
                return left;
            }

            if (!ManagedArrayType.IsArray(first)
                && !ManagedArrayType.IsArray(second)
                && lookup.CommonSupertype([first, second], context) is { } common)
            {
                return new TypeConstraint.ManagedReference(common, evidence);
            }
        }

        return new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Object"), evidence);
    }

    /// <summary><paramref name="general"/> 是 <paramref name="specific"/> 沿继承链往上的类型（类引用）。</summary>
    private bool Generalizes(TypeConstraint general, TypeConstraint specific) =>
        general is TypeConstraint.ManagedReference { Type: { } wide }
        && specific is TypeConstraint.ManagedReference { Type: { } narrow }
        && !ManagedArrayType.IsArray(wide)
        && !ManagedArrayType.IsArray(narrow)
        && _resolvers.Fields is IInstanceFieldLookup lookup
        && lookup.IsAssignableTo(narrow, wide, _source.Method.DeclaringType) is true;

    /// <summary>调用的众多输出里承载返回值的那一个：按 ABI 的返回寄存器认。</summary>
    private SsaValueId? ResultValue(SsaOperation operation, TypeConstraint returnType)
    {
        var register = ReturnRegister(returnType);
        foreach (var output in operation.Outputs)
        {
            if (_source.Values.TryGetValue(output, out var value)
                && value.Variable == register)
            {
                return output;
            }
        }

        return operation.Outputs.Length == 1 ? operation.Outputs[0] : null;
    }

    private bool TryLowerArrayLength(
        SsaOperation operation,
        out SemanticExpression expression)
    {
        expression = null!;
        // 派生地址（`keys + num`，num 是从 32 起每轮 +28 的字节位移；或每轮前进的游标）沿用了数组类型，可它指向元素：
        // `ldr w9, [x8, #24]` 是那个 Keyframe 的 m_OutWeight，不是 max_length（DuplicateCurve）。
        if (!TryAttributeInt(operation, "displacement", out var displacement)
            || displacement != ArrayLayout.LengthOffset
            || operation.Inputs.Length >= 1
                && IsDerivedAddress(operation.Inputs[TryAttributeInt(operation, "addressInput", out var lengthBase) ? lengthBase : 0])
            || Receiver(operation) is not { } receiver
            || !ManagedArrayType.IsArray(receiver.Type)
            || receiver.Type is not TypeConstraint.ManagedReference { Type: { } array })
        {
            return false;
        }

        expression = new SemanticExpression.Field(
            new FieldKey(array, "Length"),
            receiver,
            false,
            new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence),
            operation.Evidence);
        return true;
    }

    private bool TryLowerArrayElement(
        SsaOperation operation,
        out SemanticExpression expression)
    {
        expression = null!;
        if (operation.Opcode != MachineOpcode.Load
            || operation.Inputs.Length != 2
            || ShiftAmount(operation) is not { } shift
            || Value(operation.Inputs[0]) is not { } array
            || !ManagedArrayType.IsSingleDimensional(array.Type)
            || !ManagedArrayType.TryElement(array.Type, out var element)
            || IsDerivedAddress(operation.Inputs[0]))
        {
            return false;
        }

        var scale = 1 << shift;
        if (ArrayLayout.VectorOffset % scale != 0)
        {
            return false;
        }

        // 值类型元素按值类型定型（和按地址的那几条路一样），不能留成 `ref Vector2`：HFA 拆 lane 认不出引用型的 d 寄存器值，
        // `fadd v0.2s` 的两路会把整颗元素当成一个 float（Dreamteck SVG.PathStart）。一步下标走一颗元素，体积得正好是步长；
        // 按分量步长寻址（Vector3[] 上 `lsl #2`）的是元素里的字段，交给按地址的路径。
        var lookup = _resolvers.Fields as IInstanceFieldLookup;
        element = ArrayAddressing.RefineValueElement(element, lookup, _source.Method.DeclaringType);
        if (element is TypeConstraint.ManagedValue { Type: { } valueType }
            && lookup?.UnboxedInstanceSize(valueType, _source.Method.DeclaringType) is int elementSize
            && elementSize != scale)
        {
            return false;
        }

        // 元素区的起点被编译器折进了下标寄存器：i 的真身是 index - 32/元素宽。
        var index = ApplyIndexExtend(operation, Value(operation.Inputs[1]));
        expression = new SemanticExpression.ArrayElement(
            array,
            new SemanticExpression.Binary(
                "-",
                index,
                new SemanticExpression.Constant(
                    (long)(ArrayLayout.VectorOffset / scale),
                    index.Type,
                    operation.Evidence),
                index.Type,
                operation.Evidence),
            element,
            operation.Evidence);
        return true;
    }

    private readonly Dictionary<(int Id, bool Stepped, bool ThroughPhi), bool> _derivedAddresses = [];

    /// <summary>
    /// 基址（顺着 φ）是从数组上算出来、还会变的内部指针（<c>x25 = arr + 40</c>、每轮 <c>x25 += 8</c>；<c>arr + x9</c>）：
    /// 类型虽随指针算术沿用了 T[]，却不是数组对象，<c>[x25, x29, lsl #3]</c> 不是 <c>x25[x29 - 4]</c>
    /// （ObjectBreak.SetupMeshBreaks 的内层 <c>cols[j]</c>）。留给 <see cref="TryLowerIndexedLoad"/> 按地址读，
    /// 之后由游标 / 归纳变量折叠按它的定义换算。
    /// 固定的常量位移不算（<c>p = arr + 32</c> 是首元素地址，DataTournaments 的 <c>str wzr, [p, k, lsl #2]</c>）：照常落成
    /// <c>p[k - 8]</c>，后面按 p 的定义剥成 <c>arr[k]</c>；但穿过 <c>Phi</c> 到达的常量位移（Roslyn <c>fixed (T* p = arr)</c> 的
    /// <c>Phi(0, arr + 32)</c>）不能按单定义剥回原数组，必须视为派生数据指针，交给 <c>AccessPathFolding</c> 的固定指针模型处理，
    /// 避免发出 <c>p[i - 32]</c> 的静默错码。会变的是经一步加减又绕回自己的 φ（循环游标），或带寄存器位移的加减。
    /// </summary>
    private bool IsDerivedAddress(SsaValueId id)
    {
        var path = new HashSet<int>();
        var cycleHits = 0;
        return IsDerivedAddressCore(id, path, stepped: false, throughPhi: false, ref cycleHits);
    }

    private bool IsDerivedAddressCore(SsaValueId id, HashSet<int> path, bool stepped, bool throughPhi, ref int cycleHits)
    {
        if (path.Contains(id.Id))
        {
            // 顺着定义绕回了路径上的值：经过一步加减回到自己，是每轮前进的游标。
            cycleHits++;
            return stepped;
        }

        var key = (id.Id, stepped, throughPhi);
        if (_derivedAddresses.TryGetValue(key, out var cached))
        {
            return cached;
        }

        if (Definition(id) is not { } definition)
        {
            return false;
        }

        var hitsBefore = cycleHits;
        path.Add(id.Id);
        bool result;
        try
        {
            result = definition.Opcode switch
            {
                MachineOpcode.Add or MachineOpcode.Subtract => throughPhi
                    || ConstantStepBase(definition) is not { } stepBase
                    || IsDerivedAddressCore(stepBase, path, stepped: true, throughPhi, ref cycleHits),
                MachineOpcode.Phi => !definition.PhiInputs.IsDefaultOrEmpty
                    && AnyPhiDerived(definition.PhiInputs, path, stepped, ref cycleHits),
                MachineOpcode.Copy => definition.Inputs.Length == 1
                    && IsDerivedAddressCore(definition.Inputs[0], path, stepped, throughPhi, ref cycleHits),
                _ => false
            };
        }
        finally
        {
            path.Remove(id.Id);
        }

        if (cycleHits == hitsBefore || path.Count == 0)
        {
            _derivedAddresses[key] = result;
        }

        return result;
    }

    private bool AnyPhiDerived(
        ImmutableArray<PhiInput> phiInputs,
        HashSet<int> path,
        bool stepped,
        ref int cycleHits)
    {
        foreach (var input in phiInputs)
        {
            if (IsDerivedAddressCore(input.Value, path, stepped, throughPhi: true, ref cycleHits))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary><c>base ± 常量</c> 的 base；位移是寄存器时为 null。</summary>
    private SsaValueId? ConstantStepBase(SsaOperation definition) =>
        definition.Inputs.Length != 2 ? null
        : IsConstantValue(definition.Inputs[1]) ? definition.Inputs[0]
        : definition.Opcode == MachineOpcode.Add && IsConstantValue(definition.Inputs[0]) ? definition.Inputs[1]
        : null;

    private bool IsConstantValue(SsaValueId id) =>
        _source.Values.TryGetValue(id, out var value) && value.Constant is not null;

    /// <summary>
    /// 另一种同样常见的形态：地址由单独一条带移位的加法算好，取值再用常量偏移。
    /// <c>add xt, arr, xi, lsl #3</c> 接 <c>ldr xd, [xt, #32]</c> 就是 <c>arr[i]</c>——
    /// 元素区起点这次留在偏移里，下标寄存器不带偏置。判据是三者自洽：移位量正是元素宽，
    /// 偏移减去 32 后能被元素宽整除。对不上就不是下标寻址。
    /// </summary>
    private bool TryLowerArrayElementViaAddress(
        SsaOperation operation,
        out SemanticExpression expression)
    {
        expression = null!;
        var receiverIndex = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        if (operation.Opcode != MachineOpcode.Load
            || receiverIndex < 0
            || receiverIndex >= operation.Inputs.Length
            || !TryAttributeInt(operation, "displacement", out var displacement)
            || displacement < ArrayLayout.VectorOffset
            || !TryAttributeInt(operation, "size", out var size)
            || size <= 0
            || Definition(operation.Inputs[receiverIndex]) is not
                { Opcode: MachineOpcode.Add, Inputs.Length: 2 } address
            || ShiftAmount(address) is not { } shift
            || !AddressInputsReadableAt(address, operation))
        {
            return false;
        }

        if (1 << shift != size
            || (displacement - ArrayLayout.VectorOffset) % size != 0
            || IsWiderValueElement(address, 1 << shift))
        {
            var found = TryValueElementField(operation, address, 1 << shift, displacement, size, out var field);
            expression = field;
            return found;
        }

        var left = Value(address.Inputs[0]);
        var right = Value(address.Inputs[1]);
        var array = ManagedArrayType.IsSingleDimensional(left.Type) ? left
            : ManagedArrayType.IsSingleDimensional(right.Type) ? right
            : null;
        if (array is null
            || (ManagedArrayType.IsSingleDimensional(left.Type)
                && ManagedArrayType.IsSingleDimensional(right.Type))
            || !ManagedArrayType.TryElement(array.Type, out var element))
        {
            return false;
        }

        var index = ReferenceEquals(array, left) ? right : left;
        var offset = (displacement - ArrayLayout.VectorOffset) / size;
        var fieldLookup = _resolvers.Fields as IInstanceFieldLookup;
        var context = _source.Method.DeclaringType;
        element = ArrayAddressing.RefineValueElement(element, fieldLookup, context);
        var slot = new SemanticExpression.ArrayElement(
            array,
            offset == 0
                ? index
                : new SemanticExpression.Binary(
                    "+",
                    index,
                    new SemanticExpression.Constant(
                        (long)offset,
                        index.Type,
                        operation.Evidence),
                    index.Type,
                    operation.Evidence),
            element,
            operation.Evidence);
        // `struct S { T[] items; }[]`：8 字节读出来的是首字段那个引用，不是整颗值类型。
        expression = fieldLookup is not null
            && size == _abi.PointerSize
            && ArrayAddressing.TryLeadingReferenceField(
                ManagedArrayType.KeyOf(element),
                slot,
                fieldLookup,
                context,
                operation.Evidence) is { } leading
            ? leading
            : slot;
        return true;
    }

    /// <summary>
    /// <c>add x, arr, i, lsl #k</c> 之后按另一个宽度访问：值类型元素（体积正好是 2^k）里的一层字段，<c>items[i].name</c>。
    /// 位移减去元素区起点后，整除步长的是第几颗元素，余数是元素里的位移，字段按布局找（<see cref="LeafAt"/>）。
    /// 引用 / 标量元素的步长就是访问宽度，对不上的仍不认。
    /// 元素体积也可以是步长的 c 倍（Vector3[] 上按 float 步长寻址，TMP_TextSelector_B 的 `add x8, arr, x10, lsl #2`、x10 = k * 3）：
    /// 这时下标数的是步长，不是元素，得拆得成 `k * c`（<see cref="ElementIndexOfScaled"/>）才知道是第 k 颗。
    /// </summary>
    private bool TryValueElementField(
        SsaOperation operation,
        SsaOperation address,
        int stride,
        int displacement,
        int size,
        out SemanticExpression.Field field)
    {
        field = null!;
        var left = Value(address.Inputs[0]);
        var right = Value(address.Inputs[1]);
        var array = ManagedArrayType.IsSingleDimensional(left.Type) ? left
            : ManagedArrayType.IsSingleDimensional(right.Type) ? right
            : null;
        if (array is null
            || (ManagedArrayType.IsSingleDimensional(left.Type)
                && ManagedArrayType.IsSingleDimensional(right.Type))
            || !ManagedArrayType.TryElement(array.Type, out var element)
            || _resolvers.Fields is not IInstanceFieldLookup lookup
            || ArrayAddressing.RefineValueElement(element, lookup, _source.Method.DeclaringType)
                is not TypeConstraint.ManagedValue { Type: { } valueType } valueElement
            || lookup.UnboxedInstanceSize(valueType) is not int elementSize
            || elementSize <= 0
            || elementSize % stride != 0
            || (ReferenceEquals(array, left) ? address.Inputs[1] : address.Inputs[0]) is var indexId
                && ElementIndexOfScaled(indexId, elementSize / stride) is not { } index)
        {
            return false;
        }

        stride = elementSize;
        var remainder = displacement - ArrayLayout.VectorOffset;
        var nth = remainder / stride;
        var slot = new SemanticExpression.ArrayElement(
            array,
            nth == 0
                ? index
                : new SemanticExpression.Binary(
                    "+",
                    index,
                    new SemanticExpression.Constant((long)nth, index.Type, operation.Evidence),
                    index.Type,
                    operation.Evidence),
            valueElement,
            operation.Evidence);
        if (LeafAt(slot, remainder % stride, size) is not { } leaf)
        {
            return false;
        }

        field = leaf;
        return true;
    }

    /// <summary>
    /// 数组元素是比步长宽的值类型：访问宽度等于步长也不是整颗元素（Vector3[] 上的 `ldr s0, [x8, #40]`、x8 = arr + 4i 是某颗元素的 .z），
    /// 交给 <see cref="TryValueElementField"/> 按元素体积换算。
    /// </summary>
    private bool IsWiderValueElement(SsaOperation address, int stride)
    {
        var left = Value(address.Inputs[0]);
        var right = Value(address.Inputs[1]);
        var array = ManagedArrayType.IsSingleDimensional(left.Type) ? left
            : ManagedArrayType.IsSingleDimensional(right.Type) ? right
            : null;
        return array is not null
            && ManagedArrayType.TryElement(array.Type, out var element)
            && _resolvers.Fields is IInstanceFieldLookup lookup
            && ArrayAddressing.RefineValueElement(element, lookup, _source.Method.DeclaringType)
                is TypeConstraint.ManagedValue { Type: { } valueType }
            && lookup.UnboxedInstanceSize(valueType) is int elementSize
            && elementSize > stride;
    }

    /// <summary>
    /// 按步长计的下标换成第几颗元素：元素是步长的 <paramref name="factor"/> 倍时下标得是 <c>k * factor</c>
    /// （<c>mul</c>、<c>k + (k &lt;&lt; s)</c>、<c>k &lt;&lt; s</c>，外面可以套一层符号 / 零扩展），返回 k；拆不开是 null。
    /// </summary>
    private SemanticExpression? ElementIndexOfScaled(SsaValueId index, int factor, int depth = 0)
    {
        if (factor == 1)
        {
            return Value(index);
        }

        if (depth > 4 || Definition(index) is not { Inputs.Length: >= 1 } definition)
        {
            return null;
        }

        return definition.Opcode switch
        {
            MachineOpcode.Multiply when definition.Inputs.Length == 2 =>
                ConstantOf(definition.Inputs[1]) == (ulong)factor ? Value(definition.Inputs[0])
                : ConstantOf(definition.Inputs[0]) == (ulong)factor ? Value(definition.Inputs[1])
                : null,
            MachineOpcode.Add when definition.Inputs.Length == 2
                && definition.Inputs[0] == definition.Inputs[1]
                && ShiftAmount(definition) is { } shift
                && 1 + (1 << shift) == factor => Value(definition.Inputs[0]),
            MachineOpcode.ShiftLeft when definition.Inputs.Length == 2
                && ConstantOf(definition.Inputs[1]) is { } amount
                && amount < 31
                && 1 << (int)amount == factor => Value(definition.Inputs[0]),
            MachineOpcode.SignExtend or MachineOpcode.ZeroExtend or MachineOpcode.Copy when definition.Inputs.Length == 1 =>
                ElementIndexOfScaled(definition.Inputs[0], factor, depth + 1),
            _ => null
        };
    }

    private ulong? ConstantOf(SsaValueId id) =>
        _source.Values.TryGetValue(id, out var value) ? value.Constant : null;

    /// <summary>
    /// <c>smaddl xt, wn, wm, arr</c> / <c>umaddl</c> / <c>madd</c> 再
    /// <c>ldr/ldp [xt, #32]</c>。libil2cpp 的
    /// <c>il2cpp_array_addr_with_size(arr, size, idx)</c> 就是
    /// <c>arr + kIl2CppSizeOfArray + size * idx</c>；元素宽不是 2 次幂
    /// （<c>Vector3</c> 12）或编译器选了 32×32→64 长乘时，发的是乘加而不是
    /// <c>add …, lsl #k</c>。2020–6000 都是这套，不随 metadata 版本变。
    ///
    /// 乘加在 lowering 里已经是 <c>arr + i * size</c>。一维就是 <c>arr[i]</c>。
    /// 多维必须再看见 <c>j + bounds[1].length * i</c>，才能写成 <c>arr[i, j]</c>；
    /// 只凭线性下标会写出编不过的 <c>T[,][i]</c>。
    /// </summary>
    private bool TryLowerArrayElementViaScaledProduct(
        SsaOperation operation,
        out SemanticExpression expression)
    {
        expression = null!;
        var receiverIndex = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        if (operation.Opcode != MachineOpcode.Load
            || receiverIndex < 0
            || receiverIndex >= operation.Inputs.Length
            || !AddressChainReadableAt(operation.Inputs[receiverIndex], operation)
            || !TryArrayElementFromScaledAddress(
                ReconstructScaledAddress(operation.Inputs[receiverIndex]),
                TryAttributeInt(operation, "displacement", out var displacement)
                    ? displacement
                    : 0,
                TryAttributeInt(operation, "size", out var accessSize) ? accessSize : 0,
                operation.Evidence,
                out expression))
        {
            return false;
        }

        return true;
    }

    /// <summary>写侧与 <see cref="TryLowerArrayElementViaScaledProduct"/> 同规。</summary>
    /// <summary>
    /// 这次写的字节比值的类型宽：<c>ldr d0, [常量池]; str d0, [elem]</c> 一次写满 8 字节的 Vector2，值却标成 f32。
    /// 在这里收成 <c>arr[i] = v</c> 就丢了写宽，后面按 f32 读出来只剩首分量（TextCore DrawTextHighlight 的 `uvs2[i] = new Vector2(0f, 1f)`
    /// 成了 `uvs2[i] = 0f`，y 丢掉）。留成带写宽的 store，交给按字节拆 lane 的那几趟。与元素是不是值类型无关（降层时 Vector2[] 的元素还标成引用），
    /// 值的类型说明不了写下的全部字节就不在这里收。值比写宽是截断写（<c>strb w8</c> 写 byte 元素），照收。
    /// </summary>
    private static bool NarrowerThanTheStore(TypeConstraint element, SemanticExpression value, int accessSize) =>
        accessSize > 0
        && value.Type switch
        {
            TypeConstraint.Float { Width: var bits } => bits < accessSize * 8,
            TypeConstraint.Integer { Width: var bits and > 1 } => bits < accessSize * 8,
            _ => false
        };

    private bool TryLowerArrayElementStoreViaScaledProduct(
        SsaOperation operation,
        out SemanticStatement statement)
    {
        statement = null!;
        var receiverIndex = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        if (operation.Opcode != MachineOpcode.Store
            || !TryAttributeInt(operation, "valueInput", out var valueIndex)
            || valueIndex < 0
            || valueIndex >= operation.Inputs.Length
            || receiverIndex < 0
            || receiverIndex >= operation.Inputs.Length
            || !AddressChainReadableAt(operation.Inputs[receiverIndex], operation)
            || !TryArrayElementFromScaledAddress(
                ReconstructScaledAddress(operation.Inputs[receiverIndex]),
                TryAttributeInt(operation, "displacement", out var displacement)
                    ? displacement
                    : 0,
                TryAttributeInt(operation, "size", out var accessSize) ? accessSize : 0,
                operation.Evidence,
                out var slot))
        {
            return false;
        }

        // 比值类型元素窄、又没收窄到一个叶字段的写（ArtifactsManager.ArtifactEquipAction：`movi v0.2d, #-1; str d0, [elem]` 只写
        // 12 字节 ArtifactItem 的 state、id 两个 int）不是整颗元素的赋值：留给存值折叠按字段拆。首分量是浮点的（HFA 元素的 `str s0`）
        // 照旧给整颗元素，由 lane 处理按使用处投影。
        var written = Value(operation.Inputs[valueIndex]);
        if (NarrowerThanTheStore(slot.Type, written, accessSize))
        {
            return false;
        }

        if (slot is SemanticExpression.ArrayElement { Type: TypeConstraint.ManagedValue { Type: { } elementType } }
            && accessSize > 0
            && _resolvers.Fields is IInstanceFieldLookup sizes
            && sizes.UnboxedInstanceSize(elementType, _source.Method.DeclaringType) is int elementSize
            && accessSize < elementSize)
        {
            if (LeafAtStart(slot, 4) is not { Type: TypeConstraint.Float } lane)
            {
                return false;
            }

            // 值就是一个标量（`str s3, [elem]`）：写的只是首分量。当整颗写，后面按缺的分量补 0，别的分量就被清掉了（`v[i] = new Vector3(x, 0f, 0f)`，g2 WarpTextExample）。
            if (accessSize == 4 && written.Type is TypeConstraint.Float { Width: 32 })
            {
                slot = lane;
            }
        }

        statement = new SemanticStatement.Assign(
            slot,
            written,
            operation.Evidence);
        return true;
    }

    private bool TryArrayElementFromScaledAddress(
        SemanticExpression address,
        int displacement,
        int accessSize,
        EvidenceSet evidence,
        out SemanticExpression element)
    {
        element = null!;
        if (!TrySplitScaledArrayAddress(
                address,
                out var array,
                out var index,
                out var stride,
                out var header)
            || ManagedArrayType.RankOf(array.Type) < 1
            || !ManagedArrayType.TryElement(array.Type, out var elementType)
            || !AcceptElementStride(elementType, stride, out elementType))
        {
            return false;
        }

        // 步长大于指针宽时 AcceptElementStride 把元素猜成值类型；元数据说它是引用类型时这个猜测不成立——引用元素的
        // 步长只能是指针宽，移位 / 乘数就不是 element_size。引用元素只读了一部分也不是元素访问（整数标量的窄读是取低位）。
        if (elementType is TypeConstraint.ManagedValue { Type: { } guessed }
            && _resolvers.Fields is IInstanceFieldLookup metadata
            && metadata.IsValueType(guessed, _source.Method.DeclaringType) == false
            || elementType is TypeConstraint.ManagedReference && accessSize > 0 && accessSize < stride)
        {
            return false;
        }

        // il2cpp_array_addr_with_size = arr + 32 + size*idx。32 可以留在
        // 取值位移里，也可以先加进基址（add arr, #32 再 smaddl）。两份加起来
        // 必须够到元素区；一次访问宽于一颗元素就是跨了两颗，不能收成 arr[i]。
        var effective = displacement + header;
        if (effective < ArrayLayout.VectorOffset
            || (accessSize > 0 && accessSize > stride))
        {
            return false;
        }

        var remainder = effective - ArrayLayout.VectorOffset;
        var inner = remainder % stride;
        if (inner != 0)
        {
            // 落在值类型元素内部：`items[i].y`。元素体积必须正好是步长。
            if (_resolvers.Fields is not IInstanceFieldLookup lookup
                || ArrayAddressing.RefineValueElement(elementType, lookup, _source.Method.DeclaringType)
                    is not TypeConstraint.ManagedValue { Type: { } valueType } valueElement
                || lookup.UnboxedInstanceSize(valueType) != stride)
            {
                return false;
            }

            elementType = valueElement;
        }

        var offset = remainder / stride;
        SemanticExpression? column = null;
        if (ManagedArrayType.RankOf(array.Type) >= 2)
        {
            if (!TryRectangularLinearIndex(index, out var row, out column, out var boundsArray)
                || !SameArrayBase(array, boundsArray))
            {
                return false;
            }

            index = row;
        }

        if (offset != 0)
        {
            var shifted = column ?? index;
            shifted = new SemanticExpression.Binary(
                "+",
                shifted,
                new SemanticExpression.Constant((long)offset, shifted.Type, evidence),
                shifted.Type,
                evidence);
            if (column is null)
            {
                index = shifted;
            }
            else
            {
                column = shifted;
            }
        }

        element = new SemanticExpression.ArrayElement(
            array,
            index,
            elementType,
            evidence,
            column);
        if (inner != 0)
        {
            if (LeafAt(element, inner, accessSize) is not { } field)
            {
                return false;
            }

            element = field;
            return true;
        }

        // 比值类型元素窄的标量访问落在元素起点：读写的是起点上恰好那么宽的那一层字段（items[i].text），
        // 不是整颗元素。浮点首分量照旧给整颗元素（HFA 的 lane 由后面按使用处投影）。
        if (accessSize < stride
            && LeafAtStart(element, accessSize) is { Type: not TypeConstraint.Float } leaf)
        {
            element = leaf;
        }

        return true;
    }

    /// <summary>
    /// <c>arr + (i * size)</c> / <c>arr + (i &lt;&lt; k)</c>，以及交换后的加数。
    /// size 必须是编译器当场用的 <c>klass-&gt;element_size</c> 立即数。
    /// <paramref name="header"/> 是已经折进基址的 <c>kIl2CppSizeOfArray</c>（0 或 32）。
    /// </summary>
    private bool TrySplitScaledArrayAddress(
        SemanticExpression address,
        out SemanticExpression array,
        out SemanticExpression index,
        out int stride,
        out int header)
    {
        array = null!;
        index = null!;
        stride = 0;
        header = 0;
        address = PeelAddressConversions(address);
        if (address is not SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            return false;
        }

        if (TryArrayBase(binary.Left, out array, out header)
            && TryElementScale(binary.Right, out index, out stride))
        {
            return true;
        }

        if (TryArrayBase(binary.Right, out array, out header)
            && TryElementScale(binary.Left, out index, out stride))
        {
            return true;
        }

        return false;
    }

    /// <summary>
    /// 数组基址，或已经加上 <c>kIl2CppSizeOfArray</c> 的元素区起点。
    /// 只剥整整 32：元素内部的 +8/+16 不能当成数组头。
    /// </summary>
    private bool TryArrayBase(
        SemanticExpression expression,
        out SemanticExpression array,
        out int header)
    {
        array = null!;
        header = 0;
        expression = PeelAddressConversions(expression);
        if (ManagedArrayType.RankOf(expression.Type) >= 1)
        {
            array = expression;
            return true;
        }

        if (expression is not SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            return false;
        }

        if (ManagedArrayType.RankOf(binary.Left.Type) >= 1
            && SemanticConstants.TryInt64(binary.Right, out var baked)
            && baked == ArrayLayout.VectorOffset)
        {
            array = binary.Left;
            header = ArrayLayout.VectorOffset;
            return true;
        }

        if (ManagedArrayType.RankOf(binary.Right.Type) >= 1
            && SemanticConstants.TryInt64(binary.Left, out baked)
            && baked == ArrayLayout.VectorOffset)
        {
            array = binary.Right;
            header = ArrayLayout.VectorOffset;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 乘加/加减的结果在 EmitResult 里已经赋给局部，<see cref="Value"/> 只剩
    /// <c>Local</c>。取值指令必须回到 SSA 定义把 <c>arr + i * size</c> 摊开，
    /// 否则 smaddl 之后的 ldr 永远认不出下标。
    /// </summary>
    private SemanticExpression ReconstructScaledAddress(SsaValueId id, int depth = 0)
    {
        if (depth > 8)
        {
            return Value(id);
        }

        if (Definition(id) is { Opcode: MachineOpcode.Copy, Inputs.Length: 1 } copy)
        {
            return ReconstructScaledAddress(copy.Inputs[0], depth + 1);
        }

        if (Definition(id) is not { } operation)
        {
            return Value(id);
        }

        if (operation.Opcode == MachineOpcode.Multiply && operation.Inputs.Length >= 3)
        {
            return new SemanticExpression.Binary(
                "+",
                ReconstructScaledAddress(operation.Inputs[2], depth + 1),
                new SemanticExpression.Binary(
                    "*",
                    ReconstructScaledAddress(operation.Inputs[0], depth + 1),
                    ReconstructScaledAddress(operation.Inputs[1], depth + 1),
                    OutputType(operation),
                    operation.Evidence),
                OutputType(operation),
                operation.Evidence);
        }

        if (operation.Opcode == MachineOpcode.Multiply && operation.Inputs.Length == 2)
        {
            return new SemanticExpression.Binary(
                "*",
                ReconstructScaledAddress(operation.Inputs[0], depth + 1),
                ReconstructScaledAddress(operation.Inputs[1], depth + 1),
                OutputType(operation),
                operation.Evidence);
        }

        if (operation.Opcode == MachineOpcode.Add && operation.Inputs.Length >= 2)
        {
            if (TryLowerShiftedRegister(operation) is { } shifted)
            {
                return shifted;
            }

            return new SemanticExpression.Binary(
                "+",
                ReconstructScaledAddress(operation.Inputs[0], depth + 1),
                ReconstructScaledAddress(operation.Inputs[1], depth + 1),
                OutputType(operation),
                operation.Evidence);
        }

        return Value(id);
    }

    /// <summary>
    /// <c>j + bounds[1].length * i</c>。只认这次 bounds 乘加，偶然的
    /// <c>a + b * c</c> 不能收成下标。
    /// </summary>
    private bool TryRectangularLinearIndex(
        SemanticExpression index,
        out SemanticExpression row,
        out SemanticExpression column,
        out SemanticExpression array)
    {
        row = null!;
        column = null!;
        array = null!;
        index = PeelAddressConversions(ExpandArithmetic(index));
        if (index is not SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            return false;
        }

        if (TryBoundsLengthProduct(binary.Left, out array, out row))
        {
            column = PeelAddressConversions(ExpandArithmetic(binary.Right));
            return true;
        }

        if (TryBoundsLengthProduct(binary.Right, out array, out row))
        {
            column = PeelAddressConversions(ExpandArithmetic(binary.Left));
            return true;
        }

        return false;
    }

    private bool TryBoundsLengthProduct(
        SemanticExpression expression,
        out SemanticExpression array,
        out SemanticExpression row)
    {
        array = null!;
        row = null!;
        expression = PeelAddressConversions(ExpandArithmetic(expression));
        if (expression is not SemanticExpression.Binary { Operator: "*" or "mul" } product)
        {
            return false;
        }

        if (TrySecondDimensionLength(product.Left, out array))
        {
            row = PeelAddressConversions(ExpandArithmetic(product.Right));
            return true;
        }

        if (TrySecondDimensionLength(product.Right, out array))
        {
            row = PeelAddressConversions(ExpandArithmetic(product.Left));
            return true;
        }

        return false;
    }

    private bool TrySecondDimensionLength(
        SemanticExpression expression,
        out SemanticExpression array)
    {
        array = null!;
        expression = PeelAddressConversions(expression);
        if (expression is SemanticExpression.Local local
            && TrySecondDimensionLengthSsa(new SsaValueId(local.Id), out array))
        {
            return true;
        }

        return TryLoadDisplacement(expression, ArrayLayout.BoundsStride, out var bounds)
            && TryLoadDisplacement(bounds, ArrayLayout.BoundsOffset, out array)
            && ManagedArrayType.RankOf(array.Type) >= 2;
    }

    private bool TrySecondDimensionLengthSsa(SsaValueId id, out SemanticExpression array)
    {
        array = null!;
        id = FollowCopies(id);
        if (Definition(id) is not { Opcode: MachineOpcode.Load } length
            || !TryAttributeInt(length, "displacement", out var lengthOffset)
            || lengthOffset != ArrayLayout.BoundsStride
            || AddressInput(length) is not { } boundsId)
        {
            return false;
        }

        boundsId = FollowCopies(boundsId);
        if (Definition(boundsId) is not { Opcode: MachineOpcode.Load } bounds
            || !TryAttributeInt(bounds, "displacement", out var boundsOffset)
            || boundsOffset != ArrayLayout.BoundsOffset
            || AddressInput(bounds) is not { } arrayId)
        {
            return false;
        }

        array = ReconstructScaledAddress(arrayId);
        return ManagedArrayType.RankOf(array.Type) >= 2;
    }

    private SsaValueId FollowCopies(SsaValueId id)
    {
        var seen = new HashSet<int>();
        while (seen.Add(id.Id)
            && Definition(id) is { Opcode: MachineOpcode.Copy, Inputs.Length: 1 } copy)
        {
            id = copy.Inputs[0];
        }

        return id;
    }

    private SsaValueId? AddressInput(SsaOperation operation)
    {
        var index = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        return index >= 0 && index < operation.Inputs.Length
            ? operation.Inputs[index]
            : null;
    }

    private SemanticExpression ExpandArithmetic(SemanticExpression expression)
    {
        expression = PeelAddressConversions(expression);
        return expression is SemanticExpression.Local local
            ? ReconstructScaledAddress(new SsaValueId(local.Id))
            : expression;
    }

    private static bool TryLoadDisplacement(
        SemanticExpression expression,
        int expected,
        out SemanticExpression receiver)
    {
        receiver = null!;
        expression = PeelAddressConversions(expression);
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var basis, var offset]
            }
            && SemanticConstants.TryInt64(offset, out var displacement)
            && displacement == expected)
        {
            receiver = basis;
            return true;
        }

        return false;
    }

    private static bool SameArrayBase(SemanticExpression left, SemanticExpression right)
    {
        left = PeelAddressConversions(left);
        right = PeelAddressConversions(right);
        if (ReferenceEquals(left, right))
        {
            return true;
        }

        return (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                FieldKey.TokenCompatibleEquals(first.Key, second.Key)
                && (first.Receiver is null && second.Receiver is null
                    || first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && SameArrayBase(leftReceiver, rightReceiver)),
            _ => false
        };
    }

    private static bool TryElementScale(
        SemanticExpression expression,
        out SemanticExpression index,
        out int stride)
    {
        index = null!;
        stride = 0;
        expression = PeelAddressConversions(expression);
        if (expression is SemanticExpression.Binary { Operator: "*" or "mul" } product)
        {
            if (SemanticConstants.TryInt64(product.Right, out var factor)
                && IsPlausibleElementStride(factor))
            {
                index = product.Left;
                stride = (int)factor;
                return true;
            }

            if (SemanticConstants.TryInt64(product.Left, out factor)
                && IsPlausibleElementStride(factor))
            {
                index = product.Right;
                stride = (int)factor;
                return true;
            }

            return false;
        }

        if (expression is SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
            && SemanticConstants.TryInt64(shift.Right, out var bits)
            && bits is >= 1 and <= 10
            && IsPlausibleElementStride(1L << (int)bits))
        {
            index = shift.Left;
            stride = 1 << (int)bits;
            return true;
        }

        return false;
    }

    private static bool IsPlausibleElementStride(long stride) =>
        stride is >= 2 and <= 1024;

    /// <summary>
    /// 引用数组的 element_size 永远是指针宽。机器乘出来的若不是 8，元素只能是
    /// 值类型——<see cref="ManagedArrayType.TryElement"/> 对非基元一律落成引用。
    /// </summary>
    private bool AcceptElementStride(
        TypeConstraint element,
        int stride,
        out TypeConstraint refined)
    {
        refined = element;
        var measured = element switch
        {
            TypeConstraint.ManagedReference => _abi.PointerSize,
            TypeConstraint.Integer { Width: var width } when width > 0 => (width + 7) / 8,
            TypeConstraint.Float { Width: var width } when width > 0 => (width + 7) / 8,
            TypeConstraint.Enum { Underlying.Width: var width } when width > 0 =>
                (width + 7) / 8,
            _ => 0
        };
        if (measured > 0 && measured == stride)
        {
            return true;
        }

        if (element is TypeConstraint.ManagedReference { Type: { } key }
            && stride > _abi.PointerSize
            && stride % 4 == 0)
        {
            refined = new TypeConstraint.ManagedValue(key, element.Evidence);
            return true;
        }

        return measured > 0
            && stride > measured
            && stride - measured < 8
            && stride % 4 == 0;
    }

    private static SemanticExpression PeelAddressConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            if (expression is not SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "zero_extend" or "truncate" or "copy"
                        or "int_convert" or "uint_convert" or "cast"
                } unary)
            {
                return expression;
            }

            expression = unary.Operand;
        }

        return expression;
    }

    /// <summary>
    /// <c>arr[i] = v</c> 的写侧，判据与 <see cref="TryLowerArrayElementViaAddress"/> 完全同规。
    ///
    /// 读侧一直有这条路，写侧没有——同一个 <c>add xt, arr, xi, lsl #k</c> 算出来的地址，
    /// 取值认得出是元素读，存值却只能落成 <c>store.unknown(v, 地址, 位移)</c>。
    /// 数组元素赋值在 il2cpp 里到处都是，这个缺口占掉不少残留。
    ///
    /// 元素宽由移位量确定（<c>il2cpp_array_addr_with_size</c> 就是
    /// <c>arr + kIl2CppSizeOfArray + size * idx</c>），数组头偏移是 64 位下的 32 字节。
    /// 两者都不随 Unity 版本或 metadata 版本变。
    /// </summary>
    private bool TryLowerArrayElementStore(
        SsaOperation operation,
        out SemanticStatement statement)
    {
        statement = null!;
        var receiverIndex = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        if (operation.Opcode != MachineOpcode.Store
            || !TryAttributeInt(operation, "valueInput", out var valueIndex)
            || valueIndex < 0
            || valueIndex >= operation.Inputs.Length
            || receiverIndex < 0
            || receiverIndex >= operation.Inputs.Length
            || !TryAttributeInt(operation, "displacement", out var displacement)
            || displacement < ArrayLayout.VectorOffset
            || !TryAttributeInt(operation, "size", out var size)
            || size <= 0
            || Definition(operation.Inputs[receiverIndex]) is not
                { Opcode: MachineOpcode.Add, Inputs.Length: 2 } address
            || ShiftAmount(address) is not { } shift
            || !AddressInputsReadableAt(address, operation))
        {
            return false;
        }

        if (1 << shift != size
            || (displacement - ArrayLayout.VectorOffset) % size != 0
            || IsWiderValueElement(address, 1 << shift))
        {
            if (!TryValueElementField(operation, address, 1 << shift, displacement, size, out var field))
            {
                return false;
            }

            statement = new SemanticStatement.Assign(field, Value(operation.Inputs[valueIndex]), operation.Evidence);
            return true;
        }

        var left = Value(address.Inputs[0]);
        var right = Value(address.Inputs[1]);
        var array = ManagedArrayType.IsSingleDimensional(left.Type) ? left
            : ManagedArrayType.IsSingleDimensional(right.Type) ? right
            : null;
        // 两侧都像数组时认不出谁是下标，不猜。
        if (array is null
            || (ManagedArrayType.IsSingleDimensional(left.Type)
                && ManagedArrayType.IsSingleDimensional(right.Type))
            || !ManagedArrayType.TryElement(array.Type, out var element))
        {
            return false;
        }

        if (NarrowerThanTheStore(element, Value(operation.Inputs[valueIndex]), size))
        {
            return false;
        }

        var index = ReferenceEquals(array, left) ? right : left;
        var offset = (displacement - ArrayLayout.VectorOffset) / size;
        var slot = new SemanticExpression.ArrayElement(
            array,
            offset == 0
                ? index
                : new SemanticExpression.Binary(
                    "+",
                    index,
                    new SemanticExpression.Constant(
                        (long)offset,
                        index.Type,
                        operation.Evidence),
                    index.Type,
                    operation.Evidence),
            element,
            operation.Evidence);
        statement = new SemanticStatement.Assign(
            slot,
            Value(operation.Inputs[valueIndex]),
            operation.Evidence);
        return true;
    }

    /// <summary>
    /// 写侧对应 <see cref="TryLowerArrayElement"/>：
    /// <c>str xt, [arr, xi, lsl #k]</c>，位移 0，元素区起点折进下标。
    /// 读侧一直认这条，写侧原先只认 <c>add</c> 再 <c>str #32</c>，于是
    /// <c>arr[i] = v</c> 落成 <c>store.unknown(v, arr, i)</c>。
    /// </summary>
    private bool TryLowerArrayElementStoreIndexed(
        SsaOperation operation,
        out SemanticStatement statement)
    {
        statement = null!;
        if (operation.Opcode != MachineOpcode.Store
            || !TryAttributeInt(operation, "valueInput", out var valueIndex)
            || !TryAttributeInt(operation, "addressInput", out var arrayIndex)
            || !TryAttributeInt(operation, "indexInput", out var indexIndex)
            || valueIndex < 0
            || arrayIndex < 0
            || indexIndex < 0
            || valueIndex >= operation.Inputs.Length
            || arrayIndex >= operation.Inputs.Length
            || indexIndex >= operation.Inputs.Length
            || valueIndex == arrayIndex
            || valueIndex == indexIndex
            || arrayIndex == indexIndex
            || TryAttributeInt(operation, "displacement", out var displacement)
                && displacement != 0
            || Value(operation.Inputs[arrayIndex]) is not { } array
            || !ManagedArrayType.IsSingleDimensional(array.Type)
            || !ManagedArrayType.TryElement(array.Type, out var element)
            || IsDerivedAddress(operation.Inputs[arrayIndex]))
        {
            return false;
        }

        var shift = TryAttributeInt(operation, "index-shift", out var indexed)
                && indexed is >= 0 and <= 4
            ? indexed
            : ShiftAmount(operation);
        if (shift is not { } amount)
        {
            return false;
        }

        var scale = 1 << amount;
        if (ArrayLayout.VectorOffset % scale != 0
            || TryAttributeInt(operation, "size", out var size)
                && size > 0
                && size != scale)
        {
            return false;
        }

        // 和读侧 TryLowerArrayElement 同规：值类型元素按值类型定型；一步下标走一颗元素，体积得正好是步长，
        // 按分量步长寻址（Vector3[] 上 `lsl #2`）写的是元素里的字段，不是 `arr[i] = v`。
        var lookup = _resolvers.Fields as IInstanceFieldLookup;
        element = ArrayAddressing.RefineValueElement(element, lookup, _source.Method.DeclaringType);
        if (element is TypeConstraint.ManagedValue { Type: { } valueType }
            && lookup?.UnboxedInstanceSize(valueType, _source.Method.DeclaringType) is int elementSize
            && elementSize != scale)
        {
            return false;
        }

        var index = ApplyIndexExtend(operation, Value(operation.Inputs[indexIndex]));
        var slot = new SemanticExpression.ArrayElement(
            array,
            new SemanticExpression.Binary(
                "-",
                index,
                new SemanticExpression.Constant(
                    (long)(ArrayLayout.VectorOffset / scale),
                    index.Type,
                    operation.Evidence),
                index.Type,
                operation.Evidence),
            element,
            operation.Evidence);
        if (NarrowerThanTheStore(element, Value(operation.Inputs[valueIndex]), size))
        {
            return false;
        }

        statement = new SemanticStatement.Assign(
            slot,
            Value(operation.Inputs[valueIndex]),
            operation.Evidence);
        return true;
    }

    /// <summary>
    /// <c>str wt, [xn, wm, lsl #k]</c> 的基址还不是 <c>T[]</c>。
    /// 把移位留在 <c>store.unknown</c> 里，和读侧的 <c>load.unknown(base, i &lt;&lt; k)</c> 同形。
    /// NativeArray 等没有对象头的缓冲靠这个宽度认出元素。
    /// </summary>
    private bool TryLowerScaledIndexStore(
        SsaOperation operation,
        out SemanticStatement statement)
    {
        statement = null!;
        if (operation.Opcode != MachineOpcode.Store
            || !TryAttributeInt(operation, "valueInput", out var valueIndex)
            || !TryAttributeInt(operation, "addressInput", out var addressIndex)
            || !TryAttributeInt(operation, "indexInput", out var indexIndex)
            || valueIndex < 0
            || addressIndex < 0
            || indexIndex < 0
            || valueIndex >= operation.Inputs.Length
            || addressIndex >= operation.Inputs.Length
            || indexIndex >= operation.Inputs.Length
            || valueIndex == addressIndex
            || valueIndex == indexIndex
            || addressIndex == indexIndex
            || TryAttributeInt(operation, "displacement", out var displacement)
                && displacement != 0)
        {
            return false;
        }

        var shift = TryAttributeInt(operation, "index-shift", out var indexed)
                && indexed is >= 0 and <= 4
            ? indexed
            : ShiftAmount(operation);
        if (shift is not { } amount || amount == 0)
        {
            return false;
        }

        var index = ApplyIndexExtend(operation, Value(operation.Inputs[indexIndex]));
        var scaled = new SemanticExpression.Binary(
            "<<",
            index,
            new SemanticExpression.Constant(
                (long)amount,
                new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence),
                operation.Evidence),
            index.Type,
            operation.Evidence);
        statement = new SemanticStatement.StoreIntrinsic(
            "store.unknown",
            [
                Value(operation.Inputs[valueIndex]),
                Value(operation.Inputs[addressIndex]),
                scaled
            ],
            operation.Evidence)
        {
            AccessWidth = AccessSize(operation),
            ValueCount = 1
        };
        return true;
    }

    /// <summary>
    /// 基址来自一次数组分配、偏移是常量：这是值类型数组元素里某个字段的访问。
    ///
    /// <c>new T[n] { … }</c>（T 是值类型）在 il2cpp 里编成一次
    /// <c>RuntimeArray* SZArrayNew(RuntimeClass* arrayType, uint32_t length)</c>，
    /// 再跟一长串按常量偏移的读写。那个分配函数在 stripped 镜像里没有符号，helper 表
    /// 按名字授权绑不上，于是整串都落成 <c>store.unknown/store.compound(…, 基址, 偏移)</c>
    /// ——读的人只看到一堆偏移数字，看不出这是数组初始化。
    ///
    /// 判据全部来自 il2cpp 的定义，不随 Unity 版本或 metadata 版本变：分配调用的第一实参
    /// 是数组类型自己的类型槽（这个签名 2020.3/metadata 27 到 6000.3/metadata 39 没改过）；
    /// 元素区起点是 <c>kIl2CppSizeOfArray</c>（<see cref="ManagedArrayType.VectorOffset"/>）；
    /// 元素宽取 <c>Il2CppTypeDefinitionSizes.instance_size</c> 去掉对象头。
    ///
    /// 在 SSA 层认而不是等到语义层：这里的基址是 SSA 值，一个值只有一个定义；语义层的
    /// 局部编号是合并过的，同一个编号会承载别的值，按它追踪会把不相干的语句也算进来。
    /// </summary>
    private bool TryLowerArrayAllocationSlot(
        SsaOperation operation,
        out SemanticExpression.Field slot)
    {
        slot = null!;
        var receiverIndex = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        if (receiverIndex < 0
            || receiverIndex >= operation.Inputs.Length
            || !TryAttributeInt(operation, "displacement", out var displacement)
            || _resolvers.Fields is not IInstanceFieldLookup lookup)
        {
            return false;
        }

        // 「数组 + 常量」再按小偏移访问：两段偏移并起来才是真正的位置。
        var (arrayValue, totalOffset) =
            PeelConstantAddress(operation.Inputs[receiverIndex], displacement);
        if (totalOffset < ArrayLayout.VectorOffset
            || AllocatedArrayElement(arrayValue) is not var (arrayType, element)
            // 基元元素没有字段可访问。元素类型一旦认错（把别的 helper 当成了数组分配，
            // 或者类型槽指的不是这个数组），按偏移查回来的会是某个不相干类型的字段名
            // ——那是看着像源码其实全错的东西，比留着 intrinsic 糟糕得多。
            || IsPrimitiveElement(element)
            // 只有值类型元素内联在数组里：引用类型元素的槽只是一枚指针，`[arr + 48]` 是 arr[2]，
            // 不是 arr[0] 指向的那个对象偏移 16 上的字段（那要先读出指针再访问）。
            || lookup.IsValueType(element) != true
            || lookup.UnboxedInstanceSize(element) is not { } stride
            || stride <= 0)
        {
            return false;
        }

        var byteOffset = totalOffset - ArrayLayout.VectorOffset;
        if (lookup.FindInstanceField(element, byteOffset % stride) is not { } field)
        {
            return false;
        }

        // 访问宽度比字段还宽（`str x8` 压在 1 字节 bool 上、`str q0` 压在 8 字节 long 上）：
        // 这不是对那个字段的赋值，是 clang 展开的整颗结构体 memcpy 的一段。留成
        // 原始的 store/load，让分段拷贝折叠先拼回整颗；拼不回去时字段折叠仍会按偏移收。
        if (operation.Opcode == MachineOpcode.Store
            && IsOverwideAccess(operation, ElementFieldWidth(field.Type, lookup, _abi.PointerSize)))
        {
            return false;
        }

        var elemIndex = byteOffset / stride;
        if (elemIndex < 0 || elemIndex > int.MaxValue)
        {
            return false;
        }

        var array = ArrayBase(arrayValue, arrayType, operation.Evidence);
        slot = new SemanticExpression.Field(
            field.Key,
            new SemanticExpression.ArrayElement(
                array,
                new SemanticExpression.Constant(
                (int)elemIndex,
                    new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence),
                    operation.Evidence),
                new TypeConstraint.ManagedValue(element, operation.Evidence),
                operation.Evidence),
            false,
            field.Type,
            operation.Opcode == MachineOpcode.Load && IsOverwideAccess(operation, ElementFieldWidth(field.Type, lookup, _abi.PointerSize))
                ? WideAccessEvidence.Tag(operation.Evidence, AccessSize(operation), byteOffset % stride)
                : operation.Evidence);
        return true;
    }

    /// <summary>
    /// 成对存储写进数组元素：<c>stp x0, x1, [arr, #偏移]</c> 一条指令写两个相邻的槽。
    ///
    /// 判据与单槽那条<see cref="TryLowerArrayAllocationSlot"/>同规，只多一步：值按顺序
    /// 落在连续的字段上，每个字段的宽度决定下一个从哪开始。任何一个值查不到字段、
    /// 或者越过了元素边界，整条都不折——只发一半会把另一半的赋值悄悄丢掉。
    /// </summary>
    private bool TryLowerArrayAllocationSlots(
        SsaOperation operation,
        out ImmutableArray<SemanticStatement> assignments)
    {
        assignments = default;
        if (!TryAttributeInt(operation, "addressInput", out var receiverIndex)
            || receiverIndex <= 0
            || receiverIndex >= operation.Inputs.Length
            || !TryAttributeInt(operation, "displacement", out var displacement)
            || _resolvers.Fields is not IInstanceFieldLookup lookup)
        {
            return false;
        }

        var (arrayValue, totalOffset) =
            PeelConstantAddress(operation.Inputs[receiverIndex], displacement);
        if (totalOffset < ArrayLayout.VectorOffset
            || AllocatedArrayElement(arrayValue) is not var (arrayType, element)
            || IsPrimitiveElement(element)
            || lookup.IsValueType(element) != true
            || lookup.UnboxedInstanceSize(element) is not { } stride
            || stride <= 0)
        {
            return false;
        }

        var byteOffset = totalOffset - ArrayLayout.VectorOffset;
        var elemIndex = byteOffset / stride;
        if (elemIndex < 0 || elemIndex > int.MaxValue)
        {
            return false;
        }

        var array = ArrayBase(arrayValue, arrayType, operation.Evidence);
        var slot = new SemanticExpression.ArrayElement(
            array,
            new SemanticExpression.Constant(
                (int)elemIndex,
                new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence),
                operation.Evidence),
            new TypeConstraint.ManagedValue(element, operation.Evidence),
            operation.Evidence);
        // 第一路已经是元素类型的整颗结构体（9–16 字节的值类型按 AAPCS64 在 x0/x1 里，
        // `stp x0, x1` 写的就是整个元素）：这是 `arr[i] = v`，不是两个相邻字段各一半。
        if (byteOffset % stride == 0
            && receiverIndex == 2
            && TryInput(operation, 0, out var whole)
            && whole.Type is TypeConstraint.ManagedValue { Type: { } wholeType }
            && TypeKey.SameDefinition(wholeType, element))
        {
            assignments = [new SemanticStatement.Assign(slot, whole, operation.Evidence)];
            return true;
        }

        // 每一路的宽度是访问总宽除以寄存器数：`stp x0, x1` 各 8 字节，`stp q1, q0` 各 16，`stp s0, s1` 各 4。
        // 每一路按实际写入字节数前进（不能按外层结构体字段宽度跳：写 `ControlPoint.a` 的前 4 字节时
        // 下一个 4 字节是 `a.y`，不是 12 字节外的 `b`）。字段更宽且是值类型时按字节位移往里下钻到同宽字段。
        var laneWidth = TryAttributeInt(operation, "size", out var accessSize) && accessSize > 0
            ? accessSize / receiverIndex
            : 0;
        if (laneWidth <= 0)
        {
            return false;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticStatement>(receiverIndex);
        var cursor = (long)(byteOffset % stride);
        for (var index = 0; index < receiverIndex; index++)
        {
            if (cursor + laneWidth > stride
                || !TryInput(operation, index, out var value)
                || ResolveExactElementField(slot, element, cursor, laneWidth, lookup, operation.Evidence, _abi.PointerSize) is not { } target)
            {
                return false;
            }

            builder.Add(new SemanticStatement.Assign(
                target,
                value,
                operation.Evidence));
            cursor += laneWidth;
        }

        assignments = builder.ToImmutable();
        return true;
    }

    /// <summary>
    /// 在值类型数组元素 <paramref name="element"/> 内字节偏移 <paramref name="offset"/> 处找一个宽度正好为
    /// <paramref name="width"/> 的字段链（允许钻进嵌套值类型字段，例如 `ControlPoint.a.x` / `ControlPoint.a.y`）。
    /// </summary>
    private static SemanticExpression.Field? ResolveExactElementField(
        SemanticExpression receiver,
        TypeKey owner,
        long offset,
        int width,
        IInstanceFieldLookup lookup,
        EvidenceSet evidence,
        int pointerSize = 8)
    {
        var currentReceiver = receiver;
        var currentOwner = owner;
        var currentOffset = offset;
        for (var depth = 0; depth < 6; depth++)
        {
            if (lookup.FindInstanceField(currentOwner, currentOffset) is { } field)
            {
                var fieldExpr = new SemanticExpression.Field(
                    field.Key,
                    currentReceiver,
                    false,
                    field.Type,
                    evidence);
                var fieldWidth = ElementFieldWidth(field.Type, lookup, pointerSize);
                if (fieldWidth == width)
                {
                    return fieldExpr;
                }

                if (fieldWidth > width
                    && field.Type is TypeConstraint.ManagedValue { Type: { } nested }
                    && lookup.IsValueType(nested) == true)
                {
                    currentReceiver = fieldExpr;
                    currentOwner = nested;
                    currentOffset = 0;
                    continue;
                }

                return null;
            }

            if (lookup.FindEnclosingValueField(currentOwner, currentOffset, out var start) is
                {
                    Type: TypeConstraint.ManagedValue { Type: { } enclosing }
                } enclosingField
                && lookup.IsValueType(enclosing) == true)
            {
                currentReceiver = new SemanticExpression.Field(
                    enclosingField.Key,
                    currentReceiver,
                    false,
                    enclosingField.Type,
                    evidence);
                currentOwner = enclosing;
                currentOffset -= start;
                continue;
            }

            return null;
        }

        return null;
    }

    /// <summary>
    /// 字段占几个字节。引用与拿不准的按一个槽算——这里和
    /// <see cref="ManagedArrayType.VectorOffset"/> 同属 64 位布局，两者要一致。
    /// </summary>
    private static long ElementFieldWidth(TypeConstraint type, IInstanceFieldLookup lookup, int pointerSize = 8) =>
        type switch
        {
            TypeConstraint.Integer { Width: var width } when width > 0 => (width + 7) / 8,
            TypeConstraint.Float { Width: var width } when width > 0 => (width + 7) / 8,
            TypeConstraint.Enum { Underlying.Width: var width } when width > 0 =>
                (width + 7) / 8,
            TypeConstraint.ManagedValue { Type: { } key } =>
                lookup.UnboxedInstanceSize(key) ?? pointerSize,
            _ => pointerSize
        };

    /// <summary>访存宽度（<c>size</c> 属性）严格大于落点字段的宽度。</summary>
    private static bool IsOverwideAccess(SsaOperation operation, long fieldWidth) =>
        TryAttributeInt(operation, "size", out var accessSize)
        && accessSize > 0
        && fieldWidth > 0
        && accessSize > fieldWidth;

    /// <summary>
    /// 这个分配结果的每一处使用都是「常量偏移的元素访问」吗。
    ///
    /// 全是才敢把它的类型补成 <c>T[]</c>：补了之后元素访问才能渲染成 <c>arr[i].f</c>
    /// 而不是退回 intrinsic。但只要有一处是别的用法——按字节做算术、当指针传出去——
    /// 那里就会变成「数组 + 偏移」，既编不过也不是原义。
    ///
    /// 在 SSA 层数使用点：一个值只有一个定义，遍历所有指令就能穷尽它的用处，
    /// 不像语义层的局部编号会把别的值也算进来。
    /// </summary>
    private bool AllUsesAreConstantElementAccess(SsaValueId array)
    {
        var operations = _source.Blocks.Values
            .SelectMany(block => block.Operations)
            .ToArray();
        // 队列里带着「到这个值为止累加的常量偏移」：两步寻址的第二步偏移是 0，
        // 只看那一步会误判成在写数组头。
        var pending = new Queue<(SsaValueId Value, long Offset)>();
        var seen = new HashSet<SsaValueId>();
        pending.Enqueue((array, 0L));
        var uses = 0;
        while (pending.TryDequeue(out var item))
        {
            if (!seen.Add(item.Value))
            {
                continue;
            }

            foreach (var operation in operations)
            {
                for (var index = 0; index < operation.Inputs.Length; index++)
                {
                    if (operation.Inputs[index] != item.Value)
                    {
                        continue;
                    }

                    uses++;
                    // il2cpp 在每次数组访问前插一次判空，机器码就是 cbz/cbnz 与零比较。
                    // 判空对引用类型天经地义，补了类型照样成立，不该拦住整段。
                    if (operation.Opcode is MachineOpcode.ConditionalBranch
                        && operation.Attributes?.GetValueOrDefault("mnemonic")
                            is "cbz" or "cbnz")
                    {
                        continue;
                    }

                    // 纯拷贝不改变这是个什么东西——寄存器分配把数组指针存进
                    // callee-saved 再取回来很常见。跟到拷贝的结果继续查。
                    if (operation.Opcode is MachineOpcode.Copy or MachineOpcode.BitCast)
                    {
                        foreach (var output in operation.Outputs)
                        {
                            pending.Enqueue((output, item.Offset));
                        }

                        continue;
                    }

                    // 带移位的加法是下标寻址（`il2cpp_array_addr_with_size` 里的
                    // `size * idx`）。它的结果全被「宽度与移位量对得上」的访问消费时，
                    // 那些访问会认成元素访问、这条加法随之折掉，补类型不会留下
                    // 「数组 + 整数」。对不上就不能放行。
                    if (operation.Opcode is MachineOpcode.Add)
                    {
                        if (ShiftedAddFeedsElementAccess(operation, operations))
                        {
                            continue;
                        }

                        // 「数组 + 常量」是两步寻址的前半步：clang 对大偏移先加一个
                        // 立即数，再按小偏移访问。元素访问识别会穿过它把两段偏移并起来，
                        // 所以跟到它的结果继续查即可。
                        if (ConstantAddendOf(operation) is { } addend)
                        {
                            foreach (var output in operation.Outputs)
                            {
                                pending.Enqueue((output, item.Offset + addend));
                            }

                            continue;
                        }

                        return false;
                    }

                    // 把数组指针存进字段或栈槽（`this.items = arr`）。它出现在值位置
                    // 而不是地址位置，存的是引用本身，补类型照样成立。
                    if (operation.Opcode is MachineOpcode.Store
                        && index != (TryAttributeInt(operation, "addressInput", out var valueSide)
                            ? valueSide
                            : 0))
                    {
                        continue;
                    }

                    // 当实参传出去（`Call("vibrate", arr)`）。跟存进字段同理——传的是引用
                    // 本身，不是拿它当地址去解引用，补类型照样成立。`new T[n]{…}` 建完就
                    // 传走是源码里最常见的写法，拦住它等于这条路基本用不上。
                    if (operation.Opcode is MachineOpcode.Call)
                    {
                        continue;
                    }

                    if (operation.Opcode is not (MachineOpcode.Load or MachineOpcode.Store)
                        || index != (TryAttributeInt(operation, "addressInput", out var addressInput)
                            ? addressInput
                            : 0)
                        || !TryAttributeInt(operation, "displacement", out var displacement)
                        || displacement < 0)
                    {
                        return false;

                    }

                    // 元素区之前是数组自己的头：klass、monitor、bounds、max_length。
                    // 读它们照样是数组的用法——`arr.Length` 就是读 max_length；写头
                    // 才说明这个值被当成别的东西使唤了。
                    // 总偏移才是真正的位置：两步寻址里前一步的常量也要算进来。
                    if (item.Offset + displacement < ArrayLayout.VectorOffset
                        && operation.Opcode is not MachineOpcode.Load)
                    {
                        return false;
                    }
                }
            }
        }

        return uses > 0;
    }

    /// <summary>
    /// 基址的类型已经是数组、偏移是常量：这就是元素访问。
    ///
    /// 数组字段、数组参数、被 retyping 铺过类型的局部都是这个形状。读侧已有的那条路
    /// （<see cref="TryLowerArrayElementViaAddress"/>）只认 <c>add arr, i, lsl #k</c> 那种
    /// 变量下标寻址；源码里写死下标（<c>items[1]</c>）时编译器直接发一条常量偏移的取值，
    /// 那一路原先没人认，只能落成 <c>load.unknown(arr, 40)</c>。
    ///
    /// 元素宽按 il2cpp 的规则取：引用元素就是一个指针，值元素是
    /// <c>Il2CppTypeDefinitionSizes.instance_size</c> 去掉对象头。偏移正好落在元素边界
    /// 就是 <c>arr[i]</c>，落在元素内部就再查一层字段，得到 <c>arr[i].f</c>。
    /// </summary>
    private bool TryLowerTypedArrayElement(
        SsaOperation operation,
        out SemanticExpression expression)
    {
        expression = null!;
        var receiverIndex = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        if (receiverIndex < 0
            || receiverIndex >= operation.Inputs.Length
            || !TryAttributeInt(operation, "displacement", out var displacement)
            || displacement < ArrayLayout.VectorOffset)
        {
            return false;
        }

        var array = Value(operation.Inputs[receiverIndex]);
        // 基址是「数组 ± 偏移」算出来的派生地址（`add x, arr, i, lsl #k`、`smaddl x, wi, wk, arr`）时它不是数组对象本身：
        // 沿用了数组类型也不能按它取第 n 个元素，否则下标寻址会读成 `(arr + (i << k))[0]`。下标寻址交给前面按移位 / 乘数
        // 核对步长的几条。每轮前进的游标（`p = arr + 32` 进循环、`p += 44`，定义是 φ）同理：`ldr x9, [p, #0x20]` 读的是当前元素
        // 偏移 32 处的字段，不是 `p[0]`（GameCamera.PushOutOfColliders 的 RaycastHit 循环）。
        if (Definition(operation.Inputs[receiverIndex]) is { Opcode: MachineOpcode.Add or MachineOpcode.Subtract or MachineOpcode.Multiply }
            || PeelAddressConversions(array) is SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub" }
            || IsDerivedAddress(operation.Inputs[receiverIndex]))
        {
            return false;
        }

        if (!ManagedArrayType.IsSingleDimensional(array.Type))
        {
            // 刚分配出来的数组还没定型：il2cpp 把 SZArrayNew 的结果当普通指针传下去，
            // 类型只在分配点的类型槽里。`new object[1]` 紧跟一条 `arr[0] = v` 就是这个
            // 形状，补不上类型的话整串都落成 store.unknown(v, 基址, 32)。
            array = AllocatedArrayBase(operation.Inputs[receiverIndex], operation.Evidence)
                ?? array;
        }

        if (!ManagedArrayType.IsSingleDimensional(array.Type)
            || !ManagedArrayType.TryElement(array.Type, out var element))
        {
            return false;
        }

        // TryElement 对非基元元素一律给引用；metadata 说它是值类型时，元素按未装箱体积排布，
        // 不是 8 字节一个槽——否则 `[arr + 32 + 32]` 会被算成第 4 个元素而不是第 0 个的尾字段。
        if (element is TypeConstraint.ManagedReference { Type: { } elementKey }
            && _resolvers.Fields is IInstanceFieldLookup elementLookup
            && elementLookup.IsValueType(elementKey) == true)
        {
            element = new TypeConstraint.ManagedValue(elementKey, element.Evidence);
        }

        if (ElementStride(element) is not { } stride || stride <= 0)
        {
            return false;
        }

        // 访问比一个元素宽（`movi v0.2s, #2; stur d0, [arr, #0x24]` 一次写两个 int，`ldr q0, [arr, #0x20]` 一次读四个 float）：
        // 不是 `arr[i]` 这一个元素。按一个元素收就把后面那几个元素的写（读）丢了——game_9 Player.ResetValues 的
        // `structures[1] = 2; structures[2] = 2;` 只剩 `structures[1] = (int)2L`。留给按字节切宽读写的那几趟（与字段同一套），这里不认。
        if (TryAttributeInt(operation, "size", out var accessSize) && accessSize > stride)
        {
            return false;
        }

        var byteOffset = displacement - ArrayLayout.VectorOffset;
        var slot = new SemanticExpression.ArrayElement(
            array,
            new SemanticExpression.Constant(
                checked((int)(byteOffset / stride)),
                new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence),
                operation.Evidence),
            element,
            operation.Evidence);
        var fieldOffset = byteOffset % stride;
        if (fieldOffset == 0)
        {
            // 元素起点。值类型元素：
            // 1) 比元素窄的写是首字段（或整颗拷贝的第一段），落到下面按偏移查字段；
            // 2) 比元素窄的标量/枚举/引用读（如 20 字节结构体数组 arr[0] 上的 ldr w）读的是起点上恰好那么宽的叶字段，不是整颗元素；
            //    浮点首分量照旧给整颗元素（HFA 的 lane 由后面按使用处投影）。
            if (element is TypeConstraint.ManagedValue
                && TryAttributeInt(operation, "size", out var narrowSize)
                && narrowSize > 0
                && narrowSize < stride)
            {
                if (operation.Opcode == MachineOpcode.Load)
                {
                    if (LeafAtStart(slot, narrowSize) is { Type: not TypeConstraint.Float } leaf)
                    {
                        expression = leaf;
                        return true;
                    }

                    expression = slot;
                    return true;
                }

                if (operation.Opcode != MachineOpcode.Store)
                {
                    expression = slot;
                    return true;
                }
            }
            else
            {
                expression = slot;
                return true;
            }
        }

        // 落在元素内部：只有值类型才有字段可查，查不到就不认。
        if (element is not TypeConstraint.ManagedValue { Type: { } valueType }
            || _resolvers.Fields is not IInstanceFieldLookup lookup
            || lookup.FindInstanceField(valueType, fieldOffset) is not { } field
            || operation.Opcode == MachineOpcode.Store
                && IsOverwideAccess(operation, ElementFieldWidth(field.Type, lookup, _abi.PointerSize)))
        {
            return false;
        }

        // 比字段宽的读（`ldr x9` 连 bool 和后面的 bool 一起搬）：起点解成字段，读宽记在证据里，同宽的写据此把相邻字段一起拷过去。
        expression = new SemanticExpression.Field(
            field.Key,
            slot,
            false,
            field.Type,
            operation.Opcode == MachineOpcode.Load && IsOverwideAccess(operation, ElementFieldWidth(field.Type, lookup, _abi.PointerSize))
                ? WideAccessEvidence.Tag(operation.Evidence, AccessSize(operation), fieldOffset)
                : operation.Evidence);
        return true;
    }

    /// <summary>
    /// 数组分配本身：<c>RuntimeArray* SZArrayNew(RuntimeClass* arrayType, uint32_t length)</c>
    /// 折回 <c>new T[n]</c>。
    ///
    /// 判据与元素访问那几条同源（见 <see cref="AllocatedArrayElement"/>）：第一实参是数组
    /// 自己的类型槽。长度是第二实参——C 调用约定下参数按序摆，这个签名从 2020.3/metadata 27
    /// 到 6000.3/metadata 39 没改过。
    ///
    /// stripped 镜像里这个 helper 没有符号，helper 表按名字授权绑不上，整句就落成
    /// <c>call.unknown(typeof(T[]), n)</c>——「建一个多长的什么数组」明明都写在实参里了。
    /// </summary>
    private bool TryLowerArrayAllocation(
        SsaOperation operation,
        out SemanticExpression allocation)
    {
        allocation = null!;
        if (operation.Inputs.Length < 2 || operation.Outputs.Length < 1)
        {
            return false;
        }

        // 多维数组：GenArrayNew(RuntimeClass*, il2cpp_array_size_t* dimensions)（2020–6000 同签名），
        // 第二实参是栈上 dims 数组的地址，各维长度是调用前写进去的。
        if (RectangularArrayType(operation) is var (rectangularType, rectangularElement, rank))
        {
            return TryLowerRectangularAllocation(operation, rectangularType, rectangularElement, rank, out allocation);
        }

        // 不按实参个数判：这一层的 call 带着整套寄存器当输入（十几个是常态），
        // 而前两个参数的位置由 C 调用约定固定，够用了。
        if (AllocatedArrayType(operation) is not var (arrayType, element))
        {
            return false;
        }

        // 长度是 uint32_t。取回来不是个整数就说明认错了对象，别把它写进 `new T[…]`。
        var length = Value(operation.Inputs[1]);
        if (length.Type is not (TypeConstraint.Integer or TypeConstraint.Enum))
        {
            return false;
        }

        // 返回值确实被当数组使唤。这道检查是元素访问那几条路的安全底线，分配这条也得过：
        // 判据只有「第一实参是数组类型槽」时它太松，配上使用点才站得住。
        if (!AllUsesAreConstantElementAccess(operation.Outputs[0]))
        {
            return false;
        }

        allocation = new SemanticExpression.NewArray(
            element,
            length,
            new TypeConstraint.ManagedReference(arrayType, operation.Evidence),
            operation.Evidence);
        return true;
    }

    /// <summary>
    /// <c>GenArrayNew(klass, dims)</c>：dims 指向本帧上的 <c>il2cpp_array_size_t[rank]</c>（每维 8 字节）。
    /// 各维长度从同一块里紧挨在调用前的那几条栈写里取：<c>stp x8, x9, [sp, #off]</c> 是两个标量，
    /// <c>str q0, [sp, #off]</c> 是从只读段一次搬来的 16 字节常量（两维都是常数时 clang 就这么写），
    /// 直接按地址读镜像。找不到的那一维退成 <c>load.unknown(sp, off)</c>，结构仍是多维的。
    /// </summary>
    private bool TryLowerRectangularAllocation(
        SsaOperation operation,
        TypeKey arrayType,
        TypeKey element,
        int rank,
        out SemanticExpression allocation)
    {
        allocation = null!;
        var (dimsBase, dimsOffset) = PeelConstantAddress(operation.Inputs[1], 0);
        var frame = Value(dimsBase);
        var onFrame = _source.Values.TryGetValue(dimsBase, out var baseValue)
            && _abi.IsStackPointerRegister(baseValue.Variable);
        if (!onFrame && !IsFrameAddress(frame) && !IsFrameAddress(Value(operation.Inputs[1])))
        {
            return false;
        }

        var slotStride = _abi.PointerSize;
        var lengths = new SemanticExpression[rank];
        for (var dimension = 0; dimension < rank; dimension++)
        {
            var slot = dimsOffset + (long)slotStride * dimension;
            lengths[dimension] = TryDimensionLength(operation, dimsBase, slot)
                ?? new SemanticExpression.RuntimeIntrinsic(
                    "load.unknown",
                    [
                        frame,
                        new SemanticExpression.Constant(
                            slot,
                            new TypeConstraint.Integer(_abi.PointerBits, Signedness.Signed, operation.Evidence),
                            operation.Evidence)
                    ],
                    new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence),
                    operation.Evidence);
        }

        allocation = new SemanticExpression.NewArray(
            element,
            lengths[0],
            new TypeConstraint.ManagedReference(arrayType, operation.Evidence),
            operation.Evidence)
        {
            ExtraLengths = [.. lengths.Skip(1)]
        };
        return true;
    }

    private SemanticExpression? TryDimensionLength(SsaOperation call, SsaValueId dimsBase, long slot)
    {
        // 先在本块里从调用往前找最近的一次写；clang 常把好几个 dims 数组的写一起提前到方法开头，
        // 本块找不到时，整方法里对这一格恰好只有一次写的，也是它。
        if (_currentBlock is { } block)
        {
            var index = block.Operations.IndexOf(call);
            for (var cursor = index - 1; cursor >= 0; cursor--)
            {
                if (TryDimensionStore(block.Operations[cursor], dimsBase, slot, out var length))
                {
                    return length;
                }
            }
        }

        SemanticExpression? unique = null;
        var matches = 0;
        foreach (var operation in _source.Blocks.Values.SelectMany(item => item.Operations))
        {
            if (TryDimensionStore(operation, dimsBase, slot, out var length))
            {
                unique = length;
                matches++;
            }
        }

        return matches == 1 ? unique : null;
    }

    /// <summary>
    /// 这条 store 写的是不是 dims 数组里 <paramref name="slot"/> 那一维；是的话取出长度。
    /// 写了这一格但取不出值（如成对写的宽度对不上）也算命中，返回 null 的长度。
    /// </summary>
    private bool TryDimensionStore(
        SsaOperation candidate,
        SsaValueId dimsBase,
        long slot,
        out SemanticExpression? length)
    {
        length = null;
        if (candidate.Opcode != MachineOpcode.Store
            || !TryAttributeInt(candidate, "addressInput", out var addressInput)
            || addressInput < 0
            || addressInput >= candidate.Inputs.Length
            || !TryAttributeInt(candidate, "displacement", out var displacement))
        {
            return false;
        }

        var (storeBase, storeOffset) = PeelConstantAddress(candidate.Inputs[addressInput], displacement);
        if (storeBase != dimsBase)
        {
            return false;
        }

        var slotStride = _abi.PointerSize;
        var size = TryAttributeInt(candidate, "size", out var accessSize) ? accessSize : slotStride;
        if (slot < storeOffset || slot >= storeOffset + size)
        {
            return false;
        }

        var lane = slot - storeOffset;
        // stp x8, x9：两个标量各 slotStride 字节。
        if (addressInput >= 2 && size == slotStride * addressInput)
        {
            var laneIndex = (int)(lane / slotStride);
            length = laneIndex < addressInput ? DimensionValue(candidate.Inputs[laneIndex]) : null;
            return true;
        }

        // str x8：单个标量。若该标量是从只读段按常量地址读来的（如 3D 常量数组前两维走 ldr q0、第三维走 ldr x8, [rodata, #16]），直接按镜像读常量。
        if (addressInput == 1 && size <= slotStride)
        {
            if (TryRodataAddress(candidate.Inputs[0]) is { } scalarAddress
                && _resolvers.Constants?.IsReadOnly(scalarAddress, size) == true
                && _resolvers.Constants.TryRead(scalarAddress, size, out var scalarBytes)
                && scalarBytes.Length == size)
            {
                var dimVal = size switch
                {
                    4 => BitConverter.ToInt32(scalarBytes, 0),
                    8 => (int)BitConverter.ToInt64(scalarBytes, 0),
                    _ => (int?)null
                };
                if (dimVal is { } exactDim and >= 0)
                {
                    length = new SemanticExpression.Constant(
                        exactDim,
                        new TypeConstraint.Integer(32, Signedness.Signed, candidate.Evidence),
                        candidate.Evidence);
                    return true;
                }
            }

            length = DimensionValue(candidate.Inputs[0]);
            return true;
        }

        // str q0：16 字节整段常量，从镜像里按地址读那一维。
        if (addressInput == 1 && size == 16 && TryRodataAddress(candidate.Inputs[0]) is { } address
            && _resolvers.Constants?.TryRead(address + (ulong)lane, slotStride, out var bytes) == true
            && bytes.Length == slotStride)
        {
            var dimVal = slotStride == 4
                ? BitConverter.ToInt32(bytes, 0)
                : (int)BitConverter.ToInt64(bytes, 0);
            length = new SemanticExpression.Constant(
                dimVal,
                new TypeConstraint.Integer(32, Signedness.Signed, candidate.Evidence),
                candidate.Evidence);
        }
        // 算出来的 q0（clang 把两维 `(int)size.x + 1`、`(int)size.y + 1` 并成一条向量：fcvtzs、add、sshll 扩成 64 位、bit 选进 +Inf 哨兵）：
        // 这一维是第 lane / slotStride 个元素，按每条指令自己的逐元素语义算（jigsaw-puzzle JigsawPuzzle.SetPieces 的 neighborGrid）。
        else if (addressInput == 1 && size == 16 && lane % slotStride == 0 && SimdElement(candidate.Inputs[0], slotStride * 8, (int)(lane / slotStride), 0) is { } element)
        {
            length = element;
        }

        return true;
    }

    private SemanticExpression DimensionValue(SsaValueId id)
    {
        var value = Value(id);
        if (value is SemanticExpression.Constant { Value: { } raw } && SemanticConstants.TryInt64(value, out var length))
        {
            return new SemanticExpression.Constant(
                (int)length,
                new TypeConstraint.Integer(32, Signedness.Signed, value.Evidence),
                value.Evidence);
        }

        return value;
    }

    /// <summary>
    /// 这个 SSA 值是不是从只读段按常量地址装进来的（<c>adrp + ldr q, [x, #off]</c>）。
    /// 常量先被溅到某个栈槽、再从那里搬到 dims 数组时，顺着「整方法唯一一次写那个槽」再追一跳。
    /// </summary>
    private ulong? TryRodataAddress(SsaValueId id, int depth = 0)
    {
        if (depth > 3
            || Definition(id) is not { Opcode: MachineOpcode.Load } load
            || !TryAttributeInt(load, "addressInput", out var addressInput)
            || addressInput < 0
            || addressInput >= load.Inputs.Length)
        {
            return null;
        }

        var displacement = TryAttributeInt(load, "displacement", out var attributeDisplacement) ? attributeDisplacement : 0;
        var (baseValue, total) = PeelConstantAddress(load.Inputs[addressInput], displacement);
        if (_source.Values.TryGetValue(baseValue, out var page) && page.Constant is { } pageAddress)
        {
            return unchecked(pageAddress + (ulong)total);
        }

        if (page?.Variable is not ("sp" or "wsp"))
        {
            return null;
        }

        SsaValueId? spilled = null;
        var matches = 0;
        foreach (var operation in _source.Blocks.Values.SelectMany(item => item.Operations))
        {
            if (operation.Opcode != MachineOpcode.Store
                || !TryAttributeInt(operation, "addressInput", out var storeAddress)
                || storeAddress != 1
                || storeAddress >= operation.Inputs.Length
                || !TryAttributeInt(operation, "displacement", out var storeDisplacement))
            {
                continue;
            }

            var (storeBase, storeOffset) = PeelConstantAddress(operation.Inputs[storeAddress], storeDisplacement);
            if (storeBase == baseValue && storeOffset == total)
            {
                spilled = operation.Inputs[0];
                matches++;
            }
        }

        return matches == 1 && spilled is { } source ? TryRodataAddress(source, depth + 1) : null;
    }

    /// <summary>
    /// 分配点带着数组类型的基址表达式。<see cref="AllocatedArrayElement"/> 从分配调用的
    /// 类型槽拿到数组类型，<see cref="ArrayBase"/> 负责判断补类型安不安全——这个值的所有
    /// 使用点都得是常量偏移的元素访问，否则补上去会留下「数组 + 整数」这种写不出来的东西。
    ///
    /// 补不成时返回 null，让调用方留着 intrinsic：不认识比认错好。
    /// </summary>
    private SemanticExpression? AllocatedArrayBase(SsaValueId id, EvidenceSet evidence)
    {
        if (AllocatedArrayElement(id) is not var (arrayType, _))
        {
            return null;
        }

        var typed = ArrayBase(id, arrayType, evidence);
        return ManagedArrayType.IsSingleDimensional(typed.Type) ? typed : null;
    }

    /// <summary>
    /// 数组里一个元素占几个字节：引用是一个指针，值类型按未装箱体积，基元按位宽。
    /// 指针宽与 <see cref="ManagedArrayType.VectorOffset"/> 同属 64 位布局，要一致。
    /// </summary>
    private int? ElementStride(TypeConstraint element) =>
        element switch
        {
            TypeConstraint.ManagedReference => _abi.PointerSize,
            TypeConstraint.ManagedValue { Type: { } key } =>
                (_resolvers.Fields as IInstanceFieldLookup)?.UnboxedInstanceSize(key),
            TypeConstraint.Integer { Width: var width } when width > 0 => (width + 7) / 8,
            TypeConstraint.Float { Width: var width } when width > 0 => (width + 7) / 8,
            TypeConstraint.Enum { Underlying.Width: var width } when width > 0 =>
                (width + 7) / 8,
            _ => null
        };

    /// <summary>
    /// 这条带移位的加法算出来的地址，是否只被「按元素宽缩放」的访问消费。
    ///
    /// 判据与 <see cref="TryLowerArrayElementViaAddress"/> 逐条同规：移位量决定元素宽，
    /// 取值宽度要与它相等，常量偏移要落在元素区内且按元素宽对齐。三者自洽，那些访问
    /// 就会被认成 <c>arr[i]</c>、这条加法在输出里消失；不自洽就说明这不是下标寻址，
    /// 补类型会留下编不过的算术。
    /// </summary>
    private bool ShiftedAddFeedsElementAccess(
        SsaOperation add,
        IReadOnlyList<SsaOperation> operations)
    {
        if (ShiftAmount(add) is not { } shift)
        {
            return false;
        }

        var size = 1 << shift;
        var consumed = 0;
        foreach (var output in add.Outputs)
        {
            foreach (var operation in operations)
            {
                for (var index = 0; index < operation.Inputs.Length; index++)
                {
                    if (operation.Inputs[index] != output)
                    {
                        continue;
                    }

                    consumed++;
                    if (operation.Opcode is not (MachineOpcode.Load or MachineOpcode.Store)
                        || index != (TryAttributeInt(operation, "addressInput", out var addressInput)
                            ? addressInput
                            : 0)
                        || !TryAttributeInt(operation, "size", out var accessSize)
                        || accessSize != size
                        || !TryAttributeInt(operation, "displacement", out var displacement)
                        || displacement < ArrayLayout.VectorOffset
                        || (displacement - ArrayLayout.VectorOffset) % size != 0)
                    {
                        return false;
                    }
                }
            }
        }

        return consumed > 0;
    }

    /// <summary>
    /// 元素访问里的数组表达式。所有使用都覆盖得住时补上 <c>T[]</c>，让访问渲染成
    /// <c>arr[i]</c>；否则保持原样，宁可退回 intrinsic 也不制造类型冲突。
    /// </summary>
    private SemanticExpression ArrayBase(SsaValueId id, TypeKey arrayType, EvidenceSet evidence)
    {
        var array = Value(id);
        if (!AllUsesAreConstantElementAccess(id))
        {
            return array;
        }

        var constraint = new TypeConstraint.ManagedReference(arrayType, evidence);
        return array switch
        {
            SemanticExpression.Local local => local with { Type = constraint },
            SemanticExpression.Parameter parameter => parameter with { Type = constraint },
            _ => array
        };
    }

    private static bool IsPrimitiveElement(TypeKey element) =>
        string.Equals(element.Namespace, "System", StringComparison.Ordinal)
        && ElementPrimitives.Contains(element.Name);

    private static readonly HashSet<string> ElementPrimitives = new(StringComparer.Ordinal)
    {
        "Boolean", "Byte", "SByte", "Char", "Int16", "UInt16", "Int32", "UInt32",
        "Int64", "UInt64", "Single", "Double", "IntPtr", "UIntPtr", "Object", "String"
    };

    /// <summary>
    /// 这个 SSA 值是不是一次数组分配的结果；是的话给出元素类型。
    /// 判据是「调用的第一实参是个数组类型槽」——别的 helper 不长这样。
    /// </summary>
    /// <summary>
    /// 这条加法是「某个地址 + 常量」吗；是的话给出那个常量。带移位的下标寻址不算。
    /// </summary>
    private long? ConstantAddendOf(SsaOperation add)
    {
        if (add.Opcode is not MachineOpcode.Add
            || add.Inputs.Length != 2
            || ShiftAmount(add) is not null)
        {
            return null;
        }

        foreach (var input in add.Inputs)
        {
            if (_source.Values.TryGetValue(input, out var value)
                && value.Constant is { } bits)
            {
                return unchecked((long)bits);
            }
        }

        return null;
    }

    /// <summary>
    /// 沿「地址 + 常量」链往回走，把常量并进偏移。clang 对大偏移会先 add 一个立即数
    /// 再按小偏移访问，两步和一步等价。链长有上限，防病态输入。
    /// </summary>
    private (SsaValueId Base, long Offset) PeelConstantAddress(SsaValueId id, long offset)
    {
        var current = id;
        var total = offset;
        for (var depth = 0; depth < 4; depth++)
        {
            if (Definition(current) is not { Opcode: MachineOpcode.Add } add
                || ConstantAddendOf(add) is not { } addend)
            {
                return (current, total);
            }

            var next = add.Inputs.FirstOrDefault(
                input => !(_source.Values.TryGetValue(input, out var value)
                    && value.Constant is not null));
            if (next == current)
            {
                return (current, total);
            }

            current = next;
            total += addend;
        }

        return (current, total);
    }

    private (TypeKey Array, TypeKey Element)? AllocatedArrayElement(SsaValueId id) =>
        Definition(id) is { } definition ? AllocatedArrayType(definition) : null;

    /// <summary>
    /// 这次调用是不是数组分配，是的话数组与元素类型各是什么。判据只有一条：第一实参是
    /// 数组自己的类型槽。<c>SZArrayNew(RuntimeClass*, uint32_t)</c> 这个签名从
    /// 2020.3/metadata 27 到 6000.3/metadata 39 没改过。
    /// </summary>
    private (TypeKey Array, TypeKey Element)? AllocatedArrayType(SsaOperation call)
    {
        if (call.Opcode != MachineOpcode.Call
            || call.Inputs.Length < 2
            || Definition(call.Inputs[0]) is not { } slotOperation
            || _resolvers.MetadataUsages?.ResolveUsage(_source, slotOperation) is not
                { Value.Type: { } arrayType }
            || ManagedArrayType.RankOf(arrayType.Name) != 1)
        {
            return null;
        }

        var suffix = ManagedArrayType.RankSuffix(1);
        return (arrayType, arrayType with { Name = arrayType.Name[..^suffix.Length] });
    }

    /// <summary>第一实参是 rank ≥ 2 的数组类型槽：<c>GenArrayNew</c>。</summary>
    private (TypeKey Array, TypeKey Element, int Rank)? RectangularArrayType(SsaOperation call)
    {
        if (call.Opcode != MachineOpcode.Call
            || call.Inputs.Length < 2
            || Definition(call.Inputs[0]) is not { } slotOperation
            || _resolvers.MetadataUsages?.ResolveUsage(_source, slotOperation) is not
                { Value.Type: { } arrayType })
        {
            return null;
        }

        var rank = ManagedArrayType.RankOf(arrayType.Name);
        if (rank < 2)
        {
            return null;
        }

        var suffix = ManagedArrayType.RankSuffix(rank);
        if (!arrayType.Name.EndsWith(suffix, StringComparison.Ordinal))
        {
            return null;
        }

        return (arrayType, arrayType with { Name = arrayType.Name[..^suffix.Length] }, rank);
    }

    /// <summary>
    /// 定义某个 SSA 值的操作。数组下标寻址常被拆成"算地址"与"取值"两条指令，认第二条时
    /// 必须回头看第一条带的移位量——那是判定元素宽的唯一依据。
    /// </summary>
    private SsaOperation? Definition(SsaValueId id)
    {
        if (_definitions is null)
        {
            _definitions = [];
            foreach (var operation in _source.Blocks.Values
                .SelectMany(block => block.Operations))
            {
                foreach (var output in operation.Outputs)
                {
                    _definitions.TryAdd(output, operation);
                }
            }
        }

        return _definitions.GetValueOrDefault(id);
    }

    private SemanticExpression? Receiver(SsaOperation operation)
    {
        var index = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        return index >= 0 && index < operation.Inputs.Length
            ? Value(operation.Inputs[index])
            : null;
    }

    /// <summary>
    /// <c>[base, xi, lsl #k]</c> 里的 k。反汇编文本是这条信息唯一的落点——机器层刻意把带
    /// 移位的寻址留成未建模，正好用它来判定"这是按元素宽缩放的下标寻址"。
    /// </summary>
    private static int? ShiftAmount(SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { } text)
        {
            return null;
        }

        var marker = text.IndexOf(", lsl #", StringComparison.OrdinalIgnoreCase);
        var length = ", lsl #".Length;
        if (marker < 0)
        {
            // ADD/LDR 的扩展寄存器形式：offset = Extend(Wm) << k（ARM ARM extended register）。
            // il2cpp 的 int 下标几乎都是 `add x, arr, w, sxtw #k`；不带 #k 时比例为 1。
            foreach (var extend in new[] { ", sxtw", ", uxtw" })
            {
                var at = text.IndexOf(extend, StringComparison.OrdinalIgnoreCase);
                if (at < 0)
                {
                    continue;
                }

                var rest = text[(at + extend.Length)..];
                if (!rest.StartsWith(" #", StringComparison.Ordinal))
                {
                    return rest.Length == 0 || !char.IsAsciiDigit(rest.TrimStart()[0]) ? 0 : null;
                }

                marker = at;
                length = extend.Length + 2;
                break;
            }

            if (marker < 0)
            {
                return null;
            }
        }

        var digits = text[(marker + length)..];
        var end = 0;
        while (end < digits.Length && char.IsAsciiDigit(digits[end]))
        {
            end++;
        }

        return end > 0
            && int.TryParse(
                digits[..end],
                NumberStyles.None,
                CultureInfo.InvariantCulture,
                out var shift)
            && shift is >= 0 and <= 4
                ? shift
                : null;
    }

    private static bool TryAttributeInt(
        SsaOperation operation,
        string name,
        out int value)
    {
        value = 0;
        return operation.Attributes?.TryGetValue(name, out var text) == true
            && int.TryParse(
                text,
                NumberStyles.AllowLeadingSign,
                CultureInfo.InvariantCulture,
                out value);
    }
}
