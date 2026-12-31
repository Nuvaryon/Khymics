using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>运行时结构的种类（libil2cpp 的不变量：<c>Il2CppClass</c> / <c>MethodInfo</c> / RGCTX / 静态存储块 / 镜像里的槽）。</summary>
public enum RuntimeKind
{
    /// <summary>镜像里的一个地址（GOT 重定位填出的目标：usage 槽的地址、il2cpp_defaults 的地址……）。</summary>
    ImagePointer,

    /// <summary><c>Il2CppClass*</c>。</summary>
    Klass,

    /// <summary>
    /// 一个对象的 <c>klass</c>（对象头第一格读出来的 <c>Il2CppClass*</c>）：这个对象运行期的类，不是哪一颗静态常量；
    /// 所指是引用的静态类型。虚表、接口位移表都从它往里算。
    /// </summary>
    ObjectKlass,

    /// <summary><c>Il2CppType*</c>（typeof 的句柄）。</summary>
    TypeHandle,

    /// <summary><c>MethodInfo*</c>。</summary>
    Method,

    /// <summary>
    /// 对象的类的虚表某一槽里的 <c>MethodInfo*</c>（<c>klass-&gt;vtable[slot].method</c>）：运行期才定的那个覆写。
    /// 所指是静态类型在这一槽上声明的方法——签名（调用约定）按它，<c>klass</c> / <c>rgctx_data</c> 是覆写方的，静态说不出。
    /// </summary>
    VirtualMethod,

    /// <summary><c>klass-&gt;static_fields</c>：这个类的静态存储块的地址；块内位移上是静态字段。</summary>
    StaticStorage,

    /// <summary><c>klass-&gt;rgctx_data</c>。</summary>
    ClassRgctx,

    /// <summary><c>method-&gt;rgctx_data</c>。</summary>
    MethodRgctx,

    /// <summary><c>FieldInfo*</c>。</summary>
    Field,

    /// <summary>
    /// <c>klass-&gt;fields</c>：这个类的 <c>FieldInfo</c> 表的地址；表内位移 <c>i * sizeof(FieldInfo)</c> 是第 i 个字段的 <c>FieldInfo</c>
    /// （完全共享的代码不知道字段位移，拿它去问运行时）。
    /// </summary>
    FieldTable,

    /// <summary>
    /// 指向一颗值类型的值的指针（不是装箱对象，没有对象头）：ref / out / in 形参、按地址传的大结构体形参（AAPCS64 B.4，大于 16 字节的非 HFA）、
    /// 值类型实例方法的 this。指针 + 位移落在那颗值的字段上。
    /// </summary>
    ValuePointer,

    /// <summary>
    /// 对象的类的接口位移表（<c>klass-&gt;interfaceOffsets</c>，一列 <c>Il2CppRuntimeInterfaceOffsetPair { interfaceType, offset }</c>）里的一个位置：
    /// 表头加若干整对。<see cref="RootType.Anchor"/> 是那个 klass 的根，<see cref="RootType.Address"/> 是落在一对里的位移。
    /// </summary>
    InterfaceOffsets,

    /// <summary>
    /// 接口位移表里一对的 <c>offset</c>：<see cref="RootType.Subject"/> 这个接口的方法在 <see cref="RootType.Anchor"/> 那个类的虚表里从第几槽起。
    /// </summary>
    InterfaceOffset,

    /// <summary>
    /// <c>const VirtualInvokeData*</c>：虚表里的一格（<c>{ methodPtr, method }</c>），<see cref="RootType.Method"/> 是这一格声明的方法。
    /// </summary>
    InvokeData
}

/// <summary>
/// 根的定性结果：托管值（<see cref="Type"/>），或运行时结构（<see cref="Runtime"/> 与它说的类型 / 方法 / 地址），或者为什么说不清（第一处缺的事实）。
/// </summary>
public readonly record struct RootType(
    TypeConstraint? Type,
    string? Reason,
    RuntimeKind? Runtime = null,
    TypeKey? Subject = null,
    MethodKey? Method = null,
    ulong Address = 0,
    OriginRoot? Anchor = null)
{
    public static RootType Of(TypeConstraint type) => new(type, null);

    public static RootType Unknown(string reason) => new(null, reason);

    public static RootType OfRuntime(RuntimeKind kind, TypeKey? subject = null, MethodKey? method = null, ulong address = 0, OriginRoot? anchor = null) =>
        new(null, null, kind, subject, method, address, anchor);

    public bool IsKnown => Type is not null || Runtime is not null;

    /// <summary>托管对象的引用（按布局可以往里解字段）。</summary>
    public TypeKey? Object => Type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key } ? key : null;

    /// <summary>两路是不是同一个定性（汇合处用）：托管类型按结构比，运行时结构按种类与所指比。</summary>
    public bool SameAs(RootType other) =>
        Type is not null && other.Type is not null
            ? TypeConstraintShape.Same(Type, other.Type)
            : Runtime is not null
              && Runtime == other.Runtime
              && Equals(Subject, other.Subject)
              && Equals(Method, other.Method)
              && Address == other.Address
              && Equals(Anchor, other.Anchor);

    public override string ToString() =>
        Type is not null ? Type.ToString()!
        : Runtime is { } kind ? $"runtime:{kind}" + (Subject is { } subject ? $":{subject.Name}" : Method is { } method ? $":{method.Name}" : string.Empty)
        : Reason ?? "?";
}

/// <summary>一个访存点访问的是什么：实例字段、静态字段、运行时结构的一格，或者说不清的原因。</summary>
public readonly record struct SiteTarget(FieldKey? Field, bool IsStatic, long Inner, RootType? Runtime, string? Reason)
{
    public override string ToString() =>
        Field is { } field ? (IsStatic ? "resolves:static:" : "resolves:") + $"{field.DeclaringType.Name}.{field.Name}" + (Inner != 0 ? $"+{Inner}" : string.Empty)
        : Runtime is { } runtime ? "runtime-cell:" + runtime
        : "unresolved:" + Reason;
}

/// <summary>
/// 值来源求解的第二层（docs/ORIGIN_ENGINE.md ②）的起步：根是什么。每条规则只看根自己的种类与平台事实——
/// 入口寄存器按方法签名（ABI），读出来的值按「地址的根是什么对象 + metadata 布局」，汇合取各路之并。
/// 说不清就给出第一处缺的事实（原因码），不猜。调用结果、镜像地址、帧格、数组元素还没接（M1 后半 / M3 / M4），目前如实报原因。
/// </summary>
public sealed partial class OriginTypes(
    OriginFacts facts,
    SemanticMethodModel model,
    IInstanceFieldLookup lookup,
    ICallTargetResolver? calls = null,
    IMetadataUsageResolver? usages = null,
    IRuntimeStructureFacts? runtime = null,
    IAbiLayoutClassifier? abi = null,
    IEntryRegisterUse? entryUses = null,
    Func<SsaOperation, HelperIdentity?>? helperOf = null,
    Func<SsaOperation, string?>? importOf = null,
    Func<TypeKey, int?>? storageSizeOf = null,
    Func<TypeKey, int, MethodKey?>? virtualMethodAt = null,
    IEntryStackArgumentUse? entryStack = null,
    Func<TypeKey, int, MethodKey?>? interfaceMethodAt = null,
    Func<TypeKey, bool?>? referenceShapeOf = null)
{
    /// <summary>当前在用的定性表：平时是最终的那张；建基础帧期间换成临时的（那时的定性不带「从帧格读回」这条事实，不能留下）。</summary>
    private OriginTypeWorklist _types = new();
    private readonly TypeKey _context = facts.Method.Method.DeclaringType;
    private readonly TargetAbiDescriptor _abiDesc = facts.Abi;
    private readonly TargetAbiSpec _abiSpec = facts.AbiSpec;
    private int PointerSize => (int)(runtime?.RuntimeLayout?.PointerSize ?? _abiDesc.PointerSize);
    private int PointerBits => _abiDesc.PointerBits;

    private static bool IsPowerOfTwo(int value) => value > 0 && (value & (value - 1)) == 0;

    private bool IsDedicatedIndirectReturnSlot(string slot) =>
        _abiDesc.DedicatedIndirectReturnRegister is { } indReg
        && string.Equals(slot, indReg, StringComparison.OrdinalIgnoreCase);

    private int? IntArgSlotIndex(string slot)
    {
        var canonical = _abiDesc.CanonicalArgumentRegister(slot) ?? slot;
        for (var i = 0; i < _abiSpec.IntArgumentRegisters.Count; i++)
        {
            if (string.Equals(_abiSpec.IntArgumentRegisters[i], canonical, StringComparison.OrdinalIgnoreCase))
            {
                return i;
            }
        }

        return null;
    }

    private static int FindRegisterSlot(string[] slots, TargetAbiDescriptor abiDesc, string targetRegister)
    {
        for (var i = 0; i < slots.Length; i++)
        {
            if (string.Equals(slots[i], targetRegister, StringComparison.OrdinalIgnoreCase)
                || string.Equals(abiDesc.CanonicalArgumentRegister(slots[i]), targetRegister, StringComparison.OrdinalIgnoreCase))
            {
                return i;
            }
        }

        return -1;
    }

    /// <summary>
    /// 线性形里「从帧格整格读回的值」换成存进去的那颗值（<see cref="FrameContents.Resolve"/>：到达定义给的等式）。
    /// 溢出到帧上再读回的 klass / MethodInfo / RGCTX 指针 / 对象引用由此和存之前是同一个根，定性照常往下走——
    /// 大方法里寄存器不够，这些指针常在序言里存一次、用的时候读回。按需建基础帧；建帧期间用当时那一份（见 <see cref="BuildFrame"/>）。
    /// </summary>
    public LinearForm Through(LinearForm form)
    {
        if (form.Width != PointerBits || form.Terms.All(term => term.Key.Kind != OriginRootKind.Memory))
        {
            return form;
        }

        var contents = _building ? _resolver : Frame;
        return contents is null ? form : contents.Resolve(form);
    }

    public RootType TypeOf(OriginRoot root) => _types.Resolve(root, this);

    /// <summary>一个访存点落在哪个实例字段上（兼容旧的调用方）；别的情形给原因。</summary>
    public (FieldKey? Field, string? Reason) FieldAt(MemorySite site)
    {
        var target = Resolve(site);
        return target.Field is { } field && !target.IsStatic && target.Inner == 0
            ? (field, null)
            : (null, target.Reason ?? target.ToString());
    }

    /// <summary>
    /// 一个访存点访问的是什么。地址是「根 + 常数」时看根的定性：对象 → 实例字段；静态存储块 → 静态字段（位移落在值类型字段内部时给出字段与内部位移）；
    /// klass / MethodInfo / RGCTX / 镜像槽 → 运行时结构的一格。别的地址类别（帧、运行期栈区、元素）还没接，如实报原因。
    /// </summary>
    public SiteTarget Resolve(MemorySite site)
    {
        var address = facts.Classify(Through(site.Address));
        switch (address.Kind)
        {
            case AddressKind.Rooted:
                break;
            case AddressKind.Image:
                return ImageCell(unchecked((ulong)address.Offset)) is { IsKnown: true } cell
                    ? new SiteTarget(null, false, 0, cell, null)
                    : new SiteTarget(null, false, 0, null, "image");
            case AddressKind.Frame:
                return new SiteTarget(null, false, 0, null, "frame");
            case AddressKind.StackRegion:
                return new SiteTarget(null, false, 0, null, "stack-region");
            case AddressKind.Indexed:
                return new SiteTarget(null, false, 0, null, "indexed");
            default:
                return new SiteTarget(null, false, 0, null, "address:" + (address.Reason ?? "unknown"));
        }

        var owner = TypeOf(address.Base);
        if (owner.Runtime == RuntimeKind.StaticStorage && owner.Subject is { } holder)
        {
            return StaticFieldContaining(holder, address.Offset) is var (field, inner)
                ? new SiteTarget(field, true, inner, null, null)
                : new SiteTarget(null, false, 0, null, "static-field-missing");
        }

        if (owner is { Runtime: RuntimeKind.ValuePointer, Subject: { } pointed })
        {
            return lookup.FindInstanceField(pointed, address.Offset, _context) is { } inValue
                ? new SiteTarget(inValue.Key, false, 0, null, null)
                : new SiteTarget(null, false, 0, null, "value-field-missing");
        }

        if (owner.Runtime is not null)
        {
            return RuntimeMember(owner, address.Offset, address.Base) is { IsKnown: true } member
                ? new SiteTarget(null, false, 0, member, null)
                : new SiteTarget(null, false, 0, null, $"runtime-member:{owner.Runtime}+{address.Offset}");
        }

        if (owner.Object is not { } type)
        {
            return new SiteTarget(null, false, 0, null, owner.Reason ?? "base-not-object:" + address.Base.Kind);
        }

        return lookup.FindInstanceField(type, address.Offset, _context) is { } instance
            ? new SiteTarget(instance.Key, false, 0, null, null)
            : new SiteTarget(null, false, 0, null, "field-missing");
    }

    /// <summary>静态存储块里位移 <paramref name="offset"/> 落在哪个静态字段上：正好是字段起点，或落在一个值类型字段的内部（给出内部位移）。</summary>
    private (FieldKey Field, long Inner)? StaticFieldContaining(TypeKey holder, long offset) =>
        StaticFieldCovering(holder, offset) is var (binding, inner) ? (binding.Key, inner) : null;

    /// <summary>同上，连字段的类型一起给（地址求值把「静态存储块 + 位移」换成「那个字段的存储 + 字段内位移」时用）。</summary>
    public (InstanceFieldBinding Field, long Inner)? StaticFieldCovering(TypeKey holder, long offset)
    {
        if (runtime is null || offset < 0)
        {
            return null;
        }

        if (runtime.StaticFieldAt(holder, offset, _context) is { } exact)
        {
            return (exact, 0);
        }

        // 往前找起点：值类型的静态字段占 [起点, 起点 + 体积)。
        for (var start = offset - 1; start >= 0 && offset - start < 4096; start--)
        {
            if (runtime.StaticFieldAt(holder, start, _context) is not { } before)
            {
                continue;
            }

            return before.Type is TypeConstraint.ManagedValue { Type: var valueType }
                && lookup.UnboxedInstanceSize(valueType, _context) is { } size
                && offset - start < size
                    ? (before, offset - start)
                    : null;
        }

        return null;
    }

    /// <summary>按值的形参交的是不是地址：超过直传上限（或要求 2 的幂而尺寸不合）的非 HFA 复合类型由调用方拷贝一份、把拷贝的地址放进寄存器。</summary>
    private bool PassedByAddress(TypeConstraint.ManagedValue type)
    {
        var limit = _abiSpec.MaxDirectAggregateReturnBytes;
        var classified = (abi ?? lookup as IAbiLayoutClassifier)?.Classify(type);
        if (classified is { Kind: Disassembly.Aapcs64TypeKind.Aggregate, IsHomogeneousFloatingAggregate: false }
            && (classified.Size > limit || (_abiSpec.RequirePowerOfTwoAggregateReturn && !IsPowerOfTwo(classified.Size))))
        {
            return true;
        }

        // 分类器对放不进寄存器的复合类型直接答「一枚指针」（不再带复合类型的大小）：按 metadata 的实例大小判，HFA（走浮点寄存器）除外。
        return classified is { IsHomogeneousFloatingAggregate: false }
            && !FactDbSemanticAdapters.IsPrimitiveValueType(type.Type)
            && lookup.IsValueType(type.Type, _context) is true
            && lookup.UnboxedInstanceSize(type.Type, _context) is { } unboxedSize
            && (unboxedSize > limit || (_abiSpec.RequirePowerOfTwoAggregateReturn && !IsPowerOfTwo(unboxedSize)));
    }

    private IReadOnlyList<(int Index, long Offset, int Size, bool Indirect)>? _stackHomes;
    private IReadOnlyList<(long BaseOffset, int Size, TypeKey Type)>? _frameStructs;
    private bool _collectingFrameStructs;

    /// <summary>
    /// 扫描方法内全部已解析直接调用的栈帧地址参数（<c>x8</c> sret 结构体返回值、值类型实例方法的 <c>this</c>、
    /// <c>ref/out/in</c> 值类型形参、按地址传递的 &gt;16B 值类型形参），收集每个栈上驻留值类型的字节区间。
    /// 若同一栈区被两种不同类型（栈着色）复用，则标记冲突并剔除，保证零误定型。
    /// </summary>
    private RootType? FrameStructFieldAt(long offset, int width)
    {
        if (width <= 0)
        {
            return null;
        }

        if (_frameStructs is null)
        {
            if (_collectingFrameStructs)
            {
                return null;
            }

            _frameStructs = CollectFrameStructs();
        }
        foreach (var (baseOffset, size, structType) in _frameStructs)
        {
            if (offset < baseOffset || offset + width > baseOffset + size)
            {
                continue;
            }

            if (ResolveUnboxedFieldAt(structType, offset - baseOffset, width) is { } resolved)
            {
                return RootType.Of(resolved);
            }
        }

        return null;
    }

    private bool IsWholeStructReferenceCompatible(TypeKey structType, int size)
    {
        if (size != PointerSize)
        {
            return false;
        }

        var current = structType;
        for (var depth = 0; depth <= 4; depth++)
        {
            if (lookup.FindInstanceField(current, 0, _context) is not { } field)
            {
                return false;
            }

            if (field.Type is TypeConstraint.ManagedValue { Type: var nested })
            {
                current = nested;
                continue;
            }

            return field.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer;
        }

        return false;
    }

    private bool IsWholeStructFloatCompatible(TypeKey structType, int size, int floatBitWidth = 0)
    {
        if (floatBitWidth > 0 && floatBitWidth != size * 8)
        {
            return false;
        }

        var current = structType;
        for (var depth = 0; depth <= 4; depth++)
        {
            if (lookup.FindInstanceField(current, 0, _context) is not { } field)
            {
                return false;
            }

            if (field.Type is TypeConstraint.ManagedValue { Type: var nested })
            {
                current = nested;
                continue;
            }

            return field.Type is TypeConstraint.Float && FieldMatchesLoadWidth(field.Type, size);
        }

        return false;
    }

    private bool IsFieldReferenceCompatible(TypeConstraint? field, int width) =>
        field is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer
        || (field is TypeConstraint.ManagedValue { Type: var nested }
            && IsWholeStructReferenceCompatible(nested, width));

    private bool IsFieldFloatCompatible(TypeConstraint? field, int width, int floatBitWidth = 0) =>
        (field is TypeConstraint.Float fieldFloat
            && FieldMatchesLoadWidth(fieldFloat, width)
            && (floatBitWidth <= 0 || fieldFloat.Width <= 0 || fieldFloat.Width == floatBitWidth))
        || (field is TypeConstraint.ManagedValue { Type: var nested }
            && IsWholeStructFloatCompatible(nested, width, floatBitWidth));

    private const int MaxConflictWalkNodes = 128;

    private bool HasConflictingArm(
        OriginRoot root,
        Func<RootType, bool> rootConflicts,
        Func<SsaValueId, LinearForm, bool> armValueConflicts,
        HashSet<OriginRoot> visited,
        FrameContents? usableFrame = null)
    {
        if (visited.Count > MaxConflictWalkNodes)
        {
            return false;
        }

        var sType = TypeOf(root);
        if (rootConflicts(sType))
        {
            return true;
        }

        if (armValueConflicts(root.Value, LinearForm.Root(root, PointerBits)))
        {
            return true;
        }

        if (root.Kind == OriginRootKind.Memory)
        {
            var unwrapped = Through(LinearForm.Root(root, PointerBits));
            if (unwrapped.IsConstant && armValueConflicts(root.Value, unwrapped))
            {
                return true;
            }

            if (unwrapped.TrySingleRoot(out var storedRoot, out var storedMoved)
                && storedMoved == 0
                && storedRoot != root
                && visited.Add(storedRoot)
                && HasConflictingArm(storedRoot, rootConflicts, armValueConflicts, visited, usableFrame))
            {
                return true;
            }

            if (usableFrame is { IsUsable: true }
                && facts.LoadOf(root.Value) is { } loadSite
                && loadSite.Values.IndexOf(root.Value) is >= 0 and var laneIdx)
            {
                long laneStart;
                long laneEnd;
                if (usableFrame.AccessOf(loadSite.Operation) is { } accessLanes && laneIdx < accessLanes.Count)
                {
                    (laneStart, laneEnd) = accessLanes[laneIdx];
                }
                else if (facts.Classify(loadSite.Address) is { Kind: AddressKind.Frame, Offset: var frameOffset }
                    && loadSite.Size > 0
                    && loadSite.Values.Length > 0
                    && loadSite.Size % loadSite.Values.Length == 0)
                {
                    var laneWidth = loadSite.Size / loadSite.Values.Length;
                    laneStart = frameOffset + (long)laneIdx * laneWidth;
                    laneEnd = laneStart + laneWidth;
                }
                else
                {
                    return false;
                }

                foreach (var def in usableFrame.ReachingAt(loadSite.Operation, laneStart, laneEnd))
                {
                    if (def is { Kind: FrameDefinitionKind.Store, Value: { } defVal } && CheckArmValue(defVal))
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        if (root.Kind is not (OriginRootKind.Phi or OriginRootKind.Select or OriginRootKind.Computed)
            || facts.DefinitionOf(root.Value) is not var (op, _))
        {
            return false;
        }

        if (op.Opcode == MachineOpcode.Phi)
        {
            foreach (var input in op.PhiInputs)
            {
                if (CheckArmValue(input.Value))
                {
                    return true;
                }
            }
        }
        else if (op.Opcode == MachineOpcode.Select && op.Inputs.Length >= 2)
        {
            for (var i = 1; i < op.Inputs.Length; i++)
            {
                if (CheckArmValue(op.Inputs[i]))
                {
                    return true;
                }
            }
        }
        else if (root.Kind == OriginRootKind.Computed
            && op.Opcode == MachineOpcode.And
            && op.Inputs.Length == 2
            && !RegisterOperandModifier.Has(op, facts.Method.Abi))
        {
            var leftForm = Through(facts.FormOf(op.Inputs[0]));
            var rightForm = Through(facts.FormOf(op.Inputs[1]));
            var invert = op.Attributes?.GetValueOrDefault("invert-rhs") == "true";
            if (leftForm.IsConstant ^ rightForm.IsConstant)
            {
                var constForm = rightForm.IsConstant ? rightForm : leftForm;
                var nonConstForm = rightForm.IsConstant ? leftForm : rightForm;
                var nonConstInput = rightForm.IsConstant ? op.Inputs[0] : op.Inputs[1];
                if ((!invert || rightForm.IsConstant)
                    && nonConstForm.Width == PointerBits)
                {
                    var effectiveMask = invert ? ~constForm.Constant : constForm.Constant;
                    var clearBits = PointerBits == 64 ? ~effectiveMask : (~effectiveMask) & ((1L << PointerBits) - 1);
                    if (clearBits > 0
                        && (clearBits & (clearBits + 1)) == 0
                        && clearBits < PointerSize)
                    {
                        if (armValueConflicts(nonConstInput, nonConstForm))
                        {
                            return true;
                        }

                        if (nonConstForm.TrySingleRoot(out var inner, out var offset)
                            && offset == 0
                            && visited.Add(inner)
                            && HasConflictingArm(inner, rootConflicts, armValueConflicts, visited, usableFrame))
                        {
                            return true;
                        }
                    }
                }
            }
            else if (leftForm.IsConstant && rightForm.IsConstant)
            {
                var maskedConst = leftForm.Constant & (invert ? ~rightForm.Constant : rightForm.Constant);
                if (maskedConst != 0
                    && armValueConflicts(op.Inputs[0], LinearForm.Const(maskedConst, PointerBits)))
                {
                    return true;
                }
            }
        }

        return false;

        bool CheckArmValue(SsaValueId armValue)
        {
            var rawForm = facts.FormOf(armValue);
            if (rawForm.IsConstant && rawForm.Constant == 0)
            {
                return false;
            }

            var armForm = Through(rawForm);
            if (armForm.IsConstant && armForm.Constant == 0)
            {
                return false;
            }

            if (armValueConflicts(armValue, armForm))
            {
                return true;
            }

            if (armForm.TrySingleRoot(out var armRoot, out var armMoved)
                && armMoved == 0
                && visited.Add(armRoot)
                && HasConflictingArm(armRoot, rootConflicts, armValueConflicts, visited, usableFrame))
            {
                return true;
            }

            return false;
        }
    }

    private TypeConstraint? ResolveUnboxedFieldAt(TypeKey structType, long innerOffset, int width, int depth = 0)
    {
        if (depth > 4 || innerOffset < 0)
        {
            return null;
        }

        if (lookup.FindInstanceField(structType, innerOffset, _context) is { } exact)
        {
            if (exact.Type is TypeConstraint.ManagedValue { Type: var nested }
                && lookup.UnboxedInstanceSize(nested, _context) is { } nestedSize
                && nestedSize > width
                && ResolveUnboxedFieldAt(nested, 0, width, depth + 1) is { } inner)
            {
                return inner;
            }

            return FieldMatchesLoadWidth(exact.Type, width) ? exact.Type : null;
        }

        if (lookup.CompleteUnboxedInstanceFields(structType, _context) is not { } fields)
        {
            return null;
        }

        foreach (var (fieldOff, field) in fields)
        {
            if (field.Type is TypeConstraint.ManagedValue { Type: var nested }
                && innerOffset >= fieldOff
                && lookup.UnboxedInstanceSize(nested, _context) is { } nestedSize
                && innerOffset + width <= fieldOff + nestedSize)
            {
                return ResolveUnboxedFieldAt(nested, innerOffset - fieldOff, width, depth + 1);
            }
        }

        return null;
    }

    private bool FieldMatchesLoadWidth(TypeConstraint fieldType, int loadWidth)
    {
        var pointerSize = PointerSize;
        return fieldType switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => loadWidth == pointerSize,
            TypeConstraint.Float { Width: > 0 and var w } => loadWidth == w / 8,
            TypeConstraint.Integer { Width: > 0 and var w } => loadWidth == Math.Max(1, (w + 7) / 8),
            TypeConstraint.Enum { Underlying.Width: > 0 and var w } => loadWidth == Math.Max(1, (w + 7) / 8),
            TypeConstraint.Enum => loadWidth == 4,
            TypeConstraint.ManagedValue { Type: var v } => lookup.UnboxedInstanceSize(v, _context) is { } sz && sz == loadWidth,
            _ => false
        };
    }

    private IReadOnlyList<(long BaseOffset, int Size, TypeKey Type)> CollectFrameStructs()
    {
        if (calls is null)
        {
            return [];
        }

        var raw = new List<(long BaseOffset, int Size, TypeKey Type)>();
        foreach (var operation in facts.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode is not (MachineOpcode.Call or MachineOpcode.TailCall)
                || CallSlots.Registers(operation) is not { } slots
                || calls.ResolveCall(facts.Method, operation) is not { CanRewrite: true, Value: var target })
            {
                continue;
            }

            var count = Math.Min(operation.Inputs.Length, slots.Length);
            for (var input = 0; input < count; input++)
            {
                var addr = facts.Classify(facts.FormOf(operation.Inputs[input]));
                if (addr.Kind != AddressKind.Frame)
                {
                    continue;
                }

                TypeKey? structType = null;
                int size = 0;
                if (IsDedicatedIndirectReturnSlot(slots[input])
                    && target.ReturnType is TypeConstraint.ManagedValue { Type: var retType } retVal
                    && IndirectReturnSize(retVal) is { } retSize and > 0)
                {
                    structType = retType;
                    size = retSize;
                }
                else if (target.ReceiverInputIndex == input
                    && target.Method is { DeclaringType: var decl }
                    && lookup.IsValueType(decl, _context) is true
                    && lookup.UnboxedInstanceSize(decl, _context) is { } declSize and > 0)
                {
                    structType = decl;
                    size = declSize;
                }
                else if (!target.ArgumentInputIndices.IsDefaultOrEmpty && !target.ParameterTypes.IsDefaultOrEmpty)
                {
                    for (var i = 0; i < target.ArgumentInputIndices.Length && i < target.ParameterTypes.Length; i++)
                    {
                        if (target.ArgumentInputIndices[i] != input)
                        {
                            continue;
                        }

                        if (target.ParameterTypes[i] is TypeConstraint.ManagedByRef { Type: { } byRefType }
                            && lookup.IsValueType(byRefType, _context) is true
                            && lookup.UnboxedInstanceSize(byRefType, _context) is { } byRefSize and > 0)
                        {
                            structType = byRefType;
                            size = byRefSize;
                        }
                        else if (target.ParameterTypes[i] is TypeConstraint.ManagedValue { Type: var valType } valParam
                            && PassedByAddress(valParam)
                            && lookup.UnboxedInstanceSize(valType, _context) is { } valSize and > 0)
                        {
                            structType = valType;
                            size = valSize;
                        }

                        break;
                    }
                }

                if (structType is { } found && size > 0)
                {
                    raw.Add((addr.Offset, size, found));
                }
            }
        }

        if (raw.Count == 0)
        {
            return [];
        }

        // 去重并剔除被不同值类型重叠复用的冲突区间（栈着色保护）。
        var unique = new List<(long BaseOffset, int Size, TypeKey Type)>();
        foreach (var item in raw)
        {
            if (!unique.Any(u => u.BaseOffset == item.BaseOffset && u.Size == item.Size && AccessPathFacts.SameType(u.Type, item.Type)))
            {
                unique.Add(item);
            }
        }

        // 收集所有落在帧上的直接/间接标量 Store 车道，过滤掉被重叠标量写复用（stack coloring）的候选结构体区间。
        var storeLanes = new List<(long Start, long End, SsaValueId? Value)>();
        var usableFrame = !_building && Frame is { IsUsable: true } builtFrame ? builtFrame : null;
        foreach (var site in facts.Sites)
        {
            if (!site.IsStore)
            {
                continue;
            }

            if (facts.Classify(site.Address) is { Kind: AddressKind.Frame, Offset: var frameOff })
            {
                if (site.Size <= 0 || site.Values.Length == 0 || site.Size % site.Values.Length != 0)
                {
                    storeLanes.Add((frameOff, long.MaxValue, null));
                    continue;
                }

                var laneBytes = site.Size / site.Values.Length;
                for (var l = 0; l < site.Values.Length; l++)
                {
                    var s = frameOff + (long)l * laneBytes;
                    storeLanes.Add((s, s + laneBytes, site.Values[l]));
                }
            }
            else if (usableFrame?.AccessOf(site.Operation) is { } indirectLanes)
            {
                for (var l = 0; l < indirectLanes.Count; l++)
                {
                    var val = l < site.Values.Length ? site.Values[l] : (SsaValueId?)null;
                    storeLanes.Add((indirectLanes[l].Start, indirectLanes[l].End, val));
                }
            }
        }

        // 第 1 步：只做不依赖 TypeOf 的区间/宽度/浮点域/常数检查，同时收集后续需借临时 _frameStructs 核对的 TypeOf 检查项。
        var safe = new List<((long BaseOffset, int Size, TypeKey Type) Item, List<(bool IsWhole, TypeConstraint? Field, OriginRoot Root, int Width)> Checks)>();
        foreach (var item in unique)
        {
            var end = item.BaseOffset + item.Size;
            var conflicts = unique.Any(other =>
                other.BaseOffset < end
                && item.BaseOffset < other.BaseOffset + other.Size
                && !(other.BaseOffset == item.BaseOffset && other.Size == item.Size && AccessPathFacts.SameType(other.Type, item.Type)));

            List<(bool IsWhole, TypeConstraint? Field, OriginRoot Root, int Width)>? checks = null;
            if (!conflicts)
            {
                foreach (var (sStart, sEnd, sVal) in storeLanes)
                {
                    if (sStart >= end || item.BaseOffset >= sEnd)
                    {
                        continue;
                    }

                    if (sStart < item.BaseOffset || sEnd > end || sVal is null)
                    {
                        conflicts = true;
                        break;
                    }

                    var storeWidth = (int)(sEnd - sStart);
                    var valForm = facts.FormOf(sVal.Value);
                    var throughForm = Through(valForm);
                    var isZeroConst = throughForm is { IsConstant: true, Constant: 0 };
                    if (sStart == item.BaseOffset && sEnd == end)
                    {
                        if (!isZeroConst)
                        {
                            var field0 = ResolveUnboxedFieldAt(item.Type, 0, storeWidth);
                            if (facts.Method.Values.TryGetValue(sVal.Value, out var sv)
                                && sv.Shape.Domain is MachineValueDomain.Float
                                && !IsWholeStructFloatCompatible(item.Type, item.Size, sv.ViewWidth))
                            {
                                conflicts = true;
                                break;
                            }

                            if (throughForm.IsConstant
                                && (field0 is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef
                                    || IsWholeStructReferenceCompatible(item.Type, item.Size)))
                            {
                                conflicts = true;
                                break;
                            }

                            if (throughForm.TrySingleRoot(out var sRoot, out var sMoved) && sMoved == 0)
                            {
                                (checks ??= []).Add((true, field0, sRoot, storeWidth));
                            }
                        }

                        continue;
                    }

                    var fieldType = ResolveUnboxedFieldAt(item.Type, sStart - item.BaseOffset, storeWidth);
                    if (fieldType is null)
                    {
                        if (!isZeroConst)
                        {
                            conflicts = true;
                            break;
                        }

                        continue;
                    }

                    if (!isZeroConst)
                    {
                        if (facts.Method.Values.TryGetValue(sVal.Value, out var sv)
                            && sv.Shape.Domain is MachineValueDomain.Float
                            && !IsFieldFloatCompatible(fieldType, storeWidth, sv.ViewWidth))
                        {
                            conflicts = true;
                            break;
                        }

                        if (throughForm.IsConstant
                            && (fieldType is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef
                                || (fieldType is TypeConstraint.ManagedValue { Type: var nestedRef }
                                    && IsWholeStructReferenceCompatible(nestedRef, storeWidth))))
                        {
                            conflicts = true;
                            break;
                        }

                        if (throughForm.TrySingleRoot(out var sRoot, out var sMoved) && sMoved == 0)
                        {
                            (checks ??= []).Add((false, fieldType, sRoot, storeWidth));
                        }
                    }
                }
            }

            if (!conflicts)
            {
                safe.Add((item, checks ?? []));
            }
        }

        if (safe.Count == 0 || !safe.Any(entry => entry.Checks.Count > 0))
        {
            return safe.ConvertAll(entry => entry.Item);
        }

        // 候选布局收窄时重新求解，禁止临时类型进入调用者的工作队列。
        var savedTypes = _types;
        _collectingFrameStructs = true;
        try
        {
            var maxRounds = safe.Count;
            for (var round = 0; round < maxRounds; round++)
            {
                _types = new();
                _frameStructs = safe.ConvertAll(entry => entry.Item);

                var prunedAny = false;
                var nextSafe = new List<((long BaseOffset, int Size, TypeKey Type) Item, List<(bool IsWhole, TypeConstraint? Field, OriginRoot Root, int Width)> Checks)>(safe.Count);
                foreach (var entry in safe)
                {
                    var conflicted = false;
                    foreach (var check in entry.Checks)
                    {
                        var isWhole = check.IsWhole;
                        var checkField = check.Field;
                        var checkWidth = check.Width;
                        var structType = entry.Item.Type;
                        var structSize = entry.Item.Size;

                        bool RootConflicts(RootType sType) =>
                            isWhole
                                ? (sType.Object is not null && !IsWholeStructReferenceCompatible(structType, structSize))
                                    || (sType.Type is TypeConstraint.Float wholeFloat && !IsWholeStructFloatCompatible(structType, structSize, wholeFloat.Width))
                                : (sType.Object is not null && !IsFieldReferenceCompatible(checkField, checkWidth))
                                    || (sType.Type is TypeConstraint.Float fieldFloat && !IsFieldFloatCompatible(checkField, checkWidth, fieldFloat.Width));

                        bool ArmValueConflicts(SsaValueId armValue, LinearForm armForm)
                        {
                            if (facts.Method.Values.TryGetValue(armValue, out var armSv)
                                && armSv.Shape.Domain is MachineValueDomain.Float
                                && (isWhole
                                    ? !IsWholeStructFloatCompatible(structType, structSize, armSv.ViewWidth)
                                    : !IsFieldFloatCompatible(checkField, checkWidth, armSv.ViewWidth)))
                            {
                                return true;
                            }

                            if (armForm.IsConstant && armForm.Constant != 0)
                            {
                                var expectsRef = isWhole
                                    ? (checkField is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef
                                        || IsWholeStructReferenceCompatible(structType, structSize))
                                    : (checkField is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef
                                        || (checkField is TypeConstraint.ManagedValue { Type: var nestedRef }
                                            && IsWholeStructReferenceCompatible(nestedRef, checkWidth)));
                                if (expectsRef)
                                {
                                    return true;
                                }
                            }

                            return false;
                        }

                        var visited = new HashSet<OriginRoot> { check.Root };
                        if (HasConflictingArm(check.Root, RootConflicts, ArmValueConflicts, visited, usableFrame))
                        {
                            conflicted = true;
                            break;
                        }
                    }

                    if (conflicted)
                    {
                        prunedAny = true;
                    }
                    else
                    {
                        nextSafe.Add(entry);
                    }
                }

                safe = nextSafe;
                if (!prunedAny || safe.Count == 0)
                {
                    break;
                }
            }

            return safe.ConvertAll(entry => entry.Item);
        }
        finally
        {
            _collectingFrameStructs = false;
            _frameStructs = null;
            _types = savedTypes;
        }
    }

    /// <summary>
    /// 入口栈上 <c>[入口 sp + offset, +size)</c> 这段字节落在哪个栈传形参的家里（AAPCS64：寄存器用完之后的实参按次序摆在调用方的出参区，
    /// 被调方入口时就在 sp 往上）：形参、段在它里面的位移、这个家多大、放的是值还是副本地址。跨出一个家、或没有形参在那里为空。
    /// </summary>
    public (SemanticParameterModel Parameter, long Inner, int Size, bool Indirect)? StackHomeCovering(long offset, int size)
    {
        if (offset < 0 || size <= 0 || _abiDesc.Architecture != TargetArchitecture.Arm64)
        {
            return null;
        }

        _stackHomes ??= IncomingStackArgumentFolding.StackLocations(
            model.IsStatic,
            model.ReturnType,
            [.. model.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).Select(parameter => (parameter.Index, parameter.Name, parameter.Type))],
            abi ?? lookup as IAbiLayoutClassifier);
        foreach (var home in _stackHomes)
        {
            if (offset >= home.Offset && offset + size <= home.Offset + home.Size)
            {
                return model.Parameters.FirstOrDefault(parameter => parameter.Index == home.Index) is { } parameter
                    ? (parameter, offset - home.Offset, home.Size, home.Indirect)
                    : null;
            }
        }

        return null;
    }

    /// <summary>
    /// 一次调用的第 <paramref name="input"/> 个输入是帧地址时，这次调用对那段帧做了什么（<see cref="FrameContents"/> 的 callEffects）。
    /// 哪颗寄存器按输入的位置定（<see cref="CallSlots"/>）。只答签名说得死的几种：
    /// <list type="bullet">
    /// <item>x8 且返回值经内存返回（按 ABI 布局验收：大于 16 字节的非 HFA 值类型）——被调方把整颗结果写在这里；</item>
    /// <item>按值的大结构体形参——那是调用方的拷贝，被调方只读；</item>
    /// <item><c>ref</c> / <c>out</c> / <c>in</c> 形参——被调方可能改被指的那一颗（值类型按未装箱大小，引用类型是一格引用），托管引用不能存到调用之外；</item>
    /// <item>值类型实例方法的 this——同上，被指的是接收者那颗值。</item>
    /// </list>
    /// 目标没解出（间接调用）、寄存器布局对不上、指针 / 整数形参等其余情况为空，按不可知算。
    /// </summary>
    private static readonly bool s_traceEffects = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAMEMODEL") == "1";

    public (FrameCallEffect Effect, int Size)? FrameEffect(SsaOperation call, int input, long offset)
    {
        if (CallSlots.Registers(call) is not { } slots || input < 0 || input >= slots.Length)
        {
            return null;
        }

        // 运行时 helper（按被调地址认定的 libil2cpp 函数）：它对指针实参做什么是那个函数的定义。
        if (helperOf?.Invoke(call) is { } helper)
        {
            var effect = HelperFrameEffect(call, helper, slots, input);
            if (s_traceEffects)
            {
                Console.Error.WriteLine($"[frame-model-callee] 0x{OriginFacts.CallAddress(call) ?? 0:X} {slots[input]} helper {helper.DisplayName} → {(effect is { } known ? $"{known.Effect}/{known.Size}" : "说不出")}");
            }

            return effect;
        }

        // 经 MethodInfo 的 invoker 调用（libil2cpp：`invoker_method(methodPointer, method, obj, void** args[, void* ret])`，
        // 完全共享泛型里虚调用 / 接口调用 / RGCTX 给的方法都走它）。协议是 invoker 这个函数指针类型的定义：
        // args 是一列指针（每格 8 字节，被调方只读这一列）——格数随被调方法，这里按「从这个地址往上」；
        // obj 是接收者（值类型时是指向那颗值的指针，可能被改）；ret 是结果写进去的地方。都只在这次调用期间用，不留。
        // args 各格里存着的指针指向的东西另由帧模型按「那几格里有没有帧地址」处理。
        if (InvokerOf(call) is var (invoker, invoked))
        {
            var protocol = InvokerEffect(slots[input], invoker, invoked);
            if (s_traceEffects)
            {
                Console.Error.WriteLine($"[frame-model-callee] 0x{OriginFacts.CallAddress(call) ?? 0:X} {slots[input]} invoker {invoked?.Name ?? "?"} → {(protocol is { } known ? $"{known.Effect}/{(known.Size == FrameContents.UnknownExtent ? "往上" : known.Size.ToString())}" : "说不出")}");
            }

            return protocol;
        }

        var resolved = calls?.ResolveCall(facts.Method, call);
        if (s_traceEffects)
        {
            // 诊断：签名答不出时第一处缺的事实（目标没解出 / 返回类型 / 是否经内存返回 / 大小）。
            var returned = resolved?.Value.ReturnType;
            // 间接调用：目标那颗值按来源是什么（经 MethodInfo 的 invoker / 方法指针、虚表槽……）。
            var through = resolved is null && CallSlots.TargetInput(call) is { } targetInput
                ? $"；目标 = {facts.Describe(facts.FormOf(call.Inputs[targetInput]))}"
                    + (facts.FormOf(call.Inputs[targetInput]).TrySingleRoot(out var targetRoot, out _) && facts.LoadOf(targetRoot.Value) is { } targetSite
                        && facts.Classify(targetSite.Address) is { Kind: AddressKind.Rooted, Base: var holder, Offset: var member }
                        ? $"（{TypeOf(holder)} + {member}）"
                        : string.Empty)
                : string.Empty;
            Console.Error.WriteLine(
                $"[frame-model-callee] 0x{OriginFacts.CallAddress(call) ?? 0:X} {slots[input]} {(resolved is null ? "目标没解出" : $"{resolved.Value.DisplayName} 可改写={resolved.CanRewrite} 返回={(returned is null ? "?" : Semantics.SemanticDump.Type(returned))}")}"
                + (returned is TypeConstraint.ManagedValue managed ? $" 经内存返回的大小={IndirectReturnSize(managed)?.ToString() ?? "否"}" : string.Empty)
                + through);
        }

        if (resolved is not { CanRewrite: true, Value: var target })
        {
            return IndirectDispatchFrameEffect(call, slots[input], offset);
        }

        if (IsDedicatedIndirectReturnSlot(slots[input]))
        {
            return target.ReturnType is TypeConstraint.ManagedValue result && IndirectReturnSize(result) is { } size
                ? (FrameCallEffect.Defines, size)
                : null;
        }

        // 完全共享泛型隐藏返回缓冲（il2cppRetVal，在 AAPCS64 上位于常规实参之后、隐藏 MethodInfo 之前）：
        // 被调方把整颗返回值写进这块缓冲，必须标成 Defines，否则 FrameContents 与 OriginResultBufferPromotion
        // 既不知道这次调用覆盖了该帧槽（会错误前递循环前的 default 零值），也无法把结果提升回 `var item = enumerator.Current`。
        if (target.SharedGenericReturnInputIndex == input)
        {
            var retSize = target.ReturnType switch
            {
                TypeConstraint.ManagedValue { Type: var valueType }
                    when (lookup.UnboxedInstanceSize(valueType, _context) ?? storageSizeOf?.Invoke(valueType)) is { } bytes and > 0 => bytes,
                TypeConstraint.ManagedReference { Type: { } openType }
                    when storageSizeOf?.Invoke(openType) is { } openBytes and > 0 => openBytes,
                { } returned => ReturnBytes(returned),
                _ => FrameContents.UnknownExtent
            };
            return (FrameCallEffect.Defines, retSize);
        }

        // 值类型实例方法的 this：指向接收者那颗值的托管指针；
        // System.Enum / System.ValueType / System.Object 的直接方法收到的帧地址是栈上 Il2CppFakeBox<T>（只读且不留地址）。
        if (target.ReceiverInputIndex == input && target.Method is { DeclaringType: var declaring } directMethod)
        {
            if (lookup.IsValueType(declaring, _context) is true
                && (lookup.UnboxedInstanceSize(declaring, _context) ?? storageSizeOf?.Invoke(declaring)) is { } own and > 0)
            {
                return CallMayRetainByRefAddress(declaring, target.ReturnType, target.ParameterTypes)
                    ? null
                    : (FrameCallEffect.MayWrite, own);
            }

            if (FakeBoxReceiverEffect(call, directMethod, offset) is { } fakeBox)
            {
                return fakeBox;
            }
        }

        for (var index = 0; index < target.ArgumentInputIndices.Length; index++)
        {
            if (target.ArgumentInputIndices[index] != input
                || target.ParameterTypes.IsDefaultOrEmpty
                || index >= target.ParameterTypes.Length)
            {
                continue;
            }

            if (s_traceEffects)
            {
                Console.Error.WriteLine($"[frame-model-callee] 0x{OriginFacts.CallAddress(call) ?? 0:X} {slots[input]} 形参 {index} = {Semantics.SemanticDump.Type(target.ParameterTypes[index])}"
                    + (target.ParameterTypes[index] is TypeConstraint.ManagedByRef { Type: { } traced } ? $"（被指 {traced.Assembly}:{traced.Namespace}.{traced.Name} 实参 {(traced.GenericArguments.IsDefaultOrEmpty ? 0 : traced.GenericArguments.Length)}，值类型={lookup.IsValueType(traced, _context)?.ToString() ?? "?"}，占 {storageSizeOf?.Invoke(traced)?.ToString() ?? "?"}）" : target.ParameterTypes[index] is TypeConstraint.ManagedByRef { ErasedReference: true } ? "（被指是某个引用）" : string.Empty));
            }

            switch (target.ParameterTypes[index])
            {
                case TypeConstraint.ManagedValue { Type: var passed } parameter
                    when PassedByAddress(parameter) && lookup.UnboxedInstanceSize(passed, _context) is { } bytes and > 0:
                    return (FrameCallEffect.Reads, bytes);
                case TypeConstraint.ManagedByRef byReference:
                    // 若调用返回 ref / ref struct（如 Span<T>/ReadOnlySpan<T>/MemoryMarshal.CreateSpan/自定义 ref struct）、IntPtr、
                    // 具有 out ref struct/IntPtr 形参或正在构造/调用 ref struct，该帧地址会被保存流出，绝不能视作非逃逸借用！
                    if (CallMayRetainByRefAddress(target.Method?.DeclaringType, target.ReturnType, target.ParameterTypes))
                    {
                        return null;
                    }

                    return ByReference(byReference);
            }
        }

        return null;
    }

    /// <summary>
    /// 这次间接调用的目标是不是某个 <c>MethodInfo</c> 的 <c>invoker_method</c>：目标那颗值是从「定性为 MethodInfo 的根 + invoker_method 位移」读出来的。
    /// 是，给出画像里那组位移（带不带 ret 实参随版本）。位移来自画像；根的定性沿 RGCTX / usage 一路由引擎给出，不看调用点周围的写法。
    /// </summary>
    private (Profiles.MethodInfoInvokeLayout Layout, MethodKey? Method)? InvokerOf(SsaOperation call)
    {
        if (runtime?.RuntimeLayout?.MethodInfoInvoke is not { } layout)
        {
            return null;
        }

        // 建基础帧的第一遍：按假设答（见 BuildFrame）。
        if (_assumedInvokers is { } assumed)
        {
            return assumed.TryGetValue(call, out var known) ? (layout, known) : null;
        }

        return CallSlots.TargetInput(call) is { } target
            && MemberRead(call.Inputs[target]) is var (holder, member)
            && member == layout.InvokerMethod
            && TypeOf(holder) is { Runtime: RuntimeKind.Method or RuntimeKind.VirtualMethod, Method: var invoked }
                ? (layout, invoked)
                : null;
    }

    /// <summary>
    /// 这颗值是从「某个根 + 位移」那一格整颗读出来的：给出那个根与位移。成对读（ldp）的第二颗在基址之后一个元素宽处。
    /// </summary>
    private (OriginRoot Holder, long Offset)? MemberRead(SsaValueId value) =>
        facts.FormOf(value).TrySingleRoot(out var pointer, out var displacement)
        && displacement == 0
        && pointer.Kind == OriginRootKind.Memory
        && facts.LoadOf(pointer.Value) is { } site
        && facts.Classify(Through(site.Address)) is { Kind: AddressKind.Rooted, Base: var holder, Offset: var member }
            ? (holder, member + LaneOffset(site, pointer.Value))
            : null;

    private static long LaneOffset(MemorySite site, SsaValueId value) =>
        site.Values.Length > 1 && site.Values.IndexOf(value) is var position and > 0
            ? (long)position * (site.Size / site.Values.Length)
            : 0L;

    /// <summary>
    /// 这次间接调用走的是 invoker 协议、被调方法也认出来了：给出那个方法，以及它是不是从接收者的虚表槽里取的（虚调用：签名按这个方法，跑的是覆写）。
    /// 协议不带 ret 实参的版本（结果装箱后经 x0 返回，不是「按被调方法的约定调一次」这么简单）不答。
    /// </summary>
    public (MethodKey Method, bool Virtual)? InvokedMethod(SsaOperation call) =>
        InvokerOf(call) is var (layout, method) && layout.HasReturnPointer && method is { } invoked
            ? (invoked,
                CallSlots.TargetInput(call) is { } target
                && MemberRead(call.Inputs[target]) is var (holder, _)
                && TypeOf(holder).Runtime == RuntimeKind.VirtualMethod)
            : null;

    /// <summary>
    /// invoker 协议里那几个指针实参被怎么用（<c>invoker_method(methodPointer, method, obj, void** args[, void* ret])</c>，libil2cpp 的函数指针类型）：
    /// args 是一列指针、每格 8 字节、只读，格数是被调方法的形参个数；ret 是结果写进去的地方，写多少字节随返回类型；
    /// obj 是接收者，值类型时指向那颗值、可能被改。都只在这次调用期间用，不留。被调方法或大小说不出的按「从这个地址往上」。
    /// </summary>
    private (FrameCallEffect Effect, int Size)? InvokerEffect(string slot, Profiles.MethodInfoInvokeLayout layout, MethodKey? method)
    {
        var signatures = lookup as IMethodReturnTypeLookup;
        var ptrBytes = PointerSize;
        var argIdx = IntArgSlotIndex(slot);
        switch (argIdx)
        {
            case 3:
                // 形参表说得出：一列指针，每格怎么用按那个形参的类型（InvokerArgument）；没有形参时那一列根本不读，按读一格算。
                // 起步那一轮（方法还不知道）先按「一列只读被指的值的指针」算，认出方法之后按它真的签名重算、重新核对（见 BuildFrame）。
                return method is { } listed && (signatures?.MethodParameterTypes(listed) ?? signatures?.MethodParameterTypesInScope(listed)) is { } parameters
                    ? parameters.Length == 0 ? (FrameCallEffect.Reads, ptrBytes) : (FrameCallEffect.ReadsPointers, ptrBytes * parameters.Length)
                    : _optimisticInvokers ? (FrameCallEffect.ReadsPointers, ptrBytes * OptimisticArguments) : (FrameCallEffect.Reads, FrameContents.UnknownExtent);
            case 4 when layout.HasReturnPointer:
                return (FrameCallEffect.MayWrite, method is { } returning
                    ? ReturnBytes(signatures?.MethodReturnType(returning) ?? signatures?.MethodReturnTypeInScope(returning))
                    : _optimisticInvokers ? ptrBytes : FrameContents.UnknownExtent);
            case 2:
                return (FrameCallEffect.MayWrite, method is { DeclaringType: var declaring }
                    && lookup.IsValueType(declaring, _context) is true
                    && lookup.UnboxedInstanceSize(declaring, _context) is { } own and > 0
                        ? own
                        : FrameContents.UnknownExtent);
            default:
                return null;
        }
    }

    /// <summary>起步那一轮给还不知道方法的 invoker 假设的实参格数（只影响那一轮；最后的结论按认出来的方法重算并核对）。</summary>
    private const int OptimisticArguments = 4;

    /// <summary>建基础帧的起步那一轮：还不知道方法的 invoker 先按最常见的用法算（见 <see cref="BuildFrame"/>）。</summary>
    private bool _optimisticInvokers;

    /// <summary>
    /// invoker 的 args 那一列里第 <paramref name="offset"/> / PointerSize 格的指针被怎么用（<see cref="FrameContents"/> 的 pointees）：
    /// 按被调方法那个形参的类型——按值的值类型只读那颗值（invoker 把它拷给被调方）；<c>ref</c> / <c>out</c> 可能改被指的那一颗；
    /// 引用类型的格里放的是引用本身。说不出的为空（那一格里若是帧地址就按交给了说不清的被调方算）。
    /// 形参里有按引用的、返回值又可能把地址带出来时（<c>ref T M(ref T x)</c>）不答。
    /// </summary>
    public (FrameCallEffect Effect, int Size)? InvokerArgument(SsaOperation call, int input, long offset)
    {
        var ptrBytes = PointerSize;
        if (CallSlots.Registers(call) is not { } slots
            || input < 0
            || input >= slots.Length
            || IntArgSlotIndex(slots[input]) != 3
            || InvokerOf(call) is not var (_, invoked))
        {
            return null;
        }

        if (invoked is not { } method)
        {
            return _optimisticInvokers ? (FrameCallEffect.Reads, ptrBytes) : null;
        }

        var signatures = lookup as IMethodReturnTypeLookup;
        if ((signatures?.MethodParameterTypes(method) ?? signatures?.MethodParameterTypesInScope(method)) is not { } parameters
            || offset < 0
            || offset % ptrBytes != 0
            || offset / ptrBytes >= parameters.Length)
        {
            return null;
        }

        switch (parameters[(int)(offset / ptrBytes)])
        {
            case TypeConstraint.ManagedByRef byReference:
                var returned = signatures?.MethodReturnType(method) ?? signatures?.MethodReturnTypeInScope(method);
                return ReturnBytes(returned) == FrameContents.UnknownExtent
                    || returned is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer
                    || returned is TypeConstraint.Integer { Width: var retBits } && retBits == PointerBits
                    || CallMayRetainByRefAddress(method.DeclaringType, returned, parameters)
                    ? null
                    : ByReference(byReference) is (var effect, var size and not FrameContents.UnknownExtent) ? (effect, size) : null;
            case TypeConstraint.Integer { Width: var bits }:
                return (FrameCallEffect.Reads, Math.Max(1, (bits + 7) / 8));
            case TypeConstraint.Float { Width: var bits }:
                return (FrameCallEffect.Reads, bits / 8);
            case TypeConstraint.Enum { Underlying.Width: var bits }:
                return (FrameCallEffect.Reads, Math.Max(1, (bits + 7) / 8));
            case TypeConstraint.ManagedValue { Type: var passed } when lookup.IsValueType(passed, _context) is true && lookup.UnboxedInstanceSize(passed, _context) is { } bytes and > 0:
                return (FrameCallEffect.Reads, bytes);
            // 引用类型：格里是引用本身；类型形参（值类型还是引用要看实例）落在静态帧上的只能是装着引用的那一格。都按读一格算。
            case TypeConstraint.ManagedReference:
                return (FrameCallEffect.Reads, ptrBytes);
            default:
                return null;
        }
    }

    /// <summary>返回值写进 ret 的字节数：标量按宽度、引用 / 指针按指针宽度、大小定得出的值类型按实例大小；随类型形参变的、说不出的按「往上」。</summary>
    private int ReturnBytes(TypeConstraint? returned) => returned switch
    {
        TypeConstraint.Integer { Width: var bits } => Math.Max(1, (bits + 7) / 8),
        TypeConstraint.Float { Width: var bits } => bits / 8,
        TypeConstraint.Enum { Underlying.Width: var bits } => Math.Max(1, (bits + 7) / 8),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => PointerSize,
        TypeConstraint.ManagedValue { Type: var type } when lookup.IsValueType(type, _context) is true && (lookup.UnboxedInstanceSize(type, _context) ?? storageSizeOf?.Invoke(type)) is { } size and > 0 => size,
        _ => FrameContents.UnknownExtent
    };

    private (FrameCallEffect Effect, int Size)? HelperFrameEffect(SsaOperation call, HelperIdentity helper, string[] slots, int input)
    {
        // 规范实参 → 调用点的第几个实参（按目标 ABI 整型实参寄存器列表定位）。
        int? Canonical(int position)
        {
            var site = helper.ArgumentMap.IsDefaultOrEmpty ? position : position < helper.ArgumentMap.Length ? helper.ArgumentMap[position] : -1;
            if (site < 0 || site >= _abiSpec.IntArgumentRegisters.Count)
            {
                return null;
            }

            var index = FindRegisterSlot(slots, _abiDesc, _abiSpec.IntArgumentRegisters[site]);
            return index >= 0 && index < call.Inputs.Length ? index : null;
        }

        switch (helper.Operation)
        {
            case RuntimeOperation.Box when Canonical(1) == input && Canonical(0) is { } klass:
            {
                var form = facts.FormOf(call.Inputs[klass]);
                if (!form.TrySingleRoot(out var root, out var offset)
                    || offset != 0
                    || TypeOf(root) is not { Runtime: RuntimeKind.Klass, Subject: { } boxed })
                {
                    return null;
                }

                // vm/Object.cpp：类不是值类型时 Box 只把 data 里那一枚引用读出来交回（<c>*(Il2CppObject**)data</c>）。
                // 类型形参是不是引用按这份方法体的形状答（与特化同一口径）。
                return IsReferenceHere(boxed) switch
                {
                    false when lookup.UnboxedInstanceSize(boxed, _context) is { } size and > 0 => (FrameCallEffect.Reads, size),
                    true => (FrameCallEffect.Reads, PointerSize),
                    _ => null
                };
            }
            case RuntimeOperation.Unbox when Canonical(2) == input && Canonical(1) is { } unboxKlass:
            {
                // 3 参 il2cpp_codegen_unbox_any / unbox_nullable(obj, klass, outBuf)：把拆箱值写进 outBuf。
                var form = facts.FormOf(call.Inputs[unboxKlass]);
                if (form.TrySingleRoot(out var root, out var offset)
                    && offset == 0
                    && TypeOf(root) is { Runtime: RuntimeKind.Klass, Subject: { } target })
                {
                    return IsReferenceHere(target) switch
                    {
                        false when lookup.UnboxedInstanceSize(target, _context) is { } size and > 0 => (FrameCallEffect.MayWrite, size),
                        true => (FrameCallEffect.MayWrite, PointerSize),
                        _ => (FrameCallEffect.MayWrite, FrameContents.UnknownExtent)
                    };
                }

                return (FrameCallEffect.MayWrite, FrameContents.UnknownExtent);
            }
            case RuntimeOperation.ConstrainedCall:
            {
                // Unity 6000.3–6000.4: il2cpp_codegen_runtime_constrained_call(type, constrainedMethod, boxBuffer, objBuffer, args, retVal)
                if (Canonical(2) == input)
                {
                    // FakeBoxBuffer：仅由运行时内部临时写头与拷值，不向上越界。
                    return (FrameCallEffect.MayWrite, FrameContents.UnknownExtent);
                }

                if (Canonical(3) == input)
                {
                    // objBuffer：结构体受限调用可能修改 this，但不会越出 T 的槽范围。
                    if (Canonical(0) is { } typeArg
                        && facts.FormOf(call.Inputs[typeArg]).TrySingleRoot(out var root, out var offset)
                        && offset == 0
                        && TypeOf(root) is { Runtime: RuntimeKind.Klass, Subject: { } receiverType })
                    {
                        return IsReferenceHere(receiverType) switch
                        {
                            false when lookup.UnboxedInstanceSize(receiverType, _context) is { } size and > 0 => (FrameCallEffect.MayWrite, size),
                            true => (FrameCallEffect.Reads, PointerSize),
                            _ => (FrameCallEffect.MayWrite, FrameContents.UnknownExtent)
                        };
                    }

                    return (FrameCallEffect.MayWrite, FrameContents.UnknownExtent);
                }

                if (Canonical(4) == input)
                {
                    return (FrameCallEffect.ReadsPointers, FrameContents.UnknownExtent);
                }

                if (Canonical(5) == input)
                {
                    return (FrameCallEffect.MayWrite, FrameContents.UnknownExtent);
                }

                return null;
            }
            case RuntimeOperation.ConstrainedCallData:
            {
                // Unity 6000.5–6000.6: il2cpp_codegen_get_runtime_constrained_call_data(type, constrainedMethod, objBuffer, data, boxBuffer)
                if (Canonical(2) == input)
                {
                    return (FrameCallEffect.Reads, PointerSize);
                }

                if (Canonical(3) == input)
                {
                    // Il2CppConstrainedCallData { void* thisPtr; const MethodInfo* method; } = 2 * PointerSize。
                    return (FrameCallEffect.MayWrite, PointerSize * 2);
                }

                if (Canonical(4) == input)
                {
                    return (FrameCallEffect.MayWrite, FrameContents.UnknownExtent);
                }

                return null;
            }
            case RuntimeOperation.StaticConstrainedCallData when Canonical(2) == input:
                // Unity 6000.5–6000.6: il2cpp_codegen_get_runtime_static_constrained_call_data(type, constrainedMethod, &resolvedMethod)
                return (FrameCallEffect.MayWrite, PointerSize);
            case RuntimeOperation.BoxUnbox:
            {
                // Unity 6000.5+: il2cpp_codegen_box_unbox[_change_class](from, to, size, fromClass, toClass)
                if (Canonical(0) == input)
                {
                    return (FrameCallEffect.Reads, FrameContents.UnknownExtent);
                }

                if (Canonical(1) == input)
                {
                    return (FrameCallEffect.MayWrite, FrameContents.UnknownExtent);
                }

                return null;
            }
            case RuntimeOperation.IsInstRuntime when Canonical(2) == input:
                // Unity 6000.5+: il2cpp_codegen_isinst_runtime[_check][_class|_sealed](fromClass, toClass, objBuffer)
                return (FrameCallEffect.Reads, PointerSize);
            case RuntimeOperation.WriteBarrier:
            {
                var destination = helper.ArgumentMap.IsDefaultOrEmpty ? 0 : Array.IndexOf([.. helper.ArgumentMap], 0) is >= 0 and var mapped ? mapped : -1;
                // 规范实参 0 是 dest。
                return Canonical(0) == input || destination >= 0 && Canonical(destination) == input ? (FrameCallEffect.Reads, PointerSize) : null;
            }
            case RuntimeOperation.CompareExchange or RuntimeOperation.Exchange when Canonical(0) == input:
                return (FrameCallEffect.MayWrite, PointerSize);
            default:
                return null;
        }
    }

    /// <summary>
    /// 间接调用的目标是从一颗认得出的 <c>MethodInfo</c> 上读出来的 <c>methodPointer</c>（位移来自画像）：那个方法。不是为空。
    /// </summary>
    private MethodKey? CalledThroughMethodInfo(SsaOperation call) => CalledMethodPointer(call)?.Method;

    /// <summary>
    /// 间接调用的目标是一颗认得出的 <c>MethodInfo</c> 的 <c>methodPointer</c>：给出那个方法，以及调用点上装着这同一颗 <c>MethodInfo</c> 的通用实参寄存器
    /// （托管入口的隐藏实参。它排第几个由被调方法的调用约定定：谁要按某套约定解释这次调用，先拿这个位置核对）。没有哪个实参寄存器装着它时位置为空。
    /// </summary>
    public (MethodKey Method, int? MethodRegister)? CalledMethodPointer(SsaOperation call)
    {
        if (runtime?.RuntimeLayout?.MethodInfoInvoke is not { } layout
            || CallSlots.TargetInput(call) is not { } target
            || MemberRead(call.Inputs[target]) is not var (holder, member)
            || member != layout.MethodPointer
            || TypeOf(holder) is not { Runtime: RuntimeKind.Method, Method: { } invoked })
        {
            return null;
        }

        int? register = null;
        if (CallSlots.Registers(call) is { } slots)
        {
            for (var index = 0; index < slots.Length && index < call.Inputs.Length; index++)
            {
                // 同一个 MethodInfo 不一定是同一次读出来的：编译器常在两次类初始化检查之间把同一个 RGCTX 格各读一遍，一遍取方法指针、一遍作隐藏实参。
                // 按定性比——寄存器里是被调的那个方法（连同泛型实参）的 MethodInfo。
                if (IntArgSlotIndex(slots[index]) is { } argIdx
                    && Through(facts.FormOf(call.Inputs[index])).TrySingleRoot(out var passed, out var offset)
                    && offset == 0
                    && (passed == holder || TypeOf(passed) is { Runtime: RuntimeKind.Method, Method: { } same } && same.Equals(invoked)))
                {
                    register = argIdx;
                }
            }
        }

        return (invoked, register);
    }

    private (MethodKey Method, int MethodRegister)? CalledDirectWithMethodInfo(SsaOperation call)
    {
        if (call.Opcode is not (MachineOpcode.Call or MachineOpcode.TailCall)
            || CallSlots.DirectTarget(call) is null
            || helperOf?.Invoke(call) is not null
            || calls?.ResolveCall(facts.Method, call) is { CanRewrite: true }
            || CallSlots.Registers(call) is not { } slots)
        {
            return null;
        }

        (MethodKey Method, int MethodRegister)? found = null;
        for (var index = 0; index < slots.Length && index < call.Inputs.Length; index++)
        {
            if (IntArgSlotIndex(slots[index]) is not { } argIdx)
            {
                continue;
            }

            if (!Through(facts.FormOf(call.Inputs[index])).TrySingleRoot(out var passed, out var offset)
                || offset != 0
                || passed.Kind == OriginRootKind.Entry
                || TypeOf(passed) is not { Runtime: RuntimeKind.Method, Method: { } invoked })
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = (invoked, argIdx);
        }

        return found is { MethodRegister: >= 1 } match ? match : null;
    }

    private TypeKey? HelperClassArgument(SsaOperation call, HelperIdentity helper)
    {
        var position = helper.Operation is RuntimeOperation.ObjectNew or RuntimeOperation.Box ? 0 : 1;
        var register = helper.ArgumentMap.IsDefaultOrEmpty ? position : position < helper.ArgumentMap.Length ? helper.ArgumentMap[position] : -1;
        return register >= 0
            && register < _abiSpec.IntArgumentRegisters.Count
            && CallSlots.Registers(call) is { } slots
            && FindRegisterSlot(slots, _abiDesc, _abiSpec.IntArgumentRegisters[register]) is >= 0 and var index
            && index < call.Inputs.Length
            && Through(facts.FormOf(call.Inputs[index])).TrySingleRoot(out var root, out var offset)
            && offset == 0
            && TypeOf(root) is { Runtime: RuntimeKind.Klass, Subject: { } type }
                ? type
                : null;
    }

    /// <summary>
    /// 一个类型在这份方法体里是不是引用：具体类型按 metadata；类型形参、数组按这份实例化的形状（<c>referenceShapeOf</c>，
    /// 和特化读 <c>Il2CppClass</c> 用的是同一个形状模型）。说不出为空。
    /// </summary>
    private bool? IsReferenceHere(TypeKey type) =>
        lookup.IsValueType(type, _context) switch
        {
            true => false,
            false => true,
            _ => referenceShapeOf?.Invoke(type)
        };

    /// <summary>
    /// 按引用传的形参（ref / out / in）：被调方只在这次调用期间拿着指向那颗值的托管指针，可能读、可能改被指的那一颗，留不下地址
    ///（托管指针存不进堆；经 ref 返回带出去的由结果寄存器那一头管）。被指类型的大小说不出时（类型形参——值类型还是引用要看实例）
    /// 按「从这个地址往上」算：对象从它的地址往高处长。类型形参在这份方法体里占多大由 <c>storageSizeOf</c> 答——和特化读
    /// <c>Il2CppClass</c> 用的是同一个形状模型（类型形参按引用实例化），两头口径一致：栈上的临时区按那个大小开，被调方也只写那么多。
    /// </summary>
    private bool CallMayRetainByRefAddress(
        TypeKey? declaringType,
        TypeConstraint? returnType,
        ImmutableArray<TypeConstraint> parameterTypes)
    {
        if (IsPointerOrByRefLikeCarrier(returnType))
        {
            return true;
        }

        if (declaringType is { } owner && IsByRefLikeType(owner))
        {
            return true;
        }

        if (!parameterTypes.IsDefaultOrEmpty)
        {
            foreach (var param in parameterTypes)
            {
                if (param is TypeConstraint.ManagedByRef { Type: { } pointee }
                    && (IsByRefLikeType(pointee) || pointee is { Namespace: "System", Name: "IntPtr" or "UIntPtr" }))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private bool IsPointerOrByRefLikeCarrier(TypeConstraint? type) =>
        type switch
        {
            TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => true,
            TypeConstraint.ManagedValue { Type: var t } =>
                IsByRefLikeType(t) || t is { Namespace: "System", Name: "IntPtr" or "UIntPtr" },
            _ => false
        };

    private bool IsByRefLikeType(TypeKey key) =>
        (lookup is FactDbSemanticAdapters adapters && adapters.IsByRefLike(key) == true)
        || (key.Namespace == "System"
            && (key.Name is "Span`1" or "ReadOnlySpan`1" or "TypedReference" or "ArgIterator" or "RuntimeArgumentHandle"
                || key.Name.StartsWith("Span<", StringComparison.Ordinal)
                || key.Name.StartsWith("ReadOnlySpan<", StringComparison.Ordinal)));

    private (FrameCallEffect Effect, int Size)? ByReference(TypeConstraint.ManagedByRef parameter) =>
        parameter.Type is not { } pointee
            // 类擦掉了但确定是引用（共享实例的 out T、Il2CppObject**）：那一格就是一枚指针。
            ? (FrameCallEffect.MayWrite, parameter.ErasedReference ? PointerSize : FrameContents.UnknownExtent)
            : lookup.IsValueType(pointee, _context) switch
            {
                true when lookup.UnboxedInstanceSize(pointee, _context) is { } pointed and > 0 => (FrameCallEffect.MayWrite, pointed),
                false => (FrameCallEffect.MayWrite, PointerSize),
                _ => (FrameCallEffect.MayWrite, storageSizeOf?.Invoke(pointee) is { } bytes and > 0 ? bytes : FrameContents.UnknownExtent)
            };

    /// <summary>
    /// 这次调用是 memcpy / memmove / memset（按导入名认：libc 的标准函数，调用走 PLT）：目的在首参，源 / 填充值在次参，字节数在第三参（是常数时给出）。
    /// </summary>
    public FrameMemoryCall? MemoryCall(SsaOperation call)
    {
        var name = importOf?.Invoke(call);
        if (name is not ("memcpy" or "memmove" or "memset" or "__memcpy_chk" or "__memmove_chk" or "__memset_chk")
            || _abiSpec.IntArgumentRegisters.Count < 3
            || CallSlots.Registers(call) is not { } slots
            || FindRegisterSlot(slots, _abiDesc, _abiSpec.IntArgumentRegisters[0]) is not (>= 0 and var destination)
            || FindRegisterSlot(slots, _abiDesc, _abiSpec.IntArgumentRegisters[1]) is not (>= 0 and var source)
            || FindRegisterSlot(slots, _abiDesc, _abiSpec.IntArgumentRegisters[2]) is not (>= 0 and var count)
            || Math.Max(destination, Math.Max(source, count)) >= call.Inputs.Length)
        {
            return null;
        }

        // 字节数常在序言里算好存进帧格、用的时候读回（完全共享泛型里每个 T 的大小都这样）：不是字面常数时把那个输入交给帧内容，
        // 由它按「读回来的就是存进去的那颗」自己定（字节数与帧内容互相依赖，要在同一个迭代里解）。
        var bytes = facts.FormOf(call.Inputs[count]) is { IsConstant: true, Constant: var size and >= 0 and <= int.MaxValue } ? size : (long?)null;
        return new FrameMemoryCall(name.Contains("memset", StringComparison.Ordinal), destination, source, bytes, count);
    }

    /// <summary>
    /// 返回值经内存返回（间接返回缓冲区指针）时它占多少字节：ABI 布局验收过（事实不足不答）、是「间接返回」那一类，布局大小与 metadata 的实例大小一致。
    /// </summary>
    public int? IndirectReturnSize(TypeConstraint.ManagedValue returned)
    {
        if ((abi ?? lookup as IAbiLayoutClassifier)?.TryClassifyValueTypeReturn(returned) is not { } layout
            || !Metadata.ValueTypeAbiLayout.For(_abiDesc.Abi).IsIndirectStructureReturn(layout))
        {
            return null;
        }

        return lookup.UnboxedInstanceSize(returned.Type, _context) == layout.Size ? layout.Size : null;
    }

    /// <summary>
    /// 调用的第 <paramref name="input"/> 个输入不是它的实参：直接调用的被调方按它自己的机器码不读那颗传参寄存器
    /// （<see cref="FrameContents"/> 的 isNotPassed）。间接调用、判不出的答 false（当它读）。
    /// </summary>
    public bool IsNotPassed(SsaOperation call, int input) =>
        call.Attributes?.GetValueOrDefault("passed-registers") is { } passed
            ? CallSlots.Registers(call) is { } layout
                && input >= 0
                && input < layout.Length
                && Array.IndexOf(passed.Split(','), layout[input]) < 0
            : IsNotReadByTarget(call, input) || IsResidueAtUnwinding(call, input) || IsNotPassedToIndirectDispatch(call, input);

    /// <summary>
    /// 经虚表 / 接口表 <c>VirtualInvokeData.methodPtr</c>（<see cref="CalledThroughInvokeData"/>）或直接经 RGCTX <c>MethodInfo.methodPointer</c>
    /// （<see cref="CalledMethodPointer"/>）调出的托管方法：签名由目标方法定，可按 AAPCS64 回答各实参寄存器对帧的作用、栈实参大小、
    /// 返回值是否可能为栈地址及未用到的寄存器。经 <c>MethodInfo.methodPointer</c> 调用时，通过核对调用点实参寄存器里的 <c>MethodInfo*</c>
    /// 位置与 AAPCS64 预期位置一致，保证绝不误把完全共享泛型 ABI 当成标准 AAPCS64。
    /// </summary>
    private (MethodKey Method, bool IsStatic, TypeConstraint ReturnType, ImmutableArray<TypeConstraint> Parameters)? IndirectDispatchSignature(SsaOperation call)
    {
        if (lookup is not IMethodReturnTypeLookup signatures)
        {
            return null;
        }

        MethodKey invoked;
        bool isStatic;
        int? methodRegister = null;
        if (CalledThroughInvokeData(call) is { } virtualMethod)
        {
            invoked = virtualMethod;
            isStatic = false;
        }
        else if (CalledMethodPointer(call) is var (pointed, passedRegister)
            && passedRegister is not null
            && signatures.MethodIsStatic(pointed) is { } declaredStatic)
        {
            invoked = pointed;
            isStatic = declaredStatic;
            methodRegister = passedRegister;
        }
        else if (CalledDirectWithMethodInfo(call) is var (direct, directRegister)
            && signatures.MethodIsStatic(direct) is { } directStatic)
        {
            invoked = direct;
            isStatic = directStatic;
            methodRegister = directRegister;
        }
        else
        {
            return null;
        }

        if (FullySharedGenericAbi.IsFullySharedGenericMethod(invoked)
            || (signatures.MethodReturnType(invoked) ?? signatures.MethodReturnTypeInScope(invoked)) is not { } returnType
            || returnType is TypeConstraint.Unknown or TypeConstraint.Conflict
            || (signatures.MethodParameterTypes(invoked) ?? signatures.MethodParameterTypesInScope(invoked)) is not { IsDefault: false } parameters
            || parameters.Any(type => type is TypeConstraint.Unknown or TypeConstraint.Conflict))
        {
            return null;
        }

        if (methodRegister is { } observedMethodRegister)
        {
            if (_abiDesc.Architecture != TargetArchitecture.Arm64)
            {
                return null;
            }

            if (returnType is TypeConstraint.ManagedValue { Type: var retMv } && FullySharedGenericAbi.LayoutVariesWithShared(retMv, lookup, _context)
                || parameters.Any(type => type is TypeConstraint.ManagedValue { Type: var paramMv } && FullySharedGenericAbi.LayoutVariesWithShared(paramMv, lookup, _context)))
            {
                return null;
            }

            var classifier = abi ?? lookup as IAbiLayoutClassifier;
            var locations = IncomingStackArgumentFolding.ParameterLocations(
                isStatic,
                returnType,
                [.. parameters.Select((type, index) => (index, "p" + index, type))],
                classifier);
            if (parameters.Length > 0 && locations.Count != parameters.Length)
            {
                return null;
            }

            var maxGeneral = isStatic ? -1 : 0;
            foreach (var (_, location) in locations)
            {
                if (location.Registers.IsDefaultOrEmpty)
                {
                    continue;
                }

                foreach (var register in location.Registers)
                {
                    if (IntArgSlotIndex(register) is { } regIdx)
                    {
                        maxGeneral = Math.Max(maxGeneral, regIdx);
                    }
                }
            }

            if (observedMethodRegister != maxGeneral + 1)
            {
                return null;
            }
        }

        return (invoked, isStatic, returnType, parameters);
    }

    private (FrameCallEffect Effect, int Size)? IndirectDispatchFrameEffect(SsaOperation call, string slot, long offset)
    {
        if (IndirectDispatchSignature(call) is not var (method, isStatic, returnType, parameters))
        {
            return null;
        }

        if (_abiDesc.Architecture != TargetArchitecture.Arm64)
        {
            return TryPortableRegisterParamEffect(call, slot, isStatic, returnType, method, parameters, offset);
        }

        if (IsDedicatedIndirectReturnSlot(slot))
        {
            return returnType is TypeConstraint.ManagedValue result && IndirectReturnSize(result) is { } size
                ? (FrameCallEffect.Defines, size)
                : null;
        }

        if (!isStatic && IntArgSlotIndex(slot) == 0)
        {
            if (lookup.IsValueType(method.DeclaringType, _context) is true
                && lookup.UnboxedInstanceSize(method.DeclaringType, _context) is { } own and > 0)
            {
                return CallMayRetainByRefAddress(method.DeclaringType, returnType, parameters)
                    ? null
                    : (FrameCallEffect.MayWrite, own);
            }

            return FakeBoxReceiverEffect(call, method, offset);
        }

        var locations = IncomingStackArgumentFolding.ParameterLocations(
            isStatic,
            returnType,
            [.. parameters.Select((type, index) => (index, "p" + index, type))],
            abi ?? lookup as IAbiLayoutClassifier);
        foreach (var (index, location) in locations)
        {
            if (location.Registers.IsDefaultOrEmpty || !location.Registers.Contains(slot))
            {
                continue;
            }

            return parameters[index] switch
            {
                TypeConstraint.ManagedValue { Type: var passed } byValue
                    when (location.Kind == Disassembly.Aapcs64LocationKind.IndirectGeneralRegister
                            || location.Kind == Disassembly.Aapcs64LocationKind.GeneralRegisters && location.Registers.Length == 1 && PassedByAddress(byValue))
                        && lookup.UnboxedInstanceSize(passed, _context) is { } bytes and > 0 => (FrameCallEffect.Reads, bytes),
                TypeConstraint.ManagedByRef byReference =>
                    CallMayRetainByRefAddress(method.DeclaringType, returnType, parameters)
                        ? null
                        : ByReference(byReference),
                _ => null
            };
        }

        return null;
    }

    private bool IsNotPassedToIndirectDispatch(SsaOperation call, int input)
    {
        if (_abiDesc.Architecture != TargetArchitecture.Arm64
            || CallSlots.Registers(call) is not { } slots
            || input < 0
            || input >= slots.Length
            || IndirectDispatchSignature(call) is not var (_, isStatic, returnType, parameters))
        {
            return false;
        }

        var slot = slots[input];
        var classifier = abi ?? lookup as IAbiLayoutClassifier;
        if (IsDedicatedIndirectReturnSlot(slot))
        {
            if (returnType is not TypeConstraint.ManagedValue managed)
            {
                return true;
            }

            return classifier?.TryClassifyValueTypeReturn(managed) is { } retLayout
                && !Metadata.ValueTypeAbiLayout.For(_abiDesc.Abi).IsIndirectStructureReturn(retLayout);
        }

        if (IntArgSlotIndex(slot) is not { } slotArgIndex)
        {
            return false;
        }

        if (parameters.Any(type => type is TypeConstraint.ManagedValue { Type: var mv } && FullySharedGenericAbi.LayoutVariesWithShared(mv, lookup, _context)))
        {
            return false;
        }

        var locations = IncomingStackArgumentFolding.ParameterLocations(
            isStatic,
            returnType,
            [.. parameters.Select((type, index) => (index, "p" + index, type))],
            classifier);
        if (parameters.Length > 0 && locations.Count != parameters.Length)
        {
            return false;
        }

        // 实例方法首参是 this；各形参占用的通用寄存器之后紧接一个隐藏的 MethodInfo* 实参寄存器，其后的通用寄存器不传参。
        var maxGeneral = isStatic ? -1 : 0;
        foreach (var (_, location) in locations)
        {
            if (location.Registers.IsDefaultOrEmpty)
            {
                continue;
            }

            foreach (var register in location.Registers)
            {
                if (IntArgSlotIndex(register) is { } regIdx)
                {
                    maxGeneral = Math.Max(maxGeneral, regIdx);
                }
            }
        }

        return slotArgIndex > maxGeneral + 1;
    }

    /// <summary>
    /// il2cpp 在栈上构造 <c>Il2CppFakeBox&lt;T&gt;</c>（对象头 + 未装箱值）直接调用 <c>System.Enum</c> / <c>System.ValueType</c> / <c>System.Object</c>
    /// 的非虚检查方法（<c>ToString</c> / <c>GetHashCode</c> / <c>GetType</c> 等）：这些方法只读伪装箱对象、不留栈指针。
    /// 若偏移处写入的 <c>klass</c> 可确定，读范围精确到对象头 + 未装箱实例大小；否则保守标为向上只读，绝不污染整段帧或标为地址流出。
    /// </summary>
    private (FrameCallEffect Effect, int Size)? FakeBoxReceiverEffect(SsaOperation call, MethodKey method, long offset)
    {
        if (method.DeclaringType is not { Namespace: "System", Name: "Enum" or "ValueType" or "Object" }
            || method.Name is not ("ToString" or "GetHashCode" or "GetType" or "GetTypeCode" or "HasFlag" or "Equals" or "CompareTo"))
        {
            return null;
        }

        if (runtime?.RuntimeLayout?.ObjectHeaderSize is { } header and > 0
            && FakeBoxTypeAt(call, offset) is { } boxed
            && lookup.UnboxedInstanceSize(boxed, _context) is { } payload and > 0)
        {
            return (FrameCallEffect.Reads, checked((int)(header + payload)));
        }

        return (FrameCallEffect.Reads, FrameContents.UnknownExtent);
    }

    private TypeKey? FakeBoxTypeAt(SsaOperation call, long offset)
    {
        if (_resolver is { IsUsable: true } resolver)
        {
            var ptrBytes = PointerSize;
            var reaching = resolver.ReachingAt(call, offset, offset + ptrBytes);
            TypeKey? agreed = null;
            if (reaching.Count > 0)
            {
                foreach (var definition in reaching)
                {
                    if (definition is not { Kind: FrameDefinitionKind.Store, Value: { } stored }
                        || definition.Start != offset
                        || definition.End != offset + ptrBytes
                        || !Through(facts.FormOf(stored)).TrySingleRoot(out var root, out var disp)
                        || disp != 0
                        || TypeOf(root) is not { Runtime: RuntimeKind.Klass, Subject: { } klass })
                    {
                        agreed = null;
                        break;
                    }

                    if (agreed is { } prior && !prior.Equals(klass))
                    {
                        agreed = null;
                        break;
                    }

                    agreed = klass;
                }

                if (agreed is not null)
                {
                    return agreed;
                }
            }
        }

        if (!facts.BlockOf(call, out var blockId) || !facts.Method.Blocks.TryGetValue(blockId, out var block))
        {
            return null;
        }

        var index = block.Operations.IndexOf(call);
        for (var i = index - 1; i >= 0; i--)
        {
            var op = block.Operations[i];
            if (op.Opcode != MachineOpcode.Store || facts.SiteOfOperation(op) is not { Values.Length: >= 1 } site)
            {
                continue;
            }

            if (facts.Classify(site.Address) is { Kind: AddressKind.Frame, Offset: var at }
                && at == offset
                && Through(facts.FormOf(site.Values[0])).TrySingleRoot(out var root, out var disp)
                && disp == 0
                && TypeOf(root) is { Runtime: RuntimeKind.Klass, Subject: { } klass })
            {
                return klass;
            }
        }

        return null;
    }

    /// <summary>读自只读运行时结构（RGCTX / Il2CppClass / MethodInfo / 虚表）或元数据 usage 槽的 64 位值绝不是当前栈帧地址。</summary>
    private bool LoadIsNotAFrameAddress(SsaOperation load, MemorySite site)
    {
        if (ReadsRuntimeStructure(site))
        {
            return true;
        }

        var classified = facts.Classify(Through(site.Address));
        return classified.Kind == AddressKind.Image
            && ImageCell(unchecked((ulong)classified.Offset)) is { Runtime: not null } or { Type: TypeConstraint.ManagedReference };
    }

    /// <summary>
    /// 展开 / 终止 / 抛出这几种不返回的运行时操作：实参表由 C++ ABI / libil2cpp 的签名定死（一个异常对象，抛出再带一个 MethodInfo*）。
    /// 它们的机器码一开头就把所有寄存器存进展开上下文（unw_getcontext），按「入口读了哪些寄存器」看会把调用点上的残值都算成实参——
    /// 这几种按操作数表：表外的寄存器里留着什么都没有交给它。
    /// </summary>
    private bool IsResidueAtUnwinding(SsaOperation call, int input) =>
        helperOf?.Invoke(call) is { Operation: RuntimeOperation.UnwindResume or RuntimeOperation.Terminate or RuntimeOperation.Throw }
        && !IsRealArgument(call, input);

    private bool IsNotReadByTarget(SsaOperation call, int input) =>
        entryUses is not null
        && CallSlots.DirectTarget(call) is { } target
        && CallSlots.Registers(call) is { } slots
        && input >= 0
        && input < slots.Length
        && entryUses.EntryUse(target) is { } use
        && !use.Reads(slots[input]);

    /// <summary>
    /// 一次调用的栈传实参占出参区多少字节（<see cref="FrameContents"/> 的 stackArgumentBytes）：按已解出的被调方签名照 AAPCS64 排
    /// （与被调方入口一侧同一张表），再留出隐藏实参（MethodInfo* / il2cppRetVal）可能占的两格。目标或形参类型没解出为空。
    /// </summary>
    /// <summary>问被调方「读不读入口栈上的实参」时看多大一段：比任何真实的栈传实参区都大。</summary>
    private const int IncomingArgumentWindow = 4096;

    public int? StackArgumentBytes(SsaOperation call)
    {
        bool isStatic;
        TypeConstraint returnType;
        ImmutableArray<TypeConstraint> parameterTypes;
        if (calls?.ResolveCall(facts.Method, call) is { CanRewrite: true, Value: var target }
            && target.ReturnType is not (null or TypeConstraint.Unknown or TypeConstraint.Conflict)
            && !target.ParameterTypes.IsDefault
            && !target.ParameterTypes.Any(type => type is TypeConstraint.Unknown or TypeConstraint.Conflict))
        {
            isStatic = target.ReceiverInputIndex is null;
            returnType = target.ReturnType;
            parameterTypes = target.ParameterTypes;
        }
        else if (IndirectDispatchSignature(call) is var (_, indirectStatic, indirectReturn, indirectParameters))
        {
            isStatic = indirectStatic;
            returnType = indirectReturn;
            parameterTypes = indirectParameters;
        }
        else
        {
            // 签名答不出、地址是定的（原生函数）：它读不读自己入口栈上的实参区，它的机器码说了算；哪条路都不读，出参区就是空的。
            return entryStack is not null
                && CallSlots.DirectTarget(call) is { } native
                && !entryStack.ReadsIncoming(native, 0, IncomingArgumentWindow)
                    ? 0
                    : null;
        }

        if (_abiDesc.Architecture != TargetArchitecture.Arm64)
        {
            // x64 (SysV/Win64) 与 ARM32：当所有形参均为单槽标量/引用/按引用且连同 this 与隐藏实参均装进整型参数寄存器时，
            // 确定没有溢出到出参栈区的实参，返回 0 避免保守污染整个调用方栈帧。
            var portableSingle = parameterTypes.All(type => type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Float
                or TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer);
            return portableSingle && parameterTypes.Length + (isStatic ? 0 : 1) + 2 <= _abiSpec.IntArgumentRegisters.Count ? 0 : null;
        }

        var classifier = abi ?? lookup as IAbiLayoutClassifier;
        var homes = IncomingStackArgumentFolding.StackLocations(
            isStatic,
            returnType,
            [.. parameterTypes.Select((type, index) => (index, "p" + index, type))],
            classifier);
        if (homes.Count > 0)
        {
            return checked((int)homes.Max(home => home.Offset + home.Size)) + (2 * PointerSize);
        }

        // 空表有两种：确实没有栈传形参，或排不出来。只有每个形参都各占一颗寄存器（标量 / 引用 / 按引用）、
        // 连 this 和两个隐藏实参（il2cppRetVal、MethodInfo*）算上也不超过可用通用寄存器数时，才说得死出参区是空的。
        var single = parameterTypes.All(type => type is TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Float
            or TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer);
        return single && parameterTypes.Length + (isStatic ? 0 : 1) + 2 <= _abiSpec.IntArgumentRegisters.Count ? 0 : null;
    }

    /// <summary>
    /// 帧内容，调用的签名另由语义层此刻已解出的调用结点补充（<paramref name="resolved"/>：调用指令 → 那次调用的语义结点）。
    /// 机器层解不出目标的调用（接口 / 虚分派的 blr、经 RGCTX 取方法指针的调用）在语义层解出之后，它的返回类型和形参类型就是事实：
    /// x8 里是帧地址、返回类型经内存返回 → 整颗结果写在那里；形参寄存器里是帧地址 → 按那个形参的类型定（ref / out / in、按值的大结构体、值类型的 this）。
    /// 哪个形参在哪颗寄存器按签名做 AAPCS64 指派。完全共享泛型的被调方不在此列（它的值一律按地址传，寄存器指派与名义签名不同）。
    /// 每次按给的事实重算，不缓存。
    /// </summary>
    public FrameContents FrameWith(Func<SsaOperation, SemanticExpression.Call?> resolved) =>
        FrameContents.Run(
            facts,
            (call, input, offset) => FrameEffect(call, input, offset) ?? (resolved(call) is { } node ? ResolvedEffect(call, input, node) : null),
            StackArgumentBytes,
            IsNotPassed,
            (call, register) => resolved(call) is { } node
                ? ResultIsNotAnAddress(
                    node.InstanceValueReturn is { } instance ? new TypeConstraint.ManagedValue(instance, node.Evidence) : node.Type,
                    register)
                : ReturnsNoAddress(call, register),
            MemoryCall,
            InvokerArgument,
            LoadIsNotAFrameAddress);

    /// <summary>
    /// 调用之后这颗结果寄存器里的东西按返回类型不可能是地址：返回类型不占这颗寄存器（void、标量不占 x1……，里面是残值），
    /// 或整颗返回值是 bool / 不足 64 位的整数 / 浮点 / 枚举 / 对象引用（托管引用指的是堆上的对象，不是帧），
    /// 或是全部字段按元数据递归都属于上述非帧地址类别的值类型（如 <c>ConfiguredTaskAwaiter</c>、<c>UniTask.Awaiter</c>）。
    /// 含 64 位整数（可能是 IntPtr）、指针、按引用返回、或字段信息不全的值类型一律保守返回 false。
    /// </summary>
    private bool ResultIsNotAnAddress(TypeConstraint? returned, string register)
    {
        if (returned is null or TypeConstraint.Unknown or TypeConstraint.Conflict)
        {
            return false;
        }

        var role = CallResultRoles.Of(returned, register, abi ?? lookup as IAbiLayoutClassifier, _abiDesc);
        return role.Kind switch
        {
            ResultRoleKind.None => true,
            ResultRoleKind.Whole => returned is TypeConstraint.Float
                or TypeConstraint.ManagedReference
                || (returned is TypeConstraint.Integer { Width: var iw } && iw < PointerBits)
                || (returned is TypeConstraint.Enum { Underlying.Width: var ew } && ew < PointerBits)
                || (returned is TypeConstraint.ManagedValue { Type: var wholeType } && ValueContainsNoNativeAddress(wholeType, 0)),
            ResultRoleKind.Word => returned is TypeConstraint.ManagedValue { Type: var wordType } && ValueContainsNoNativeAddress(wordType, 0),
            ResultRoleKind.Element => true,
            _ => false
        };
    }

    private bool ValueContainsNoNativeAddress(TypeKey valueType, int depth)
    {
        if (depth >= 6
            || valueType.Namespace == "System" && valueType.Name is "IntPtr" or "UIntPtr" or "Int64" or "UInt64"
            || lookup.IsValueType(valueType, _context) is not true
            || lookup.CompleteUnboxedInstanceFields(valueType, _context) is not { } fields)
        {
            return false;
        }

        foreach (var (_, field) in fields)
        {
            var safe = field.Type switch
            {
                TypeConstraint.ManagedReference => true,
                TypeConstraint.Float => true,
                TypeConstraint.Integer { Width: var iw } when iw < PointerBits => true,
                TypeConstraint.Enum { Underlying.Width: var ew } when ew < PointerBits => true,
                TypeConstraint.ManagedValue { Type: var nested } => ValueContainsNoNativeAddress(nested, depth + 1),
                _ => false
            };
            if (!safe)
            {
                return false;
            }
        }

        return true;
    }

    private (FrameCallEffect Effect, int Size)? ResolvedEffect(SsaOperation call, int input, SemanticExpression.Call node)
    {
        if (CallSlots.Registers(call) is not { } slots
            || input < 0
            || input >= slots.Length)
        {
            return null;
        }

        var slot = slots[input];
        var returned = node.InstanceValueReturn is { } instance ? new TypeConstraint.ManagedValue(instance, node.Evidence) : node.Type;
        if (_abiDesc.Architecture != TargetArchitecture.Arm64)
        {
            if (node.Method is not { } portableMethod
                || FullySharedGenericAbi.IsFullySharedGenericMethod(portableMethod)
                || node.ParameterTypes.IsDefault
                || node.ParameterTypes.Length != node.Arguments.Length
                || returned is TypeConstraint.Unknown or TypeConstraint.Conflict
                || node.ParameterTypes.Any(type => type is TypeConstraint.Unknown or TypeConstraint.Conflict))
            {
                return null;
            }

            return TryPortableRegisterParamEffect(call, slot, node.Receiver is null, returned, portableMethod, node.ParameterTypes, offset: 0);
        }
        if (IsDedicatedIndirectReturnSlot(slot))
        {
            return returned is TypeConstraint.ManagedValue result && IndirectReturnSize(result) is { } size ? (FrameCallEffect.Defines, size) : null;
        }

        if (node.Method is not { } method
            || FullySharedGenericAbi.IsFullySharedGenericMethod(method)
            || node.ParameterTypes.IsDefault
            || node.ParameterTypes.Length != node.Arguments.Length
            || returned is TypeConstraint.Unknown or TypeConstraint.Conflict
            || node.ParameterTypes.Any(type => type is TypeConstraint.Unknown or TypeConstraint.Conflict))
        {
            if (s_traceEffects)
            {
                Console.Error.WriteLine(
                    $"[frame-model-callee] 0x{OriginFacts.CallAddress(call) ?? 0:X} {slot} 语义层 {node.DisplayName} 答不出："
                    + (node.Method is not { } named ? "没有方法" : FullySharedGenericAbi.IsFullySharedGenericMethod(named) ? "完全共享的被调方"
                        : node.ParameterTypes.IsDefault ? "没有形参类型" : node.ParameterTypes.Length != node.Arguments.Length ? $"形参 {node.ParameterTypes.Length} ≠ 实参 {node.Arguments.Length}"
                        : "返回 / 形参类型不明"));
            }

            return null;
        }

        // 值类型实例方法的 this 在首参；System.Enum / System.ValueType / System.Object 的直接方法收到的帧地址是 Il2CppFakeBox<T>。
        if (node.Receiver is not null && IntArgSlotIndex(slot) == 0)
        {
            if (lookup.IsValueType(method.DeclaringType, _context) is true
                && lookup.UnboxedInstanceSize(method.DeclaringType, _context) is { } own and > 0)
            {
                return CallMayRetainByRefAddress(method.DeclaringType, returned, node.ParameterTypes)
                    ? null
                    : (FrameCallEffect.MayWrite, own);
            }

            return FakeBoxReceiverEffect(call, method, offset: 0) is { } fake
                ? (fake.Effect, FrameContents.UnknownExtent)
                : null;
        }

        var locations = IncomingStackArgumentFolding.ParameterLocations(
            node.Receiver is null,
            returned,
            [.. node.ParameterTypes.Select((type, index) => (index, "p" + index, type))],
            abi ?? lookup as IAbiLayoutClassifier);
        foreach (var (index, location) in locations)
        {
            if (location.Registers.IsDefaultOrEmpty || !location.Registers.Contains(slot))
            {
                continue;
            }

            if (s_traceEffects)
            {
                Console.Error.WriteLine($"[frame-model-callee] 0x{OriginFacts.CallAddress(call) ?? 0:X} {slot} 语义层 {node.DisplayName} 第 {index} 个形参 {Semantics.SemanticDump.Type(node.ParameterTypes[index])}{(node.ParameterTypes[index] is TypeConstraint.ManagedValue { Type: var shown } ? $"<{string.Join(",", shown.Arguments.Select(argument => argument.Name))}> 大小={lookup.UnboxedInstanceSize(shown, _context)?.ToString() ?? "?"}" : string.Empty)} 位置={location.Kind}"
                    + $" 方法={method.DeclaringType.FullName}<{string.Join(",", method.DeclaringType.Arguments.Select(argument => argument.Name))}>::{method.Name}<{string.Join(",", method.Arguments.Select(argument => argument.FullName))}>"
                    + $" 按实例=[{string.Join(" | ", ((lookup as IMethodReturnTypeLookup)?.MethodParameterTypes(method) ?? (lookup as IMethodReturnTypeLookup)?.MethodParameterTypesInScope(method))?.Select(Semantics.SemanticDump.Type) ?? ["没有"])}]");
            }

            return node.ParameterTypes[index] switch
            {
                TypeConstraint.ManagedValue { Type: var passed } byValue
                    when (location.Kind == Disassembly.Aapcs64LocationKind.IndirectGeneralRegister
                            || location.Kind == Disassembly.Aapcs64LocationKind.GeneralRegisters && location.Registers.Length == 1 && PassedByAddress(byValue))
                        && lookup.UnboxedInstanceSize(passed, _context) is { } bytes and > 0 => (FrameCallEffect.Reads, bytes),
                TypeConstraint.ManagedByRef byReference =>
                    CallMayRetainByRefAddress(method.DeclaringType, returned, node.ParameterTypes)
                        ? null
                        : ByReference(byReference),
                _ => null
            };
        }

        return null;
    }

    /// <summary>
    /// 跨架构（x64 SysV/Win64、ARM32 AAPCS32）寄存器传参帧效应模型（Dimension 3）：
    /// 按目标 ABI 的 <see cref="TargetAbiSpec.IntArgumentRegisters"/> 逐槽对齐间接返回槽（sret）、<c>this</c> 与 <c>ref/out/in</c> 形参，
    /// 仅在每个前置形参占用固定单槽时才精确回答帧读写效应，绝不对复合值类型寄存器分配做猜测。
    /// </summary>
    private (FrameCallEffect Effect, int Size)? TryPortableRegisterParamEffect(
        SsaOperation call,
        string slot,
        bool isStatic,
        TypeConstraint returned,
        MethodKey method,
        ImmutableArray<TypeConstraint> parameterTypes,
        long offset)
    {
        if (IntArgSlotIndex(slot) is not { } slotIndex)
        {
            return null;
        }

        var classifier = abi ?? lookup as IAbiLayoutClassifier;
        var hasHiddenSretSlot0 = returned is TypeConstraint.ManagedValue retMv
            && classifier?.TryClassifyValueTypeReturn(retMv) is { } retLayout
            && Metadata.ValueTypeAbiLayout.For(_abiDesc.Abi).IsIndirectStructureReturn(retLayout);
        var nextIntSlot = 0;
        if (hasHiddenSretSlot0)
        {
            if (slotIndex == 0 && returned is TypeConstraint.ManagedValue sretMv && IndirectReturnSize(sretMv) is { } sretSize)
            {
                return (FrameCallEffect.Defines, sretSize);
            }

            nextIntSlot = 1;
        }

        if (!isStatic)
        {
            if (slotIndex == nextIntSlot)
            {
                if (lookup.IsValueType(method.DeclaringType, _context) is true
                    && lookup.UnboxedInstanceSize(method.DeclaringType, _context) is { } own and > 0)
                {
                    return CallMayRetainByRefAddress(method.DeclaringType, returned, parameterTypes)
                        ? null
                        : (FrameCallEffect.MayWrite, own);
                }

                return FakeBoxReceiverEffect(call, method, offset) is { } fake
                    ? (fake.Effect, FrameContents.UnknownExtent)
                    : null;
            }

            nextIntSlot++;
        }

        var isWin64 = _abiDesc.Abi == TargetAbi.Win64;
        foreach (var param in parameterTypes)
        {
            if (nextIntSlot >= _abiSpec.IntArgumentRegisters.Count)
            {
                return null;
            }

            if (param is TypeConstraint.Float)
            {
                // Win64 整型与浮点共享 4 槽位号；SysV x64 浮点走独立 XMM 寄存器，不占用整型槽；ARM32 软浮点/VFP 保守停止。
                if (isWin64)
                {
                    nextIntSlot++;
                    continue;
                }

                if (_abiDesc.Architecture == TargetArchitecture.X64)
                {
                    continue;
                }

                return null;
            }

            if (param is TypeConstraint.ManagedValue)
            {
                // 非 ARM64 值类型传参布局因大小/聚合规则变化，保守停止后续槽位映射。
                return null;
            }

            if (slotIndex == nextIntSlot)
            {
                return param is TypeConstraint.ManagedByRef byReference
                    && !CallMayRetainByRefAddress(method.DeclaringType, returned, parameterTypes)
                        ? ByReference(byReference)
                        : null;
            }

            nextIntSlot++;
        }

        return null;
    }

    /// <summary>这个方法的帧内容（按需算一次）。</summary>
    public FrameContents Frame => _frame ??= BuildFrame();

    private FrameContents? _frame;

    private bool _building;

    /// <summary>建基础帧期间定性帧读用的帧内容：第一遍没有（帧读说不清），核对时是刚算出来的那一份。</summary>
    private FrameContents? _resolver;

    /// <summary>建基础帧期间假设为 invoker 调用的那些间接调用和它们调的方法（还不知道的为空；见 <see cref="BuildFrame"/>）。</summary>
    private Dictionary<SsaOperation, MethodKey?>? _assumedInvokers;

    /// <summary>
    /// 基础帧：帧内容要问「这次调用对帧做什么」，其中 invoker 协议的认定（<see cref="InvokerOf"/>）要知道目标是从哪个 MethodInfo 上读出来的，
    /// 而那颗 MethodInfo 常是从帧上的溢出格读回的——又要问帧内容。按执行次序归纳来解这个环：
    /// 先假设每个「目标是某个根 + invoker_method 位移上读出来的」间接调用都守 invoker 协议，算出帧内容；再用这份帧内容把帧读换成存进去的值，
    /// 逐个核对那颗根确实定性成 MethodInfo。全都核对上 ⇒ 假设成立：执行中第一次这样的调用，它的目标只取决于它之前的帧，
    /// 而之前没有别的被假设的调用，所以它的认定不依赖假设；其后的每一次都只依赖已经成立的那些。有核对不上的就去掉再算，只减不增。
    /// 期间的定性用临时表（不带最终事实的结论不能留下）。
    /// </summary>
    private FrameContents BuildFrame()
    {
        FrameContents Run() => FrameContents.Run(
            facts,
            FrameEffect,
            StackArgumentBytes,
            IsNotPassed,
            ReturnsNoAddress,
            MemoryCall,
            InvokerArgument,
            LoadIsNotAFrameAddress);

        // 核对：用给定的帧内容解析帧读，哪些调用的目标确实是某个 MethodInfo 的 invoker、是哪个方法。
        Dictionary<SsaOperation, MethodKey?> Verify(IEnumerable<SsaOperation> candidates, FrameContents? contents)
        {
            ResetTypeState(contents, null);
            var verified = new Dictionary<SsaOperation, MethodKey?>(ReferenceEqualityComparer.Instance);
            foreach (var call in candidates)
            {
                if (InvokerOf(call) is var (_, method))
                {
                    verified[call] = method;
                }
            }

            return verified;
        }

        var savedTypes = _types;
        _building = true;
        try
        {
            // 起步：每个候选都按协议算，被调方法还不知道（字节数按「从地址往上」）。
            var assumed = new Dictionary<SsaOperation, MethodKey?>(ReferenceEqualityComparer.Instance);
            foreach (var call in InvokerCandidates())
            {
                assumed[call] = null;
            }

            for (var round = 0; ; round++)
            {
                // 起步那一轮方法都还不知道：按最常见的用法算（一列只读被指的值的指针）。这一轮的帧内容只用来认方法，不当结论——
                // 结论出自后面某一轮：那一轮里每个调用都按认出来的方法的真签名算，而且算出来的帧内容反过来核对得上这些认定。
                _optimisticInvokers = round == 0;
                ResetTypeState(null, assumed);
                var frame = Run();
                _optimisticInvokers = false;
                if (assumed.Count == 0)
                {
                    return Tightened(frame);
                }

                var verified = Verify(assumed.Keys, frame);
                if (round > 0 && verified.Count == assumed.Count && verified.All(pair => Equals(assumed[pair.Key], pair.Value)))
                {
                    return Tightened(frame);
                }

                // 核对不上的去掉、认出方法的带上方法（字节数由此定准）再算；几轮还不定就只留不靠帧读也认得出的那些。
                assumed = round < 4 ? verified : Verify(verified.Keys, null);
                if (round >= 4)
                {
                    ResetTypeState(null, assumed);
                    return Tightened(Run());
                }
            }
        }
        finally
        {
            _types = savedTypes;
            _frameStructs = null;
            _resolver = null;
            _assumedInvokers = null;
            _optimisticInvokers = false;
            _building = false;
        }
    }

    private void ResetTypeState(FrameContents? resolver, Dictionary<SsaOperation, MethodKey?>? assumedInvokers)
    {
        _types = new();
        _frameStructs = null;
        _resolver = resolver;
        _assumedInvokers = assumedInvokers;
    }

    /// <summary>
    /// 调用之后这颗结果寄存器里的东西不可能是地址（<see cref="FrameContents"/> 的 resultIsNotAnAddress）。
    /// 运行时 helper 按那个运行时操作的语义：新建 / 装箱出来的对象、转换过的对象引用都在托管堆上，类 / 方法 / RGCTX 指针指在元数据里，
    /// 判定类的结果是 bool，初始化 / 屏障 / 检查 / 抛出没有结果——哪一种都不是调用方帧上的地址，哪怕它收过一个帧地址（装箱的数据指针）。
    /// 拆箱（结果是指进对象里的指针，可空类型的还会写调用方给的缓冲）、字段数据、比较交换等不在此列。其余调用按解出来的返回类型。
    /// </summary>
    private bool ReturnsNoAddress(SsaOperation call, string register) =>
        helperOf?.Invoke(call) is { Operation: var operation }
            ? operation is RuntimeOperation.ObjectNew or RuntimeOperation.ArrayNew or RuntimeOperation.Box or RuntimeOperation.ExceptionNew
                or RuntimeOperation.IsInst or RuntimeOperation.CastClass
                or RuntimeOperation.ClassInit or RuntimeOperation.TypeInit or RuntimeOperation.MetadataInit or RuntimeOperation.Rgctx
                or RuntimeOperation.IsAssignableFrom
                or RuntimeOperation.WriteBarrier or RuntimeOperation.MemoryBarrier or RuntimeOperation.NullCheck or RuntimeOperation.ArrayStoreCheck
                or RuntimeOperation.Throw or RuntimeOperation.Terminate or RuntimeOperation.UnwindResume
            : ResultIsNotAnAddress(
                calls?.ResolveCall(facts.Method, call) is { CanRewrite: true, Value.ReturnType: { } declared }
                    ? declared
                    : IndirectDispatchSignature(call) is var (_, _, indirectReturn, _)
                        ? indirectReturn
                        : null,
                register);

    /// <summary>收紧最多试几轮（每轮整算一遍帧内容）；不定就用基础帧。</summary>
    private const int MaximumTightenings = 6;

    private static readonly bool s_noTighten = Environment.GetEnvironmentVariable("IL2CPP_NO_FRAME_TIGHTEN") == "1";

    /// <summary>
    /// 把基础帧收紧。基础帧里各次调用对帧的作用是在「帧读一概说不清」的前提下问出来的：字节数存在帧格里读回的 memcpy、类从溢出格读回的装箱……
    /// 都答不出，答不出就按「整段帧可能被改、地址流出」算，于是它后面（循环里也就是它自己前面）的帧读更说不清——自己把自己锁死。
    /// 这里找一份自洽的帧内容：各次调用的作用按这份帧内容解析帧读之后问出来，而按这些回答算出的帧内容正是它自己。
    /// 自洽即成立，理由与认 invoker 相同（按执行次序归纳）：执行中第一处与这份帧内容不符的事实，只取决于此前各次调用 / 写的作用，
    /// 而那些作用是用此前各点上（都还成立的）事实问出来的，所以是对的——矛盾。
    /// 起步用乐观的一份（答不出的都当「只在调用期间读一下」），只用来解析帧读、不当结论；之后每轮按上一轮的结果如实重问重算，
    /// 直到某一轮问过的每一句在它自己算出的帧内容下重问一遍都一字不差（按同样的回答再算一遍得到的就是它）。几轮不定就用基础帧。
    /// 基础帧里没有说不清的作用时不做（没有可收紧的）。在 <see cref="BuildFrame"/> 里调（定性用临时表，收尾由它做）。
    /// </summary>
    private FrameContents Tightened(FrameContents baseline)
    {
        if (s_noTighten || !baseline.HasUnclearEffects)
        {
            return baseline;
        }

        ResetTypeState(baseline, null);
        _optimisticInvokers = true;
        var ptrBytes = PointerSize;
        var resolver = FrameContents.Run(
            facts,
            (call, input, offset) => FrameEffect(call, input, offset) switch
            {
                null => (FrameCallEffect.Reads, 1),
                (var effect, FrameContents.UnknownExtent) => (effect == FrameCallEffect.ReadsPointers ? FrameCallEffect.Reads : effect, 1),
                var known => known
            },
            call => StackArgumentBytes(call) ?? 0,
            IsNotPassed,
            ReturnsNoAddress,
            call => MemoryCall(call) is { } shape ? shape with { Size = shape.Size ?? 0 } : (FrameMemoryCall?)null,
            (call, input, offset) => InvokerArgument(call, input, offset) ?? (FrameCallEffect.Reads, ptrBytes),
            LoadIsNotAFrameAddress);
        _optimisticInvokers = false;

        for (var round = 0; round < MaximumTightenings && resolver.IsUsable; round++)
        {
            ResetTypeState(resolver, null);
            var asked = new Dictionary<SsaOperation, Dictionary<(int Kind, int Input, long Offset, string Register), object?>>(ReferenceEqualityComparer.Instance);
            var askedLoads = new Dictionary<SsaOperation, (MemorySite Site, bool Result)>(ReferenceEqualityComparer.Instance);
            T Noted<T>(SsaOperation call, int kind, int input, long offset, string? register, Func<T> ask)
            {
                if (!asked.TryGetValue(call, out var answers))
                {
                    asked[call] = answers = [];
                }

                var key = (kind, input, offset, register ?? string.Empty);
                if (answers.TryGetValue(key, out var earlier))
                {
                    return (T)earlier!;
                }

                var answer = ask();
                answers[key] = answer;
                return answer;
            }

            bool NotedLoad(SsaOperation load, MemorySite site)
            {
                if (askedLoads.TryGetValue(load, out var earlier))
                {
                    return earlier.Result;
                }

                var answer = LoadIsNotAFrameAddress(load, site);
                askedLoads[load] = (site, answer);
                return answer;
            }

            var frame = FrameContents.Run(
                facts,
                (call, input, offset) => Noted(call, 0, input, offset, null, () => FrameEffect(call, input, offset)),
                call => Noted(call, 3, 0, 0, null, () => StackArgumentBytes(call)),
                (call, input) => Noted(call, 4, input, 0, null, () => IsNotPassed(call, input)),
                (call, register) => Noted(call, 5, 0, 0, register, () => ReturnsNoAddress(call, register)),
                call => Noted(call, 1, 0, 0, null, () => MemoryCall(call)),
                (call, input, offset) => Noted(call, 2, input, offset, null, () => InvokerArgument(call, input, offset)),
                NotedLoad);
            if (!frame.IsUsable)
            {
                break;
            }

            ResetTypeState(frame, null);
            var settled = asked.All(pair => pair.Value.All(query => Equals(
                query.Value,
                query.Key.Kind switch
                {
                    0 => (object?)FrameEffect(pair.Key, query.Key.Input, query.Key.Offset),
                    1 => MemoryCall(pair.Key),
                    2 => InvokerArgument(pair.Key, query.Key.Input, query.Key.Offset),
                    3 => StackArgumentBytes(pair.Key),
                    4 => IsNotPassed(pair.Key, query.Key.Input),
                    5 => ReturnsNoAddress(pair.Key, query.Key.Register),
                    _ => null
                })))
                && askedLoads.All(pair => LoadIsNotAFrameAddress(pair.Key, pair.Value.Site) == pair.Value.Result);
            if (s_traceEffects)
            {
                Console.Error.WriteLine($"[frame-model-tighten] 第 {round} 轮：问了 {asked.Sum(pair => pair.Value.Count)} 句，{(settled ? "自洽" : "与上一轮不同")}；说不清的作用 {(frame.HasUnclearEffects ? "还有" : "没有了")}");
                foreach (var (call, answers) in asked)
                {
                    foreach (var (query, answer) in answers)
                    {
                        if (query.Kind is 0 or 2 && answer is null || answer is ValueTuple<FrameCallEffect, int> { Item2: FrameContents.UnknownExtent } or FrameMemoryCall { Size: null })
                        {
                            Console.Error.WriteLine($"[frame-model-tighten]   答不出：0x{OriginFacts.CallAddress(call) ?? 0:X} {(query.Kind switch { 0 => "作用", 1 => "搬内存", _ => "指针列" })} 输入 {query.Input}（{(CallSlots.Registers(call) is { } slots && query.Input < slots.Length ? slots[query.Input] : "?")}）帧{query.Offset} = {answer ?? "空"}");
                            if (answer is FrameMemoryCall
                                && _abiSpec.IntArgumentRegisters.Count >= 3
                                && CallSlots.Registers(call) is { } registers
                                && FindRegisterSlot(registers, _abiDesc, _abiSpec.IntArgumentRegisters[2]) is >= 0 and var count
                                && count < call.Inputs.Length)
                            {
                                var raw = facts.FormOf(call.Inputs[count]);
                                Console.Error.WriteLine($"[frame-model-tighten]     字节数 = {raw} → {frame.Resolve(raw)}");
                                if (raw.TrySingleRoot(out var read, out _) && read.Kind == OriginRootKind.Memory && facts.LoadOf(read.Value) is { } site && frame.AccessOf(site.Operation) is { } lanes)
                                {
                                    foreach (var (start, end) in lanes)
                                    {
                                        Console.Error.WriteLine($"[frame-model-tighten]     读 [{start},{end}) 到达：{string.Join(" | ", frame.ReachingAt(site.Operation, start, end).Select(definition => $"{definition.Kind}@0x{(definition.Operation is { } writer ? OriginFacts.CallAddress(writer) ?? 0 : 0):X}[{definition.Start},{definition.End})"))}");
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if (settled)
            {
                return frame;
            }

            resolver = frame;
        }

        return baseline;
    }

    /// <summary>目标是「某个根 + invoker_method 位移」上读出来的间接调用（那个根是不是 MethodInfo 另行核对）。</summary>
    private HashSet<SsaOperation> InvokerCandidates()
    {
        var result = new HashSet<SsaOperation>(ReferenceEqualityComparer.Instance);
        if (runtime?.RuntimeLayout?.MethodInfoInvoke is not { } layout)
        {
            return result;
        }

        foreach (var call in facts.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (call.Opcode is MachineOpcode.Call or MachineOpcode.TailCall
                && CallSlots.TargetInput(call) is { } target
                && facts.FormOf(call.Inputs[target]).TrySingleRoot(out var pointer, out var displacement)
                && displacement == 0
                && pointer.Kind == OriginRootKind.Memory
                && facts.LoadOf(pointer.Value) is { } site
                && site.Address.Width == PointerBits
                && site.Address.Terms.Count > 0
                && facts.Classify(site.Address) is { Kind: AddressKind.Rooted, Offset: var member }
                && member + LaneOffset(site, pointer.Value) == layout.InvokerMethod)
            {
                result.Add(call);
            }
        }

        return result;
    }

    /// <summary>形参（-1 是 this）入口时所在的那颗 SSA 值。</summary>
    public SsaValueId? EntryValueOf(int parameterIndex) =>
        parameterIndex < 0
            ? model.ReceiverValue
            : model.Parameters.FirstOrDefault(parameter => parameter.Index == parameterIndex)?.SourceValue;

    /// <summary>
    /// 根是哪个形参：入口寄存器直接对应的那个；或从入口栈上它的家里整颗读出来的那颗值（间接传的大结构体读出来的是副本地址，仍是这个形参）。不是形参为空。
    /// </summary>
    public SemanticParameterModel? ParameterOf(OriginRoot root) =>
        root.Kind switch
        {
            OriginRootKind.Entry => model.Parameters.FirstOrDefault(parameter => parameter.SourceValue == root.Value),
            OriginRootKind.Memory when StackHomeOf(root) is var (parameter, _) => parameter,
            _ => null
        };

    /// <summary>读出这颗值的访存（含成对读 <c>ldp</c> 里的单路）正好整颗读一个栈传形参的家（位移 0、宽度等于家的大小）：那个形参，和家里放的是不是副本地址。</summary>
    private (SemanticParameterModel Parameter, bool Indirect)? StackHomeOf(OriginRoot root)
    {
        if (facts.LoadOf(root.Value) is not { Values.Length: >= 1 } site
            || site.Size <= 0
            || site.Size % site.Values.Length != 0)
        {
            return null;
        }

        var laneWidth = site.Size / site.Values.Length;
        var position = site.Values.Length == 1 ? 0 : site.Values.IndexOf(root.Value);
        if (position < 0)
        {
            return null;
        }

        var within = (long)position * laneWidth;
        return facts.Classify(site.Address) is { Kind: AddressKind.Frame, Offset: >= 0 and var offset }
            && StackHomeCovering(offset + within, laneWidth) is { Inner: 0 } home
            && home.Size == laneWidth
                ? (home.Parameter, home.Indirect)
                : null;
    }

    /// <summary>镜像地址 <paramref name="address"/> 上那一格装着什么（usage 槽里的类 / 方法 / 字段……）；不是这类格子给原因。</summary>
    public RootType CellAt(ulong address) => ImageCell(address);

    /// <summary>
    /// 这颗值是不是运行时自己的结构指针里「填好之后不为空」的那几种：类对象、对象的类、MethodInfo、虚表格与格里的方法、
    /// 类 / 方法的 RGCTX 表、静态存储块、字段表与 FieldInfo。libil2cpp 的不变量：它们由运行时在初始化时填好，此后不为空也不再变。
    /// C# 里没有这种值，源码不可能拿它判空；机器码里对它判空只有一种用途——懒初始化的守卫（没填过就调运行时去填，两条路之后的状态相同），
    /// 程序稳定运行时走的是「已填好」那一条。指向值类型值的指针（ref）、typeof 的句柄、镜像地址、接口位移是数据，不在此列。
    /// </summary>
    public bool IsEstablishedPointer(SsaValueId value) =>
        Through(facts.FormOf(value)).TrySingleRoot(out var root, out var offset)
        && offset == 0
        && TypeOf(root).Runtime is RuntimeKind.Klass or RuntimeKind.ObjectKlass or RuntimeKind.Method or RuntimeKind.VirtualMethod
            or RuntimeKind.InvokeData or RuntimeKind.ClassRgctx or RuntimeKind.MethodRgctx or RuntimeKind.StaticStorage
            or RuntimeKind.FieldTable or RuntimeKind.Field;

    /// <summary>
    /// 这颗值是指进运行时结构里的指针（类对象、MethodInfo、RGCTX 表、静态存储块……）时，给出它的来历描述
    /// （根按读它的地址展开：同一处读两次是同一段描述）；不是为空。线性形里系数为 1 的根有一颗定性成运行时结构的就是。
    /// C# 里没有这种值：它只能是程序文本（类型名、方法名、成员名）的一部分。指向一颗值类型值的指针（ref）、typeof 的句柄、
    /// 镜像里的地址（装着句柄 / 字面量 / 普通数据的格子——里面是什么由那一格定）是数据或另有判定，不在此列。
    /// </summary>
    public string? RuntimePointerKey(SsaValueId value)
    {
        var form = Through(facts.FormOf(value));
        foreach (var (root, coefficient) in form.Terms)
        {
            if (coefficient == 1
                && TypeOf(root).Runtime is { } kind
                && kind is not (RuntimeKind.ValuePointer or RuntimeKind.TypeHandle or RuntimeKind.ImagePointer))
            {
                return Provenance(form, 6);
            }
        }

        return null;
    }

    /// <summary>
    /// 线性形的来历描述：读出来的值写成 <c>[读它的地址]</c>，汇合的各路是同一段描述时就是那段描述
    /// （两条臂各读一次 <c>klass-&gt;rgctx_data</c> 再汇合，汇出来的还是那颗指针——不是两样东西）。往里最多 <paramref name="depth"/> 层。
    /// </summary>
    private string Provenance(LinearForm form, int depth)
    {
        var parts = new List<string>();
        foreach (var (root, coefficient) in form.Terms)
        {
            var text = Provenance(root, depth);
            parts.Add(coefficient == 1 ? text : coefficient.ToString(System.Globalization.CultureInfo.InvariantCulture) + "*" + text);
        }

        if (form.Constant != 0 || parts.Count == 0)
        {
            parts.Add("0x" + form.Constant.ToString("X", System.Globalization.CultureInfo.InvariantCulture));
        }

        return string.Join(" + ", parts);
    }

    private string Provenance(OriginRoot root, int depth)
    {
        switch (root.Kind)
        {
            case OriginRootKind.Memory when depth > 0 && facts.LoadOf(root.Value) is { } site:
                return "[" + Provenance(Through(site.Address), depth - 1) + "]";
            case OriginRootKind.Phi when depth > 0 && facts.DefinitionOf(root.Value) is var (merge, _):
            {
                string? same = null;
                foreach (var input in merge.PhiInputs)
                {
                    if (input.Value == root.Value)
                    {
                        continue;
                    }

                    var arm = Provenance(Through(facts.FormOf(input.Value)), depth - 1);
                    if (same is not null && same != arm)
                    {
                        return $"φ({root.Value})";
                    }

                    same = arm;
                }

                return same ?? $"φ({root.Value})";
            }

            default:
                return facts.Describe(LinearForm.Root(root, PointerBits), 0);
        }
    }

    /// <summary>
    /// 调用的第 <paramref name="input"/> 个输入是不是被调方签名里的接收者 / 形参、而且这次调用有返回值（调用点的事实解出了目标与签名的才答是）：
    /// 那颗结果是拿这颗实参算出来的。提升时调用把每颗传参寄存器都列成输入——上一次调用留在寄存器里的不是实参，按签名才分得出。
    /// </summary>
    public bool ResultDependsOnArgument(SsaOperation call, int input) =>
        calls?.ResolveCall(facts.Method, call) is { CanRewrite: true, Value: var target }
        && target.ReturnType is { } returned and not TypeConstraint.Unknown and not TypeConstraint.Conflict
        && !IsVoid(returned)
        && (target.ReceiverInputIndex == input || !target.ArgumentInputIndices.IsDefault && target.ArgumentInputIndices.Contains(input));

    /// <summary>
    /// 调用的第 <paramref name="input"/> 个输入是不是真交给被调方的实参。提升时调用把每颗传参寄存器（x0–x7、v0–v7、x8）都列成输入，
    /// 上一次调用留在里面的残值也在其中；拿「这颗值被用到了」当证据的地方要分清：
    /// 运行时 helper 的实参表是那条 IL 指令的操作数表（按它的元数 / 映射）；直接调用按被调方入口读哪几颗寄存器；
    /// 调用点的事实解出了签名的按接收者 / 形参，外加它们之后的那颗通用寄存器（隐藏的 MethodInfo*）；
    /// 都答不出的（没解出的间接调用）不拿它当证据。输入与寄存器布局对不上时当它是。
    /// </summary>
    public bool IsRealArgument(SsaOperation call, int input)
    {
        if (CallSlots.Registers(call) is not { } slots || input < 0 || input >= slots.Length)
        {
            return true;
        }

        var slot = slots[input];
        var general = IntArgSlotIndex(slot) ?? -1;
        if (helperOf?.Invoke(call) is { } helper)
        {
            // 0 参辅助（如 MemoryBarrier、ReadMemoryBarrier、raise_null_reference_exception、raise_index_out_of_range_exception）
            // 绝不把残留的 caller-saved x0/x1 误判为真用实参，避免冷抛异常汇合块上伪 φ 触发无意义拆尾。
            if (helper.Operation is RuntimeOperation.MemoryBarrier or RuntimeOperation.ReadMemoryBarrier)
            {
                return false;
            }

            if (helper.Operation is RuntimeOperation.Throw or RuntimeOperation.ExceptionNew
                && CallSlots.DirectTarget(call) is { } helperTarget
                && entryUses?.EntryUse(helperTarget) is { } helperUse)
            {
                return helperUse.Reads(slot);
            }

            // helper 的操作数表是那条 IL 指令的操作数表，不是被调函数的形参表：`unbox T` 的类在第二实参里（前面内联的类检查留下的），
            // 哪怕被调的 Object::Unbox 只收一个对象。按运行时操作的 IL 元数算；helper 自己的元数 / 映射说得更多时照它。
            var operands = helper.Operation switch
            {
                RuntimeOperation.Throw or RuntimeOperation.ExceptionNew => helper.ArgumentCount ?? 0,
                RuntimeOperation.Unbox or RuntimeOperation.CastClass or RuntimeOperation.IsInst or RuntimeOperation.Box
                    or RuntimeOperation.ArrayNew or RuntimeOperation.IsAssignableFrom or RuntimeOperation.Exchange
                    or RuntimeOperation.ArrayElementLoad or RuntimeOperation.GenericVirtualMethodLookup => 2,
                RuntimeOperation.ObjectNew or RuntimeOperation.ClassInit or RuntimeOperation.TypeInit or RuntimeOperation.MetadataInit
                    or RuntimeOperation.NullCheck or RuntimeOperation.Terminate or RuntimeOperation.UnwindResume => 1,
                RuntimeOperation.WriteBarrier or RuntimeOperation.CompareExchange or RuntimeOperation.Rgctx or RuntimeOperation.FieldData => 3,
                _ => 2
            };
            operands = Math.Max(
                operands,
                Math.Max(helper.ArgumentCount ?? 0, helper.ArgumentMap.IsDefaultOrEmpty ? 0 : Math.Max(helper.ArgumentMap.Max() + 1, helper.ArgumentMap.Length)));
            return general >= 0 && general < Math.Min(_abiSpec.IntArgumentRegisters.Count, operands);
        }

        if (CallSlots.DirectTarget(call) is { } direct && entryUses?.EntryUse(direct) is { } use)
        {
            return use.Reads(slot);
        }

        if (calls?.ResolveCall(facts.Method, call) is { CanRewrite: true, Value: var target })
        {
            var listed = target.ArgumentInputIndices.IsDefault ? [] : target.ArgumentInputIndices;
            if (target.ReceiverInputIndex == input || listed.Contains(input))
            {
                return true;
            }

            // 签名里最后一颗通用寄存器之后的那一颗：隐藏的 MethodInfo*。
            var last = listed
                .Append(target.ReceiverInputIndex ?? -1)
                .Where(index => index >= 0 && index < slots.Length && IntArgSlotIndex(slots[index]) is not null && !IsDedicatedIndirectReturnSlot(slots[index]))
                .DefaultIfEmpty(-1)
                .Max();
            return general >= 0 && input == last + 1;
        }

        return CallSlots.DirectTarget(call) is not null;
    }

    /// <summary>这个方法有返回值（按签名）：<c>ret</c> 上列着的结果寄存器里是它的返回值，不是残值。</summary>
    public bool ReturnsValue => !IsVoid(model.ReturnType);

    private static bool IsVoid(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } };

    /// <summary>这次调用的被调方是运行时 helper（按被调地址认定的 libil2cpp 函数）。</summary>
    public bool IsRuntimeHelper(SsaOperation call) => helperOf?.Invoke(call) is not null;

    /// <summary>这次调用的被调方后面的层认得：运行时 helper，或者解得出签名的托管方法。认不得的是一个说不清做什么的原生函数。</summary>
    public bool IsKnownCallee(SsaOperation call) =>
        helperOf?.Invoke(call) is not null || calls?.ResolveCall(facts.Method, call) is { CanRewrite: true };

    /// <summary>这次调用是分配一颗新对象 / 新数组的运行时 helper（按被调地址认定）。</summary>
    public bool IsAllocation(SsaOperation call) =>
        helperOf?.Invoke(call) is { Operation: RuntimeOperation.ObjectNew or RuntimeOperation.ArrayNew };

    /// <summary>
    /// 被调方的机器码证明它把入口 x0 原样交回的调用（类初始化 <c>klass = InitClass(klass)</c>）：交进去的那颗值。不是这种调用为空。
    /// </summary>
    public SsaValueId? ReturnedArgument(SsaOperation call) =>
        runtime is not null
        && _abiSpec.IntArgumentRegisters.Count > 0
        && OriginFacts.CallAddress(call) is { } site
        && runtime.CallReturnsFirstArgument(site)
        && CallSlots.Registers(call) is { } slots
        && FindRegisterSlot(slots, _abiDesc, _abiSpec.IntArgumentRegisters[0]) is >= 0 and var first
        && first < call.Inputs.Length
            ? call.Inputs[first]
            : null;

    /// <summary>镜像地址上那一格装着什么：usage 槽里的运行时对象、il2cpp_defaults 的类、GOT 重定位填出的目标地址。</summary>
    private RootType ImageCell(ulong address)
    {
        if (runtime is null)
        {
            return RootType.Unknown("via:image");
        }

        if (runtime.UsageSlot(address) is { } usage)
        {
            return FromRuntimeObject(usage);
        }

        if (runtime.DefaultsAddress is { } defaults
            && runtime.RuntimeLayout is { DefaultsSize: { } size } layout
            && address >= defaults
            && address < defaults + (ulong)size)
        {
            return (layout.DefaultsInitClasses ?? layout.DefaultsClasses)?.TryGetValue((long)(address - defaults), out var type) == true
                ? RootType.OfRuntime(RuntimeKind.Klass, type)
                : RootType.Unknown("via:il2cpp-defaults");
        }

        return runtime.TryRelocationTarget(address, out var target)
            ? RootType.OfRuntime(RuntimeKind.ImagePointer, address: target)
            : RootType.Unknown("via:image-data");
    }

    private static RootType FromRuntimeObject(RuntimeObject item) => item.Kind switch
    {
        RuntimeObjectKind.Klass when item.Binding.Type is { } type => RootType.OfRuntime(RuntimeKind.Klass, type),
        RuntimeObjectKind.TypeHandle when item.Binding.Type is { } type => RootType.OfRuntime(RuntimeKind.TypeHandle, type),
        RuntimeObjectKind.Method when item.Binding.Method is { } method => RootType.OfRuntime(RuntimeKind.Method, method: method),
        RuntimeObjectKind.Field => RootType.OfRuntime(RuntimeKind.Field),
        RuntimeObjectKind.String => RootType.Of(new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "String"), Evidence.EvidenceSet.Empty)),
        _ => RootType.Unknown("runtime:unbound-" + item.Kind)
    };

    /// <summary>
    /// 运行时结构里位移 <paramref name="offset"/> 上那一格装着什么（libil2cpp 的结构布局，位移来自画像）：
    /// <c>klass-&gt;static_fields</c> / <c>rgctx_data</c>，<c>method-&gt;klass</c> / <c>rgctx_data</c>，RGCTX 表项，镜像地址再往里读。
    /// </summary>
    private RootType RuntimeMember(RootType owner, long offset, OriginRoot? ownerRoot = null)
    {
        if (runtime?.RuntimeLayout is not { } layout)
        {
            return RootType.Unknown("runtime-layout-missing");
        }

        switch (owner.Runtime)
        {
            case RuntimeKind.ImagePointer:
                return ImageCell(unchecked(owner.Address + (ulong)offset));
            case RuntimeKind.Klass when owner.Subject is { } type:
                if (offset == layout.StaticFields)
                {
                    return RootType.OfRuntime(RuntimeKind.StaticStorage, type);
                }

                if (offset == layout.ClassFields)
                {
                    return RootType.OfRuntime(RuntimeKind.FieldTable, type);
                }

                return offset == layout.ClassRgctxData
                    ? RootType.OfRuntime(RuntimeKind.ClassRgctx, type)
                    : RootType.Unknown($"klass-member:{offset}");
            case RuntimeKind.ObjectKlass when ownerRoot is { } anchor
                                              && layout.InterfaceDispatch is { InterfaceOffsets: var pairs }
                                              && offset == pairs:
                // klass->interfaceOffsets：这个对象的类的接口位移表的表头。
                return RootType.OfRuntime(RuntimeKind.InterfaceOffsets, anchor: anchor);
            case RuntimeKind.InvokeData when owner.Method is { } declared:
                return offset == (layout.Structures?.Find("VirtualInvokeData")?.Member("method")?.Offset ?? layout.PointerSize)
                    ? RootType.OfRuntime(RuntimeKind.VirtualMethod, method: declared)
                    : RootType.Unknown($"invoke-data-member:{offset}");
            case RuntimeKind.ObjectKlass when owner.Subject is { } receiver
                                              && DispatchLayout() is { Table: var table, EntrySize: var entrySize and > 0, MethodMember: var holds }
                                              && offset >= table:
            {
                // 虚表一格是 VirtualInvokeData { methodPtr, method }：槽号按静态类型的虚表数（派生类的虚表以基类的为前缀）。
                var inner = (offset - table) % entrySize;
                return inner == holds && virtualMethodAt?.Invoke(receiver, (int)((offset - table) / entrySize)) is { } slotted
                    ? RootType.OfRuntime(RuntimeKind.VirtualMethod, method: slotted)
                    : RootType.Unknown($"vtable-member:{offset}");
            }

            case RuntimeKind.FieldTable when owner.Subject is { } declaring
                                             && offset >= 0
                                             && layout.FieldInfoSize is { } entry and > 0
                                             && layout.Structures?.Find("FieldInfo")?.Member("parent") is { } parent:
                // FieldInfo.parent：字段所在的类，就是这张表的主人。
                return offset % entry == parent.Offset
                    ? RootType.OfRuntime(RuntimeKind.Klass, declaring)
                    : RootType.Unknown($"field-member:{offset % entry}");
            case RuntimeKind.Method when owner.Method is { } method:
                if (offset == layout.MethodInfoKlass)
                {
                    // 本方法自己的类按定义视图写（共享体键上的实参是占位）。
                    var declaring = method.DeclaringType;
                    return RootType.OfRuntime(RuntimeKind.Klass, method.Equals(facts.Method.Method) ? runtime.OwnClassView(declaring) ?? declaring : declaring);
                }

                return offset == layout.MethodInfoRgctxData
                    ? RootType.OfRuntime(RuntimeKind.MethodRgctx, method: method)
                    : RootType.Unknown($"method-member:{offset}");
            case RuntimeKind.ClassRgctx when owner.Subject is { } owning && offset >= 0 && offset % layout.PointerSize == 0:
                return runtime.ClassRgctxEntry(owning, (int)(offset / layout.PointerSize)) is { } classEntry
                    ? FromRuntimeObject(classEntry)
                    : RootType.Unknown("rgctx-entry-missing");
            case RuntimeKind.MethodRgctx when owner.Method is { } generic && offset >= 0 && offset % layout.PointerSize == 0:
                return runtime.MethodRgctxEntry(generic, (int)(offset / layout.PointerSize)) is { } methodEntry
                    ? FromRuntimeObject(methodEntry)
                    : RootType.Unknown("rgctx-entry-missing");
            case RuntimeKind.StaticStorage when owner.Subject is { } holder:
                return runtime.StaticFieldAt(holder, offset, _context) is { } field
                    ? RootType.Of(field.Type)
                    : RootType.Unknown("static-field-missing");
            default:
                return RootType.Unknown($"runtime-member:{owner.Runtime}");
        }
    }

    private RootType Compute(OriginRoot root)
    {
        switch (root.Kind)
        {
            case OriginRootKind.Entry:
                if (model.ReceiverValue == root.Value)
                {
                    // 非托管原生函数（<native>::sub_*，例如 Clang 描出的 FinallyHelper::~FinallyHelper）的 x0 是任意 C++ 指针
                    // （偏移 0 是 m_Exception 而非 Il2CppObject::klass）：绝不能按托管对象引用定性，否则 [x0 + 0] 会被误认成
                    // 永不为空的 ObjectKlass，导致 RuntimeSpecializer 把 `if (m_Exception != null) throw; else return;` 错折成恒抛。
                    if (string.IsNullOrEmpty(_context.Assembly)
                        && string.IsNullOrEmpty(_context.Namespace)
                        && _context.Name == "<native>")
                    {
                        return RootType.Unknown("entry:native-receiver");
                    }

                    // 值类型实例方法的 this 是指向未装箱值的指针；类方法的 this 是对象引用。
                    return lookup.IsValueType(_context, _context) is true
                        ? RootType.OfRuntime(RuntimeKind.ValuePointer, _context)
                        : RootType.Of(new TypeConstraint.ManagedReference(_context, Evidence.EvidenceSet.Empty));
                }

                foreach (var parameter in model.Parameters)
                {
                    if (parameter.SourceValue != root.Value)
                    {
                        continue;
                    }

                    // ref / out / in：寄存器里是被指存储的地址。按值的大结构体（> 16 字节、非 HFA）按 AAPCS64 交的是调用方那份拷贝的地址。
                    return parameter.Type switch
                    {
                        TypeConstraint.ManagedByRef { Type: { } pointee } when lookup.IsValueType(pointee, _context) is true =>
                            RootType.OfRuntime(RuntimeKind.ValuePointer, pointee),
                        TypeConstraint.ManagedValue { Type: var passed } value when PassedByAddress(value) =>
                            RootType.OfRuntime(RuntimeKind.ValuePointer, passed),
                        _ => RootType.Of(parameter.Type)
                    };
                }

                // il2cpp 每个托管方法末尾那个隐藏的 `const MethodInfo* method`：本方法自己的 MethodInfo。
                if (model.RuntimeMethodValue == root.Value)
                {
                    return RootType.OfRuntime(RuntimeKind.Method, method: facts.Method.Method);
                }

                return RootType.Unknown(
                    model.StructureReturnValue == root.Value || model.SharedGenericReturnValue == root.Value ? "root:return-buffer"
                    : "root:entry-register");

            case OriginRootKind.Memory:
            {
                if (facts.LoadOf(root.Value) is not { } site)
                {
                    return RootType.Unknown("root:memory-without-site");
                }

                // 成对读（ldp）的第二颗在基址之后一个元素宽处：每颗值按自己的位移定性。
                var within = site.Values.Length > 1 && site.Values.IndexOf(root.Value) is var position and > 0
                    ? (long)position * (site.Size / site.Values.Length)
                    : 0L;
                var address = facts.Classify(site.Address);
                if (address.Kind == AddressKind.Image)
                {
                    // 镜像里的一格：usage 槽、il2cpp_defaults、GOT。由重定位与 global-metadata 定，与读法无关。
                    var cell = ImageCell(unchecked((ulong)(address.Offset + within)));
                    if (cell.IsKnown || usages is null)
                    {
                        return cell;
                    }

                    // 没有运行时结构事实时退到按运算的 usage 解析（字面量有托管类型，别的如实报类别）。
                    return usages.ResolveUsage(facts.Method, site.Operation) is { CanRewrite: true } usage
                        ? usage.Value.Kind == MetadataUsageKind.StringLiteral
                            ? RootType.Of(new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "String"), Evidence.EvidenceSet.Empty))
                            : RootType.Unknown("runtime:" + usage.Value.Kind + (usage.Value.IsSlotAddress ? "-slot" : string.Empty))
                        : cell;
                }

                // 入口栈上的隐藏实参（用户实参占满了寄存器时 `MethodInfo*` / `il2cppRetVal` 接在栈传形参后面）：
                // 单路读 `ldr` 与成对读 `ldp` 的每一路均按各自位移 `address.Offset + within` 精确匹配。
                var laneWidth = site.Values.Length > 0 && site.Size > 0 && site.Size % site.Values.Length == 0
                    ? site.Size / site.Values.Length
                    : 0;
                if (address.Kind == AddressKind.Frame && laneWidth == PointerSize)
                {
                    var at = address.Offset + within;
                    if (model.RuntimeMethodStackOffset == at)
                    {
                        return RootType.OfRuntime(RuntimeKind.Method, method: facts.Method.Method);
                    }

                    if (model.SharedGenericReturnStackOffset == at)
                    {
                        return RootType.Unknown("root:return-buffer");
                    }
                }

                // 入口栈上栈传形参的家：整颗读出来的就是那个形参——按值放的是它的值，间接传的（大于 16 字节的非 HFA 值类型）是调用方那份拷贝的地址。
                if (address.Kind == AddressKind.Frame && StackHomeOf(root) is var (stacked, indirect))
                {
                    return stacked.Type switch
                    {
                        TypeConstraint.ManagedValue { Type: var copied } when indirect => RootType.OfRuntime(RuntimeKind.ValuePointer, copied),
                        TypeConstraint.ManagedByRef { Type: { } pointee } when lookup.IsValueType(pointee, _context) is true =>
                            RootType.OfRuntime(RuntimeKind.ValuePointer, pointee),
                        _ when indirect => RootType.Unknown("via:indirect-stack-argument"),
                        _ => RootType.Of(stacked.Type)
                    };
                }

                // 从帧格整格读回的值就是存进去的那颗（唯一到达的存储）：定性照它的。
                // 若帧格由被调方经 sret / 值类型 this / byref 写满（例如 foreach 栈上驻留的 Enumerator，
                // `_current` 在 `MoveNext(ref enumerator)` 内部写入，调用方无标量 store），按无冲突的栈上结构体布局查该偏移处的字段类型。
                if (address.Kind == AddressKind.Frame)
                {
                    if (Through(LinearForm.Root(root, PointerBits)).TrySingleRoot(out var stored, out var moved) && moved == 0 && stored != root)
                    {
                        return TypeOf(stored);
                    }

                    var fieldWidth = laneWidth > 0 ? laneWidth : site.Size;
                    if (FrameStructFieldAt(address.Offset + within, fieldWidth) is { } frameField)
                    {
                        return frameField;
                    }

                    return RootType.Unknown("via:frame");
                }

                // 地址里从帧格读回的基址换成存进去的那颗之后再看。
                var through = Through(site.Address);
                address = facts.Classify(through);

                // 接口位移表 / 虚表里按下标算出来的一格（见 OriginTypes.InterfaceDispatch）。
                if (address.Kind is AddressKind.Rooted or AddressKind.Indexed && DispatchCell(site, through.Offset(within)) is { } dispatched)
                {
                    return dispatched;
                }
                if (address.Kind != AddressKind.Rooted)
                {
                    return RootType.Unknown(address.Kind switch
                    {
                        AddressKind.Frame => "via:frame",
                        AddressKind.StackRegion => "via:stack-region",
                        AddressKind.Indexed => "via:indexed",
                        _ => "via:unknown-address"
                    });
                }

                address = address with { Offset = address.Offset + within };
                var owner = TypeOf(address.Base);
                if (owner is { Runtime: RuntimeKind.ValuePointer, Subject: { } pointed })
                {
                    if (lookup.FindInstanceField(pointed, address.Offset, _context) is { } member)
                    {
                        return RootType.Of(member.Type);
                    }

                    if (address.Offset == 0
                        && laneWidth > 0
                        && (FactDbSemanticAdapters.IsPrimitiveValueType(pointed) || lookup.UnboxedInstanceSize(pointed, _context) == laneWidth))
                    {
                        return RootType.Of(new TypeConstraint.ManagedValue(pointed, Evidence.EvidenceSet.Empty));
                    }

                    return RootType.Unknown("via:value-field-missing");
                }

                // ref / out / in 指着一格存储（引用、值类型、或未指定具体类的泛型 T / 擦除引用）。
                if (owner.Type is TypeConstraint.ManagedByRef byRef && address.Offset == 0 && laneWidth > 0)
                {
                    if (byRef.Type is { Name.Length: > 0 } referent)
                    {
                        var isRef = IsReferenceHere(referent);
                        if (isRef is true && laneWidth == PointerSize)
                        {
                            return RootType.Of(new TypeConstraint.ManagedReference(referent, Evidence.EvidenceSet.Empty));
                        }

                        if (isRef is false)
                        {
                            if (lookup.FindInstanceField(referent, 0, _context) is { } f0)
                            {
                                return RootType.Of(f0.Type);
                            }

                            if (FactDbSemanticAdapters.IsPrimitiveValueType(referent) || lookup.UnboxedInstanceSize(referent, _context) == laneWidth)
                            {
                                return RootType.Of(new TypeConstraint.ManagedValue(referent, Evidence.EvidenceSet.Empty));
                            }
                        }
                        else if (isRef is null)
                        {
                            return RootType.Unknown("via:byref-generic");
                        }
                    }
                    else if (byRef.ErasedReference && laneWidth == PointerSize)
                    {
                        return RootType.Of(new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Object"), Evidence.EvidenceSet.Empty));
                    }
                }

                if (owner.Runtime is not null)
                {
                    return RuntimeMember(owner, address.Offset, address.Base);
                }

                if (owner.Object is not { } type)
                {
                    // 放在通用寄存器里的 ≤16 字节值类型（非 ValuePointer）：第 0 个寄存器字若是一个引用字段，
                    // 对它解引用读的是那颗引用所指对象的 klass（位移 0）或字段（位移 > 0），不是结构体自身的存储。
                    if (owner.Type is TypeConstraint.ManagedValue { Type: { } valueType }
                        && LeadingReferenceField(valueType) is { } leadingRef)
                    {
                        type = leadingRef;
                    }
                    else
                    {
                        return RootType.Unknown(owner.Reason ?? "via:base-not-object");
                    }
                }

                // 对象头的第一格是它的 klass（Il2CppObject 的布局；含成对读 `ldp` 第 0 路）。
                if (address.Offset == 0 && laneWidth == PointerSize)
                {
                    return RootType.OfRuntime(RuntimeKind.ObjectKlass, type);
                }

                return lookup.FindInstanceField(type, address.Offset, _context) is { } field
                    ? RootType.Of(field.Type)
                    : RootType.Unknown("via:field-missing");
            }

            case OriginRootKind.Phi:
            case OriginRootKind.Select:
            {
                if (facts.DefinitionOf(root.Value) is not var (operation, _))
                {
                    return RootType.Unknown("root:phi-without-definition");
                }

                var inputs = root.Kind == OriginRootKind.Phi
                    ? operation.PhiInputs.Select(input => input.Value)
                    : operation.Inputs.Skip(Math.Max(0, operation.Inputs.Length - 2));
                RootType? joined = null;
                // 环上的那几路每转一圈把指针挪多少：别的路定了性之后核对「挪了还是不是同一种东西」。
                List<long>? strides = null;
                foreach (var input in inputs)
                {
                    var form = facts.FormOf(input);
                    // 这一路是 null（常数 0）：对类型没有约束。
                    if (form.IsConstant && form.Constant == 0)
                    {
                        continue;
                    }

                    RootType arm;
                    if (!form.TrySingleRoot(out var inner, out var offset))
                    {
                        // 不止一个根：只有按下标算出来的「虚表里的一格」说得清（对象的类 +（接口起始槽号 + n）× 格宽）。
                        if (InvokeDataAt(Through(form)) is not (var slotted, 0))
                        {
                            return RootType.Unknown("root:phi-of-interior");
                        }

                        arm = RootType.OfRuntime(RuntimeKind.InvokeData, method: slotted);
                    }
                    else
                    {
                        arm = TypeOf(inner);
                        if (arm.Reason == "cycle")
                        {
                            (strides ??= []).Add(offset);
                            continue;
                        }

                        if (!arm.IsKnown)
                        {
                            return offset == 0 ? arm : RootType.Unknown("root:phi-of-interior");
                        }

                        if (Shifted(arm, offset) is not { } moved)
                        {
                            if (InvokeDataAt(Through(form)) is (var singleSlotted, 0))
                            {
                                arm = RootType.OfRuntime(RuntimeKind.InvokeData, method: singleSlotted);
                            }
                            else
                            {
                                return RootType.Unknown("root:phi-of-interior");
                            }
                        }
                        else
                        {
                            arm = moved;
                        }
                    }

                    if (joined is { } seen && !seen.SameAs(arm))
                    {
                        // 两个分支都是托管引用类型时，沿类型层次求公共基类（如 DerivedA + DerivedB -> Base），
                        // 不再一刀切退化为 root:phi-mixed。
                        if (seen.Object is { } leftType
                            && arm.Object is { } rightType
                            && lookup is FactDbSemanticAdapters hierarchy
                            && hierarchy.CommonSupertype([leftType, rightType]) is { } supertype)
                        {
                            joined = RootType.Of(new TypeConstraint.ManagedReference(supertype, Evidence.EvidenceSet.Empty));
                            continue;
                        }

                        return RootType.Unknown("root:phi-mixed");
                    }

                    joined = arm;
                }

                if (joined is not { } settled)
                {
                    return strides is not null && strides.Any(stride => stride != 0)
                        ? RootType.Unknown("root:phi-of-interior")
                        : RootType.Unknown("cycle");
                }

                return strides is null || strides.All(stride => Shifted(settled, stride) is { } kept && kept.SameAs(settled))
                    ? settled
                    : RootType.Unknown("root:phi-of-interior");
            }

            case OriginRootKind.Call:
            {
                var intReturnReg = _abiDesc.IntReturnRegister;
                var callOf = facts.CallOf(root.Value);

                // 被调方的机器码证明它把入口首参原样交回（类初始化 `klass = InitClass(klass)`）：结果就是交进去的那颗值，定性照它的。
                if (runtime is not null
                    && _abiSpec.IntArgumentRegisters.Count > 0
                    && callOf is { Call: var returning, Register: var retReg1 }
                    && string.Equals(retReg1, intReturnReg, StringComparison.OrdinalIgnoreCase)
                    && OriginFacts.CallAddress(returning) is { } site
                    && runtime.CallReturnsFirstArgument(site)
                    && CallSlots.Registers(returning) is { } slots
                    && FindRegisterSlot(slots, _abiDesc, _abiSpec.IntArgumentRegisters[0]) is >= 0 and var first
                    && first < returning.Inputs.Length)
                {
                    return facts.FormOf(returning.Inputs[first]).TrySingleRoot(out var passed, out var displacement) && displacement == 0
                        ? TypeOf(passed)
                        : RootType.Unknown("root:call-returns-interior");
                }

                // 运行时 helper 的结果（按被调地址认定的 libil2cpp 函数，它交回什么是那个函数的定义）：
                // 新分配的对象、转换 / 判型交回的引用，是类实参说的那个类的对象；拆箱交回的是指向未装箱值的 ValuePointer。
                if (callOf is { Call: var made, Register: var retReg2 }
                    && string.Equals(retReg2, intReturnReg, StringComparison.OrdinalIgnoreCase)
                    && helperOf?.Invoke(made) is { } helper)
                {
                    if (helper.Operation == RuntimeOperation.Box)
                    {
                        return RootType.Of(new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Object"), Evidence.EvidenceSet.Empty));
                    }

                    if (HelperClassArgument(made, helper) is { } helperClass)
                    {
                        if (helper.Operation is RuntimeOperation.ObjectNew or RuntimeOperation.CastClass or RuntimeOperation.IsInst)
                        {
                            return RootType.Of(new TypeConstraint.ManagedReference(helperClass, Evidence.EvidenceSet.Empty));
                        }

                        if (helper.Operation == RuntimeOperation.Unbox)
                        {
                            return RootType.OfRuntime(RuntimeKind.ValuePointer, helperClass);
                        }
                    }
                }

                // 元数据初始化 helper（<c>il2cpp_codegen_initialize_runtime_metadata(uintptr_t* slot)</c>）：把 usage 槽初始化好，交回槽里的那颗值——
                // 与从那个槽读出来的是同一种东西（冷路径上，比如 catch 块里，编译器不再读槽，直接用它的返回值）。
                if (callOf is { Call: var initializing, Register: var retReg3 }
                    && string.Equals(retReg3, intReturnReg, StringComparison.OrdinalIgnoreCase)
                    && helperOf?.Invoke(initializing) is { Operation: RuntimeOperation.MetadataInit } initializer
                    && CallSlots.Registers(initializing) is { } given
                    && (initializer.ArgumentMap.IsDefaultOrEmpty ? 0 : initializer.ArgumentMap[0]) is var initPos
                    && initPos >= 0
                    && initPos < _abiSpec.IntArgumentRegisters.Count
                    && FindRegisterSlot(given, _abiDesc, _abiSpec.IntArgumentRegisters[initPos]) is >= 0 and var slotInput
                    && slotInput < initializing.Inputs.Length)
                {
                    var slot = facts.Classify(Through(facts.FormOf(initializing.Inputs[slotInput])));
                    return slot.Kind switch
                    {
                        AddressKind.Image => ImageCell(unchecked((ulong)slot.Offset)),
                        AddressKind.Rooted => RuntimeMember(TypeOf(slot.Base), slot.Offset, slot.Base),
                        _ => RootType.Unknown("root:metadata-init-of-unknown-slot")
                    };
                }

                // 取虚方法的 helper（<c>il2cpp_object_get_virtual_method(obj, method)</c>）：交回的是 obj 的类在 method 那一槽上的覆写，
                // 与直接从虚表读出来的那颗同一种东西。
                if (callOf is { Call: var dispatching, Register: var retReg4 }
                    && string.Equals(retReg4, intReturnReg, StringComparison.OrdinalIgnoreCase)
                    && helperOf?.Invoke(dispatching) is { Operation: RuntimeOperation.Virtual }
                    && _abiSpec.IntArgumentRegisters.Count > 1
                    && CallSlots.Registers(dispatching) is { } handed
                    && FindRegisterSlot(handed, _abiDesc, _abiSpec.IntArgumentRegisters[1]) is >= 0 and var second
                    && second < dispatching.Inputs.Length
                    && facts.Classify(Through(facts.FormOf(dispatching.Inputs[second]))) is { Kind: AddressKind.Rooted, Offset: 0 } declared
                    && TypeOf(declared.Base) is { Runtime: RuntimeKind.Method, Method: { } slotted })
                {
                    return RootType.OfRuntime(RuntimeKind.VirtualMethod, method: slotted);
                }

                // 接口派发的查询 helper：交回的是虚表里那个接口方法的一格，与内联查找算出来的那个地址同一种东西。
                if (callOf is { Call: var looking, Register: var retReg5 }
                    && string.Equals(retReg5, intReturnReg, StringComparison.OrdinalIgnoreCase)
                    && InterfaceLookupResult(looking) is { } looked)
                {
                    return RootType.OfRuntime(RuntimeKind.InvokeData, method: looked);
                }

                if (callOf is not var (call, register))
                {
                    return RootType.Unknown("root:call-unresolved");
                }

                TypeConstraint? returnType = null;
                if (calls?.ResolveCall(facts.Method, call) is { CanRewrite: true, Value.ReturnType: { } directRet })
                {
                    returnType = directRet;
                }
                else if (lookup is IMethodReturnTypeLookup signatures)
                {
                    if (CalledThroughInvokeData(call) is { } virtMethod
                        && !FullySharedGenericAbi.IsFullySharedGenericMethod(virtMethod))
                    {
                        var candidate = signatures.MethodReturnType(virtMethod) ?? signatures.MethodReturnTypeInScope(virtMethod);
                        if (candidate is not TypeConstraint.ManagedValue { Type: var mv }
                            || !FullySharedGenericAbi.LayoutVariesWithShared(mv, lookup, _context))
                        {
                            returnType = candidate;
                        }
                    }
                    else if (IndirectDispatchSignature(call) is var (_, _, indRet, _))
                    {
                        returnType = indRet;
                    }
                    else if (CalledThroughMethodInfo(call) is { } miMethod
                        && (signatures.MethodReturnType(miMethod) ?? signatures.MethodReturnTypeInScope(miMethod)) is TypeConstraint.ManagedReference { Type: { } miRefType } miRef
                        && lookup.IsValueType(miRefType, _context) is false)
                    {
                        returnType = miRef;
                    }
                    else
                    {
                        return RootType.Unknown("root:call-unresolved");
                    }
                }
                else
                {
                    return RootType.Unknown("root:call-unresolved");
                }

                if (returnType is null or TypeConstraint.Unknown or TypeConstraint.Conflict)
                {
                    return RootType.Unknown("root:call-untyped-result");
                }

                var role = CallResultRoles.Of(returnType, register, abi ?? lookup as IAbiLayoutClassifier, _abiDesc);
                switch (role.Kind)
                {
                    case ResultRoleKind.Whole:
                        return RootType.Of(returnType);
                    case ResultRoleKind.Element:
                        return RootType.Of(new TypeConstraint.Float(role.Width, Evidence.EvidenceSet.Empty));
                    case ResultRoleKind.Word:
                        if (role.Index == 0)
                        {
                            return RootType.Of(returnType);
                        }

                        if (returnType is TypeConstraint.ManagedValue { Type: var mv }
                            && lookup.FindInstanceField(mv, (long)role.Index * PointerSize, _context) is { } wordField
                            && (FieldMatchesLoadWidth(wordField.Type, PointerSize)
                                || (wordField.Type is TypeConstraint.ManagedValue { Type: var sub } && LeadingReferenceField(sub) is not null)))
                        {
                            return RootType.Of(wordField.Type);
                        }

                        return RootType.Unknown("root:call-second-register");
                    case ResultRoleKind.None:
                        return RootType.Unknown("root:call-unused-register");
                    default:
                        return RootType.Unknown("root:call-untyped-result");
                }
            }
            case OriginRootKind.SignExtended:
            case OriginRootKind.ZeroExtended:
                return RootType.Unknown("root:extended-scalar");
            case OriginRootKind.Computed:
            {
                if (facts.DefinitionOf(root.Value) is ({ Opcode: MachineOpcode.And, Inputs.Length: 2 } andOp, _)
                    && !RegisterOperandModifier.Has(andOp, facts.Method.Abi))
                {
                    var leftForm = Through(facts.FormOf(andOp.Inputs[0]));
                    var rightForm = Through(facts.FormOf(andOp.Inputs[1]));
                    var invert = andOp.Attributes?.GetValueOrDefault("invert-rhs") == "true";
                    if (leftForm.IsConstant ^ rightForm.IsConstant)
                    {
                        var constForm = rightForm.IsConstant ? rightForm : leftForm;
                        var nonConstForm = rightForm.IsConstant ? leftForm : rightForm;
                        if ((!invert || rightForm.IsConstant)
                            && nonConstForm.Width == PointerBits
                            && nonConstForm.TrySingleRoot(out var inner, out var offset)
                            && offset == 0)
                        {
                            var effectiveMask = invert ? ~constForm.Constant : constForm.Constant;
                            var clearBits = PointerBits == 64 ? ~effectiveMask : (~effectiveMask) & ((1L << PointerBits) - 1);
                            if (clearBits > 0 && (clearBits & (clearBits + 1)) == 0 && clearBits < PointerSize)
                            {
                                var innerType = TypeOf(inner);
                                if (innerType.Object is not null
                                    || (innerType.Runtime is not null && innerType.Runtime != RuntimeKind.ValuePointer))
                                {
                                    return innerType;
                                }
                            }
                        }
                    }
                }

                return RootType.Unknown("root:computed:" + (facts.DefinitionOf(root.Value) is var (computed, _) ? computed.Opcode.ToString() : "?"));
            }
            case OriginRootKind.EntryStack:
                return RootType.Unknown("root:stack");
            default:
                return RootType.Unknown("root:undefined");
        }
    }

    /// <summary>
    /// 放在通用寄存器里的 ≤16 字节值类型（非 ValuePointer）：若偏移 0 上是一枚托管引用字段（允许沿偏移 0 钻过嵌套值类型），
    /// 返回该引用的类型。寄存器第 0 个字装的就是这枚引用本身。
    /// </summary>
    private TypeKey? LeadingReferenceField(TypeKey valueType)
    {
        if (lookup.IsValueType(valueType, _context) is not true
            || lookup.UnboxedInstanceSize(valueType, _context) is not (> 0 and <= 16))
        {
            return null;
        }

        var current = valueType;
        for (var depth = 0; depth < 4; depth++)
        {
            if (lookup.FindInstanceField(current, 0, _context) is not { } field)
            {
                return null;
            }

            switch (field.Type)
            {
                case TypeConstraint.ManagedReference { Type: { } reference }:
                    return reference;
                case TypeConstraint.ManagedValue { Type: { } inner } when lookup.IsValueType(inner, _context) is true:
                    current = inner;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }
}
