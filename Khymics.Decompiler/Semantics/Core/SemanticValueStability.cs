using System.Collections;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 把局部的定义式抄到一个使用点上，要求在那里重新求值还得到同一个值：定义式读的内存
/// （字段、数组元素、非常量地址的 load）在两点之间没被写过，读到的局部 / 形参没被改过。
///
/// 语义 IR 不是 SSA：存储、调用都是普通语句，同一局部号还会在汇合块被再赋值。所以按 CFG 判：
/// 从每个定义点出发、不经过同一局部的另一次定义，能否带着「中间有写」走到使用点。
/// 走得到、或说不清（异常边、使用点前没有定义）就当作不稳定。
/// </summary>
public sealed class SemanticValueStability
{
    private readonly SemanticMethod _method;
    private readonly int _pointerSize;
    private readonly Dictionary<int, SemanticBlock> _blocks;
    private readonly Dictionary<int, List<int>> _memoryWrites = [];
    private readonly Dictionary<(int Block, int Local), List<int>> _localWrites = [];
    private readonly Dictionary<(int Block, int Local), List<int>> _localAssignments = [];
    private readonly Dictionary<(int Block, int Parameter), List<int>> _parameterWrites = [];
    private readonly Dictionary<(int Block, int Parameter), List<int>> _parameterAssignments = [];
    private readonly Dictionary<(int Local, StabilityMode Mode, bool AssignmentsOnly), (SemanticExpression Definition, Dictionary<int, Entry> Entries)> _entries = [];
    private readonly Dictionary<(int Local, StabilityMode Mode), (SemanticExpression Definition, Reads Reads)> _reads = [];
    private Dictionary<int, int>? _useCounts;

    private enum StabilityMode
    {
        Full = 0,
        RegistersOnly = 1,
        MemoryCheckedAddress = 2
    }
    private readonly HashSet<int> _writtenLocals = [];
    private readonly HashSet<int> _addressTakenLocals = [];
    private Dictionary<int, SemanticExpression>? _definitions;
    private StorageRegions? _regions;
    private HashSet<int>? _freshNonEscapingArrays;
    private Dictionary<SemanticStatement, AccessRoot?>? _preciseWrites;
    private List<int>? _indirectTargets;
    private readonly ImmutableStorage? _immutable;

    internal static readonly AsyncLocal<IInitOnlyFieldLookup?> CurrentInitOnlyFields = new();

    /// <summary>
    /// 分析一个方法期间可用的 <c>readonly</c> 字段事实（管线在语义阶段入口设置，返回值释放时还原）。不设置时（单元测试直接调趟）
    /// 所有字段读都按可变内存算。
    /// </summary>
    public static IDisposable UseInitOnlyFields(IInitOnlyFieldLookup? fields)
    {
        var previous = CurrentInitOnlyFields.Value;
        CurrentInitOnlyFields.Value = fields;
        return new RestoreInitOnlyFields(previous);
    }

    private sealed class RestoreInitOnlyFields(IInitOnlyFieldLookup? previous) : IDisposable
    {
        public void Dispose() => CurrentInitOnlyFields.Value = previous;
    }

    [Flags]
    private enum Entry
    {
        None = 0,
        Clean = 1,
        Dirty = 2
    }

    public SemanticValueStability(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        _method = method;
        _pointerSize = TargetAbiDescriptor.For(method.Abi).PointerSize;
        _blocks = method.Blocks.ToDictionary(block => block.Id);
        foreach (var block in method.Blocks)
        {
            var writes = new List<int>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (WritesMemory(statement))
                {
                    writes.Add(index);
                }

                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local local }:
                        Add(_localWrites, (block.Id, local.Id), index);
                        Add(_localAssignments, (block.Id, local.Id), index);
                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Parameter parameter }:
                        Add(_parameterWrites, (block.Id, parameter.Index), index);
                        Add(_parameterAssignments, (block.Id, parameter.Index), index);
                        break;
                    // 值类型局部 / 形参的字段写（`v.x = …`）改的是那颗值本身。
                    case SemanticStatement.Assign { Target: SemanticExpression.Field field }
                        when ValueRoot(field) is { } root:
                        AddRootWrite(block.Id, root, index);
                        break;
                    // 直接往值类型局部 / 形参的存储里写（`store.compound(…, v:val T, off)` / `store.unknown(…, ptr.add(v, off))`）：
                    // `Reads.IsMemoryRead` 对值类型局部上的 `IsValueOffsetLoad` 记作不读内存、只靠 `_localWrites` 判稳定性，
                    // 所以经 `StoreIntrinsic` 改写该局部时也必须记入 `_localWrites`，否则写后重读会被误判为稳定。
                    case SemanticStatement.StoreIntrinsic store:
                        foreach (var root in StoreValueRoots(store))
                        {
                            AddRootWrite(block.Id, root, index);
                        }
                        break;
                }

                // 按引用交出去的局部（`Foo(ref v)` / 签名未知的调用拿走局部本身）由被调方改写。
                foreach (var root in SemanticExpressionWalk.Roots(statement).SelectMany(SemanticFlow.ByRefLocals))
                {
                    Add(_localWrites, (block.Id, root), index);
                }

                // 值类型局部 / 形参（或它的值类型字段）作接收者的实例调用拿走的是它的地址，被调方就地改它（`e.MoveNext()`、
                // 折回的 setter）；折回的 getter 在二进制里只是一次字段读。
                foreach (var call in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Call>())
                {
                    if (call is { InlinedAccessor: not InlinedAccessorKind.Getter, Receiver: { Type: TypeConstraint.ManagedValue } receiver }
                        && (receiver is SemanticExpression.Field field ? ValueRoot(field) : receiver) is { } root)
                    {
                        AddRootWrite(block.Id, root, index);
                    }
                }
                // 追踪地址逃逸的局部（p = &x / ref int r = ref x / new Span<T>(&x, 1) / 返回 ref 或 ref struct 的调用的 &x 实参）：
                // 此类局部可被后续经指针/byref 写入或调用间接修改，读它必须按读帧内存算。
                CollectAddressTakenLocals(statement, _addressTakenLocals);

                // lambda / 局部函数体可捕获并修改外部局部，捕获写过的局部在任意后续调用点都可能变化。
                CollectLambdaCapturedWrites(statement, _addressTakenLocals);
            }

            _memoryWrites[block.Id] = writes;
        }

        _writtenLocals.UnionWith(_localWrites.Keys.Select(key => key.Local));
        _immutable = ImmutableStorage.For(method);
    }

    internal static HashSet<int> CollectAddressTakenLocals(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var result = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            CollectAddressTakenLocals(statement, result);
            CollectLambdaCapturedWrites(statement, result);
        }

        return result;
    }

    private static void CollectLambdaCapturedWrites(SemanticStatement statement, HashSet<int> addressTaken)
    {
        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            foreach (var lambda in SemanticExpressionWalk.All(root).OfType<SemanticExpression.Lambda>())
            {
                foreach (var inner in lambda.BodyStatements)
                {
                    CollectAddressTakenLocals(inner, addressTaken);
                    switch (inner)
                    {
                        case SemanticStatement.Assign { Target: SemanticExpression.Local local }:
                            addressTaken.Add(local.Id);
                            break;
                        case SemanticStatement.Assign { Target: SemanticExpression.Field field }
                            when ValueRoot(field) is SemanticExpression.Local fieldRoot:
                            addressTaken.Add(fieldRoot.Id);
                            break;
                        case SemanticStatement.StoreIntrinsic store:
                            foreach (var storeRoot in StoreValueRoots(store))
                            {
                                if (storeRoot is SemanticExpression.Local sl)
                                {
                                    addressTaken.Add(sl.Id);
                                }
                            }

                            break;
                    }

                    foreach (var innerRoot in SemanticExpressionWalk.Roots(inner))
                    {
                        foreach (var byRefLocal in SemanticFlow.ByRefLocals(innerRoot))
                        {
                            addressTaken.Add(byRefLocal);
                        }

                        foreach (var call in SemanticExpressionWalk.All(innerRoot).OfType<SemanticExpression.Call>())
                        {
                            if (call is { InlinedAccessor: not InlinedAccessorKind.Getter, Receiver: { Type: TypeConstraint.ManagedValue } recv }
                                && (recv is SemanticExpression.Field f ? ValueRoot(f) : recv) is SemanticExpression.Local recvLocal)
                            {
                                addressTaken.Add(recvLocal.Id);
                            }
                        }
                    }

                    CollectLambdaCapturedWrites(inner, addressTaken);
                }
            }
        }
    }

    private static void CollectAddressTakenLocals(SemanticStatement statement, HashSet<int> addressTaken)
    {
        switch (statement)
        {
            case SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }, Value: var byRefRhs }:
                MarkAddressTakenTarget(byRefRhs, addressTaken);
                CollectAddressTakenInExpression(byRefRhs, addressTaken, directNonRetainingCallArg: false);
                return;
            case SemanticStatement.Assign { Target: var target, Value: var value }:
                // 左值里的 `Unsafe.As<T, F>(ref local) = rhs` 仅就地写入 local，不逃逸其地址。
                CollectAddressTakenInExpression(target, addressTaken, directNonRetainingCallArg: IsInPlaceUnsafeRefCall(target));
                // 右值写入非指针/非 byref 类型的目标时，顶层 `Unsafe.As<T, F>(ref local)` 仅按值就地读取，不逃逸其地址。
                CollectAddressTakenInExpression(value, addressTaken, directNonRetainingCallArg: !IsPointerCarrier(target.Type) && IsInPlaceUnsafeRefCall(value));
                return;
            case SemanticStatement.StoreIntrinsic store:
                CollectAddressTakenInStoreIntrinsic(store, addressTaken);
                return;
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            CollectAddressTakenInExpression(root, addressTaken, directNonRetainingCallArg: false);
        }
    }

    private static void CollectAddressTakenInStoreIntrinsic(SemanticStatement.StoreIntrinsic store, HashSet<int> addressTaken)
    {
        var arguments = store.Arguments;
        if (arguments.Length < 2)
        {
            foreach (var arg in arguments)
            {
                CollectAddressTakenInExpression(arg, addressTaken, directNonRetainingCallArg: false);
            }

            return;
        }

        var addressStart = store.KnownAddressStart
            ?? (arguments.Length >= 3 && SemanticConstants.TryInt64(arguments[^1], out _)
                ? arguments.Length - 2
                : arguments.Length - 1);
        for (var i = 0; i < arguments.Length; i++)
        {
            // 被存入内存的值若是 &x，则地址逃逸；目的地址（含 ptr.add(&x, off)）仅就地写入，不逃逸。
            CollectAddressTakenInExpression(arguments[i], addressTaken, directNonRetainingCallArg: i >= addressStart);
        }
    }

    private static void CollectAddressTakenInExpression(
        SemanticExpression expression,
        HashSet<int> addressTaken,
        bool directNonRetainingCallArg)
    {
        switch (expression)
        {
            case SemanticExpression.AddressOf addressOf:
                if (!directNonRetainingCallArg)
                {
                    MarkAddressTakenTarget(addressOf.Target, addressTaken);
                }

                CollectAddressTakenInExpression(addressOf.Target, addressTaken, directNonRetainingCallArg: directNonRetainingCallArg);
                return;
            case SemanticExpression.Dereference deref:
                // 解引用 `*(ptr)` 仅在当前位置读写，不把指针保存到外部。
                CollectAddressTakenInExpression(deref.Pointer, addressTaken, directNonRetainingCallArg: true);
                return;
            case SemanticExpression.Call call when IsInPlaceUnsafeRefCall(call):
                if (call.Receiver is not null)
                {
                    CollectAddressTakenInExpression(call.Receiver, addressTaken, directNonRetainingCallArg: false);
                }

                for (var i = 0; i < call.Arguments.Length; i++)
                {
                    CollectAddressTakenInExpression(call.Arguments[i], addressTaken, directNonRetainingCallArg: i == 0 && directNonRetainingCallArg);
                }

                return;
            case SemanticExpression.Call call:
                var callMayRetain = CallMayRetainPointer(call);
                if (call.Receiver is not null)
                {
                    CollectAddressTakenInExpression(call.Receiver, addressTaken, directNonRetainingCallArg: !callMayRetain);
                }

                if (call.StructureReturn is not null)
                {
                    CollectAddressTakenInExpression(call.StructureReturn, addressTaken, directNonRetainingCallArg: !callMayRetain);
                }

                foreach (var arg in call.Arguments)
                {
                    CollectAddressTakenInExpression(arg, addressTaken, directNonRetainingCallArg: !callMayRetain);
                }

                return;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (intrinsic.Name is "ptr.add" or "ptr.sub" && intrinsic.Arguments.Length >= 1)
                {
                    CollectAddressTakenInExpression(intrinsic.Arguments[0], addressTaken, directNonRetainingCallArg: directNonRetainingCallArg);
                    for (var i = 1; i < intrinsic.Arguments.Length; i++)
                    {
                        CollectAddressTakenInExpression(intrinsic.Arguments[i], addressTaken, directNonRetainingCallArg: false);
                    }

                    return;
                }

                if (intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                    || intrinsic.Name.StartsWith("truncateload.", StringComparison.Ordinal))
                {
                    foreach (var arg in intrinsic.Arguments)
                    {
                        CollectAddressTakenInExpression(arg, addressTaken, directNonRetainingCallArg: true);
                    }

                    return;
                }

                if (intrinsic.Name.StartsWith("call.", StringComparison.Ordinal))
                {
                    var intrinsicMayRetain = IsPointerCarrier(intrinsic.Type);
                    if (intrinsic.StructureReturn is not null)
                    {
                        CollectAddressTakenInExpression(intrinsic.StructureReturn, addressTaken, directNonRetainingCallArg: !intrinsicMayRetain);
                    }

                    if (!intrinsic.Arguments.IsDefaultOrEmpty)
                    {
                        foreach (var arg in intrinsic.Arguments)
                        {
                            CollectAddressTakenInExpression(arg, addressTaken, directNonRetainingCallArg: !intrinsicMayRetain);
                        }
                    }

                    if (!intrinsic.FloatRegisters.IsDefaultOrEmpty)
                    {
                        foreach (var flt in intrinsic.FloatRegisters)
                        {
                            CollectAddressTakenInExpression(flt, addressTaken, directNonRetainingCallArg: false);
                        }
                    }

                    return;
                }

                foreach (var child in SemanticExpressionWalk.Children(expression))
                {
                    CollectAddressTakenInExpression(child, addressTaken, directNonRetainingCallArg: false);
                }

                return;
            default:
                foreach (var child in SemanticExpressionWalk.Children(expression))
                {
                    CollectAddressTakenInExpression(child, addressTaken, directNonRetainingCallArg: false);
                }

                return;
        }
    }

    private static bool IsInPlaceUnsafeRefCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            Method: { DeclaringType: { Namespace: "System.Runtime.CompilerServices", Name: "Unsafe" }, Name: "As" or "Add" or "AddByteOffset" or "AsRef" }
        };

    private static void MarkAddressTakenTarget(SemanticExpression target, HashSet<int> addressTaken)
    {
        switch (target)
        {
            case SemanticExpression.Local local:
                addressTaken.Add(local.Id);
                break;
            case SemanticExpression.Field field when ValueRoot(field) is SemanticExpression.Local root:
                addressTaken.Add(root.Id);
                break;
        }
    }

    private static bool CallMayRetainPointer(SemanticExpression.Call call)
    {
        if (IsPointerCarrier(call.Type))
        {
            return true;
        }

        if (call.Method is { DeclaringType: var owner } && IsKnownByRefLikeType(owner))
        {
            return true;
        }

        if (!call.ParameterTypes.IsDefaultOrEmpty)
        {
            foreach (var param in call.ParameterTypes)
            {
                // 接收非托管指针（T* / void*）的方法即使返回 void，也可能将指针持久化到字段/静态变量中。
                if (param is TypeConstraint.NativePointer)
                {
                    return true;
                }

                if (param is TypeConstraint.ManagedByRef { Type: { } pt }
                    && (IsKnownByRefLikeType(pt) || pt is { Namespace: "System", Name: "IntPtr" or "UIntPtr" }))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool IsPointerCarrier(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => true,
            TypeConstraint.ManagedValue { Type: var t } =>
                IsKnownByRefLikeType(t) || t is { Namespace: "System", Name: "IntPtr" or "UIntPtr" },
            _ => false
        };

    private static bool IsKnownByRefLikeType(TypeKey key) =>
        (CurrentInitOnlyFields.Value is FactDbSemanticAdapters adapters && adapters.IsByRefLike(key) == true)
        || (key.Namespace == "System"
            && (key.Name is "Span`1" or "ReadOnlySpan`1" or "TypedReference" or "ArgIterator" or "RuntimeArgumentHandle"
                || key.Name.StartsWith("Span<", StringComparison.Ordinal)
                || key.Name.StartsWith("ReadOnlySpan<", StringComparison.Ordinal)));

    /// <summary>
    /// <c>readonly</c> 字段的读在两点之间不会被写到：实例字段只有声明类型的实例构造函数写得到，静态字段只有类型构造函数写得到
    /// （C# 对 readonly 值类型字段调方法也是在副本上调）。所以读它的定义可以越过中间的调用 / 存储抄到使用点上
    /// （UniTask UnityEventHandlerAsyncEnumerable.GetAsyncEnumerator：分支前 <c>ldp</c> 读出的 <c>unityEvent</c> / <c>cancellationToken1</c>
    /// 隔着一臂里的 <c>CancellationToken.None</c> 用作构造实参）。
    /// 只认存储本身不会被整颗换掉的：静态字段、对象（引用）上的字段，或接收者本身也是这样一个 readonly 值类型字段；按引用传进来的
    /// 值类型、数组元素上的 readonly 字段跟着那处存储变。还没解析成字段的读（对象上按位移的 <c>load</c>）按它覆盖的那一段算，
    /// 段里每个字段都得是 readonly。构造函数（含类型构造函数）里不认；方法里自己写了这个字段 / 这一段（被内联的构造函数在新对象上
    /// 写它）也不认。
    /// </summary>
    internal sealed class ImmutableStorage
    {
        private readonly IInitOnlyFieldLookup _fields;
        private readonly TypeKey _declaringType;
        private readonly HashSet<FieldKey> _writtenFields = new(FieldKey.ByDeclaringAndName);
        private readonly List<(TypeKey Owner, long Offset, int Width)> _writtenRanges = [];

        private ImmutableStorage(IInitOnlyFieldLookup fields, SemanticMethod method)
        {
            _fields = fields;
            _declaringType = method.Method.DeclaringType;
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Field target }:
                        _writtenFields.Add(target.Key);
                        break;
                    case SemanticStatement.StoreIntrinsic { Arguments: [.., var address, var offset] } store
                        when address.Type is TypeConstraint.ManagedReference { Type: { } owner }
                            && SemanticConstants.TryInt64(offset, out var at):
                        _writtenRanges.Add((owner, at, store.AccessWidth > 0 ? store.AccessWidth : 16));
                        break;
                }

                // 方法内对 readonly 字段取地址（如内联构造或 Unsafe.AsRef）时，绝不能视作不可变。
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Field addressed })
                    {
                        _writtenFields.Add(addressed.Key);
                    }
                }
            }
        }

        public static ImmutableStorage? For(SemanticMethod method, IInitOnlyFieldLookup? lookup = null) =>
            (lookup ?? CurrentInitOnlyFields.Value) is { } fields && method.Method.Name is not (".ctor" or ".cctor")
                ? new ImmutableStorage(fields, method)
                : null;

        public bool Field(SemanticExpression.Field field) => Field(field, 0);

        private static bool IsKnownImmutableStaticConstant(SemanticExpression.Field field) =>
            field.IsStatic
            && (KnownVectorConstants.Component(field.Key.DeclaringType.Name, field.Key.Name, "x") is not null
                || (field.Key.DeclaringType.Namespace == "UnityEngine"
                    && field.Key.DeclaringType.Name is "Quaternion" or "Color" or "Matrix4x4" or "Vector2Int" or "Vector3Int"
                    && field.Key.Name is "identity" or "zero" or "one" or "white" or "black" or "red" or "green" or "blue" or "clear" or "gray" or "grey" or "yellow" or "cyan" or "magenta"
                        or "up" or "down" or "left" or "right" or "forward" or "back"));

        private bool Field(SemanticExpression.Field field, int depth) =>
            depth < 8
            && !_writtenFields.Contains(field.Key)
            && (IsKnownImmutableStaticConstant(field)
                || (_fields.IsInitOnly(field.Key) == true && field.IsStatic)
                || (field.Receiver is SemanticExpression.Field { Type: TypeConstraint.ManagedValue } innerVal && Field(innerVal, depth + 1))
                || (_fields.IsInitOnly(field.Key) == true
                    && field.Receiver switch
                    {
                        // 值类型实例方法里的 this 可被 `this = new S(...)` 或 `Mutate(ref this)` 整颗覆盖，readonly 字段也会变。
                        SemanticExpression.Parameter { Index: -1 }
                            when _fields is IInstanceFieldLookup lookup && lookup.IsValueType(field.Key.DeclaringType, _declaringType) == true => false,
                        { Type: TypeConstraint.ManagedReference }
                            when _fields is not IInstanceFieldLookup lookup || lookup.IsValueType(field.Key.DeclaringType, _declaringType) != true => true,
                        SemanticExpression.Field { Type: TypeConstraint.ManagedValue } inner => Field(inner, depth + 1),
                        _ => false
                    }));

        /// <summary>对象上按位移的读：<c>load.unknown(obj, off)</c> / <c>load.compound(obj, off)</c>，宽度取访存指令的。</summary>
        public bool Load(SemanticExpression.RuntimeIntrinsic load) =>
            load is
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [{ Type: TypeConstraint.ManagedReference { Type: { } owner } }, var offset],
                AccessWidth: > 0 and var width
            }
            && SemanticConstants.TryInt64(offset, out var at)
            && !_writtenRanges.Any(written => written.Owner == owner
                && written.Offset < at + width
                && at < written.Offset + written.Width)
            && _fields.IsInitOnlyRange(owner, at, width) == true;
    }

    /// <summary>
    /// <paramref name="local"/> 的定义式 <paramref name="definition"/> 在
    /// <paramref name="block"/> 第 <paramref name="index"/> 句处重新求值是否等于该局部此时的值。
    /// </summary>
    public bool IsStableAt(int local, SemanticExpression definition, int block, int index) =>
        IsStableAt(local, definition, block, index, StabilityMode.Full);

    /// <summary>把已求值的右值搬到表达式中，不能复制可变内存读，也不能把循环前的读搬进循环。</summary>
    internal bool CanInlineAt(int local, SemanticExpression definition, int block, int index)
    {
        if (!IsStableAt(local, definition, block, index))
        {
            return false;
        }

        if (!_reads[(local, StabilityMode.Full)].Reads.Memory)
        {
            return true;
        }

        // 同一个基本块内定义在使用之前，二者的动态执行次数相同。
        if (!_localAssignments.TryGetValue((block, local), out var assignments)
            || assignments.Count != 1 || assignments[0] >= index)
        {
            return false;
        }

        if (_useCounts is null)
        {
            _useCounts = [];
            foreach (var statement in SemanticMethodWalk.AllStatements(_method))
            {
                SemanticSubstitution.CountUses(statement, _useCounts);
            }
        }

        return _useCounts.GetValueOrDefault(local) == 1;
    }

    /// <summary>
    /// <paramref name="local"/> 最近一次被<b>赋值</b>成 <paramref name="definition"/> 之后，到 <paramref name="block"/> 第 <paramref name="index"/> 句为止，
    /// 定义式读的东西没再被写过。与 <see cref="IsStableAt(int, SemanticExpression, int, int)"/> 的差别：局部自己被就地改写
    /// （字段写、作接收者调实例方法、按引用交出）不算一次新的定义——那几处之后局部已经不是定义式的值，更谈不上「从那里重新开始」。
    /// 问「拷贝的源自拷贝以来有没有变」要用这个：枚举器拷贝上每圈一次的 <c>MoveNext()</c> 按前一种算法是每圈一次重新定义，
    /// 源在循环里被改写也看不见。
    /// </summary>
    public bool IsUnchangedSinceAssigned(int local, SemanticExpression definition, int block, int index) =>
        IsStableAt(local, definition, block, index, StabilityMode.Full, assignmentsOnly: true);

    /// <summary>
    /// 同 <see cref="IsUnchangedSinceAssigned"/>，只看定义式读的局部 / 形参，不看内存：问的是「赋值时算出来的那个地址现在还是不是它」。
    /// 装着一处存储地址的局部（<see cref="StorageAliasFolding"/>）在那处存储被写过之后仍然指着它；经它写字段、拿它作接收者调方法、按引用交出去
    /// 改的是存储里的内容，不是地址——所以不算新的定义点，也不算把它改写了。
    /// </summary>
    public bool IsAddressUnchangedSinceAssigned(int local, SemanticExpression definition, int block, int index) =>
        IsStableAt(local, definition, block, index, StabilityMode.RegistersOnly, assignmentsOnly: true);

    /// <summary>
    /// 一颗值重新求值时依赖的可变状态：读的内存落在哪些片区（<see cref="StorageRegions"/>），读了哪些局部 / 形参。
    /// 「读不读内存」与 <see cref="IsStableAt(int, SemanticExpression, int, int)"/> 同一口径（readonly 字段、值类型局部自己的字段、
    /// 对象头 / 类结构、常量地址、纯调用都不算）。问的不是某个局部的定义式，而是任意一颗「在某一句求好、存在别处」的值
    /// （栈槽里溅出去的值）：配合 <see cref="WritesAt"/> 一句一句地问「这一句之后它还是不是原来那个值」。
    /// </summary>
    /// <param name="tracked">调用方自己按确切位置跟踪的读（同一帧基址上按位移）：不计入片区。</param>
    internal ValueDependencies DependenciesOf(
        SemanticExpression value,
        StorageRegions regions,
        Func<SemanticExpression, bool>? tracked = null)
    {
        ArgumentNullException.ThrowIfNull(value);
        ArgumentNullException.ThrowIfNull(regions);
        var definitions = _definitions ??= SemanticDefinitions.Collect(_method);
        var reads = Reads.Of(value, definitions, _immutable, _addressTakenLocals);
        var memory = StorageRegion.None;
        if (reads.Memory)
        {
            foreach (var node in SemanticExpressionWalk.All(value))
            {
                if (Reads.IsMemoryRead(node, definitions, _immutable, _addressTakenLocals) && tracked?.Invoke(node) != true)
                {
                    memory |= node is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local
                        && _addressTakenLocals.Contains(local.Id)
                            ? StorageRegion.Frame
                            : regions.OfRead(node);
                }
            }
        }

        return new ValueDependencies(memory, reads.Locals, reads.Parameters, reads.AddressedLocals, reads.AddressedParameters);
    }

    /// <summary>
    /// 块 <paramref name="block"/> 第 <paramref name="index"/> 句执行完改掉的状态：写到的内存片区、改掉的局部 / 形参。
    /// 与 <see cref="IsStableAt(int, SemanticExpression, int, int)"/> 用的是同一套账（赋值、就地改写、按引用交出、作接收者），只是内存按片区分开记。
    /// </summary>
    internal StatementWrites WritesAt(int block, int index, StorageRegions regions)
    {
        ArgumentNullException.ThrowIfNull(regions);
        var memory = _memoryWrites.TryGetValue(block, out var writes)
            && writes.BinarySearch(index) >= 0
            && _blocks.TryGetValue(block, out var found)
            && index < found.Statements.Length
                ? regions.Written(found.Statements[index])
                : StorageRegion.None;
        _registerWrites ??= RegisterWrites();
        if (!_registerWrites.TryGetValue((block, index), out var registers))
        {
            return memory == StorageRegion.None
                ? StatementWrites.Nothing
                : StatementWrites.Nothing with { Memory = memory };
        }

        return new StatementWrites(memory, registers.Locals, registers.AssignedLocals, registers.Parameters, registers.AssignedParameters);
    }

    private Dictionary<(int Block, int Index), RegisterWriteSet>? _registerWrites;

    private sealed class RegisterWriteSet
    {
        public List<int> Locals { get; } = [];

        public List<int> AssignedLocals { get; } = [];

        public List<int> Parameters { get; } = [];

        public List<int> AssignedParameters { get; } = [];
    }

    /// <summary>「哪个局部在哪几句被改」的那几张表倒过来：每一句改了哪些局部 / 形参。</summary>
    private Dictionary<(int Block, int Index), RegisterWriteSet> RegisterWrites()
    {
        var byStatement = new Dictionary<(int Block, int Index), RegisterWriteSet>();
        void Note(Dictionary<(int Block, int Id), List<int>> sites, Func<RegisterWriteSet, List<int>> list)
        {
            foreach (var ((block, id), indexes) in sites)
            {
                foreach (var index in indexes)
                {
                    if (!byStatement.TryGetValue((block, index), out var set))
                    {
                        byStatement[(block, index)] = set = new RegisterWriteSet();
                    }

                    var ids = list(set);
                    if (!ids.Contains(id))
                    {
                        ids.Add(id);
                    }
                }
            }
        }

        Note(_localWrites, set => set.Locals);
        Note(_localAssignments, set => set.AssignedLocals);
        Note(_parameterWrites, set => set.Parameters);
        Note(_parameterAssignments, set => set.AssignedParameters);
        return byStatement;
    }

    /// <param name="mode">稳定性判定模式（见 <see cref="StabilityMode"/>）。</param>
    private bool IsStableAt(
        int local,
        SemanticExpression definition,
        int block,
        int index,
        StabilityMode mode,
        bool assignmentsOnly = true,
        Func<int, IReadOnlyList<SemanticStatement>?>? sameBlockReplacement = null)
    {
        ArgumentNullException.ThrowIfNull(definition);
        _definitions ??= SemanticDefinitions.Collect(_method);
        if (!_reads.TryGetValue((local, mode), out var known) || !ReferenceEquals(known.Definition, definition))
        {
            var reads0 = Reads.Of(definition, _definitions, _immutable, _addressTakenLocals);
            if (mode == StabilityMode.MemoryCheckedAddress
                && definition is SemanticExpression.NewArray or SemanticExpression.NewObject { Type: TypeConstraint.ManagedReference })
            {
                // 已分配到局部的新建数组 / 对象引用不会因后续写内存而改变该局部所持的对象身份（ArrayAddressing 只取其类型/维数元数据）。
                reads0 = reads0 with { Memory = false };
            }

            var readRegion = StorageRegion.None;
            System.Collections.Immutable.ImmutableArray<AccessRoot>? preciseReads = null;
            if (mode != StabilityMode.RegistersOnly && reads0.Memory)
            {
                _regions ??= new StorageRegions(_definitions);
                var preciseBuilder = System.Collections.Immutable.ImmutableArray.CreateBuilder<AccessRoot>();
                var allPrecise = true;
                foreach (var node in SemanticExpressionWalk.All(definition))
                {
                    if (Reads.IsMemoryRead(node, _definitions, _immutable, _addressTakenLocals))
                    {
                        readRegion |= node is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } addrLocal
                            && _addressTakenLocals.Contains(addrLocal.Id)
                                ? StorageRegion.Frame
                                : _regions.OfRead(node);
                        if (allPrecise)
                        {
                            if (TryPreciseReadRoot(node, _definitions) is { } root)
                            {
                                preciseBuilder.Add(root);
                            }
                            else
                            {
                                allPrecise = false;
                            }
                        }
                    }
                }

                if (readRegion == StorageRegion.None)
                {
                    readRegion = StorageRegion.Any;
                }

                if (allPrecise && preciseBuilder.Count > 0)
                {
                    preciseReads = preciseBuilder.ToImmutable();
                }
            }

            // 若目标局部自身存在原地修改（如 v.x = 99、v.Normalize()、Foo(ref v)）或被取址，
            // 则在赋值点与使用点之间对目标局部自身的原地改写/内存写同样破坏 `local == definition` 的稳定性！
            // 仅看寄存器（RegistersOnly，如 StorageAliasFolding）或明确是地址计算结果（MemoryCheckedAddress + TryAddress）时，
            // 经地址局部改写其指向字段/传给 ref 形参改的是目标存储的内容而非地址局部本身，因此不把原地修改或取址算作破坏。
            if (mode == StabilityMode.Full
                || (mode == StabilityMode.MemoryCheckedAddress && !JointSolver.UnifiedMemoryFacts.TryAddress(definition, out _, out _)))
            {
                var targetMutated = HasInPlaceMutation(local);
                var targetAddressTaken = _addressTakenLocals.Contains(local);
                if (targetMutated && !reads0.Locals.Contains(local))
                {
                    reads0 = reads0 with { Locals = new HashSet<int>(reads0.Locals) { local } };
                }

                if (targetAddressTaken)
                {
                    reads0 = reads0 with { Memory = true };
                    readRegion |= StorageRegion.Frame;
                    preciseReads = null;
                }
            }
            else if (mode == StabilityMode.RegistersOnly)
            {
                reads0 = reads0 with { Memory = false };
            }

            known = (definition, reads0 with { Region = readRegion, PreciseReads = preciseReads });
            _reads[(local, mode)] = known;
        }

        var reads = known.Reads;
        if (reads.IsInvariant)
        {
            return true;
        }

        if (!_blocks.TryGetValue(block, out var useBlock))
        {
            return false;
        }

        var sites = DefinitionSites(local, block, assignmentsOnly);
        var nearest = sites.Where(site => site < index).DefaultIfEmpty(-1).Max();
        if (nearest >= 0)
        {
            return !Clobbers(block, nearest + 1, index, reads, sameBlockReplacement);
        }

        var entry = Entries(local, definition, reads, mode, assignmentsOnly).GetValueOrDefault(useBlock.Id);
        return entry == Entry.Clean && !Clobbers(block, 0, index, reads, sameBlockReplacement);
    }

    private bool HasInPlaceMutation(int local)
    {
        foreach (var (key, writeSites) in _localWrites)
        {
            if (key.Local != local)
            {
                continue;
            }

            if (!_localAssignments.TryGetValue(key, out var assignSites) || writeSites.Count > assignSites.Count)
            {
                return true;
            }

            foreach (var site in writeSites)
            {
                if (!assignSites.Contains(site))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// <paramref name="block"/> 第 <paramref name="index"/> 句处还能原样抄过来的定义：<paramref name="definitions"/> 里在这一句
    /// 重新求值仍等于该局部此时之值的那些（<see cref="IsStableAt"/>）。把定义式拼进使用点的改写读这张表，不读全局定义表——
    /// 定义里读的内存在两点之间可能已被写过：<c>minX = Mathf.Clamp01(minX - padding)</c> 写回栈槽之后，再把
    /// <c>ldr s0, [sp, #minX]</c> 抄到后面的使用点，读到的就是写回的值。
    /// <see cref="IReadOnlyDictionary{TKey, TValue}.ContainsKey"/> 仍按原表回答「这个局部有没有记下的定义」：抄不过来不等于没定义。
    /// </summary>
    public IReadOnlyDictionary<int, SemanticExpression> DefinitionsAt(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int block,
        int index)
    {
        ArgumentNullException.ThrowIfNull(definitions);
        return new StableDefinitions(this, definitions, block, index, excludeEffects: false, StabilityMode.Full);
    }

    /// <summary>
    /// 同 <see cref="DefinitionsAt"/>，只看定义式读的局部 / 形参在两点之间有没有被改写，不看内存。把地址局部看穿成
    /// 「基址 + 下标」的存储 / 读取折叠用它：出 SSA 之后循环计数器的新旧两版是同一个局部，<c>p = ptr.add(a, i &lt;&lt; 2); i = 1 + i; store(v, p, 32)</c>
    /// 按全局定义表看穿 p 就成了步进之后的 <c>a[i]</c>（g2 RopeVisual.EnsureMeshCapacity 的 <c>radialSin[num12]</c>）。
    /// 寄存器被改写是确定的值变化；内存只是可能被别名写到（访存的定义读字段、按旧地址再读），那一类不在这里判。
    /// 在这一段里没有赋值的局部（结构化片段带进来的外层定义）按入口处还是那颗值算。
    /// </summary>
    public IReadOnlyDictionary<int, SemanticExpression> RegisterStableDefinitionsAt(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int block,
        int index)
    {
        ArgumentNullException.ThrowIfNull(definitions);
        return new StableDefinitions(this, definitions, block, index, excludeEffects: false, StabilityMode.RegistersOnly);
    }

    /// <summary>
    /// 地址定义的稳定性视图：定义式里任何读内存的操作（如 <c>ptr.add(this.refHelper, 16)</c>、<c>arr[i]</c>、<c>load.*</c>）
    /// 都按内存稳定性（含 <see cref="StorageRegions"/> 与精确根重叠）检查，仅对 <c>TryAddress</c> 定义式豁免目标局部自身的
    /// <c>HasInPlaceMutation</c> / <c>_addressTakenLocals</c>，避免值类型基址或未知调用误伤。
    /// </summary>
    internal IReadOnlyDictionary<int, SemanticExpression> MemoryCheckedAddressDefinitionsAt(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int block,
        int index,
        Func<int, IReadOnlyList<SemanticStatement>?>? sameBlockReplacement = null)
    {
        ArgumentNullException.ThrowIfNull(definitions);
        return new StableDefinitions(this, definitions, block, index, excludeEffects: false, StabilityMode.MemoryCheckedAddress, sameBlockReplacement);
    }

    /// <summary>
    /// 同 <see cref="DefinitionsAt"/>，再去掉定义式里带调用 / 分配 / await 的：把定义拼进好几个使用点（一个局部拆成几条 lane 读）
    /// 时，重算调用就是再调一次——<c>v = t.TransformPoint(p)</c> 的 x、y 两条 lane 各拼一份，二进制里的一次调用成了好几次。
    /// 这些局部在使用点上只能按局部本身（<c>v.x</c>）读。
    /// </summary>
    public IReadOnlyDictionary<int, SemanticExpression> CopyableDefinitionsAt(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int block,
        int index)
    {
        ArgumentNullException.ThrowIfNull(definitions);
        return new StableDefinitions(this, definitions, block, index, excludeEffects: true, StabilityMode.Full);
    }

    internal static bool HasEffects(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(item => item switch
        {
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.None } call
                when !KnownPureCalls.IsPure(call) && !KnownPureCalls.IsPureValueQuery(call) => true,
            SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.StackAlloc => true,
            SemanticExpression.NewObject { Type: not TypeConstraint.ManagedValue } => true,
            SemanticExpression.NewObject structCtor when !KnownPureCalls.IsPure(structCtor) => true,
            SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" } => true,
            SemanticExpression.RuntimeIntrinsic r when EvaluationEffects.WritesMemory(r)
                || r.Name.StartsWith("call.", StringComparison.Ordinal)
                || r.Name.StartsWith("atomic.", StringComparison.Ordinal)
                || IsAcquireOrExclusiveArm64Intrinsic(r.Name) => true,
            _ => false
        });

    private sealed class StableDefinitions(
        SemanticValueStability stability,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int block,
        int index,
        bool excludeEffects,
        StabilityMode mode,
        Func<int, IReadOnlyList<SemanticStatement>?>? sameBlockReplacement = null) : IReadOnlyDictionary<int, SemanticExpression>
    {
        private Dictionary<int, bool>? _stable;

        public SemanticExpression this[int key] =>
            TryGetValue(key, out var value) ? value : throw new KeyNotFoundException();

        public IEnumerable<int> Keys => this.Select(entry => entry.Key);

        public IEnumerable<SemanticExpression> Values => this.Select(entry => entry.Value);

        public int Count => this.Count();

        public bool ContainsKey(int key) => definitions.ContainsKey(key);

        public bool TryGetValue(int key, out SemanticExpression value)
        {
            if (!definitions.TryGetValue(key, out value!))
            {
                return false;
            }

            _stable ??= [];
            if (!_stable.TryGetValue(key, out var stable))
            {
                stable = !(excludeEffects && HasEffects(value)) && stability.IsStableAt(key, value, block, index, mode, sameBlockReplacement: sameBlockReplacement);
                _stable[key] = stable;
            }

            return stable;
        }

        public IEnumerator<KeyValuePair<int, SemanticExpression>> GetEnumerator()
        {
            foreach (var entry in definitions)
            {
                if (TryGetValue(entry.Key, out _))
                {
                    yield return entry;
                }
            }
        }

        IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
    }

    private void AddRootWrite(int block, SemanticExpression root, int index)
    {
        switch (root)
        {
            case SemanticExpression.Local local:
                Add(_localWrites, (block, local.Id), index);
                break;
            case SemanticExpression.Parameter parameter:
                Add(_parameterWrites, (block, parameter.Index), index);
                break;
        }
    }

    /// <summary>
    /// <see cref="SemanticStatement.StoreIntrinsic"/> 地址部分指向的值类型局部 / 形参（直接基址、`ptr.add(v, off)`、或值类型字段链的根）。
    /// </summary>
    private static IEnumerable<SemanticExpression> StoreValueRoots(SemanticStatement.StoreIntrinsic store)
    {
        var arguments = store.Arguments;
        if (arguments.Length < 2)
        {
            yield break;
        }

        var start = store.KnownAddressStart
            ?? (arguments.Length >= 3 && SemanticConstants.TryInt64(arguments[^1], out _)
                ? arguments.Length - 2
                : arguments.Length - 1);
        for (var i = start; i < arguments.Length; i++)
        {
            var address = arguments[i];
            if (JointSolver.UnifiedMemoryFacts.TryAddress(address, out var peeled, out _))
            {
                address = peeled;
            }

            switch (address)
            {
                case SemanticExpression.Local { Type: TypeConstraint.ManagedValue } or SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue }:
                    yield return address;
                    break;
                case SemanticExpression.Field field when ValueRoot(field) is { } root:
                    yield return root;
                    break;
            }
        }
    }

    /// <summary>
    /// 字段读写的接收者链一路都是值类型（或停在 SIMD 寄存器上的 HFA：<c>v1:f64.y</c>）、根是局部或形参时给出那个根
    /// （读写的是那颗值自己，不经堆）；链上有引用类型（对象、数组、byref）或可能是指针的整数就不是。
    /// </summary>
    private static SemanticExpression? ValueRoot(SemanticExpression.Field field)
    {
        SemanticExpression? current = field.Receiver;
        for (var depth = 0; depth < 16 && current is not null; depth++)
        {
            if (current.Type is not (TypeConstraint.ManagedValue or TypeConstraint.Float))
            {
                return null;
            }

            switch (current)
            {
                case SemanticExpression.Local:
                    return current;
                case SemanticExpression.Parameter param:
                    // `this`（值类型方法里是调用方存储地址）以及 `ref`/`out`/`in` 形参（ByRefParameterAccessFolding.IsByRef）
                    // 均指向调用方/堆上的别名存储，绝不是本方法私有的栈值副本！
                    return param.Index >= 0 && !ByRefParameterAccessFolding.IsByRef(param) ? param : null;
                case SemanticExpression.Field { IsStatic: false } inner:
                    current = inner.Receiver;
                    continue;
                // 折回的 getter 在二进制里就是一次字段读（`s.value.z`：value 是内联的属性读），链照样往里走。
                case SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: not null, Receiver: { } inlined }:
                    current = inlined;
                    continue;
                default:
                    return null;
            }
        }

        return null;
    }

    /// <summary>
    /// 局部在赋值之外有没有被就地改写过（字段写、作接收者调实例方法、按引用交出）。只赋一次又没被就地改写的局部，
    /// 定义之后一直是那一个值：在定义处从它身上读出来的东西，到哪个使用点都还是它的。
    /// </summary>
    public bool IsWrittenInPlace(int local) =>
        _localWrites.Any(entry => entry.Key.Local == local
            && entry.Value.Count != (_localAssignments.TryGetValue(entry.Key, out var assigned) ? assigned.Count : 0));

    private List<int> DefinitionSites(int local, int block, bool assignmentsOnly = false) =>
        (assignmentsOnly ? _localAssignments : _localWrites).TryGetValue((block, local), out var sites) ? sites : [];

    /// <summary>每块入口处的状态：从某个定义点干净地 / 带着写走到这里。</summary>
    private Dictionary<int, Entry> Entries(int local, SemanticExpression definition, Reads reads, StabilityMode mode, bool assignmentsOnly = false)
    {
        // 同一个局部可以拿不同的定义式来问（拷贝链上先按直接的源、再按落到的根）：读的东西不同，入口状态要重算。
        if (_entries.TryGetValue((local, mode, assignmentsOnly), out var cached) && ReferenceEquals(cached.Definition, definition))
        {
            return cached.Entries;
        }

        var indirect = _indirectTargets ??= SemanticReachability.IndirectTargets(_method);

        var entries = new Dictionary<int, Entry>();
        var pending = new Queue<int>();
        void Reach(int block, Entry state)
        {
            var before = entries.GetValueOrDefault(block);
            if ((before | state) != before)
            {
                entries[block] = before | state;
                pending.Enqueue(block);
            }
        }

        void Leave(SemanticBlock block, Entry exit)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                Reach(successor, exit);
            }

            // 跳转表的目标不在语句里：没有语句前驱、又不是落地点的块都算间接分支的后继。
            if (indirect.Count > 0 && block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch))
            {
                foreach (var successor in indirect)
                {
                    Reach(successor, exit);
                }
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                // 抛出点在块中间，抛之前写了多少说不清。
                foreach (var successor in block.ExceptionSuccessors)
                {
                    Reach(successor, Entry.Dirty);
                }
            }
        }

        // 这一段里没有赋值的局部：定义在段外（结构化片段带进来的外层到达定义），入口处还是那颗值。
        var hasDefinitions = assignmentsOnly
            ? _localAssignments.Keys.Any(key => key.Local == local)
            : _writtenLocals.Contains(local);
        if (!hasDefinitions)
        {
            Reach(_method.EntryBlockId, Entry.Clean);
        }

        foreach (var block in _method.Blocks)
        {
            var sites = DefinitionSites(local, block.Id, assignmentsOnly);
            if (sites.Count > 0)
            {
                var last = sites.Max();
                Leave(block, Clobbers(block.Id, last + 1, block.Statements.Length, reads) ? Entry.Dirty : Entry.Clean);
            }
        }

        while (pending.TryDequeue(out var current))
        {
            if (!_blocks.TryGetValue(current, out var block) || DefinitionSites(local, current, assignmentsOnly).Count > 0)
            {
                // 再定义的块从自己的定义点重新开始，入口状态不往下传。
                continue;
            }

            var state = entries[current];
            var exit = state & Entry.Dirty;
            if (state.HasFlag(Entry.Clean))
            {
                exit |= Clobbers(current, 0, block.Statements.Length, reads) ? Entry.Dirty : Entry.Clean;
            }

            Leave(block, exit);
        }

        _entries[(local, mode, assignmentsOnly)] = (definition, entries);
        return entries;
    }

    /// <summary>[from, to) 里有没有写到定义式读的东西。</summary>
    private bool Clobbers(
        int block,
        int from,
        int to,
        Reads reads,
        Func<int, IReadOnlyList<SemanticStatement>?>? sameBlockReplacement = null)
    {
        if (from >= to)
        {
            return false;
        }

        if (reads.Memory && _memoryWrites.TryGetValue(block, out var writes))
        {
            var readRegion = reads.Region == StorageRegion.None ? StorageRegion.Any : reads.Region;
            var statements = _blocks[block].Statements;
            foreach (var index in writes)
            {
                if (index < from || index >= to)
                {
                    continue;
                }

                if (sameBlockReplacement?.Invoke(index) is { } replaced)
                {
                    foreach (var rep in replaced)
                    {
                        if (WritesMemory(rep) && StatementClobbersMemory(rep, readRegion, reads.PreciseReads))
                        {
                            return true;
                        }
                    }

                    continue;
                }

                if (StatementClobbersMemory(statements[index], readRegion, reads.PreciseReads))
                {
                    return true;
                }
            }
        }

        foreach (var local in reads.Locals)
        {
            if (_localWrites.TryGetValue((block, local), out var sites)
                && sites.Any(index => index >= from && index < to))
            {
                return true;
            }
        }

        foreach (var parameter in reads.Parameters)
        {
            if (_parameterWrites.TryGetValue((block, parameter), out var sites)
                && sites.Any(index => index >= from && index < to))
            {
                return true;
            }
        }

        // 只当地址基址用的值类型局部 / 形参：整颗另赋才算（见 Reads.AddressedLocals）。
        foreach (var local in reads.AddressedLocals)
        {
            if (_localAssignments.TryGetValue((block, local), out var sites)
                && sites.Any(index => index >= from && index < to))
            {
                return true;
            }
        }

        foreach (var parameter in reads.AddressedParameters)
        {
            if (_parameterAssignments.TryGetValue((block, parameter), out var sites)
                && sites.Any(index => index >= from && index < to))
            {
                return true;
            }
        }

        return false;
    }

    private bool StatementClobbersMemory(
        SemanticStatement statement,
        StorageRegion readRegion,
        System.Collections.Immutable.ImmutableArray<AccessRoot>? preciseReads)
    {
        if (readRegion == StorageRegion.Any && preciseReads is null)
        {
            return true;
        }

        if (readRegion != StorageRegion.Any)
        {
            _regions ??= new StorageRegions(_definitions ??= SemanticDefinitions.Collect(_method));
            if (!StorageRegions.MayOverlap(readRegion, _regions.Written(statement)))
            {
                return false;
            }
        }

        if (preciseReads is { } reads
            && PreciseWriteRoot(statement) is { } preciseWrite
            && !AnyPreciseOverlap(reads, preciseWrite))
        {
            return false;
        }

        return true;
    }

    /// <summary>可能写内存的语句：非局部目标的赋值、存储内建、调用 / 分配 / 运行期调用。</summary>
    public static bool WritesMemory(SemanticStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence:
                return true;
            case SemanticStatement.Assign { Target: SemanticExpression.Parameter param }
                when ByRefParameterAccessFolding.IsByRef(param):
                return true;
            case SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } }:
                return true;
            case SemanticStatement.Assign { Target: not (SemanticExpression.Local or SemanticExpression.Parameter) }:
                return true;
        }

        return SemanticExpressionWalk.All(statement).Any(EvaluationWritesMemory);
    }

    /// <summary>求值这一个节点本身（子表达式另算）可能写内存：调用 / 分配 / 运行期调用。</summary>
    public static bool EvaluationWritesMemory(SemanticExpression expression) => EvaluationEffects.WritesMemory(expression);

    /// <summary>不写内存的运行期内建：读、指针算术、条件码、值拼装、元数据句柄、只在寄存器里算的 arm64 指令。</summary>
    internal static bool IsPureIntrinsic(string name) =>
        name.StartsWith("load.", StringComparison.Ordinal)
        || name.StartsWith("truncateload.", StringComparison.Ordinal)
        || name.StartsWith("ptr.", StringComparison.Ordinal)
        || name.StartsWith("condition.", StringComparison.Ordinal)
        || name.StartsWith("insert.", StringComparison.Ordinal)
        || name.StartsWith("metadata.", StringComparison.Ordinal)
        || name.StartsWith("typeof:", StringComparison.Ordinal)
        || name.StartsWith("runtime.icall:", StringComparison.Ordinal)
        || name.StartsWith("local.function:", StringComparison.Ordinal)
        || name.StartsWith("abi.", StringComparison.Ordinal)
        || name.StartsWith("ssa.", StringComparison.Ordinal)
        || name is "runtime.methodinfo" or "runtime.shared_return" or "runtime.structure_return"
            or "il2cpp.virtual" or "il2cpp.interface"
            or "frame.reloaded_pointer" or "ReadGlobal"
            or Structuring.StructuredCxxPersonality.CaughtExceptionName
            or Structuring.StructuredCxxPersonality.CaughtWrapperName
            or "Default" or "cselect" or "const.lookup" or "sizeof" or "Uninitialized"
            or "stack.argument" or "analyst.read" or "cast"
            or "to.pointer" or "from.pointer" or "ToPointer" or "FromPointer"
        || IsRegisterOnlyArm64Intrinsic(name);

    /// <summary>保留助记符、只读写寄存器与标志的 arm64 内建（见 <see cref="IsRegisterOnlyArm64"/>）。</summary>
    internal static bool IsRegisterOnlyArm64Intrinsic(string name) =>
        name.StartsWith("arm64.", StringComparison.Ordinal) && IsRegisterOnlyArm64(name["arm64.".Length..]);

    internal static bool IsAcquireOrExclusiveArm64Intrinsic(string name)
    {
        if (!name.StartsWith("arm64.", StringComparison.Ordinal))
        {
            return false;
        }

        var mnemonic = name["arm64.".Length..];
        return mnemonic.StartsWith("ldar", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldax", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldxr", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldapr", StringComparison.Ordinal)
            || mnemonic is "ldxp" or "ldaxp";
    }

    internal static bool IsArm64MemoryLoadIntrinsic(string name)
    {
        if (!name.StartsWith("arm64.", StringComparison.Ordinal))
        {
            return false;
        }

        var mnemonic = name["arm64.".Length..];
        return !mnemonic.EndsWith("_writeback", StringComparison.Ordinal)
            && mnemonic.StartsWith("ld", StringComparison.Ordinal);
    }

    /// <summary>
    /// 保留助记符的 arm64 内建（<c>arm64.fcmgt</c>、<c>arm64.bit</c>、<c>arm64.lane_splat</c>、<c>arm64.condition.ls</c>…）
    /// 只读写寄存器与标志。按 ISA 会写内存、建立获取/独占屏障或修改系统状态的包括存储（<c>st*</c>）、原子读改写
    /// （<c>cas*</c> / <c>swp*</c> / <c>ldadd*</c> / <c>ldclr*</c> / <c>ldeor*</c> / <c>ldset*</c> / <c>ld[su]max*</c> / <c>ld[su]min*</c>）、
    /// 获取/独占加载（<c>ldar*</c> / <c>ldax*</c> / <c>ldxr*</c> / <c>ldxp</c> / <c>ldapr*</c>）、
    /// 缓存 / TLB 维护、系统寄存器写、异常与屏障指令；回写后的基址（<c>*_writeback</c>）只是寄存器值。
    /// </summary>
    private static bool IsRegisterOnlyArm64(string mnemonic) =>
        mnemonic.EndsWith("_writeback", StringComparison.Ordinal)
        || !(mnemonic.StartsWith("st", StringComparison.Ordinal)
            || mnemonic.StartsWith("cas", StringComparison.Ordinal)
            || mnemonic.StartsWith("swp", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldar", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldax", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldxr", StringComparison.Ordinal)
            || mnemonic.StartsWith("ldapr", StringComparison.Ordinal)
            || mnemonic is "ldxp" or "ldaxp"
            || AtomicLoadOperations.Any(prefix => mnemonic.StartsWith(prefix, StringComparison.Ordinal))
            || mnemonic is "dc" or "ic" or "at" or "tlbi" or "sys" or "sysl" or "msr" or "svc" or "hvc" or "smc"
                or "brk" or "hlt" or "dmb" or "dsb" or "isb" or "clrex");

    private static readonly string[] AtomicLoadOperations =
        ["ldadd", "ldclr", "ldeor", "ldset", "ldsmax", "ldsmin", "ldumax", "ldumin"];

    private static void Add<TKey>(Dictionary<TKey, List<int>> map, TKey key, int index)
        where TKey : notnull
    {
        if (!map.TryGetValue(key, out var list))
        {
            map[key] = list = [];
        }

        list.Add(index);
    }

    /// <summary>
    /// 定义式读到的可变状态。<see cref="AddressedLocals"/> / <see cref="AddressedParameters"/>：定义式整个是「值类型局部 / 形参 ± 常数」
    /// （<c>x21 = store_writeback(v, 8)</c>，前变址写留下的字段地址；<c>ptr.add(v, 16)</c>）。值类型的局部是一处存储，拿它当地址算术的基址
    /// 说的是这处存储里的一个地址，不读它的内容：往 v 的字段里写、把 v 按引用交出去、在 v 上调实例方法都不改这个地址。
    /// 只有整颗另赋才算——寄存器里装的可能是别处一颗值的地址（按地址传的大结构体），另赋之后指的就是另一处了。
    /// </summary>
    private enum AccessRootKind
    {
        ClassField,
        ClassOffsetRange,
        StaticField,
        ArrayElement
    }

    private readonly record struct AccessRoot(
        AccessRootKind Kind,
        FieldKey Field,
        int? ArrayLocal,
        bool IsWide = false,
        long Offset = -1,
        int Width = 0);

    /// <summary>
    /// 按 ECMA-335 托管对象模型提取一次精确内存读的根：
    /// 静态字段、引用类型实例字段（不含宽读，宽读会跨到相邻字段）、对象上带固定偏移与宽度的未解 load、或数组元素。
    /// 嵌套值类型字段一路往上走到最外层字段（保证联合体/显式布局结构体里的不同成员落到同一个最外层字段键，保守相交）。
    /// </summary>
    private static AccessRoot? TryPreciseReadRoot(
        SemanticExpression node,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        node switch
        {
            SemanticExpression.Field field => TryPreciseFieldRoot(field, allowWideOnArray: true, definitions),
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } accessed, Receiver: { } receiver } getter =>
                TryPreciseFieldRoot(new SemanticExpression.Field(accessed, receiver, false, getter.Type, getter.Evidence), allowWideOnArray: true, definitions),
            SemanticExpression.ArrayElement element => new AccessRoot(AccessRootKind.ArrayElement, default, UnwrapLocal(element.Array, definitions)),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [{ Type: TypeConstraint.ManagedReference { Type: { } owner } }, var offsetExpr],
                AccessWidth: > 0 and var width
            } when !ManagedArrayType.IsArray(owner) && SemanticConstants.TryInt64(offsetExpr, out var offset) && offset >= 0 =>
                new AccessRoot(AccessRootKind.ClassOffsetRange, new FieldKey(owner, string.Empty), null, false, offset, width),
            _ => null
        };

    private AccessRoot? PreciseWriteRoot(SemanticStatement statement)
    {
        _preciseWrites ??= new Dictionary<SemanticStatement, AccessRoot?>(ReferenceEqualityComparer.Instance);
        if (_preciseWrites.TryGetValue(statement, out var known))
        {
            return known;
        }

        _definitions ??= SemanticDefinitions.Collect(_method);
        AccessRoot? root = null;
        if (!SemanticExpressionWalk.All(statement).Any(EvaluationEffects.WritesMemory)
            && statement is SemanticStatement.Assign assign)
        {
            root = assign.Target switch
            {
                SemanticExpression.Field field => TryPreciseFieldRoot(field, allowWideOnArray: false, _definitions),
                SemanticExpression.ArrayElement element => new AccessRoot(AccessRootKind.ArrayElement, default, UnwrapLocal(element.Array, _definitions)),
                _ => null
            };
        }

        _preciseWrites[statement] = root;
        return root;
    }

    private static AccessRoot? TryPreciseFieldRoot(
        SemanticExpression.Field field,
        bool allowWideOnArray,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var isWide = WideAccessEvidence.Read(field.Evidence) is not null;
        var current = field;
        for (var depth = 0; depth < 16; depth++)
        {
            if (current.IsStatic)
            {
                return new AccessRoot(AccessRootKind.StaticField, current.Key, null, isWide);
            }

            if (current.Receiver is not { } receiver)
            {
                return null;
            }

            if (receiver.Type is TypeConstraint.ManagedReference)
            {
                return new AccessRoot(AccessRootKind.ClassField, current.Key, null, isWide);
            }

            if (receiver is SemanticExpression.ArrayElement element)
            {
                return isWide && !allowWideOnArray
                    ? null
                    : new AccessRoot(AccessRootKind.ArrayElement, default, UnwrapLocal(element.Array, definitions));
            }

            if (receiver.Type is TypeConstraint.ManagedValue)
            {
                if (receiver is SemanticExpression.Field inner)
                {
                    current = inner;
                    continue;
                }

                if (receiver is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } accessed, Receiver: { } inlined } getter)
                {
                    current = new SemanticExpression.Field(accessed, inlined, false, getter.Type, getter.Evidence);
                    continue;
                }
            }

            return null;
        }

        return null;
    }

    private static int? UnwrapLocal(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 8 && current is SemanticExpression.Local local; depth++)
        {
            if (definitions.TryGetValue(local.Id, out var next) && next is SemanticExpression.Local)
            {
                current = next;
                continue;
            }

            return local.Id;
        }

        return null;
    }

    private bool AnyPreciseOverlap(System.Collections.Immutable.ImmutableArray<AccessRoot> reads, AccessRoot write)
    {
        foreach (var read in reads)
        {
            if (MayPreciseOverlap(read, write))
            {
                return true;
            }
        }

        return false;
    }

    private bool MayPreciseOverlap(AccessRoot read, AccessRoot write)
    {
        if (read.Kind == AccessRootKind.ClassOffsetRange)
        {
            if (write.Kind is AccessRootKind.StaticField or AccessRootKind.ArrayElement)
            {
                return false;
            }

            if (write.Kind == AccessRootKind.ClassField)
            {
                if (write.IsWide)
                {
                    return true;
                }

                if (CurrentInitOnlyFields.Value is IInstanceFieldLookup lookup
                    && lookup.InstanceFieldOffset(write.Field) is { } writeOffset
                    && FieldByteWidth(write.Field, writeOffset, lookup, _method.Method.DeclaringType, _pointerSize) is > 0 and var writeWidth)
                {
                    return read.Offset < writeOffset + writeWidth && writeOffset < read.Offset + read.Width;
                }
            }

            return true;
        }

        if (read.Kind != write.Kind)
        {
            // ECMA-335 托管对象模型：静态存储、引用类型实例字段与数组元素三者互不相交。
            return false;
        }

        return read.Kind switch
        {
            AccessRootKind.StaticField or AccessRootKind.ClassField =>
                read.IsWide
                || write.IsWide
                || (read.Field.Name == write.Field.Name
                    && TypeKey.SameDefinition(read.Field.DeclaringType, write.Field.DeclaringType))
                || (read.Kind == AccessRootKind.ClassField
                    && TypeKey.SameDefinition(read.Field.DeclaringType, write.Field.DeclaringType)
                    && FieldsOverlapExplicitly(read.Field, write.Field, _method.Method.DeclaringType, _pointerSize)),
            AccessRootKind.ArrayElement =>
                (read.ArrayLocal is { } same && same == write.ArrayLocal)
                || !(write.ArrayLocal is { } writtenLocal && IsFreshNonEscapingArray(writtenLocal)
                    || read.ArrayLocal is { } readLocal && IsFreshNonEscapingArray(readLocal)),
            _ => true
        };
    }

    /// <summary>
    /// 显式布局联合体（<c>[StructLayout(LayoutKind.Explicit)]</c>，如 <c>Color32.rgba</c> 与 <c>Color32.r</c>）：
    /// 同一类型上两个不同名字的字段若字节偏移区间重叠，则必然互为别名。
    /// 同时支持引用类型（<see cref="IInstanceFieldLookup.InstanceFieldOffset(FieldKey)"/>）与值类型
    /// （<see cref="IInstanceFieldLookup.CompleteUnboxedInstanceFields"/>）。
    /// </summary>
    private static bool FieldsOverlapExplicitly(FieldKey left, FieldKey right, TypeKey context, int pointerSize = 8) =>
        CurrentInitOnlyFields.Value is IInstanceFieldLookup lookup
        && FieldsOverlapExplicitly(left, right, lookup, context, pointerSize);

    internal static bool FieldsOverlapExplicitly(
        FieldKey left,
        FieldKey right,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize = 8)
    {
        if (!TryFieldOffsetAndWidth(left, lookup, context, out var leftOff, out var leftWidth, pointerSize)
            || !TryFieldOffsetAndWidth(right, lookup, context, out var rightOff, out var rightWidth, pointerSize))
        {
            return false;
        }

        if (leftWidth <= 0 || rightWidth <= 0)
        {
            return leftOff == rightOff;
        }

        return leftOff < rightOff + rightWidth && rightOff < leftOff + leftWidth;
    }

    private static bool TryFieldOffsetAndWidth(
        FieldKey field,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out long offset,
        out int width,
        int pointerSize = 8)
    {
        if (lookup.InstanceFieldOffset(field) is { } refOffset)
        {
            offset = refOffset;
            width = FieldByteWidth(field, refOffset, lookup, context, pointerSize);
            return true;
        }

        if (lookup.CompleteUnboxedInstanceFields(field.DeclaringType, context) is { } valueFields)
        {
            foreach (var (fieldOff, binding) in valueFields)
            {
                if (binding.Key.Name == field.Name)
                {
                    offset = fieldOff;
                    width = TypeByteWidth(binding.Type, lookup, context, pointerSize);
                    return true;
                }
            }
        }

        offset = 0;
        width = 0;
        return false;
    }

    private static int FieldByteWidth(FieldKey field, long offset, IInstanceFieldLookup lookup, TypeKey context, int pointerSize = 8)
    {
        // 先按字段名查，避免显式布局联合体（如 Color32 偏移 0 同占 int rgba 与 byte r）按偏移查询返回歧义 null 或错选窄字段。
        var resolved = lookup.FindInstanceFieldByName(field.DeclaringType, field.Name)
            ?? lookup.FindInstanceField(field.DeclaringType, offset, context);
        return resolved is null ? 0 : TypeByteWidth(resolved.Type, lookup, context, pointerSize);
    }

    private static int TypeByteWidth(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context, int pointerSize = 8) =>
        type switch
        {
            TypeConstraint.Integer { Width: > 0 and var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Float { Width: > 0 and var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => Math.Max(1, bits / 8),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerSize == 4 ? 4 : 8,
            TypeConstraint.ManagedValue { Type: var valueType } => lookup.UnboxedInstanceSize(valueType, context) ?? 0,
            _ => 0
        };

    /// <summary>
    /// 本方法内单次 <c>new T[…]</c> 分配且从未逃逸（从未存入字段/数组/内存、未传给调用、未拷给其他局部，仅用于索引、取长、判空或作为返回值返回）的数组局部：
    /// 新分配的对象身份与方法内所有既有引用（形参、字段读等）必然互不别名。
    /// </summary>
    private bool IsFreshNonEscapingArray(int localId)
    {
        _freshNonEscapingArrays ??= CollectFreshNonEscapingArrays();
        return _freshNonEscapingArrays.Contains(localId);
    }

    private HashSet<int> CollectFreshNonEscapingArrays()
    {
        _definitions ??= SemanticDefinitions.Collect(_method);
        var candidates = new HashSet<int>();
        foreach (var (id, definition) in _definitions)
        {
            if (definition is SemanticExpression.NewArray)
            {
                candidates.Add(id);
            }
        }

        if (candidates.Count == 0)
        {
            return candidates;
        }

        foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.NewArray }
                    when candidates.Contains(target.Id):
                    foreach (var child in SemanticExpressionWalk.Children(statement is SemanticStatement.Assign a ? a.Value : null!))
                    {
                        CheckEscapes(child, candidates);
                    }
                    break;
                case SemanticStatement.Return { Value: SemanticExpression.Local }:
                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        CheckEscapes(root, candidates);
                    }
                    break;
            }

            if (candidates.Count == 0)
            {
                break;
            }
        }

        return candidates;
    }

    private static void CheckEscapes(SemanticExpression expression, HashSet<int> candidates)
    {
        switch (expression)
        {
            case SemanticExpression.Local local:
                candidates.Remove(local.Id);
                return;
            // 取数组元素地址（&arr[i] / ref arr[i] / fixed）或被闭包捕获的数组会立即逃逸，不得豁免。
            case SemanticExpression.AddressOf or SemanticExpression.Lambda:
                foreach (var node in SemanticExpressionWalk.All(expression))
                {
                    if (node is SemanticExpression.Local escaped)
                    {
                        candidates.Remove(escaped.Id);
                    }
                }

                return;
            case SemanticExpression.Call call:
                if (call.Receiver is not null)
                {
                    CheckEscapes(call.Receiver, candidates);
                }

                for (var i = 0; i < call.Arguments.Length; i++)
                {
                    var arg = call.Arguments[i];
                    var isByRefArg = !call.ParameterTypes.IsDefaultOrEmpty
                        && i < call.ParameterTypes.Length
                        && call.ParameterTypes[i] is TypeConstraint.ManagedByRef;
                    if (isByRefArg)
                    {
                        foreach (var node in SemanticExpressionWalk.All(arg))
                        {
                            if (node is SemanticExpression.Local escaped)
                            {
                                candidates.Remove(escaped.Id);
                            }
                        }
                    }
                    else
                    {
                        CheckEscapes(arg, candidates);
                    }
                }

                return;
            case SemanticExpression.ArrayElement element:
                if (element.Type is TypeConstraint.ManagedByRef)
                {
                    foreach (var node in SemanticExpressionWalk.All(element))
                    {
                        if (node is SemanticExpression.Local escaped)
                        {
                            candidates.Remove(escaped.Id);
                        }
                    }

                    return;
                }

                foreach (var child in SemanticExpressionWalk.Children(element))
                {
                    if (ReferenceEquals(child, element.Array) && element.Array is SemanticExpression.Local)
                    {
                        continue;
                    }

                    CheckEscapes(child, candidates);
                }

                return;
            case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local, Key.Name: "Length" or "LongLength" }:
                return;
            case SemanticExpression.RuntimeIntrinsic { Name: "array.length", Arguments: [SemanticExpression.Local] }:
                return;
            case SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Local, Right: SemanticExpression.Constant }:
            case SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Constant, Right: SemanticExpression.Local }:
                return;
            default:
                foreach (var child in SemanticExpressionWalk.Children(expression))
                {
                    CheckEscapes(child, candidates);
                }

                return;
        }
    }

    private sealed record Reads(
        bool Memory,
        HashSet<int> Locals,
        HashSet<int> Parameters,
        HashSet<int> AddressedLocals,
        HashSet<int> AddressedParameters,
        StorageRegion Region = StorageRegion.Any,
        System.Collections.Immutable.ImmutableArray<AccessRoot>? PreciseReads = null)
    {
        private static readonly HashSet<int> None = [];

        public bool IsInvariant =>
            !Memory && Locals.Count == 0 && Parameters.Count == 0 && AddressedLocals.Count == 0 && AddressedParameters.Count == 0;

        public static Reads Of(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            ImmutableStorage? immutable = null,
            HashSet<int>? addressTakenLocals = null)
        {
            if (JointSolver.UnifiedMemoryFacts.TryAddress(expression, out var storage, out _) && storage.Type is TypeConstraint.ManagedValue)
            {
                switch (storage)
                {
                    case SemanticExpression.Local addressed:
                        return new Reads(false, None, None, [addressed.Id], None);
                    case SemanticExpression.Parameter addressed:
                        return new Reads(false, None, None, None, [addressed.Index]);
                }
            }

            var memory = false;
            var locals = new HashSet<int>();
            var parameters = new HashSet<int>();
            foreach (var item in SemanticExpressionWalk.All(expression))
            {
                switch (item)
                {
                    case SemanticExpression.Local local:
                        locals.Add(local.Id);
                        if (local.Type is TypeConstraint.ManagedByRef
                            || addressTakenLocals?.Contains(local.Id) == true)
                        {
                            memory = true;
                        }

                        break;
                    case SemanticExpression.Parameter parameter:
                        parameters.Add(parameter.Index);
                        if (ByRefParameterAccessFolding.IsByRef(parameter))
                        {
                            memory = true;
                        }

                        break;
                    default:
                        memory |= IsMemoryRead(item, definitions, immutable, addressTakenLocals);
                        break;
                }
            }

            return new Reads(memory, locals, parameters, None, None);
        }

        /// <summary>
        /// 这一个结点本身（子表达式另算）读不读可变内存：在别处重算这个结点，中间隔着一次写内存就不一定还是同一个值。
        /// 局部与形参不在这里判（<see cref="Of"/> 另记），但 ref 局部与地址逃逸的局部需在此记入以便收集片区。
        /// </summary>
        public static bool IsMemoryRead(
            SemanticExpression item,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            ImmutableStorage? immutable,
            HashSet<int>? addressTakenLocals = null)
        {
            switch (item)
            {
                // 值类型局部 / 形参的字段：读的是那颗值自己（根局部另由 Local 分支记下）。
                case SemanticExpression.Field { IsStatic: false } valueField when ValueRoot(valueField) is not null:
                    return false;
                // 折回的 getter 与字段读同账：读值类型局部自己的字段（v.get_HasValue()）同样不经内存。
                case SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } accessed, Receiver: { } receiver } getter
                    when ValueRoot(new SemanticExpression.Field(accessed, receiver, false, getter.Type, getter.Evidence)) is not null:
                    return false;
                // 纯数学调用（Mathf.Min）与值类型纯查询（n.HasValue / v.magnitude）只看接收者与实参，接收者与实参另由各分支记下。
                case SemanticExpression.Call pure when KnownPureCalls.IsPure(pure) || KnownPureCalls.IsPureValueQuery(pure):
                    return false;
                // readonly 字段（见 ImmutableStorage）：接收者另由各分支记下。
                case SemanticExpression.Field readOnly when immutable?.Field(readOnly) == true:
                    return false;
                case SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } accessed, Receiver: { } receiver } getter
                    when immutable?.Field(new SemanticExpression.Field(accessed, receiver, false, getter.Type, getter.Evidence)) == true:
                    return false;
                case SemanticExpression.RuntimeIntrinsic readOnlyLoad when immutable?.Load(readOnlyLoad) == true:
                    return false;
                // 值类型局部 / 按值形参上按常数位移的读：同字段读一样读的是那颗值自己（根局部另由 Local 分支记下）。
                case SemanticExpression.RuntimeIntrinsic valueLoad when SemanticForwarding.IsValueOffsetLoad(valueLoad):
                    return false;
                // 调用、分配、栈分配、指针解引用在别处重算不是同一个值（读到的状态、对象身份或原生/托管指针目标都会变）。
                case SemanticExpression.Field
                    or SemanticExpression.ArrayElement
                    or SemanticExpression.Dereference
                    or SemanticExpression.Call
                    or SemanticExpression.NewArray
                    or SemanticExpression.StackAlloc
                    or SemanticExpression.Await
                    or SemanticExpression.NewObject { Type: not TypeConstraint.ManagedValue }:
                    return true;
                case SemanticExpression.NewObject structCtor when !KnownPureCalls.IsPure(structCtor):
                    return true;
                case SemanticExpression.Parameter param when ByRefParameterAccessFolding.IsByRef(param):
                    return true;
                case SemanticExpression.Local local
                    when local.Type is TypeConstraint.ManagedByRef
                        || addressTakenLocals?.Contains(local.Id) == true:
                    return true;
                // 已绑定的运行时操作读不读内存按操作的效果表（拆箱/屏障/原子/调用等）。
                case SemanticExpression.RuntimeIntrinsic { Operation: { } operation }
                    when (HelperOperationMap.DefaultEffects(operation)
                        & (HelperEffect.ReadsMemory | HelperEffect.WritesMemory | HelperEffect.Allocates | HelperEffect.DispatchesCall | HelperEffect.InvokesManagedCode)) != 0:
                    return true;
                // 取寄存器 / 聚合值的一条 lane（load.compound_part、load.register_lane）不经内存。
                case SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
                    when (name.StartsWith("load.", StringComparison.Ordinal)
                        || name.StartsWith("truncateload.", StringComparison.Ordinal))
                    && name is not ("load.compound_part" or RegisterLanes.Load)
                    && !intrinsic.Arguments.All(IsConstantAddress)
                    && !IsClassRead(intrinsic, definitions, 0):
                    return true;
                // 调用、原子、获取/独占 ARM64 加载、普通 ARM64 访存加载或其他非纯运行期内建均可能读内存。
                case SemanticExpression.RuntimeIntrinsic { Name: var name }
                    when name.StartsWith("call.", StringComparison.Ordinal)
                        || name.StartsWith("atomic.", StringComparison.Ordinal)
                        || IsArm64MemoryLoadIntrinsic(name)
                        || !IsPureIntrinsic(name):
                    return true;
                default:
                    return false;
            }
        }

        /// <summary>
        /// 读对象头（托管引用偏移 0 的 klass 指针）或顺着它读 <c>Il2CppClass</c>（vtable 槽、接口表）：
        /// 对象活着时它的类不会变，类结构在对象分配（<c>Object::New</c> 先 <c>Class::Init</c>）之后不再改。
        /// </summary>
        private static bool IsClassRead(
            SemanticExpression.RuntimeIntrinsic load,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            int depth)
        {
            if (ObjectHeaderLoad.Is(load))
            {
                return true;
            }

            return depth < 4
                && load.Arguments.Length > 0
                && IsClassPointer(load.Arguments[0], definitions, depth + 1);
        }

        private static bool IsClassPointer(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            int depth) =>
            expression switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load =>
                    IsClassRead(load, definitions, depth),
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] } =>
                    IsClassPointer(left, definitions, depth) || IsClassPointer(right, definitions, depth),
                SemanticExpression.Local local when depth < 4 && definitions.TryGetValue(local.Id, out var definition) =>
                    IsClassPointer(definition, definitions, depth + 1),
                _ => false
            };

        /// <summary>常量地址（rodata / 元数据页）：只由常量与指针算术拼成。</summary>
        private static bool IsConstantAddress(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).All(item => item switch
            {
                SemanticExpression.Constant or SemanticExpression.Binary or SemanticExpression.Unary => true,
                SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                    name.StartsWith("ptr.", StringComparison.Ordinal) || name.StartsWith("metadata.", StringComparison.Ordinal),
                _ => false
            });
    }
}

/// <summary>一颗值重新求值时依赖的可变状态（<see cref="SemanticValueStability.DependenciesOf"/>）。</summary>
/// <param name="Memory">读的内存落在哪些片区；不读内存为 <see cref="StorageRegion.None"/>。</param>
/// <param name="AddressedLocals">只当地址基址用的值类型局部：整颗另赋才算改。</param>
internal sealed record ValueDependencies(
    StorageRegion Memory,
    IReadOnlySet<int> Locals,
    IReadOnlySet<int> Parameters,
    IReadOnlySet<int> AddressedLocals,
    IReadOnlySet<int> AddressedParameters)
{
    public bool IsInvariant =>
        Memory == StorageRegion.None
        && Locals.Count == 0
        && Parameters.Count == 0
        && AddressedLocals.Count == 0
        && AddressedParameters.Count == 0;
}

/// <summary>一条语句执行完改掉的状态（<see cref="SemanticValueStability.WritesAt"/>）。</summary>
/// <param name="Locals">被改的局部：赋值、字段写、作接收者调实例方法、按引用交出。</param>
/// <param name="AssignedLocals">其中整颗另赋的。</param>
internal sealed record StatementWrites(
    StorageRegion Memory,
    IReadOnlyList<int> Locals,
    IReadOnlyList<int> AssignedLocals,
    IReadOnlyList<int> Parameters,
    IReadOnlyList<int> AssignedParameters)
{
    public static StatementWrites Nothing { get; } = new(StorageRegion.None, [], [], [], []);

    public bool IsNothing => Memory == StorageRegion.None && Locals.Count == 0 && Parameters.Count == 0;

    /// <summary>这条语句执行之后，<paramref name="value"/> 重新求值可能已经不是原来那个值。</summary>
    /// <param name="unchangedLocal">这条语句给这个局部赋的就是它原有的值（把存着它的那一格读回它自己）：不算改。</param>
    public bool Changes(ValueDependencies value, int? unchangedLocal = null)
    {
        ArgumentNullException.ThrowIfNull(value);
        if (StorageRegions.MayOverlap(Memory, value.Memory))
        {
            return true;
        }

        foreach (var local in Locals)
        {
            if (local != unchangedLocal && value.Locals.Contains(local))
            {
                return true;
            }
        }

        foreach (var parameter in Parameters)
        {
            if (value.Parameters.Contains(parameter))
            {
                return true;
            }
        }

        foreach (var local in AssignedLocals)
        {
            if (local != unchangedLocal && value.AddressedLocals.Contains(local))
            {
                return true;
            }
        }

        foreach (var parameter in AssignedParameters)
        {
            if (value.AddressedParameters.Contains(parameter))
            {
                return true;
            }
        }

        return false;
    }
}
