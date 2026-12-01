using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class LocalTypeSolver
{
    private enum FactKind
    {
        /// <summary>说明不了什么（Unknown 读、软 intrinsic、null）。</summary>
        None,

        /// <summary>硬托管引用类型。</summary>
        Strong,

        /// <summary>确定不是托管引用（整数算术、浮点、基元、内部指针、byref）。</summary>
        Blocking,

        /// <summary>硬的非基元值类型（结构体）。</summary>
        Value,

        /// <summary>强枚举类型（附带底层整数约束）。</summary>
        Enum,

        /// <summary>带指向类型的非托管指针（如 <c>byte*</c>、<c>int*</c>、<c>MyStruct*</c>）。</summary>
        Pointer
    }

    private readonly record struct Fact(
        FactKind Kind,
        TypeKey? Type = null,
        TypeConstraint? RawConstraint = null);

    private sealed partial class Solver(IInstanceFieldLookup? lookup, IMethodReturnTypeLookup? returns, TypeKey context)
    {
        private readonly Dictionary<int, TypeKey> _solved = [];
        private readonly Dictionary<int, TypeConstraint.Enum> _solvedEnums = [];
        private readonly Dictionary<int, TypeConstraint.NativePointer> _solvedPointers = [];
        private readonly HashSet<int> _conflicted = [];
        private readonly HashSet<int> _valueLocals = [];

        // 不动点每轮都对同一批定义重算事实，被调的 metadata 返回类型（逐个代换、并证据）与"是不是值类型"在一个方法里不变：
        // 按键记下来。以前至多 32 轮 × 每个调用各查一遍，这一趟占了导出四分之一的临时分配。
        private readonly Dictionary<MethodKey, TypeConstraint?> _returnTypes = [];
        private readonly Dictionary<TypeKey, bool> _valueTypes = [];

        private TypeConstraint? DeclaredReturn(MethodKey method)
        {
            if (!_returnTypes.TryGetValue(method, out var type))
            {
                type = returns?.MethodReturnType(method);
                _returnTypes[method] = type;
            }

            return type;
        }

        private bool IsValueType(TypeKey key)
        {
            if (!_valueTypes.TryGetValue(key, out var value))
            {
                value = lookup?.IsValueType(key, context) is true;
                _valueTypes[key] = value;
            }

            return value;
        }

        /// <summary>
        /// 是否使用 catch 异常事实。语义阶段早期的落地点识别（CxxLandingPadFolding 一系）按"异常是无类型局部"写成，
        /// 太早定型会让它收不掉 rethrow 的残渣；只在 Finish 末尾那次求解里用。
        /// </summary>
        public bool UseCatchFact { get; init; }

        /// <summary>只由 __cxa_begin_catch 定义的局部（Il2CppExceptionWrapper*）。</summary>
        public HashSet<int> Wrappers { get; init; } = [];

        /// <summary><c>load(wrapper, 0)</c> = wrapper-&gt;ex：被捕获的托管异常，至少是 System.Exception。</summary>
        private bool IsWrapperDeref(SemanticExpression.RuntimeIntrinsic load) =>
            load.Arguments.Length is 1 or 2
            && (load.Arguments.Length == 1 || AccessPathFacts.TryInteger(load.Arguments[1], out var offset) && offset == 0)
            && load.Arguments[0] switch
            {
                SemanticExpression.Local local => Wrappers.Contains(local.Id),
                var direct => IsBeginCatch(direct)
            };

        private bool IsNeutral(SemanticExpression value, FactKind? seenKind) => value switch
        {
            SemanticExpression.Constant { Value: null } => true,
            SemanticExpression.Constant constant => AccessPathFacts.TryInteger(constant, out var zero) && zero == 0,
            SemanticExpression.Local local => !_conflicted.Contains(local.Id),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var a, var b] } =>
                IsNeutralSelectArm(a) && IsNeutralSelectArm(b),
            SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r } when seenKind is null or FactKind.Pointer =>
                IsPendingPointerArithmetic(value is SemanticExpression.Binary { Operator: "+" }, l, r),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments: [var l, var r] } when seenKind is null or FactKind.Pointer =>
                IsPendingPointerArithmetic(
                    value is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" },
                    l,
                    r),
            _ => false
        };

        private bool IsNeutralSelectArm(SemanticExpression arm) => arm switch
        {
            SemanticExpression.Constant { Value: null } => true,
            SemanticExpression.Constant constant => AccessPathFacts.TryInteger(constant, out var zero) && zero == 0,
            SemanticExpression.Local local => !_conflicted.Contains(local.Id),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var a, var b] } =>
                IsNeutralSelectArm(a) && IsNeutralSelectArm(b),
            _ => false
        };

        private bool IsPendingPointerArithmetic(bool commutative, SemanticExpression left, SemanticExpression right) =>
            (left is SemanticExpression.Local l && !_conflicted.Contains(l.Id) && IsPointerOffset(right))
            || (commutative && right is SemanticExpression.Local r && !_conflicted.Contains(r.Id) && IsPointerOffset(left));

        private bool HasUnsolvedSource(SemanticExpression value, int selfId) => value switch
        {
            SemanticExpression.Local source =>
                source.Id != selfId
                && (_conflicted.Contains(source.Id)
                    || (!_solved.ContainsKey(source.Id)
                        && !_solvedEnums.ContainsKey(source.Id)
                        && !_solvedPointers.ContainsKey(source.Id))),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var a, var b] } =>
                HasUnsolvedSource(a, selfId) || HasUnsolvedSource(b, selfId),
            SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r } =>
                !_solvedPointers.ContainsKey(selfId)
                || HasUnsolvedPointerOperand(value is SemanticExpression.Binary { Operator: "+" }, l, r),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments: [var l, var r] } =>
                !_solvedPointers.ContainsKey(selfId)
                || HasUnsolvedPointerOperand(
                    value is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" },
                    l,
                    r),
            _ => false
        };

        private bool HasUnsolvedPointerOperand(bool commutative, SemanticExpression left, SemanticExpression right)
        {
            var leftFact = FactOf(left);
            var rightFact = FactOf(right);
            if (leftFact is { Kind: FactKind.Pointer, RawConstraint: TypeConstraint.NativePointer { Pointee: not null } }
                && rightFact.Kind != FactKind.Pointer
                && IsPointerOffset(right))
            {
                return false;
            }

            if (commutative
                && rightFact is { Kind: FactKind.Pointer, RawConstraint: TypeConstraint.NativePointer { Pointee: not null } }
                && leftFact.Kind != FactKind.Pointer
                && IsPointerOffset(left))
            {
                return false;
            }

            return true;
        }

        /// <summary>
        /// 乐观假设的校验：已定型局部若有一次定义（含 <c>ssa.select</c>/<c>cselect</c> 臂与指针算术）依赖最终没解出（或冲突）的局部，撤销它。返回是否有变化。
        /// </summary>
        public bool Verify(Dictionary<int, List<SemanticExpression>> definitions)
        {
            var changed = false;
            foreach (var (id, values) in definitions)
            {
                var hasAny = _solved.ContainsKey(id) || _solvedEnums.ContainsKey(id) || _solvedPointers.ContainsKey(id);
                if (!hasAny)
                {
                    continue;
                }

                if (values.Any(value => HasUnsolvedSource(value, id)))
                {
                    _solved.Remove(id);
                    _solvedEnums.Remove(id);
                    _solvedPointers.Remove(id);
                    _valueLocals.Remove(id);
                    _conflicted.Add(id);
                    changed = true;
                }
            }

            return changed;
        }

        /// <summary>这些局部从一开始就不定型（有使用没被定义覆盖）。</summary>
        public void Exclude(IEnumerable<int> ids) => _conflicted.UnionWith(ids);

        public bool Update(int id, List<SemanticExpression> values)
        {
            if (_conflicted.Contains(id))
            {
                return false;
            }

            TypeKey? joined = null;
            TypeConstraint.Enum? joinedEnum = null;
            TypeConstraint.NativePointer? joinedPointer = null;
            FactKind? seenKind = null;
            foreach (var value in values)
            {
                var fact = FactOf(value);
                if (fact.Kind == FactKind.None)
                {
                    // 只有 null / 0、"拷贝/选择/指针步进一个还没解出的局部"（乐观，事后校验）算中性；
                    // 别的说不清的定义（没解开的读、没解析的调用、intrinsic）在非严格 SSA 下可能是另一个值。
                    if (IsNeutral(value, seenKind))
                    {
                        continue;
                    }

                    Invalidate(id);
                    return true;
                }

                var conflict = fact.Kind == FactKind.Blocking
                    || seenKind is { } existingKind && existingKind != fact.Kind;
                if (!conflict)
                {
                    switch (fact.Kind)
                    {
                        case FactKind.Value:
                            joined = joined is not { } seenVal
                                ? fact.Type
                                : AccessPathFacts.SameType(seenVal, fact.Type!.Value) ? seenVal : null;
                            conflict = joined is null;
                            break;
                        case FactKind.Strong:
                            joined = joined is not { } seenRef
                                ? fact.Type
                                : Join(seenRef, fact.Type!.Value);
                            conflict = joined is null;
                            break;
                        case FactKind.Enum when fact.RawConstraint is TypeConstraint.Enum enumFact:
                            joinedEnum = joinedEnum is null
                                ? enumFact
                                : AccessPathFacts.SameType(joinedEnum.Type, enumFact.Type) ? joinedEnum : null;
                            conflict = joinedEnum is null;
                            break;
                        case FactKind.Pointer when fact.RawConstraint is TypeConstraint.NativePointer ptrFact:
                            joinedPointer = joinedPointer is null
                                ? ptrFact
                                : TypeConstraintShape.Same(joinedPointer, ptrFact) ? joinedPointer : null;
                            conflict = joinedPointer is null;
                            break;
                        default:
                            conflict = true;
                            break;
                    }

                    seenKind = fact.Kind;
                }

                if (conflict)
                {
                    Invalidate(id);
                    return true;
                }
            }

            switch (seenKind)
            {
                case FactKind.Enum when joinedEnum is not null:
                    if (_solvedEnums.TryGetValue(id, out var oldEnum)
                        && AccessPathFacts.SameType(oldEnum.Type, joinedEnum.Type))
                    {
                        return false;
                    }

                    _solvedEnums[id] = joinedEnum;
                    return true;

                case FactKind.Pointer when joinedPointer is not null:
                    if (_solvedPointers.TryGetValue(id, out var oldPtr)
                        && TypeConstraintShape.Same(oldPtr, joinedPointer))
                    {
                        return false;
                    }

                    _solvedPointers[id] = joinedPointer;
                    return true;

                case FactKind.Value or FactKind.Strong when joined is { } result:
                    if (_solved.TryGetValue(id, out var old) && AccessPathFacts.SameType(old, result))
                    {
                        return false;
                    }

                    _solved[id] = result;
                    if (seenKind == FactKind.Value)
                    {
                        _valueLocals.Add(id);
                    }

                    return true;

                default:
                    return false;
            }
        }

        private void Invalidate(int id)
        {
            _conflicted.Add(id);
            _solved.Remove(id);
            _solvedEnums.Remove(id);
            _solvedPointers.Remove(id);
            _valueLocals.Remove(id);
        }

        private Fact FactOf(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Local local => _conflicted.Contains(local.Id)
                ? new Fact(FactKind.Blocking)
                : _solved.TryGetValue(local.Id, out var solved)
                    ? new Fact(_valueLocals.Contains(local.Id) ? FactKind.Value : FactKind.Strong, solved)
                    : _solvedEnums.TryGetValue(local.Id, out var solvedEnum)
                        ? new Fact(FactKind.Enum, solvedEnum.Type, solvedEnum)
                        : _solvedPointers.TryGetValue(local.Id, out var solvedPtr)
                            ? new Fact(FactKind.Pointer, RawConstraint: solvedPtr)
                            : new Fact(FactKind.None),
            // 方法的 this（即便宿主是结构体，在 ARM64 与语义 IR 里始终是指向宿主的引用/指针而非值副本）：
            // 从溢出槽读回的 `x = this` 必须保持引用身份，绝不可降格成 ManagedValue 导致 DeadFrameStoreElimination 误删对 this 字段的写入。
            SemanticExpression.Parameter { Index: -1, Type: TypeConstraint.ManagedReference { Type: { } selfKey } } =>
                new Fact(FactKind.Strong, selfKey),
            SemanticExpression.Parameter parameter => OfDeclared(parameter.Type),
            SemanticExpression.Field field => OfDeclared(field.Type),
            SemanticExpression.ArrayElement element => OfDeclared(element.Type),
            SemanticExpression.NewObject created => IsValueType(created.ObjectType)
                ? IsPrimitiveKey(created.ObjectType) ? new Fact(FactKind.Blocking) : new Fact(FactKind.Value, created.ObjectType)
                : new Fact(FactKind.Strong, created.ObjectType),
            SemanticExpression.NewArray array => ArrayKey(array) is { } arrayKey
                ? new Fact(FactKind.Strong, arrayKey)
                : new Fact(FactKind.None),
            SemanticExpression.Call call => OfCall(call),
            SemanticExpression.Lambda { DelegateType: { } delegateType } => new Fact(FactKind.Strong, delegateType),
            SemanticExpression.Constant { Value: string, Type: TypeConstraint.ManagedReference { Type: { } stringKey } } =>
                new Fact(FactKind.Strong, stringKey),
            SemanticExpression.Constant { Value: null } => new Fact(FactKind.None),
            SemanticExpression.Constant constant when AccessPathFacts.TryInteger(constant, out var zero) && zero == 0 =>
                new Fact(FactKind.None),
            SemanticExpression.Constant => new Fact(FactKind.Blocking),
            SemanticExpression.Unary { Operator: "as", Type: TypeConstraint.ManagedReference { Type: { } cast } } =>
                new Fact(FactKind.Strong, cast),
            // 引用类型的显式转换 `(T)x`：成功就是 T（失败抛 InvalidCastException，到不了这里）。
            SemanticExpression.Unary { Operator: "cast", Type: TypeConstraint.ManagedReference { Type: { } converted } }
                when !IsValueKey(converted) => new Fact(FactKind.Strong, converted),
            SemanticExpression.Binary { Operator: "+" or "-", Left: var binLeft, Right: var binRight } bin =>
                OfPointerArithmetic(bin.Operator == "+", binLeft, binRight),
            SemanticExpression.Binary or SemanticExpression.Unary => new Fact(FactKind.Blocking),
            // caught.exception（CaughtExceptionLoadFolding / 落地点趟产出）就是被捕获的托管异常。
            SemanticExpression.RuntimeIntrinsic { Name: Structuring.StructuredCxxPersonality.CaughtExceptionName } =>
                new Fact(FactKind.Strong, SystemException),
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } wrapped when UseCatchFact && IsWrapperDeref(wrapped) =>
                new Fact(FactKind.Strong, SystemException),
            // csel 降层成 cselect（循环里「上次非空的那个」：`x = (y == null) ? x : y`），与 ssa.select 同理。
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var a, var b] } =>
                MergeSelectArms(a, b),
            // 指针算术：已定型非托管指针 T* +/- 整数仍是 T*；其他（托管对象或未知基址）仍是内部指针/阻塞。
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var addLeft, var addRight] } =>
                OfPointerArithmetic(commutative: true, addLeft, addRight),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments: [var subLeft, var subRight] } =>
                OfPointerArithmetic(commutative: false, subLeft, subRight),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" } =>
                new Fact(FactKind.Blocking),
            _ => new Fact(FactKind.None)
        };

        private Fact MergeSelectArms(SemanticExpression a, SemanticExpression b)
        {
            var left = FactOf(a);
            if (left.Kind == FactKind.None && !IsNeutralSelectArm(a))
            {
                left = new Fact(FactKind.Blocking);
            }

            var right = FactOf(b);
            if (right.Kind == FactKind.None && !IsNeutralSelectArm(b))
            {
                right = new Fact(FactKind.Blocking);
            }

            return Merge(left, right);
        }

        private Fact OfPointerArithmetic(bool commutative, SemanticExpression left, SemanticExpression right)
        {
            var leftFact = FactOf(left);
            var rightFact = FactOf(right);
            if (leftFact is { Kind: FactKind.Pointer, RawConstraint: TypeConstraint.NativePointer { Pointee: not null } }
                && rightFact.Kind != FactKind.Pointer
                && IsPointerOffset(right))
            {
                return leftFact;
            }

            if (commutative
                && rightFact is { Kind: FactKind.Pointer, RawConstraint: TypeConstraint.NativePointer { Pointee: not null } }
                && leftFact.Kind != FactKind.Pointer
                && IsPointerOffset(left))
            {
                return rightFact;
            }

            if ((leftFact.Kind == FactKind.None && left is SemanticExpression.Local l && !_conflicted.Contains(l.Id) && IsPointerOffset(right))
                || (commutative && rightFact.Kind == FactKind.None && right is SemanticExpression.Local r && !_conflicted.Contains(r.Id) && IsPointerOffset(left)))
            {
                return new Fact(FactKind.None);
            }

            return new Fact(FactKind.Blocking);
        }

        private static bool IsPointerOffset(SemanticExpression operand) =>
            operand.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum;

        private Fact OfDeclared(TypeConstraint type) => type switch
        {
            TypeConstraint.Enum enumeration => new Fact(FactKind.Enum, enumeration.Type, enumeration),
            TypeConstraint.NativePointer pointer => new Fact(FactKind.Pointer, RawConstraint: pointer),
            TypeConstraint.ManagedReference { Type: { } key } when !IsValueKey(key) => new Fact(FactKind.Strong, key),
            // metadata 说是值类型（元数据侧偶尔把结构体标成 ref）：按值类型事实。
            TypeConstraint.ManagedReference { Type: { } key } when !IsPrimitiveKey(key) => new Fact(FactKind.Value, key),
            TypeConstraint.ManagedValue { Type: var valueKey } when !IsPrimitiveKey(valueKey) && !ManagedArrayType.IsArray(valueKey) =>
                new Fact(FactKind.Value, valueKey),
            TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null } => new Fact(FactKind.None),
            _ => new Fact(FactKind.Blocking)
        };

        private Fact OfCall(SemanticExpression.Call call)
        {
            // Prefer a closed collection interface's substituted return over
            // the metadata declaration, which is often the open parameter T
            // after IL2CPP shared-generic lowering.
            if (GenericInterfaceReturn(call) is { } genericReturn)
            {
                return OfDeclared(genericReturn);
            }

            if (call.Method is { } method && DeclaredReturn(method) is { } declared)
            {
                return OfDeclared(declared);
            }

            // Generic interface calls often lose MethodInfo during IL2CPP's shared-generic
            // invoker lowering.  The receiver still carries the closed interface type,
            // which is enough to recover the managed return type without guessing a target.
            // This is deliberately limited to standard collection/awaiter contracts whose
            // member names have a unique ABI-independent return shape.
            return call.Type is TypeConstraint.ManagedReference { Type: { } key } && !IsValueKey(key)
                ? new Fact(FactKind.Strong, key)
                : new Fact(FactKind.None);
        }

        private TypeConstraint? GenericInterfaceReturn(SemanticExpression.Call call)
        {
            TypeKey? receiver = call.Receiver?.Type switch
            {
                TypeConstraint.ManagedReference { Type: { } key } => key,
                TypeConstraint.ManagedByRef { Type: { } key } => key,
                TypeConstraint.ManagedValue { Type: var valKey } => valKey,
                _ => null
            };
            if (receiver is not { Arguments.Length: >= 1 })
            {
                return null;
            }

            var stem = receiver.Value.Name;
            var tick = stem.IndexOf('`');
            if (tick >= 0)
            {
                stem = stem[..tick];
            }

            var evidence = call.Evidence;
            if (receiver.Value.Arguments.Length == 1 && call.Arguments.Length == 0)
            {
                var argument = receiver.Value.Arguments[0];
                if (stem is "IEnumerable" or "IReadOnlyCollection" or "IReadOnlyList"
                    && string.Equals(call.DisplayName, "GetEnumerator", StringComparison.Ordinal))
                {
                    return new TypeConstraint.ManagedReference(
                        new TypeKey(
                            receiver.Value.Assembly,
                            "System.Collections.Generic",
                            "IEnumerator`1",
                            [argument]),
                        evidence);
                }

                if ((stem is "IEnumerator" or "IAsyncEnumerator"
                        && (string.Equals(call.DisplayName, "get_Current", StringComparison.Ordinal)
                            || string.Equals(call.DisplayName, "Current", StringComparison.Ordinal)))
                    || (IsKnownAwaiter(receiver.Value, stem)
                        && string.Equals(call.DisplayName, "GetResult", StringComparison.Ordinal)))
                {
                    return ManagedArrayType.ConstraintOf(argument, evidence, key => lookup?.IsValueType(key, context));
                }
            }

            if (receiver.Value.Arguments.Length == 1
                && call.Arguments.Length == 1
                && stem is "IList" or "IReadOnlyList"
                && (string.Equals(call.DisplayName, "get_Item", StringComparison.Ordinal)
                    || string.Equals(call.DisplayName, "Item", StringComparison.Ordinal)))
            {
                return ManagedArrayType.ConstraintOf(receiver.Value.Arguments[0], evidence, key => lookup?.IsValueType(key, context));
            }

            if (receiver.Value.Arguments.Length == 2
                && call.Arguments.Length == 1
                && stem is "IDictionary" or "IReadOnlyDictionary"
                && (string.Equals(call.DisplayName, "get_Item", StringComparison.Ordinal)
                    || string.Equals(call.DisplayName, "Item", StringComparison.Ordinal)))
            {
                return ManagedArrayType.ConstraintOf(receiver.Value.Arguments[1], evidence, key => lookup?.IsValueType(key, context));
            }

            return null;
        }

        private Fact Merge(Fact left, Fact right)
        {
            if (left.Kind == FactKind.Blocking || right.Kind == FactKind.Blocking)
            {
                return new Fact(FactKind.Blocking);
            }

            if (left.Kind == FactKind.None)
            {
                return right;
            }

            if (right.Kind == FactKind.None)
            {
                return left;
            }

            if (left.Kind != right.Kind)
            {
                return new Fact(FactKind.Blocking);
            }

            return left.Kind switch
            {
                FactKind.Value => AccessPathFacts.SameType(left.Type, right.Type)
                    ? left
                    : new Fact(FactKind.Blocking),
                FactKind.Enum => AccessPathFacts.SameType(left.Type, right.Type)
                    ? left
                    : new Fact(FactKind.Blocking),
                FactKind.Pointer => TypeConstraintShape.Same(left.RawConstraint, right.RawConstraint)
                    ? left
                    : new Fact(FactKind.Blocking),
                FactKind.Strong => Join(left.Type!.Value, right.Type!.Value) is { } joined
                    ? new Fact(FactKind.Strong, joined)
                    : new Fact(FactKind.Blocking),
                _ => new Fact(FactKind.Blocking)
            };
        }

        /// <summary>
        /// 两种引用类型的最近公共类型：相同、一方是 object、数组遇到 System.Array、或沿继承链可赋值；
        /// 互不可赋（兄弟类）取最小公共超类型。都不成立才冲突。
        /// </summary>
        private TypeKey? Join(TypeKey left, TypeKey right)
        {
            if (AccessPathFacts.SameType(left, right))
            {
                return left;
            }

            if (IsRoot(left, "System.Object") || IsRoot(right, "System.Object"))
            {
                return IsRoot(left, "System.Object") ? left : right;
            }

            if (IsRoot(left, "System.Array") && ManagedArrayType.IsArray(right)
                || IsRoot(right, "System.Array") && ManagedArrayType.IsArray(left))
            {
                return IsRoot(left, "System.Array") ? left : right;
            }

            if (lookup?.IsAssignableTo(left, right, context) is true)
            {
                return right;
            }

            if (lookup?.IsAssignableTo(right, left, context) is true)
            {
                return left;
            }

            return lookup?.CommonSupertype([left, right], context);
        }

        private bool IsValueKey(TypeKey key) =>
            !ManagedArrayType.IsArray(key) && IsValueType(key);

        private static bool IsRoot(TypeKey key, string fullName) => key.FullName == fullName && key.Arguments.Length == 0;

        private static bool IsKnownAwaiter(TypeKey receiver, string stem)
        {
            if (stem is "TaskAwaiter" or "ConfiguredTaskAwaiter" or "ValueTaskAwaiter" or "ConfiguredValueTaskAwaiter")
            {
                return receiver.Namespace == "System.Runtime.CompilerServices"
                    || receiver.Name.Contains("TaskAwaitable", StringComparison.Ordinal);
            }

            if (stem == "Awaiter")
            {
                return receiver.Namespace is "System.Runtime.CompilerServices" or "Cysharp.Threading.Tasks";
            }

            return false;
        }

        private static bool IsPrimitiveKey(TypeKey key) =>
            key.Namespace == "System"
            && key.Name is "Single" or "Double" or "Int32" or "Int64" or "UInt32" or "UInt64" or "Int16" or "UInt16"
                or "Byte" or "SByte" or "Boolean" or "Char";

        private static TypeKey? ArrayKey(SemanticExpression.NewArray array)
        {
            if (array.Type is TypeConstraint.ManagedReference { Type: { } key }
                && ManagedArrayType.IsArray(key)
                && ManagedArrayType.RankOf(key.Name) == array.Rank)
            {
                return key;
            }

            return ManagedArrayType.TryCreate(
                new TypeConstraint.ManagedReference(array.ElementType, array.Evidence),
                array.Rank,
                out var created)
                ? created
                : null;
        }
    }
}
