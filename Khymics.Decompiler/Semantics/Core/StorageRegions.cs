using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 一次访存可能落在哪一片存储上。两次访存所在的片区不相交，就不可能碰到同一处内存。
/// </summary>
[Flags]
internal enum StorageRegion
{
    None = 0,

    /// <summary>本方法自己的栈帧：入口 <c>sp</c> 线性派生出来的地址到得了的那一段（含 alloca 开出来的块）。</summary>
    Frame = 1,

    /// <summary>帧以外的一切：托管堆上的对象与数组、静态区、元数据、原生内存、调用者的帧。</summary>
    Outside = 2,

    /// <summary>说不清，两边都可能。</summary>
    Any = Frame | Outside
}

/// <summary>
/// 别名判断里最粗、也最硬的一层：按地址的来历把访存分到片区（<see cref="StorageRegion"/>）。判据只有三条，都出自运行时与调用约定本身：
/// <list type="bullet">
/// <item>地址的线性形（<see cref="AddressForm"/>）里带着入口 <c>sp</c>：指着本方法的帧；</item>
/// <item>对象引用指着堆上对象的头，指不进任何栈帧；</item>
/// <item>形参里的指针是进本方法之前算好的，那时本方法的帧还没开出来，指不进这一帧。</item>
/// </list>
/// 其余来历不明的指针（从内存里读出来的、调用返回的、还没定型的局部）按 <c>unknownPointers</c> 算，默认两边都可能。
/// 这里不分字段、不分对象：片区以内的精确别名（同一帧基址上按位移、同一对象上按字段）由各自的分析在这一层之上再细分。
/// </summary>
internal sealed class StorageRegions
{
    private readonly IReadOnlyDictionary<int, SemanticExpression> _definitions;
    private readonly Func<int, bool>? _frameBase;
    private readonly StorageRegion _unknownPointers;
    private readonly Dictionary<int, AddressForm> _forms = [];
    private readonly Dictionary<int, Pointer> _locals = [];
    private readonly Dictionary<SemanticStatement, StorageRegion> _written = new(ReferenceEqualityComparer.Instance);

    /// <param name="definitions">单赋值局部的定义（<see cref="SemanticDefinitions.Collect"/>）。</param>
    /// <param name="frameBase">调用方另外认得的帧基址局部（没有定义可顺的入口寄存器、几路帧地址汇合成的 φ）。</param>
    /// <param name="unknownPointers">
    /// 来历不明的指针指着哪一片。默认 <see cref="StorageRegion.Any"/>；调用方另有依据证明帧地址没有流到帧外面去时可以给 <see cref="StorageRegion.Outside"/>。
    /// </param>
    public StorageRegions(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Func<int, bool>? frameBase = null,
        StorageRegion unknownPointers = StorageRegion.Any)
    {
        ArgumentNullException.ThrowIfNull(definitions);
        _definitions = definitions;
        _frameBase = frameBase;
        _unknownPointers = unknownPointers;
    }

    public static bool MayOverlap(StorageRegion left, StorageRegion right) => (left & right) != 0;

    /// <summary>这个地址指着哪一片。</summary>
    public StorageRegion OfAddress(SemanticExpression address)
    {
        ArgumentNullException.ThrowIfNull(address);
        var region = Operand(address).Region;
        // 没有哪一项可能是指针：绝对地址（全局区、元数据）。
        return region == StorageRegion.None ? StorageRegion.Outside : region;
    }

    /// <summary>
    /// 一个读内存的结点（字段读、数组元素、按地址的 <c>load</c>、读内存的运行时操作）读的是哪一片；只说这个结点本身，子表达式另算。
    /// 调用、分配这些说不出地址的结点算 <see cref="StorageRegion.Any"/>。
    /// </summary>
    public StorageRegion OfRead(SemanticExpression node)
    {
        ArgumentNullException.ThrowIfNull(node);
        return node switch
        {
            SemanticExpression.Field field => OfField(field, 0),
            // 折回的 getter 在二进制里就是一次字段读。
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } accessed } getter =>
                getter.Receiver is { } receiver
                    ? OfField(new SemanticExpression.Field(accessed, receiver, false, getter.Type, getter.Evidence), 0)
                    : StorageRegion.Outside,
            SemanticExpression.ArrayElement element => OfAddress(element.Array),
            SemanticExpression.Dereference deref => OfAddress(deref.Pointer),
            SemanticExpression.Parameter param when ByRefParameterAccessFolding.IsByRef(param) => StorageRegion.Outside,
            SemanticExpression.Local local when local.Type is TypeConstraint.ManagedByRef => StorageRegion.Any,
            SemanticExpression.RuntimeIntrinsic { Operation: not null } helper => OfOperands(helper.Arguments, 0),
            SemanticExpression.RuntimeIntrinsic { Name: var name } load
                when name.StartsWith("load.", StringComparison.Ordinal) || name.StartsWith("truncateload.", StringComparison.Ordinal) =>
                OfOperands(load.Arguments, 0),
            _ => StorageRegion.Any
        };
    }

    /// <summary>
    /// 这条语句可能写到哪一片（不写内存为 <see cref="StorageRegion.None"/>）。口径与 <see cref="SemanticValueStability.WritesMemory(SemanticStatement)"/> 一致，
    /// 只有一处更细：写值类型局部 / 按值形参的字段不占片区（改的是那颗值自己，记在局部 / 形参的写那本账上）。
    /// 语句里带着调用 / 分配（被调方写哪里不知道）算 <see cref="StorageRegion.Any"/>。
    /// </summary>
    public StorageRegion Written(SemanticStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        if (_written.TryGetValue(statement, out var known))
        {
            return known;
        }

        var region = SemanticExpressionWalk.All(statement).Any(EvaluationEffects.WritesMemory)
            ? StorageRegion.Any
            : statement switch
            {
                SemanticStatement.MemoryFence => StorageRegion.Any,
                SemanticStatement.StoreIntrinsic store => OfStore(store),
                SemanticStatement.Assign { Target: SemanticExpression.Parameter param }
                    when ByRefParameterAccessFolding.IsByRef(param) => StorageRegion.Outside,
                SemanticStatement.Assign { Target: SemanticExpression.Local local }
                    when local.Type is TypeConstraint.ManagedByRef => StorageRegion.Any,
                SemanticStatement.Assign { Target: SemanticExpression.Local or SemanticExpression.Parameter } => StorageRegion.None,
                SemanticStatement.Assign { Target: SemanticExpression.Field field } => OfField(field, 0),
                SemanticStatement.Assign { Target: SemanticExpression.ArrayElement element } => OfAddress(element.Array),
                SemanticStatement.Assign { Target: SemanticExpression.Dereference deref } => OfAddress(deref.Pointer),
                SemanticStatement.Assign => StorageRegion.Any,
                _ => StorageRegion.None
            };
        _written[statement] = region;
        return region;
    }

    /// <summary>
    /// 字段所在的那处存储。静态字段在静态区；实例字段跟着接收者：接收者是地址（对象引用、指针、byref）就按那个地址，
    /// 接收者本身是一颗值类型的值（<c>a.b.c</c> 里的 <c>a.b</c>）就在那颗值自己的存储里，顺着往外找。
    /// </summary>
    private StorageRegion OfField(SemanticExpression.Field field, int depth)
    {
        if (field.IsStatic)
        {
            return StorageRegion.Outside;
        }

        if (depth > 16)
        {
            return StorageRegion.Any;
        }

        // 没写接收者的字段（隐含的 this）：在对象里，或者在调用者那颗值里。
        if (field.Receiver is not { } receiver)
        {
            return StorageRegion.Outside;
        }

        if (receiver.Type is not (TypeConstraint.ManagedValue or TypeConstraint.Float))
        {
            return OfAddress(receiver);
        }

        return receiver switch
        {
            SemanticExpression.Field inner => OfField(inner, depth + 1),
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } accessed, Receiver: { } inlined } getter =>
                OfField(new SemanticExpression.Field(accessed, inlined, false, getter.Type, getter.Evidence), depth + 1),
            SemanticExpression.ArrayElement element => OfAddress(element.Array),
            SemanticExpression.Local or SemanticExpression.Parameter => OfValueRoot(receiver, 0),
            // 临时值（调用结果、还没解成字段的整块读）：说不清。
            _ => StorageRegion.Any
        };
    }

    /// <summary>
    /// 值类型的局部 / 按值形参自己那颗值。它不是内存里谁都指得到的一处：局部是本方法的一个变量，按值传的大结构体是调用者专为这次调用拷的副本（AAPCS64），被调方独占。
    /// 改它的只有对这个局部 / 形参的写，那是另一本账（<see cref="SemanticValueStability"/> 的值根），不占片区。
    /// 值类型实例方法的 <c>this</c> 不一样：它是调用者那颗值的地址，那颗值在帧外，别的指针也可能指着它。
    /// </summary>
    private StorageRegion OfValueRoot(SemanticExpression root, int depth) =>
        root switch
        {
            SemanticExpression.Parameter { Index: < 0 } => StorageRegion.Outside,
            SemanticExpression.Parameter param when ByRefParameterAccessFolding.IsByRef(param) => StorageRegion.Outside,
            SemanticExpression.Local local when local.Type is TypeConstraint.ManagedByRef => StorageRegion.Any,
            SemanticExpression.Local copy when depth < 16
                && _definitions.TryGetValue(copy.Id, out var source)
                && source is SemanticExpression.Local or SemanticExpression.Parameter =>
                OfValueRoot(source, depth + 1),
            _ => StorageRegion.None
        };

    private StorageRegion OfStore(SemanticStatement.StoreIntrinsic store)
    {
        var arguments = store.Arguments;
        if (arguments.Length < 2)
        {
            return StorageRegion.Any;
        }

        // 值在前，地址（基址，后面可能跟位移或下标）在后。值的个数没记下来时（各趟自己造的写）照约定：基址是最后一个，
        // 末位是常量位移就是它前面那个。末位不是常量时 [值, 基址, 下标] 与 [值, 值, 基址] 只看实参表分不清：
        // 倒数第二个装得下一个地址就两种读法都算上。
        var start = store.KnownAddressStart
            ?? (arguments.Length >= 3 && (SemanticConstants.TryInt64(arguments[^1], out _) || MayHoldAddress(arguments[^2]))
                ? arguments.Length - 2
                : arguments.Length - 1);
        return OfOperands(arguments, start);
    }

    /// <summary>这个实参装得下一个地址：不是常量，也不是一颗值类型的值、浮点、枚举、不足 64 位的整数。</summary>
    private static bool MayHoldAddress(SemanticExpression operand) =>
        operand is not SemanticExpression.Constant
        && operand.Type is not (TypeConstraint.ManagedValue or TypeConstraint.Float or TypeConstraint.Enum
            or TypeConstraint.Integer { Width: > 0 and < 64 });

    private StorageRegion OfOperands(ImmutableArray<SemanticExpression> operands, int start)
    {
        var merged = Pointer.None;
        for (var index = start; index < operands.Length; index++)
        {
            merged = Pointer.Merge(merged, Operand(operands[index]));
        }

        // 没有哪一项可能是指针：绝对地址（全局区、元数据）。
        return merged.Region == StorageRegion.None ? StorageRegion.Outside : merged.Region;
    }

    /// <summary>地址算式里的一个操作数可能把地址带到哪一片；常数、下标这些不是指针的项为 <see cref="Pointer.None"/>。</summary>
    private Pointer Operand(SemanticExpression operand)
    {
        if (operand is SemanticExpression.Local local)
        {
            if (!_locals.TryGetValue(local.Id, out var known))
            {
                _locals[local.Id] = known = Classify(operand);
            }

            return known;
        }

        return Classify(operand);
    }

    private Pointer Classify(SemanticExpression operand)
    {
        var form = AddressForm.Of(operand, _definitions, _forms);
        if (form.Terms.TryGetValue(AddressForm.FrameAtom, out var scale))
        {
            return new Pointer(scale == 1 ? StorageRegion.Frame : StorageRegion.Any, Guessed: false);
        }

        var merged = Pointer.None;
        foreach (var key in form.Terms.Keys)
        {
            merged = Pointer.Merge(merged, Pointee(form.Atoms[key], 0));
        }

        return merged;
    }

    /// <summary>这颗不再往下拆的值要是个指针，指着哪一片。</summary>
    private Pointer Pointee(SemanticExpression atom, int depth)
    {
        if (atom is SemanticExpression.Constant)
        {
            return Pointer.None;
        }

        switch (atom.Type)
        {
            // 对象引用指着堆上对象的头。类型定了就按类型，排在调用方的帧基址推断前面。
            case TypeConstraint.ManagedReference:
                return new Pointer(StorageRegion.Outside, Guessed: false);
            // 装不下一个地址的值：下标、比例这些算术项。
            case TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.Integer { Width: > 0 and < 64 }:
                return Pointer.None;
        }

        if (atom is SemanticExpression.Local frame && _frameBase?.Invoke(frame.Id) == true)
        {
            return new Pointer(StorageRegion.Frame, Guessed: false);
        }

        if (atom is SemanticExpression.StackAlloc)
        {
            return new Pointer(StorageRegion.Frame, Guessed: false);
        }

        if (atom is SemanticExpression.AddressOf addressOf)
        {
            return addressOf.Target switch
            {
                SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } => new Pointer(StorageRegion.Any, Guessed: false),
                SemanticExpression.Local => new Pointer(StorageRegion.Frame, Guessed: false),
                SemanticExpression.Parameter param when param.Index < 0 || ByRefParameterAccessFolding.IsByRef(param) =>
                    new Pointer(StorageRegion.Outside, Guessed: false),
                SemanticExpression.Parameter => new Pointer(StorageRegion.Frame, Guessed: false),
                SemanticExpression.Field field => new Pointer(OfField(field, 0) is var r && r != StorageRegion.None ? r : StorageRegion.Frame, Guessed: false),
                SemanticExpression.ArrayElement element => new Pointer(OfAddress(element.Array), Guessed: false),
                SemanticExpression.Dereference deref => new Pointer(OfAddress(deref.Pointer), Guessed: false),
                _ => new Pointer(StorageRegion.Any, Guessed: false)
            };
        }

        return atom switch
        {
            // 形参里的地址都是调用者那边的。定了型的指针 / byref 确凿是地址；别的（还没定型的 64 位值、按引用传进来的大结构体副本）要是地址也在帧外。
            SemanticExpression.Parameter => new Pointer(
                StorageRegion.Outside,
                Guessed: atom.Type is not (TypeConstraint.ManagedByRef or TypeConstraint.NativePointer)),
            // 拷贝链（x19 = this）跟到源头。
            SemanticExpression.Local copy when depth < 16
                && _definitions.TryGetValue(copy.Id, out var source)
                && source is SemanticExpression.Local or SemanticExpression.Parameter =>
                Pointee(source, depth + 1),
            _ => new Pointer(_unknownPointers, Guessed: true)
        };
    }

    /// <summary>
    /// 地址算式里一项的判定。一个地址只有一项是指针，其余是位移：有来历确凿的指针项（帧地址、对象引用、定了型的指针形参）时，
    /// 那些只是「装得下一个地址、说不清是不是」的项（<see cref="Guessed"/>）就是位移，不再按来历不明的指针算。
    /// </summary>
    private readonly record struct Pointer(StorageRegion Region, bool Guessed)
    {
        public static Pointer None => default;

        public static Pointer Merge(Pointer left, Pointer right)
        {
            if (left.Region == StorageRegion.None)
            {
                return right;
            }

            if (right.Region == StorageRegion.None)
            {
                return left;
            }

            if (left.Guessed != right.Guessed)
            {
                return left.Guessed ? right : left;
            }

            return new Pointer(left.Region | right.Region, left.Guessed);
        }
    }
}
