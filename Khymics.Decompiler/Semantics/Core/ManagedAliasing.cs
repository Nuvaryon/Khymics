using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 托管堆上的别名：可写的位置只有三种——对象的实例字段、静态字段、数组元素，彼此不重叠（托管代码没有指针运算；
/// clang 对 il2cpp 生成的 C++ 也按同样的类型 / 字段路径判别名，才敢把读挪过别的写）。
/// <list type="bullet">
/// <item>实例字段按字段认（同名、同一泛型定义）：同一个字段在两个对象上可能是同一处（引用可能相同），不同字段永不重叠；</item>
/// <item>字段 / 元素是值类型时，往下的子字段路径一个是另一个的前缀才重叠：写 <c>p.pos.x</c> 改到读 <c>q.pos</c>、<c>q.pos.x</c>，改不到读 <c>q.pos.y</c>；</item>
/// <item>数组元素按元素类型分：值类型元素类型不同就不重叠（同样字节宽的整数、布尔、字符除外——CLR 允许 <c>int[]</c> 当 <c>uint[]</c> 用），
/// 引用类型、类型不明的元素一律可能重叠（数组协变）；</item>
/// <item>数组的 <c>Length</c> 建好就不变，写元素改不到它（换掉数组引用本身是另一次读）。</item>
/// </list>
/// 栈上的值类型（值类型局部、按值传入的形参，及其逐层字段）不是堆位置，由局部的读写另算；
/// 调用、未建模的内建 / 存储不在这里判（调用方另按「可能读写一切」处理）。
/// </summary>
public static class ManagedAliasing
{
    private abstract record Head;

    private sealed record InstanceField(FieldKey Key) : Head;

    private sealed record StaticField(FieldKey Key) : Head;

    private sealed record Element(TypeConstraint Type) : Head;

    /// <summary>无法排斥别名的不透明内存访问（<c>*p</c> 指针解引用、<c>ref</c>/<c>out</c> 形参）：与任意堆位置均视为可能重叠。</summary>
    private sealed record OpaqueMemory : Head;

    /// <summary>堆上的一处：头（哪个字段 / 哪种元素）与往下的值类型子字段路径。</summary>
    private sealed record Location(Head Head, ImmutableArray<FieldKey> Path);

    /// <summary>
    /// 写 <paramref name="target"/>（赋值目标：字段或数组元素，可带值类型子字段）会不会改到 <paramref name="expression"/> 读的堆位置。
    /// 目标是栈上的值类型或不是内存时为 false；表达式读到认不出的内存（未建模的读内建）时为 true。
    /// </summary>
    public static bool MayChange(
        SemanticExpression target,
        SemanticExpression expression,
        IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(target);
        ArgumentNullException.ThrowIfNull(expression);
        if (Locate(target) is not { } written)
        {
            return false;
        }

        lookup ??= SemanticValueStability.CurrentInitOnlyFields.Value as IInstanceFieldLookup;
        var reads = new List<Location>();
        return !Reads(expression, reads) || reads.Any(read => Overlap(written, read, lookup));
    }

    /// <summary>
    /// 字段读（可逐层经过值类型字段）取的是哪颗值里的一段：访问链底下不是会变的存储时返回那颗值——值类型临时值（调用 / 运算的结果、
    /// 构造出来的值，<c>Vector3.Cross(a, b).y</c>，不在内存里，没有哪次写改得到它），或按契约不变的静态字段（<see cref="KnownPureCalls.IsConstantField"/>：
    /// <c>Vector3.up</c> 背后的 <c>upVector</c>，<c>Vector3.up.z</c>），取那一段本身不读会变的内存；那颗值自己读不读内存、会不会抛由调用方按节点另判。
    /// 底下是局部、形参（栈上的变量，另按局部的读写算）或会变的字段时为 null。
    /// </summary>
    public static SemanticExpression? ProjectedValue(SemanticExpression.Field field)
    {
        ArgumentNullException.ThrowIfNull(field);
        SemanticExpression current = field;
        while (current is SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver })
        {
            current = receiver;
        }

        return current switch
        {
            SemanticExpression.Field constant when KnownPureCalls.IsConstantField(constant) => constant,
            SemanticExpression.Field
                or SemanticExpression.Local
                or SemanticExpression.Parameter
                or SemanticExpression.ArrayElement
                or SemanticExpression.Dereference => null,
            _ => current
        };
    }

    /// <summary>
    /// 表达式读到的堆位置（每条访问链只记最外那一处：<c>this.pos.x</c> 读的是 pos 里的 x，不是整颗 pos），连同接收者、下标里的读。
    /// 读到认不出的内存时返回 false。
    /// </summary>
    private static bool Reads(SemanticExpression expression, List<Location> reads)
    {
        switch (expression)
        {
            case SemanticExpression.Field or SemanticExpression.ArrayElement:
            {
                if (Locate(expression) is { } location)
                {
                    reads.Add(location);
                }

                return Bases(expression).All(item => Reads(item, reads));
            }

            case SemanticExpression.Call { InlinedField: { } inlined, Receiver: { } receiver }
                when InlinedAccessorPurity.IsPureLoad((SemanticExpression.Call)expression):
                reads.Add(new Location(new InstanceField(inlined), []));
                return Reads(receiver, reads);
            // List<T> 的取值读的是列表自己的存储：Count 读 _size，下标读 _size（越界检查）、_items 和那个元素。内联进来的 Add / 下标赋值
            // 写的正是这几处（折不回调用时）；别的字段写改不到它。仅限 CoreLib 的 System.Collections.Generic.List`1。
            case SemanticExpression.Call { Method: { DeclaringType: var list, Name: var accessor } } listRead
                when KnownPureCalls.ReadsManagedMemory(listRead)
                    && list is { Namespace: "System.Collections.Generic", Name: "List`1" }
                    && TypeKey.IsCoreLibAssembly(list.Assembly):
                reads.Add(new Location(new InstanceField(new FieldKey(list, "_size")), []));
                if (accessor == "get_Item")
                {
                    reads.Add(new Location(new InstanceField(new FieldKey(list, "_items")), []));
                    reads.Add(new Location(new Element(listRead.Type), []));
                }

                return (listRead.Receiver is null || Reads(listRead.Receiver, reads)) && listRead.Arguments.All(argument => Reads(argument, reads));
            case SemanticExpression.Call call when KnownPureCalls.ReadsManagedMemory(call):
                reads.Add(new Location(new OpaqueMemory(), []));
                return true;
            case SemanticExpression.Call pure when KnownPureCalls.IsPure(pure)
                || KnownPureCalls.IsPureValueQuery(pure)
                || (KnownPureCalls.IsReadOnly(pure) && !KnownPureCalls.ReadsManagedMemory(pure)):
                return (pure.Receiver is null || Reads(pure.Receiver, reads))
                    && pure.Arguments.All(argument => Reads(argument, reads));
            case SemanticExpression.Call:
                // 任意非纯调用都可能读取未知堆内存（先前 default 分支只走子表达式、返回 true 且 reads=[]，导致 MayChange(obj.f, Foo()) 误判 false！）。
                return false;
            case SemanticExpression.Dereference:
                return false;
            case SemanticExpression.Parameter param
                when ByRefParameterAccessFolding.IsByRef(param)
                    || (param.Index < 0 && param.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef):
                reads.Add(new Location(new OpaqueMemory(), []));
                return true;
            case SemanticExpression.Local local when local.Type is TypeConstraint.ManagedByRef:
                reads.Add(new Location(new OpaqueMemory(), []));
                return true;
            case SemanticExpression.RuntimeIntrinsic intrinsic
                when !SemanticValueStability.IsPureIntrinsic(intrinsic.Name)
                    || intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                    || intrinsic.Name.StartsWith("truncateload.", StringComparison.Ordinal)
                    || intrinsic.Name.StartsWith("call.", StringComparison.Ordinal):
                return false;
            default:
                return SemanticExpressionWalk.Children(expression).All(item => Reads(item, reads));
        }
    }

    /// <summary>访问链底下要另算的读：引用类型的接收者、数组与下标（值类型的中间层只是地址的一部分）。</summary>
    private static IEnumerable<SemanticExpression> Bases(SemanticExpression access)
    {
        var current = access;
        while (true)
        {
            switch (current)
            {
                case SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver }
                    when receiver is SemanticExpression.Field or SemanticExpression.ArrayElement:
                    current = receiver;
                    continue;
                case SemanticExpression.Field { Receiver: { } receiver }:
                    yield return receiver;
                    yield break;
                case SemanticExpression.ArrayElement element:
                    yield return element.Array;
                    yield return element.Index;
                    if (element.Second is { } second)
                    {
                        yield return second;
                    }

                    if (!element.ExtraIndices.IsDefaultOrEmpty)
                    {
                        foreach (var extra in element.ExtraIndices)
                        {
                            yield return extra;
                        }
                    }

                    yield break;
                default:
                    yield break;
            }
        }
    }

    /// <summary>访问的堆位置；栈上的值类型、调用结果这类临时值上的字段（不是内存）为 null。</summary>
    private static Location? Locate(SemanticExpression access)
    {
        var path = new List<FieldKey>();
        var current = access;
        while (true)
        {
            switch (current)
            {
                case SemanticExpression.Field { IsStatic: true } field:
                    path.Add(field.Key);
                    path.Reverse();
                    return new Location(new StaticField(path[0]), [.. path.Skip(1)]);
                case SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver } field
                    when receiver is SemanticExpression.Field or SemanticExpression.ArrayElement:
                    path.Add(field.Key);
                    current = receiver;
                    continue;
                // `(*p).x` 或经 ref 局部访问的值类型字段指向不透明内存，绝不是栈上私有临时值！
                case SemanticExpression.Field { Receiver: SemanticExpression.Dereference }:
                    return new Location(new OpaqueMemory(), []);
                case SemanticExpression.Field { Receiver: SemanticExpression.Local byRefLocal }
                    when byRefLocal.Type is TypeConstraint.ManagedByRef:
                    return new Location(new OpaqueMemory(), []);
                case SemanticExpression.Field { Receiver: SemanticExpression.Parameter byRefRecv }
                    when ByRefParameterAccessFolding.IsByRef(byRefRecv):
                    return new Location(new OpaqueMemory(), []);
                // 值类型方法的 this（ManagedValue 或 ManagedByRef）是指向调用方存储（栈、数组元素或宿主对象字段）的别名指针，是不透明内存！
                case SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Index: < 0, Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } }:
                    return new Location(new OpaqueMemory(), []);
                // 值类型局部 / 按值形参（this 和 ref/out 形参/ref 局部/指针解引用除外：它们指向外部存储）、调用结果、构造出来的值上的字段：不是堆。
                case SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver }
                    when receiver is not SemanticExpression.Parameter { Index: -1 }
                        && !ByRefParameterAccessFolding.IsByRefExpression(receiver):
                    return null;
                case SemanticExpression.Field field:
                    path.Add(field.Key);
                    path.Reverse();
                    return new Location(new InstanceField(path[0]), [.. path.Skip(1)]);
                case SemanticExpression.ArrayElement element:
                    path.Reverse();
                    return new Location(new Element(element.Type), [.. path]);
                case SemanticExpression.Dereference:
                    return new Location(new OpaqueMemory(), []);
                case SemanticExpression.Parameter param
                    when ByRefParameterAccessFolding.IsByRef(param)
                        || (param.Index < 0 && param.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef):
                    return new Location(new OpaqueMemory(), []);
                case SemanticExpression.Local local when local.Type is TypeConstraint.ManagedByRef:
                    return new Location(new OpaqueMemory(), []);
                default:
                    return null;
            }
        }
    }

    private static bool Overlap(Location written, Location read, IInstanceFieldLookup? lookup)
    {
        if (written.Head is OpaqueMemory || read.Head is OpaqueMemory)
        {
            return true;
        }

        var heads = (written.Head, read.Head) switch
        {
            (InstanceField a, InstanceField b) => SameOrExplicitlyOverlappingField(a.Key, b.Key, lookup),
            (StaticField a, StaticField b) => SameField(a.Key, b.Key),
            (Element a, Element b) => ElementsMayAlias(a.Type, b.Type, lookup),
            _ => false
        };
        if (!heads)
        {
            return false;
        }

        var shared = Math.Min(written.Path.Length, read.Path.Length);
        for (var index = 0; index < shared; index++)
        {
            if (!SameOrExplicitlyOverlappingField(written.Path[index], read.Path[index], lookup))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameOrExplicitlyOverlappingField(FieldKey left, FieldKey right, IInstanceFieldLookup? lookup)
    {
        if (SameField(left, right))
        {
            return true;
        }

        if (!TypeKey.SameDefinition(left.DeclaringType, right.DeclaringType))
        {
            return false;
        }

        if (lookup is not null
            && SemanticValueStability.FieldsOverlapExplicitly(left, right, lookup, left.DeclaringType))
        {
            return true;
        }

        return false;
    }

    /// <summary>同一个字段：同名、声明在同一个（泛型）定义上——内联的 <c>List.Add</c> 写的 <c>_size</c> 在开放的 List`1 上，getter 记的在构造后的 List&lt;T&gt; 上。</summary>
    private static bool SameField(FieldKey left, FieldKey right) =>
        left.Name == right.Name && TypeKey.SameDefinition(left.DeclaringType, right.DeclaringType);

    /// <summary>
    /// 两种元素能不能是同一处：基元只和同类（整数 / 浮点）、同字节宽的基元重叠（整数、布尔、字符同宽可经 CLR 的数组转换互看），
    /// 结构体只和同一结构体重叠，基元、结构体、引用三类之间不重叠；引用元素之间可能重叠（数组协变），类型不明、枚举一律可能重叠。
    /// </summary>
    private static bool ElementsMayAlias(TypeConstraint left, TypeConstraint right, IInstanceFieldLookup? lookup) =>
        (left, right) switch
        {
            (TypeConstraint.Integer or TypeConstraint.Float, TypeConstraint.Integer or TypeConstraint.Float) =>
                Width(left) is var lw && Width(right) is var rw
                    && (lw == 0 || rw == 0 || (left.GetType() == right.GetType() && lw == rw)),
            (TypeConstraint.Integer integer, TypeConstraint.ManagedValue value) =>
                TryEnumElementWidth(value.Type, lookup, out var isEnum, out var enumWidth)
                    ? isEnum && (Width(integer) is var iw && (iw == 0 || enumWidth == 0 || iw == enumWidth))
                    : true,
            (TypeConstraint.ManagedValue value, TypeConstraint.Integer integer) =>
                TryEnumElementWidth(value.Type, lookup, out var isEnum, out var enumWidth)
                    ? isEnum && (Width(integer) is var iw && (iw == 0 || enumWidth == 0 || iw == enumWidth))
                    : true,
            (TypeConstraint.ManagedValue first, TypeConstraint.ManagedValue second) => TypeKey.SameDefinition(first.Type, second.Type),
            (TypeConstraint.ManagedReference, TypeConstraint.ManagedReference) => true,
            (TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.ManagedValue or TypeConstraint.ManagedReference,
                TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.ManagedValue or TypeConstraint.ManagedReference) => false,
            _ => true
        };

    /// <summary>
    /// CLR 允许底层整数同宽的枚举数组与对应整数数组别名（如 <c>int[]</c> 与 <c>MyIntEnum[]</c>）。
    /// 当枚举元素被表示为 <see cref="TypeConstraint.ManagedValue"/> 时通过元数据识别其 <c>value__</c> 字段宽度。
    /// 仅当元数据可查（<paramref name="lookup"/> != null）时才能断言是否枚举；缺少 lookup 时保守返回 false 令调用方按可能重叠处理。
    /// </summary>
    private static bool TryEnumElementWidth(TypeKey type, IInstanceFieldLookup? lookup, out bool isEnum, out int byteWidth)
    {
        isEnum = false;
        byteWidth = 0;
        if (lookup is null)
        {
            return false;
        }

        if (lookup.FindInstanceFieldByName(type, "value__") is { Type: TypeConstraint.Integer underlying })
        {
            isEnum = true;
            byteWidth = Width(underlying);
            return true;
        }

        if (lookup.DirectBaseType(type) is { Namespace: "System", Name: "Enum" })
        {
            isEnum = true;
            return true;
        }

        return true;
    }

    /// <summary>基元元素的字节宽；宽度为 0（未知）返回 0，不误当 1 字节。</summary>
    private static int Width(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: > 0 and var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Float { Width: > 0 and var bits } => bits / 8,
            _ => 0
        };
}
