using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record WholeValueZeroingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 一颗值类型的值每个字段字节都是零，这颗值就是 <c>default(T)</c>。所以把一处值类型存储的全部字段字节都写成零的一组写——
/// 不管编译器把这次清零拆成几句、按什么顺序写、每句写多宽（逐字段、内嵌的值类型整颗写 default）、中间夹了哪些不相干的语句——
/// 说的都是一句 <c>存储 = default(T)</c>。
/// <para>
/// 来源：<c>initobj</c>、<c>.locals init</c>、Roslyn 在作用域出口给提升到状态机上的局部清零，il2cpp 都落成 memset 或逐字段赋零，
/// clang 再展开成几条 <c>str xzr</c> / <c>stp xzr, xzr</c> / <c>str wzr</c>；各自收成字段写之后是一串 <c>v.f = 0</c>。留着逐字段的样子，
/// 写的是别人的私有字段时编不过（CS0122），也不是源码的意思。
/// </para>
/// <para>
/// 判据全部来自布局和别名模型，不看语句怎么排：
/// <list type="bullet">
/// <item>覆盖：按 metadata 的布局（<see cref="AccessPathResolver.PiecesInSpan"/>）算出容器里字段占的字节；一次零值写按「字段链上的位移之和、字段宽」
/// 记到它外面每一层值类型容器上。一层容器的字段字节全被盖住，这一层就是整颗清零（填充字节谁也读不到，不算）。取盖满的最外一层。</item>
/// <item>不相干：从这组的第一句到最后一句之间，别的语句不读也不写与容器重叠的存储（堆上的位置按 <see cref="ManagedAliasing"/> 的字段路径别名，
/// 栈上的值按提没提到那颗局部），没有调用和未建模的读写，容器路径上的局部没有另赋——那么这几句写在其中哪一句的位置上都一样，
/// 合在最后一句的位置。往里再写零不算干扰（零还是零）。</item>
/// <item>取舍：类型自己的成员里逐个写自己的字段是源码的样子（<c>Reset() { x = 0; y = 0; }</c>），两种写法都编得过，不动；
/// 别处把一颗值的字段全写成零，是编译器对 <c>default</c> / <c>new T()</c> 的展开。</item>
/// </list>
/// 只在一个基本块里看（跨块要证明每条路径都写满，这里不做）。
/// </para>
/// </summary>
public static class WholeValueZeroing
{
    /// <summary>布局按字节摊开来算；大过这个数的（fixed 缓冲之类）不看。</summary>
    private const int MaxSize = 1024;

    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ZEROING") == "1";

    public static WholeValueZeroingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new WholeValueZeroingResult(method, 0);
        }

        var scan = new Scan(new AccessPathResolver(lookup, method.Method.DeclaringType), lookup as ITrivialConstructorLookup, method.Method.DeclaringType);
        var folded = 0;
        var blocks = new List<SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = scan.Fold(block.Statements, ref folded);
            blocks.Add(statements is null ? block : new SemanticBlock(block.Id, [.. statements], block.ExceptionSuccessors));
        }

        if (folded == 0)
        {
            return new WholeValueZeroingResult(method, 0);
        }

        if (s_trace)
        {
            Console.Error.WriteLine($"[zeroing] {method.Method} 合并 {folded} 处");
        }

        var rewritten = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters);
        foreach (var block in blocks)
        {
            rewritten.AddBlock(block);
        }

        rewritten.EntryBlockId = method.EntryBlockId;
        foreach (var diagnostic in method.Diagnostics.Items)
        {
            rewritten.Diagnostics.Add(diagnostic);
        }

        return new WholeValueZeroingResult(rewritten, folded);
    }

    /// <summary>
    /// 按位是零的值：null、false、整数 0、+0.0、default；值类型的构造全是零实参——对象初始化器（值类型不调构造器，从零开始写成员）
    /// 或平凡构造器（实参原样写进字段）。引用类型的 new 是一个新对象，不是零。
    /// </summary>
    public static bool IsZero(SemanticExpression value, ITrivialConstructorLookup? constructors) =>
        value switch
        {
            SemanticExpression.Constant { Value: null or false } => true,
            SemanticExpression.Constant { Value: float single } => BitConverter.SingleToInt32Bits(single) == 0,
            SemanticExpression.Constant { Value: double wide } => BitConverter.DoubleToInt64Bits(wide) == 0,
            SemanticExpression.Constant { Value: not (string or bool) } constant => SemanticConstants.TryInt64(constant, out var bits) && bits == 0,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" } => true,
            SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue } created =>
                created.Arguments.All(argument => IsZero(argument, constructors))
                && (!created.Members.IsDefaultOrEmpty || constructors?.TrivialConstructorFields(created.ObjectType, created.Arguments.Length) is not null),
            _ => false
        };

    /// <summary>一处值类型存储上已经写成零的那些字节，和写它们的语句。</summary>
    private sealed class Group
    {
        private readonly bool[] _pending;

        public Group(SemanticExpression container, bool[] occupied)
        {
            Container = container;
            _pending = occupied;
            Remaining = occupied.Count(taken => taken);
        }

        public SemanticExpression Container { get; }

        /// <summary>字段占着、还没被零盖住的字节数。</summary>
        public int Remaining { get; private set; }

        public List<int> Members { get; } = [];

        public void Cover(long start, int width, int statement)
        {
            for (var at = Math.Max(0, start); at < start + width && at < _pending.Length; at++)
            {
                if (_pending[at])
                {
                    _pending[at] = false;
                    Remaining--;
                }
            }

            Members.Add(statement);
        }
    }

    private sealed class Scan(AccessPathResolver resolver, ITrivialConstructorLookup? constructors, TypeKey self)
    {
        public List<SemanticStatement>? Fold(ImmutableArray<SemanticStatement> source, ref int folded)
        {
            SemanticStatement?[]? statements = null;
            var groups = new List<Group>();
            for (var index = 0; index < source.Length; index++)
            {
                var statement = source[index];
                var written = ZeroWritten(statement);
                groups.RemoveAll(group => Interferes(statement, written is not null, group.Container));
                if (written is null)
                {
                    continue;
                }

                // 这句把 written 整个写成零：落在它里面的那些组先前写的零都被这一句盖住了。
                foreach (var covered in groups.Where(group => Same(group.Container, written) || Inside(group.Container, written)).ToList())
                {
                    statements ??= [.. source];
                    foreach (var member in covered.Members)
                    {
                        statements[member] = null;
                    }

                    groups.Remove(covered);
                }

                Group? complete = null;
                long offset = 0;
                int? width = null;
                for (var current = written;
                     current is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var owner } } container } field
                     && IsStorage(container);
                     current = container)
                {
                    if (resolver.ExtentOf(owner, field.Key.Name) is not { } extent)
                    {
                        break;
                    }

                    offset += extent.Offset;
                    width ??= extent.Width;
                    var group = groups.FirstOrDefault(open => Same(open.Container, container));
                    if (group is null && !TypeKey.SameDefinition(owner, self) && Occupied(owner) is { } occupied)
                    {
                        groups.Add(group = new Group(container, occupied));
                    }

                    group?.Cover(offset, width.Value, index);
                    if (group is { Remaining: 0 })
                    {
                        complete = group;
                    }
                }

                if (complete is null)
                {
                    continue;
                }

                statements ??= [.. source];
                foreach (var member in complete.Members)
                {
                    statements[member] = null;
                }

                statements[index] = new SemanticStatement.Assign(
                    complete.Container,
                    new SemanticExpression.RuntimeIntrinsic("Default", [], complete.Container.Type, statement.Evidence),
                    statement.Evidence);
                folded++;
                // 里面各层的组记的是同一批写，已经并掉；外面各层照旧记着这一句的位置。
                groups.RemoveAll(group => ReferenceEquals(group, complete) || Inside(group.Container, complete.Container));
            }

            return statements?.Where(statement => statement is not null).Select(statement => statement!).ToList();
        }

        /// <summary>这句把哪处存储整个写成零：字段、数组元素，或一颗值类型的局部。不是零值写为 null。</summary>
        private SemanticExpression? ZeroWritten(SemanticStatement statement) =>
            statement is SemanticStatement.Assign { Target: var target, Value: var value }
            && IsZero(value, constructors)
            && target is SemanticExpression.Field { IsStatic: false }
                or SemanticExpression.ArrayElement { Type: TypeConstraint.ManagedValue }
                or SemanticExpression.Local { Type: TypeConstraint.ManagedValue }
                ? target
                : null;

        /// <summary>容器里叶子字段实际占着的字节（未装箱坐标，递归剔除内嵌值类型的内部与尾部填充）；布局说不清为 null。</summary>
        private bool[]? Occupied(TypeKey owner, int depth = 0)
        {
            if (depth > 6
                || resolver.ValueSize(owner) is not { } size
                || size <= 0
                || size > MaxSize
                || resolver.PiecesInSpan(owner, 0, size) is not { Count: > 0 } pieces)
            {
                return null;
            }

            var occupied = new bool[size];
            foreach (var piece in pieces)
            {
                if (piece.Path is [.., var leaf]
                    && leaf.Type is TypeConstraint.ManagedValue { Type: var nested }
                    && !TypeKey.SameDefinition(nested, owner)
                    && Occupied(nested, depth + 1) is { } nestedOccupied)
                {
                    for (var i = 0; i < nestedOccupied.Length && piece.Offset + i < size; i++)
                    {
                        if (nestedOccupied[i])
                        {
                            occupied[piece.Offset + i] = true;
                        }
                    }

                    continue;
                }

                for (var at = piece.Offset; at < piece.Offset + piece.Width && at < size; at++)
                {
                    occupied[at] = true;
                }
            }

            return occupied;
        }
    }

    /// <summary>
    /// 一处存储：局部、按值形参、数组元素、静态字段、引用上的字段，以及这些里面逐层的值类型字段。值类型方法的 <c>this</c> 上的字段也是
    /// （调用方那颗值里的一处）；调用结果这类临时值上的字段不是。
    /// </summary>
    private static bool IsStorage(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.ArrayElement => true,
            SemanticExpression.Parameter { Index: >= 0 } => true,
            SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Index: < 0 } } => true,
            SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver } => IsStorage(receiver),
            SemanticExpression.Field { Receiver: not null } => true,
            _ => false
        };

    private static bool Same(SemanticExpression left, SemanticExpression right) =>
        SemanticDefinitions.StructurallyEqual(left, right);

    /// <summary><paramref name="inner"/> 是 <paramref name="outer"/> 这颗值里面（逐层值类型字段）的一处。</summary>
    private static bool Inside(SemanticExpression inner, SemanticExpression outer)
    {
        for (var current = inner;
             current is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver };
             current = receiver)
        {
            if (Same(receiver, outer))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>容器最底下是栈上的一颗值（值类型局部 / 按值形参）时返回它；堆上的位置为 null。</summary>
    private static SemanticExpression? StackRoot(SemanticExpression container)
    {
        var current = container;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver })
        {
            current = receiver;
        }

        return current is SemanticExpression.Local or SemanticExpression.Parameter { Index: >= 0 } ? current : null;
    }

    /// <summary>
    /// 这句会不会让「容器已经写成零的那几片」变得说不准：读到、写到与容器重叠的存储，有调用 / 未建模的读写，或给容器路径上的局部另赋。
    /// 零值写本身不改「是零」，只看它算地址读了什么。
    /// </summary>
    private static bool Interferes(SemanticStatement statement, bool zeroWrite, SemanticExpression container)
    {
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic:
                return true;
            // 零值写：整颗写掉容器（或装着容器的那颗值）由调用方并账；路径上别的局部被它另赋才算。
            case SemanticStatement.Assign assign when zeroWrite:
                return AddressParts(assign.Target).Any(part => Touches(part, container))
                    || (assign.Target is SemanticExpression.Local or SemanticExpression.Parameter
                        && Mentions(container, assign.Target)
                        && !Same(container, assign.Target)
                        && !Inside(container, assign.Target));
            case SemanticStatement.Assign { Target: SemanticExpression.Local or SemanticExpression.Parameter } assign:
                return Mentions(container, assign.Target) || Touches(assign.Value, container);
            case SemanticStatement.Assign assign:
                return AddressParts(assign.Target).Any(part => Touches(part, container))
                    || Overwrites(assign.Target, container)
                    || Touches(assign.Value, container);
            default:
                return SemanticExpressionWalk.Roots(statement).Any(root => Touches(root, container));
        }
    }

    /// <summary>求这个表达式的值会不会碰到容器：有副作用（调用、分配、未建模的内建），或读到与容器重叠的存储。</summary>
    private static bool Touches(SemanticExpression expression, SemanticExpression container)
    {
        if (SemanticExpressionWalk.All(expression).Any(node =>
                node is not SemanticExpression.RuntimeIntrinsic { Name: "Default" } && SemanticValueStability.EvaluationWritesMemory(node)))
        {
            return true;
        }

        if (StackRoot(container) is { } root)
        {
            return Mentions(expression, root)
                || SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.RuntimeIntrinsic { Name: var name }
                    && (name.StartsWith("load.", StringComparison.Ordinal) || name.StartsWith("truncateload.", StringComparison.Ordinal)));
        }

        return ManagedAliasing.MayChange(container, expression);
    }

    /// <summary>写 <paramref name="target"/> 会不会改到容器（或改到找容器要读的东西）。</summary>
    private static bool Overwrites(SemanticExpression target, SemanticExpression container) =>
        StackRoot(container) is { } root
            ? Mentions(target, root)
            : ManagedAliasing.MayChange(target, container);

    /// <summary>表达式里提到这颗局部 / 形参。</summary>
    private static bool Mentions(SemanticExpression expression, SemanticExpression variable) =>
        SemanticExpressionWalk.All(expression).Any(node => (node, variable) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            _ => false
        });

    /// <summary>找到赋值目标那处存储要先求值的东西：引用类型的接收者、数组与下标（值类型的中间层只是位移）。</summary>
    private static IEnumerable<SemanticExpression> AddressParts(SemanticExpression target)
    {
        var current = target;
        while (true)
        {
            switch (current)
            {
                case SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver }
                    when receiver is SemanticExpression.Field or SemanticExpression.ArrayElement:
                    current = receiver;
                    continue;
                case SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver }
                    when receiver is SemanticExpression.Local or SemanticExpression.Parameter:
                    yield break;
                case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }:
                    yield return receiver;
                    yield break;
                case SemanticExpression.ArrayElement element:
                    yield return element.Array;
                    yield return element.Index;
                    if (element.Second is { } second)
                    {
                        yield return second;
                    }

                    yield break;
                default:
                    yield break;
            }
        }
    }
}
