using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 「把定义代入使用点」这件事的公共部分：怎么数使用次数，以及怎么只在求值序的最前面替换。
/// 语义层（<see cref="SingleUseForwardSubstitution"/>）与结构化层的同名 pass 共用同一套规则，
/// 免得两处对"什么时候代入是安全的"给出不同答案。
/// </summary>
public static class SemanticSubstitution
{
    /// <summary>
    /// 仅当 <paramref name="localId"/> 之前求值的部分没有副作用时替换它。C# 的求值序自左向右：
    /// 代入等于把定义处的表达式挪到这个位置，挪过去的路上只要没有副作用，前后可观察行为就
    /// 完全一样——读局部、读常量的结果不会因为一次调用提前或推后而改变。
    ///
    /// 反过来，跨过一次调用就不行：那次调用可能改写被代入表达式要读的字段。
    /// <paramref name="pureValueConstruction"/>：Unity 数学值类型的构造（<see cref="KnownPureCalls.IsPure(SemanticExpression.NewObject)"/>）
    /// 按纯值算——既不当分配挡住别的读，被代入时也不当写（结构化层的内联用；语义层不开，那里一批访存 / 打包的趟按
    /// <c>t = new Vector3(…)</c> 的形状认 lane）。
    /// </summary>
    public static bool TryLeftmost(
        SemanticStatement statement,
        int localId,
        SemanticExpression value,
        out SemanticStatement folded,
        bool pureValueConstruction = false)
    {
        ArgumentNullException.ThrowIfNull(statement);
        ArgumentNullException.ThrowIfNull(value);
        folded = statement;
        var walker = new LeftmostWalker(localId, value, pureValueConstruction);
        var rewritten = statement switch
        {
            SemanticStatement.Assign assign => RewriteAssign(assign, walker, localId),
            SemanticStatement.Expression expression =>
                expression with { Value = walker.Visit(expression.Value) },
            SemanticStatement.Return { Value: not null } returned =>
                returned with { Value = walker.Visit(returned.Value) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = walker.Visit(thrown.Value) },
            SemanticStatement.ConditionalBranch branch =>
                branch with { Condition = walker.Visit(branch.Condition) },
            SemanticStatement.IndirectBranch branch =>
                branch with { Target = walker.Visit(branch.Target) },
            SemanticStatement.StoreIntrinsic store =>
                store with { Arguments = walker.VisitAll(store.Arguments) },
            _ => statement
        };
        if (!walker.Done)
        {
            return false;
        }

        folded = rewritten;
        return true;
    }

    public static bool TryLeftmost(
        SemanticExpression expression,
        int localId,
        SemanticExpression value,
        out SemanticExpression folded,
        bool pureValueConstruction = false)
    {
        ArgumentNullException.ThrowIfNull(expression);
        ArgumentNullException.ThrowIfNull(value);
        var walker = new LeftmostWalker(localId, value, pureValueConstruction);
        folded = walker.Visit(expression);
        if (walker.Done)
        {
            return true;
        }

        folded = expression;
        return false;
    }

    /// <summary>
    /// C# 简单赋值先求值左边的寻址（<c>arr</c>、<c>i</c>、<c>obj</c>），再求值右边。
    /// 单纯局部目标 <c>x = …</c> 没有寻址，只看右值。
    ///
    /// 右值里已经有这个局部时，仍然只走右值：先走
    /// <c>arr[i] = t</c> 的目标会跨过一次数组访存，被代入的若是
    /// <c>op_Implicit</c> 这类调用，<see cref="LeftmostWalker"/> 会把这次读
    /// 当成挡板，把本来合法的右值代入判死。
    /// 局部只出现在目标寻址里（<c>a = field; a[i] = v</c>）才改左边。
    /// </summary>
    private static SemanticStatement.Assign RewriteAssign(
        SemanticStatement.Assign assign,
        LeftmostWalker walker,
        int localId)
    {
        if (ReadsLocal(assign.Value, localId))
        {
            // C# 严格先求值赋值目标的寻址子式（对象接收者、数组基址与下标、指针），再求值右值；
            // 不调用 Visit(assign.Target) 本身（目标本身是写而非读，避免把 arr[i] 当成读数组元素），
            // 但必须先按序走完寻址子式，以免把带副作用或依赖旧变量的右值错误挪到 GetObj().F / arr[i] 寻址之后。
            var target = walker.VisitTargetAddress(assign.Target);
            return assign with { Target = target, Value = walker.Visit(assign.Value) };
        }

        return assign.Target is SemanticExpression.Local
            || assign.Target is SemanticExpression.Field && walker.IsDefaultValue
            ? assign
            : assign with { Target = walker.Visit(assign.Target) };
    }

    private static bool ReadsLocal(SemanticExpression expression, int localId)
    {
        var uses = new Dictionary<int, int>();
        CountUses(expression, uses);
        return uses.GetValueOrDefault(localId) > 0;
    }

    /// <summary>局部被读到的次数。赋值目标是写，不算使用。</summary>
    public static void CountUses(SemanticStatement statement, Dictionary<int, int> uses)
    {
        ArgumentNullException.ThrowIfNull(statement);
        ArgumentNullException.ThrowIfNull(uses);
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                CountUses(assign.Value, uses);
                if (assign.Target is not SemanticExpression.Local)
                {
                    CountUses(assign.Target, uses);
                }

                break;
            default:
                foreach (var expression in Operands(statement))
                {
                    CountUses(expression, uses);
                }

                break;
        }
    }

    public static void CountUses(SemanticExpression expression, Dictionary<int, int> uses)
    {
        ArgumentNullException.ThrowIfNull(expression);
        ArgumentNullException.ThrowIfNull(uses);
        switch (expression)
        {
            case SemanticExpression.Local local:
                uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
                break;
            case SemanticExpression.Binary binary:
                CountUses(binary.Left, uses);
                CountUses(binary.Right, uses);
                break;
            case SemanticExpression.Unary unary:
                CountUses(unary.Operand, uses);
                break;
            case SemanticExpression.Call call:
                if (call.Receiver is not null)
                {
                    CountUses(call.Receiver, uses);
                }

                if (call.StructureReturn is { } callReturn)
                {
                    CountUses(callReturn, uses);
                }

                if (call.HiddenMethodInfo is { } hiddenMethodInfo)
                {
                    CountUses(hiddenMethodInfo, uses);
                }

                CountAll(call.Arguments, uses);
                break;
            case SemanticExpression.Field { Receiver: { } receiver }:
                CountUses(receiver, uses);
                break;
            case SemanticExpression.ArrayElement element:
                CountUses(element.Array, uses);
                CountUses(element.Index, uses);
                if (element.Second is { } second)
                {
                    CountUses(second, uses);
                }

                CountAll(element.ExtraIndices, uses);
                break;
            case SemanticExpression.Dereference dereference:
                CountUses(dereference.Pointer, uses);
                break;
            case SemanticExpression.AddressOf addressOf:
                CountUses(addressOf.Target, uses);
                break;
            case SemanticExpression.StackAlloc stackAlloc:
                CountUses(stackAlloc.Count, uses);
                break;
            case SemanticExpression.NewObject creation:
                CountAll(creation.Arguments, uses);
                break;
            case SemanticExpression.NewArray array:
                // 多维的其余长度与初始化器 `new T[] { e0, … }` 的元素都是读（结构化收初始化器之后元素里常有局部）。
                CountUses(array.Length, uses);
                CountAll(array.ExtraLengths, uses);
                CountAll(array.Elements, uses);
                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (intrinsic.StructureReturn is { } intrinsicReturn)
                {
                    CountUses(intrinsicReturn, uses);
                }

                CountAll(intrinsic.Arguments, uses);
                if (!intrinsic.FloatRegisters.IsDefaultOrEmpty)
                {
                    foreach (var reg in intrinsic.FloatRegisters)
                    {
                        if (!SemanticExpression.Unknown.IsFloatRegisterHole(reg))
                        {
                            CountUses(reg, uses);
                        }
                    }
                }

                break;
            case SemanticExpression.Lambda lambda:
                if (lambda.StructuredBody is { } structuredBody && lambda.Graph is null && lambda.Body.IsDefaultOrEmpty)
                {
                    foreach (var expr in Structuring.StructuredExpressionWalk.All(structuredBody))
                    {
                        if (expr is SemanticExpression.Local local)
                        {
                            uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
                        }
                    }
                }
                else
                {
                    foreach (var statement in lambda.BodyStatements)
                    {
                        CountUses(statement, uses);
                    }
                }

                break;
            case SemanticExpression.Await awaitExpression:
                CountUses(awaitExpression.Expression, uses);
                break;
        }
    }

    private static void CountAll(
        ImmutableArray<SemanticExpression> items,
        Dictionary<int, int> uses)
    {
        if (items.IsDefaultOrEmpty)
        {
            return;
        }

        foreach (var item in items)
        {
            CountUses(item, uses);
        }
    }

    private static IEnumerable<SemanticExpression> Operands(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression expression => [expression.Value],
            SemanticStatement.Return { Value: { } value } => [value],
            SemanticStatement.Throw thrown => [thrown.Value],
            SemanticStatement.ConditionalBranch branch => [branch.Condition],
            SemanticStatement.IndirectBranch branch => [branch.Target],
            SemanticStatement.StoreIntrinsic store => store.Arguments,
            _ => []
        };

    /// <summary>
    /// 效果可能不止于读的表达式：调用、分配、await、未建模的 intrinsic。
    /// 转换运算符（ECMA-335）和 metadata 槽只产生新值，不算写。
    /// await 是挂起点：挂起期间任何代码都可能运行，恢复时还可能抛出。
    /// </summary>
    internal static bool Writes(SemanticExpression expression, bool pureValueConstruction = false) =>
        SemanticExpressionWalk.All(expression).Any(item => WritesNode(item, pureValueConstruction));

    private static bool WritesNode(SemanticExpression item, bool pureValueConstruction = false) =>
        item switch
        {
            SemanticExpression.NewObject created when pureValueConstruction && KnownPureCalls.IsPure(created) => false,
            // 内联访问器折回的 getter 在二进制里只是一次字段读（见 Call.InlinedAccessor），与字段读同账：读，不写。
            // 按契约无副作用的库函数（KnownPureCalls）只是实参的函数：不写。
            // 只读的引擎调用（KnownPureCalls.IsReadOnly：Time.deltaTime、transform.position）不写托管内存。
            SemanticExpression.Call call => !IsNonWritingConversionOperator(call) && call.InlinedAccessor != InlinedAccessorKind.Getter
                && !KnownPureCalls.IsPure(call) && !KnownPureCalls.IsPureValueQuery(call) && !KnownPureCalls.IsReadOnly(call),
            SemanticExpression.Unary { Operator: "++" or "--" } => true,
            SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.StackAlloc
                or SemanticExpression.Lambda
                or SemanticExpression.Await => true,
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Name != "Default"
                && !IsMetadataSlot(intrinsic.Name)
                && !IsConversionName(intrinsic.Name)
                && !IsRegisterLaneOperation(intrinsic.Name)
                && !IsSelect(intrinsic.Name),
            _ => false
        };

    /// <summary>
    /// 选择（csel 折出来的 <c>c ? a : b</c>）本身只在已经算好的值里挑一个：不读写内存、没有副作用；它的条件与两臂另按节点算。
    /// </summary>
    public static bool IsSelect(string name) => name is "ssa.select" or "cselect";

    /// <summary>
    /// 求值不会抛、没有副作用的值：有条件地算（代进选择的一臂、挪进分支）、多算几次（挪进循环）都看不出差别。
    /// 局部 / 形参 / 常数与它们的数值运算 / 转换（整数除法 / 取余会抛 DivideByZeroException / OverflowException，除数是正常数时除外；拆箱会抛，不算）、选择、
    /// 寄存器里的搬移与广播（<c>arm64.lane_splat(0x80000000)</c> 就是落在向量寄存器里的 <c>-0f</c>）、
    /// 栈上值类型（值类型局部 / 按值传入的形参，及它们的值类型字段）与 this 的字段读（this 不为空）、不会抛的纯数学调用（<see cref="KnownPureCalls.CannotThrow"/>），
    /// 以及按契约不变的静态字段与不会抛的值类型临时值里取一段（<c>Vector3.up.z</c>，<see cref="ManagedAliasing.ProjectedValue"/>）。
    /// 读到的东西挪过去之后会不会变，由调用方另查。
    /// </summary>
    /// <summary>求值会写 / 有副作用（真调用、分配、会写的内建）：只是有时求值的位置（<c>&amp;&amp;</c> / <c>||</c> 的右边）放不得。</summary>
    public static bool HasSideEffects(SemanticExpression expression) => Writes(expression);

    public static bool CannotThrow(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Binary binary =>
                (binary.Operator is not ("/" or "%" or "/u" or "%u") || PositiveDivisor(binary.Right))
                && CannotThrow(binary.Left) && CannotThrow(binary.Right),
            SemanticExpression.Unary unary =>
                unary.Operator is not ("unbox" or "++" or "--" or "deref" or "checked_cast")
                && (unary.Operator != "cast"
                    || unary.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
                && unary.Operand.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                && CannotThrow(unary.Operand),
            SemanticExpression.RuntimeIntrinsic intrinsic when intrinsic.Name == "Default" || IsSelect(intrinsic.Name) || IsRegisterValueOperation(intrinsic.Name) || IsMetadataSlot(intrinsic.Name) =>
                intrinsic.Arguments.All(CannotThrow),
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field =>
                IsStackValue(receiver)
                || receiver is SemanticExpression.Parameter { Index: -1 }
                || ManagedAliasing.ProjectedValue(field) is { } projected && CannotThrow(projected),
            SemanticExpression.Field constant when KnownPureCalls.IsConstantField(constant) => true,
            // 不会抛的纯数学调用（Mathf / 向量 / 四元数，浮点上的 Math）及值类型纯查询（v.magnitude / n.HasValue / n.GetValueOrDefault）：
            // `<c>(c ? 1f : 1f - Mathf.Min(x, 1f))</c>` / `<c>a.HasValue ^ b.HasValue</c>` 里代进臂也一样。
            SemanticExpression.Call call when KnownPureCalls.CannotThrow(call) => call.Arguments.All(CannotThrow),
            SemanticExpression.Call call when KnownPureCalls.IsPureValueQuery(call) =>
                CannotThrow(call.Receiver!) && call.Arguments.All(CannotThrow),
            _ => false
        };

    /// <summary>
    /// 整数除法 / 取余只在除数为 0（DivideByZeroException）或有符号的 MinValue / -1（OverflowException，ECMA-335 div / rem）时抛。
    /// 除数是 [1, int.MaxValue] 里的常数时，按 32 / 64 位、有无符号读都既不是 0 也不是 -1（<c>(a + n) % 5</c>）。
    /// </summary>
    private static bool PositiveDivisor(SemanticExpression divisor) =>
        SemanticConstants.TryInt64(divisor, out var value) && value is >= 1 and <= int.MaxValue;

    /// <summary>只在寄存器之间搬移 / 广播的内建：通用寄存器对里的 8 字节字（<see cref="IsRegisterLaneOperation"/>）、向量通道广播。</summary>
    private static bool IsRegisterValueOperation(string name) =>
        IsRegisterLaneOperation(name)
        || name is "lane_splat" or "dup"
        || name.EndsWith(".lane_splat", StringComparison.Ordinal)
        || name.EndsWith(".dup", StringComparison.Ordinal);

    /// <summary>栈上的值类型：值类型局部、按值传入的值类型形参（不含 this 与 ref/out/in 形参：它们指向外部存储），及它们的值类型字段。</summary>
    private static bool IsStackValue(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue } => true,
            SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.ManagedValue } parameter
                when !ByRefParameterAccessFolding.IsByRef(parameter) => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } inner, Type: TypeConstraint.ManagedValue } => IsStackValue(inner),
            _ => false
        };

    /// <summary>
    /// 两个通用寄存器装着的 9–16 字节值上取 / 放一个 8 字节字（AAPCS64 的 x0:x1，<see cref="RegisterLanes"/>）：
    /// 只对已经在寄存器里的位做搬移，不读写内存、没有副作用，代入跨过它不改变任何可观察的先后。
    /// HFA 的 <c>load.compound_part</c> 同样不碰内存，但后面按游标收数组元素的折叠要在单独的语句上
    /// 看到那几条 lane，这里先不把它算进来。
    /// </summary>
    private static bool IsRegisterLaneOperation(string name) =>
        name is RegisterLanes.Load or RegisterLanes.Insert;

    /// <summary>
    /// <c>new T(无副作用实参)</c> 是新鲜对象。il2cpp 2020–6000 的单例调用
    /// 先把委托 / 包装值算完再 ldr Instance；源码写在实参位。
    /// 实参里还有真调用（<c>new T(GetRandom())</c>）时不算，避免挪过接收者。
    /// </summary>
    private static bool IsFreshAllocation(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.NewObject created =>
                (KnownPureCalls.IsPure(created) || IsDelegateConstruction(created))
                && (created.Arguments.IsDefaultOrEmpty
                    || created.Arguments.All(item => !Writes(item) && CannotThrow(item))),
            SemanticExpression.NewArray array =>
                array.Lengths.Concat(array.Elements.IsDefault ? [] : array.Elements)
                    .All(item => !Writes(item) && CannotThrow(item)),
            _ => false
        };

    private static bool IsDelegateConstruction(SemanticExpression.NewObject created)
    {
        var name = created.ObjectType.Name;
        var bare = name.IndexOf('`') is >= 0 and var tick ? name[..tick] : name;
        return created.Arguments.Any(static arg => arg is SemanticExpression.Lambda)
            || created.Arguments is [_, SemanticExpression.RuntimeIntrinsic { Name: var methodToken }]
                && methodToken.StartsWith("metadata.method:", StringComparison.Ordinal)
            || bare is "Action" or "Func" or "Predicate" or "Comparison" or "Converter"
                or "EventHandler" or "UnityAction" or "TweenCallback" or "WaitCallback"
                or "ThreadStart" or "ParameterizedThreadStart" or "TimerCallback" or "AsyncCallback";
    }

    /// <summary>
    /// 白名单已知不写托管内存的 BCL / Unity 转换运算符、值类型包装转换（如 <c>ObscuredInt</c> / <c>WrappedInt</c> 与基元之间的隐式/显式转换）与 IR 转换内建；
    /// 绝不把任意引用类型用户自定义 <c>op_Implicit</c>/<c>op_Explicit</c> 盲目当成无副作用纯调用。
    /// </summary>
    private static bool IsNonWritingConversionOperator(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        var dot = name.LastIndexOf('.');
        var simple = dot < 0 ? name : name[(dot + 1)..];
        if (simple is "int_convert" or "uint_convert" or "float_convert" or "abi.return_cast")
        {
            return true;
        }

        if (simple is not ("op_Implicit" or "op_Explicit" or "op_CheckedExplicit" or "op_UncheckedExplicit")
            || call.Method is not { DeclaringType: var owner })
        {
            return false;
        }

        if ((owner.Namespace == "UnityEngine"
                && owner.Name is "Vector2" or "Vector3" or "Vector4" or "Color" or "Color32" or "Vector2Int" or "Vector3Int" or "LayerMask" or "Object")
            || (owner.Namespace == "System"
                && owner.Name is "Decimal" or "IntPtr" or "UIntPtr" or "Index" or "Range" or "Half" or "Int128" or "UInt128"))
        {
            return true;
        }

        // 值类型包装（如 ObscuredInt / WrappedInt / SafeFloat）与基元或值类型之间的单实参转换运算符：只做按值解码/封装。
        // 含已标量化的单字段值类型（IR 里可能呈现为 Integer/Float/Enum -> Integer/Float/Enum）；排除托管引用/指针以守住引用安全边界。
        return call.Receiver is null
            && call.Arguments.Length == 1
            && (call.Type is TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
            && call.Arguments[0].Type is not (TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer)
            && (call.Type is TypeConstraint.ManagedValue
                || call.Arguments[0].Type is TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum);
    }

    private static bool IsConversionName(string name)
    {
        var dot = name.LastIndexOf('.');
        var simple = dot < 0 ? name : name[(dot + 1)..];
        return simple is "int_convert" or "uint_convert" or "float_convert"
            or "abi.return_cast";
    }

    private static bool IsMetadataSlot(string name) =>
        name.StartsWith("metadata.method:", StringComparison.Ordinal)
        || name.StartsWith("metadata.type:", StringComparison.Ordinal)
        || name.StartsWith("typeof:", StringComparison.Ordinal)
        || name is "runtime.methodinfo";

    /// <summary>
    /// 会碰到堆或非托管内存的表达式：除了上面那些，还有字段读、数组元素读、指针解引用与栈分配
    /// （读的东西不会变的字段读不算：值类型临时值里取一段、按契约不变的静态字段，<see cref="ManagedAliasing.ProjectedValue"/>）。
    /// 按契约无副作用的库函数只看实参（另按节点算）。
    /// </summary>
    private static bool Touches(SemanticExpression expression, bool pureValueConstruction = false) =>
        SemanticExpressionWalk.All(expression).Any(item => item
            is SemanticExpression.NewArray
            or SemanticExpression.Lambda
            or SemanticExpression.Await
            or SemanticExpression.ArrayElement
            or SemanticExpression.Dereference
            or SemanticExpression.StackAlloc
            || item is SemanticExpression.Field field && ManagedAliasing.ProjectedValue(field) is null
            || item is SemanticExpression.NewObject created && !(pureValueConstruction && KnownPureCalls.IsPure(created))
            || item is SemanticExpression.Call call && !KnownPureCalls.IsPure(call) && !KnownPureCalls.IsPureValueQuery(call)
            || item is SemanticExpression.RuntimeIntrinsic { Name: var name } && name != "Default" && !IsRegisterLaneOperation(name) && !IsSelect(name));

    private sealed class LeftmostWalker(int localId, SemanticExpression value, bool pureValueConstruction)
    {
        /// <summary>这次调用把被代的局部交给 ref / out 形参（被调方会往里写）；in 形参只读，不算。</summary>
        private bool PassesByReference(SemanticExpression.Call call) =>
            !call.ParameterTypes.IsDefaultOrEmpty
            && call.Arguments
                .Select((argument, index) => (argument, index))
                .Any(pair => pair.argument is SemanticExpression.Local local
                    && local.Id == localId
                    && pair.index < call.ParameterTypes.Length
                    && call.ParameterTypes[pair.index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In });

        /// <summary>按引用交出的那颗局部是栈格恢复出的变量。</summary>
        private bool PassesFrameVariable(SemanticExpression.Call call) =>
            !call.ParameterTypes.IsDefaultOrEmpty
            && call.Arguments
                .Select((argument, index) => (argument, index))
                .Any(pair => pair.argument is SemanticExpression.Local local
                    && local.Id == localId
                    && JointSolver.UnifiedMemoryFacts.IsFrameVariable(local)
                    && pair.index < call.ParameterTypes.Length
                    && call.ParameterTypes[pair.index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In });

        /// <summary>存储所在的栈上变量（局部 L、形参 P，可经值类型字段往下）；在堆上或认不出时为 null。</summary>
        private static string? Variable(SemanticExpression storage)
        {
            var current = storage;
            while (current is SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver })
            {
                current = receiver;
            }

            return current switch
            {
                SemanticExpression.Local local => $"L{local.Id}",
                SemanticExpression.Parameter parameter => $"P{parameter.Index}",
                _ => null
            };
        }

        private static bool IsStorage(SemanticExpression expression) =>
            expression is SemanticExpression.Local
                or SemanticExpression.Parameter
                or SemanticExpression.Field
                or SemanticExpression.ArrayElement;

        /// <summary>被代入的表达式会写：它跨过去的东西连读都不能有。</summary>
        private readonly bool _valueWrites = Writes(value, pureValueConstruction);

        /// <summary>被代入的表达式会读堆：跨过一次写就可能读到另一个值。</summary>
        private readonly bool _valueTouches = Touches(value, pureValueConstruction);

        private bool _blocked;

        public bool Done { get; private set; }

        public bool IsDefaultValue => value is SemanticExpression.RuntimeIntrinsic { Name: "Default" };

        /// <summary>
        /// 按 C# 赋值求值顺序遍历赋值目标的寻址子式（不把目标位置本身当读），并检验被代入值是否改写寻址所依赖的局部/形参：
        /// 例如 <c>t = Next(ref p); p.F = t;</c> 不可折成 <c>p.F = Next(ref p);</c>（后者先读旧 <c>p</c>）。
        /// </summary>
        public SemanticExpression VisitTargetAddress(SemanticExpression target)
        {
            if (Done || _blocked)
            {
                return target;
            }

            if (_valueWrites && ValueMutatesAnyTargetVariable(target))
            {
                _blocked = true;
                return target;
            }

            return target switch
            {
                // 内嵌值类型字段 / 值类型数组元素的寻址（`obj.structField.x = v`、`arr[i].structField.x = v`）只是偏移加法，不读堆内存；
                // 引用类型字段的接收者（`a.refField.x = v`）必须先解引用读出 `a.refField`，仍经 Visit 记一次 CrossedRead。
                SemanticExpression.Field { Receiver: { } receiver } field =>
                    field with
                    {
                        Receiver = receiver is SemanticExpression.Field { Type: TypeConstraint.ManagedValue }
                            or SemanticExpression.ArrayElement { Type: TypeConstraint.ManagedValue }
                            ? VisitTargetAddress(receiver)
                            : Visit(receiver)
                    },
                SemanticExpression.ArrayElement element => element with
                {
                    Array = Visit(element.Array),
                    Index = Visit(element.Index),
                    Second = element.Second is { } second ? Visit(second) : null,
                    ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty ? element.ExtraIndices : VisitAll(element.ExtraIndices)
                },
                SemanticExpression.Dereference deref => deref with { Pointer = Visit(deref.Pointer) },
                _ => target
            };
        }

        private bool ValueMutatesAnyTargetVariable(SemanticExpression target)
        {
            IEnumerable<SemanticExpression> addressSubexpressions = target switch
            {
                SemanticExpression.Field { Receiver: { } receiver } => SemanticExpressionWalk.All(receiver),
                SemanticExpression.ArrayElement element => SemanticExpressionWalk.All(element.Array)
                    .Concat(SemanticExpressionWalk.All(element.Index))
                    .Concat(element.Second is { } second ? SemanticExpressionWalk.All(second) : [])
                    .Concat(element.ExtraIndices.IsDefaultOrEmpty ? [] : element.ExtraIndices.SelectMany(SemanticExpressionWalk.All)),
                SemanticExpression.Dereference deref => SemanticExpressionWalk.All(deref.Pointer),
                _ => []
            };
            foreach (var node in addressSubexpressions)
            {
                if (node is SemanticExpression.Local local && Structuring.StructuredLocalWrites.Writes(value, local.Id))
                {
                    return true;
                }

                if (node is SemanticExpression.Parameter param
                    && Structuring.StructuredLocalWrites.Writes(
                        new SemanticStatement.Expression(value, value.Evidence),
                        expr => expr is SemanticExpression.Parameter p && p.Index == param.Index))
                {
                    return true;
                }
            }

            return false;
        }

        public SemanticExpression Visit(SemanticExpression expression)
        {
            if (Done || _blocked)
            {
                return expression;
            }

            switch (expression)
            {
                case SemanticExpression.Local local when local.Id == localId:
                    Done = true;
                    return value;
                case SemanticExpression.Constant:
                case SemanticExpression.Parameter:
                case SemanticExpression.Local:
                case SemanticExpression.Unknown:
                    return expression;
                // `&&` / `||` 的右边只在左边定不下结果时才求值：会写 / 有副作用的值（真调用）原本无条件算过一次，代进右边就成了「有时不算」。
                // g4 ViewMain.CheckTaskDot：`orr w8, w20, w0` 把先调好的 CanReceive() 与旗标按位或（源码 `flag | CanReceive()`），
                // 写成 `flag || b` 之后再把调用代进右边，就成了 `true || CanReceive()`——那条路上不再调用。
                case SemanticExpression.Binary { Operator: "&&" or "||" } shortCircuit:
                {
                    var left = Visit(shortCircuit.Left);
                    if (Done || _blocked)
                    {
                        return shortCircuit with { Left = left };
                    }

                    // 短路运算右边仅在左边无法决定结果时求值：
                    // 既不能把会写/有副作用的值代进去，也不能把可能抛异常（NRE / 越界 / 除零）的值代进去，
                    // 否则左边短路时本应抛出的异常会被静默吞掉。
                    if ((_valueWrites || !CannotThrow(value)) && Mentions(shortCircuit.Right))
                    {
                        _blocked = true;
                        return shortCircuit with { Left = left };
                    }

                    return shortCircuit with { Left = left, Right = Visit(shortCircuit.Right) };
                }
                case SemanticExpression.Binary binary:
                    return binary with
                    {
                        Left = Visit(binary.Left),
                        Right = Visit(binary.Right)
                    };
                case SemanticExpression.Unary unary:
                    return unary with { Operand = Visit(unary.Operand) };
                // 按引用的形参。ref / out 位上被代入的值不是局部 / 形参 / 字段 / 数组元素时，代进去就成了 C# 写不出来的 `ref Foo()`
                // （发射端只能写成 `(nint)Foo()`），不代；in 位收值（C# 给非变量的实参建只读临时量，与这个只用一次的局部一样：
                // Unity 6 的 `Vector2.Normalize(Random.insideUnitCircle)`）。存储照代：按引用交出去、定义是某处存储之读的局部，
                // 在 IR 里就是那处存储的地址（语义层把取进寄存器的 `&obj.f` 写成了 obj.f 的读：trench LeanTween 的
                // `x0 = d.fromInternal.y; damp(…, ref x0, …)`，源码 `ref fromInternal.y`），代回去才是源码。
                // 例外：交出去的是栈格恢复出的变量（UnifiedMemoryFacts.IsFrameVariable）——那一格本身就是存储，定义只是往里拷了一份；
                // 代回定义就成了交出被拷的那处存储（UGUI ScrollRect.LateUpdate 内联的 CalculateOffset(Vector2.zero)：值形参 delta 的那一格，
                // 曾写成 `ref Vector2.zero`，CS0206，被调方写回的也成了别处）。
                case SemanticExpression.Call call when PassesByReference(call) && (!IsStorage(value) || PassesFrameVariable(call)):
                    _blocked = true;
                    return expression;
                // 栈上值类型的纯取值访问器（`bounds.center`）和字段读一样，任何调用都改不到它。
                case SemanticExpression.Call call when InlinedAccessorPurity.IsPureLoad(call) && OnStack(call.Receiver!):
                    return call with { Receiver = Visit(call.Receiver!) };
                // 内联访问器折回的取值在二进制里只是一次堆上的字段读：越过它与越过字段读同账（被代入的值自己会写时才挡，WritesNode 也不把它算写）。
                // trench CreateAccount 的 `CreateAccount(url, usernameInputField.text, emailInputField.text, …)`：先代进去的那个取值不该挡住后一个。
                case SemanticExpression.Call call when InlinedAccessorPurity.IsPureLoad(call):
                {
                    var visited = call with { Receiver = Visit(call.Receiver!) };
                    CrossedRead();
                    return visited;
                }
                // 按契约无副作用的库函数（KnownPureCalls）：只求值实参，调用本身不读写可变状态，代入可以越过它
                // （`float num = m20 * v.x + …; Quaternion.FromToRotation(a, b) * new Vector3(num, …)`）。
                case SemanticExpression.Call call when KnownPureCalls.IsPure(call):
                    return call with { Arguments = VisitAll(call.Arguments) };
                // 值类型纯查询（v.magnitude / n.HasValue / n.GetValueOrDefault）：只求值接收者与实参，调用本身不写内存、不抛异常。
                case SemanticExpression.Call call when KnownPureCalls.IsPureValueQuery(call):
                    return call with
                    {
                        Receiver = Visit(call.Receiver!),
                        Arguments = VisitAll(call.Arguments)
                    };
                // 值类型的实例方法拿的是接收者的地址：`T t = arr[i]; t.M()` 在副本上调用（foreach 的迭代变量就是这样），
                // 代成 `arr[i].M()` 就改到了元素本身。被代入的是存储位置时不代。与结构化阶段的 ExpressionInliningPass.CopiedValueReceiver
                // 同一条约定：属性取值、ToString / Equals 一类按 .NET 约定不改 this，基元的方法改不到自己，照常代。
                case SemanticExpression.Call { Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue managed } receiver } call
                    when receiver.Id == localId
                        && (IsStorage(value) || value is SemanticExpression.RuntimeIntrinsic { Name: "Default" })
                        && !IndirectResultAbi.IsPrimitive(managed)
                        && call.InlinedAccessor != InlinedAccessorKind.Getter
                        && !ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call):
                    _blocked = true;
                    return expression;
                // 只读的引擎调用（KnownPureCalls.IsReadOnly：transform.up、Time.deltaTime）不写托管内存：越过它只算越过一次读
                // （被代入的值自己会写时才挡）。
                case SemanticExpression.Call call when KnownPureCalls.IsReadOnly(call):
                {
                    var visited = call with
                    {
                        Receiver = call.Receiver is null ? null : Visit(call.Receiver),
                        Arguments = VisitAll(call.Arguments)
                    };
                    CrossedRead();
                    return visited;
                }

                case SemanticExpression.Call call:
                    // C# 先求值接收者再求值实参。GetRandom() 这类真调用必须先走
                    // 接收者：跨过 Instance 字段读就不能再塞进实参。
                    // 转换没有用户可见副作用；new T(无副作用实参) 是新鲜分配，
                    // 源码本来就写在实参位。这两种先走实参，才能收成
                    // Instance.Foo((T)field, new Action(OnFoo))。
                    SemanticExpression.Call rewrittenCall;
                    if (IsFreshAllocation(value)
                        && (call.Receiver is null
                            || call.Receiver is SemanticExpression.Field { IsStatic: true }
                            || (CannotThrow(call.Receiver) && !Writes(call.Receiver))))
                    {
                        rewrittenCall = call with
                        {
                            Arguments = VisitAll(call.Arguments),
                            Receiver = call.Receiver is null ? null : Visit(call.Receiver)
                        };
                    }
                    else
                    {
                        rewrittenCall = call with
                        {
                            Receiver = call.Receiver is null ? null : Visit(call.Receiver),
                            Arguments = VisitAll(call.Arguments)
                        };
                    }

                    CrossedWrite();
                    CrossedVariableWrite(call.Arguments, call.ParameterTypes, call);
                    return rewrittenCall;
                case SemanticExpression.Field field:
                    var rewrittenField = field with
                    {
                        Receiver = field.Receiver is null ? null : Visit(field.Receiver)
                    };
                    if (!(field.Receiver is { } owner && OnStack(owner)) && ManagedAliasing.ProjectedValue(field) is null)
                    {
                        CrossedRead();
                    }

                    return rewrittenField;
                case SemanticExpression.ArrayElement element:
                    // 当数组基址自身是不写且不受被代入值改写目标影响的纯存储（如静态字段 `Holder.grid`，clang 常在下标调用后再读回以免溢出寄存器）时，
                    // 允许先走下标，确保 `grid[op_Implicit(kind), Pick()]` 顺利还原；数组基址带副作用或会受 ref 改写时仍严格按 C# 从左到右先走 Array。
                    SemanticExpression.ArrayElement rewrittenElement;
                    if (!Writes(element.Array)
                        && !(_valueWrites && ValueMutatesAnyTargetVariable(element)))
                    {
                        rewrittenElement = element with
                        {
                            Index = Visit(element.Index),
                            Second = element.Second is { } second ? Visit(second) : null,
                            ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty ? element.ExtraIndices : VisitAll(element.ExtraIndices),
                            Array = Visit(element.Array)
                        };
                    }
                    else
                    {
                        rewrittenElement = element with
                        {
                            Array = Visit(element.Array),
                            Index = Visit(element.Index),
                            Second = element.Second is { } second ? Visit(second) : null,
                            ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty ? element.ExtraIndices : VisitAll(element.ExtraIndices)
                        };
                    }

                    CrossedRead();
                    return rewrittenElement;
                case SemanticExpression.NewObject creation:
                    var rewrittenCreation = creation with
                    {
                        Arguments = VisitAll(creation.Arguments)
                    };
                    if (!(pureValueConstruction && KnownPureCalls.IsPure(creation)))
                    {
                        CrossedWrite();
                    }

                    CrossedVariableWrite(creation.Arguments, creation.ParameterTypes, null);
                    return rewrittenCreation;
                case SemanticExpression.NewArray array:
                    // C# 先求各维长度、再分配，初始化器的元素按下标序在分配之后求值。
                    var length = Visit(array.Length);
                    var extraLengths = VisitAll(array.ExtraLengths);
                    CrossedWrite();
                    return array with { Length = length, ExtraLengths = extraLengths, Elements = VisitAll(array.Elements) };
                case SemanticExpression.RuntimeIntrinsic lane when IsRegisterLaneOperation(lane.Name):
                    return lane with { Arguments = VisitAll(lane.Arguments) };
                case SemanticExpression.RuntimeIntrinsic select when IsSelect(select.Name) && select.Arguments.Length == 3:
                    return VisitSelect(select);
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    var rewrittenIntrinsic = intrinsic with
                    {
                        Arguments = VisitAll(intrinsic.Arguments)
                    };
                    CrossedWrite();
                    return rewrittenIntrinsic;
                // lambda 的体在创建时不求值：代进去就把求值推迟到 lambda 执行时（sa PedAI.Awake 的
                // `x = en.Current; F.RunExceptionSafe(() => x.OnAwake(this))` 代成了 `() => en.Current.OnAwake(this)`，
                // 存起来晚跑就读到别的元素）。只有与时刻无关的值（常量、this、默认值）代进去才一样。
                case SemanticExpression.Lambda lambda when LambdaWritesTargetLocal(lambda, localId):
                    _blocked = true;
                    return lambda;
                case SemanticExpression.Lambda lambda when TimeInvariant(value):
                    return lambda with
                    {
                        Body = VisitLambdaBody(lambda.Body),
                        Graph = lambda.Graph is { } graph ? VisitLambdaGraph(graph) : null
                    };
                case SemanticExpression.Lambda lambda:
                    return lambda;
                case SemanticExpression.Await awaitExpression:
                    // 先求值被 await 的表达式，再挂起；挂起和调用一样可能改写任何状态。
                    var rewrittenAwait = awaitExpression with { Expression = Visit(awaitExpression.Expression) };
                    CrossedWrite();
                    return rewrittenAwait;
                case SemanticExpression.Dereference dereference:
                    var rewrittenPointer = Visit(dereference.Pointer);
                    CrossedRead();
                    return dereference with { Pointer = rewrittenPointer };
                case SemanticExpression.StackAlloc stackAlloc:
                    return stackAlloc with { Count = Visit(stackAlloc.Count) };
                case SemanticExpression.AddressOf addressOf:
                    if (addressOf.Target is SemanticExpression.Local { Id: var targetLocal } && targetLocal == localId)
                    {
                        _blocked = true;
                        return addressOf;
                    }

                    var rewrittenAddressTarget = Visit(addressOf.Target);
                    CrossedRead();
                    return addressOf with { Target = rewrittenAddressTarget };
                default:
                    _blocked = true;
                    return expression;
            }
        }

        /// <summary>
        /// 栈上的值类型：值类型局部、按值传入的值类型形参，以及它们的（嵌套）值类型字段。别处只能经 ref / out 改它，
        /// 而那是同一句里更早求值的调用——那次调用本身已经挡住了代入（<see cref="CrossedWrite"/>）；
        /// 被代入的调用拿不到它的引用（C# 不许把局部的 ref 存到堆上）。所以读它与读局部一样，跨过去不改先后结果
        /// （<c>int num = Random.Range(4, 6); rb.AddExplosionForce(3f, bounds.center, 3f, num, …)</c>）。
        /// </summary>
        private static bool OnStack(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Local { Type: TypeConstraint.ManagedValue } => true,
                // 值类型实例方法的 this（Index == -1）以及 ref/out/in 形参指向调用方存储，不是独占栈值。
                SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.ManagedValue } parameter
                    when !ByRefParameterAccessFolding.IsByRef(parameter) => true,
                SemanticExpression.Field { IsStatic: false, Receiver: { } owner, Type: TypeConstraint.ManagedValue } => OnStack(owner),
                _ => false
            };

        /// <summary>
        /// 选择 <c>c ? a : b</c>：先求条件，两臂只求被选中的那一臂。条件位照常代入；代进臂里就成了有条件求值——
        /// 原来无条件算一次的值改成只在那一臂算，只有既无副作用、又不会抛的值（<see cref="CannotThrow"/>）才可以。
        /// </summary>
        private SemanticExpression VisitSelect(SemanticExpression.RuntimeIntrinsic select)
        {
            var condition = Visit(select.Arguments[0]);
            if (Done || _blocked)
            {
                return select with { Arguments = select.Arguments.SetItem(0, condition) };
            }

            if (!CannotThrow(value) && (Mentions(select.Arguments[1]) || Mentions(select.Arguments[2])))
            {
                _blocked = true;
                return select with { Arguments = select.Arguments.SetItem(0, condition) };
            }

            return select with { Arguments = [condition, Visit(select.Arguments[1]), Visit(select.Arguments[2])] };
        }

        private bool Mentions(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local local && local.Id == localId);

        /// <summary>目标还没找到，说明代入要跨过刚刚这次读。</summary>
        private void CrossedRead() => _blocked |= !Done && _valueWrites;

        /// <summary>同上，跨过的是一次可能改写状态的求值。</summary>
        private void CrossedWrite() => _blocked |= !Done && _valueTouches;

        /// <summary>被代入的值读的局部 / 形参（<see cref="Variable"/> 的写法）。</summary>
        private readonly HashSet<string> _valueVariables = SemanticExpressionWalk.All(value)
            .Select(Variable)
            .OfType<string>()
            .ToHashSet(StringComparer.Ordinal);

        /// <summary>
        /// 越过的调用 / 构造可能改写被代入的值读的局部 / 形参：经 ref / out 实参交出（形参类型不知道时值类型的按地址算），
        /// 或在值类型的它上面调可能改 this 的实例方法（属性取值、ToString 一类不改）。越过去再求值就读到了新值：
        /// <c>t = v; Use(Foo(ref v), t)</c> 代成 <c>Use(Foo(ref v), v)</c>，读的是 Foo 改过的 v。局部本身不算碰堆（<see cref="Touches"/>），跨过调用不挡，要在这里挡。
        /// </summary>
        private void CrossedVariableWrite(ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> parameters, SemanticExpression.Call? call)
        {
            bool Read(SemanticExpression expression) => Variable(expression) is { } variable && _valueVariables.Contains(variable);

            for (var index = 0; index < arguments.Length; index++)
            {
                var known = !parameters.IsDefault && index < parameters.Length && parameters[index] is not TypeConstraint.Unknown;
                if (Read(arguments[index])
                    && (known
                        ? parameters[index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                        : arguments[index].Type is TypeConstraint.ManagedValue))
                {
                    _blocked = true;
                    return;
                }
            }

            if (call is { Receiver: { Type: TypeConstraint.ManagedValue } receiver }
                && Read(receiver)
                && !ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call))
            {
                _blocked = true;
            }
        }

        public ImmutableArray<SemanticExpression> VisitAll(
            ImmutableArray<SemanticExpression> items)
        {
            if (items.IsDefaultOrEmpty)
            {
                return items;
            }

            var builder = items.ToBuilder();
            for (var index = 0; index < builder.Count; index++)
            {
                builder[index] = Visit(builder[index]);
            }

            return builder.ToImmutable();
        }

        private static bool TimeInvariant(SemanticExpression candidate) =>
            candidate is SemanticExpression.Constant
                or SemanticExpression.Parameter { Index: -1 }
                or SemanticExpression.RuntimeIntrinsic { Name: "Default" };

        private SemanticStatement.Assign RewriteLambdaAssign(SemanticStatement.Assign assign)
        {
            var target = VisitTargetAddress(assign.Target);
            var rhs = Visit(assign.Value);
            return assign with { Target = target, Value = rhs };
        }

        private static bool LambdaWritesTargetLocal(SemanticExpression.Lambda lambda, int targetLocalId)
        {
            static int? RootLocalId(SemanticExpression expr) => expr switch
            {
                SemanticExpression.Local loc => loc.Id,
                SemanticExpression.AddressOf addr => RootLocalId(addr.Target),
                SemanticExpression.Field { IsStatic: false, Receiver: { } r, Type: TypeConstraint.ManagedValue } => RootLocalId(r),
                SemanticExpression.Unary { Operand: var op } u when Structuring.SemanticAliasing.IsAddressTakenUnary(u) => RootLocalId(op),
                _ => null
            };

            static bool ExprWritesLocal(SemanticExpression expr, int localId)
            {
                switch (expr)
                {
                    case SemanticExpression.AddressOf addr when RootLocalId(addr.Target) == localId:
                        return true;
                    case SemanticExpression.Unary u when Structuring.SemanticAliasing.IsMutatingUnary(u) && RootLocalId(u.Operand) == localId:
                        return true;
                    case SemanticExpression.Call call:
                        if (call.StructureReturn is { } sret && RootLocalId(sret) == localId)
                        {
                            return true;
                        }

                        if (call.Receiver is { } recv
                            && call.InlinedAccessor != InlinedAccessorKind.Getter
                            && !ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call)
                            && (recv.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef
                                || recv is SemanticExpression.AddressOf)
                            && RootLocalId(recv) == localId)
                        {
                            return true;
                        }

                        for (var i = 0; i < call.Arguments.Length; i++)
                        {
                            var arg = call.Arguments[i];
                            var isByRefParam = !call.ParameterTypes.IsDefaultOrEmpty
                                && i < call.ParameterTypes.Length
                                && call.ParameterTypes[i] is TypeConstraint.ManagedByRef;
                            if ((isByRefParam || arg is SemanticExpression.AddressOf || arg.Type is TypeConstraint.ManagedByRef)
                                && RootLocalId(arg) == localId)
                            {
                                return true;
                            }
                        }

                        break;
                    case SemanticExpression.NewObject created:
                        for (var i = 0; i < created.Arguments.Length; i++)
                        {
                            var arg = created.Arguments[i];
                            var isByRefParam = !created.ParameterTypes.IsDefaultOrEmpty
                                && i < created.ParameterTypes.Length
                                && created.ParameterTypes[i] is TypeConstraint.ManagedByRef;
                            if ((isByRefParam || arg is SemanticExpression.AddressOf || arg.Type is TypeConstraint.ManagedByRef)
                                && RootLocalId(arg) == localId)
                            {
                                return true;
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic intr:
                        if (intr.StructureReturn is { } intrSret && RootLocalId(intrSret) == localId)
                        {
                            return true;
                        }

                        break;
                    case SemanticExpression.Lambda nested:
                        return LambdaWritesTargetLocal(nested, localId);
                }

                return SemanticExpressionWalk.Children(expr).Any(child => ExprWritesLocal(child, localId));
            }

            static bool StmtWritesLocal(SemanticStatement stmt, int localId)
            {
                switch (stmt)
                {
                    case SemanticStatement.Assign assign when RootLocalId(assign.Target) == localId:
                        return true;
                    case SemanticStatement.StoreIntrinsic { Arguments: var args } when args.Any(a => RootLocalId(a) == localId):
                        return true;
                }

                return SemanticExpressionWalk.Roots(stmt).Any(r => ExprWritesLocal(r, localId));
            }

            foreach (var stmt in lambda.Body)
            {
                if (StmtWritesLocal(stmt, targetLocalId))
                {
                    return true;
                }
            }

            if (lambda.Graph is { } graph)
            {
                foreach (var stmt in graph.Blocks.SelectMany(b => b.Statements))
                {
                    if (StmtWritesLocal(stmt, targetLocalId))
                    {
                        return true;
                    }
                }
            }

            return false;
        }

        private SemanticMethod VisitLambdaGraph(SemanticMethod graph)
        {
            var blocks = ImmutableArray.CreateBuilder<SemanticBlock>(graph.Blocks.Count);
            var changed = false;
            foreach (var block in graph.Blocks)
            {
                var body = VisitLambdaBody(block.Statements);
                changed |= !body.Equals(block.Statements);
                blocks.Add(block with { Statements = body });
            }

            return changed ? SemanticReachability.WithBlocks(graph, blocks) : graph;
        }

        private ImmutableArray<SemanticStatement> VisitLambdaBody(
            ImmutableArray<SemanticStatement> body)
        {
            if (body.IsDefaultOrEmpty)
            {
                return body;
            }

            var builder = body.ToBuilder();
            for (var index = 0; index < builder.Count; index++)
            {
                builder[index] = builder[index] switch
                {
                    SemanticStatement.Expression expression =>
                        expression with { Value = Visit(expression.Value) },
                    SemanticStatement.Return { Value: { } value } returned =>
                        returned with { Value = Visit(value) },
                    SemanticStatement.Assign assign => RewriteLambdaAssign(assign),
                    SemanticStatement.Throw thrown =>
                        thrown with { Value = Visit(thrown.Value) },
                    SemanticStatement.ConditionalBranch branch =>
                        branch with { Condition = Visit(branch.Condition) },
                    SemanticStatement.IndirectBranch indirect =>
                        indirect with { Target = Visit(indirect.Target) },
                    SemanticStatement.StoreIntrinsic store =>
                        store with { Arguments = VisitAll(store.Arguments) },
                    _ => builder[index]
                };
            }

            return builder.ToImmutable();
        }
    }
}
