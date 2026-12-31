using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

internal sealed partial class CSharpExpressionEmitter
{
    private readonly CSharpSymbolNames _names;
    private readonly IReadOnlyDictionary<int, TypeConstraint> _localTypes;
    private readonly TypeKey? _declaringType;

    /// <summary>this 上的实例构造调用的注解：数据是 <c>base</c> 或 <c>this</c>。</summary>
    public const string ConstructorChainAnnotation = "il2cpp.ctor-chain";
    private readonly string? _ownerProperty;
    private readonly string? _ownerMethod;
    private readonly IEnumMemberNamer? _enums;
    private readonly IParameterDefaultLookup? _parameterDefaults;
    private readonly IGenericConstraintLookup? _genericConstraints;

    /// <summary>委托类型的元数据事实（导出时发射在流水线之外，线程上下文不在；用发射器自己的签名表）。</summary>
    private IDelegateTypeLookup? DelegateFacts => _parameterDefaults as IDelegateTypeLookup;
    internal HashSet<int> DeclaredLocals { get; }

    internal HashSet<int> SnapshotDeclaredLocals() => [.. DeclaredLocals];

    internal void RestoreDeclaredLocals(HashSet<int> snapshot)
    {
        DeclaredLocals.Clear();
        DeclaredLocals.UnionWith(snapshot);
    }

    /// <summary>当前 lambda 或局部函数独占的第 0 段局部。null 表示正在发射外层方法。</summary>
    internal HashSet<int>? LambdaOwnLocals { get; set; }

    /// <summary>
    /// lambda 与外层共用的第 0 段局部是捕获，在体内声明会遮蔽外层变量。
    /// </summary>
    internal bool Declares(SemanticExpression.Local local) =>
        (LambdaOwnLocals is null || local.Id >= SemanticLocalRenumbering.NestedBase || LambdaOwnLocals.Contains(local.Id))
        && DeclaredLocals.Add(local.Id);

    /// <summary>
    /// 带结构化体的 lambda 要由语句发射器发体（if / 循环 / 局部声明都在那边）。表达式发射器不持有语句发射器，
    /// 由后者挂上来。返回类型用于收敛 <c>return</c>，原始块图用于区分捕获和结构化期间新增的局部。
    /// </summary>
    internal Func<StructuredStatement.Block, TypeConstraint?, SemanticMethod?, BlockSyntax>? LambdaBlockEmitter { get; set; }

    public CSharpExpressionEmitter(
        CSharpSymbolNames names,
        IReadOnlyDictionary<int, TypeConstraint>? localTypes = null,
        TypeKey? declaringType = null,
        string? ownerMethod = null,
        IEnumMemberNamer? enums = null,
        IParameterDefaultLookup? parameterDefaults = null,
        IGenericConstraintLookup? genericConstraints = null)
    {
        _names = names;
        _localTypes = localTypes
            ?? System.Collections.Immutable.ImmutableDictionary<int, TypeConstraint>.Empty;
        _declaringType = declaringType;
        _ownerProperty = CSharpNames.AccessorProperty(ownerMethod);
        _ownerMethod = ownerMethod;
        _enums = enums;
        _parameterDefaults = parameterDefaults;
        _genericConstraints = genericConstraints;
        DeclaredLocals = [];
    }

    /// <summary>
    /// 局部的定型分散在各个使用点上，赋值点持有的往往还是最初的 <c>Unknown</c>。判断能不能
    /// 直接写成成员调用要看全方法统一后的类型，否则会对着已经声明成具体类型的局部再补一次
    /// 多余的转换。
    /// </summary>
    internal TypeConstraint TypeOf(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Local local
            && _localTypes.TryGetValue(local.Id, out var unified))
        {
            return unified;
        }

        if (expression is SemanticExpression.Call byRefCall
            && TryByRefCallValueType(byRefCall) is { } dereferenced)
        {
            return dereferenced;
        }

        // 原生 max_length 是机器字，写成 Array.Length 时 C# 的值恒为 int。
        if (expression is SemanticExpression.Field { Receiver: not null } field && IsManagedArrayLength(field))
        {
            return new TypeConstraint.Integer(32, Signedness.Signed, field.Evidence);
        }

        if (SplatFloat(expression) is { } splat)
        {
            return splat.Type;
        }


        if (expression is SemanticExpression.NewObject created
            && CSharpTypeRenderer.RenderName(expression.Type) == "object"
            && CSharpTypeRenderer.IsDirectTypeName(created.ObjectType))
        {
            return new TypeConstraint.ManagedReference(created.ObjectType, created.Evidence);
        }

        if (IsStringCharAccess(expression))
        {
            return new TypeConstraint.Integer(
                16,
                Signedness.Unsigned,
                expression.Evidence,
                IsCharacter: true);
        }

        if (StringResultType(expression) is { } text)
        {
            return text;
        }

        if (CollectionElementResult(expression) is { } element)
        {
            return element;
        }

        if (expression is SemanticExpression.Binary { Operator: "&" or "|" or "^" } bitwise)
        {
            return AlignBitwiseLiteral(bitwise).Type;
        }

        if (expression is SemanticExpression.Binary binary
            && binary.Operator is "+" or "-" or "*" or "/" or "%"
            && (IsEnumLike(binary.Left.Type)
                || IsEnumLike(binary.Right.Type)
                || IsEnumLike(binary.Type)))
        {
            return EnumUnderlyingArithmeticType(binary.Left.Type, binary.Right.Type, binary.Type, binary.Evidence);
        }

        if (SelectArmType(expression, TypeOf) is { } arm)
        {
            return arm;
        }

        return expression is SemanticExpression.Binary vectorBinary
            && VectorOperandType(vectorBinary, TypeOf, IsEnumLike) is { } vector
                ? vector
                : expression.Type;
    }

    /// <summary>
    /// 两臂是同一个托管类型的选择（sa Weapon 的 Aggregate lambda：<c>h1.distance &lt;= h2.distance ? h1 : h2</c>）：csel 选的是两颗值的地址，
    /// 选择本身按寄存器定型；C# 条件表达式的类型就是两臂的类型，再按目标转一次是多余的 <c>(RaycastHit)(…)</c>。不是这种选择时为 null。
    /// </summary>
    internal static TypeConstraint? SelectArmType(SemanticExpression expression, Func<SemanticExpression, TypeConstraint> typeOf)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Arguments: [_, var whenTrue, var whenFalse] } select
            || !SemanticSubstitution.IsSelect(select.Name))
        {
            return null;
        }

        var arm = typeOf(whenTrue);
        var other = typeOf(whenFalse);
        if (arm is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference or TypeConstraint.Enum
            && CSharpTypeRenderer.RenderName(other) == CSharpTypeRenderer.RenderName(arm))
        {
            return arm;
        }

        // ECMA-334 §12.18 / §12.14：两臂存在隐式引用继承关系时静态类型为基类；若两臂为互不继承的不同引用类型，发射层会显式写 `(object)a : b`，静态类型为 `object`。
        if (arm is TypeConstraint.ManagedReference { Type: { } trueRef } trueConstraint
            && other is TypeConstraint.ManagedReference { Type: { } falseRef } falseConstraint)
        {
            if (CSharpCoercion.TypeHierarchy is { } hierarchy)
            {
                if (hierarchy(trueRef, falseRef) == true)
                {
                    return falseConstraint;
                }

                if (hierarchy(falseRef, trueRef) == true)
                {
                    return trueConstraint;
                }
            }

            return new TypeConstraint.ManagedReference(
                new TypeKey("mscorlib.dll", "System", "Object"),
                select.Evidence);
        }

        // 一臂是托管引用、另一臂是空指针常量（null 或整数 0）时，发射层生成 `cond ? refExpr : null`，其 C# 静态类型即该托管引用类型。
        if ((arm is TypeConstraint.ManagedReference && IsNullOrZeroConstant(whenFalse))
            || (other is TypeConstraint.ManagedReference && IsNullOrZeroConstant(whenTrue)))
        {
            return arm is TypeConstraint.ManagedReference ? arm : other;
        }

        // 选择自己没定型（寄存器宽度说不清：一臂是 64 位立即数、一臂是 int 局部）时按 C# 条件表达式的规则定：
        // 字面量臂在另一臂的类型里放得下，整条就是另一臂的类型（g3 ObjectBreak：`(num5 == 4 && flag) ? 8 : num5` 是 int，
        // 不是 `(int)(… ? 8L : num5)`）；两臂同型就是那个类型。
        if (select.Type is not (TypeConstraint.Unknown or TypeConstraint.Conflict))
        {
            return null;
        }

        var (literal, typed) = whenTrue is SemanticExpression.Constant left && whenFalse is not SemanticExpression.Constant
            ? (left, other)
            : whenFalse is SemanticExpression.Constant right && whenTrue is not SemanticExpression.Constant
                ? (right, arm)
                : ((SemanticExpression.Constant?)null, arm);
        if (typed is not (TypeConstraint.Integer { Width: > 1 } or TypeConstraint.Float or TypeConstraint.Enum))
        {
            return null;
        }

        return literal is null
            ? CSharpTypeRenderer.RenderName(other) == CSharpTypeRenderer.RenderName(typed) ? typed : null
            : CSharpTypeRenderer.RenderName(literal.Type) == CSharpTypeRenderer.RenderName(typed) || CSharpLiteralTyping.Retype(literal, typed) is not null
                ? typed
                : null;

        static bool IsNullOrZeroConstant(SemanticExpression candidate) =>
            candidate is SemanticExpression.Constant c
            && (c.Value is null
                || (c.Type is not TypeConstraint.Float && SemanticConstants.TryInt64(c, out var v) && v == 0));
    }

    /// <summary>
    /// <c>Vector3 * float</c> 在机器层是 <c>*f</c>，定型跟着浮点走；C# 里这是一次
    /// 重载运算，结果仍是向量。不把类型收回去，赋值/实参就会走数值→引用的
    /// <c>FromPointer</c>，源码里的 <c>forward * throwForce</c> 就没了。
    /// </summary>
    internal static TypeConstraint? VectorOperandType(
        SemanticExpression.Binary binary,
        Func<SemanticExpression, TypeConstraint>? typeOf = null,
        Func<TypeConstraint, bool>? isEnumLike = null)
    {
        if (binary.Operator is not ("+" or "+f" or "-" or "-f" or "*" or "*f" or "/" or "/f"))
        {
            return null;
        }

        TypeConstraint Type(SemanticExpression value) => typeOf?.Invoke(value) ?? value.Type;
        var left = Type(binary.Left);
        var right = Type(binary.Right);
        // 枚举的加减是底层整数运算，不是 Vector3 那种重载。连续 switch 会写成
        // `e - 63`，当成向量运算符既编不过，也把区间检查藏起来了。
        if (left is TypeConstraint.Enum
            || right is TypeConstraint.Enum
            || isEnumLike?.Invoke(left) == true
            || isEnumLike?.Invoke(right) == true)
        {
            return null;
        }

        var leftKey = TypeKeyOf(left);
        var rightKey = TypeKeyOf(right);
        // Quaternion * Vector3 返回 Vector3，Matrix4x4 * Vector4 返回 Vector4：
        // 绝不可盲目假设任意非 System 运算符重载都返回左操作数类型（否则把 Quaternion * Vector3 错标成 Quaternion）。
        if (binary.Operator is "*" or "*f" && leftKey is { } lk && rightKey is { } rk)
        {
            if (lk.Name == "Quaternion" && rk.Name == "Vector3")
            {
                return right;
            }

            if (lk.Name == "Matrix4x4" && rk.Name == "Vector4")
            {
                return right;
            }
        }

        // 两个相同的非 System 数值向量/结构体之间的算术运算结果仍是该类型；
        // 若两者不同（如双向隐式转换的 Vector2 - Vector3），仅当 IR 节点自身已明确标出结果是其中之一时采用节点类型，
        // 绝不盲猜左操作数类型。
        if (IsOperatorOverloadType(left) && IsOperatorOverloadType(right))
        {
            var leftName = CSharpTypeRenderer.RenderName(left);
            var rightName = CSharpTypeRenderer.RenderName(right);
            if (leftName == rightName)
            {
                return left;
            }

            if (IsOperatorOverloadType(binary.Type))
            {
                var resultName = CSharpTypeRenderer.RenderName(binary.Type);
                if (resultName == leftName || resultName == rightName)
                {
                    return binary.Type;
                }
            }

            return null;
        }

        if (IsOperatorOverloadType(left) && (right is TypeConstraint.Float or TypeConstraint.Integer))
        {
            return left;
        }

        if (IsOperatorOverloadType(right) && (left is TypeConstraint.Float or TypeConstraint.Integer))
        {
            return right;
        }

        return null;
    }

    private static bool IsOperatorOverloadType(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type.Namespace: not "System" }
            or TypeConstraint.ManagedReference { Type: { Namespace: not "System" } };

    public ExpressionSyntax Emit(SemanticExpression expression)
    {
        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        return expression switch
        {
            SemanticExpression.Constant constant => CSharpExpressionPrimitives.Constant(constant, _enums),
            SemanticExpression.Parameter parameter => EmitParameter(parameter),
            SemanticExpression.Local local => EmitLocal(local),
            SemanticExpression.Binary binary => EmitBinary(binary),
            SemanticExpression.Unary unary => EmitUnary(unary),
            SemanticExpression.Call call => EmitCall(call),
            SemanticExpression.Field field => EmitField(field),
            SemanticExpression.ArrayElement element => EmitArrayElement(element),
            SemanticExpression.NewObject creation => EmitNewObject(creation),
            SemanticExpression.NewArray array => EmitNewArray(array),
            SemanticExpression.Lambda lambda => EmitLambda(lambda),
            SemanticExpression.Await awaitExpression => EmitAwait(awaitExpression),
            SemanticExpression.StackAlloc stackAlloc => EmitStackAlloc(stackAlloc),
            SemanticExpression.Dereference deref => SyntaxFactory.PrefixUnaryExpression(
                SyntaxKind.PointerIndirectionExpression,
                Parenthesized(Emit(deref.Pointer))),
            SemanticExpression.AddressOf addr => SyntaxFactory.PrefixUnaryExpression(
                SyntaxKind.AddressOfExpression,
                Parenthesized(Emit(addr.Target))),
            SemanticExpression.RuntimeIntrinsic intrinsic => EmitIntrinsic(intrinsic),
            SemanticExpression.Unknown unknown => EmitUnknown(unknown),
            _ => throw new NotSupportedException($"不支持的表达式：{expression.GetType().Name}")
        };
    }

    private ExpressionSyntax EmitStackAlloc(SemanticExpression.StackAlloc stackAlloc)
    {
        var elementType = CSharpTypeRenderer.RenderStorage(stackAlloc.ElementType);
        var count = EmitArrayIndex(stackAlloc.Count);
        var rank = SyntaxFactory.ArrayRankSpecifier(
            SyntaxFactory.SingletonSeparatedList(count));
        return SyntaxFactory.StackAllocArrayCreationExpression(
            SyntaxFactory.ArrayType(
                elementType,
                SyntaxFactory.SingletonList(rank)));
    }

    private ExpressionSyntax EmitParameter(SemanticExpression.Parameter parameter)
    {
        if (parameter.Index == -1 && _names.AllowThis)
        {
            return SyntaxFactory.ThisExpression();
        }

        return _names.TryParameter(parameter, out var name)
            ? SyntaxFactory.IdentifierName(name)
            : EmitGenericIntrinsic(
                parameter.Type,
                "Unknown",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal(
                            $"未声明参数索引 {parameter.Index}"))
                ]);
    }

    /// <summary>
    /// 发射时代表别的表达式的局部：源码只求值一次、IR 里用了两次名字的临时变量（<c>T t = E; t.n++</c>，见语句发射器的 TryEmitThroughTemp）。
    /// </summary>
    internal Dictionary<int, ExpressionSyntax> LocalAliases { get; } = [];

    private ExpressionSyntax EmitLocal(SemanticExpression.Local local) =>
        LocalAliases.TryGetValue(local.Id, out var alias)
            ? alias
            : _names.IsDefined(local)
            ? SyntaxFactory.IdentifierName(_names.Local(local))
            : EmitGenericIntrinsic(
                local.Type,
                "Unknown",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal(
                            $"未定义局部值 {local.Id}"))
                ]);

    /// <summary>
    /// 数组元素访问。基址带上了数组类型才写成 <c>arr[i]</c>——那时下标一定能转成
    /// <c>int</c>，索引器也一定存在；类型不确定时仍走 intrinsic，不写出编译不过的下标。
    /// </summary>
    private ExpressionSyntax EmitArrayElement(SemanticExpression.ArrayElement element)
    {
        var array = EmitArrayReceiver(element);
        if (array is null)
        {
            var unknown = new List<ExpressionSyntax>
            {
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.StringLiteralExpression,
                    SyntaxFactory.Literal("array.get")),
                Emit(element.Array),
                Emit(PeelIndexWidening(element.Index))
            };
            if (element.Second is { } missing)
            {
                unknown.Add(Emit(PeelIndexWidening(missing)));
            }

            if (!element.ExtraIndices.IsDefaultOrEmpty)
            {
                foreach (var extra in element.ExtraIndices)
                {
                    unknown.Add(Emit(PeelIndexWidening(extra)));
                }
            }

            return EmitGenericIntrinsic(element.Type, "Invoke", unknown);
        }

        // C# 的下标本来就收 int/uint/long/ulong 四种，寄存器宽度推出来的 64 位下标不必
        // 套一层 (int)。别的定型（object、引用）才需要转换，否则连编译都过不去。
        // 多维是 arr[i, j]，第二下标同样走这套宽度规则。
        // il2cpp（2020–6000）算元素地址前会把 i32 下标 sign_extend 成 64 位；
        // 那是寻址 ABI，不是源码里的 (long)i。
        // 指针的第 0 个元素就是解引用：`*p`（ECMA-334 §23.6.2），源码里循环推着指针走时都这么写。
        if (element.Second is null
            && element.ExtraIndices.IsDefaultOrEmpty
            && (CSharpTypeRenderer.IsPointer(element.Array.Type) || CSharpTypeRenderer.IsPointer(TypeOf(element.Array)))
            && element.Index is SemanticExpression.Constant zeroIndex
            && SemanticConstants.TryInt64(zeroIndex, out var elementIndex)
            && elementIndex == 0)
        {
            return SyntaxFactory.PrefixUnaryExpression(SyntaxKind.PointerIndirectionExpression, Parenthesized(array));
        }

        var indices = new List<ArgumentSyntax> { SyntaxFactory.Argument(EmitArrayIndex(element.Index)) };
        if (element.Second is SemanticExpression.RuntimeIntrinsic { Name: ArrayAddressing.TrailingIndices, Arguments: var trailing })
        {
            indices.AddRange(trailing.Select(index => SyntaxFactory.Argument(EmitArrayIndex(index))));
        }
        else if (element.Second is { } second)
        {
            indices.Add(SyntaxFactory.Argument(EmitArrayIndex(second)));
        }

        if (!element.ExtraIndices.IsDefaultOrEmpty)
        {
            foreach (var extra in element.ExtraIndices)
            {
                indices.Add(SyntaxFactory.Argument(EmitArrayIndex(extra)));
            }
        }

        return SyntaxFactory.ElementAccessExpression(
            array,
            SyntaxFactory.BracketedArgumentList(SyntaxFactory.SeparatedList(indices)));
    }

    private ExpressionSyntax EmitArrayIndex(SemanticExpression index)
    {
        index = NarrowIndexArithmetic(PeelIndexWidening(index));
        // 常数下标放得进 int 就按 int 写：地址里折出来的列号带着 64 位的寻址定型（`colors[j, 2L]`），源码是 `colors[j, 2]`，
        // 指的是同一个元素。
        if (index is SemanticExpression.Constant { Type: TypeConstraint.Integer { IsCharacter: false } } literal
            && SemanticConstants.TryInt64(literal, out var position)
            && position is >= 0 and <= int.MaxValue)
        {
            return Emit(new SemanticExpression.Constant((int)position, new TypeConstraint.Integer(32, Signedness.Signed, literal.Evidence), literal.Evidence));
        }

        // 用户 op_Implicit→整数：C# 下标位会做这次隐式转换，源码写
        // <c>arr[chainType]</c> 而不是 <c>arr[(int)chainType]</c>。
        if (TryPeelImplicitNumeric(index, out var converted)
            && CSharpTypeRenderer.RenderName(index.Type) is "int" or "uint" or "long" or "ulong")
        {
            return Emit(converted);
        }

        // cset 出来的 0 / 1 直接当下标（ChainOffer 的 `SprChainState[myState == opened ? 1 : 0]`）：bool 没有到 int 的转换，
        // `(int)(c)` 编不过（CS0030），写成 `c ? 1 : 0`。
        if (TryEmitBooleanAs(index, new TypeConstraint.Integer(32, Signedness.Signed, index.Evidence)) is { } chosen)
        {
            return chosen;
        }

        var emitted = Emit(index);
        return CSharpTypeRenderer.RenderName(index.Type) is "int" or "uint" or "long" or "ulong"
            ? emitted
            : SyntaxFactory.CastExpression(
                SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)),
                Parenthesized(emitted));
    }

    /// <summary>
    /// 节点已经是数组元素时，接收者声明还停在 <c>object</c> 就套一层元素数组类型，
    /// 写出 <c>((T[])arr)[i]</c>，不要退回 <c>array.get</c>。元素类型也未知才放弃。
    /// </summary>
    /// <summary>
    /// 寻址用的抬宽（<c>sign_extend</c> / <c>zero_extend</c> / 整型 convert）在
    /// C# 下标里没有对应物。只剥操作数已经是整数的那一层，避免把指针抬宽收成下标。
    /// 不剥 <c>truncate</c>：那会改值。
    /// </summary>
    /// <summary>
    /// il2cpp 的下标就是 C# 的 int：<c>SetAt((il2cpp_array_size_t)(i + 2), …)</c>，越界检查按 <c>(uint32_t)index</c> 比。
    /// clang 借 <c>add nsw</c> 把 <c>sext(i + 2)</c> 改写成 64 位的 <c>sext(i) + 2</c>，下标位上就成了按 long 定型的加法
    /// （RopeVisual 的 <c>tris[(long)(num5 + 2)]</c>）。操作数都是 32 位以内的整数（或放得进 int 的常量）的加减乘，
    /// 在下标位按 int 写回；有一个操作数本身就是 64 位的不动。
    /// </summary>
    private static SemanticExpression NarrowIndexArithmetic(SemanticExpression index)
    {
        if (index is not SemanticExpression.Binary
            {
                Operator: "+" or "-" or "*",
                Type: TypeConstraint.Integer { Width: 64 } wide
            } binary
            || NarrowIndexOperand(binary.Left) is not { } left
            || NarrowIndexOperand(binary.Right) is not { } right)
        {
            return index;
        }

        return binary with { Left = left, Right = right, Type = new TypeConstraint.Integer(32, Signedness.Signed, wide.Evidence) };
    }

    private static SemanticExpression? NarrowIndexOperand(SemanticExpression operand) =>
        NarrowIndexArithmetic(PeelIndexWidening(operand)) switch
        {
            SemanticExpression.Constant constant
                when SemanticConstants.TryInt64(constant, out var value) && value is >= int.MinValue and <= int.MaxValue =>
                constant with { Value = (int)value, Type = new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence) },
            SemanticExpression.Constant => null,
            { Type: TypeConstraint.Integer { Width: <= 32 } } narrow => narrow,
            _ => null
        };

    private static SemanticExpression PeelIndexWidening(SemanticExpression index)
    {
        while (index is SemanticExpression.Unary
            {
                Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast",
                Operand: { Type: TypeConstraint.Integer } inner
            })
        {
            index = inner;
        }

        return index;
    }

    private ExpressionSyntax? EmitArrayReceiver(SemanticExpression.ArrayElement element)
    {
        // `ref T[] array` 形参在语义层按值视图走，类型落成数组名的 ManagedValue（数组不会是值类型）：C# 里照样直接 `array[i]`。
        if (ManagedArrayType.IsArray(TypeOf(element.Array))
            || ManagedArrayType.IsArray(element.Array.Type)
            || element.Array.Type is TypeConstraint.ManagedValue { Type: { } view } && ManagedArrayType.IsArray(view)
            || ArrayAddressing.IsNativeArrayValue(TypeOf(element.Array))
            || ArrayAddressing.IsNativeArrayValue(element.Array.Type)
            || ArrayAddressing.IsSpanValue(TypeOf(element.Array))
            || ArrayAddressing.IsSpanValue(element.Array.Type)
            // metadata 声明成 T* 的形参 / 字段（类型壳照 metadata 写成指针）、UnmanagedPointerTyping 定成 T* 的局部，
            // 以及任何定型为 T* 的显式转换/指针算术表达式：指针元素访问 p[i] / *p（ECMA-334 §23.6.2 / §23.6.4）。
            || CSharpTypeRenderer.IsPointer(element.Array.Type)
            || CSharpTypeRenderer.IsPointer(TypeOf(element.Array)))
        {
            return EmitOperand(element.Array);
        }

        if (!ManagedArrayType.TryCreate(element.Type, out var arrayKey)
            || !CanCastArrayElementType(element.Type))
        {
            return null;
        }

        var arrayType = new TypeConstraint.ManagedReference(arrayKey, element.Evidence);
        var rendered = CSharpTypeRenderer.RenderName(arrayType);
        return rendered == "object"
            ? null
            : SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(arrayType),
                    EmitOperand(element.Array)));
    }

    /// <summary>可交换的运算：常量摆在右边才像人写的（<c>i + 1</c> 而不是 <c>1 + i</c>）。</summary>
    private static readonly string[] Commutative = ["+", "+f", "*", "*f", "&", "|", "^", "==", "!="];

    /// <summary>
    /// clang（LLVM）把 <c>x - c</c> 规范成 <c>x + (-c)</c>（<c>fadd s0, s0, s1</c>，s1 = -1.0）：源码多半是减法。IEEE 754 的减法就定义为加上
    /// 相反数，写成 <c>x - 1f</c> 逐位相同。只认小于 0 的浮点常数（-0、NaN 照旧）；常数按位串存的按宽度解读。
    /// </summary>
    private static SemanticExpression.Binary SubtractionView(SemanticExpression.Binary binary) =>
        binary is { Operator: "+f", Right: SemanticExpression.Constant { Type: TypeConstraint.Float { Width: var width } } constant }
        && FloatValue(constant.Value, width) is { } value
        && value < 0
            ? binary with { Operator = "-f", Right = constant with { Value = -value } }
            : binary;

    /// <summary>
    /// 整数加一个负字面量写成减它的绝对值：<c>artifact.OrderID + -1000000000</c> → <c>artifact.OrderID - 1000000000</c>（补码加减，值逐位相同）。
    /// 绝对值在这个宽度里写不出来（int.MinValue）、无符号、字符的不动。
    /// </summary>
    private static SemanticExpression.Binary NegativeAddend(SemanticExpression.Binary binary) =>
        binary is { Operator: "+", Right: SemanticExpression.Constant { Value: sbyte or short or int or long } constant }
        && constant.Type is TypeConstraint.Integer { Width: > 1 and var width, Signedness: not Signedness.Unsigned, IsCharacter: false }
        && SemanticConstants.TryInt64(constant, out var bits)
        && bits < 0
        && bits > (width >= 64 ? long.MinValue : -(1L << (width - 1)))
            ? binary with
            {
                Operator = "-",
                Right = constant with { Value = Convert.ChangeType(-bits, constant.Value!.GetType(), System.Globalization.CultureInfo.InvariantCulture) }
            }
            : binary;

    private static double? FloatValue(object? raw, int width) =>
        raw switch
        {
            float single => single,
            double wide => wide,
            not null when SemanticConstants.TryInt64(raw, out var bits) =>
                width == 32 ? BitConverter.Int32BitsToSingle(unchecked((int)bits)) : BitConverter.Int64BitsToDouble(bits),
            _ => null
        };

    /// <summary>
    /// 一侧是 0 / 1 的值（比较的结果、bool）、另一侧是整数常量的整数运算，值只有两种：<c>c ? f(1) : f(0)</c>。
    /// C# 里 bool 不参与算术，这种式子只能是 <c>cset</c> / <c>cinc</c> 之后再移位、加减留下的（<c>isDragGhost ? 0 : StyleKeyword.Initial</c> 编成
    /// <c>cset; lsl #2</c>），源码写的是条件式；写成 <c>(c ? 1 : 0) &lt;&lt; 2</c> 接到枚举上还得再套一层转换。
    /// 两个值按运算结果的宽度回绕着算（补码），与机器码逐位相同。结果不是 32 / 64 位整数、常量读不出的不动。
    /// </summary>
    internal static SemanticExpression? TwoValued(SemanticExpression.Binary binary)
    {
        if (binary.Operator is not ("<<" or "*" or "+" or "-" or "|" or "&" or "^")
            || binary.Type is not TypeConstraint.Integer { Width: 32 or 64, IsCharacter: false } result)
        {
            return null;
        }

        var (flag, constant, flagOnLeft) = (binary.Left, binary.Right) switch
        {
            (var left, SemanticExpression.Constant right) when IsBoolean(left.Type) && left is not SemanticExpression.Constant => (left, right, true),
            (SemanticExpression.Constant left, var right) when IsBoolean(right.Type) && right is not SemanticExpression.Constant && binary.Operator != "<<" => (right, left, false),
            _ => (null, null, false)
        };
        if (flag is null
            || constant is null
            || constant.Value is null or bool or char or float or double or string
            || !SemanticConstants.TryInt64(constant, out var other))
        {
            return null;
        }

        long? Apply(long bit)
        {
            var (left, right) = flagOnLeft ? (bit, other) : (other, bit);
            long? value = binary.Operator switch
            {
                "<<" => right is >= 0 and < 64 && right < result.Width ? left << (int)right : null,
                "*" => unchecked(left * right),
                "+" => unchecked(left + right),
                "-" => unchecked(left - right),
                "|" => left | right,
                "&" => left & right,
                "^" => left ^ right,
                _ => null
            };
            if (value is not { } wide || result.Width == 64)
            {
                return value;
            }

            return result.Signedness == Signedness.Unsigned ? (long)unchecked((uint)wide) : unchecked((int)wide);
        }

        // (1, 0) 就是这颗 0 / 1 的值本身（`flag & 1`、`flag * 1`）：没有可折的，照旧按「bool 当整数」写。
        if (Apply(1) is not { } whenTrue || Apply(0) is not { } whenFalse || (whenTrue, whenFalse) == (1, 0))
        {
            return null;
        }

        // 两个值都放得进 int 时按 int 写（`flag ? 16 : 0`，与原来 `(flag ? 1 : 0) << 4` 在 C# 里的类型相同），不带 L / UL 后缀；
        // 放不下的（`0 - flag` 的无符号结果、`flag << 40`）按运算结果的类型写。
        bool Plain(long value) => result.Width == 64 && result.Signedness == Signedness.Unsigned
            ? unchecked((ulong)value) <= int.MaxValue
            : value is >= int.MinValue and <= int.MaxValue;
        var arms = Plain(whenTrue) && Plain(whenFalse) ? new TypeConstraint.Integer(32, Signedness.Signed, result.Evidence) : result;
        SemanticExpression Literal(long value) => new SemanticExpression.Constant(
            arms.Width == 64
                ? arms.Signedness == Signedness.Unsigned ? unchecked((ulong)value) : value
                : arms.Signedness == Signedness.Unsigned ? (uint)value : (object)(int)value,
            arms,
            constant.Evidence);
        return new SemanticExpression.RuntimeIntrinsic("ssa.select", [flag, Literal(whenTrue), Literal(whenFalse)], arms, binary.Evidence);
    }

    private ExpressionSyntax EmitBinary(SemanticExpression.Binary binary)
    {
        if (TwoValued(binary) is { } chosen)
        {
            return Emit(chosen);
        }

        if (LowWordZeroExtension(binary) is { } zeroExtended)
        {
            return Emit(zeroExtended);
        }

        var emitted = EmitBinaryWritten(binary);
        var (operands, wrap) = emitted switch
        {
            BinaryExpressionSyntax direct => (direct, (Func<BinaryExpressionSyntax, ExpressionSyntax>)(item => item)),
            CastExpressionSyntax { Expression: ParenthesizedExpressionSyntax { Expression: BinaryExpressionSyntax inner } parenthesized } cast =>
                (inner, item => cast.WithExpression(parenthesized.WithExpression(item))),
            _ => (null, null!)
        };
        return operands is null ? emitted : wrap(CSharpLiteralSuffix.PlainIn(operands, other => WrittenTypeName(other, binary)));
    }

    /// <summary>
    /// Roslyn 把可空值的提升比较展开成 <c>x.GetValueOrDefault() OP c &amp; x.HasValue</c>（OP 是 == 或大小比较）与
    /// <c>x.GetValueOrDefault() != c | !x.HasValue</c>，il2cpp / clang 再把它们写成短路的 &amp;&amp; / ||、两侧先后不定
    /// （g3 AnalyticsEventTimer 的 <c>_timerStatus.GetValueOrDefault() == Started &amp;&amp; _timerStatus.HasValue</c>）：写回 <c>x OP c</c>。
    /// <c>x.HasValue &amp;&amp; x.GetValueOrDefault() != c</c> 不是提升的 !=（null 时它为假、提升的 != 为真），不收。
    /// 只在发射时收：之后没有趟再把它取反（提升的大小比较和 NaN 一样，不能换成补关系）。
    /// </summary>
    private SemanticExpression.Binary? LiftedNullableComparison(SemanticExpression.Binary binary)
    {
        // 值与标志在 IR 里可以是取值器调用，也可以是私有字段读（发射时才写成 GetValueOrDefault() / HasValue）。
        static SemanticExpression? ValueOf(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Call { Method: { Name: "GetValueOrDefault", DeclaringType: var owner }, Receiver: { } receiver, Arguments.IsDefaultOrEmpty: true }
                    when CSharpTypeRenderer.IsNullable(owner) => receiver,
                SemanticExpression.Field { IsStatic: false, Key: { Name: "value", DeclaringType: var owner }, Receiver: { } receiver }
                    when CSharpTypeRenderer.IsNullable(owner) => receiver,
                _ => null
            };

        static bool Tests(SemanticExpression flag, SemanticExpression nullable, bool negated)
        {
            if (negated)
            {
                if (flag is not SemanticExpression.Unary { Operator: "!", Operand: var operand })
                {
                    return false;
                }

                flag = operand;
            }

            return flag switch
            {
                SemanticExpression.Call { Method: { Name: "get_HasValue", DeclaringType: var owner }, Receiver: { } receiver, Arguments.IsDefaultOrEmpty: true } =>
                    CSharpTypeRenderer.IsNullable(owner) && StructuredEquality.Same(receiver, nullable),
                SemanticExpression.Field { IsStatic: false, Key: { Name: "hasValue", DeclaringType: var owner }, Receiver: { } receiver } =>
                    CSharpTypeRenderer.IsNullable(owner) && StructuredEquality.Same(receiver, nullable),
                _ => false
            };
        }

        foreach (var (test, flag) in new[] { (binary.Left, binary.Right), (binary.Right, binary.Left) })
        {
            if (test is not SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" } raw)
            {
                continue;
            }

            // 可空枚举比的是 `x.GetValueOrDefault().value__ == 0`：先剥掉 value__、把常量按枚举定型（写成成员名，可空枚举不能和非零 int 比）。
            var compare = AlignEnumComparison(raw);
            if (compare.Operator is "==" or "!=")
            {
                compare = compare with
                {
                    Left = OriginalWord(compare.Left, compare.Right),
                    Right = OriginalWord(compare.Right, compare.Left)
                };
            }

            // x.GetValueOrDefault() 在哪一边：在右边时大小关系镜像过来。
            var (nullable, other, relation) = ValueOf(compare.Left) is { } left
                ? (left, compare.Right, compare.Operator)
                : ValueOf(compare.Right) is { } right
                    ? (right, compare.Left, compare.Operator switch { "<" => ">", "<=" => ">=", ">" => "<", ">=" => "<=", var same => same })
                    : (null, null, null);
            if (nullable is null
                || other is null
                || !FlowEquivalence.IsPure(nullable)
                || !FlowEquivalence.IsPure(other)
                || SemanticExpressionWalk.All(other).Any(node => StructuredEquality.Same(node, nullable)))
            {
                continue;
            }

            var lifts = binary.Operator == "&&"
                ? relation != "!=" && Tests(flag, nullable, negated: false)
                : relation == "!=" && Tests(flag, nullable, negated: true);
            if (lifts)
            {
                return binary with { Operator = relation!, Left = nullable, Right = other };
            }
        }

        return null;

        // 从寄存器高半取 value 时，移位补上的高位又被全部截去。等宽整数判等只看原来的位，
        // 仅在两侧恢复成同一整数类型时省去符号转换，避免 C# 把 int 与 uint 一起提升到 long。
        SemanticExpression OriginalWord(SemanticExpression word, SemanticExpression peer) =>
            word is SemanticExpression.Unary
            {
                Operator: "truncate", Type: TypeConstraint.Integer { Width: 32 },
                Operand: SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "sign_extend", Type: TypeConstraint.Integer { Width: 64 },
                    Operand: SemanticExpression.Unary { Operator: "cast", Type: TypeConstraint.Integer { Width: 32 }, Operand: var value }
                }
            }
            && TypeOf(value) is TypeConstraint.Integer { Width: 32, Signedness: not Signedness.Unknown } original
            && TypeOf(peer) is TypeConstraint.Integer { Width: 32 } other
            && original.Signedness == other.Signedness ? value : word;
    }

    /// <summary>
    /// 一侧是 C# 指针（<c>T*</c>）的运算。IR 里的加减是字节位移（机器码），C# 的 <c>p + n</c> 按元素个数算（ECMA-334 §23.6.7）：
    /// 位移是元素宽的整数倍（常数、<c>i &lt;&lt; log2(size)</c>、<c>i * size</c>，按机器码的加宽方式）就写成元素个数，
    /// 否则按字节写 <c>(T*)((byte*)p + k)</c>。两枚同类指针比较大小 / 判等照写（C# 的指针比较就是地址的无符号比较）；
    /// 和 0 判等写成和 null 判等；别的运算（两指针相减是字节距离、和常数做位运算）把指针写成 <c>(long)p</c> 再算。
    /// </summary>
    private ExpressionSyntax? EmitPointerBinary(SemanticExpression.Binary binary)
    {
        var leftType = TypeOf(binary.Left);
        var rightType = TypeOf(binary.Right);
        var leftPointer = CSharpTypeRenderer.IsPointer(leftType);
        var rightPointer = CSharpTypeRenderer.IsPointer(rightType);
        if (!leftPointer && !rightPointer)
        {
            return null;
        }

        if (binary.Operator is "+" or "-"
            && leftPointer != rightPointer
            && (leftPointer || binary.Operator == "+")
            && CSharpTypeRenderer.IsPointer(binary.Type))
        {
            var (basis, offset, pointer) = leftPointer
                ? (binary.Left, binary.Right, (TypeConstraint.NativePointer)leftType)
                : (binary.Right, binary.Left, (TypeConstraint.NativePointer)rightType);
            var kind = binary.Operator == "-" ? SyntaxKind.SubtractExpression : SyntaxKind.AddExpression;
            var count = PointerElementSize(pointer.Pointee!) is { } size ? ElementCount(offset, size) : null;
            var written = count is not null
                ? SyntaxFactory.BinaryExpression(kind, Parenthesized(Emit(basis)), Parenthesized(count))
                : SyntaxFactory.BinaryExpression(
                    kind,
                    SyntaxFactory.CastExpression(SyntaxFactory.ParseTypeName("byte*"), Parenthesized(Emit(basis))),
                    Parenthesized(Emit(offset)));
            return count is not null && CSharpTypeRenderer.RenderName(pointer) == CSharpTypeRenderer.RenderName(binary.Type)
                ? written
                : SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(binary.Type), SyntaxFactory.ParenthesizedExpression(written));
        }

        if (binary.Operator is "==" or "!=" or "<" or "<=" or ">" or ">="
            && leftPointer && rightPointer
            && CSharpTypeRenderer.RenderName(leftType) == CSharpTypeRenderer.RenderName(rightType))
        {
            return SyntaxFactory.BinaryExpression(
                CSharpExpressionPrimitives.BinaryKind(binary.Operator),
                Parenthesized(Emit(binary.Left)),
                Parenthesized(Emit(binary.Right)));
        }

        if (binary.Operator is "==" or "!=" && (leftPointer ? IsZeroConstant(binary.Right) : IsZeroConstant(binary.Left)))
        {
            return SyntaxFactory.BinaryExpression(
                CSharpExpressionPrimitives.BinaryKind(binary.Operator),
                Parenthesized(Emit(leftPointer ? binary.Left : binary.Right)),
                SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression));
        }

        // 异构指针比较按无符号 64 位地址比（ulong / nuint）：ARM64 Android 11+ TBI/MTE 堆指针高位带标签（最高位为 1），
        // 用有符号 long 比较会颠倒大小序！
        SemanticExpression Address(SemanticExpression operand, bool pointer) =>
            pointer
                ? new SemanticExpression.Unary("cast", operand, new TypeConstraint.Integer(64, Signedness.Unsigned, operand.Evidence), operand.Evidence)
                : operand;
        return EmitBinaryWritten(binary with { Left = Address(binary.Left, leftPointer), Right = Address(binary.Right, rightPointer) });
    }

    /// <summary>C# 指针元素的字节宽；值类型的宽发射端不知道（按字节写）。</summary>
    private static int? PointerElementSize(TypeConstraint pointee) => pointee switch
    {
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer integer => integer.Width / 8,
        TypeConstraint.Float floating => floating.Width / 8,
        TypeConstraint.Enum enumeration => enumeration.Underlying.Width / 8,
        TypeConstraint.NativePointer => 8,
        _ => null
    };

    /// <summary>
    /// 字节位移按元素宽折成的元素个数；折不出为 null。移位 / 乘法要是 64 位的（窄值按它在机器码里的加宽方式写：有符号的 int 在 C# 里
    /// 加到指针上就是符号扩展，零扩展的写成 uint）——32 位的移位可能先溢出、再加宽，不能约掉。
    /// </summary>
    private ExpressionSyntax? ElementCount(SemanticExpression offset, int size)
    {
        if (size == 1)
        {
            return Emit(offset);
        }

        if (offset is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var bytes))
        {
            return bytes % size != 0
                ? null
                : bytes / size is >= int.MinValue and <= int.MaxValue
                    ? SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal((int)(bytes / size)))
                    : SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(bytes / size));
        }

        SemanticExpression? scaled = offset switch
        {
            SemanticExpression.Binary { Operator: "<<", Left: var shifted, Right: var amount }
                when SemanticConstants.TryInt64(amount, out var shift) && shift is > 0 and < 8 && 1L << (int)shift == size => shifted,
            SemanticExpression.Binary { Operator: "*", Left: var factor, Right: var multiplier }
                when SemanticConstants.TryInt64(multiplier, out var times) && times == size => factor,
            SemanticExpression.Binary { Operator: "*", Left: var multiplier, Right: var factor }
                when SemanticConstants.TryInt64(multiplier, out var times) && times == size => factor,
            _ => null
        };
        if (scaled is null || offset.Type is not TypeConstraint.Integer { Width: 64 } wide)
        {
            return null;
        }

        return TypeOf(scaled) switch
        {
            TypeConstraint.Integer { Width: 64 } => Emit(scaled),
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } when wide.Signedness == Signedness.Signed => Emit(scaled),
            TypeConstraint.Integer { Width: 32 } when wide.Signedness == Signedness.Unsigned =>
                SyntaxFactory.CastExpression(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.UIntKeyword)), Parenthesized(Emit(scaled))),
            _ => null
        };
    }

    /// <summary>运算里不是字面量的那一侧在 C# 里的类型名：写出了转换的就是转换到的类型，否则按语义类型（发射时类型对不上会补转换）。</summary>
    private string? WrittenTypeName(ExpressionSyntax written, SemanticExpression.Binary binary)
    {
        while (written is ParenthesizedExpressionSyntax parenthesized)
        {
            written = parenthesized.Expression;
        }

        if (written is CastExpressionSyntax cast)
        {
            return cast.Type.ToString();
        }

        var operand = binary.Left is SemanticExpression.Constant ? binary.Right : binary.Left;
        if (operand is SemanticExpression.Constant)
        {
            return null;
        }

        if (operand is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "cast" } unary
            && EmitsAsNarrowerThan64(unary))
        {
            return CSharpTypeRenderer.RenderName(TypeOf(ExtensionOperand(unary)));
        }

        return CSharpTypeRenderer.RenderName(TypeOf(operand));
    }

    private bool EmitsAsNarrowerThan64(SemanticExpression operand)
    {
        if (TypeOf(operand) is TypeConstraint.Integer { Width: < 64 })
        {
            return true;
        }

        if (operand is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "cast" } unary
            && TypeOf(unary.Operand) is TypeConstraint.Integer { Width: < 64 }
            && TypeOf(unary) is TypeConstraint.Integer { Width: 64 } targetWide)
        {
            var fromName = CSharpTypeRenderer.RenderName(TypeOf(unary.Operand));
            var toName = CSharpTypeRenderer.RenderName(targetWide);
            return fromName == toName || CSharpCoercion.IsImplicitNumeric(fromName, toName);
        }

        return false;
    }

    /// <summary>这个操作数写出来是不是 32 位以内：放得进 int 的字面量，或被隐式加宽的 32 位值。</summary>
    private bool WrittenAsWord(SemanticExpression operand) =>
        operand switch
        {
            SemanticExpression.Constant constant => SemanticConstants.TryInt64(constant, out var value) && value is >= int.MinValue and <= int.MaxValue,
            SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend", Operand: var inner } => TypeOf(inner) is TypeConstraint.Integer { Width: <= 32 },
            _ => TypeOf(operand) is TypeConstraint.Integer { Width: <= 32 }
        };

    private ExpressionSyntax EmitBinaryWritten(SemanticExpression.Binary binary)
    {
        if (binary.Operator is "&&" or "||" && LiftedNullableComparison(binary) is { } lifted)
        {
            var comparison = CSharpExpressionPrimitives.BinaryKind(lifted.Operator);
            return SyntaxFactory.BinaryExpression(
                comparison,
                EmitOperand(lifted.Left, comparison, isRight: false),
                EmitOperand(lifted.Right, comparison, isRight: true));
        }

        if (EmitPointerBinary(binary) is { } pointerBinary)
        {
            return pointerBinary;
        }

        // `neg x9, x8`（x8 里是零扩展的 uint）：C# 里 uint 取负就是 long 上的 -(long)x，一位不差；写成 0 - x 反而是 uint 上的减法，回绕之后再加宽，值不对。
        if (binary is { Operator: "-", Type: TypeConstraint.Integer { Width: 64, IsCharacter: false }, Left: SemanticExpression.Constant zeroWide, Right: SemanticExpression.Unary { Operator: "zero_extend", Operand: var extended } }
            && IsZeroConstant(zeroWide)
            && TypeOf(extended) is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned, IsCharacter: false })
        {
            return SyntaxFactory.PrefixUnaryExpression(SyntaxKind.UnaryMinusExpression, Parenthesized(Emit(extended)));
        }

        // `neg w8, w8` 降成 0 - x：整数上就是 -x（浮点的 0f - x 在 ±0 上不同，不动）；
        // 宽度不同时不可直接写成 `-x`：64 位 `0L - (long)int.MinValue` 是 `+2147483648L`，写成 `-x` 会在 32 位下回绕成 `-2147483648`；
        // 32 位 `0 - (int)longVal` 也不可写成 64 位 `-longVal`。
        if (binary is { Operator: "-", Type: TypeConstraint.Integer { Width: 32 or 64, IsCharacter: false } negResult, Left: SemanticExpression.Constant zero, Right: not SemanticExpression.Constant }
            && IsZeroConstant(zero)
            && TypeOf(binary.Right) is TypeConstraint.Integer { Width: 32 or 64, Signedness: not Signedness.Unsigned, IsCharacter: false } negRight)
        {
            if (negResult.Width == negRight.Width)
            {
                return SyntaxFactory.PrefixUnaryExpression(SyntaxKind.UnaryMinusExpression, Parenthesized(Emit(binary.Right)));
            }

            if (negResult.Width == 64 && negRight.Width == 32)
            {
                return SyntaxFactory.PrefixUnaryExpression(
                    SyntaxKind.UnaryMinusExpression,
                    SyntaxFactory.ParenthesizedExpression(
                        SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(negResult), Parenthesized(Emit(binary.Right)))));
            }
        }

        if (Commutative.Contains(binary.Operator)
            && binary.Left is SemanticExpression.Constant
            && binary.Right is not SemanticExpression.Constant)
        {
            binary = binary with { Left = binary.Right, Right = binary.Left };
        }

        binary = AlignBitwiseLiteral(binary);
        binary = SubtractionView(binary);
        if (binary.Operator is "<" or "<=" or ">" or ">=")
        {
            binary = binary with
            {
                Left = SignedOrUnsignedView(binary.Left, binary),
                Right = SignedOrUnsignedView(binary.Right, binary)
            };
        }
        else if (binary.Operator is ">>" or "/" or "%"
            && binary.Type is TypeConstraint.Integer { Signedness: Signedness.Signed, Width: 32 or 64 } signedOp)
        {
            binary = binary with
            {
                Left = SignedView(binary.Left, signedOp),
                Right = binary.Operator == ">>" ? binary.Right : SignedView(binary.Right, signedOp)
            };
        }

        binary = PeelCharacterCompare(binary);
        // 宽度掩码必须在字面量改写之前判：`c & 65535` 被收成 `c & '\uffff'`
        // 之后就认不出「整宽相与是空操作」。
        if (IsWidthMask(binary))
        {
            // 整宽相与是空操作。结果类型常是抬宽后的 i32，按它强制转换会写出
            // `(char)(int)c`。操作数自己的类型才是源码里的宽度。
            return Emit(binary.Left);
        }

        // 32 位的加减乘与位运算：结果的低 32 位只取决于操作数的低 32 位，按 64 位定型的字面量 / 常数选择按低 32 位写
        // （`progressItemActiveID + (c ? 4294967295L : -2)` 是 `+ (c ? -1 : -2)`；原样写出来是 long，接回 int 编不过）。
        if (binary.Operator is "+" or "-" or "*" or "&" or "|" or "^"
            && binary.Type is TypeConstraint.Integer { Width: 32, IsCharacter: false } word
            && !IsEnumLike(TypeOf(binary.Left))
            && !IsEnumLike(TypeOf(binary.Right)))
        {
            binary = binary with { Left = NarrowWideOperand(binary.Left, word), Right = NarrowWideOperand(binary.Right, word) };
        }

        binary = NegativeAddend(binary);

        // C# 移位的宽度由左操作数定：64 位移位（`lsl x0, x8, x9`）的字面量左操作数要写成 long，
        // 写成 `(long)(1 << n)` 是 32 位移位（移位数按 5 位取模），n ≥ 32 时值就不对了。
        if (binary.Operator is "<<" or ">>"
            && binary.Type is TypeConstraint.Integer { Width: 64, IsCharacter: false } wide
            && binary.Left is SemanticExpression.Constant { Value: not (null or bool or char or float or double or string) } shifted
            && TypeOf(shifted) is TypeConstraint.Integer { Width: < 64 }
            && SemanticConstants.TryInt64(shifted, out _))
        {
            binary = binary with { Left = shifted with { Type = wide } };
        }

        // 不是字面量的 int 左操作数同理：`lsl x21, x24, #32`（x24 装着 int）写成 `(long)(i << 32)` 是 32 位移位，32 按 5 位取模是 0，
        // 值完全不对。移位数是 32..63 的常数时结果只取决于操作数的低 32 位，先加宽成 long 再移，扩展出来的高位都被移出去，
        // 与机器的 64 位移位逐位相同（TMP_TextSelector / TextPopEffect 的移位计数器 `(long)i << 32`）。小于 32 的移位数要看寄存器高半，不在此列。
        // 加宽要写出来：int → long 是隐式转换，按一般的转换发射会被省掉，又成了 32 位移位。
        // 不是字面量的 int/uint 左操作数在 64 位移位（<< / >>）里若移位数为非常量或 >= 32，
        // 写成 32 位移位会导致移位数按 5 位取模（& 31）而静默出错；必须先把左操作数加宽成 64 位（(long)x << n / (long)x >> n）。
        if (binary.Operator is "<<" or ">>"
            && binary.Type is TypeConstraint.Integer { Width: 64, IsCharacter: false } wideShift
            && binary.Left is not SemanticExpression.Constant
            && TypeOf(binary.Left) is TypeConstraint.Integer { Width: 32, IsCharacter: false }
            && (!SemanticConstants.TryInt64(binary.Right, out var highShift) || highShift is >= 32 and < 64))
        {
            return SyntaxFactory.BinaryExpression(
                CSharpExpressionPrimitives.BinaryKind(binary.Operator),
                SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(wideShift), Parenthesized(Emit(binary.Left))),
                EmitShiftCount(binary.Right));
        }

        // 窄整数（byte / sbyte / short / ushort / char）的左操作数在 C# 里先提升成 int 再移：64 位移位在移出 int 的值域时回绕
        // （Mirror Compression.DecompressVarUInt：byte 的 `num5 << 24` 遇上 ≥ 128 的值成了负 int，加宽后高 32 位全是 1；`num6 << 32` 按 5 位取模，等于没移）。
        // 窄值的 64 位就是按它自己的有无符号加宽的那个数，先加宽成 long 再移，与机器的 64 位移位逐位相同；移完还在 int 里的（`num3 << 8`）不必加宽。
        if (binary.Operator == "<<"
            && binary.Type is TypeConstraint.Integer { Width: 64, IsCharacter: false } narrowShift
            && binary.Left is not SemanticExpression.Constant
            && TypeOf(binary.Left) is TypeConstraint.Integer { Width: 8 or 16 or 32 } narrow
            && ((narrow.Width is 8 or 16
                    && (!SemanticConstants.TryInt64(binary.Right, out var narrowAmount)
                        || narrowAmount + narrow.Width > (narrow.Signedness == Signedness.Signed ? 32 : 31)))
                || (narrow.Width == 32
                    && (!SemanticConstants.TryInt64(binary.Right, out var wordShiftAmount)
                        || wordShiftAmount >= 32))))
        {
            return SyntaxFactory.BinaryExpression(
                SyntaxKind.LeftShiftExpression,
                SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(narrowShift), Parenthesized(Emit(binary.Left))),
                EmitShiftCount(binary.Right));
        }

        // 64 位的乘法与左移 / 算术右移：两侧写出来都不超过 32 位时 C# 按 int / uint 算——乘积回绕、移位数按 5 位取模——加宽被省掉就成了
        // 32 位运算再加宽（长乘法 `smull` / `umull` 的 `(long)(a * b)`；源码 `(long)hash << 32` 写成 `hash << 32`，就是 hash 本身；静默错码）。
        // 被加宽的那一侧（移位只看左边）把加宽写出来，运算才按 64 位做；扩展方式与写出来的类型不一致时先换有无符号（零扩展 int 是 `(long)(uint)x`）。
        // 加减除余不在此列：il2cpp 生成的 C++ 里 int 运算溢出是未定义行为，clang 把 `long v = a - b` 的 int 减法提到 64 位做，与 `(long)a - b`
        // 编出来是同一段机器码；按 int 写就是源码（spine SkeletonGraphic.EnsureMeshesCount 的 `targetCount - count`），差别只在溢出时。
        // 移位不一样：IL2CPP 给 int 移位的移位数补 `& 31`，64 位的移位只能来自 64 位的源码运算。乘法沿用长乘法的写法：积是完整的 64 位，
        // 按 int 写在常见输入（尺寸相乘）上就溢出。
        if (binary.Operator is "*" or "/" or "%" or "<<" or ">>"
            && binary.Type is TypeConstraint.Integer { Width: 64, IsCharacter: false } wideOperation
            && CSharpExpressionPrimitives.BinaryKind(binary.Operator) is var wideKind and not SyntaxKind.None)
        {
            var shift = binary.Operator is "<<" or ">>";
            if (WidenedWord(binary.Left) is { } leftWord && (shift || WrittenAsWord(binary.Right)))
            {
                // 左移 32..63 位：加宽出来的高半全部移出去，怎么扩展都一样，写被加宽的值本身（`(long)hash << 32`）。
                if (binary.Operator == "<<"
                    && SemanticConstants.TryInt64(binary.Right, out var outCount) && outCount is >= 32 and < 64
                    && leftWord is SemanticExpression.Unary { Operator: "cast", Operand: var unextended }
                    && TypeOf(unextended) is TypeConstraint.Integer { Width: 32 })
                {
                    leftWord = unextended;
                }

                return SyntaxFactory.BinaryExpression(
                    wideKind,
                    SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(wideOperation), Parenthesized(Emit(leftWord))),
                    shift ? EmitShiftCount(binary.Right) : EmitOperand(binary.Right));
            }

            if (!shift && WidenedWord(binary.Right) is { } rightWord && WrittenAsWord(binary.Left))
            {
                return SyntaxFactory.BinaryExpression(
                    wideKind,
                    EmitOperand(binary.Left),
                    SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(wideOperation), Parenthesized(Emit(rightWord))));
            }
        }

        // 64 位的加减、两侧都是无符号的 32 位字（uint 的值、32 位值的零扩展 `x & 0xFFFFFFFF` / zero_extend、[0, 2³²) 的字面量）：
        // C# 两侧都是 uint 时在 32 位里算、回绕之后再加宽。无符号的 32 位运算在 C++ 里按 2³² 回绕、有定义，clang 不会把它提到 64 位做——
        // 机器上是 64 位的和（`add x11, x11, w20, uxtw`，x11 是 `ldr w11` 读出来的），源码就是 64 位的运算
        // （BigIntegerCalculator.Add 的 `long digit = (long)left[0] + right`；写成 `(long)(left[0] + right)` 进位就丢了，静默错码）。
        // 把一侧的加宽写出来，另一侧由 C# 按零扩展提升。有符号的不在此列（int 溢出是未定义行为，见上面乘法那条）。
        if (binary.Operator is "+" or "-"
            && binary.Type is TypeConstraint.Integer { Width: 64, IsCharacter: false } wideSum
            && CSharpExpressionPrimitives.BinaryKind(binary.Operator) is var sumKind and not SyntaxKind.None
            && UnsignedWord(binary.Left) is { } leftWord32
            && UnsignedWord(binary.Right) is { } rightWord32
            && (binary.Left is not SemanticExpression.Constant || binary.Right is not SemanticExpression.Constant))
        {
            return binary.Left is SemanticExpression.Constant
                ? SyntaxFactory.BinaryExpression(
                    sumKind,
                    EmitOperand(leftWord32),
                    SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(wideSum), Parenthesized(Emit(rightWord32))))
                : SyntaxFactory.BinaryExpression(
                    sumKind,
                    SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(wideSum), Parenthesized(Emit(leftWord32))),
                    EmitOperand(rightWord32));
        }

        binary = WithTypedLiteral(binary);

        if (binary.Operator == "??")
        {
            // ?? 右结合且优先级低于条件表达式 ?: 与赋值；左右操作数需按优先级加括号，避免 `a ?? b ? c : d` 错结合。
            var leftCoalesce = Emit(binary.Left);
            // C# 允许 throw 直接作为 ?? 的右操作数，不能给它单独加一层括号。
            ExpressionSyntax rightCoalesce = binary.Right is SemanticExpression.Unary { Operator: "throw" } failure
                ? SyntaxFactory.ThrowExpression(Emit(failure.Operand))
                : Emit(binary.Right);
            if (Precedence(leftCoalesce) <= Precedence(SyntaxKind.CoalesceExpression))
            {
                leftCoalesce = SyntaxFactory.ParenthesizedExpression(leftCoalesce);
            }

            if (rightCoalesce is not ThrowExpressionSyntax
                && Precedence(rightCoalesce) < Precedence(SyntaxKind.CoalesceExpression))
            {
                rightCoalesce = SyntaxFactory.ParenthesizedExpression(rightCoalesce);
            }

            return SyntaxFactory.BinaryExpression(
                SyntaxKind.CoalesceExpression,
                leftCoalesce,
                rightCoalesce);
        }

        // `(obj as T) != null` 是 IsInst 折叠的形状，源码写的是 `obj is T`。
        if (TryEmitTypeTest(binary) is { } typeTest)
        {
            return typeTest;
        }

        // Native pointer equality must not dispatch Delegate.op_Equality (invocation list equality).
        if (binary.Operator is "==" or "!="
            && binary.Left is not SemanticExpression.Constant
            && binary.Right is not SemanticExpression.Constant
            && TypeOf(binary.Left) is TypeConstraint.ManagedReference { Type: { } lhs }
            && TypeOf(binary.Right) is TypeConstraint.ManagedReference { Type: { } rhs }
            && IsDelegateReference(lhs) && IsDelegateReference(rhs))
        {
            var equality = SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                    SyntaxFactory.IdentifierName("ReferenceEquals")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(new[]
                {
                    SyntaxFactory.Argument(Emit(binary.Left)), SyntaxFactory.Argument(Emit(binary.Right))
                })));
            return binary.Operator == "==" ? equality
                : SyntaxFactory.PrefixUnaryExpression(SyntaxKind.LogicalNotExpression, equality);
        }

        bool IsDelegateReference(TypeKey type) =>
            type is { Namespace: "System", Name: "Delegate" or "MulticastDelegate" }
            || DelegateTypes.IsDelegate(type, DelegateFacts);

        // 两颗同类型的结构体比相等，类型没有这个运算符（成对读的两个字比完，源码是 Equals）。有运算符的（Vector3 等）前面已经写回运算符或按运算符发射。
        if (binary.Operator is "==" or "!="
            && TypeOf(binary.Left) is TypeConstraint.ManagedValue { Type: var leftValue }
            && TypeOf(binary.Right) is TypeConstraint.ManagedValue { Type: var rightValue }
            && TypeKey.SameDefinition(leftValue, rightValue)
            && _enums is { } knownEnums
            && !knownEnums.IsEnum(leftValue)
            && _parameterDefaults is IMethodSignatureLookup operators
            && !CSharpTypeRenderer.IsNullable(leftValue)
            && !operators.HasEqualityOperator(leftValue, rightValue))
        {
            ExpressionSyntax equals = SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, MemberReceiver(binary.Left), SyntaxFactory.IdentifierName("Equals")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(Emit(binary.Right)))));
            return binary.Operator == "=="
                ? equals
                : SyntaxFactory.PrefixUnaryExpression(SyntaxKind.LogicalNotExpression, equals);
        }

        // 两个没有约束的类型形参比指针（共享代码里内联的 ReferenceEquals）：T == T 编不过（CS0019），两边都按 object 比。
        if (binary.Operator is "==" or "!="
            && binary.Left is not SemanticExpression.Constant
            && binary.Right is not SemanticExpression.Constant
            && IsTypeParameter(TypeOf(binary.Left))
            && IsTypeParameter(TypeOf(binary.Right)))
        {
            var objectType = SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword));
            return SyntaxFactory.BinaryExpression(
                binary.Operator == "==" ? SyntaxKind.EqualsExpression : SyntaxKind.NotEqualsExpression,
                SyntaxFactory.CastExpression(objectType, Parenthesized(Emit(binary.Left))),
                SyntaxFactory.CastExpression(objectType, Parenthesized(Emit(binary.Right))));
        }

        if (TryEmitBooleanTest(binary) is { } test)
        {
            return test;
        }

        if (TryEmitBooleanInvert(binary) is { } inverted)
        {
            return inverted;
        }

        var kind = CSharpExpressionPrimitives.BinaryKind(binary.Operator);
        if (kind != SyntaxKind.None
            && binary.Operator is "==" or "!="
            && TryEmitNullComparison(binary, kind, out var nullComparison))
        {
            return nullComparison;
        }

        binary = AlignEnumComparison(binary);
        // float 运算两边都是整数（含被 `float_convert`/`cast` 包装的或裸整型操作数）：int → float 隐式转换省略后会退化为整除/整数溢出。
        // 左边留一次显式浮点转换，运算才是浮点运算。
        if (kind != SyntaxKind.None
            && binary.Operator is "+f" or "-f" or "*f" or "/f"
            && binary.Type is TypeConstraint.Float)
        {
            var leftInt = binary.Left is SemanticExpression.Unary { Operator: "float_convert" or "cast", Operand: var converted }
                && TypeOf(converted) is TypeConstraint.Integer
                ? converted
                : TypeOf(binary.Left) is TypeConstraint.Integer ? binary.Left : null;
            var rightIsInt = binary.Right is SemanticExpression.Unary { Operator: "float_convert" or "cast", Operand: var otherConverted }
                && TypeOf(otherConverted) is TypeConstraint.Integer
                || TypeOf(binary.Right) is TypeConstraint.Integer;
            if (leftInt is not null && rightIsInt)
            {
                return SyntaxFactory.BinaryExpression(
                    kind,
                    SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(binary.Type), Parenthesized(Emit(leftInt))),
                    EmitComparable(binary.Right, binary.Left, kind, isRight: true));
            }
        }

        if (kind != SyntaxKind.None && CanEmitBinaryDirectly(binary))
        {
            var left = EmitComparable(binary.Left, binary.Right, kind, isRight: false);
            var right = binary.Operator is "<<" or ">>"
                ? EmitShiftCount(binary.Right)
                : EmitComparable(binary.Right, binary.Left, kind, isRight: true);
            // 双向隐式转换的值类型二元运算（如 Unity Vector2 与 Vector3 的 +/-，C# 13+ 报 CS9342 二义性）：
            // IR 已携带确切结果类型 T，另一侧为不同值类型 U 时在发射端补最小消歧强转 `(T)operand`。
            if (binary.Type is TypeConstraint.ManagedValue { Type: var resultStruct }
                && TypeOf(binary.Left) is TypeConstraint.ManagedValue { Type: var leftStruct }
                && TypeOf(binary.Right) is TypeConstraint.ManagedValue { Type: var rightStruct }
                && !TypeKey.SameDefinition(leftStruct, rightStruct))
            {
                var targetSyntax = CSharpTypeRenderer.Render(binary.Type);
                if (TypeKey.SameDefinition(leftStruct, resultStruct))
                {
                    right = SyntaxFactory.CastExpression(targetSyntax, Parenthesized(right));
                }
                else if (TypeKey.SameDefinition(rightStruct, resultStruct))
                {
                    left = SyntaxFactory.CastExpression(targetSyntax, Parenthesized(left));
                }
            }

            var expression = SyntaxFactory.BinaryExpression(kind, left, right);
            return ProducesBoolean(binary.Operator) || ResultNeedsNoCast(binary)
                ? expression
                : SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(binary.Type),
                    SyntaxFactory.ParenthesizedExpression(expression));
        }

        if (kind != SyntaxKind.None && TryEmitCoercedBinary(binary, kind) is { } coerced)
        {
            return coerced;
        }

        // >>u 没有 C# 记号：源码是 (int)((uint)x >> n) / (long)((ulong)x >> n)。
        // 不能并进 BinaryKind，否则有符号 int >> 会变成算术移位。
        if (binary.Operator == ">>u" && TryEmitLogicalShift(binary) is { } logical)
        {
            return logical;
        }

        // udiv / 无符号余数（clang 证明被除数非负时把 `a / 86400` 编成 udiv）同样没有 C# 记号：两侧按同宽的无符号数算，
        // 再转回结果类型——`(int)((uint)num / 86400u)`，与机器层的语义一致。
        if (binary.Operator is "/u" or "%u" && TryEmitUnsignedDivision(binary) is { } quotient)
        {
            return quotient;
        }

        // IR 只在两边都已证明是 0/1 时才生成 && / ||。操作数按寄存器宽度声明成整数（cset 的结果、
        // ldrb 读出的 bool 字段）时写成 `x != 0`，语义完全相同。
        if (binary.Operator is "&&" or "||"
            && kind != SyntaxKind.None
            && AsCondition(binary.Left) is { } leftCondition
            && AsCondition(binary.Right) is { } rightCondition)
        {
            return SyntaxFactory.BinaryExpression(kind, leftCondition, rightCondition);
        }

        return EmitGenericIntrinsic(
            binary.Type,
            "Binary",
            [
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.StringLiteralExpression,
                    SyntaxFactory.Literal(binary.Operator)),
                EmitResidueArgument(binary.Left),
                EmitResidueArgument(binary.Right)
            ]);
    }

    /// <summary>
    /// 大小比较里这一处按无符号读的局部（条件码 lo / hi / ls / hs 把比较两侧的使用处定成 32 / 64 位无符号，见 ConditionCodeFolding）：
    /// 局部按统一后的声明类型写（<see cref="TypeOf"/>），声明是有符号时比较就悄悄成了有符号——字面量还会先跟着声明改定型
    /// （<see cref="WithTypedLiteral"/>）。TMP_PhoneNumberValidator 的 <c>(uint)length &gt; 2147483646u</c>（clang 把
    /// <c>i &lt; length + 1</c> 的进入条件并成一次无符号比较）曾写成 <c>length &gt; 2147483646</c>，负的 length 也进了循环。
    /// 按使用处的视图补一次转换；声明写出来就是这个视图（uint 对 uint）、能隐式转过去（byte / ushort）、或是 char（比较照旧写成字符字面量）时，
    /// 转换在发射时自然省掉。声明不是整数（并成了 float、引用的冲突局部）不动；枚举由强转那条路按无符号写。
    /// <para>
    /// 形参、字段、调用同理，而且更容易错：它们写出来的类型就是声明（签名 / metadata / 被调方的返回类型），条件码只改了这个使用处的视图。
    /// Rewired 的 <c>IsMousePointerId(int id) =&gt; id == -1 || id == -2 || id == -3</c> 编成 <c>cmn w0, #4; cset w0, hi</c>，
    /// 以前写成 <c>return id &gt; 4294967292U;</c>——int 对 uint 两边都提升成 long，恒为假（静默错码）。按声明补 <c>(uint)id</c>。
    /// 声明本身是无符号的（零扩展保值，与 C# 的隐式加宽一样）、或不是整数（枚举另走 <see cref="WrittenType"/> 那条路）的不补。
    /// </para>
    /// </summary>
    private SemanticExpression SignedOrUnsignedView(SemanticExpression operand, SemanticExpression.Binary compare)
    {
        var unsigned = UnsignedView(operand);
        if (!ReferenceEquals(unsigned, operand))
        {
            return unsigned;
        }

        // 比较本身在 IR 中是有符号比较（左右均非无符号视图，且至少一侧明确为 Signed），
        // 但局部/字段在方法内被声明成 uint/ulong：若直接写 `u < v`，C# 会按无符号比较，静默翻转负数语义！
        var leftUnsigned = compare.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: 32 or 64, IsCharacter: false };
        var rightUnsigned = compare.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: 32 or 64, IsCharacter: false };
        if (!leftUnsigned
            && !rightUnsigned
            && operand.Type is TypeConstraint.Integer { Signedness: Signedness.Signed, Width: 32 or 64, IsCharacter: false } signedView)
        {
            return SignedView(operand, signedView);
        }

        return operand;
    }

    private SemanticExpression SignedView(SemanticExpression operand, TypeConstraint.Integer signedView)
    {
        if (operand is SemanticExpression.Local local
            && TypeOf(local) is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: var w, IsCharacter: false }
            && w == signedView.Width)
        {
            return new SemanticExpression.Unary("cast", local, signedView, local.Evidence);
        }

        if (operand is not SemanticExpression.Local
            && DeclaredType(operand) is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: var dw, IsCharacter: false } declared
            && dw == signedView.Width)
        {
            return new SemanticExpression.Unary("cast", operand with { Type = declared }, signedView, operand.Evidence);
        }

        return operand;
    }

    private SemanticExpression UnsignedView(SemanticExpression operand)
    {
        if (operand.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: 32 or 64, IsCharacter: false } view)
        {
            return operand;
        }

        if (operand is SemanticExpression.Local local)
        {
            return TypeOf(local) is TypeConstraint.Integer
                ? new SemanticExpression.Unary("cast", local, view, local.Evidence)
                : operand;
        }

        return DeclaredType(operand) is TypeConstraint.Integer { Width: > 1, Signedness: not Signedness.Unsigned, IsCharacter: false } declared
            ? new SemanticExpression.Unary("cast", operand with { Type = declared }, view, operand.Evidence)
            : operand;
    }

    /// <summary>
    /// 与"整个宽度"相与是空操作：ARM64 取 <c>ushort</c>／<c>byte</c> 要靠 <c>and w8, w0, #0xffff</c>
    /// 截位，而值本来就是那个宽度的无符号数时这一步什么也没改。留着会把 <c>c == 34</c> 写成
    /// <c>(int)(c &amp; 65535) == 34</c>。有符号数不算：截位会真的改掉符号扩展过的值。
    ///
    /// <c>bool</c> 不算：<c>flag &amp; 1</c> 在比较 0/1 时由
    /// <see cref="TryEmitBooleanTest"/> 收成真值；跟别的常量比时必须留下
    /// 0/1，写成 <c>flag == 5</c> 既编不过，也会把不可靠的定型装成真话。
    /// </summary>
    private bool IsWidthMask(SemanticExpression.Binary binary) =>
        binary.Operator == "&"
        && binary.Right is SemanticExpression.Constant { Value: { } mask }
        && TypeOf(binary.Left) is TypeConstraint.Integer integer
        && integer.Signedness == Signedness.Unsigned
        && EffectiveMaskWidth(integer) is var width and > 1 and < 64
        && MaskValue(mask) == (1UL << width) - 1;

    private static int EffectiveMaskWidth(TypeConstraint.Integer integer) =>
        integer.IsCharacter ? 16 : integer.Width;

    private static ulong? MaskValue(object value) => value switch
    {
        char character => character,
        byte number => number,
        ushort number => number,
        uint number => number,
        ulong number => number,
        sbyte number => number >= 0 ? (ulong)number : null,
        short number => number >= 0 ? (ulong)number : null,
        int number => number >= 0 ? (ulong)number : null,
        long number => number >= 0 ? (ulong)number : null,
        _ => null
    };

    /// <summary>
    /// il2cpp 把 <c>char</c> 比较提升成 i32：<c>(int)c == 92</c>。操作数来自
    /// ECMA CHAR / <c>string.get_Chars</c> 时，还原成 <c>c == '\\'</c>。
    /// 普通 <c>ushort</c> 比较不动——那不是字符。
    /// </summary>
    private SemanticExpression.Binary PeelCharacterCompare(SemanticExpression.Binary binary)
    {
        if (binary.Operator is not ("==" or "!=" or "<" or "<=" or ">" or ">="))
        {
            return binary;
        }

        if (PeelCharacterWidening(binary.Left) is { } left
            && binary.Right is SemanticExpression.Constant)
        {
            return binary with { Left = left };
        }

        if (PeelCharacterWidening(binary.Right) is { } right
            && binary.Left is SemanticExpression.Constant)
        {
            return binary with { Right = right };
        }

        return binary;
    }

    private SemanticExpression? PeelCharacterWidening(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Unary unary
            && IsIntegerWidening(unary.Operator))
        {
            var inner = PeelCharacterWidening(unary.Operand) ?? unary.Operand;
            if (CSharpTypeRenderer.IsCharacter(TypeOf(inner)))
            {
                return inner;
            }
        }

        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && IsIntegerWidening(intrinsic.Name)
            && intrinsic.Arguments.Length == 1)
        {
            var inner = PeelCharacterWidening(intrinsic.Arguments[0]) ?? intrinsic.Arguments[0];
            if (CSharpTypeRenderer.IsCharacter(TypeOf(inner)))
            {
                return inner;
            }
        }

        if (expression is SemanticExpression.Binary { Operator: "&" } mask)
        {
            if (CSharpTypeRenderer.IsCharacter(TypeOf(mask.Left))
                && mask.Right is SemanticExpression.Constant { Value: { } rightBits }
                && MaskValue(rightBits) == 0xFFFF)
            {
                return mask.Left;
            }

            if (CSharpTypeRenderer.IsCharacter(TypeOf(mask.Right))
                && mask.Left is SemanticExpression.Constant { Value: { } leftBits }
                && MaskValue(leftBits) == 0xFFFF)
            {
                return mask.Right;
            }
        }

        return null;
    }

    private static bool IsIntegerWidening(string name) =>
        name is "int_convert" or "uint_convert" or "cast"
            or "zero_extend" or "sign_extend" or "truncate"
            or "op_Implicit" or "op_Explicit";

    /// <summary>
    /// C# 的位移量是 <c>int</c>。il2cpp（2020–6000）立即数从 64 位寄存器取出，
    /// 写成 <c>(int)8L</c> 只是 ABI 宽度，源码是 <c>&lt;&lt; 8</c>。
    /// 落在 int 范围的字面量按 int 发射；已经是 int 的操作数不再套转换。
    /// </summary>
    private ExpressionSyntax EmitShiftCount(SemanticExpression count)
    {
        var int32 = new TypeConstraint.Integer(32, Signedness.Signed, count.Evidence);
        if (count is SemanticExpression.Constant constant
            && CSharpLiteralTyping.Retype(constant, int32) is { } typed)
        {
            return Emit(typed);
        }

        if (CSharpTypeRenderer.RenderName(TypeOf(count)) == "int")
        {
            return EmitOperand(count);
        }

        // cset 出来的 0/1 当移位数：C# 里 bool 不能强转成 int，写成 `(c ? 1 : 0)`。
        if (IsBoolean(TypeOf(count)))
        {
            return CSharpCoercion.Apply(EmitOperand(count), TypeOf(count), int32);
        }

        return SyntaxFactory.CastExpression(
            SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)),
            EmitOperand(count, SyntaxKind.CastExpression, isRight: false));
    }

    /// <summary>
    /// 一侧是字面量时，按另一侧的类型写它。<c>i + 1L</c> 里那个 <c>L</c> 只是"立即数从 64 位
    /// 寄存器里取出来"的痕迹：写成 <c>i + 1</c> 之后结果本身就是 <c>int</c>，外面那次
    /// <c>(int)</c> 转换也一并消失。<c>ulong &amp; 1L</c> 这类还会因为两侧无隐式转换而整条
    /// 退化成 intrinsic，改写后才写得出运算符。
    ///
    /// 移位除外：C# 的位移量本来就是 <c>int</c>，跟着左侧走反而要多一次转换。
    /// </summary>
    private SemanticExpression.Binary WithTypedLiteral(SemanticExpression.Binary binary)
    {
        if (binary.Operator is "<<" or ">>" or ">>u")
        {
            return binary;
        }

        // bool 不跟着兄弟操作数走：`flag & 1` 是取那一位（结果是整数），写成 `flag & true`
        // 就变成了逻辑与，类型也跟着错。与 0/1 的比较由真值判定那条路处理。
        if (IsBoolean(TypeOf(binary.Left)) || IsBoolean(TypeOf(binary.Right)))
        {
            return binary;
        }

        // 枚举算术是底层整数运算。把 63 收成成员会把 `(e - 63) >= 3` 变成
        // `e - Sweep >= Use`，区间检查就对不上了。相等比较由 AlignEnumComparison 收成员。
        if (IsEnumLike(TypeOf(binary.Left)) || IsEnumLike(TypeOf(binary.Right)))
        {
            return binary;
        }

        var preserves64BitArithmetic = binary.Type is TypeConstraint.Integer { Width: 64, IsCharacter: false }
            && binary.Operator is "+" or "-" or "*" or "/" or "%" or "<<" or ">>" or ">>u";
        if (binary.Right is SemanticExpression.Constant right
            && binary.Left is not SemanticExpression.Constant
            && !(preserves64BitArithmetic && TypeOf(right) is TypeConstraint.Integer { Width: 64 } && TypeOf(binary.Left) is TypeConstraint.Integer { Width: < 64 })
            && CSharpLiteralTyping.Retype(right, TypeOf(binary.Left)) is { } typedRight)
        {
            return InLongContext(binary with { Right = typedRight });
        }

        if (binary.Left is SemanticExpression.Constant left
            && binary.Right is not SemanticExpression.Constant
            && !(preserves64BitArithmetic && TypeOf(left) is TypeConstraint.Integer { Width: 64 } && TypeOf(binary.Right) is TypeConstraint.Integer { Width: < 64 })
            && CSharpLiteralTyping.Retype(left, TypeOf(binary.Right)) is { } typedLeft)
        {
            return InLongContext(binary with { Left = typedLeft });
        }

        return InLongContext(binary);
    }

    /// <summary>
    /// 另一侧已经是 long 的字面量按 int 写（<c>num + 1</c>、<c>num != 1</c>）：C# 的二元数值提升照样按 long 算。
    /// 若另一侧实际发射时会退回 32 位（如被剥掉的 <c>sign_extend(p0)</c>），绝不能剥掉 <c>L</c>（否则整条退化成 32 位溢出运算）。
    /// 字面量在左侧时只用于比较——<c>1 - num</c> 的结果类型由提升决定也是 long，但 <see cref="ResultNeedsNoCast"/> 按左侧判，会多一次转换。
    /// </summary>
    private SemanticExpression.Binary InLongContext(SemanticExpression.Binary binary)
    {
        if (binary.Right is SemanticExpression.Constant right
            && binary.Left is not SemanticExpression.Constant
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Left)) == "long"
            && !EmitsAsNarrowerThan64(binary.Left)
            && CSharpLiteralTyping.InLongContext(right) is { } plainRight)
        {
            return binary with { Right = plainRight };
        }

        if (ProducesBoolean(binary.Operator)
            && binary.Left is SemanticExpression.Constant left
            && binary.Right is not SemanticExpression.Constant
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Right)) == "long"
            && !EmitsAsNarrowerThan64(binary.Right)
            && CSharpLiteralTyping.InLongContext(left) is { } plainLeft)
        {
            return binary with { Left = plainLeft };
        }

        return binary;
    }

    private bool TryEmitNullComparison(
        SemanticExpression.Binary binary,
        SyntaxKind kind,
        out ExpressionSyntax result)
    {
        if (IsReferenceStorage(TypeOf(binary.Left))
            && IsZeroConstant(binary.Right))
        {
            result = SyntaxFactory.BinaryExpression(
                kind,
                EmitOperand(binary.Left),
                SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression));
            return true;
        }

        if (IsZeroConstant(binary.Left)
            && IsReferenceStorage(TypeOf(binary.Right)))
        {
            result = SyntaxFactory.BinaryExpression(
                kind,
                SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression),
                EmitOperand(binary.Right));
            return true;
        }

        result = null!;
        return false;
    }

    private static bool IsReferenceStorage(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference
            or TypeConstraint.Unknown
            or TypeConstraint.Conflict;

    private static bool IsZeroConstant(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant constant)
        {
            return false;
        }

        return constant.Value switch
        {
            byte value => value == 0,
            sbyte value => value == 0,
            short value => value == 0,
            ushort value => value == 0,
            int value => value == 0,
            uint value => value == 0,
            long value => value == 0,
            ulong value => value == 0,
            _ => false
        };
    }

    /// <summary>
    /// 比较取反后的运算符。<c>!(a &lt; b)</c> 源码里就是 <c>a &gt;= b</c>：编译器把
    /// <c>&gt;=</c> 编成"小于则跳过"，取反那一步是它加的，不是程序写的。
    /// </summary>
    private static readonly Dictionary<string, string> Negated = new(StringComparer.Ordinal)
    {
        ["=="] = "!=",
        ["!="] = "==",
        ["<"] = ">=",
        ["<="] = ">",
        [">"] = "<=",
        [">="] = "<"
    };

    /// <summary>
    /// 取反后的等价条件；写不出来时为 <c>null</c>。浮点的大小比较不换成补运算：NaN 让 <c>!(a &gt; b)</c> 与 <c>a &lt;= b</c> 不等价
    /// （sa CrouchAimState 的 <c>fcmp; b.le</c>，无序时也跳，是 <c>!(sqrMagnitude &gt; float.Epsilon)</c>，换成 <c>&lt;=</c> 遇 NaN 就走反了），
    /// 与结构化层的 <see cref="Structuring.StructuredStatementFactory.Negate(SemanticExpression)"/> 同一条规则；<c>==</c> / <c>!=</c> 互换对 NaN 照样成立。
    /// </summary>
    private static bool IsNonInvertibleRelationType(TypeConstraint type) =>
        type is TypeConstraint.Float
        || type is TypeConstraint.ManagedValue { Type: var valueKey } && CSharpTypeRenderer.IsNullable(valueKey)
        || type is TypeConstraint.ManagedReference { Type: { } refKey } && CSharpTypeRenderer.IsNullable(refKey);

    public static SemanticExpression? Invert(SemanticExpression condition, Func<SemanticExpression, TypeConstraint>? typeOf = null) => condition switch
    {
        SemanticExpression.Unary { Operator: "!" } unary => unary.Operand,
        SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } relation
            when IsNonInvertibleRelationType(typeOf is not null ? typeOf(relation.Left) : relation.Left.Type)
                || IsNonInvertibleRelationType(typeOf is not null ? typeOf(relation.Right) : relation.Right.Type) => null,
        SemanticExpression.Binary binary when Negated.ContainsKey(binary.Operator) =>
            binary with { Operator = Negated[binary.Operator] },
        SemanticExpression.Call call when CSharpOperators.InvertEquality(call) is { } flipped =>
            flipped,
        _ => null
    };

    /// <summary>
    /// 宽度与表示的转换在 C# 里就是一次强制转换。<c>float_convert</c> 之类照 intrinsic 发出来
    /// 只是把 <c>(float)i</c> 这么一句写成了不可读的调用，而且它的操作数类型明明是已知的。
    /// </summary>
    private static readonly string[] Conversions =
        ["float_convert", "int_convert", "uint_convert", "cast", "sign_extend", "zero_extend", "truncate", "bit_cast"];

    // 显式转换 G<T> → G<S> 只有在 T = S 时才可行。逐层校验实参和重复出现的形参，
    // 避免仅凭泛型定义相同就丢掉转换，或把两个互不相容的实例当作同一实例。
    internal static bool ClosesGenericReference(TypeConstraint source, TypeConstraint target)
    {
        if (source is not TypeConstraint.ManagedReference { Type: { IsConstructed: true } open }
            || target is not TypeConstraint.ManagedReference { Type: { IsConstructed: true } closed }
            || !MentionsTypeParameter(open) || MentionsTypeParameter(closed))
        {
            return false;
        }

        var substitutions = new Dictionary<TypeKey, TypeKey>();
        return Match(open, closed) && substitutions.Count > 0;

        bool Match(TypeKey template, TypeKey concrete)
        {
            if (CSharpCoercion.IsUnboundTypeParameter(template))
            {
                return substitutions.TryAdd(template, concrete) || substitutions[template] == concrete;
            }

            if (!TypeKey.SameAssemblyOrCoreLib(template.Assembly, concrete.Assembly)
                || !TypeKey.SameDefinition(template, concrete) || template.Arguments.Length != concrete.Arguments.Length)
            {
                return false;
            }

            for (var i = 0; i < template.Arguments.Length; i++)
            {
                if (!Match(template.Arguments[i], concrete.Arguments[i]))
                {
                    return false;
                }
            }

            return true;
        }
    }

    private static bool IsTypeParameter(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } reference } && CSharpCoercion.IsUnboundTypeParameter(reference)
        || type is TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } value } && CSharpCoercion.IsUnboundTypeParameter(value);

    private ExpressionSyntax? TryEmitTypeTest(SemanticExpression.Binary binary)
    {
        if (binary.Operator is not ("==" or "!=")
            || binary.Left is not SemanticExpression.Unary { Operator: "as" } cast
            || binary.Right is not SemanticExpression.Constant { Value: null })
        {
            return null;
        }

        var test = SyntaxFactory.BinaryExpression(
            SyntaxKind.IsExpression,
            EmitOperand(cast.Operand, SyntaxKind.IsExpression, isRight: false),
            CSharpTypeRenderer.Render(cast.Type));
        return binary.Operator == "!="
            ? test
            : SyntaxFactory.PrefixUnaryExpression(
                SyntaxKind.LogicalNotExpression,
                SyntaxFactory.ParenthesizedExpression(test));
    }

    /// <summary>
    /// <see cref="Invert"/>，只是不把相等运算符换到正在发射的方法自己身上。<c>!(a == b)</c> 换成 <c>a != b</c> 的前提是两个运算符互为取反，
    /// 而 <c>operator !=</c> / <c>operator ==</c> 的体正是在定义这件事：<c>operator !=(a, b) { return !(a == b); }</c> 换完就成了自己调自己
    /// （SimpleJSON 的 JSONNode 曾写成 <c>return a != b;</c>）。那种照旧写 <c>!(…)</c>；两个运算符之外的方法照常换。
    /// </summary>
    internal SemanticExpression? InvertHere(SemanticExpression condition)
    {
        // !x.HasValue || x.GetValueOrDefault() != n 是整数提升判等的反面。
        // 在展开式上做 De Morgan，保持短路求值次序，再由同一套提升规则写回 x == n。
        if (condition is SemanticExpression.Binary { Operator: "||" } logical
            && LiftedNullableComparison(logical) is { Operator: "!=", Right.Type: TypeConstraint.Integer })
        {
            return StructuredStatementFactory.Negate(logical);
        }

        return Invert(condition, TypeOf) is { } flipped
        && !(condition is SemanticExpression.Call
            && flipped is SemanticExpression.Call { Method: { } method }
            && _declaringType is { } owner
            && string.Equals(method.Name, _ownerMethod, StringComparison.Ordinal)
            && string.Equals(method.DeclaringType.FullName, owner.FullName, StringComparison.Ordinal))
            ? flipped
            : null;
    }

    /// <summary>
    /// <paramref name="operand"/> 取反后能直接写出来的那一面（<see cref="InvertHere"/>，枚举比较对齐）；取反后的比较仍然发不出来时为 null，
    /// 调用方保持 <c>!(…)</c>，别换成同样发不出的另一面。
    /// </summary>
    private SemanticExpression? EmittableInversion(SemanticExpression operand)
    {
        if (InvertHere(operand) is not { } flipped)
        {
            return null;
        }

        var aligned = flipped is SemanticExpression.Binary inverted
            ? AlignEnumComparison(inverted)
            : flipped;
        return aligned is SemanticExpression.Binary binary
            && !CanEmitBinaryDirectly(binary)
            && TryEmitValueIntegerCompare(
                binary,
                CSharpExpressionPrimitives.BinaryKind(binary.Operator)) is null
            ? null
            : aligned;
    }

    private ExpressionSyntax EmitUnary(SemanticExpression.Unary unary)
    {
        // `cneg w0, w8, c`（w8 是 -1）：常量传进来之后就是取负的字面量，`c ? 1 : -1`，不写 `-(-1)`。
        if (unary is { Operator: "-", Operand: SemanticExpression.Constant negated, Type: TypeConstraint.Integer { Width: var width and (32 or 64), IsCharacter: false } }
            && SemanticConstants.TryInt64(negated, out var bits)
            && SemanticConstants.LowBits(bits, width, signExtend: true) is var signedBits
            && signedBits != (width == 32 ? int.MinValue : long.MinValue))
        {
            return Emit(new SemanticExpression.Constant(-signedBits, new TypeConstraint.Integer(width, Signedness.Signed, unary.Evidence), unary.Evidence));
        }

        // 值写进 object 载体（同一个栈格分路 / 先后装过不同类型的值）：装箱是显式的一步。
        if (unary.Operator == "box")
        {
            return SyntaxFactory.CastExpression(
                SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                Parenthesized(Emit(unary.Operand)));
        }

        if (unary.Operator == "as")
        {
            return SyntaxFactory.BinaryExpression(
                SyntaxKind.AsExpression,
                EmitOperand(unary.Operand, SyntaxKind.AsExpression, isRight: false),
                CSharpTypeRenderer.Render(unary.Type));
        }

        // De Morgan：`!(a && b)` 就是 `!a || !b`，求值次序与短路处都不变。两侧都能直接取反（去掉一层 `!`、翻非浮点比较）时才摊开，
        // `!` 只会变少：向量比较掩码取反再按位与出来的 `!(!(x <= 0f) && !(y <= 0f))` 写成 `x <= 0f || y <= 0f`。
        if (unary is { Operator: "!", Operand: SemanticExpression.Binary { Operator: "&&" or "||" } logical }
            && EmittableInversion(logical.Left) is { } invertedLeft
            && EmittableInversion(logical.Right) is { } invertedRight)
        {
            return Emit(logical with
            {
                Operator = logical.Operator == "&&" ? "||" : "&&",
                Left = invertedLeft,
                Right = invertedRight
            });
        }

        if (unary.Operator == "!" && EmittableInversion(unary.Operand) is { } aligned)
        {
            return Emit(aligned);
        }

        if (Conversions.Contains(unary.Operator) && TryEmitConversion(unary) is { } converted)
        {
            return converted;
        }

        // `!x` 的 x 不是 bool：逻辑非就是「等于零」。整数/枚举写 `x == 0`，引用写 `x == null`。
        if (unary.Operator == "!" && !IsBooleanValued(unary.Operand))
        {
            var operandType = TypeOf(unary.Operand);
            if (operandType is TypeConstraint.Integer { Width: > 1 } or TypeConstraint.Enum)
            {
                return SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.BinaryExpression(
                        SyntaxKind.EqualsExpression,
                        EmitOperand(unary.Operand),
                        SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0))));
            }

            if (operandType is TypeConstraint.ManagedReference)
            {
                return SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.BinaryExpression(
                        SyntaxKind.EqualsExpression,
                        EmitOperand(unary.Operand),
                        SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression)));
            }
        }

        if (unary.Operator == "~" && TryEmitBitwiseNot(unary) is { } complemented)
        {
            return complemented;
        }

        var kind = CSharpExpressionPrimitives.UnaryKind(unary.Operator);
        // `!` 的操作数在 IR 里可能还是 Unknown（调用结果没带返回类型），但按全方法统一后的类型已经是 bool
        // （声明写的就是 bool flag）：按发射侧的类型判断，不只看 IR 定型。
        var directly = CanEmitUnaryDirectly(unary)
            || unary.Operator == "!" && IsBooleanValued(unary.Operand);
        return kind != SyntaxKind.None && directly
            ? unary.Operator == "!" || NaturallyTyped(unary)
                ? SyntaxFactory.PrefixUnaryExpression(kind, EmitOperand(unary.Operand))
                : SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(unary.Type),
                    SyntaxFactory.ParenthesizedExpression(
                        SyntaxFactory.PrefixUnaryExpression(
                            kind,
                            EmitOperand(unary.Operand))))
            : EmitGenericIntrinsic(
                unary.Type,
                "Unary",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal(unary.Operator)),
                    EmitResidueArgument(unary.Operand)
                ]);
    }

    /// <summary>
    /// <c>~</c> 作用于枚举就是枚举的按位取反（C# 定义了这个运算，结果还是那个枚举）；作用于 0/1 的 bool、结果是整数时是 -1 / -2，
    /// 写成 <c>~(b ? 1 : 0)</c>（TubeGenerator 的 <c>sides + ~(revolve == 360f)</c>）。结果当 bool 用的 <c>~b</c> 说不清读的是哪一位，不写。
    /// </summary>
    private ExpressionSyntax? TryEmitBitwiseNot(SemanticExpression.Unary unary)
    {
        var operand = TypeOf(unary.Operand);
        if (operand is TypeConstraint.Enum
            || operand is TypeConstraint.ManagedValue { Type: var key } && _enums?.IsEnum(key) == true)
        {
            var inverted = SyntaxFactory.PrefixUnaryExpression(SyntaxKind.BitwiseNotExpression, EmitOperand(unary.Operand));
            return CSharpTypeRenderer.RenderName(unary.Type) == CSharpTypeRenderer.RenderName(operand)
                ? inverted
                : SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(unary.Type), SyntaxFactory.ParenthesizedExpression(inverted));
        }

        if (IsBoolean(operand) && IsBoolean(unary.Type))
        {
            // 0/1 布尔值的按位取反（ARM64 `mvn`/`bic`）截取最低位恒等于逻辑非 `!b`。
            return SyntaxFactory.PrefixUnaryExpression(SyntaxKind.LogicalNotExpression, EmitOperand(unary.Operand));
        }

        if (IsBoolean(operand) && unary.Type is TypeConstraint.Integer { Width: > 1 })
        {
            var asInteger = SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.ConditionalExpression(
                    EmitOperand(unary.Operand),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(1)),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0))));
            var inverted = SyntaxFactory.PrefixUnaryExpression(SyntaxKind.BitwiseNotExpression, asInteger);
            return CSharpTypeRenderer.RenderName(unary.Type) == "int"
                ? inverted
                : SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(unary.Type), SyntaxFactory.ParenthesizedExpression(inverted));
        }

        return null;
    }

    /// <summary>
    /// C# 里 <c>-x</c> / <c>~x</c> 的结果类型就是节点的类型时不必再转：<c>-</c> 作用于 int / long / float / double、<c>~</c> 作用于 32 / 64 位整数，
    /// 结果类型就是操作数类型（更窄的整数提升成 int、<c>-uint</c> 是 long，那些照旧转）。原来一律写 <c>(float)(-direction.x)</c>。
    /// </summary>
    private bool NaturallyTyped(SemanticExpression.Unary unary)
    {
        var operand = TypeOf(unary.Operand);
        var natural = unary.Operator switch
        {
            "-" => operand is TypeConstraint.Float or TypeConstraint.Integer { Width: 32 or 64, Signedness: not Signedness.Unsigned, IsCharacter: false } ? operand : null,
            "~" => operand is TypeConstraint.Integer { Width: 32 or 64, IsCharacter: false } ? operand : null,
            _ => null
        };
        return natural is not null && CSharpTypeRenderer.RenderName(natural) == CSharpTypeRenderer.RenderName(unary.Type);
    }

    /// <summary>
    /// 把一次数值转换写成 <c>(T)x</c>。两端都得是能写出来的数值类型：目标未定型（<c>object</c>）
    /// 时那次转换是假的。引用换成数值宽度也不是这里的事。
    /// 例外是拆箱：<c>il2cpp_object_unbox</c> 之后按宽度读，语义上就是 <c>(T)obj</c>
    /// （操作数是托管引用，目标是标量值类型）。字面量直接改写成目标类型，
    /// <c>(float)(0)</c> 本来就该是 <c>0f</c>。
    /// </summary>
    /// <summary>
    /// 运算按寄存器宽度记成 long，要的是 int，操作数也是 int（<c>w</c> 上的移位、加减）：C# 本来就按 int 算，不用先转 long 再截回来（<c>(int)(long)(width &gt;&gt; i)</c>）。
    /// 操作数更宽（<c>(int)(long)((ulong)x &gt;&gt; 32)</c>）时只去掉中间那层：截断只看低位。
    /// </summary>
    internal ExpressionSyntax? TryNarrowedBinary(SemanticExpression value, TypeConstraint target)
    {
        if (target is not TypeConstraint.Integer { Width: 8 or 16 or 32 } narrow
            || value is not SemanticExpression.Binary { Type: TypeConstraint.Integer { Width: 64 } } wide
            || TypeOf(wide.Left) is not TypeConstraint.Integer { Width: var left }
            || TypeOf(wide.Right) is not TypeConstraint.Integer { Width: var right })
        {
            return null;
        }

        if (left <= narrow.Width
            && right <= narrow.Width
            && wide.Operator is "+" or "-" or "*" or "&" or "|" or "^")
        {
            return Emit(wide with { Type = target });
        }

        return Emit(wide) is CastExpressionSyntax { Type: PredefinedTypeSyntax { Keyword.RawKind: (int)SyntaxKind.LongKeyword or (int)SyntaxKind.ULongKeyword }, Expression: var kept }
            ? SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), kept)
            : null;
    }

    private ExpressionSyntax? TryEmitConversion(SemanticExpression.Unary unary)
    {
        var target = unary.Type;
        if (unary.Operator == "bit_cast")
        {
            return TryEmitBitCast(unary);
        }

        // 外层标量强转包着未定型 bit_cast（如 `(double)bit_cast<Unknown>(long)`、`(float)bit_cast<Unknown>(int)`、`(float)bit_cast<Unknown>(float)`）：
        // 直接把外层目标标量类型推入 bit_cast，由 BitConverter / 恒等规则发射，消除 `Il2CppIntrinsics.Unary<object>("bit_cast", …)`。
        if (unary.Operator is "cast" or "float_convert" or "int_convert" or "uint_convert"
            && TryEmitBitCastForTarget(unary.Operand, target) is { } bitCastEmitted)
        {
            return bitCastEmitted;
        }

        // truncate 是按位取低几位（整数到浮点的数值转换另记 float_convert）：通用寄存器里的位落到浮点上是位型重解释，
        // 写成 `(double)bits` 就按数值转了（x0:x1 里的 double? 拆开再打包，value 那格是 x1 的 64 位）。
        if (unary.Operator == "truncate"
            && target is TypeConstraint.Float { Width: 32 or 64 } floating
            && TypeOf(unary.Operand) is TypeConstraint.Integer { Width: var sourceWidth }
            && sourceWidth >= floating.Width)
        {
            var bitsType = floating.Width == 64 ? SyntaxKind.LongKeyword : SyntaxKind.IntKeyword;
            return SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.IdentifierName("BitConverter"),
                    SyntaxFactory.IdentifierName(floating.Width == 64 ? "Int64BitsToDouble" : "Int32BitsToSingle")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(
                    SyntaxFactory.CastExpression(SyntaxFactory.PredefinedType(SyntaxFactory.Token(bitsType)), Parenthesized(Emit(unary.Operand)))))));
        }

        // `(int)(long)x`：中间那层不比目标窄，x 也不比目标窄，目标留下的低位和中间那层无关，写一次转换就够。
        // 注意目标为 bool（Width == 1）时绝不可折叠 `truncate(truncate(x, byte), bool)` → `truncate(x, bool)`：
        // `(byte)256 != 0` 为 false，而 `256 != 0` 为 true！
        if (unary.Operator is "truncate" or "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast"
            && unary.Operand is SemanticExpression.Unary { Operator: "truncate" or "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast", Operand: var inner } between
            && target is TypeConstraint.Integer { Width: > 1 and var targetWidth }
            && TypeOf(between) is TypeConstraint.Integer { Width: var betweenWidth }
            && TypeOf(inner) is TypeConstraint.Integer { Width: var innerWidth }
            && betweenWidth >= targetWidth
            && innerWidth >= targetWidth)
        {
            return Emit(unary with { Operand = inner });
        }

        if (unary.Operator == "truncate" && NarrowModular(unary.Operand, target) is { } narrowed)
        {
            return Emit(narrowed);
        }

        if (unary.Operator is "truncate" or "int_convert" or "uint_convert" or "cast"
            && TryNarrowedBinary(unary.Operand, target) is { } shortened)
        {
            return shortened;
        }

        // 操作数已经是 bool（如 `truncate<bool>(isNew)`）：恒等转换直接省略。
        if (unary.Operator is "cast" or "truncate" or "sign_extend" or "zero_extend"
            && IsBoolean(target)
            && IsBoolean(TypeOf(unary.Operand)))
        {
            return Emit(unary.Operand);
        }

        // 整数截断到 1 字节布尔（如打包结构体中的 bool 字段 `truncate<bool>(word >> 8)`）：
        // ECMA-335 / IL2CPP 中 bool 占低 8 位（`uxtb` + 非零判断），发射 `(byte)expr != 0`（已是 8 位整型则直接 `expr != 0`）。
        if (unary.Operator == "truncate"
            && IsBoolean(target)
            && TypeOf(unary.Operand) is TypeConstraint.Integer { Width: > 1 and var truncWidth })
        {
            var rawOperand = Emit(unary.Operand);
            var lowByte = truncWidth == 8
                ? rawOperand
                : SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ByteKeyword)),
                    Parenthesized(rawOperand));
            return SyntaxFactory.BinaryExpression(
                SyntaxKind.NotEqualsExpression,
                lowByte,
                SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0)));
        }

        // 操作数已经是这个类型（foreach (T x in …) 的 x、CLR 基元结构体 System.Int32 与 int 的同构强转，或宽度无关的 identity truncate/extend）：源码没有这次转换。
        if (unary.Operator is "cast" or "truncate" or "sign_extend" or "zero_extend"
            && target is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float
            && TypeOf(unary.Operand) is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float
            && CSharpTypeRenderer.RenderName(target) is { } sameName
            && (unary.Operator == "cast" || sameName != "object")
            && sameName == CSharpTypeRenderer.RenderName(TypeOf(unary.Operand)))
        {
            return Emit(unary.Operand);
        }

        // 从类型形参转到具体类型（SimpleTweener.AddTween<T> 的 `(float)getter()`，getter 返回 T）：T 到类 / 值类型没有显式转换（CS0030），
        // 源码就是 `(float)(object)getter()`——经 object 装箱再拆，对任何 T 都是同一个值。
        if (unary.Operator == "cast"
            && (IsTypeParameter(TypeOf(unary.Operand))
                || ClosesGenericReference(TypeOf(unary.Operand), target))
            && !IsTypeParameter(target)
            && CSharpTypeRenderer.RenderName(target) is { } concrete
            && concrete != "object"
            && concrete != CSharpTypeRenderer.RenderName(TypeOf(unary.Operand)))
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.Render(target),
                SyntaxFactory.CastExpression(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)), Parenthesized(Emit(unary.Operand))));
        }

        if (unary.Operator == "cast"
            && IsTypeParameter(target)
            && TypeOf(unary.Operand) is (TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum) and var sourceForTypeParam
            && CSharpTypeRenderer.RenderName(target) is { } targetParamName
            && targetParamName != "object")
        {
            var sourceName = CSharpTypeRenderer.RenderName(sourceForTypeParam);
            var operand = Emit(unary.Operand);
            // 转到类型形参上（`(T)this` / `(T)obj`）C# 只认从 object / 接口来：类或结构体值到 T 没有直接转换（CS0030），源码写的是 `(T)(object)this`。
            if (sourceName != "object")
            {
                operand = SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                    Parenthesized(operand));
            }

            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.Render(target),
                Parenthesized(operand));
        }

        if (unary.Operator == "cast"
            && TypeOf(unary.Operand) is TypeConstraint.ManagedReference sourceRef
            && CSharpTypeRenderer.RenderName(target) is { } unboxed
            && unboxed != "object")
        {
            var sourceName = CSharpTypeRenderer.RenderName(sourceRef);
            var operand = Emit(unary.Operand);
            if (sourceName == "object")
            {
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(target),
                    Parenthesized(operand));
            }

            return CSharpCoercion.Apply(operand, sourceRef, target);
        }

        if (!CSharpCoercion.IsNumericName(CSharpTypeRenderer.RenderName(target)))
        {
            var operandType = TypeOf(unary.Operand);
            if (unary.Operator == "cast" && CSharpTypeRenderer.RenderName(target) != "object")
            {
                if (operandType is TypeConstraint.ManagedValue
                    && target is TypeConstraint.ManagedValue
                    && CSharpTypeRenderer.RenderName(operandType) != CSharpTypeRenderer.RenderName(target)
                    && !IsEnumLike(operandType)
                    && !IsEnumLike(target)
                    && !IsVector3ToVector2(operandType, target)
                    && !HasExplicitOrImplicitUserConversion(operandType, target))
                {
                    return null;
                }

                return CSharpCoercion.Apply(Emit(unary.Operand), operandType, target);
            }

            // 装箱的是字面量（`array[1] = 0`）：字面量本来就是 int；
            // 但装箱整数 0 落到 object 时必须显式写成 `(object)0`，避免下游 CSharpCoercion 将裸 0 当成空指针改成 `null`！
            if (unary.Operand is SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: <= 32 } } boxedLiteral
                && CSharpTypeRenderer.RenderName(target) == "object")
            {
                var intLiteral = Emit(boxedLiteral with { Type = new TypeConstraint.Integer(32, Signedness.Signed, boxedLiteral.Evidence) });
                if (SemanticConstants.TryInt64(boxedLiteral, out var boxedBits) && boxedBits == 0)
                {
                    return SyntaxFactory.CastExpression(
                        SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                        intLiteral);
                }

                return intLiteral;
            }

            // IL2CPP 的 fcvtzs / fcvtzu 常把结果定成 object / Conflict / Unknown，操作数却是 float/double。
            // 保留 uint_convert（无符号）及 64 位整型转换语义；非数值/非枚举/非指针/非 object 操作数走 CSharpCoercion，绝不写出 `(int)(myClass)`（CS0030）。
            if (unary.Operator is "int_convert" or "uint_convert")
            {
                var wideTarget = unary.Type is TypeConstraint.Integer { Width: 64 };
                var targetInt = new TypeConstraint.Integer(
                    wideTarget ? 64 : 32,
                    unary.Operator == "uint_convert" ? Signedness.Unsigned : Signedness.Signed,
                    unary.Evidence);
                if (IsNumeric(operandType)
                    || IsBoolean(operandType)
                    || IsEnumLike(operandType)
                    || CSharpTypeRenderer.IsPointer(operandType)
                    || IsObjectDeclared(operandType))
                {
                    return SyntaxFactory.CastExpression(
                        CSharpTypeRenderer.Render(targetInt),
                        Parenthesized(Emit(unary.Operand)));
                }

                return CSharpCoercion.Apply(Emit(unary.Operand), operandType, targetInt);
            }

            if (unary.Operator == "float_convert")
            {
                if (operandType is TypeConstraint.Float)
                {
                    return Emit(unary.Operand);
                }

                if (operandType is TypeConstraint.Integer intSrc)
                {
                    // ARM64 `scvtf`/`ucvtf` 将整数转为浮点，若下游类型格汇合成 Conflict/Unknown 而未保留 Float 约束，
                    // 按源宽度（64 位按 double、≤32 位按 float）写回显式浮点强转，不再退化成 Il2CppIntrinsics.Unary<object>("float_convert", ...)。
                    var floatKind = intSrc.Width >= 64 ? SyntaxKind.DoubleKeyword : SyntaxKind.FloatKeyword;
                    return SyntaxFactory.CastExpression(
                        SyntaxFactory.PredefinedType(SyntaxFactory.Token(floatKind)),
                        Parenthesized(Emit(unary.Operand)));
                }

                if (IsEnumLike(operandType) || IsObjectDeclared(operandType))
                {
                    return SyntaxFactory.CastExpression(
                        SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.FloatKeyword)),
                        Parenthesized(Emit(unary.Operand)));
                }

                return CSharpCoercion.Apply(
                    Emit(unary.Operand),
                    operandType,
                    new TypeConstraint.Float(32, unary.Evidence));
            }

            if (unary.Operator == "cast" && CSharpTypeRenderer.RenderName(target) == "object")
            {
                return SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                    Parenthesized(Emit(unary.Operand)));
            }

            return null;
        }

        // 枚举显式转任意数值（ECMA-334 §10.3.3：任意枚举类型可显式转为任意整型或浮点型，如 `(uint)reason` / `(float)kernelSize`）。
        // Unity 的枚举在 IR 里常定成值类型（偶见引用约束），按成员表认。
        if (unary.Operator is "float_convert" or "cast"
            && (TypeOf(unary.Operand) is TypeConstraint.Enum
                || TypeOf(unary.Operand) is TypeConstraint.ManagedValue { Type: var enumKey } && _enums?.IsEnum(enumKey) == true
                || TypeOf(unary.Operand) is TypeConstraint.ManagedReference { Type: { } enumRefKey } && _enums?.IsEnum(enumRefKey) == true))
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.Render(target),
                Parenthesized(Emit(unary.Operand)));
        }

        // 转浮点的操作数是一次整数运算、结果类型并坏了（寄存器在别处装过别的东西，`scvtf s0, w8` 的 w8 = Screen.width - 180）：运算本身是整数的。
        if (unary.Operator == "float_convert"
            && unary.Operand is SemanticExpression.Binary { Type: TypeConstraint.Conflict or TypeConstraint.Unknown, Left: var arithmeticLeft } arithmetic
            && TypeOf(arithmeticLeft) is TypeConstraint.Integer arithmeticType)
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.Render(target),
                Parenthesized(Emit(arithmetic with { Type = arithmeticType })));
        }

        if (!IsNumeric(TypeOf(unary.Operand))
            && !IsBoolean(TypeOf(unary.Operand)))
        {
            var srcNumericOperand = TypeOf(unary.Operand);
            // 指针显式转整数（ECMA-334 §23.5：任意 T* 可显式转为整型）与未知类型的截断/扩展：写成 (T)x，不要退回 Unary("cast")。
            // 若源是未证明可转成数值的类或结构体，绝不能直接发 `(int)myClass` / `(int)myStruct`（CS0030）。
            if (unary.Operator is "truncate" or "sign_extend" or "zero_extend"
                || (unary.Operator is "int_convert" or "uint_convert"
                    && (IsEnumLike(srcNumericOperand)
                        || CSharpTypeRenderer.IsPointer(srcNumericOperand)
                        || IsObjectDeclared(srcNumericOperand)
                        || HasExplicitOrImplicitUserConversion(srcNumericOperand, target)))
                || (unary.Operator == "cast"
                    && (CSharpTypeRenderer.IsPointer(srcNumericOperand)
                        || IsObjectDeclared(srcNumericOperand)
                        || HasExplicitOrImplicitUserConversion(srcNumericOperand, target))))
            {
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(target),
                    Parenthesized(Emit(unary.Operand)));
            }

            return CSharpCoercion.Apply(Emit(unary.Operand), srcNumericOperand, target);
        }

        if (unary.Operand is SemanticExpression.Constant constant)
        {
            if (CSharpTypeRenderer.RenderName(target) == "float"
                && constant.Value is not float and not double
                && constant.Value is not null
                && ConstantPoolFolding.TryIntegerBitsForEmit(constant.Value) is { } bits
                && ConstantPoolFolding.TryNiceFloat(bits) is { } nice)
            {
                return Emit(
                    new SemanticExpression.Constant(
                        nice,
                        target is TypeConstraint.Float ? target : new TypeConstraint.Float(32, constant.Evidence),
                        constant.Evidence));
            }

            if (CSharpLiteralTyping.Retype(constant, target) is { } typed)
            {
                return Emit(typed);
            }

            // 整数之间的一般转换同样只是截位：`(int)4294967295L` 写出来编不过（CS0221），值是 -1。
            if (unary.Operator == "cast" && LowBitsLiteral(constant, target) is { } low)
            {
                return Emit(low);
            }

            // truncate(4294967294) 的低 32 位是 -2；常量上的 int_convert / uint_convert 同样按目标位宽与符号精确求值。
            if (unary.Operator is "truncate" or "sign_extend" or "zero_extend" or "int_convert" or "uint_convert"
                && target is TypeConstraint.Integer integer)
            {
                var signed = unary.Operator switch
                {
                    "zero_extend" or "uint_convert" => false,
                    "sign_extend" or "int_convert" => true,
                    _ => integer.Signedness != Signedness.Unsigned
                };
                if (SemanticConstants.TryInt64(constant, out var raw))
                {
                    return Emit(
                        new SemanticExpression.Constant(
                            SemanticConstants.LowBits(raw, integer.Width, signed),
                            integer,
                            constant.Evidence));
                }

                double? floatConst = constant.Value switch
                {
                    float f when float.IsFinite(f) => f,
                    double d when double.IsFinite(d) => d,
                    _ => null
                };
                if (floatConst is { } finite)
                {
                    var convertedBits = signed
                        ? finite >= long.MaxValue ? long.MaxValue : finite <= long.MinValue ? long.MinValue : (long)finite
                        : finite <= 0d ? 0L : finite >= ulong.MaxValue ? unchecked((long)ulong.MaxValue) : unchecked((long)(ulong)finite);
                    return Emit(
                        new SemanticExpression.Constant(
                            SemanticConstants.LowBits(convertedBits, integer.Width, signed),
                            integer,
                            constant.Evidence));
                }
            }

            return null;
        }

        var fromName = CSharpTypeRenderer.RenderName(TypeOf(unary.Operand));
        var toName = CSharpTypeRenderer.RenderName(target);
        // 隐式数值转换交给上下文去做，只在同一类数值之间放宽时省掉（int→long、float→double）。整数到浮点要写出来：上下文是 object（装箱）
        // 或有按参数类型分的重载时它不会发生——iTween.CleanArgs 的 `args[key] = (float)(int)value` 写成 `(int)value`，装进去的成了 int。
        if (fromName == toName
            || CSharpCoercion.IsImplicitNumeric(fromName, toName)
                && (IsFloatingName(fromName) == IsFloatingName(toName) || ReferenceEquals(unary, _promotedConversion)))
        {
            return Emit(ExtensionOperand(unary));
        }

        // 整数到浮点照写转换（Apply 对隐式数值转换同样直接返回原表达式）：只有运算对面已经是浮点时（EmitComparable 登记的那一个），
        // C# 的数值提升替它转，才省掉。
        return CSharpCoercion.IsImplicitNumeric(fromName, toName)
            ? SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), Parenthesized(Emit(unary.Operand)))
            : CSharpCoercion.Apply(Emit(unary.Operand), TypeOf(unary.Operand), target);
    }

    private bool HasExplicitOrImplicitUserConversion(TypeConstraint source, TypeConstraint target)
    {
        if (CSharpCoercion.HasUserConversion?.Invoke(source, target) is UserConversionKind.Implicit or UserConversionKind.Explicit)
        {
            return true;
        }

        if (_parameterDefaults is ParameterDefaultLookup lookup
            && lookup.GetUserConversion(source, target) is UserConversionKind.Implicit or UserConversionKind.Explicit)
        {
            return true;
        }

        if (_parameterDefaults is IMethodSignatureLookup sigs
            && (sigs.HasImplicitConversion(source, target) || sigs.HasExplicitConversion(source, target)))
        {
            return true;
        }

        return source is TypeConstraint.ManagedValue sv
            && CSharpCoercion.HasUserNumericConversion?.Invoke(sv.Type) == true
            && IsNumeric(target);
    }

    private static bool IsVector3ToVector2(TypeConstraint source, TypeConstraint target) =>
        source is TypeConstraint.ManagedValue { Type: { Namespace: "UnityEngine", Name: "Vector3" } }
        && target is TypeConstraint.ManagedValue { Type: { Namespace: "UnityEngine", Name: "Vector2" } };

    private static bool IsFloatingName(string name) => name is "float" or "double" or "decimal";

    /// <summary>
    /// 加宽（<c>sign_extend</c> / <c>zero_extend</c>）交给 C# 的隐式转换时，C# 按被加宽的值写出来的类型决定怎么扩展：有符号的（sbyte / short / int）
    /// 符号扩展，无符号的（byte / ushort / uint / char）零扩展（ECMA-334 §10.2.3）。机器层的扩展方式与它不一致时（<c>uxtw</c> 一个 int、
    /// <c>sxtw</c> 一个 uint），先按同宽的另一种有无符号读（<c>(uint)x</c>），C# 的加宽才与机器一致；以前直接省掉，负的 int 零扩展写成了符号扩展（静默错码）。
    /// 别的转换、对得上的扩展原样返回操作数。
    /// </summary>
    internal SemanticExpression ExtensionOperand(SemanticExpression.Unary unary)
    {
        if (unary.Operator is not ("sign_extend" or "zero_extend")
            || TypeOf(unary.Operand) is not TypeConstraint.Integer { Width: 8 or 16 or 32 } narrow
            || IsEnumLike(TypeOf(unary.Operand)))
        {
            return unary.Operand;
        }

        var signed = unary.Operator == "sign_extend";
        var written = CSharpTypeRenderer.RenderName(narrow);
        if (signed ? written is "sbyte" or "short" or "int" : written is "byte" or "ushort" or "uint" or "char")
        {
            return unary.Operand;
        }

        return new SemanticExpression.Unary(
            "cast",
            unary.Operand,
            new TypeConstraint.Integer(narrow.Width, signed ? Signedness.Signed : Signedness.Unsigned, unary.Evidence),
            unary.Evidence);
    }

    /// <summary>
    /// 按无符号 32 位读的字：uint 的值（不是枚举、不是字符）原样；32 位值的零扩展（<c>zero_extend</c>、64 位的 <c>x &amp; 0xFFFFFFFF</c>）交按零扩展读的那颗值；
    /// [0, 2³²) 的整数字面量原样。别的返回 null。
    /// </summary>
    private SemanticExpression? UnsignedWord(SemanticExpression operand)
    {
        if (operand is SemanticExpression.Constant constant)
        {
            return constant.Value is not (null or bool or char or float or double or string)
                && SemanticConstants.TryInt64(constant, out var value)
                && value is >= 0 and <= uint.MaxValue
                    ? operand
                    : null;
        }

        if (operand is SemanticExpression.Unary { Operator: "zero_extend", Operand: var inner } extension
            && TypeOf(inner) is TypeConstraint.Integer { Width: 32, IsCharacter: false }
            && !IsEnumLike(TypeOf(inner)))
        {
            return ExtensionOperand(extension);
        }

        if (LowWordZeroExtension(operand) is { } masked)
        {
            return ExtensionOperand(masked);
        }

        return operand is not SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" }
            && TypeOf(operand) is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned, IsCharacter: false }
            && !IsEnumLike(TypeOf(operand))
                ? operand
                : null;
    }

    /// <summary>
    /// 被加宽的 32 位以内的值：<c>sign_extend</c> / <c>zero_extend</c> 的操作数按扩展方式读（<see cref="ExtensionOperand"/>），
    /// 64 位的 <c>x &amp; 0xFFFFFFFF</c> 同理（<see cref="LowWordZeroExtension"/>）。把它显式加宽就是这颗 64 位值。别的返回 null。
    /// </summary>
    private SemanticExpression? WidenedWord(SemanticExpression operand) =>
        operand switch
        {
            SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend", Operand: var inner } extension
                when TypeOf(inner) is TypeConstraint.Integer { Width: 8 or 16 or 32 } && !IsEnumLike(TypeOf(inner)) => ExtensionOperand(extension),
            SemanticExpression.Unary { Operator: "cast", Type: TypeConstraint.Integer { Width: 64 }, Operand: var castInner }
                when TypeOf(castInner) is TypeConstraint.Integer { Width: 8 or 16 or 32 } && !IsEnumLike(TypeOf(castInner)) => castInner,
            _ => LowWordZeroExtension(operand) is { } extended ? ExtensionOperand(extended) : null
        };

    /// <summary>
    /// 64 位的 <c>x &amp; 0xFFFFFFFF</c> 是 x 的低 32 位零扩展（<c>mov w, w</c> / <c>uxtw</c>），对任何 x 都成立，不看值：写成零扩展，
    /// 发射成 <c>(uint)x</c>（以前写成 <c>x &amp; 4294967295L</c>）。x 外面已有的 32 → 64 位加宽截回 32 位就是 x 本身；64 位的 x 先截成 uint。
    /// 更窄的 x（byte / short）加宽到 64 位再掩，高位里有它自己的扩展位，不是这一种，不收。证得出非负的长度 / 个数在语义层已收成本身。
    /// </summary>
    private SemanticExpression.Unary? LowWordZeroExtension(SemanticExpression operand)
    {
        if (operand is not SemanticExpression.Binary { Operator: "&", Type: TypeConstraint.Integer { Width: 64, IsCharacter: false } wide } binary)
        {
            return null;
        }

        var (mask, value) = binary.Right is SemanticExpression.Constant ? (binary.Right, binary.Left) : (binary.Left, binary.Right);
        if (mask is not SemanticExpression.Constant { Value: not (null or bool or char or float or double or string) } constant
            || value is SemanticExpression.Constant
            || !SemanticConstants.TryInt64(constant, out var bits)
            || bits != 0xFFFFFFFFL)
        {
            return null;
        }

        var word = value is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend", Operand: var extended }
            && TypeOf(extended) is TypeConstraint.Integer { Width: 32 }
                ? extended
                : value;
        if (TypeOf(word) is not TypeConstraint.Integer { IsCharacter: false } wordType || IsEnumLike(TypeOf(word)))
        {
            return null;
        }

        return wordType.Width switch
        {
            32 => new SemanticExpression.Unary("zero_extend", word, wide, binary.Evidence),
            64 => new SemanticExpression.Unary(
                "zero_extend",
                new SemanticExpression.Unary("truncate", word, new TypeConstraint.Integer(32, Signedness.Unsigned, binary.Evidence), binary.Evidence),
                wide,
                binary.Evidence),
            _ => null
        };
    }

    /// <summary>正在作为二元运算的一侧发射、对面已经是浮点的那一个整数→浮点转换：数值提升会替它转，可以不写。</summary>
    private SemanticExpression.Unary? _promotedConversion;

    /// <summary>C# 里"同型相运算得同型"的那些类型；窄整数会先提升成 <c>int</c>。</summary>
    private static readonly string[] SelfPromoting =
        ["int", "uint", "long", "ulong", "nint", "float", "double"];

    /// <summary>
    /// 结果转换是不是多余的。机器层的运算结果有确定宽度，与 C# 的隐式提升未必一致，所以
    /// 默认都补一次显式转换；但当 C# 表达式本身的静态类型正是这个宽度时，那次转换只是噪声
    /// ——<c>(long)(i - 4L)</c> 里的 <c>(long)</c> 谁都不需要，源码里也没有。
    /// </summary>
    /// <summary>
    /// 接到 32 位整数目标（int / uint）上的加减乘与位运算：结果的低 32 位只取决于两边的低 32 位（模 2^32 的环运算），
    /// 所以整条直接按目标类型算，只截一次。`sub w0, w8, #1` 的结果因为汇合处的 φ 被定成 64 位，接回 int 局部就写成了
    /// `(int)(long)(array.Length - 1)`，其实是 `array.Length - 1`；一侧真是 long 时也只剩一次 `(int)(…)`。
    /// 嵌套的同类运算一并收（字面量按另一侧写，由二元运算的发射负责）。右移、除法、取余、比较的低位依赖高位，不在此列。
    /// 收不了（或本来就是这个类型）时返回 <see langword="null"/>。
    /// </summary>
    internal SemanticExpression? NarrowModular(SemanticExpression value, TypeConstraint target)
    {
        // 更窄的目标（byte / short）：低 8 / 16 位同样只取决于操作数的低位，但 C# 没有更窄的算术——运算按 int 收，外面留一次转换
        // （g3 LanguageData.SetEnabled：`(byte)((Flags & -2) | (bEnabled ? 0 : 1))`，不是 `(byte)((Flags & -2L) | …)`）。
        // 收完还有 64 位的操作数时不收：那样只是多一层 (int)。
        if (target is TypeConstraint.Integer { Width: 8 or 16 } small
            && NarrowModular(value, new TypeConstraint.Integer(32, Signedness.Signed, small.Evidence)) is { } inInt
            && NarrowsWholly(inInt))
        {
            return new SemanticExpression.Unary("cast", inInt, target, value.Evidence);
        }

        // 截断对选择可分配：(int)(c ? a : b) 就是 c ? (int)a : (int)b（csel 出来的选择按 64 位定型，`(int)((i < 0) ? 0L : num)`）。
        // 两臂收窄后都写成目标类型才收，否则 C# 的条件表达式还是 long，去掉外层转换就编不过。
        if (target is TypeConstraint.Integer { Width: 32 }
            && value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select
            && select.Type is TypeConstraint.Integer { Width: 64 })
        {
            var left = NarrowOperand(whenTrue, target);
            var right = NarrowOperand(whenFalse, target);
            return CSharpTypeRenderer.RenderName(TypeOf(left)) == CSharpTypeRenderer.RenderName(target)
                && CSharpTypeRenderer.RenderName(TypeOf(right)) == CSharpTypeRenderer.RenderName(target)
                    ? select with { Arguments = [condition, left, right], Type = target }
                    : null;
        }

        if (target is not TypeConstraint.Integer { Width: 32 }
            || value is not SemanticExpression.Binary { Operator: "+" or "-" or "*" or "&" or "|" or "^" } binary
            || CSharpTypeRenderer.RenderName(binary.Type) == CSharpTypeRenderer.RenderName(target))
        {
            return null;
        }

        // `x & 0xFFFFFFFF`（uxtw 的零扩展）的低 32 位就是 x 本身：收成 x，不要写成 `x & (int)4294967295L`（CS0221）。
        if (binary.Operator == "&" && (IsLow32Mask(binary.Left) || IsLow32Mask(binary.Right)))
        {
            var kept = NarrowOperand(IsLow32Mask(binary.Right) ? binary.Left : binary.Right, target);
            return CSharpTypeRenderer.RenderName(kept.Type) == CSharpTypeRenderer.RenderName(target)
                ? kept
                : new SemanticExpression.Unary("truncate", kept, target, binary.Evidence);
        }

        return binary with
        {
            Left = NarrowOperand(binary.Left, target),
            Right = NarrowOperand(binary.Right, target),
            Type = target
        };
    }

    /// <summary>
    /// 收窄运算里的操作数：同类运算一并收；整数字面量只留低 32 位（模 2^32 下值不变），按目标类型写；
    /// 32 位值外面的符号 / 零扩展截回 32 位就是它本身，剥掉。
    /// </summary>
    private SemanticExpression NarrowOperand(SemanticExpression operand, TypeConstraint target) =>
        operand is SemanticExpression.Constant { Value: not (null or bool or char or float or double or string) } constant
        && SemanticConstants.TryInt64(constant, out var bits)
            ? constant with
            {
                Value = target is TypeConstraint.Integer { Signedness: Signedness.Unsigned } ? unchecked((uint)bits) : (object)unchecked((int)bits),
                Type = target
            }
            : operand is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend", Operand: { } extended }
                && TypeOf(extended) is TypeConstraint.Integer { Width: 32, IsCharacter: false }
                    ? extended
                    : NarrowModular(operand, target) ?? operand;
}
