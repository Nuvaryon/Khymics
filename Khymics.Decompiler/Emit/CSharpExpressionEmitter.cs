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

internal sealed class CSharpExpressionEmitter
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

    /// <summary>委托类型的元数据事实（导出时发射在流水线之外，线程上下文不在；用发射器自己的签名表）。</summary>
    private IDelegateTypeLookup? DelegateFacts => _parameterDefaults as IDelegateTypeLookup;
    internal HashSet<int> DeclaredLocals { get; }

    /// <summary>正在发的 lambda / 局部函数体的层数（语句发射器发带结构化体的体时加减）。</summary>
    internal int LambdaDepth { get; set; }

    /// <summary>
    /// 这次写是不是这个局部的声明点（是就记下）。lambda / 局部函数体里不声明外层方法的局部（第 0 段的捕获）：
    /// 那个变量属于外层，在体里声明就成了体里的另一个变量，外层永远读不到这次写；外层的声明由作用域整理放在体之前。
    /// </summary>
    internal bool Declares(SemanticExpression.Local local) =>
        !(LambdaDepth > 0 && local.Id < SemanticLocalRenumbering.NestedBase) && DeclaredLocals.Add(local.Id);

    /// <summary>
    /// 带结构化体的 lambda 要由语句发射器发体（if / 循环 / 局部声明都在那边）。表达式发射器不持有语句发射器，
    /// 由后者在自己构造好之后挂上来；第二个参数是 lambda 的返回类型，体里的 <c>return</c> 按它收敛。
    /// </summary>
    internal Func<StructuredStatement.Block, TypeConstraint?, BlockSyntax>? LambdaBlockEmitter { get; set; }

    public CSharpExpressionEmitter(
        CSharpSymbolNames names,
        IReadOnlyDictionary<int, TypeConstraint>? localTypes = null,
        TypeKey? declaringType = null,
        string? ownerMethod = null,
        IEnumMemberNamer? enums = null,
        IParameterDefaultLookup? parameterDefaults = null)
    {
        _names = names;
        _localTypes = localTypes
            ?? System.Collections.Immutable.ImmutableDictionary<int, TypeConstraint>.Empty;
        _declaringType = declaringType;
        _ownerProperty = CSharpNames.AccessorProperty(ownerMethod);
        _ownerMethod = ownerMethod;
        _enums = enums;
        _parameterDefaults = parameterDefaults;
        DeclaredLocals = [];
    }

    /// <summary>
    /// 局部的定型分散在各个使用点上，赋值点持有的往往还是最初的 <c>Unknown</c>。判断能不能
    /// 直接写成成员调用要看全方法统一后的类型，否则会对着已经声明成具体类型的局部再补一次
    /// 多余的转换。
    /// </summary>
    private TypeConstraint TypeOf(SemanticExpression expression)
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

        if (expression is SemanticExpression.Binary { Operator: "&" } masked
            && !ReferenceEquals(MaskedAtOperandWidth(masked), masked))
        {
            return MaskedAtOperandWidth(masked).Type;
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

        if (typeOf(whenTrue) is (TypeConstraint.ManagedValue or TypeConstraint.ManagedReference) and var arm
            && CSharpTypeRenderer.RenderName(typeOf(whenFalse)) == CSharpTypeRenderer.RenderName(arm))
        {
            return arm;
        }

        // ECMA-334 §12.18 / §12.14：两臂存在隐式引用继承关系（如 TraceJsonReader ?? JsonReader）时，条件/空合并表达式的静态类型就是基类。
        if (typeOf(whenTrue) is TypeConstraint.ManagedReference { Type: { } trueRef } trueConstraint
            && typeOf(whenFalse) is TypeConstraint.ManagedReference { Type: { } falseRef } falseConstraint
            && CSharpCoercion.TypeHierarchy is { } hierarchy)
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

        // 选择自己没定型（寄存器宽度说不清：一臂是 64 位立即数、一臂是 int 局部）时按 C# 条件表达式的规则定：
        // 字面量臂在另一臂的类型里放得下，整条就是另一臂的类型（g3 ObjectBreak：`(num5 == 4 && flag) ? 8 : num5` 是 int，
        // 不是 `(int)(… ? 8L : num5)`）；两臂同型就是那个类型。
        if (select.Type is not (TypeConstraint.Unknown or TypeConstraint.Conflict))
        {
            return null;
        }

        var (literal, other) = whenTrue is SemanticExpression.Constant left && whenFalse is not SemanticExpression.Constant
            ? (left, whenFalse)
            : whenFalse is SemanticExpression.Constant right && whenTrue is not SemanticExpression.Constant
                ? (right, whenTrue)
                : ((SemanticExpression.Constant?)null, (SemanticExpression?)null);
        var typed = typeOf(other ?? whenTrue);
        if (typed is not (TypeConstraint.Integer { Width: > 1 } or TypeConstraint.Float or TypeConstraint.Enum))
        {
            return null;
        }

        return literal is null
            ? CSharpTypeRenderer.RenderName(typeOf(whenFalse)) == CSharpTypeRenderer.RenderName(typed) ? typed : null
            : CSharpTypeRenderer.RenderName(literal.Type) == CSharpTypeRenderer.RenderName(typed) || CSharpLiteralTyping.Retype(literal, typed) is not null
                ? typed
                : null;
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
    private ExpressionSyntax? LiftedNullableComparison(SemanticExpression.Binary binary)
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
                return SyntaxFactory.BinaryExpression(
                    CSharpExpressionPrimitives.BinaryKind(relation!),
                    EmitOperand(nullable, CSharpExpressionPrimitives.BinaryKind(relation!), isRight: false),
                    EmitOperand(other, CSharpExpressionPrimitives.BinaryKind(relation!), isRight: true));
            }
        }

        return null;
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
        return operand is SemanticExpression.Constant ? null : CSharpTypeRenderer.RenderName(TypeOf(operand));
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
            return lifted;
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

        binary = MaskedAtOperandWidth(binary);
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
            && TypeOf(binary.Left) is TypeConstraint.Integer { Width: 8 or 16 } narrow
            && (!SemanticConstants.TryInt64(binary.Right, out var narrowAmount)
                || narrowAmount + narrow.Width > (narrow.Signedness == Signedness.Signed ? 32 : 31)))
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
            var rightCoalesce = Emit(binary.Right);
            if (Precedence(leftCoalesce) <= Precedence(SyntaxKind.CoalesceExpression))
            {
                leftCoalesce = SyntaxFactory.ParenthesizedExpression(leftCoalesce);
            }

            if (Precedence(rightCoalesce) < Precedence(SyntaxKind.CoalesceExpression))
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

        // 两颗同类型的结构体比相等，类型没有这个运算符（成对读的两个字比完，源码是 Equals）。有运算符的（Vector3 等）前面已经写回运算符或按运算符发射。
        if (binary.Operator is "==" or "!="
            && TypeOf(binary.Left) is TypeConstraint.ManagedValue { Type: var leftValue }
            && TypeOf(binary.Right) is TypeConstraint.ManagedValue { Type: var rightValue }
            && TypeKey.SameDefinition(leftValue, rightValue)
            && _enums is { } knownEnums
            && !knownEnums.IsEnum(leftValue)
            && _parameterDefaults is IMethodSignatureLookup operators
            && !CSharpTypeRenderer.IsNullable(leftValue)
            && !operators.TryGetReturnType(new MethodKey(leftValue, "op_Equality"), 2, out _))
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

        binary = AlignEnumBitwise(AlignEnumComparison(binary));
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
                Emit(binary.Left),
                Emit(binary.Right)
            ]);
    }

    /// <summary>
    /// 与一个非负常量相与，结果落在常量的范围内、高位全 0：按寄存器宽度定成 64 位只是立即数的写法（<c>tbz w8, #0</c> 的 <c>x &amp; 1</c>），
    /// 结果按另一侧的宽度写，<c>(ulong)(num &amp; 1) == 0UL</c> 就是 <c>(num &amp; 1) == 0</c>。常量要在另一侧的类型里放得下，那一侧才不用转换。
    /// </summary>
    private SemanticExpression.Binary MaskedAtOperandWidth(SemanticExpression.Binary binary) =>
        binary.Operator == "&"
        && binary.Type is TypeConstraint.Integer { Width: 64 }
        && binary.Right is SemanticExpression.Constant { Value: not (null or bool or char or float or double or string) } mask
        && SemanticConstants.TryInt64(mask, out var bits)
        && TypeOf(binary.Left) is TypeConstraint.Integer { Width: 32, IsCharacter: false } operand
        && !IsEnumLike(binary.Left.Type)
        && (bits >= 0 && bits <= (operand.Signedness == Signedness.Unsigned ? uint.MaxValue : int.MaxValue))
            ? binary with { Type = operand }
            : binary;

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

        if (binary.Right is SemanticExpression.Constant right
            && binary.Left is not SemanticExpression.Constant
            && CSharpLiteralTyping.Retype(right, TypeOf(binary.Left)) is { } typedRight)
        {
            return InLongContext(binary with { Right = typedRight });
        }

        if (binary.Left is SemanticExpression.Constant left
            && binary.Right is not SemanticExpression.Constant
            && CSharpLiteralTyping.Retype(left, TypeOf(binary.Right)) is { } typedLeft)
        {
            return InLongContext(binary with { Left = typedLeft });
        }

        return InLongContext(binary);
    }

    /// <summary>
    /// 另一侧已经是 long 的字面量按 int 写（<c>num + 1</c>、<c>num != 1</c>）：C# 的二元数值提升照样按 long 算。
    /// 字面量在左侧时只用于比较——<c>1 - num</c> 的结果类型由提升决定也是 long，但 <see cref="ResultNeedsNoCast"/> 按左侧判，会多一次转换。
    /// </summary>
    private SemanticExpression.Binary InLongContext(SemanticExpression.Binary binary)
    {
        if (binary.Right is SemanticExpression.Constant right
            && binary.Left is not SemanticExpression.Constant
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Left)) == "long"
            && CSharpLiteralTyping.InLongContext(right) is { } plainRight)
        {
            return binary with { Right = plainRight };
        }

        if (ProducesBoolean(binary.Operator)
            && binary.Left is SemanticExpression.Constant left
            && binary.Right is not SemanticExpression.Constant
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Right)) == "long"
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
    internal SemanticExpression? InvertHere(SemanticExpression condition) =>
        Invert(condition, TypeOf) is { } flipped
        && !(condition is SemanticExpression.Call
            && flipped is SemanticExpression.Call { Method: { } method }
            && _declaringType is { } owner
            && string.Equals(method.Name, _ownerMethod, StringComparison.Ordinal)
            && string.Equals(method.DeclaringType.FullName, owner.FullName, StringComparison.Ordinal))
            ? flipped
            : null;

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
                    Emit(unary.Operand)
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

        // 操作数已经是这个类型（foreach (T x in …) 的 x，或宽度无关的 identity truncate/extend）：源码没有这次转换。
        if (unary.Operator is "cast" or "truncate" or "sign_extend" or "zero_extend"
            && target is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
            && TypeOf(unary.Operand) is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
            && CSharpTypeRenderer.RenderName(target) is { } sameName
            && (unary.Operator == "cast" || sameName != "object")
            && sameName == CSharpTypeRenderer.RenderName(TypeOf(unary.Operand)))
        {
            return Emit(unary.Operand);
        }

        // 从类型形参转到具体类型（SimpleTweener.AddTween<T> 的 `(float)getter()`，getter 返回 T）：T 到类 / 值类型没有显式转换（CS0030），
        // 源码就是 `(float)(object)getter()`——经 object 装箱再拆，对任何 T 都是同一个值。
        if (unary.Operator == "cast"
            && IsTypeParameter(TypeOf(unary.Operand))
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
            && TypeOf(unary.Operand) is TypeConstraint.ManagedReference
            && CSharpTypeRenderer.RenderName(target) is { } unboxed
            && unboxed != "object")
        {
            // 转到类型形参上（`(T)this`）C# 只认从 object / 接口来：类到 T 没有转换（CS0030），源码写的是 `(T)(object)this` 或 `this as T`。
            var operand = Emit(unary.Operand);
            if (target is TypeConstraint.ManagedReference { Type: { } parameter }
                && SharedGenericUseFolding.IsTypeParameter(parameter)
                && CSharpTypeRenderer.RenderName(TypeOf(unary.Operand)) != "object")
            {
                operand = SyntaxFactory.CastExpression(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)), Parenthesized(operand));
            }

            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.Render(target),
                Parenthesized(operand));
        }

        if (!CSharpCoercion.IsNumericName(CSharpTypeRenderer.RenderName(target)))
        {
            if (unary.Operator == "cast")
            {
                var managed = CSharpTypeRenderer.RenderName(target);
                if (managed != "object")
                {
                    return SyntaxFactory.CastExpression(
                        CSharpTypeRenderer.Render(target),
                        Parenthesized(Emit(unary.Operand)));
                }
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
            // 保留 uint_convert（无符号）及 64 位整型转换语义，避免一律截断成 `(int)` 造成正值 > int.MaxValue 静默溢出。
            if (unary.Operator is "int_convert" or "uint_convert"
                || unary.Operator == "float_convert" && TypeOf(unary.Operand) is not TypeConstraint.Integer)
            {
                var wideTarget = unary.Type is TypeConstraint.Integer { Width: 64 };
                var convKeyword = (unary.Operator, wideTarget) switch
                {
                    ("uint_convert", true) => SyntaxKind.ULongKeyword,
                    ("uint_convert", false) => SyntaxKind.UIntKeyword,
                    ("int_convert", true) => SyntaxKind.LongKeyword,
                    _ => SyntaxKind.IntKeyword
                };
                return SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(convKeyword)),
                    Parenthesized(Emit(unary.Operand)));
            }

            if (unary.Operator == "float_convert" && TypeOf(unary.Operand) is TypeConstraint.Integer intSrc)
            {
                // ARM64 `scvtf`/`ucvtf` 将整数转为浮点，若下游类型格汇合成 Conflict/Unknown 而未保留 Float 约束，
                // 按源宽度（64 位按 double、≤32 位按 float）写回显式浮点强转，不再退化成 Il2CppIntrinsics.Unary<object>("float_convert", ...)。
                var floatKind = intSrc.Width >= 64 ? SyntaxKind.DoubleKeyword : SyntaxKind.FloatKeyword;
                return SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(floatKind)),
                    Parenthesized(Emit(unary.Operand)));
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
            // 指针显式转整数（ECMA-334 §23.5：任意 T* 可显式转为整型）与未知类型的截断/扩展：写成 (T)x，不要退回 Unary("cast")。
            if (unary.Operator is "truncate" or "sign_extend" or "zero_extend"
                or "int_convert" or "uint_convert"
                || (unary.Operator == "cast" && CSharpTypeRenderer.IsPointer(TypeOf(unary.Operand))))
            {
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(target),
                    Parenthesized(Emit(unary.Operand)));
            }

            return null;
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

            // truncate(4294967294) 的低 32 位是 -2。按原值重定型会失败（放不进 int），
            // 这里按目标宽度取低位，别退回 Unary。
            if (unary.Operator is "truncate" or "sign_extend" or "zero_extend"
                && target is TypeConstraint.Integer integer
                && SemanticConstants.TryInt64(constant, out var raw))
            {
                var signed = unary.Operator switch
                {
                    "zero_extend" => false,
                    "sign_extend" => true,
                    _ => integer.Signedness != Signedness.Unsigned
                };
                return Emit(
                    new SemanticExpression.Constant(
                        SemanticConstants.LowBits(raw, integer.Width, signed),
                        integer,
                        constant.Evidence));
            }

            return null;
        }

        if (unary.Operator == "truncate" && NarrowModular(unary.Operand, target) is { } narrowed)
        {
            return Emit(narrowed);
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

    /// <summary>收窄后的运算树里每个叶子都不超过 32 位（没有剩下要先截一次的 long）。</summary>
    private bool NarrowsWholly(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Binary { Operator: "+" or "-" or "*" or "&" or "|" or "^" } binary =>
            NarrowsWholly(binary.Left) && NarrowsWholly(binary.Right),
        _ => TypeOf(expression) is TypeConstraint.Integer { Width: > 1 and <= 32 } or TypeConstraint.Enum { Underlying.Width: <= 32 }
    };

    private static bool IsLow32Mask(SemanticExpression operand) =>
        operand is SemanticExpression.Constant { Value: not (null or bool or char or float or double or string) } constant
        && SemanticConstants.TryInt64(constant, out var bits)
        && unchecked((uint)bits) == uint.MaxValue;

    private bool ResultNeedsNoCast(SemanticExpression.Binary binary)
    {
        if (VectorOperandType(binary, TypeOf, IsEnumLike) is not null)
        {
            return true;
        }

        var result = CSharpTypeRenderer.RenderName(binary.Type);

        // bool 上的 & | ^ 是 C# 的布尔逻辑运算（ECMA-334 §12.13.5），结果本来就是 bool。
        // 直接发射的 & | ^ 两侧类型写法相同（CanEmitBinaryDirectly），看左侧就够。
        if (binary.Operator is "&" or "|" or "^"
            && result == "bool"
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Left)) == "bool")
        {
            return true;
        }

        // 同一个枚举之间的 & | ^ 结果就是这个枚举（ECMA-334 §12.13.3），不必再转回去。
        if (binary.Operator is "&" or "|" or "^"
            && IsEnumLike(TypeOf(binary.Left))
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Left)) == result
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Right)) == result)
        {
            return true;
        }

        // byte / short / char 参加运算先提升到 int（ECMA-334 §12.4.7）：`array[i] << 8` 本来就是 int，再写 (int) 是多余的。
        if (result == "int"
            && CSharpTypeRenderer.RenderName(TypeOf(binary.Left)) is "byte" or "sbyte" or "short" or "ushort" or "char" or "int"
            && (binary.Operator is "<<" or ">>"
                || CSharpTypeRenderer.RenderName(TypeOf(binary.Right)) is "byte" or "sbyte" or "short" or "ushort" or "char" or "int"))
        {
            return true;
        }

        if (!SelfPromoting.Contains(result)
            || CSharpTypeRenderer.RenderName(TypeOf(binary.Left)) != result)
        {
            return false;
        }

        // 移位的结果类型由左操作数定，右操作数多宽都不影响。
        if (binary.Operator is "<<" or ">>")
        {
            return true;
        }

        var right = CSharpTypeRenderer.RenderName(TypeOf(binary.Right));
        return right == result
            || (result, right) is ("long", "int")
                or ("ulong", "uint")
                or ("double", "float");
    }

    /// <summary>
    /// 按位重解释（ARM64 <c>fmov w, s</c> / <c>fmov s, w</c> / <c>fmov x, d</c> / <c>fmov d, x</c> 及同宽标量位重解释）。
    /// 浮点↔整数必须用 <c>BitConverter</c> 保持 IEEE-754 位型，绝不能写成数值强转；托管引用或结构体按位转整数不是合法 C#，留作未解出。
    /// </summary>
    private ExpressionSyntax? TryEmitBitCast(SemanticExpression.Unary unary)
    {
        var target = unary.Type;
        var source = TypeOf(unary.Operand);
        var targetName = CSharpTypeRenderer.RenderName(target);
        var sourceName = CSharpTypeRenderer.RenderName(source);
        if (targetName != "object" && targetName == sourceName)
        {
            return Emit(unary.Operand);
        }

        if (source is TypeConstraint.Float { Width: 32 } && target is TypeConstraint.Integer { Width: var intBits } targetInt)
        {
            var singleBits = BitConverterCall("SingleToInt32Bits", Emit(unary.Operand));
            if (intBits == 32 && targetInt.Signedness != Signedness.Unsigned && !targetInt.IsCharacter)
            {
                return singleBits;
            }

            if (intBits == 64)
            {
                var unsigned32 = SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.UIntKeyword)),
                    singleBits);
                return SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), unsigned32);
            }

            return SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), singleBits);
        }

        if (source is TypeConstraint.Float { Width: 64 } && target is TypeConstraint.Integer { Width: var longBits } targetLong)
        {
            var doubleBits = BitConverterCall("DoubleToInt64Bits", Emit(unary.Operand));
            return longBits == 64 && targetLong.Signedness != Signedness.Unsigned && !targetLong.IsCharacter
                ? doubleBits
                : SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), doubleBits);
        }

        if (target is TypeConstraint.Float { Width: 32 } && source is TypeConstraint.Integer)
        {
            var arg = sourceName == "int"
                ? Emit(unary.Operand)
                : SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)),
                    Parenthesized(Emit(unary.Operand)));
            return BitConverterCall("Int32BitsToSingle", arg);
        }

        if (target is TypeConstraint.Float { Width: 64 } && source is TypeConstraint.Integer { Width: >= 64 })
        {
            var arg = sourceName == "long"
                ? Emit(unary.Operand)
                : SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.LongKeyword)),
                    Parenthesized(Emit(unary.Operand)));
            return BitConverterCall("Int64BitsToDouble", arg);
        }

        if (IsBoolean(source) && target is TypeConstraint.Integer { Width: > 1 })
        {
            var ternary = SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.ConditionalExpression(
                    EmitOperand(unary.Operand),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(1)),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0))));
            return targetName == "int"
                ? ternary
                : SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(target), ternary);
        }

        if ((source is TypeConstraint.Integer or TypeConstraint.Enum)
            && (target is TypeConstraint.Integer or TypeConstraint.Enum)
            && targetName != "object")
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.Render(target),
                Parenthesized(Emit(unary.Operand)));
        }

        return null;

        static ExpressionSyntax BitConverterCall(string method, ExpressionSyntax argument) =>
            SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.IdentifierName("BitConverter"),
                    SyntaxFactory.IdentifierName(method)),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(argument))));
    }

    /// <summary>逻辑运算的一个操作数：本身是 bool 就原样写，整数/枚举写成 <c>x != 0</c>，托管引用写成 <c>x != null</c>，其它不处理。</summary>
    private ExpressionSyntax? AsCondition(SemanticExpression operand)
    {
        if (IsBooleanValued(operand))
        {
            return SyntaxFactory.ParenthesizedExpression(Emit(operand));
        }

        var type = TypeOf(operand);
        if (type is TypeConstraint.Integer or TypeConstraint.Enum)
        {
            return SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.BinaryExpression(
                    SyntaxKind.NotEqualsExpression,
                    Emit(operand),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0))));
        }

        if (type is TypeConstraint.ManagedReference)
        {
            return SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.BinaryExpression(
                    SyntaxKind.NotEqualsExpression,
                    Emit(operand),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression)));
        }

        return null;
    }

    private bool CanEmitBinaryDirectly(SemanticExpression.Binary binary)
    {
        var leftType = TypeOf(binary.Left);
        var rightType = TypeOf(binary.Right);
        var sameType = CSharpTypeRenderer.RenderName(leftType)
            == CSharpTypeRenderer.RenderName(rightType);
        if (binary.Operator is "==" or "!=")
        {
            // 接口字段跟 this、基类跟派生类在 C# 里都能 ==，不必两边定型字面相同。
            // 不放开这一点，`CurrentInteractedObject == this` 会退化成 Binary。
            // T? == T 也是语言里的提升比较，il2cpp 把 Nullable<bool> 收成整字之后
            // 我们还原成 `x == false`，两端 RenderName 是 bool? 对 bool。
            // 两个不同的枚举之间没有 ==（CS0019）：按整数比（TryEmitIntegerEquality）。
            if (EnumKey(leftType) is { } leftEnum
                && EnumKey(rightType) is { } rightEnum
                && !TypeKey.SameDefinition(leftEnum, rightEnum))
            {
                return false;
            }

            // 32 位有符号整数（int/sbyte/short）与 32 位无符号整数（uint）在 C# 中 `int == uint` 会提升为 `long == long`，
            // 导致 `-1 == (uint)-1` 静默翻转为 false（ARM64 `cmp w0, w1; eq` 按 32 位位型比较应为 true，如 Timing.ProcessIndex.Equals）。
            // 仅当有符号一侧是非负常量（值域与 uint 无损重合，如 `u == 0`）时才允许直接发射；其余一律走 TryEmitIntegerEquality 对齐 32 位符号性。
            if (IsSigned32ToUnsigned32Mismatch(binary.Left, leftType, binary.Right, rightType)
                || IsSigned32ToUnsigned32Mismatch(binary.Right, rightType, binary.Left, leftType))
            {
                return false;
            }

            return sameType
                || Promotable(leftType, rightType)
                || IsNullableLifted(leftType, rightType)
                || IsManagedNameable(leftType) && IsManagedNameable(rightType)
                || IsReferenceStorage(leftType) && IsReferenceStorage(rightType);
        }

        if (binary.Operator is "&&" or "||")
        {
            return IsBooleanValued(binary.Left) && IsBooleanValued(binary.Right);
        }

        if (binary.Operator is "<" or "<=" or ">" or ">=")
        {
            // 同一个枚举之间 C# 有关系运算符：`type <= ExtraType.String` 不用转 int。枚举和整数比才要（`(int)e > 19`，连续 case 收成的区间检查）。
            if (IsEnumLike(leftType) || IsEnumLike(rightType))
            {
                return sameType;
            }

            // 无符号关系在 uint / ulong 上必须走强制转换。C# 的 < > 默认有符号，
            // 直接写出 `x - 9 > 5` 会改掉 b.hi 的语义。
            // char / byte / ushort 提升到 int 之后仍是非负数，有符号比较与无符号一致，
            // 不必写成 `(uint)c <= (uint)':'`。
            if ((IsUnsignedWord(leftType) || IsUnsignedWord(rightType))
                && (!PromotesToNonNegativeInt(leftType) || !PromotesToNonNegativeInt(rightType)))
            {
                return false;
            }

            return sameType && IsNumeric(leftType)
                || Promotable(leftType, rightType)
                || IsComparableValueType(leftType) && IsNumeric(rightType)
                || IsNumeric(leftType) && IsComparableValueType(rightType);
        }

        if (binary.Operator is "<<" or ">>")
        {
            return leftType is TypeConstraint.Integer { Width: > 1 }
                && rightType is TypeConstraint.Integer;
        }

        if (binary.Operator is "&" or "|" or "^")
        {
            return sameType
                && (IsBoolean(leftType)
                    || leftType is TypeConstraint.Integer { Width: > 1 }
                    || IsEnumLike(leftType));
        }

        // 枚举与整数的加减是底层值运算：C# 要写成 `(int)e - 63`，不能 `e - 63`。
        // 比较已经在 AlignEnumComparison 里把字面量收成枚举成员，不走这里。
        if (binary.Operator is "+" or "-" or "*" or "/" or "%" or "+f" or "-f" or "*f" or "/f"
            && IsEnumLike(leftType) != IsEnumLike(rightType))
        {
            return false;
        }

        // 托管引用参与不了算术：`this + 96` 是没还原成字段访问的地址计算，C# 里根本写不出。
        // 退成 intrinsic 才诚实——至少标明这里在按字节算地址，而不是发一句编译不过的加法。
        // 字符串的 `+` 是连接，不在此列。
        if (binary.Operator is "+" or "-" or "*" or "/" or "%" or "+f" or "-f" or "*f" or "/f"
            && (IsReferenceArithmetic(leftType) || IsReferenceArithmetic(rightType)))
        {
            return false;
        }

        return sameType && IsNumeric(leftType)
            || Promotable(leftType, rightType)
            || VectorOperandType(binary, TypeOf, IsEnumLike) is not null;
    }

    /// <summary>
    /// 这个类型参与算术就是非法的。<c>string</c> 的 <c>+</c> 是连接，得放过。
    /// </summary>
    private static bool IsReferenceArithmetic(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference reference
        && !(reference.Type is { } key
            && key.Namespace == "System"
            && key.Name == "String");

    /// <summary>
    /// C# 提升比较：<c>T? == T</c> / <c>T != T?</c>。hasValue 在第一字节的
    /// 整字测试还原之后就会走到这里。
    /// </summary>
    private static bool IsNullableLifted(TypeConstraint left, TypeConstraint right) =>
        IsNullableOf(left, right) || IsNullableOf(right, left);

    private static bool IsNullableOf(TypeConstraint nullable, TypeConstraint inner)
    {
        if (TypeKeyOf(nullable) is not { } key || !CSharpTypeRenderer.IsNullable(key))
        {
            return false;
        }

        if (key.Arguments.Length == 1)
        {
            return CSharpTypeRenderer.RenderName(key.Arguments[0])
                == CSharpTypeRenderer.RenderName(inner);
        }

        return CSharpTypeRenderer.RenderName(nullable) is { } name
            && name.EndsWith('?')
            && name[..^1] == CSharpTypeRenderer.RenderName(inner);
    }

    /// <summary>
    /// 值类型和整数立即数对不上运算符时，按整数比较。枚举在 il2cpp 里就是底层整数，
    /// <c>(int)state == 3</c> 才是那次比较；两边装箱成 <c>(object)</c> 会变成引用相等。
    /// </summary>
    private ExpressionSyntax? TryEmitValueIntegerCompare(
        SemanticExpression.Binary binary,
        SyntaxKind kind)
    {
        var leftType = TypeOf(binary.Left);
        var rightType = TypeOf(binary.Right);
        SemanticExpression? value = null;
        SemanticExpression? number = null;
        TypeConstraint? numeric = null;
        if (leftType is TypeConstraint.ManagedValue && binary.Right is SemanticExpression.Constant rightConstant
            && (IsNumeric(rightType) || IsIntegerLiteral(rightConstant)))
        {
            value = binary.Left;
            number = binary.Right;
            numeric = IsNumeric(rightType) ? rightType : new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence);
        }
        else if (rightType is TypeConstraint.ManagedValue && binary.Left is SemanticExpression.Constant leftConstant
            && (IsNumeric(leftType) || IsIntegerLiteral(leftConstant)))
        {
            value = binary.Right;
            number = binary.Left;
            numeric = IsNumeric(leftType) ? leftType : new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence);
        }

        if (value is null || number is null || numeric is null)
        {
            return null;
        }

        // Nullable<T> 和 0 比：比的是开头那个 hasValue（`ldrb w8, [x0, #off]; cbz w8`）。
        if (TypeOf(value) is TypeConstraint.ManagedValue { Type: var carrier }
            && CSharpTypeRenderer.IsNullable(carrier)
            && SemanticConstants.TryInt64(number, out var compared)
            && compared == 0)
        {
            ExpressionSyntax hasValue = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                Parenthesized(Emit(value)),
                SyntaxFactory.IdentifierName("HasValue"));
            return kind == SyntaxKind.NotEqualsExpression
                ? hasValue
                : SyntaxFactory.PrefixUnaryExpression(SyntaxKind.LogicalNotExpression, hasValue);
        }

        return SyntaxFactory.BinaryExpression(
            kind,
            SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(numeric),
                Parenthesized(Emit(value))),
            Emit(number));
    }

    /// <summary>
    /// 两侧都是整数视图（整数 / bool / 枚举）、C# 的 <c>==</c> 却接不住（枚举对整数、bool 对 int、两个不同的枚举）时按整数比：
    /// 机器层比的是两个寄存器里的值。落到下面的 <c>(object)a == (object)b</c> 是引用相等，两个装箱出来的值永远不等
    /// （BombManager.DeductBombLeft 的 <c>(int)GameBombs[i].bombType == bombType</c> 曾写成
    /// <c>(object)gameBombs[i].bombType == (object)bombType</c>，条件恒假）。
    /// 一侧是 bool、另一侧是 0/1 两臂的选择（cset 出来的真值）时两侧都按 bool 写（SimpleJSON 的 <c>m_Data == (bool)obj</c>）；
    /// 其余两侧转到同一个整数类型：宽度取两侧较宽的、至少 32 位（C# 也先提升到 int 再比）；正好是这个宽度的一侧无符号就按无符号
    /// （那一侧不必再转；更窄的 byte / ushort 提升成 int，不算）——同宽的有符号 / 无符号互转只是重解释位型，相等关系不变。
    /// </summary>
    private ExpressionSyntax? TryEmitIntegerEquality(SemanticExpression.Binary binary, SyntaxKind kind)
    {
        var leftType = TypeOf(binary.Left);
        var rightType = TypeOf(binary.Right);
        if (!IsIntegerView(leftType) || !IsIntegerView(rightType))
        {
            return null;
        }

        if (IsBoolean(leftType) && BitsCondition(binary.Right) is { } rightCondition)
        {
            return SyntaxFactory.BinaryExpression(kind, EmitOperand(binary.Left, kind, isRight: false), OperandOf(rightCondition, kind, isRight: true));
        }

        if (IsBoolean(rightType) && BitsCondition(binary.Left) is { } leftCondition)
        {
            return SyntaxFactory.BinaryExpression(kind, OperandOf(leftCondition, kind, isRight: false), EmitOperand(binary.Right, kind, isRight: true));
        }

        var width = Math.Max(32, Math.Max(ViewWidth(leftType), ViewWidth(rightType)));
        var preferSigned32 = width == 32
            && ((leftType is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                    && binary.Right is SemanticExpression.Unary { Operator: "cast", Operand: var rInner }
                    && TypeOf(rInner) is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false })
                || (rightType is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                    && binary.Left is SemanticExpression.Unary { Operator: "cast", Operand: var lInner }
                    && TypeOf(lInner) is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }));
        var compared = new TypeConstraint.Integer(
            width,
            !preferSigned32 && (IsUnsignedView(leftType) && ViewWidth(leftType) == width || IsUnsignedView(rightType) && ViewWidth(rightType) == width)
                ? Signedness.Unsigned
                : Signedness.Signed,
            binary.Evidence);
        var leftExpr = preferSigned32 && binary.Left is SemanticExpression.Unary { Operator: "cast", Operand: var unwrappedLeft }
            && TypeOf(unwrappedLeft) is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                ? unwrappedLeft
                : binary.Left;
        var rightExpr = preferSigned32 && binary.Right is SemanticExpression.Unary { Operator: "cast", Operand: var unwrappedRight }
            && TypeOf(unwrappedRight) is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                ? unwrappedRight
                : binary.Right;
        return SyntaxFactory.BinaryExpression(
            kind,
            OperandOf(CoercedOperand(leftExpr, compared), kind, isRight: false),
            OperandOf(CoercedOperand(rightExpr, compared), kind, isRight: true));
    }

    private static bool IsSigned32ToUnsigned32Mismatch(
        SemanticExpression signedSide,
        TypeConstraint signedType,
        SemanticExpression unsignedSide,
        TypeConstraint unsignedType) =>
        signedType is TypeConstraint.Integer { Width: <= 32 and > 1, Signedness: Signedness.Signed, IsCharacter: false }
        && unsignedType is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned, IsCharacter: false }
        && !(signedSide is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var v) && v >= 0);

    /// <summary>值就是寄存器里那个整数的类型：整数、bool、按值定型的枚举。按引用定型的（装箱的）枚举比的是指针，不算。</summary>
    private bool IsIntegerView(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 0 } or TypeConstraint.Enum
        || IsBoolean(type)
        || type is TypeConstraint.ManagedValue && IsEnumLike(type);

    /// <summary>整数视图的宽度：枚举按底层类型（只知道是枚举、不知底层的按 int）。</summary>
    private static int ViewWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: var width } => width,
        TypeConstraint.Enum { Underlying.Width: var width } => width,
        _ => 32
    };

    private static bool IsUnsignedView(TypeConstraint type) =>
        IsUnsignedWord(type)
        || type is TypeConstraint.Enum { Underlying: var underlying } && IsUnsignedWord(underlying);

    /// <summary>
    /// 0/1 两臂的选择当真值写：<c>c ? 1 : 0</c> 是 <c>c</c>，<c>c ? 0 : 1</c> 是 <c>!c</c>。条件本身不是真值、或两臂不是 0/1 时不算——
    /// 任意整数当真值得写成 <c>!= 0</c>，跟 bool 比的就不再是同一个值。
    /// </summary>
    private ExpressionSyntax? BitsCondition(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            }
            || !IsBooleanValued(condition))
        {
            return null;
        }

        if (IsLiteral(whenTrue, 1) && IsLiteral(whenFalse, 0))
        {
            return Emit(condition);
        }

        return IsLiteral(whenTrue, 0) && IsLiteral(whenFalse, 1)
            ? Emit(InvertHere(condition) ?? new SemanticExpression.Unary("!", condition, condition.Type, condition.Evidence))
            : null;
    }

    /// <summary>
    /// 两侧定型对不上 C# 运算符时，按结果类型强制转换再写运算符。寄存器上的
    /// <c>long &amp; mask</c>、<c>Unknown ^ bool</c> 否则会整条退成
    /// <c>Il2CppIntrinsics.Binary</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitCoercedBinary(
        SemanticExpression.Binary binary,
        SyntaxKind kind)
    {
        if (binary.Operator is "==" or "!=")
        {
            if (TryEmitValueIntegerCompare(binary, kind) is { } valueCompare)
            {
                return valueCompare;
            }

            if (TryEmitIntegerEquality(binary, kind) is { } integerEquality)
            {
                return integerEquality;
            }

            var objectType = SyntaxFactory.PredefinedType(
                SyntaxFactory.Token(SyntaxKind.ObjectKeyword));
            return SyntaxFactory.BinaryExpression(
                kind,
                SyntaxFactory.CastExpression(objectType, EmitOperand(binary.Left)),
                SyntaxFactory.CastExpression(objectType, EmitOperand(binary.Right)));
        }

        var leftType = TypeOf(binary.Left);
        var rightType = TypeOf(binary.Right);
        var enumArithmetic = IsEnumLike(leftType) || IsEnumLike(rightType);
        if (!IsNumeric(binary.Type)
            && !IsBoolean(binary.Type)
            && !IsUntyped(binary.Type)
            && !enumArithmetic)
        {
            return null;
        }

        if (binary.Operator is "<" or "<=" or ">" or ">=")
        {
            // 若任一侧是浮点，绝不可按整型强转比较（会丢失小数或 NaN 语义）。
            if (leftType is TypeConstraint.Float || rightType is TypeConstraint.Float)
            {
                var floatWidth = leftType is TypeConstraint.Float { Width: 64 } || rightType is TypeConstraint.Float { Width: 64 }
                    ? 64
                    : 32;
                var floatTarget = new TypeConstraint.Float(floatWidth, binary.Evidence);
                return SyntaxFactory.BinaryExpression(
                    kind,
                    CoercedOperand(binary.Left, floatTarget),
                    CoercedOperand(binary.Right, floatTarget));
            }

            // ECMA-334 §12.4.7.3：long 与 uint 混合比较在 C# 里提升为有符号 long（不可强转成 ulong，否则 -1L < 5u 静默翻转！）。
            // 仅当存在 64 位无符号操作数（ulong）时采用 ulong；两侧皆 ≤32 位且一侧无符号时采用 uint；其余 64 位采用有符号 long。
            var leftWidth = IntegerWidth(leftType);
            var rightWidth = IntegerWidth(rightType);
            var any64 = leftWidth == 64 || rightWidth == 64;
            var any64Unsigned = (leftWidth == 64 && IsUnsignedWord(leftType)) || (rightWidth == 64 && IsUnsignedWord(rightType));
            var any32Unsigned = !any64 && (IsUnsignedWord(leftType) || IsUnsignedWord(rightType));
            var compared = new TypeConstraint.Integer(
                any64 ? 64 : 32,
                any64Unsigned || any32Unsigned ? Signedness.Unsigned : Signedness.Signed,
                binary.Evidence);
            return SyntaxFactory.BinaryExpression(
                kind,
                CoercedOperand(binary.Left, compared),
                CoercedOperand(binary.Right, compared));
        }

        // 像素宽 / mip 步进在 SSA 里常跟 float 并号。机器做的是整数移位，
        // C# 不能写 float >> int，要先收到整数再写运算符。引用 / 指针不算。
        if (binary.Operator is "<<" or ">>")
        {
            if (!IsShiftOperandCoercible(leftType) || !IsShiftCountCoercible(rightType) || IsBoolean(binary.Type))
            {
                return null;
            }

            var leftTarget = ShiftLeftType(binary);
            var shifted = SyntaxFactory.BinaryExpression(
                kind,
                CoercedOperand(binary.Left, leftTarget),
                EmitShiftCount(binary.Right));
            return CSharpTypeRenderer.RenderName(binary.Type)
                == CSharpTypeRenderer.RenderName(leftTarget)
                ? shifted
                : SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(binary.Type),
                    SyntaxFactory.ParenthesizedExpression(shifted));
        }

        if (binary.Operator is not ("+" or "-" or "*" or "/" or "%" or "&" or "|" or "^"
            or "+f" or "-f" or "*f" or "/f"))
        {
            return null;
        }

        var target = enumArithmetic
            ? EnumUnderlyingArithmeticType(leftType, rightType, binary.Type, binary.Evidence)
            : IsBoolean(binary.Type)
                ? new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence)
                : IsUntyped(binary.Type)
                    ? new TypeConstraint.Integer(64, Signedness.Signed, binary.Evidence)
                    : binary.Type;
        var leftValue = CoercedOperand(binary.Left, target);
        var rightValue = CoercedOperand(binary.Right, target);
        var expression = SyntaxFactory.BinaryExpression(kind, leftValue, rightValue);
        if (ProducesBoolean(binary.Operator)
            || enumArithmetic && !IsUnsignedWord(binary.Type))
        {
            return expression;
        }

        var resultType = IsUntyped(binary.Type) ? target : binary.Type;

        // 两侧都已按 target 写，target 是 int / long / float / double 时 C# 的结果类型就是它：
        // `num + (c ? 1 : 0)` 不必写成 `(int)(num + (c ? 1 : 0))`。窄整数（结果提升成 int）、无符号（字面量重定型有符号问题）照旧转换。
        var rendered = CSharpTypeRenderer.RenderName(resultType);
        if (rendered is "int" or "long" or "float" or "double"
            && rendered == CSharpTypeRenderer.RenderName(target))
        {
            return expression;
        }

        return SyntaxFactory.CastExpression(
            CSharpTypeRenderer.Render(resultType),
            SyntaxFactory.ParenthesizedExpression(expression));
    }

    /// <summary>
    /// 逻辑右移：C# 对无符号数的 <c>&gt;&gt;</c> 就是 LSR。il2cpp 2020–6000
    /// 都把 <c>LSR</c> 降成 <c>&gt;&gt;u</c>，源码写成
    /// <c>(int)((uint)x &gt;&gt; n)</c> / <c>(long)((ulong)x &gt;&gt; n)</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitLogicalShift(SemanticExpression.Binary binary)
    {
        if (!IsShiftOperandCoercible(TypeOf(binary.Left))
            || !IsShiftCountCoercible(TypeOf(binary.Right))
            || IsBoolean(binary.Type))
        {
            return null;
        }

        var width = IntegerWidth(binary.Type) == 64 || IntegerWidth(TypeOf(binary.Left)) == 64
            ? 64
            : 32;
        var unsigned = new TypeConstraint.Integer(width, Signedness.Unsigned, binary.Evidence);
        var shifted = SyntaxFactory.BinaryExpression(
            SyntaxKind.RightShiftExpression,
            CoercedOperand(binary.Left, unsigned),
            EmitShiftCount(binary.Right));
        if (binary.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned } result
            && IntegerWidth(result) == width)
        {
            return shifted;
        }

        var shown = binary.Type is TypeConstraint.Integer { Width: > 1 }
            ? binary.Type
            : new TypeConstraint.Integer(width, Signedness.Signed, binary.Evidence);
        return SyntaxFactory.CastExpression(
            CSharpTypeRenderer.Render(shown),
            SyntaxFactory.ParenthesizedExpression(shifted));
    }

    private ExpressionSyntax? TryEmitUnsignedDivision(SemanticExpression.Binary binary)
    {
        if (!IsNumeric(TypeOf(binary.Left)) && !IsUntyped(TypeOf(binary.Left))
            || !IsNumeric(TypeOf(binary.Right)) && !IsUntyped(TypeOf(binary.Right))
            || binary.Type is TypeConstraint.Float
            || IsBoolean(binary.Type))
        {
            return null;
        }

        // 被除数只有 32 位（`mov w8, w9` 再 umull 乘回来的除以常数）：商也只有 32 位，常数和结果按寄存器宽度记成 64 位不算。
        var width = IntegerWidth(TypeOf(binary.Left)) is 32 && binary.Right is SemanticExpression.Constant divisor
                && SemanticConstants.TryInt64(divisor, out var divisorBits) && divisorBits is > 0 and <= uint.MaxValue
            ? 32
            : IntegerWidth(binary.Type) == 64 || IntegerWidth(TypeOf(binary.Left)) == 64 || IntegerWidth(TypeOf(binary.Right)) == 64
                ? 64
                : 32;
        var unsigned = new TypeConstraint.Integer(width, Signedness.Unsigned, binary.Evidence);
        var divided = SyntaxFactory.BinaryExpression(
            binary.Operator == "/u" ? SyntaxKind.DivideExpression : SyntaxKind.ModuloExpression,
            CoercedOperand(binary.Left, unsigned),
            CoercedOperand(binary.Right, unsigned));
        if (binary.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned } result
            && IntegerWidth(result) == width)
        {
            return divided;
        }

        var shown = binary.Type is TypeConstraint.Integer { Width: > 1 }
            ? binary.Type
            : new TypeConstraint.Integer(width, Signedness.Signed, binary.Evidence);
        return SyntaxFactory.CastExpression(
            CSharpTypeRenderer.Render(shown),
            SyntaxFactory.ParenthesizedExpression(divided));
    }

    /// <summary>
    /// 移位的左操作数：数值之外，<c>cset</c> 出来的 bool（<c>lsl w8, w8, #3</c> 是 <c>(c ? 1 : 0) &lt;&lt; 3</c>）与枚举
    /// （clang 把 <c>e == A || e == B …</c> 编成位测试 <c>(1 &lt;&lt; e) &amp; mask</c>，移位数是枚举）都按整数值参与，转成 int 再移。
    /// </summary>
    private bool IsShiftOperandCoercible(TypeConstraint type) =>
        IsNumeric(type) || IsUntyped(type) || IsBoolean(type) || IsEnumLike(type);

    /// <summary>移位数：C# 只收 int，数值与枚举转成 int，bool 写成它的 0/1。</summary>
    private bool IsShiftCountCoercible(TypeConstraint type) =>
        IsNumeric(type) || IsUntyped(type) || IsBoolean(type) || IsEnumLike(type);

    /// <summary>
    /// C# 移位的左操作数只有 int / uint / long / ulong。结果宽度跟它走。
    /// </summary>
    private static TypeConstraint ShiftLeftType(SemanticExpression.Binary binary)
    {
        if (binary.Type is TypeConstraint.Integer { Width: >= 64 } wide)
        {
            return wide.Width == 64
                ? wide
                : new TypeConstraint.Integer(64, wide.Signedness, binary.Evidence);
        }

        if (binary.Type is TypeConstraint.Integer { Width: > 1 } word)
        {
            return word.Width >= 32
                ? word
                : new TypeConstraint.Integer(32, word.Signedness, binary.Evidence);
        }

        return new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence);
    }

    /// <summary>
    /// 字面量能原样写进目标类型时先改写，再强制转换：<c>(int)63f</c> 其实就是 <c>63</c>。
    /// </summary>
    private ExpressionSyntax CoercedOperand(SemanticExpression operand, TypeConstraint target)
    {
        if (operand is SemanticExpression.Constant constant
            && !IsEnumLike(TypeOf(constant))
            && (CSharpLiteralTyping.Retype(constant, target, _enums) ?? LowBitsLiteral(constant, target)) is { } typed)
        {
            return EmitOperand(typed, SyntaxKind.CastExpression, isRight: false);
        }

        // 按转换的操作数加括号：转换 / 一元式本身不必再套（`((uint)length) > 2147483646U`），运算式照旧套上。
        return CSharpCoercion.Apply(EmitOperand(operand, SyntaxKind.CastExpression, isRight: false), WrittenType(operand), target);
    }

    /// <summary>
    /// 写出来的那个名字在 C# 里的类型：形参 / 实例字段声明成枚举、这次使用处只是整数视图（跳转表越界检查的无符号比较，
    /// 源码 <c>(uint)skill &gt; 27u</c>）时，名字仍是枚举，要补的转换得按枚举算，不然就写成 <c>skill &gt; 27U</c>。其余同 <see cref="TypeOf"/>。
    /// </summary>
    private TypeConstraint WrittenType(SemanticExpression operand) =>
        TypeOf(operand) is TypeConstraint.Integer view
        && !IsEnumLike(view)
        && DeclaredType(operand) is { } declared
        && IsEnumLike(declared)
            ? declared
            : TypeOf(operand);

    /// <summary>
    /// 写出来的名字在 C# 里的声明类型：形参按签名，实例字段按 metadata（<see cref="CSharpCoercion.FieldType"/>），
    /// 调用（含内联访问器折回的 getter）按被调方法声明的返回类型（<see cref="CSharpCoercion.ReturnType"/>）。
    /// </summary>
    private TypeConstraint? DeclaredType(SemanticExpression operand) =>
        operand switch
        {
            SemanticExpression.Parameter parameter => _names.DeclaredParameterType(parameter.Index),
            SemanticExpression.Field field => CSharpCoercion.FieldType?.Invoke(field.Key),
            SemanticExpression.Call { Method: { } callee } => CSharpCoercion.ReturnType?.Invoke(callee),
            SemanticExpression.ArrayElement element when ManagedArrayType.TryElement(TypeOf(element.Array), out var elemType) => elemType,
            SemanticExpression.Binary binary => DeclaredBinaryType(binary),
            SemanticExpression.Unary { Operator: "cast" or "truncate" or "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } unary => unary.Type,
            SemanticExpression.RuntimeIntrinsic { Arguments: [_, var whenTrue, _] } select
                when SemanticSubstitution.IsSelect(select.Name) => SelectArmType(select, TypeOf) ?? TypeOf(whenTrue),
            _ => null
        };

    private TypeConstraint? DeclaredBinaryType(SemanticExpression.Binary binary)
    {
        if (binary.Operator is "+" or "-" or "*" or "/" or "%" or "&" or "|" or "^" or "<<" or ">>")
        {
            var left = TypeOf(binary.Left);
            var right = TypeOf(binary.Right);
            if (left is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }
                && (binary.Operator is "<<" or ">>"
                    || right is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Signed, IsCharacter: false }))
            {
                return new TypeConstraint.Integer(32, Signedness.Signed, binary.Evidence);
            }

            if (left is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed, IsCharacter: false }
                && (binary.Operator is "<<" or ">>"
                    || right is TypeConstraint.Integer { Signedness: Signedness.Signed, IsCharacter: false }))
            {
                return new TypeConstraint.Integer(64, Signedness.Signed, binary.Evidence);
            }
        }

        return null;
    }

    private TypeConstraint.Integer EnumUnderlyingArithmeticType(
        TypeConstraint left,
        TypeConstraint right,
        TypeConstraint resultType,
        EvidenceSet evidence)
    {
        (int Width, bool Signed)? TryUnderlying(TypeConstraint t) => t switch
        {
            TypeConstraint.Enum { Underlying: var u } => (u.Width, u.Signedness != Signedness.Unsigned),
            TypeConstraint.ManagedValue { Type: var key } when _enums?.IsEnum(key) == true =>
                _enums.Underlying(key) ?? _enums.Underlying(key.Definition),
            TypeConstraint.ManagedReference { Type: { } key } when _enums?.IsEnum(key) == true =>
                _enums.Underlying(key) ?? _enums.Underlying(key.Definition),
            _ => null
        };

        var underlying = TryUnderlying(left) ?? TryUnderlying(right) ?? TryUnderlying(resultType);
        if (underlying is { Width: >= 64 })
        {
            return new TypeConstraint.Integer(64, underlying.Value.Signed ? Signedness.Signed : Signedness.Unsigned, evidence);
        }

        if (underlying is { Width: 32, Signed: false })
        {
            return new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
        }

        return new TypeConstraint.Integer(32, Signedness.Signed, evidence);
    }

    /// <summary>
    /// 32 位环运算的一个操作数：放不进运算类型的整数字面量（按 64 位定型的，或定成 32 位却存着零扩展位型的
    /// <c>Int64/i32=4294967295</c>）取低 32 位按运算的类型写；两臂都是字面量的选择逐臂这样写。别的操作数不动。
    /// 这里只有低 32 位有意义，截断与字面量自己的定型对不对无关。
    /// </summary>
    private static SemanticExpression NarrowWideOperand(SemanticExpression operand, TypeConstraint.Integer word) =>
        operand switch
        {
            SemanticExpression.Constant { Type: TypeConstraint.Integer } constant
                when constant.Value is not (null or bool or char or float or double or string)
                    && SemanticConstants.TryInt64(constant, out var bits)
                    && SemanticConstants.LowBits(bits, 32, word.Signedness != Signedness.Unsigned) is var low
                    && low != bits =>
                constant with { Value = low, Type = word },
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var condition, SemanticExpression.Constant whenTrue, SemanticExpression.Constant whenFalse],
                Type: TypeConstraint.Integer
            } select =>
                select with { Arguments = [condition, NarrowWideOperand(whenTrue, word), NarrowWideOperand(whenFalse, word)], Type = word },
            _ => operand
        };

    /// <summary>
    /// 整数字面量要写成放不下它的更窄整数类型时，那个位置只看低位（w 寄存器运算、N 字节存储、模 2^N 的环运算）：
    /// 直接写按目标宽度截出来的值，与无检查的显式转换同义——<c>(int)4294967294L</c> 是编译期常量转换溢出（CS0221），
    /// 值就是 <c>-2</c>。不是整数字面量、目标是 bool / char / 64 位整数时回 null。只在按原值改写失败之后用。
    /// </summary>
    internal static SemanticExpression.Constant? LowBitsLiteral(SemanticExpression.Constant constant, TypeConstraint target) =>
        target is TypeConstraint.Integer { Width: 8 or 16 or 32, IsCharacter: false } narrow
        && constant.Value is not (null or bool or char or float or double or string or decimal)
        && SemanticConstants.TryInt64(constant, out var raw)
            ? new SemanticExpression.Constant(
                SemanticConstants.LowBits(raw, narrow.Width, narrow.Signedness != Signedness.Unsigned),
                target,
                constant.Evidence)
            : null;

    /// <summary>
    /// 宽度不同的数值仍可直接写成 C# 运算符：隐式数值提升会补齐。唯一的例外是
    /// <c>ulong</c> 与有符号整数之间没有隐式转换，那种组合只能退回 intrinsic。
    /// 寄存器宽度推出来的类型经常一边 32 位一边 64 位，不放开这一点，绝大多数比较
    /// 都会退化成 <c>Il2CppIntrinsics.Binary</c>，明明是 <c>i &lt; n</c> 也读不出来。
    /// </summary>
    private static bool Promotable(TypeConstraint left, TypeConstraint right) =>
        IsNumeric(left)
        && IsNumeric(right)
        && !(IsUnsigned64(left) ^ IsUnsigned64(right));

    private static bool IsUnsigned64(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned };

    private static bool IsManagedNameable(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { } value }
            && CSharpTypeRenderer.IsDirectTypeName(value)
        || type is TypeConstraint.ManagedReference { Type: { } reference }
            && CSharpTypeRenderer.IsDirectTypeName(reference);

    private bool CanEmitUnaryDirectly(SemanticExpression.Unary unary)
    {
        var operandType = TypeOf(unary.Operand) is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
            ? TypeOf(unary.Operand)
            : unary.Operand.Type;
        return unary.Operator switch
        {
            "!" => IsBoolean(operandType),
            "~" => operandType is TypeConstraint.Integer { Width: > 1 },
            "+" or "-" => IsNumeric(operandType)
                && operandType is not TypeConstraint.Integer
                {
                    Width: 64,
                    Signedness: Signedness.Unsigned
                },
            _ => false
        };
    }

    /// <summary>
    /// il2cpp 的 bool 是个 0/1 字节，取它的真值编译器写成 <c>(x &amp; 1) != 0</c>；源码里就是
    /// <c>x</c>。语义层也折这个形状，但它跑在表达式内联之前——那时操作数还是个类型未知的
    /// 局部，看不出是 bool。这里按全方法统一后的类型再收一遍。
    ///
    /// C# 里 <c>bool &amp; 1</c> 和 <c>bool != 0</c> 都不合法，不折就只能退回
    /// <c>Il2CppIntrinsics.Binary</c>，所以这一步既是可读性也是可编译性。
    /// </summary>
    private ExpressionSyntax? TryEmitBooleanTest(SemanticExpression.Binary binary)
    {
        if (binary.Right is not SemanticExpression.Constant { Value: { } constant })
        {
            return null;
        }

        var operand = binary.Left is SemanticExpression.Binary
            {
                Operator: "&",
                Right: SemanticExpression.Constant { Value: { } mask }
            } masked
            && IsOne(mask)
            ? masked.Left
            : binary.Left;
        if (operand is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var selected, var whenTrue, var whenFalse]
            }
            && IsLiteral(whenTrue, 1)
            && IsLiteral(whenFalse, 0))
        {
            operand = selected;
        }

        if (!IsBoolean(TypeOf(operand)) && !IsBooleanValued(operand)
            && !TryPeelBooleanConversion(operand, binary, out operand))
        {
            return null;
        }

        // 只认和 0、1 的比较。bool 跟别的常量比，结果恒定，那说明这个"是 bool"的判断本身
        // 就不可靠——按原样发出来，别把一个错的定型变成一句错的代码。
        var truth = (binary.Operator, zero: IsZero(constant), one: IsOne(constant)) switch
        {
            ("!=", true, _) or ("==", _, true) => true,
            ("==", true, _) or ("!=", _, true) => false,
            _ => (bool?)null
        };
        return truth switch
        {
            true => Emit(operand),
            false => SyntaxFactory.PrefixUnaryExpression(
                SyntaxKind.LogicalNotExpression,
                EmitOperand(operand)),
            _ => null
        };
    }

    /// <summary>
    /// <c>bic dest, #1, flag</c> 落下就是 <c>1 &amp; ~flag</c>。对 0/1 的 bool 这就是
    /// <c>!flag</c>；C# 里 <c>~</c> 也不能作用在 bool 上。
    /// </summary>
    private ExpressionSyntax? TryEmitBooleanInvert(SemanticExpression.Binary binary)
    {
        if (binary.Operator != "&")
        {
            return null;
        }

        var flag = TryOneAndNotBoolean(binary.Left, binary.Right)
            ?? TryOneAndNotBoolean(binary.Right, binary.Left);
        if (flag is null)
        {
            return null;
        }

        return SyntaxFactory.PrefixUnaryExpression(
            SyntaxKind.LogicalNotExpression,
            EmitOperand(flag));
    }

    private SemanticExpression? TryOneAndNotBoolean(
        SemanticExpression maybeOne,
        SemanticExpression maybeNot)
    {
        if (!IsConstantOne(maybeOne)
            || maybeNot is not SemanticExpression.Unary { Operator: "~", Operand: var inner }
            || !IsBoolean(TypeOf(inner)) && !IsBooleanValued(inner))
        {
            return null;
        }

        return inner;
    }

    private static bool IsConstantOne(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value } && IsOne(value);

    private static bool IsZero(object value) => IsInteger(value, 0);

    private static bool IsOne(object value) => IsInteger(value, 1);

    /// <summary>
    /// 真值常量按 0/1 认。<c>bool</c> 那侧的字面量已经写成 <c>false</c>／<c>true</c> 了
    /// （目标是 bool 的字面量会照目标类型改写），两种写法都得认，否则 <c>flag != 0</c>
    /// 折不回 <c>flag</c>，只会变成 <c>flag != false</c>。
    /// </summary>
    private static bool IsInteger(object value, long expected) =>
        value is bool truth
            ? (truth ? 1 : 0) == expected
            : SemanticConstants.TryInt64(value, out var bits) && bits == expected;

    private static bool ProducesBoolean(string operation) =>
        operation is "==" or "!=" or "<" or "<=" or ">" or ">="
            or "&&" or "||";

    /// <summary>
    /// 宽度大于 1 的无符号整数。宽度 1 是 bool，不能拿去写 <c>(uint)</c>。
    /// </summary>
    private static bool IsUnsignedWord(TypeConstraint type) =>
        type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: > 1 };

    /// <summary>
    /// C# 把 <c>byte</c> / <c>ushort</c> / <c>char</c> 提升到 <c>int</c> 再比。
    /// 这些值都在 0..65535，提升后的有符号比较与 ARM64 的无符号比较相同。
    /// </summary>
    private static bool PromotesToNonNegativeInt(TypeConstraint type) =>
        CSharpTypeRenderer.IsCharacter(type)
        || type is TypeConstraint.Integer { Width: > 0 and <= 16 }
        || !IsUnsignedWord(type) && IsNumeric(type);

    private static int IntegerWidth(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: var width and > 1 } ? width : 0;

    internal static bool IsBoolean(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue
            {
                Type.Namespace: "System",
                Type.Name: "Boolean"
            };

    /// <summary>
    /// 这个表达式写成 C# 是不是个 <c>bool</c>。比较与逻辑运算本身就是，无论它在 IR 里
    /// 带的是什么定型——机器层的比较结果只是一个标志位，宽度说明不了什么。
    /// </summary>
    private bool IsBooleanValued(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Binary binary => ProducesBoolean(binary.Operator)
            || IsBoolean(TypeOf(expression)),
        SemanticExpression.Unary { Operator: "!" } => true,
        // csel 的字面量臂按另一臂写（EmitSelectArm）：一臂是 bool、另一臂是 0 / 1 时整条就是 bool
        // （UpgradeUI 的 `(c ? false : flag) == 1` 该写成 `c ? false : flag`）。两臂都是字面量的照旧是整数。
        SemanticExpression.RuntimeIntrinsic { Name: "cselect", Arguments: [_, var whenTrue, var whenFalse] } =>
            IsBoolean(TypeOf(expression))
            || BooleanArm(whenTrue, whenFalse) && BooleanArm(whenFalse, whenTrue),
        _ => IsBoolean(TypeOf(expression))
    };

    private bool BooleanArm(SemanticExpression arm, SemanticExpression other) =>
        arm is SemanticExpression.Constant
            ? (IsLiteral(arm, 0) || IsLiteral(arm, 1)) && other is not SemanticExpression.Constant && IsBooleanValued(other)
            : IsBooleanValued(arm);

    /// <summary>
    /// 枚举在机器层就是底层整数，跟立即数比是源码里最常见的写法。
    /// 不把整数一侧收成枚举类型，<c>==</c> 会因为两边定型不同退化成
    /// <c>Il2CppIntrinsics.Binary</c>。
    /// </summary>
    /// <summary>
    /// 枚举与整数常量的按位运算（<c>wheel.Alignment &amp; 1</c>）：常量按这个枚举定型（成员名或转换），整式是枚举运算、结果仍是枚举，
    /// 和它比较的 <c>WheelAlignment.None</c> 对得上。不定型时发射层给枚举一侧补 <c>(int)</c>，结果成了 int，
    /// 再与枚举成员比较编不过（CS0019，sanandreas Vehicle.DriveBias）。整式的类型也标成这个枚举，外层比较按它对齐、不再补转换。
    /// 只认常量正是这个枚举某个成员的值：按底层宽度截断留下的掩码（<c>e &amp; 255</c>）不是源码里的枚举运算，照旧按整数写。
    /// </summary>
    private SemanticExpression.Binary AlignEnumBitwise(SemanticExpression.Binary binary) =>
        binary.Operator is not ("&" or "|" or "^")
            ? binary
            : IsMemberOf(binary.Right, TypeOf(binary.Left))
                ? binary with { Right = binary.Right with { Type = TypeOf(binary.Left) }, Type = TypeOf(binary.Left) }
                : IsMemberOf(binary.Left, TypeOf(binary.Right))
                    ? binary with { Left = binary.Left with { Type = TypeOf(binary.Right) }, Type = TypeOf(binary.Right) }
                    : binary;

    /// <summary>
    /// <see cref="AlignEnumBitwise(SemanticExpression.Binary)"/> 收过的枚举按位运算（<c>wheel.Alignment &amp; WheelAlignment.Front</c>）写出来就是这个枚举，
    /// 跟它比较的常量也按枚举定型。不定型时常量是 ulong 的 0，整式被补成 <c>(ulong)(wheel.Alignment &amp; WheelAlignment.Front) != 0</c>
    /// （sanandreas Vehicle.BrakeBias）。别的二元式（<c>e + 1</c>）写出来未必是枚举，照旧不动。
    /// </summary>
    private bool IsEnumBitwise(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "&" or "|" or "^" } binary
        && EnumKey(binary.Type) is { } key
        && EnumKey(TypeOf(binary.Left)) is { } left
        && EnumKey(TypeOf(binary.Right)) is { } right
        && TypeKey.SameDefinition(key, left)
        && TypeKey.SameDefinition(key, right);

    private bool IsMemberOf(SemanticExpression operand, TypeConstraint type) =>
        operand is SemanticExpression.Constant constant
        && IsEnumLike(type)
        && EnumKey(type) is { } key
        && SemanticConstants.TryInt64(constant, out var value)
        && _enums?.TryName(key, unchecked((ulong)value), out _) == true;

    private SemanticExpression AlignEnumBitwise(SemanticExpression expression) =>
        expression is SemanticExpression.Binary binary ? AlignEnumBitwise(binary) : expression;

    private SemanticExpression.Binary AlignEnumComparison(SemanticExpression.Binary binary)
    {
        if (binary.Operator is not ("==" or "!=" or "<" or "<=" or ">" or ">="))
        {
            return binary;
        }

        binary = binary with { Left = AlignEnumBitwise(binary.Left), Right = AlignEnumBitwise(binary.Right) };

        // il2cpp 把枚举比较降成 `e.value__ != 15`。value__ 是底层整数字段，
        // C# 源码写的是成员名。先剥掉再按枚举定型收立即数。
        if (PeelEnumValueField(binary.Left) is { } peeledLeft)
        {
            binary = binary with { Left = peeledLeft };
        }

        if (PeelEnumValueField(binary.Right) is { } peeledRight)
        {
            binary = binary with { Right = peeledRight };
        }

        if (PeelEnumMask(binary.Left) is { } maskedLeft)
        {
            binary = binary with { Left = maskedLeft };
        }

        if (PeelEnumMask(binary.Right) is { } maskedRight)
        {
            binary = binary with { Right = maskedRight };
        }

        // 枚举从 64 位寄存器截回自身宽度（`cmp w0, #50` 降成的 `truncate(x0:UILayers, i32)`）或保持符号扩展到寄存器宽度：
        // 位型与数值未变，只是 ARM64 寄存器宽度的痕迹，剥掉后才能按枚举成员比较（`value.Layer != UILayers.PopupLayer`）。
        if (PeelEnumRegisterWidth(binary.Left) is { } narrowedLeft)
        {
            binary = binary with { Left = narrowedLeft };
        }

        if (PeelEnumRegisterWidth(binary.Right) is { } narrowedRight)
        {
            binary = binary with { Right = narrowedRight };
        }

        // 另一侧是同一个枚举时，包在这一侧外面的宽度转换（截断 / 扩展 / `(int)`）只是寄存器宽度的痕迹：
        // 比较的就是两颗枚举值。不剥会写成 `(object)e == (object)(int)f` 这种装箱比较。
        if (PeelEnumConversion(binary.Left, binary.Right) is { } unwrappedLeft)
        {
            binary = binary with { Left = unwrappedLeft };
        }

        if (PeelEnumConversion(binary.Right, binary.Left) is { } unwrappedRight)
        {
            binary = binary with { Right = unwrappedRight };
        }

        if (IsEnumLike(binary.Left.Type)
            && binary.Right is SemanticExpression.Constant constant
            && (binary.Left is not SemanticExpression.Binary || IsEnumBitwise(binary.Left)))
        {
            return binary with
            {
                Right = constant with
                {
                    Type = binary.Left.Type,
                    Evidence = constant.Evidence.Union(binary.Left.Type.Evidence)
                }
            };
        }

        if (IsEnumLike(binary.Right.Type)
            && binary.Left is SemanticExpression.Constant left
            && (binary.Right is not SemanticExpression.Binary || IsEnumBitwise(binary.Right)))
        {
            return binary with
            {
                Left = left with
                {
                    Type = binary.Right.Type,
                    Evidence = left.Evidence.Union(binary.Right.Type.Evidence)
                }
            };
        }

        // 跟枚举判等的是两臂都是常数的选择（csel 选的是两个底层整数）：两臂按那个枚举写，源码是
        // `action.GetInteractionActionType() == (isStoolModeActive ? InteractionActionType.Take : InteractionActionType.Put)`。
        // 大小比较不动：枚举没有关系运算符，那边本来就按整数写。
        if (binary.Operator is "==" or "!="
            && IsEnumLike(binary.Left.Type)
            && binary.Left is not SemanticExpression.Binary
            && EnumArms(binary.Right, binary.Left.Type) is { } rightArms)
        {
            return binary with { Right = rightArms };
        }

        if (binary.Operator is "==" or "!="
            && IsEnumLike(binary.Right.Type)
            && binary.Right is not SemanticExpression.Binary
            && EnumArms(binary.Left, binary.Right.Type) is { } leftArms)
        {
            return binary with { Left = leftArms };
        }

        return binary;
    }

    /// <summary>
    /// 无符号底层的枚举跟底层宽度的掩码相与（<c>value &amp; 255</c>：AAPCS64 不保证窄实参寄存器的高位，clang 先截位）：
    /// 枚举值本来就在那个宽度里，相与什么也没改，比较的就是枚举本身（AFPSCounter.OperationMode 的 setter 是
    /// <c>operationMode == value</c>，曾写成 <c>(object)operationMode == (object)((uint)((int)value &amp; 255))</c>）。
    /// </summary>
    private SemanticExpression? PeelEnumMask(SemanticExpression expression) =>
        expression is SemanticExpression.Binary
        {
            Operator: "&",
            Left: var inner,
            Right: SemanticExpression.Constant mask
        }
        && TypeOf(inner) is TypeConstraint.Enum { Underlying: { Signedness: Signedness.Unsigned, Width: var width and > 1 and < 64 } }
        && SemanticConstants.TryInt64(mask, out var bits)
        && (ulong)bits == (1UL << width) - 1
            ? inner
            : null;

    private static SemanticExpression? EnumArms(SemanticExpression expression, TypeConstraint type) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "ssa.select" or "cselect",
            Arguments: [var condition, SemanticExpression.Constant whenTrue, SemanticExpression.Constant whenFalse]
        } select
        && SemanticConstants.TryInt64(whenTrue, out _)
        && SemanticConstants.TryInt64(whenFalse, out _)
            ? select with
            {
                Arguments =
                [
                    condition,
                    whenTrue with { Type = type, Evidence = whenTrue.Evidence.Union(type.Evidence) },
                    whenFalse with { Type = type, Evidence = whenFalse.Evidence.Union(type.Evidence) }
                ],
                Type = type
            }
            : null;

    /// <summary>
    /// 枚举的实例字段只有 <c>value__</c>，比较/运算读的就是它。源码里没有这次字段访问。
    /// </summary>
    private SemanticExpression? PeelEnumValueField(SemanticExpression expression) =>
        expression is SemanticExpression.Field
        {
            Key.Name: "value__",
            IsStatic: false,
            Receiver: { } receiver
        }
        && IsEnumLike(TypeOf(receiver))
            ? receiver
            : null;

    private SemanticExpression? PeelEnumRegisterWidth(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Unary
            {
                Operator: "truncate" or "zero_extend" or "sign_extend",
                Operand: var inner,
                Type: TypeConstraint.Integer { Width: var targetWidth }
            } unary
            || EnumKey(TypeOf(inner)) is not { } enumKey)
        {
            return null;
        }

        var (underlyingWidth, signed) = TypeOf(inner) is TypeConstraint.Enum { Underlying: var explicitUnderlying }
            ? (explicitUnderlying.Width, explicitUnderlying.Signedness == Signedness.Signed ? (bool?)true : explicitUnderlying.Signedness == Signedness.Unsigned ? false : null)
            : _enums?.Underlying(enumKey) is { } fromMeta
                ? (fromMeta.Width, (bool?)fromMeta.Signed)
                : (32, (bool?)null);
        if (targetWidth < underlyingWidth)
        {
            return null;
        }

        if (unary.Operator == "zero_extend" && signed == true)
        {
            return null;
        }

        if (unary.Operator == "sign_extend" && signed == false)
        {
            return null;
        }

        return inner;
    }

    private SemanticExpression? PeelEnumConversion(SemanticExpression expression, SemanticExpression other) =>
        expression is SemanticExpression.Unary
        {
            Operator: "truncate" or "zero_extend" or "sign_extend" or "int_convert" or "cast",
            Operand: var inner
        }
        && EnumKey(TypeOf(inner)) is { } innerKey
        && EnumKey(TypeOf(other)) is { } otherKey
        && TypeKey.SameDefinition(innerKey, otherKey)
            ? inner
            : null;

    private TypeKey? EnumKey(TypeConstraint type) => type switch
    {
        TypeConstraint.Enum { Type: var key } => key,
        TypeConstraint.ManagedValue { Type: { } key } when _enums?.IsEnum(key) == true => key,
        _ => null
    };

    private bool IsEnumLike(TypeConstraint type) =>
        type is TypeConstraint.Enum
        || type is TypeConstraint.ManagedValue { Type: { } value }
            && _enums?.IsEnum(value) == true
        || type is TypeConstraint.ManagedReference { Type: { } reference }
            && _enums?.IsEnum(reference) == true;

    /// <summary>
    /// <c>Transform.transform</c> 是自身。源码里 <c>GetCameraTransform().forward</c>
    /// 被 il2cpp 编成再取一次 <c>get_transform</c>，写出来就是多余的一层。
    /// </summary>
    private bool IsIdentityProperty(string property, SemanticExpression receiver)
    {
        if (property != "transform")
        {
            return false;
        }

        return TypeOf(receiver) is TypeConstraint.ManagedReference
            {
                Type: { Namespace: "UnityEngine", Name: "Transform" }
            }
            or TypeConstraint.ManagedValue
            {
                Type: { Namespace: "UnityEngine", Name: "Transform" }
            };
    }

    private static bool IsIntegerLiteral(SemanticExpression.Constant constant) =>
        constant.Value is long or ulong or int or uint or short or ushort or byte or sbyte;

    private static bool IsNumeric(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 1 }
            or TypeConstraint.Float
            or TypeConstraint.Enum;

    /// <summary>
    /// 字符串下标在 metadata 里是 <c>char</c>。il2cpp 常按 <c>uint16</c> 定型，
    /// 比较就会写成 <c>(int)c == 92</c>。
    /// </summary>
    internal static bool IsStringCharAccess(SemanticExpression expression) =>
        expression is SemanticExpression.Call { Method: { } method, Arguments.Length: 1 }
        && method.Name is "get_Chars" or "get_Item"
        && string.Equals(method.DeclaringType.Name, "String", StringComparison.Ordinal)
        && (string.IsNullOrEmpty(method.DeclaringType.Namespace)
            || string.Equals(method.DeclaringType.Namespace, "System", StringComparison.Ordinal));

    /// <summary>
    /// 剥掉接到声明类型时 C# 本来就会做的隐式转换。只剥一层用户
    /// <c>op_Implicit</c>，可叠编译器 <c>float_convert</c>。不剥 <c>op_Explicit</c>。
    /// </summary>
    private SemanticExpression? TryPeelDeclaredImplicit(
        SemanticExpression value,
        TypeConstraint declared)
    {
        if (TryPeelLosslessEnumRoundTrip(value, declared) is { } enumValue)
        {
            return enumValue;
        }

        var current = value;
        var changed = false;
        while (current is SemanticExpression.Unary
            {
                Operator: "float_convert" or "int_convert" or "uint_convert" or "cast"
                    or "sign_extend" or "zero_extend",
                Operand: { } inner
            } conversion
            && (AcceptsDeclaredImplicit(TypeOf(inner), declared) && KeepsValue(conversion)
                || IsUserImplicitTo(inner, declared, out _)))
        {
            current = inner;
            changed = true;
        }

        if (IsUserImplicitTo(current, declared, out var converted))
        {
            current = converted;
            changed = true;
        }

        return changed ? current : null;
    }

    /// <summary>
    /// ARM64 AAPCS64 与 invoker 参数槽会对窄枚举（如 <c>: byte</c> / <c>: short</c>）做
    /// <c>zero_extend(truncate(e))</c> 或 <c>sign_extend(truncate(e))</c> 的机器层宽度往返。
    /// 若整条整型截断/扩展链上的每个中间宽度都不小于该枚举的底层整数宽度，且目标类型正是同一枚举，
    /// 则该往返恒等保值，直接剥回原枚举表达式（避免发射成 <c>(byte)op</c> 触发 CS1503）。
    /// </summary>
    internal SemanticExpression? TryPeelLosslessEnumRoundTrip(
        SemanticExpression value,
        TypeConstraint target)
    {
        var current = value;
        var minWidth = int.MaxValue;
        var steps = 0;
        while (current is SemanticExpression.Unary
            {
                Operator: "zero_extend" or "sign_extend" or "truncate" or "cast",
                Type: TypeConstraint.Integer { Width: var width },
                Operand: { } inner
            })
        {
            minWidth = Math.Min(minWidth, width);
            current = inner;
            steps++;
        }

        if (steps == 0)
        {
            return null;
        }

        var innerType = TypeOf(current);
        int? underlyingWidth = innerType switch
        {
            TypeConstraint.Enum { Underlying.Width: var width } => width,
            TypeConstraint.ManagedValue { Type: var key } =>
                (_enums?.Underlying(key) ?? _enums?.Underlying(key.Definition))?.Width,
            _ => null
        };
        if (underlyingWidth is not { } bits || minWidth < bits)
        {
            return null;
        }

        if (CSharpTypeRenderer.RenderName(innerType) == CSharpTypeRenderer.RenderName(target)
            || TypeKeyOf(innerType) is { } sourceKey
                && TypeKeyOf(target) is { } targetKey
                && TypeKey.SameDefinition(sourceKey, targetKey))
        {
            return current;
        }

        return null;
    }

    private bool IsUserImplicitTo(
        SemanticExpression expression,
        TypeConstraint declared,
        out SemanticExpression operand)
    {
        operand = expression;
        if (expression is not SemanticExpression.Call
            {
                DisplayName: "op_Implicit",
                Arguments: [var converted]
            } call
            || call.Method is { Name: not "op_Implicit" }
            || !AcceptsDeclaredImplicit(TypeOf(expression), declared)
            || !CanPeelImplicitConversion(call, converted))
        {
            return false;
        }

        operand = AsOperatorOperand(converted, call, _enums);
        return true;
    }

    /// <summary>
    /// 剥掉用户隐式转换之后留下的实参。运算符吃的是数值、交进去的是比较结果（cset 出来的 0/1，<c>op_Implicit(a[i] &gt; 0)</c>）时，
    /// 交给运算符的是 <c>c ? 1 : 0</c>：直接写比较就成了 bool 接到 ObscuredInt 上（CS0029）。交进去的是枚举时是 <c>(int)e</c>
    /// （枚举到 int 没有隐式转换，连着用户转换更没有）。运算符吃的是枚举时同理是 <c>c ? E.值为1的成员 : E.值为0的成员</c>
    /// （<c>style.display = isDragGhost ? DisplayStyle.None : DisplayStyle.Flex</c>，UIElements 的 <c>StyleEnum&lt;T&gt;.op_Implicit(T)</c>）。
    /// </summary>
    /// <summary>
    /// 交给吃枚举的运算符的那颗值写成这个枚举。剥掉用户转换之后 C# 按操作数写出来的类型重新选运算符：整数式子接到
    /// <c>StyleLength</c> 上选中的是 <c>op_Implicit(float)</c>，不是机器码调的 <c>op_Implicit(StyleKeyword)</c>（编得过、值是错的）。
    /// 0 / 1 的值是两个成员之间的选择；值只有两种的整数式子同理；别的整数式子写明转换。
    /// </summary>
    private static SemanticExpression AsEnumOperand(SemanticExpression converted, TypeConstraint declared, IEnumMemberNamer? enums)
    {
        SemanticExpression Member(SemanticExpression value) =>
            value is SemanticExpression.Constant literal && CSharpLiteralTyping.Retype(literal, declared, enums) is { } named
                ? named
                : new SemanticExpression.Unary("cast", value, declared, value.Evidence);

        if (IsBoolean(converted.Type) && converted is not SemanticExpression.Constant)
        {
            return new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                [
                    converted,
                    new SemanticExpression.Constant(1, declared, converted.Evidence),
                    new SemanticExpression.Constant(0, declared, converted.Evidence)
                ],
                declared,
                converted.Evidence);
        }

        if (converted is SemanticExpression.Binary binary
            && TwoValued(binary) is SemanticExpression.RuntimeIntrinsic { Arguments: [var flag, var whenTrue, var whenFalse] } chosen)
        {
            return chosen with { Arguments = [flag, Member(whenTrue), Member(whenFalse)], Type = declared };
        }

        return converted is SemanticExpression.Constant
            || CSharpTypeRenderer.RenderName(converted.Type) != CSharpTypeRenderer.RenderName(declared)
                ? Member(converted)
                : converted;
    }

    internal static SemanticExpression AsOperatorOperand(SemanticExpression converted, SemanticExpression.Call conversion, IEnumMemberNamer? enums = null)
    {
        if (!conversion.ParameterTypes.IsDefaultOrEmpty
            && conversion.ParameterTypes[0] is var declared
            && CSharpLiteralTyping.IsEnumTarget(declared, enums))
        {
            return AsEnumOperand(converted, declared, enums);
        }

        if (conversion.ParameterTypes.IsDefaultOrEmpty
            || conversion.ParameterTypes[0] is not TypeConstraint.Integer { Width: > 1 } and not TypeConstraint.Float)
        {
            return converted;
        }

        var numeric = conversion.ParameterTypes[0];

        if (IsBoolean(converted.Type))
        {
            return new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                [
                    converted,
                    new SemanticExpression.Constant(1, numeric, converted.Evidence),
                    new SemanticExpression.Constant(0, numeric, converted.Evidence)
                ],
                numeric,
                converted.Evidence);
        }

        // 吃 long 的运算符接 int 范围内的常量（`days_prev = 0L` 的 ObscuredLong）：int 到 long 是标准隐式转换，可以接在用户转换前面，不写 L 后缀。
        if (converted is SemanticExpression.Constant constant
            && numeric is TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unsigned }
            && CSharpLiteralTyping.InLongContext(constant) is { } plain)
        {
            return plain;
        }

        return converted.Type is TypeConstraint.Enum
            ? new SemanticExpression.Unary("cast", converted, numeric, converted.Evidence)
            : converted;
    }

    /// <summary>
    /// 剥掉的这一层数值转换自己也得是 C# 会隐式做的（加宽）：<c>(double)(int)x</c> 接到 double 形参上，外层 int → double 是隐式的，
    /// 剥掉照样由 C# 补上；里层 double → int 是截断，再剥就成了 <c>x</c>，值变了（IAPSystem 的
    /// <c>new ItemTransactionParameters(…, (int)gemsAddCount, …)</c> 曾写成 <c>gemsAddCount</c>）。
    /// 枚举转成不比底层窄的整数不丢值，照旧剥；非数值（引用）转换不在这里判。
    /// </summary>
    private bool KeepsValue(SemanticExpression.Unary conversion)
    {
        var source = TypeOf(conversion.Operand);
        var target = TypeOf(conversion);
        var from = CSharpTypeRenderer.RenderName(source);
        var to = CSharpTypeRenderer.RenderName(target);
        if (!CSharpCoercion.IsNumericName(to)
            || !CSharpCoercion.IsNumericName(from) && source is not TypeConstraint.Enum)
        {
            return true;
        }

        return from == to
            || CSharpCoercion.IsNumericName(from) && CSharpCoercion.IsImplicitNumeric(from, to)
            || source is TypeConstraint.Enum { Underlying.Width: var underlying }
                && target is TypeConstraint.Integer { Width: var width }
                && width >= underlying;
    }

    private static bool AcceptsDeclaredImplicit(TypeConstraint source, TypeConstraint target)
    {
        var from = CSharpTypeRenderer.RenderName(source);
        var to = CSharpTypeRenderer.RenderName(target);
        return from == to
            || CSharpCoercion.IsNumericName(from)
                && CSharpCoercion.IsNumericName(to)
                && CSharpCoercion.IsImplicitNumeric(from, to);
    }

    private static bool IsObjectDeclared(TypeConstraint type)
    {
        var name = CSharpTypeRenderer.RenderName(type);
        return name is "object" or "Object"
            || type is TypeConstraint.ManagedReference
            {
                Type: { Namespace: "System", Name: "Object" }
            };
    }

    /// <summary>
    /// 寄存器还没定型时结果会写成 <c>object</c>。位运算 / 算术在 C# 里对 object
    /// 没有重载，只能先按整数写，否则整条退化成 <c>Il2CppIntrinsics.Binary</c>。
    /// </summary>
    private static bool IsUntyped(TypeConstraint type) =>
        type is TypeConstraint.Unknown or TypeConstraint.Conflict
        || type is TypeConstraint.ManagedReference { Type: null }
        || type is TypeConstraint.ManagedReference
        {
            Type: { Namespace: "System", Name: "Object" }
        };

    /// <summary>
    /// 带隐式转换的值类型（<c>ObscuredFloat</c> 一类）跟数字比，源码写的是
    /// <c>energy &lt; 5f</c>。写成 <c>(float)energy</c> 才能过编译，也比
    /// <c>Binary</c> intrinsic 接近源码。
    /// </summary>
    private static bool IsComparableValueType(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue
        {
            Type.Namespace: not "System" and not "UnityEngine"
        };

    private static bool TryPeelImplicitNumeric(
        SemanticExpression expression,
        out SemanticExpression operand)
    {
        operand = expression;
        if (expression is not SemanticExpression.Call
            {
                DisplayName: "op_Implicit",
                Arguments: [var converted]
            } call
            || call.Method is { Name: not "op_Implicit" }
            || !IsNumeric(expression.Type))
        {
            return false;
        }

        operand = converted;
        return true;
    }

    /// <summary>
    /// 值类型一侧先转到对面的数值类型：<c>CurrentEnergyValue &lt; 5f</c> 在 C# 里
    /// 靠的是隐式转换，发射成显式转换既合法，也不需要在这里恢复 op_Implicit 调用。
    /// </summary>
    private ExpressionSyntax EmitComparable(
        SemanticExpression operand,
        SemanticExpression other,
        SyntaxKind kind,
        bool isRight)
    {
        var type = TypeOf(operand);
        var counterpart = TypeOf(other);
        // `object == (object)0`（IL 装箱字面量与 object 引用相等比较）：C# 的 == / != 不对 int 做隐式装箱（CS0019），
        // 必须保留显式 `(object)` 强转以维持精确装箱语义与可编译性。
        if (kind is SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression
            && CSharpTypeRenderer.RenderName(counterpart) == "object"
            && operand is SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: <= 32 } } boxedConst }
            && CSharpTypeRenderer.RenderName(type) == "object")
        {
            return SyntaxFactory.CastExpression(
                SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                Parenthesized(Emit(boxedConst with { Type = new TypeConstraint.Integer(32, Signedness.Signed, boxedConst.Evidence) })));
        }

        // IR 里已经是 op_Implicit→数值：源码写 <c>energy &lt; 5f</c> /
        // <c>chainType == 0</c>。只剥 Implicit，Explicit 仍留转换。
        if (TryPeelImplicitNumeric(operand, out var peeled)
            && (IsNumeric(counterpart) || TryPeelImplicitNumeric(other, out _)))
        {
            return EmitOperand(peeled, kind, isRight);
        }

        // 对面是同一个枚举（按值定型的字段对枚举形参）时两侧本来就是同一个类型，转过去是 `(OperationMode)operationMode == value`。
        if (IsComparableValueType(type) && IsNumeric(counterpart)
            && !(EnumKey(type) is { } operandEnum && EnumKey(counterpart) is { } counterpartEnum
                && TypeKey.SameDefinition(operandEnum, counterpartEnum)))
        {
            return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.RenderStorage(counterpart),
                Parenthesized(Emit(operand)));
        }

        // 整数转过来的浮点、对面已经是浮点（不是另一个整数转过来的）：数值提升替它转，转换可以不写（`w / x`）。
        if (operand is SemanticExpression.Unary { Operator: "float_convert" or "cast", Type: TypeConstraint.Float, Operand: var converted } conversion
            && TypeOf(converted) is TypeConstraint.Integer
            && counterpart is TypeConstraint.Float
            && !(other is SemanticExpression.Unary { Operator: "float_convert" or "cast", Operand: var otherConverted } && TypeOf(otherConverted) is TypeConstraint.Integer))
        {
            var saved = _promotedConversion;
            _promotedConversion = conversion;
            try
            {
                return EmitOperand(operand, kind, isRight);
            }
            finally
            {
                _promotedConversion = saved;
            }
        }

        return EmitOperand(operand, kind, isRight);
    }

    private ExpressionSyntax EmitCall(SemanticExpression.Call call)
    {
        call = MethodInfoCallFolding.WithoutCompilerHiddenMethodInfo(call);

        if (StructuredCxxPersonality.IsBeginCatch(call)
            || StructuredCxxPersonality.IsCaughtWrapper(call)
            || StructuredCxxPersonality.IsCaughtException(call))
        {
            return SyntaxFactory.IdentifierName("e");
        }

        if (call.Dispatch == CallDispatch.Base)
        {
            return EmitBaseCall(call);
        }

        if (TryEmitEventAccessor(call) is { } subscribed)
        {
            return subscribed;
        }

        if (TryEmitStringConcat(call) is { } concatenated)
        {
            return concatenated;
        }

        if (TryEmitFloatModulo(call) is { } remainder)
        {
            return remainder;
        }

        if (TryEmitDelegateInvoke(call) is { } delegated)
        {
            return delegated;
        }

        if (TryEmitTypeFromHandle(call) is { } typeOf)
        {
            return typeOf;
        }

        if (call.Dispatch == CallDispatch.LocalFunction)
        {
            var localName = CSharpNames.MethodIdentifier(call.DisplayName, "LocalFunction");
            SimpleNameSyntax callee = call.UsageInstance is { Arguments.IsDefaultOrEmpty: false } spec
                && spec.Arguments.All(arg =>
                    !string.Equals(arg.Name, "__Il2CppFullySharedGenericType", StringComparison.Ordinal)
                    && !(string.IsNullOrEmpty(arg.Assembly) && string.IsNullOrEmpty(arg.Namespace) && arg.Arguments.IsDefaultOrEmpty && arg.Name.Length <= 2))
                ? SyntaxFactory.GenericName(localName)
                    .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(SyntaxFactory.SeparatedList(
                        spec.Arguments.Select(arg => CSharpTypeRenderer.RenderTypeArgument(new TypeConstraint.ManagedReference(arg, call.Evidence))))))
                : SyntaxFactory.IdentifierName(localName);
            return SyntaxFactory.InvocationExpression(
                callee,
                SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                    call.Arguments.Select((argument, index) =>
                        !call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length
                            ? EmitArgument(call, argument, index)
                            : SyntaxFactory.Argument(Emit(argument))))));
        }

        ExpressionSyntax target;
        // Unity 绑定的私有包装（Quaternion.Internal_Slerp）写回公开的那个（Slerp）：公开方法被内联掉了，源码调的是它。
        // 若当前正在反编译的正是该声明类型内部方法，绝不可改写为公开包装名（防止自递归或绕过内部快路径）。
        var publicWrapper = call.Receiver is null && call.Method is { } wrapped
            && !(_declaringType is { } ownerType && TypeKey.SameDefinition(wrapped.DeclaringType, ownerType))
            ? (_parameterDefaults as IMethodSignatureLookup)?.PublicWrapper(wrapped, call.Arguments.Length)
            : null;
        if (publicWrapper is not null && !call.ParameterTypes.IsDefaultOrEmpty)
        {
            // PublicWrapper 保证公开方法按值接收实参，剥掉包装方法上的 [In] ref 标记以避免 CS1615。
            call = call with
            {
                ParameterTypes = [.. call.ParameterTypes.Select(param =>
                    param is TypeConstraint.ManagedByRef { Type: { } inner } byRef
                        ? new TypeConstraint.ManagedValue(inner, byRef.Evidence)
                        : param)]
            };
        }

        var methodName = CSharpNames.MethodIdentifier(
            publicWrapper ?? call.Method?.Name ?? Tail(call.DisplayName),
            "UnknownCall");
        if (TryEmitUnboundNamedCall(call) is { } unbound)
        {
            return unbound;
        }

        if (call.Method is null
            || !CanEmitMethodDirectly(call.Method.Value) && !HasInferableTypeArguments(call)
            || call.Receiver is not null
                && !CanInvokeDirectly(call.Receiver)
                && !(NeedsReceiverCast(call.Receiver)
                    && IsNameableHere(call.Method.Value.DeclaringType)))
        {
            // this 上的实例构造：ECMA-335 要求实例构造先调直接基类或本类的构造，C# 里就是 `: base(…)` / `: this(…)`。
            // 构造链上的实参走与普通调用相同的 EmitArgument（支持 in / ref / out 形参，不会把 in string 强转成 (nint)ToPointer(s)）。
            var isCtorChain = call is { Method: { Name: ".ctor" }, Receiver: SemanticExpression.Parameter { Index: -1 } }
                && _declaringType is not null;
            var unknown = EmitGenericIntrinsic(
                call.Type,
                "CallUnknown",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal(call.DisplayName)),
                    .. (call.Receiver is { } chained ? [Emit(chained)] : Array.Empty<ExpressionSyntax>()),
                    .. (isCtorChain
                        ? Array.Empty<ExpressionSyntax>()
                        : call.Arguments.Select((argument, index) => AsDeclared(call.ParameterTypes, argument, index)))
                ]);
            if (isCtorChain && unknown is InvocationExpressionSyntax invocation)
            {
                var ctorArgs = invocation.ArgumentList.Arguments.AddRange(
                    call.Arguments.Select((argument, index) => EmitArgument(call, argument, index)));
                unknown = invocation.WithArgumentList(SyntaxFactory.ArgumentList(ctorArgs));
            }

            return isCtorChain && call.Method is { } constructor && _declaringType is { } current
                ? unknown.WithAdditionalAnnotations(new SyntaxAnnotation(
                    ConstructorChainAnnotation,
                    TypeKey.SameDefinition(constructor.DeclaringType, current) ? "this" : "base"))
                : unknown;
        }

        if (TryEmitOperator(call) is { } sugar)
        {
            return sugar;
        }

        if (TryEmitIndexer(call) is { } indexed)
        {
            return indexed;
        }

        // 属性访问器写回属性：源码里是 `transform.localScale = v`，编译器把它变成
        // `set_localScale(v)`。名字里已经写明了这是哪个属性，照原样发出来更贴近源码。
        var isSpecialAccessor = call.Method is not { } accessorMethod
            || (_parameterDefaults as IMethodSignatureLookup)?.IsSpecialNameAccessor(accessorMethod, call.Arguments.Length) != false;
        var property = isSpecialAccessor
            ? CSharpNames.PropertyOf(
                call.Method?.Name ?? Tail(call.DisplayName),
                call.Arguments.Length)
            : null;
        var member = property ?? methodName;
        var memberName = MemberName(member, call);
        if (property is not null
            && call.Arguments.Length == 0
            && call.Receiver is { } identity
            && IsIdentityProperty(property, identity))
        {
            return CanInvokeDirectly(identity)
                && !NeedsDeclaringTypeCast(identity, call.Method!.Value.DeclaringType)
                    ? MemberReceiver(identity)
                    : ReceiverAs(identity, call.Method!.Value.DeclaringType);
        }

        if (call.Receiver is not null)
        {
            var castDeclaring = NarrowedDeclaringType(call.Receiver, call.Method.Value.DeclaringType);
            target = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                CanInvokeDirectly(call.Receiver)
                && !NeedsDeclaringTypeCast(call.Receiver, castDeclaring)
                && !NeedsEnumIntegerCast(call.Receiver, call.Method)
                && !NeedsPrimitiveCast(call.Receiver, call.Method)
                && !NeedsHidingCast(call.Receiver, call)
                    ? MemberReceiver(call.Receiver)
                    : ReceiverAs(call.Receiver, castDeclaring),
                memberName);
        }
        else if (call.Method is { } method)
        {
            var staticOwner = call.DeclaringInstance ?? method.DeclaringType;
            target = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(staticOwner)),
                memberName);
        }
        else
        {
            return EmitGenericIntrinsic(
                call.Type,
                "CallUnknown",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal(call.DisplayName)),
                    .. call.Arguments.Select(Emit)
                ]);
        }

        if (property is null)
        {
            return CSharpTypeArgumentElision.Annotate(
                SyntaxFactory.InvocationExpression(
                    target,
                    SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                        VisibleArguments(call).Select((argument, index) =>
                            EmitArgument(call, argument, index))))),
                call,
                _parameterDefaults as IMethodSignatureLookup);
        }

        return call.Arguments.Length == 0
            ? target
            : SyntaxFactory.AssignmentExpression(
                SyntaxKind.SimpleAssignmentExpression,
                target,
                AsDeclared(call, call.Arguments[0], 0));
    }

    /// <summary>
    /// <c>add_Foo(h)</c> / <c>remove_Foo(h)</c> 写回 <c>Foo += h</c> / <c>Foo -= h</c>。
    /// 每个订阅了静态事件的 Awake/OnDestroy 都是这个形状。
    /// </summary>
    private ExpressionSyntax? TryEmitEventAccessor(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? Tail(call.DisplayName);
        if (call.Method is { } eventMethod
            && (_parameterDefaults as IMethodSignatureLookup)?.IsSpecialNameAccessor(eventMethod, call.Arguments.Length) == false)
        {
            return null;
        }

        if (CSharpNames.EventAccessor(name, call.Arguments.Length) is not { } accessor)
        {
            return null;
        }

        ExpressionSyntax left;
        if (call.Receiver is { } receiver)
        {
            left = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                CanInvokeDirectly(receiver)
                    ? MemberReceiver(receiver)
                    : call.Method is { } method
                        ? ReceiverAs(receiver, method.DeclaringType)
                        : MemberReceiver(receiver),
                SyntaxFactory.IdentifierName(accessor.Name));
        }
        else if (call.Method is { } method)
        {
            left = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(method.DeclaringType)),
                SyntaxFactory.IdentifierName(accessor.Name));
        }
        else
        {
            left = SyntaxFactory.IdentifierName(accessor.Name);
        }

        return SyntaxFactory.AssignmentExpression(
            accessor.IsAdd
                ? SyntaxKind.AddAssignmentExpression
                : SyntaxKind.SubtractAssignmentExpression,
            left,
            AsDeclared(call, call.Arguments[0], 0));
    }

    /// <summary>
    /// 索引器访问器写回下标：<c>list.get_Item(i)</c> 是源码里的 <c>list[i]</c>，
    /// <c>text.get_Chars(i)</c> 是 <c>text[i]</c>。BCL 类型上这还关乎能不能编译——C# 不允许
    /// 直接调访问器（CS0571）。
    /// </summary>
    private ExpressionSyntax? TryEmitIndexer(SemanticExpression.Call call)
    {
        if (call.Receiver is not { } receiver
            || call.Method is not { } method
            || (_parameterDefaults as IMethodSignatureLookup)?.IsSpecialNameAccessor(method, call.Arguments.Length) == false
            || CSharpNames.IndexerArity(method.Name, call.Arguments.Length) is not { } arity)
        {
            return null;
        }

        var indices = SyntaxFactory.BracketedArgumentList(
            SyntaxFactory.SeparatedList(
                Enumerable.Range(0, arity).Select(index =>
                    EmitArgument(call, call.Arguments[index], index))));
        var access = SyntaxFactory.ElementAccessExpression(
            CanInvokeDirectly(receiver)
                ? MemberReceiver(receiver)
                : ReceiverAs(receiver, method.DeclaringType),
            indices);
        return CSharpNames.IsSetter(method.Name)
            ? SyntaxFactory.AssignmentExpression(
                SyntaxKind.SimpleAssignmentExpression,
                access,
                AsDeclared(call, call.Arguments[arity], arity))
            : access;
    }

    /// <summary>
    /// 运算符方法写回运算符：<c>Vector3.op_Addition(a, b)</c> 是源码里的 <c>a + b</c>，
    /// <c>Object.op_Inequality(x, null)</c> 是 <c>x != null</c>，<c>ObscuredInt.op_Implicit(v)</c>
    /// 是一次隐式转换。这三种在 Unity 代码里的密度极高，不还原的话满屏都是没人这么写的静态调用。
    /// </summary>
    private ExpressionSyntax? TryEmitOperator(SemanticExpression.Call call)
    {
        var parameterTypes = CSharpOperators.ParameterTypes(call);
        if (call.Method is not { } method
            || CSharpOperators.Classify(
                method,
                call.Arguments.Length,
                call.Receiver is not null,
                parameterTypes,
                call.Type) is not { } sugar)
        {
            return null;
        }

        var isCheckedOperator = CSharpOperators.IsChecked(method.Name);
        ExpressionSyntax MaybeChecked(ExpressionSyntax expr) =>
            isCheckedOperator
                ? SyntaxFactory.CheckedExpression(SyntaxKind.CheckedExpression, expr)
                : expr;

        switch (sugar.Kind)
        {
            case CSharpOperators.Kind.Conversion:
                // UnityEngine.Object 的 op_Implicit→bool 在源码里就是 `if (x)`，但前提是 x 的静态类型确实可赋给运算符声明类型
                // （例如 UnityEngine.Object 或其子类）；若静态类型是 object 或接口，去掉转型会绕过 op_Implicit(bool) 的存活检查！
                if (!isCheckedOperator
                    && IsBoolean(call.Type)
                    && call.Arguments.Length >= 1
                    && IsAssignableToOperatorDeclaringType(call.Arguments[0], method.DeclaringType)
                    && (TypeOf(call.Arguments[0]) is TypeConstraint.ManagedReference
                        || TypeOf(call.Arguments[0]) is TypeConstraint.ManagedValue
                            && parameterTypes.Length > 0
                            && parameterTypes[0] is TypeConstraint.ManagedReference))
                {
                    return Emit(call.Arguments[0]);
                }

                // 定型已经把两端收敛到同一个类型时，这次转换在 C# 里根本不存在，写出来只是噪声。
                // 操作数自己是一次用户定义的隐式转换时不能按形参类型剥掉：实参位置 C# 会替它补上，强转的操作数不会——
                // `(string)(LocalizedString)"shop_sale"` 剥成 `(string)"shop_sale"` 就成了恒等，查表那一步没了。
                var conversionOperand = call.Arguments[0] is SemanticExpression.Call { DisplayName: "op_Implicit", Method.Name: "op_Implicit" }
                    ? Emit(call.Arguments[0])
                    : AsOperatorDeclaredOperand(call, call.Arguments[0], 0, method.DeclaringType, forceDeclaringCast: TypeKeyOf(call.Type) is not { } retKey || !TypeKey.SameDefinition(retKey, method.DeclaringType));
                return !isCheckedOperator
                    && CSharpTypeRenderer.RenderName(TypeOf(call.Arguments[0]))
                        == CSharpTypeRenderer.RenderName(call.Type)
                    ? Emit(call.Arguments[0])
                    : MaybeChecked(SyntaxFactory.CastExpression(
                        CSharpTypeRenderer.RenderStorage(call.Type),
                        Parenthesized(conversionOperand)));

            case CSharpOperators.Kind.Unary:
                // 表达式位置上的 op_Increment / op_Decrement 不能直接写成 ++x / --x（否则会就地修改原变量 x，
                // 且在非左值表达式上报 CS1059）；用立即调用的局部拷贝 lambda 保语义且不报 CS0571。
                if (sugar.Token is "++" or "--")
                {
                    var operandExpr = AsDeclared(call, call.Arguments[0], 0);
                    var valueTypeSyntax = CSharpTypeRenderer.RenderStorage(call.Type);
                    var paramIdent = SyntaxFactory.Identifier("v");
                    var funcType = SyntaxFactory.GenericName(SyntaxFactory.Identifier("System.Func"))
                        .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(
                            SyntaxFactory.SeparatedList([valueTypeSyntax, valueTypeSyntax])));
                    ExpressionSyntax incBody = SyntaxFactory.PrefixUnaryExpression(
                        CSharpExpressionPrimitives.UnaryKind(sugar.Token),
                        SyntaxFactory.IdentifierName(paramIdent));
                    if (isCheckedOperator)
                    {
                        incBody = SyntaxFactory.CheckedExpression(SyntaxKind.CheckedExpression, incBody);
                    }

                    var lambda = SyntaxFactory.SimpleLambdaExpression(
                        SyntaxFactory.Parameter(paramIdent),
                        incBody);
                    return SyntaxFactory.InvocationExpression(
                        SyntaxFactory.ParenthesizedExpression(
                            SyntaxFactory.CastExpression(funcType, SyntaxFactory.ParenthesizedExpression(lambda))),
                        SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(operandExpr))));
                }

                if (sugar.Token is "true" or "false")
                {
                    return null;
                }

                return MaybeChecked(SyntaxFactory.PrefixUnaryExpression(
                    CSharpExpressionPrimitives.UnaryKind(sugar.Token),
                    Parenthesized(AsDeclared(call, call.Arguments[0], 0))));

            case CSharpOperators.Kind.Binary:
            {
                var kind = CSharpExpressionPrimitives.BinaryKind(sugar.Token);
                if (kind == SyntaxKind.None)
                {
                    return null;
                }

                // 与 null 比较：仅当操作数的静态类型已可赋给声明类型（如 UnityEngine.Object 子类）时才省略强转；
                // 若静态类型是 object/接口，必须保留 `(UnityEngine.Object)other != null`，否则 C# 退化为引用相等绕过 UnityEngine.Object.op_Inequality！
                if (sugar.Token is "==" or "!="
                    && CSharpOperators.NullComparison(call) is { } other)
                {
                    var otherIndex = ReferenceEquals(other, call.Arguments[0]) ? 0 : 1;
                    var leftSyntax = IsAssignableToOperatorDeclaringType(other, method.DeclaringType)
                        ? EmitOperand(other)
                        : OperandOf(AsOperatorDeclaredOperand(call, other, otherIndex, method.DeclaringType, forceDeclaringCast: true), kind, isRight: false);
                    return SyntaxFactory.BinaryExpression(
                        kind,
                        leftSyntax,
                        SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression));
                }

                // 括号按 C# 优先级加，与内建运算一样：源码写 `position + forward * 0.5f`，不是 `position + (forward * 0.5f)`。
                var written = SyntaxFactory.BinaryExpression(
                    kind,
                    OperandOf(AsDeclared(call, call.Arguments[0], 0), kind, isRight: false),
                    OperandOf(AsDeclared(call, call.Arguments[1], 1), kind, isRight: true));
                // nint / nuint 的判等是内建运算，字面量与内建比较里的一样写（`handle != 0`，不是 `handle != 0L`）：int 常量隐式转到 nint / nuint。
                // 用户定义的运算符不动——字面量的类型参与它的重载决议。
                return MaybeChecked(CSharpOperators.IsNativeIntegerComparison(method)
                    ? CSharpLiteralSuffix.PlainIn(written, _ => null)
                    : written);
            }

            default:
                return null;
        }
    }

    /// <summary>
    /// C# 的字符串 <c>+</c> 就是 <c>String.Concat</c>。2～4 个实参的重载对应源码里的
    /// <c>a + b</c> / <c>a + b + c</c>；数组或 <c>IEnumerable</c> 那几路不是这个写法。
    /// </summary>
    private ExpressionSyntax? TryEmitStringConcat(SemanticExpression.Call call)
    {
        if (!IsStringConcat(call))
        {
            return null;
        }

        // 五个以上操作数的 `a + b + c + d + e` 被 C# 编译器展开成 `string.Concat(new string[] { … })`：
        // 初始化器里的元素就是各操作数。
        var operands = call.Arguments;
        if (operands is [SemanticExpression.NewArray { HasInitializer: true, Rank: 1 } initializer]
            && initializer.Elements.Length >= 2
            && initializer.ElementType is { Namespace: "System", Name: "String" or "Object" })
        {
            operands = initializer.Elements;
        }
        else if (operands.Length is < 2 or > 4)
        {
            return null;
        }

        if (operands.Any(argument =>
                ManagedArrayType.IsArray(argument.Type)
                || argument is SemanticExpression.NewArray))
        {
            return null;
        }

        // C# `+` 左结合：只有第 0 或第 1 个操作数静态上就是非裸 null 字面量的 string 时，首步 `+` 才会绑定到 string.Concat；
        // 裸 `null` 字面量无类型，`null + 123` 会绑定到 lifted `operator +(int?, int?)` 返回 `(int?)null` 而非 `"123"`，
        // `null + null` 更会报 CS0034！
        bool IsConcreteString(SemanticExpression expr) =>
            expr is SemanticExpression.Constant { Value: string }
            || expr is not SemanticExpression.Constant { Value: null }
                && !IsZeroConstant(expr)
                && IsManagedString(TypeOf(expr));
        var firstIsString = IsConcreteString(operands[0]);
        var secondIsString = IsConcreteString(operands[1]);
        if (!firstIsString && !secondIsString)
        {
            return null;
        }

        var expression = EmitOperand(operands[0]);
        var anchored = firstIsString;
        for (var index = 1; index < operands.Length; index++)
        {
            // `+` 左结合：左边已经是一串 `+` 时不用再加括号。
            var left = expression is BinaryExpressionSyntax { RawKind: (int)SyntaxKind.AddExpression }
                ? expression
                : Parenthesized(expression);
            var operand = EmitOperand(anchored ? ConstantText(operands[index]) : operands[index]);
            // 字符串拼接里非字符串的操作数按 ToString 取、null 当空串（C# 规范 12.10.5）：`"…" + x` 编出来就是
            // `Concat("…", x?.ToString())`，源码是 x（XmlNodeConverter.ReadJson 的 `"…: " + objectType`）。
            // 但若 x 所在类型自定义了 `op_Addition`，省掉 `?.ToString()` 可能改绑到用户自定义 `+` 运算符，必须保留。
            if (anchored
                && operand is ConditionalAccessExpressionSyntax
                {
                    Expression: var receiver,
                    WhenNotNull: InvocationExpressionSyntax
                    {
                        Expression: MemberBindingExpressionSyntax { Name.Identifier.ValueText: "ToString" },
                        ArgumentList.Arguments.Count: 0
                    }
                }
                && !HasCustomAddition(operands[index]))
            {
                operand = receiver;
            }

            expression = SyntaxFactory.BinaryExpression(
                SyntaxKind.AddExpression,
                left,
                Parenthesized(operand));
            anchored = true;
        }

        return expression;
    }

    private bool HasCustomAddition(SemanticExpression expr)
    {
        if (_parameterDefaults is not IMethodSignatureLookup signatures)
        {
            return false;
        }

        var unwrapped = expr is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var a, var b] }
            ? (IsNullConstant(a) ? b : a)
            : expr;
        if (unwrapped is SemanticExpression.Call { DisplayName: "ToString", Receiver: { } target }
            && TypeKeyOf(TypeOf(target)) is { } receiverKey
            && signatures.TryGetReturnType(new MethodKey(receiverKey, "op_Addition"), 2, out _))
        {
            return true;
        }

        return false;
    }

    internal bool CanPeelImplicitConversion(SemanticExpression.Call call, SemanticExpression converted)
    {
        if (call.Method is not { DeclaringType: var declaring })
        {
            return true;
        }

        // 若是 `Declaring.op_Implicit(Declaring) -> Other`（如 UnityEngine.Object -> bool），
        // 操作数静态类型必须可赋给 Declaring，否则剥掉 op_Implicit 后 C# 无法命中声明类型上的转换运算符（如 object -> bool）。
        if (TypeKeyOf(TypeOf(call)) is { } resultKey && TypeKey.SameDefinition(resultKey, declaring))
        {
            return true;
        }

        return IsAssignableToOperatorDeclaringType(converted, declaring);
    }

    private ExpressionSyntax AsOperatorDeclaredOperand(
        SemanticExpression.Call call,
        SemanticExpression operand,
        int index,
        TypeKey declaringType,
        bool forceDeclaringCast)
    {
        if (!call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length)
        {
            return AsDeclared(call, operand, index);
        }

        if (forceDeclaringCast && !IsAssignableToOperatorDeclaringType(operand, declaringType))
        {
            return SyntaxFactory.CastExpression(
                SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(declaringType)),
                Parenthesized(Emit(operand)));
        }

        return AsDeclared(call, operand, index);
    }

    private bool IsAssignableToOperatorDeclaringType(SemanticExpression operand, TypeKey declaringType)
    {
        if (TypeKeyOf(TypeOf(operand)) is not { } operandKey)
        {
            return false;
        }

        if (TypeKey.SameDefinition(operandKey, declaringType))
        {
            return true;
        }

        if (operandKey is { Namespace: "System", Name: "Object" or "ValueType" })
        {
            return false;
        }

        if (CSharpCoercion.TypeHierarchy is { } hierarchy)
        {
            return hierarchy(operandKey, declaringType) == true;
        }

        // 无元数据继承表时（孤立单元测试）：排除 System.Object / ValueType 与接口名（I*），其余具体类视作可赋给声明类型。
        return !(operandKey.Name.Length >= 2 && operandKey.Name[0] == 'I' && char.IsUpper(operandKey.Name[1]));
    }

    /// <summary><c>x + a + b</c> 的各操作数：<c>Concat(Concat(x, a), b)</c>、<c>Concat(new[] { x, a, b })</c> 都摊平。不是字符串拼接时 null。</summary>
    internal static ImmutableArray<SemanticExpression>? ConcatOperands(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Call call || !IsStringConcat(call))
        {
            return null;
        }

        var operands = call.Arguments is [SemanticExpression.NewArray { HasInitializer: true, Rank: 1 } initializer]
            && initializer.ElementType is { Namespace: "System", Name: "String" or "Object" }
                ? initializer.Elements
                : call.Arguments;
        return operands.Length < 2
            ? null
            : ConcatOperands(operands[0]) is { } nested ? nested.AddRange(operands.RemoveAt(0)) : operands;
    }

    /// <summary>
    /// <c>x += a + b</c> 的右侧。两项以上时第一项得已经是字符串：<c>x + 1 + 2</c> 不是 <c>x += 1 + 2</c>。
    /// </summary>
    internal ExpressionSyntax? EmitAppended(ImmutableArray<SemanticExpression> operands)
    {
        if (operands is [var only])
        {
            return EmitOperand(ConstantText(only));
        }

        if (!IsManagedString(operands[0].Type) && operands[0] is not SemanticExpression.Constant { Value: string })
        {
            return null;
        }

        var expression = EmitOperand(operands[0]);
        foreach (var operand in operands.RemoveAt(0))
        {
            expression = SyntaxFactory.BinaryExpression(
                SyntaxKind.AddExpression,
                expression is BinaryExpressionSyntax { RawKind: (int)SyntaxKind.AddExpression } ? expression : Parenthesized(expression),
                Parenthesized(EmitOperand(ConstantText(operand))));
        }

        return expression;
    }

    /// <summary>
    /// 字符串 + 基元常量：C# 就按那个值调 <c>ToString()</c>（Roslyn 把 <c>"x" + 0</c> 编成常量存进临时槽、按地址调 <c>Int32.ToString()</c>、
    /// 再 <c>Concat(string, string)</c>），所以 <c>0.ToString()</c> 写回 <c>0</c>。只在首个操作数是字符串时做：左结合的 <c>+</c> 从它起都是拼接。
    /// </summary>
    private static SemanticExpression ConstantText(SemanticExpression operand) =>
        operand is SemanticExpression.Call
        {
            Receiver: SemanticExpression.Constant { Value: not null and not string, Type: TypeConstraint.Integer or TypeConstraint.Float } constant,
            Arguments.IsDefaultOrEmpty: true
        } call
        && (call.Method?.Name ?? call.DisplayName) == "ToString"
            ? constant
            : operand;

    /// <summary>
    /// C 的 <c>fmod</c>/<c>fmodf</c> 与 C# 浮点 <c>%</c> 都是向零取余。
    /// 不能收成 <c>MathF.IEEERemainder</c>——那是 IEEE <c>remainder</c>。
    /// 必须在 <see cref="CanEmitMethodDirectly"/> 早退之前认，否则会写成
    /// <c>math.fmod(x, 360f)</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitFloatModulo(SemanticExpression.Call call)
    {
        if (!IsFloatModulo(call) || call.Arguments.Length != 2)
        {
            return null;
        }

        return SyntaxFactory.BinaryExpression(
            SyntaxKind.ModuloExpression,
            Parenthesized(EmitOperand(call.Arguments[0])),
            Parenthesized(EmitOperand(call.Arguments[1])));
    }

    private static bool IsFloatModulo(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? Tail(call.DisplayName);
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        if (separator >= 0)
        {
            name = name[(separator + 2)..];
        }

        var dollar = name.LastIndexOf("$$", StringComparison.Ordinal);
        if (dollar >= 0)
        {
            name = name[(dollar + 2)..];
        }

        return name is "fmod" or "fmodf";
    }

    /// <summary>
    /// 共享泛型把 <c>Stack&lt;T&gt;.Pop</c> 标成 <c>object</c>。接收者已经是
    /// 构造后的集合时，返回值就是 T，不必再套一层强制转换。
    /// </summary>
    private TypeConstraint? CollectionElementResult(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Call call
            || !IsUntyped(call.Type))
        {
            return null;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        var collection = ReceiverCollectionType(call.Receiver) ?? call.Method?.DeclaringType;
        if (collection is not { } type
            || WellKnownBclMembers.ElementType(type, name) is not { } element)
        {
            return null;
        }

        return new TypeConstraint.ManagedReference(element, call.Evidence);
    }

    private TypeKey? ReceiverCollectionType(SemanticExpression? receiver)
    {
        if (receiver is null)
        {
            return null;
        }

        return TypeOf(receiver) is TypeConstraint.ManagedReference { Type: { } type }
            && WellKnownBclMembers.IsBclCollection(type)
                ? type
                : null;
    }

    /// <summary>
    /// ToString / Concat / Format 在源码里就是 string。SSA 常把返回值标成
    /// Conflict，发射再套 <c>(string)((object)…)</c>。按方法名认，不绑游戏类型。
    /// </summary>
    internal static TypeConstraint? StringResultType(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Constant { Value: string } literal)
        {
            return StringReference(literal.Evidence);
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [_, var whenTrue, var whenFalse]
            } select
            && (LooksLikeString(whenTrue) || LooksLikeString(whenFalse)))
        {
            return StringReference(select.Evidence);
        }

        if (expression is not SemanticExpression.Call call)
        {
            return null;
        }

        if (!IsStringConcat(call) && !IsStringProducer(call))
        {
            return null;
        }

        return StringReference(call.Evidence);
    }

    private static TypeConstraint StringReference(EvidenceSet evidence) =>
        new TypeConstraint.ManagedReference(
            new TypeKey("mscorlib.dll", "System", "String"),
            evidence);

    private static bool LooksLikeString(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: string }
        || IsManagedString(expression.Type)
        || expression is SemanticExpression.Call call
            && (IsStringConcat(call)
                || IsStringProducer(call));

    /// <summary>
    /// 产出 string 的调用：名字是 ToString / Concat / Format / Join / Intern，且查得到被调方法声明的返回类型时它是 string
    /// （<see cref="CSharpCoercion.ReturnType"/>）——System.Linq.Enumerable.Concat / Join 返回序列（g2 Car.UpdateUpgrades 的
    /// <c>Enumerable.Concat&lt;CarWheel&gt;</c> 曾被当成 string，交给 ToArray 时绕成 <c>(IEnumerable&lt;CarWheel&gt;)((object)…)</c>）。
    /// 查不到声明（没绑到方法、没有元数据）时只能按名字认。
    /// </summary>
    private static bool IsStringProducer(SemanticExpression.Call call) =>
        IsStringProducerName(call.Method?.Name ?? call.DisplayName)
        && (call.Method is not { } method
            || CSharpCoercion.ReturnType?.Invoke(method) is not { } declared
            || IsManagedString(declared));

    private static bool IsStringProducerName(string name)
    {
        var tail = name;
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        if (separator >= 0)
        {
            tail = name[(separator + 2)..];
        }
        else
        {
            var dot = name.LastIndexOf('.');
            if (dot >= 0)
            {
                tail = name[(dot + 1)..];
            }
        }

        return tail is "ToString" or "Concat" or "Format" or "Join" or "Intern";
    }

    private static bool IsStringConcat(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? Tail(call.DisplayName);
        if (name != "Concat")
        {
            return false;
        }

        if (call.Method is { } method)
        {
            return method.DeclaringType.Namespace == "System"
                && method.DeclaringType.Name == "String";
        }

        return call.Arguments.All(argument =>
            IsManagedString(argument.Type)
            || argument is SemanticExpression.Constant { Value: string });
    }

    /// <summary>运算符的操作数按需要加括号：<c>a.b</c>、<c>f()</c>、字面量本来就不需要。</summary>
    private static ExpressionSyntax Parenthesized(ExpressionSyntax expression) =>
        expression is IdentifierNameSyntax
            or ThisExpressionSyntax
            or MemberAccessExpressionSyntax
            or InvocationExpressionSyntax
            or ElementAccessExpressionSyntax
            or ObjectCreationExpressionSyntax
            or LiteralExpressionSyntax
            or ParenthesizedExpressionSyntax
            or CastExpressionSyntax
            or DefaultExpressionSyntax
            ? expression
            : SyntaxFactory.ParenthesizedExpression(expression);

    /// <summary>
    /// C# 只允许从尾部省略与默认值相同的实参。中间某个可选参数被改过，它后面的即使
    /// 等于默认值也必须留下。
    /// </summary>
    private IEnumerable<SemanticExpression> VisibleArguments(SemanticExpression.Call call)
    {
        if (_parameterDefaults is null
            || call.Method is not { } method
            || !_parameterDefaults.TryGetDefaults(
                method,
                call.Arguments.Length,
                out var defaults,
                out var optional))
        {
            return call.Arguments;
        }

        var signatures = _parameterDefaults as IMethodSignatureLookup;
        var count = call.Arguments.Length;
        ImmutableArray<TypeConstraint> prefixTypes = default;
        while (count > 0
               && optional[count - 1]
               && MatchesDefault(call.Arguments[count - 1], defaults[count - 1]))
        {
            if (signatures is not null)
            {
                if (prefixTypes.IsDefault)
                {
                    prefixTypes = EffectiveArgumentTypes(call);
                }

                if (signatures.HasOverloadWithArity(method, count - 1, prefixTypes))
                {
                    break;
                }
            }

            count--;
        }

        return count == call.Arguments.Length
            ? call.Arguments
            : call.Arguments.Take(count);
    }

    internal static bool MatchesDefault(SemanticExpression argument, object? expected)
    {
        // `default(T)`：形参写的 `T? x = null` / `T x = default` 在元数据里都是 null 默认值。
        if (argument is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 })
        {
            return expected is null;
        }

        if (argument is not SemanticExpression.Constant constant)
        {
            return false;
        }

        if (expected is null)
        {
            // 仅当实参为 null，或引用/Nullable 类型的 0 位模式时才匹配 null 默认值；
            // 避免把传入 `object o = null` 重载里的装箱/整数 0 误当 null 剥掉。
            return constant.Value is null
                || IsNullish(constant.Value)
                    && (constant.Type is TypeConstraint.ManagedReference
                        || constant.Type is TypeConstraint.ManagedValue { Type: var vKey } && CSharpTypeRenderer.IsNullable(vKey)
                        || constant.Type is TypeConstraint.Unknown);
        }

        return ValuesEqual(constant.Value, expected);
    }

    private static bool ValuesEqual(object? actual, object? expected)
    {
        if (expected is null)
        {
            return IsNullish(actual);
        }

        if (actual is null)
        {
            return false;
        }

        if (expected is bool truth)
        {
            return AsBoolean(actual) == truth;
        }

        if (expected is float wanted
            && AsSingle(actual) is { } got)
        {
            return float.IsNaN(wanted) && float.IsNaN(got)
                || BitConverter.SingleToInt32Bits(wanted) == BitConverter.SingleToInt32Bits(got);
        }

        if (expected is double wantedDouble
            && AsDouble(actual) is { } gotDouble)
        {
            return double.IsNaN(wantedDouble) && double.IsNaN(gotDouble)
                || BitConverter.DoubleToInt64Bits(wantedDouble) == BitConverter.DoubleToInt64Bits(gotDouble);
        }

        if (expected is string wantedText && actual is string gotText)
        {
            return wantedText == gotText;
        }

        var left = EnumMemberNamer.Bits(actual);
        var right = EnumMemberNamer.Bits(expected);
        return left is { } && right is { } && left == right;
    }

    private static bool IsNullish(object? value) =>
        value is null or (byte)0 or (ushort)0 or (uint)0 or (ulong)0
            or (sbyte)0 or (short)0 or 0 or 0L;

    private static bool AsBoolean(object value) => value switch
    {
        bool truth => truth,
        _ when EnumMemberNamer.Bits(value) is { } bits => bits != 0,
        _ => false
    };

    private static float? AsSingle(object value) => value switch
    {
        float number => number,
        double number => (float)number,
        _ => null
    };

    private static double? AsDouble(object value) => value switch
    {
        double number => number,
        float number => number,
        _ => null
    };

    /// <summary>
    /// 实参按被调方法声明的形参类型写。寄存器里的值一律是 64 位整数，直接塞给真实签名就是
    /// 一片 CS1503；而写成 <c>true</c>、写成枚举成员、写成具体引用类型，本来也更像源码。
    /// </summary>
    private ExpressionSyntax AsDeclared(
        SemanticExpression.Call call,
        SemanticExpression argument,
        int index)
    {
        if (!call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length)
        {
            argument = AsClosedInstance(argument, call.ParameterTypes[index]) ?? argument;
        }

        return LongLiteralAt(call, argument, index) is { } literal
            ? Emit(literal)
            : ImplicitAt(call, argument, index)
                ? Emit(argument)
                : ContestedAt(call, index) is { } contested
                    && call.Method is { } contestedMethod
                    && ContestedArgument(
                        contestedMethod,
                        index,
                        VisibleArguments(call).Count(),
                        argument,
                        contested,
                        EffectiveArgumentTypes(call)) is { } pinned
                    ? pinned
                    : AsDeclared(call.ParameterTypes, argument, index);
    }

    private ImmutableArray<TypeConstraint> EffectiveArgumentTypes(SemanticExpression.Call call) =>
        [.. call.Arguments.Select((arg, i) =>
            TypeOf(arg) is var actual
            && !call.ParameterTypes.IsDefaultOrEmpty
            && i < call.ParameterTypes.Length
            && call.ParameterTypes[i] is TypeConstraint.Enum or TypeConstraint.ManagedValue
            && actual is TypeConstraint.Unknown or TypeConstraint.Conflict or TypeConstraint.Integer
                ? call.ParameterTypes[i]
                : actual)];

    /// <summary>
    /// 第 <paramref name="index"/> 位参与重载决议：还有别的同名方法够得到这一位，各候选在这一位上的形参类型又不全相同
    /// （<c>setOnUpdate(Action&lt;Vector2&gt;, object)</c> / <c>setOnUpdate(Action&lt;Vector3&gt;, object)</c>）。给出这一位的形参类型。
    /// </summary>
    private TypeConstraint? ContestedAt(SemanticExpression.Call call, int index) =>
        call.Method is { } method
        && !call.ParameterTypes.IsDefaultOrEmpty
        && index < call.ParameterTypes.Length
        && _parameterDefaults is IMethodSignatureLookup signatures
        && signatures.HasOverloadAt(method, index)
        && !signatures.IsUniformParameter(method, index, call.ParameterTypes[index])
            ? call.ParameterTypes[index]
            : null;

    /// <summary>
    /// 相争位上靠自身类型选不出重载或可能错选重载的实参写成源码那样带显式类型：
    /// 无类型 lambda 写出形参类型、<c>null</c> 写成 <c>(T)null</c>、方法组转委托、以及在真实存在同元数竞争重载时的
    /// 数值/object/引用上行/值类型隐式转换均保留显式转型，确保绑定精确命中 IL2CPP 目标重载且不污染非竞争调用。
    /// </summary>
    private ExpressionSyntax? ContestedArgument(
        MethodKey method,
        int index,
        int visibleCount,
        SemanticExpression argument,
        TypeConstraint parameter,
        ImmutableArray<TypeConstraint> allArgumentTypes = default)
    {
        switch (argument)
        {
            case SemanticExpression.Lambda { Parameters.Length: > 0 } lambda
                when lambda.Parameters.All(item => item.Type is not TypeConstraint.Unknown and not TypeConstraint.Conflict):
                return EmitLambda(lambda, typed: true);
            case not null when parameter is TypeConstraint.ManagedReference && IsNullConstant(argument):
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(parameter),
                    SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression));
            // 方法组对几个委托形参都能转（CS0121，`value(go, Action<float, float>, …)` / `value(go, Action<float, object>, …)`）：写明是哪种委托。
            case SemanticExpression.NewObject created when parameter is TypeConstraint.ManagedReference && TryEmitDelegateMethodGroup(created) is { } group:
                return SyntaxFactory.CastExpression(CSharpTypeRenderer.Render(parameter), group);
        }

        if (CSharpTypeRenderer.IsOpenDefinition(parameter) || IsTypeParameter(parameter))
        {
            return null;
        }

        var paramName = CSharpTypeRenderer.RenderName(parameter);
        if (string.IsNullOrEmpty(paramName) || paramName == "void")
        {
            return null;
        }

        if (_parameterDefaults is not IMethodSignatureLookup signatures)
        {
            return null;
        }

        var probeType = argument is SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "zero_extend" or "float_convert" } probeConv
            ? TypeOf(probeConv.Operand)
            : TypeOf(argument);
        if (!signatures.HasCompetingOverloadForArgument(
                method,
                index,
                visibleCount,
                parameter,
                probeType,
                allArgumentTypes,
                isConstant: argument is SemanticExpression.Constant))
        {
            return null;
        }

        // 1) 数值重载相争位（如 BinaryWriter.Write(byte)/(short)/(int)/(long)/(float)/(double)、StringBuilder.Append(char)/(int)、Math.Abs(int)/(long)）：
        if (CSharpCoercion.IsNumericName(paramName))
        {
            if (argument is SemanticExpression.Constant constant
                && CSharpLiteralTyping.Retype(constant, parameter, _enums) is { } typedLiteral)
            {
                var literalSyntax = Emit(typedLiteral);
                return paramName is "byte" or "sbyte" or "short" or "ushort"
                    ? SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(parameter), Parenthesized(literalSyntax))
                    : literalSyntax;
            }

            if (argument is SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "zero_extend" or "float_convert" } conversion
                && CSharpCoercion.IsNumericName(CSharpTypeRenderer.RenderName(TypeOf(conversion.Operand)))
                && CSharpTypeRenderer.RenderName(TypeOf(conversion.Operand)) != paramName)
            {
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.RenderStorage(parameter),
                    Parenthesized(Emit(conversion.Operand)));
            }

            var argType = TypeOf(argument);
            var argName = CSharpTypeRenderer.RenderName(argType);
            if (CSharpCoercion.IsNumericName(argName) && argName != paramName)
            {
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.RenderStorage(parameter),
                    Parenthesized(Emit(argument)));
            }

            return null;
        }

        // 2) object 形参相争位（如 JArray(object) vs JArray(params object[])、string.Format(string, object) vs params object[]、Foo(object) vs Foo(string)）：
        // 若实参静态类型不是 object，显式保留 `(object)arg` 避免误绑到 params object[] 或更具体的重载！
        if (paramName == "object"
            && argument is not SemanticExpression.Lambda
            && !IsNullConstant(argument))
        {
            var argType = TypeOf(argument);
            var argName = CSharpTypeRenderer.RenderName(argType);
            if (argName != "object")
            {
                return SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                    Parenthesized(Emit(argument)));
            }

            return null;
        }

        // 3) 引用上行/接口消歧与值类型隐式转换消歧（如 CollectionWrapper(IList) vs (ICollection<object>)、ClosestPointOnSegment(Vector3) vs (Vector2)）：
        if (argument is not SemanticExpression.Lambda && !IsNullConstant(argument))
        {
            var argType = TypeOf(argument);
            var argName = CSharpTypeRenderer.RenderName(argType);
            if (argName != paramName
                && argType is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
                && !IsTypeParameter(argType))
            {
                if (parameter is TypeConstraint.ManagedReference { Type: { } paramRef }
                    && argType is TypeConstraint.ManagedReference { Type: { } argRef }
                    && !IsTypeParameter(argType)
                    && (CSharpCoercion.TypeHierarchy?.Invoke(argRef, paramRef) == true
                        || ManagedArrayType.IsArray(argRef)))
                {
                    return SyntaxFactory.CastExpression(
                        CSharpTypeRenderer.RenderStorage(parameter),
                        Parenthesized(Emit(argument)));
                }

                if (parameter is TypeConstraint.ManagedValue
                    && argType is TypeConstraint.ManagedValue
                    && ConvertsImplicitly(argument, parameter))
                {
                    return SyntaxFactory.CastExpression(
                        CSharpTypeRenderer.RenderStorage(parameter),
                        Parenthesized(Emit(argument)));
                }
            }
        }

        return null;
    }

    /// <summary>
    /// long 形参上的整数字面量按 int 写（<c>ValidateArrayOfStrings(20, 32, …)</c>，不写 <c>20L</c>）：int 隐式转到 long，值不变。
    /// 只在这一位不参与区分重载、接收者就是宿主类型时这么写——<c>M(int)</c> / <c>M(long)</c> 并存时去掉 L 会换绑。
    /// </summary>
    private SemanticExpression.Constant? LongLiteralAt(SemanticExpression.Call call, SemanticExpression argument, int index)
    {
        if (argument is not SemanticExpression.Constant constant
            || call.ParameterTypes.IsDefaultOrEmpty
            || index >= call.ParameterTypes.Length
            || CSharpTypeRenderer.RenderName(call.ParameterTypes[index]) is not ("long" or "ulong" or "uint")
            || call.Method is not { } method
            || call.Receiver is not null && TypeKeyOf(TypeOf(call.Receiver)) is null)
        {
            return null;
        }

        // 重载决议从接收者的静态类型往上找，派生类声明的同名方法也算候选。
        var candidates = call.Receiver is { } receiver && TypeKeyOf(TypeOf(receiver)) is { } host
            ? method with { DeclaringType = host }
            : method;
        return LongLiteralIn(candidates, call.ParameterTypes[index], constant, index, call.Arguments.Length);
    }

    private SemanticExpression.Constant? LongLiteralIn(MethodKey candidates, TypeConstraint parameter, SemanticExpression argument, int index, int count)
    {
        if (argument is not SemanticExpression.Constant constant
            || CSharpTypeRenderer.RenderName(parameter) is not ("long" or "ulong" or "uint"))
        {
            return null;
        }

        var typed = CSharpLiteralTyping.Retype(constant, parameter, _enums) ?? constant;
        return CSharpLiteralTyping.InLongContext(typed) is { } narrow
            && SemanticConstants.TryInt64(narrow, out var written)
            && (_parameterDefaults as IMethodSignatureLookup)?.IntLiteralKeepsBinding(candidates, index, count, parameter, written) == true
                ? narrow
                : null;
    }

    /// <summary>
    /// 值类型之间有用户定义的隐式转换（Vector3 → Vector4、Color → Vector4、Vector3 → Vector2）时，赋值、返回、实参位上
    /// C# 自己调 op_Implicit，源码不写强转。il2cpp 把 op_Implicit 内联以后 IR 里只剩类型不同的值，
    /// 补上的 <c>material.SetVector(id, (Vector4)lift)</c> 编得过，但不是源码的写法。
    /// </summary>
    internal bool ConvertsImplicitly(SemanticExpression value, TypeConstraint target) =>
        TypeOf(value) is TypeConstraint.ManagedValue source
        && target is TypeConstraint.ManagedValue
        && CSharpTypeRenderer.RenderName(source) != CSharpTypeRenderer.RenderName(target)
        && (_parameterDefaults as IMethodSignatureLookup)?.HasImplicitConversion(source, target) == true;

    /// <summary>
    /// 实参位上的用户隐式转换，只在不改变绑定时省掉强转：这一位不参与区分重载（见
    /// <see cref="IMethodSignatureLookup.IsUniformParameter"/>），接收者的静态类型就是宿主类型
    /// （更派生的类型里同名、这一位类型不同的方法会因为实参变了而胜出）。
    /// </summary>
    private bool ImplicitAt(SemanticExpression.Call call, SemanticExpression argument, int index) =>
        !call.ParameterTypes.IsDefaultOrEmpty
        && index < call.ParameterTypes.Length
        && call.Method is { } method
        && (call.Receiver is null
            || TypeKeyOf(TypeOf(call.Receiver)) is { } receiver && TypeKey.SameDefinition(receiver, method.DeclaringType))
        && ConvertsImplicitly(argument, call.ParameterTypes[index])
        && (_parameterDefaults as IMethodSignatureLookup)?.IsUniformParameter(method, index, call.ParameterTypes[index]) == true;

    /// <summary>
    /// 同上，按一份形参类型表写第 <paramref name="index"/> 个实参。构造调用（<c>new Vector3(0f, 1f, 0f)</c>）和普通调用
    /// 是同一条规则：<c>movi d0, #0</c> 清出来的 0 在寄存器里是 64 位整数，不按形参写就成了 <c>new Vector3(0L, 1f, 0f)</c>。
    /// 没有形参表、下标越界时原样发射。
    /// </summary>
    private ExpressionSyntax AsDeclared(
        ImmutableArray<TypeConstraint> parameterTypes,
        SemanticExpression argument,
        int index)
    {
        if (parameterTypes.IsDefaultOrEmpty || index >= parameterTypes.Length)
        {
            return Emit(argument);
        }

        var declared = parameterTypes[index];
        // 无类型 lambda 传给非具体委托类型（如 Delegate.Combine(Delegate, Delegate) / MulticastDelegate / object）：
        // C# 无法推断 lambda 的自然委托类型（CS8917），必须显式强转为具体委托类型（如 `(Action<T>)(x => ...)`）。
        if (argument is SemanticExpression.Lambda delegateLambda
            && declared is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Delegate" or "MulticastDelegate" or "Object" } })
        {
            return EmitTypedDelegateLambda(delegateLambda, delegateLambda.DelegateType);
        }

        if (TryDelegateMethodGroup(argument) is { } methodGroup)
        {
            return methodGroup;
        }

        argument = NarrowModular(argument, declared) ?? argument;
        argument = AsClosedInstance(argument, declared) ?? argument;
        argument = WholeOfSoleField(argument, declared);

        // 形参已经接得住这次用户 op_Implicit 时，和赋值一样剥掉。
        // object 形参不剥：WriteLine(object) 会把包装类型装箱。
        if (!IsObjectDeclared(declared)
            && TryPeelDeclaredImplicit(argument, declared) is { } peeled)
        {
            return Emit(peeled);
        }

        if (argument is SemanticExpression.Constant constant
            && CSharpLiteralTyping.Retype(constant, declared, _enums) is { } typed)
        {
            return Emit(typed);
        }

        if (RetypeEnumTree(argument, declared) is { } retypedEnum)
        {
            return Emit(retypedEnum);
        }

        // 寄存器里的 0 接到类型形参上是清零（`new HeapNode<K, V, P>(default, default, default)`）；数字字面量转不到 T。
        if (IsZeroConstant(argument)
            && declared is TypeConstraint.ManagedValue { Type: { Assembly: "" or null, Namespace: "" or null, Name.Length: > 0 } }
                or TypeConstraint.ManagedReference { Type: { Assembly: "" or null, Namespace: "" or null, Name.Length: > 0 } })
        {
            return SyntaxFactory.LiteralExpression(SyntaxKind.DefaultLiteralExpression);
        }

        // 形参是没代换实参的泛型定义（签名里的 IEnumerable<T> / T? 只剩 IEnumerable`1 / Nullable`1）：真正的形参类型由这次调用的
        // 类型实参定，转到占位的 IEnumerable<object> / Nullable<object> 上反而编不过（string.Join<int>(",", (IEnumerable<object>)array)）。
        if (CSharpTypeRenderer.IsOpenDefinition(declared))
        {
            return Emit(argument);
        }

        return TryEmitBooleanAs(argument, declared)
            ?? TryNarrowedBinary(argument, declared)
            ?? CSharpCoercion.Apply(Emit(argument), TypeOf(argument), declared);
    }

    /// <summary>
    /// bool 接到数值 / 枚举上（cset 出来的 0 / 1）：源码写的是 <c>c ? 1 : 0</c>、<c>c ? 1f : 0f</c>、<c>c ? E.UInt32 : E.UInt16</c>
    /// （枚举按值取成员名；TrackSection：<c>mesh.indexFormat = RequiresUInt32(x) ? IndexFormat.UInt32 : IndexFormat.UInt16</c>），
    /// 不是 <c>(T)(c ? 1 : 0)</c>。int 的两臂隐式转到 long；无符号与窄整数没有从 int 的隐式转换，照旧写转换。
    /// </summary>
    private static bool IsSharedEnumPlaceholder(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: var key } && Semantics.SharedGenericPlaceholders.EnumUnderlying(key) is not null;

    /// <summary>
    /// 共享实现的值接到闭合实例上：<c>new Nullable&lt;Int32Enum&gt;(1)</c>、<c>default(Nullable&lt;Int32Enum&gt;)</c>（以及在两者之间选的条件式）
    /// 交给 <c>DefaultValueHandling?</c> 形参 / 字段时，构造的就是那个实例——占位实参（Int32Enum 一族、object）只说「这段代码是共用的」。
    /// 按声明的类型改写这几种值的类型，常量才写得出成员名、清零才写得出 <c>default(DefaultValueHandling?)</c>。别的表达式（局部、调用结果）不动。
    /// </summary>
    internal SemanticExpression? AsClosedInstance(SemanticExpression value, TypeConstraint declared)
    {
        if (declared is not TypeConstraint.ManagedValue { Type: var closed }
            || !Semantics.SharedGenericPlaceholders.IsSharedInstanceOf(TypeOf(value), declared))
        {
            return null;
        }

        // 构造的形参表留着：共享形的占位（Int32Enum）由 ClosedParameters 按闭合实参换回（`new KeyValuePair<SystemLanguage, string>(SystemLanguage.English, …)`），
        // 清掉的话实参就没了类型可依，常数只能写成裸数字（CS1503）。
        return value switch
        {
            SemanticExpression.NewObject created when created.Members.IsDefault =>
                created with { ObjectType = closed, Type = declared },
            SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } zero => zero with { Type = declared },
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select
                when Arm(whenTrue) is { } left && Arm(whenFalse) is { } right =>
                select with { Arguments = [condition, left, right], Type = declared },
            _ => null
        };

        // 条件式的一臂：清零的那臂常常没带类型（定值分析补的初值），它在这颗值里就是这个实例的零值。
        SemanticExpression? Arm(SemanticExpression arm) =>
            arm is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } cleared
                ? cleared with { Type = declared }
                : AsClosedInstance(arm, declared);
    }

    /// <summary>
    /// <c>Nullable&lt;T&gt;</c> 的 T 写成约束：泛型实参在时按它；名字里烤着基元关键字（<c>Nullable&lt;int&gt;</c>）时按关键字。认不出返回 null。
    /// </summary>
    private static TypeConstraint? NullableInner(TypeKey nullable, EvidenceSet evidence)
    {
        if (nullable.Arguments is [var inner])
        {
            return ValueOf(inner, evidence);
        }

        var open = nullable.Name.IndexOf('<', StringComparison.Ordinal);
        return open > 0 && nullable.Name.EndsWith('>')
            ? nullable.Name[(open + 1)..^1] switch
            {
                "sbyte" => ValueOf(new TypeKey(nullable.Assembly, "System", "SByte"), evidence),
                "byte" => ValueOf(new TypeKey(nullable.Assembly, "System", "Byte"), evidence),
                "short" => ValueOf(new TypeKey(nullable.Assembly, "System", "Int16"), evidence),
                "ushort" => ValueOf(new TypeKey(nullable.Assembly, "System", "UInt16"), evidence),
                "int" => ValueOf(new TypeKey(nullable.Assembly, "System", "Int32"), evidence),
                "uint" => ValueOf(new TypeKey(nullable.Assembly, "System", "UInt32"), evidence),
                "long" => ValueOf(new TypeKey(nullable.Assembly, "System", "Int64"), evidence),
                "ulong" => ValueOf(new TypeKey(nullable.Assembly, "System", "UInt64"), evidence),
                "float" => ValueOf(new TypeKey(nullable.Assembly, "System", "Single"), evidence),
                "double" => ValueOf(new TypeKey(nullable.Assembly, "System", "Double"), evidence),
                _ => null
            }
            : null;
    }

    /// <summary>值类型的类型键写成约束：基元数值按宽度、其余（枚举、结构体）按值类型。</summary>
    internal static TypeConstraint ValueOf(TypeKey type, EvidenceSet evidence) =>
        type is { Namespace: "System" } && type.Arguments.IsEmpty
            ? type.Name switch
            {
                "Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
                "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
                "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
                "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
                "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
                "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
                "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
                "Single" => new TypeConstraint.Float(32, evidence),
                "Double" => new TypeConstraint.Float(64, evidence),
                _ => new TypeConstraint.ManagedValue(type, evidence)
            }
            : new TypeConstraint.ManagedValue(type, evidence);

    /// <summary>按引用返回基元或 <c>Unsafe.*</c> 值类型引用的调用（如 <c>Unsafe.As&lt;T, F&gt;(ref v)</c>、<c>Unsafe.Add&lt;F&gt;(ref …)</c>）作为左值或右值使用时的 C# 表达式类型。</summary>
    internal static TypeConstraint? TryByRefCallValueType(SemanticExpression.Call call)
    {
        if (call.Type is not TypeConstraint.ManagedByRef { Type: { } referent } byRef)
        {
            return null;
        }

        if (call.Method?.DeclaringType is { Namespace: "System.Runtime.CompilerServices", Name: "Unsafe" })
        {
            return ValueOf(referent, byRef.Evidence);
        }

        return TryByRefCallValueType(referent, byRef.Evidence);
    }

    internal static TypeConstraint? TryByRefCallValueType(TypeKey referent, EvidenceSet evidence) =>
        referent is { Namespace: "System" } && referent.Arguments.IsEmpty
        && referent.Name is "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double"
            ? ValueOf(referent, evidence)
            : null;

    /// <summary>
    /// 递归把接到枚举目标位（赋值、返回、实参）上的常量选择树（嵌套 <c>ssa.select</c> / <c>cselect</c>）与稠密查表
    /// （<c>const.lookup</c>）的各常量臂重定型为目标枚举，使之直接发射成枚举成员名而非裸整型（避免 CS1503 / CS0029）。
    /// </summary>
    internal SemanticExpression? RetypeEnumTree(SemanticExpression value, TypeConstraint target)
    {
        if (!CSharpLiteralTyping.IsEnumTarget(target, _enums))
        {
            return null;
        }

        var unwrapped = value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned] }
            ? returned
            : value;
        if (unwrapped is SemanticExpression.Constant)
        {
            return null;
        }

        var targetName = CSharpTypeRenderer.RenderName(target);
        return RetypeNode(unwrapped);

        SemanticExpression? RetypeNode(SemanticExpression expr)
        {
            if (expr is SemanticExpression.Constant constant)
            {
                return CSharpLiteralTyping.Retype(constant, target, _enums);
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var condition, var whenTrue, var whenFalse]
                } select)
            {
                var left = RetypeNode(whenTrue);
                var right = RetypeNode(whenFalse);
                if (left is not null && right is not null)
                {
                    return select with { Arguments = [condition, left, right], Type = target };
                }

                if (left is not null && CSharpTypeRenderer.RenderName(TypeOf(whenFalse)) == targetName)
                {
                    return select with { Arguments = [condition, left, whenFalse], Type = target };
                }

                if (right is not null && CSharpTypeRenderer.RenderName(TypeOf(whenTrue)) == targetName)
                {
                    return select with { Arguments = [condition, whenTrue, right], Type = target };
                }

                return null;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "const.lookup",
                    Arguments.Length: >= 3
                } lookup)
            {
                var retypedArgs = lookup.Arguments.ToBuilder();
                for (var i = 1; i < retypedArgs.Count; i++)
                {
                    if (RetypeNode(retypedArgs[i]) is { } enumSlot)
                    {
                        retypedArgs[i] = enumSlot;
                    }
                    else
                    {
                        return null;
                    }
                }

                return lookup with { Arguments = retypedArgs.ToImmutable(), Type = target };
            }

            return null;
        }
    }

    private bool EmitsAsBoolean(SemanticExpression value) =>
        CSharpTypeRenderer.RenderName(TypeOf(value)) == "bool"
        || value is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" or "&&" or "||" }
        || value is SemanticExpression.Unary { Operator: "!" };

    internal ExpressionSyntax? TryEmitBooleanAs(SemanticExpression value, TypeConstraint target)
    {
        var core = value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned] }
            ? returned
            : value;
        if (!EmitsAsBoolean(core)
            || CSharpTypeRenderer.RenderName(target) == "bool")
        {
            return null;
        }

        // 枚举以 metadata 为准：约束上的 Enum 标记可能是错的（Nullable`1 被标成过枚举，写出来是 c ? (Nullable<object>)1 : …）。
        TypeConstraint? arm = target switch
        {
            TypeConstraint.Enum { Type: var key } when _enums is null || _enums.IsEnum(key) => target,
            TypeConstraint.ManagedValue { Type: { } key } when _enums?.IsEnum(key) == true => target,
            TypeConstraint.Integer { Width: 32 or 64, Signedness: not Signedness.Unsigned, IsCharacter: false } =>
                new TypeConstraint.Integer(32, Signedness.Signed, target.Evidence),
            TypeConstraint.Float => target,
            _ => null
        };
        if (arm is null)
        {
            return null;
        }

        ExpressionSyntax Arm(int bit)
        {
            var constant = new SemanticExpression.Constant(bit, new TypeConstraint.Integer(32, Signedness.Signed, core.Evidence), core.Evidence);
            return Emit(CSharpLiteralTyping.Retype(constant, arm, _enums) ?? constant);
        }

        var condition = Emit(core);
        return SyntaxFactory.ConditionalExpression(
            condition is BinaryExpressionSyntax or ConditionalExpressionSyntax or AssignmentExpressionSyntax
                ? SyntaxFactory.ParenthesizedExpression(condition)
                : condition,
            Arm(1),
            Arm(0));
    }

    /// <summary>
    /// byref 形参写成 <c>out x</c> / <c>ref x</c>。只在实参已经是可赋值位置时才加关键字，
    /// 否则 <c>out FromPointer&lt;T&gt;(addr)</c> 根本不是可赋值位置。
    /// 数组元素（<c>ref tan1[i]</c>）和字段一样是 C# 左值，2020–6000 的
    /// <c>Vector3.OrthoNormalize(ref n, ref t)</c> 就是这个形状。
    ///
    /// <c>out</c> 局部若还没声明，写成 <c>out float enter</c>：C# 把这次调用当成声明点，
    /// 不必再在方法头抬一行 <c>float enter = default(float)</c>。
    /// </summary>
    private ArgumentSyntax EmitArgument(
        SemanticExpression.Call call,
        SemanticExpression argument,
        int index)
    {
        // in 形参在调用点可以不写 in：实参是变量时照样按只读引用传，不是变量时编译器建只读临时量，被调方看到的值一样。
        // 写了 in 的实参必须是变量且类型完全相同——IR 里的静态「字段」也可能是属性（Vector3.up），`in Vector3.up` 是 CS8156；
        // 源码的调用点也几乎不写 in。按形参的值类型写，不加关键字。
        if (!call.ParameterTypes.IsDefaultOrEmpty
            && index < call.ParameterTypes.Length
            && call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.In } readOnly)
        {
            TypeConstraint inTarget;
            if (readOnly.Type is not { } key)
            {
                inTarget = argument.Type;
            }
            else if (TypeOf(argument) is TypeConstraint.ManagedReference { Type: { } argRef } && TypeKey.SameDefinition(argRef, key))
            {
                inTarget = TypeOf(argument);
            }
            else if (key is { Namespace: "System", Name: "String" or "Object" })
            {
                inTarget = new TypeConstraint.ManagedReference(key, readOnly.Evidence);
            }
            else
            {
                inTarget = new TypeConstraint.ManagedValue(key, readOnly.Evidence);
            }

            return SyntaxFactory.Argument(AsDeclared(
                call.ParameterTypes.SetItem(index, inTarget),
                argument,
                index));
        }

        // 枚举局部的 value__ 交给整数形参：交出的是这个变量本身（局部已按形参声明成整数，见 DeclaredMemberCollector.ByRefLocal）。
        if (!call.ParameterTypes.IsDefaultOrEmpty
            && index < call.ParameterTypes.Length
            && call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Type: { } integerReferent }
            && argument is SemanticExpression.Field { Key.Name: "value__" }
            && DeclaredMemberCollector.ByRefLocal(argument, integerReferent) is { } enumStorage
            && TypeOf(enumStorage) is TypeConstraint.Integer)
        {
            argument = enumStorage;
        }

        if (!call.ParameterTypes.IsDefaultOrEmpty
            && index < call.ParameterTypes.Length
            && call.ParameterTypes[index] is TypeConstraint.ManagedByRef byRef
            && argument is SemanticExpression.Local
                or SemanticExpression.Parameter
                or SemanticExpression.Field
                or SemanticExpression.ArrayElement
                // 按引用返回的调用（`ref Unsafe.Unbox<T>(o)`）也是变量。
                or SemanticExpression.Call { Type: TypeConstraint.ManagedByRef })
        {
            var value = argument is SemanticExpression.Local local
                && byRef.Direction == ByRefDirection.Out
                && Declares(local)
                    ? (ExpressionSyntax)SyntaxFactory.DeclarationExpression(
                        CSharpTypeRenderer.RenderStorage(TypeOf(local)),
                        SyntaxFactory.SingleVariableDesignation(
                            SyntaxFactory.Identifier(_names.Local(local))))
                    // 按引用交出的是这个变量的存储本身：类型对不上时套转换在运行时什么也不改，写出来却是 CS1510（`ref (T)x`）。
                    // 对不上多半是共享形的擦除：结构体方法里的 this 在 IR 里是共享实例 `X<object>`，源码里就是声明类型 `X<T>`
                    // （async 状态机的 `AwaitUnsafeOnCompleted(ref awaiter, ref this)`）。局部按形参的被引用类型声明，见 DeclaredMemberCollector.ByRefLocal。
                    : Emit(argument);
            return SyntaxFactory.Argument(value)
                .WithRefKindKeyword(SyntaxFactory.Token(ByRefKeyword(byRef.Direction)));
        }

        return SyntaxFactory.Argument(AsDeclared(call, argument, index));
    }

    private static SyntaxKind ByRefKeyword(ByRefDirection direction) =>
        direction switch
        {
            ByRefDirection.Out => SyntaxKind.OutKeyword,
            ByRefDirection.In => SyntaxKind.InKeyword,
            _ => SyntaxKind.RefKeyword
        };

    /// <summary>
    /// 委托 Invoke 按种类写回源码写法：Action/Func/UnityAction 是 <c>handler(args)</c>，
    /// UnityEvent 没有这个语法，只能 <c>handler.Invoke(args)</c>。折叠时常拿不到
    /// <see cref="MethodKey"/>（接收者类型还停在 Unknown），不能因此退化成
    /// <c>CallUnknown("Invoke", …)</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitDelegateInvoke(SemanticExpression.Call call)
    {
        if (call.Receiver is not { } receiver || !LooksLikeDelegateInvoke(call, receiver))
        {
            return null;
        }

        var type = TypeKeyOf(TypeOf(receiver)) ?? call.Method?.DeclaringType;
        var arguments = TrimDelegateArguments(call.Arguments, type);
        var target = EmitDelegateReceiver(receiver, type);
        if (type is { } key && DelegateInvokeFolding.PreferCallableSyntax(key, DelegateFacts))
        {
            return SyntaxFactory.InvocationExpression(
                target,
                SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                    arguments.Select((argument, index) =>
                        EmitArgument(call with { Arguments = arguments }, argument, index)))));
        }

        return SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                target,
                SyntaxFactory.IdentifierName("Invoke")),
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                arguments.Select((argument, index) =>
                    EmitArgument(call with { Arguments = arguments }, argument, index)))));
    }

    private bool LooksLikeDelegateInvoke(
        SemanticExpression.Call call,
        SemanticExpression receiver)
    {
        if (IsReflectionOrComponentInvoke(call, receiver))
        {
            return false;
        }

        if (call.Dispatch == CallDispatch.Delegate)
        {
            return true;
        }

        var name = call.Method?.Name ?? Tail(call.DisplayName);
        if (name != "Invoke")
        {
            return false;
        }

        var receiverType = TypeKeyOf(TypeOf(receiver));
        if (call.Method is not { } method)
        {
            return receiverType is null
                || DelegateTypes.IsDelegate(receiverType.Value, DelegateFacts);
        }

        return receiverType is { } typed
                && DelegateTypes.IsDelegate(typed, DelegateFacts)
            || DelegateTypes.IsDelegate(method.DeclaringType, DelegateFacts);
    }

    /// <summary>
    /// <c>MethodInfo.Invoke</c> 和 <c>MonoBehaviour.Invoke(string, float)</c> 也叫 Invoke，
    /// 不是委托调用。
    /// </summary>
    private bool IsReflectionOrComponentInvoke(
        SemanticExpression.Call call,
        SemanticExpression receiver)
    {
        var receiverType = TypeKeyOf(TypeOf(receiver)) ?? TypeKeyOf(receiver.Type);
        if (receiverType is { } typed
            && DelegateTypes.IsDelegate(typed, DelegateFacts))
        {
            return false;
        }

        if (IsMethodInfoName(receiverType?.Name))
        {
            return true;
        }

        var declaring = call.Method?.DeclaringType.Name;
        return IsMethodInfoName(declaring)
            || declaring is "MonoBehaviour" or "UnityEngine.MonoBehaviour";
    }

    private static bool IsMethodInfoName(string? name)
    {
        var simple = DelegateInvokeFolding.SimpleTypeName(name);
        return simple is "MethodInfo" or "RuntimeMethodInfo";
    }

    private ExpressionSyntax EmitDelegateReceiver(
        SemanticExpression receiver,
        TypeKey? type)
    {
        // 立即调用的 lambda（`(() => { ... })()`，CS0149）：C# 禁止直接调用无类型 lambda，必须补具体委托类型强转 `((Action)(() => { ... }))()`。
        if (receiver is SemanticExpression.Lambda lambda)
        {
            return SyntaxFactory.ParenthesizedExpression(EmitTypedDelegateLambda(lambda, lambda.DelegateType ?? type));
        }

        if (CanInvokeDirectly(receiver))
        {
            return MemberReceiver(receiver);
        }

        if (type is { } key
            && CSharpTypeRenderer.IsDirectTypeName(key)
            && IsNameableHere(key)
            && NeedsReceiverCast(receiver))
        {
            return ReceiverAs(receiver, key);
        }

        return MemberReceiver(receiver);
    }

    private ExpressionSyntax EmitTypedDelegateLambda(SemanticExpression.Lambda lambda, TypeKey? delegateKey)
    {
        TypeSyntax delegateTypeSyntax;
        if (delegateKey is { } dk
            && CSharpTypeRenderer.IsDirectTypeName(dk)
            && IsNameableHere(dk)
            && !(dk.Namespace == "System" && dk.Name is "Delegate" or "MulticastDelegate" or "Object"))
        {
            delegateTypeSyntax = CSharpTypeRenderer.Render(new TypeConstraint.ManagedReference(dk, lambda.Evidence));
        }
        else
        {
            var hasReturn = !IsVoidLikeLambda(lambda);
            var paramTypes = lambda.Parameters
                .Select(p => CSharpTypeRenderer.RenderStorage(p.Type))
                .ToList();
            if (hasReturn)
            {
                var returnType = TryLambdaReturnType(lambda) is { } rt
                    ? CSharpTypeRenderer.RenderStorage(rt)
                    : SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword));
                paramTypes.Add(returnType);
                delegateTypeSyntax = SyntaxFactory.GenericName(SyntaxFactory.Identifier("System.Func"))
                    .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(SyntaxFactory.SeparatedList(paramTypes)));
            }
            else if (paramTypes.Count == 0)
            {
                delegateTypeSyntax = SyntaxFactory.ParseTypeName("System.Action");
            }
            else
            {
                delegateTypeSyntax = SyntaxFactory.GenericName(SyntaxFactory.Identifier("System.Action"))
                    .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(SyntaxFactory.SeparatedList(paramTypes)));
            }
        }

        var typedParams = lambda.Parameters.Length > 0
            && lambda.Parameters.All(p => p.Type is not TypeConstraint.Unknown and not TypeConstraint.Conflict);
        return SyntaxFactory.CastExpression(
            delegateTypeSyntax,
            SyntaxFactory.ParenthesizedExpression(EmitLambda(lambda, typed: typedParams)));
    }

    private static bool IsVoidLikeLambda(SemanticExpression.Lambda lambda) =>
        TryLambdaReturnType(lambda) is null;

    private static TypeConstraint? TryLambdaReturnType(SemanticExpression.Lambda lambda)
    {
        foreach (var stmt in lambda.BodyStatements)
        {
            if (stmt is SemanticStatement.Return { Value: { } val })
            {
                return val.Type;
            }
        }

        return null;
    }

    private System.Collections.Immutable.ImmutableArray<SemanticExpression> TrimDelegateArguments(
        System.Collections.Immutable.ImmutableArray<SemanticExpression> arguments,
        TypeKey? type)
    {
        if (type is null
            || DelegateInvokeFolding.UserArgumentCount(type.Value, DelegateFacts) is not { } count
            || arguments.Length <= count)
        {
            return arguments;
        }

        return arguments[..count];
    }

    /// <summary>
    /// 非虚基类调用。async 的 <c>n__N</c> 包装、以及 IL2CPP 对 <c>base.M()</c> 的
    /// 直接派发，都是这个形状。
    /// </summary>
    private ExpressionSyntax EmitBaseCall(SemanticExpression.Call call)
    {
        var rawName = call.Method?.Name ?? Tail(call.DisplayName);
        // 基类事件访问器（`base.Ev += h` / `base.Ev -= h`）：不可落入 `this.Ev += h` 导致无限递归。
        if (CSharpNames.EventAccessor(rawName, call.Arguments.Length) is { } eventAccessor)
        {
            return SyntaxFactory.AssignmentExpression(
                eventAccessor.IsAdd ? SyntaxKind.AddAssignmentExpression : SyntaxKind.SubtractAssignmentExpression,
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.BaseExpression(),
                    SyntaxFactory.IdentifierName(eventAccessor.Name)),
                AsDeclared(call, call.Arguments[0], 0));
        }

        // 基类索引器访问器（`base[i]` / `base[i] = v`）。
        if (CSharpNames.IndexerArity(rawName, call.Arguments.Length) is { } arity)
        {
            var indices = SyntaxFactory.BracketedArgumentList(
                SyntaxFactory.SeparatedList(
                    Enumerable.Range(0, arity).Select(index =>
                        SyntaxFactory.Argument(AsDeclared(call, call.Arguments[index], index)))));
            var element = SyntaxFactory.ElementAccessExpression(SyntaxFactory.BaseExpression(), indices);
            return rawName.StartsWith("set_", StringComparison.Ordinal)
                ? SyntaxFactory.AssignmentExpression(
                    SyntaxKind.SimpleAssignmentExpression,
                    element,
                    AsDeclared(call, call.Arguments[^1], call.Arguments.Length - 1))
                : element;
        }

        // 基类属性访问器（`base.Prop` / `base.Prop = v`），避免发射非法 CS0571 `base.get_Prop()`。
        if (rawName.StartsWith("get_", StringComparison.Ordinal) && rawName.Length > 4 && call.Arguments.Length == 0)
        {
            return SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.BaseExpression(),
                SyntaxFactory.IdentifierName(CSharpNames.Identifier(rawName[4..])));
        }

        if (rawName.StartsWith("set_", StringComparison.Ordinal) && rawName.Length > 4 && call.Arguments.Length == 1)
        {
            return SyntaxFactory.AssignmentExpression(
                SyntaxKind.SimpleAssignmentExpression,
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.BaseExpression(),
                    SyntaxFactory.IdentifierName(CSharpNames.Identifier(rawName[4..]))),
                AsDeclared(call, call.Arguments[0], 0));
        }

        var methodName = CSharpNames.MethodIdentifier(rawName, "UnknownCall");
        return SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.BaseExpression(),
                MemberName(methodName, call)),
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                VisibleArguments(call).Select((argument, index) =>
                    EmitArgument(call, argument, index)))));
    }

    /// <summary>
    /// 接收者压根没定型——SSA 把无关类型并到一处时会落成 <c>object</c>，类型推断彻底失败时
    /// 会落成 <c>void</c>（发射成员声明时又被换回 <c>object</c>）。这两种都写不出成员访问：
    /// <c>object</c> 上没有那个成员，<c>void</c> 更没有。转成被调方法的声明类型才写得出来，
    /// 方法名本身已经确定了那个类型。
    ///
    /// 字段接收者不在此列：字段的类型由类壳里那条声明给出，可能比这里看到的具体得多
    /// （<c>car</c> 声明成 <c>Car</c> 时 <c>.car.transform</c> 编得过），硬转成声明类型反而把
    /// 它钉死在基类上。局部就不一样——它的声明类型就是这里看到的这个。
    /// </summary>
    /// <summary>
    /// 调的是基类上的方法，接收者的静态类型那一层却自己声明了同名同形参个数、不覆盖它的方法（<c>Task&lt;T&gt;.GetAwaiter</c> 隐藏
    /// <c>Task.GetAwaiter</c>）：直接写会绑到派生类那个（返回 <c>TaskAwaiter&lt;object&gt;</c>），源码写的是 <c>((Task)tcs.Task).GetAwaiter()</c>。
    /// </summary>
    private bool NeedsHidingCast(SemanticExpression receiver, SemanticExpression.Call call) =>
        call.Method is { } method
        && call.Dispatch is not CallDispatch.Base
        && TypeKeyOf(TypeOf(receiver)) is { } held
        // 按带元数的名字比：SameDefinition 把 Task`1 与 Task 当成同一个定义。
        && !(held.Namespace == method.DeclaringType.Namespace && held.Name == method.DeclaringType.Name)
        && ((_parameterDefaults as IMethodSignatureLookup)?.HiddenBelow(held, method, call.Arguments.Length) == true
            // 接口方法、类只显式实现它：经接口调（`((IStylePropertyAnimations)element).Start(…)`，UIElements ComputedStyle 一百八十多处 CS1501）。
            || (_parameterDefaults as IMethodSignatureLookup)?.OnlyExplicitlyImplemented(held, method, call.Arguments.Length) == true);

    private static TypeKey NarrowedDeclaringType(SemanticExpression receiver, TypeKey declaring)
    {
        if (declaring.Name.Contains('`', StringComparison.Ordinal)
            && declaring.Arguments.IsDefaultOrEmpty)
        {
            if (TypeKeyOf(receiver.Type) is { Arguments.IsDefaultOrEmpty: false } narrowed
                && narrowed.Namespace == declaring.Namespace
                && narrowed.Name == declaring.Name)
            {
                return narrowed;
            }

            // 一维数组 `T[]` 上调未构造的泛型集合接口成员（如 `ParameterInfo[].get_Count()` 声明在 `ICollection`1` 上）：
            // 用数组元素类型实例化该接口，以便 `NeedsDeclaringTypeCast` 正确发射 `((ICollection<ParameterInfo>)arr).Count` 而非触发 CS0019。
            if (TypeKeyOf(receiver.Type) is { } arrayKey
                && ManagedArrayType.RankOf(arrayKey.Name) == 1
                && declaring.Namespace == "System.Collections.Generic"
                && declaring.Name is "ICollection`1" or "IList`1" or "IReadOnlyCollection`1" or "IReadOnlyList`1" or "IEnumerable`1")
            {
                var elemKey = arrayKey with { Name = arrayKey.Name[..^2] };
                return declaring with { GenericArguments = [elemKey] };
            }
        }

        return declaring;
    }

    private bool NeedsDeclaringTypeCast(SemanticExpression receiver, TypeKey declaring)
    {
        if (IsSystemObjectType(declaring))
        {
            return false;
        }

        if (receiver is not SemanticExpression.Field && NeedsReceiverCast(receiver))
        {
            return true;
        }

        // 一维/多维数组对集合接口（ICollection.Count、IList.Add、ICollection<T>.CopyTo 等）采用显式接口实现：
        // 直接写 `arr.Count` 会撞上 `Enumerable.Count` 扩展方法组（CS0019）或报 CS1061，必须补出 `((ICollection)arr).Count`！
        if (TypeKeyOf(TypeOf(receiver)) is { } arrayHeld
            && ManagedArrayType.IsArray(arrayHeld)
            && declaring.Namespace is "System.Collections" or "System.Collections.Generic"
            && declaring.Name.Length >= 2
            && declaring.Name[0] == 'I'
            && char.IsUpper(declaring.Name[1])
            && !(declaring.Name.Contains('`', StringComparison.Ordinal) && declaring.Arguments.IsDefaultOrEmpty)
            && IsNameableHere(declaring))
        {
            return true;
        }

        // 接收者静态声明为基类（如 Serializer），在 `if (serializer is Serializer<T>)` 守卫后直接调用派生类声明的成员（ReadValue）：
        // C# 要求显式向下转型 `((Serializer<T>)serializer).ReadValue(...)`，否则产生 CS1061。
        // 必须验证严格派生关系（held 不可赋给 declaring，且 declaring 可赋给 held），避免嵌套类型名拼写不同时对同一类型发出多余强转（CS0246）。
        return TypeKeyOf(TypeOf(receiver)) is { } held
            && !TypeKey.SameDefinition(held, declaring)
            && !(held.Namespace == declaring.Namespace && held.Name == declaring.Name)
            && !(declaring.Name.Contains('`', StringComparison.Ordinal) && declaring.Arguments.IsDefaultOrEmpty)
            && IsNameableHere(declaring)
            && (_parameterDefaults as IInstanceFieldLookup)?.IsAssignableTo(held, declaring) != true
            && CSharpCoercion.TypeHierarchy?.Invoke(held, declaring) != true
            && ((_parameterDefaults as IInstanceFieldLookup)?.IsAssignableTo(declaring, held) == true
                || CSharpCoercion.TypeHierarchy?.Invoke(declaring, held) == true);
    }

    /// <summary>
    /// 源码是 <c>((E)i).ToString()</c>。接收者在寄存器里是整数，方法却声明在枚举上。
    /// 直接写 <c>i.ToString()</c> 是整数的十进制，不是成员名。
    /// </summary>
    private bool NeedsEnumIntegerCast(SemanticExpression receiver, MethodKey? method) =>
        method is { } key
        && _enums?.IsEnum(key.DeclaringType) == true
        && TypeOf(receiver) is TypeConstraint.Integer { Width: not 1 };

    /// <summary>
    /// 源码是 <c>((ushort)c).ToString("X4")</c>。转换是个空操作，机器码里只剩一次对 <c>UInt16.ToString</c> 的调用，接收者却是 char 变量：
    /// 方法声明在哪个数值类型上就是对哪个调的，写成 <c>c.ToString("X4")</c> 既编不过，换个类型也可能是另一个方法。
    /// </summary>
    private bool NeedsPrimitiveCast(SemanticExpression receiver, MethodKey? method)
    {
        if (method is not { DeclaringType: { Namespace: "System", Name: var declared } })
        {
            return false;
        }

        var bits = declared switch
        {
            "Byte" or "SByte" => 8,
            "Int16" or "UInt16" or "Char" => 16,
            "Int32" or "UInt32" => 32,
            "Int64" or "UInt64" => 64,
            _ => 0
        };
        if (bits == 0)
        {
            return false;
        }

        // 接收者是枚举：源码是 `((int)e).ToString()`（数值），直接写 `e.ToString()` 绑到 Enum.ToString，出来的是成员名——编得过、结果不同。
        // 与上面 NeedsEnumIntegerCast 正好相反的方向。
        if (TypeOf(receiver) is TypeConstraint.Enum
            || TypeOf(receiver) is TypeConstraint.ManagedValue { Type: var held } && _enums?.IsEnum(held) == true)
        {
            return true;
        }

        return TypeOf(receiver) is TypeConstraint.Integer { Width: > 1 } integer
            && (integer.IsCharacter != (declared == "Char")
                || integer.Width != bits
                || integer.Signedness == Signedness.Unsigned && declared[0] != 'U' && declared is not ("Byte" or "Char")
                || integer.Signedness == Signedness.Signed && (declared[0] == 'U' || declared is "Byte" or "Char"));
    }

    private static bool IsSystemObjectType(TypeKey type) =>
        string.Equals(type.Namespace, "System", StringComparison.Ordinal)
        && string.Equals(type.Name, "Object", StringComparison.Ordinal);

    private bool CanInvokeDirectly(SemanticExpression receiver)
    {
        if (receiver is SemanticExpression.Field field && CanEmitFieldDirectly(field))
        {
            return true;
        }

        var type = TypeOf(receiver);
        if (type is TypeConstraint.Float
            || type is TypeConstraint.Integer { Width: > 1 })
        {
            return true;
        }

        // 1 位整数写出来是 bool：bool 变量（形参、局部、字段）与返回 bool 的已解析调用上的实例方法照常调用
        // （`isPrimary.ToString()`、`purchase.Finalized.ToString()`）。
        if (type is TypeConstraint.Integer { Width: 1 }
            && receiver is SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Field
                or SemanticExpression.Call { Method: not null })
        {
            return true;
        }

        // 按引用返回的调用（`ref ComputedStyle computedStyle => ref m_Style`）：C# 里它的结果就是那个变量，直接在上面调实例方法
        // （`elements[i].computedStyle.ApplyPropertyAnimation(…)`，方法收到的 this 正是那个地址，ECMA-334 §9.7 / §12.6.2）。
        // 以前接收者写不出类型，整句退成 CallUnknown("ApplyPropertyAnimation", …)。
        if (type is TypeConstraint.ManagedByRef { Type: { } referent }
            && receiver is SemanticExpression.Call { Method: not null } or SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Field
            && CSharpTypeRenderer.IsDirectTypeName(referent))
        {
            return true;
        }

        return type is TypeConstraint.ManagedValue managed
                && CSharpTypeRenderer.IsDirectTypeName(managed.Type)
            || type is TypeConstraint.Enum enumeration
                && CSharpTypeRenderer.IsDirectTypeName(enumeration.Type)
            || type is TypeConstraint.ManagedReference
                {
                    Type: { } referenceType
                }
                && CSharpTypeRenderer.IsDirectTypeName(referenceType);
    }

    /// <summary>
    /// 接收者只知道是个引用（写出来就是 <c>object</c>）时，能不能靠一次转换把调用写成
    /// <c>((T)x).M()</c>。直接派发到 <c>T::M</c> 就意味着接收者是个 <c>T</c>，而从
    /// <c>object</c> 转到任何类型都是合法 C#——比整句退化成占位调用离源码近得多。
    ///
    /// <c>void</c> 也算：类型推断彻底失败时会落到它上面，发射成员声明时又被换回
    /// <c>object</c>，所以编译器看到的和这里一样是个没有成员的类型。
    /// </summary>
    private bool NeedsReceiverCast(SemanticExpression receiver) =>
        CSharpTypeRenderer.RenderName(TypeOf(receiver)) is "object" or "void";

    /// <summary>
    /// 这个类型名在当前文件里写出来指的是不是它自己。编译器生成的嵌套类型在 script.json 里
    /// 把外层类型放在命名空间位，发射出来就成了一个同名命名空间；此时 <c>(CardsObject)x</c>
    /// 指到的是那个命名空间（CS0118），只能退回占位调用。
    /// </summary>
    private bool IsNameableHere(TypeKey type) =>
        _declaringType?.Namespace is not { Length: > 0 } enclosing
        || !enclosing.Equals(type.FullName, StringComparison.Ordinal)
            && !enclosing.StartsWith(type.FullName + ".", StringComparison.Ordinal);

    private ExpressionSyntax ReceiverAs(SemanticExpression receiver, TypeKey type) =>
        SyntaxFactory.ParenthesizedExpression(
            SyntaxFactory.CastExpression(
                CSharpTypeRenderer.Render(
                    new TypeConstraint.ManagedReference(type, receiver.Evidence)),
                MemberReceiver(receiver)));

    /// <summary>
    /// 完全共享的泛型方法调同类的泛型方法，rgctx 里只有 MethodInfo、说不出 T 是谁（<c>ListenButton&lt;T&gt;(button, action, p)</c>）。
    /// 形参里提到了类型形参时源码本来就不用写实参，由 C# 推断。
    /// 调用带着 usage 说的实例、签名已经按它代换过的也一样：推断不出的那些，代换时已经把实参写到方法键上了
    /// （见 GenericReceiverSignatureTyping.WithUsageInstance），留着裸名字的都是推断得出的。
    /// </summary>
    private static bool HasInferableTypeArguments(SemanticExpression.Call call) =>
        call.Method is { GenericArity: > 0, IsConstructed: false, Name: not (".ctor" or ".cctor") } method
        && CSharpTypeRenderer.IsDirectTypeName(method.DeclaringType)
        && !call.ParameterTypes.IsDefaultOrEmpty
        && (call.ParameterTypes.Any(MentionsTypeParameter) || call.UsageInstance is { IsConstructed: true });

    private static bool MentionsTypeParameter(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => MentionsTypeParameter(key),
        TypeConstraint.ManagedValue { Type: var key } => MentionsTypeParameter(key),
        TypeConstraint.ManagedByRef { Type: { } key } => MentionsTypeParameter(key),
        _ => false
    };

    private static bool MentionsTypeParameter(TypeKey key) =>
        SharedGenericUseFolding.IsTypeParameter(key) || key.Arguments.Any(MentionsTypeParameter);

    private static bool CanEmitMethodDirectly(MethodKey method) =>
        (method.GenericArity == 0 || method.IsConstructed)
        // 构造器不是成员调用：il2cpp 把 `new T(x)` 拆成"先分配对象、再拿它调 .ctor"，
        // 写成 `x._ctor()` 既编不过也不像源码。等把这一对认成 NewObject 再说。
        && method.Name is not (".ctor" or ".cctor")
        && CSharpTypeRenderer.IsDirectTypeName(method.DeclaringType);

    /// <summary>
    /// 方法 inst 已落地时写成 <c>GetComponent&lt;T&gt;</c>。哪个实参写不出直接类型名
    /// 就退回裸名字，不编出 <c>GetComponent&lt;object&gt;</c> 这种假实例化。
    /// script.json 直接在方法名末尾写出的泛型实参（如 <c>GetStorageDataType&lt;Color&gt;</c>）在实参无法从参数推断时
    /// 同样补回类型实参列表，避免省掉后产生 CS0411。
    /// </summary>
    private SimpleNameSyntax MemberName(string member, SemanticExpression.Call call)
    {
        if (call.Method is not { } method)
        {
            return SyntaxFactory.IdentifierName(member);
        }

        if (method.IsConstructed)
        {
            var arguments = method.Arguments
                .Select(argument => QueryTypeArgument(member, argument))
                .ToArray();

            // 真实元数据签名索引确认该方法定义（在该形参个数下）泛型元数为 0 时，绝不可把类型泛型实参误发成方法泛型实参（CS0308）。
            // 无签名索引（单测/脱机）时，带真实 metadata token 且显式标明 GenericArity == 0 的方法同样是非泛型方法。
            var declaredArity = (_parameterDefaults as IMethodSignatureLookup)?.DeclaredGenericArity(method, call.Arguments.Length);
            if (declaredArity == 0
                || (declaredArity is null && method.Token is not null && method.GenericArity == 0))
            {
                return SyntaxFactory.IdentifierName(member);
            }

            // 泛型方法元数据已知泛型元数时，绝不发射与声明元数不匹配的部分类型实参列表（杜绝 CS0305）。
            var expectedArity = declaredArity ?? method.GenericArity;
            if (expectedArity > 0 && arguments.Length != expectedArity)
            {
                return SyntaxFactory.IdentifierName(member);
            }

            // 证明过的实例里 object 就是 object；只有按共享实现反查出来的 object 才可能是擦除。
            // 没有实参的调用（Array.Empty）或含仅出现在返回类型上的泛型形参（无法从调用实参推断，如 LinqExtensions.Convert<T, U>(item)），
            // 裸名字必定触发 CS0411，必须保留类型实参列表！
            var visibleCountForConstructed = VisibleArguments(call).Count();
            var cannotInferFromArgs = call.Arguments.IsDefaultOrEmpty
                || visibleCountForConstructed == 0
                || arguments.Length > visibleCountForConstructed
                || (_parameterDefaults as IMethodSignatureLookup)?.TryGetInferenceSlots(
                    method,
                    call.Arguments.Length,
                    visibleCountForConstructed,
                    out _) == false;
            if (!arguments.All(argument => CanEmitTypeArgument(argument) || (call.GenericArgumentsProven || cannotInferFromArgs) && IsObject(argument)))
            {
                return SyntaxFactory.IdentifierName(member);
            }

            // 完全共享泛型体中转发自身开放类型形参的静态调用（如 `UniTask.WhenAll(tasks.Item1, ...)` / `ApplyTo(getter, setter, ...)`）：
            // 若所有类型实参均为开放形参且可由非空实参完全推断（含嵌套在构造泛型形参如 DOGetter<T> / ABSTweenPlugin<T, T1, T2> 中的类型形参），保持惯用裸名。
            if (call.Receiver is null
                && visibleCountForConstructed > 0
                && arguments.All(SharedGenericUseFolding.IsTypeParameter)
                && (!cannotInferFromArgs
                    || (_parameterDefaults as IMethodSignatureLookup)?.CanInferOpenTypeArguments(
                        method,
                        call.Arguments.Length,
                        visibleCountForConstructed) == true)
                && !VisibleArguments(call).Any(arg =>
                    arg is SemanticExpression.Constant { Value: null }
                        or SemanticExpression.RuntimeIntrinsic { Name: "Default" }))
            {
                return SyntaxFactory.IdentifierName(member);
            }

            return SyntaxFactory.GenericName(member)
                .WithTypeArgumentList(
                    SyntaxFactory.TypeArgumentList(
                        SyntaxFactory.SeparatedList(
                            arguments.Select(argument =>
                                CSharpTypeRenderer.Render(
                                    new TypeConstraint.ManagedReference(
                                        argument,
                                        call.Evidence))))));
        }

        var printed = CSharpTypeRenderer.ParsePrintedMethodArguments(method.Name, method.DeclaringType.Assembly);
        if (printed.IsDefaultOrEmpty)
        {
            return SyntaxFactory.IdentifierName(member);
        }

        var printedArgs = printed
            .Select(argument => QueryTypeArgument(member, argument))
            .ToArray();
        if (!printedArgs.All(argument =>
                CanEmitTypeArgument(argument)
                && argument.Name is not (FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)))
        {
            return SyntaxFactory.IdentifierName(member);
        }

        // 所有类型形参都能从调用实参推断出来的静态调用保持惯用裸名；推断不出来的（如 0 参 `GetStorageDataType<Color>()`）必须写出类型实参。
        var constructed = method with { Name = member, GenericArguments = [.. printedArgs] };
        var visibleCount = VisibleArguments(call).Count();
        if (call.Receiver is null
            && visibleCount > 0
            && (_parameterDefaults as IMethodSignatureLookup)?.TryGetInferenceSlots(
                constructed,
                call.Arguments.Length,
                visibleCount,
                out _) == true)
        {
            return SyntaxFactory.IdentifierName(member);
        }

        return SyntaxFactory.GenericName(member)
            .WithTypeArgumentList(
                SyntaxFactory.TypeArgumentList(
                    SyntaxFactory.SeparatedList(
                        printedArgs.Select(argument =>
                            CSharpTypeRenderer.Render(
                                new TypeConstraint.ManagedReference(
                                    argument,
                                    call.Evidence))))));
    }

    /// <summary>
    /// <c>GetComponents&lt;T&gt;</c> 返回 <c>T[]</c>。T 被收成返回类型时不要写成
    /// <c>GetComponents&lt;object[]&gt;</c>。
    /// </summary>
    private static TypeKey QueryTypeArgument(string member, TypeKey argument)
    {
        if (!SharedGenericUseFolding.IsArrayReturningQuery(member)
            || !argument.Name.EndsWith("[]", StringComparison.Ordinal)
            || argument.Name.Length <= 2)
        {
            return argument;
        }

        return argument with { Name = argument.Name[..^2] };
    }

    private static bool IsObject(TypeKey argument) =>
        argument is { Namespace: "System", Name: "Object", GenericArguments.IsDefaultOrEmpty: true };

    private static bool CanEmitTypeArgument(TypeKey argument)
    {
        if (string.Equals(argument.Namespace, "System", StringComparison.Ordinal)
            && string.Equals(argument.Name, "Object", StringComparison.Ordinal))
        {
            return false;
        }

        var rendered = CSharpTypeRenderer.RenderName(
            new TypeConstraint.ManagedReference(argument, EvidenceSet.Empty));
        return rendered != "object"
            || string.Equals(argument.Name, "Object", StringComparison.Ordinal);
    }

    /// <summary>
    /// 赋值目标（含 <c>++</c> / 复合赋值的左侧）。字段写不映射成只读属性，见
    /// <see cref="CSharpNames.FieldMember"/>；接收者链照常是读。
    /// </summary>
    public ExpressionSyntax EmitStorage(SemanticExpression target) =>
        target is SemanticExpression.Field field
            ? EmitField(field, isWrite: true)
            : Emit(target);

    /// <summary>
    /// 按引用的位置上的表达式写成 C# 的变量（前面加 <c>ref</c> 由调用方写）：字段、数组元素、自己的 ref / out 形参。
    /// 不是变量（一枚算出来的地址）时为 null。
    /// </summary>
    internal ExpressionSyntax? TryEmitVariable(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned] } => TryEmitVariable(returned),
            SemanticExpression.Field field when CanEmitFieldDirectly(field) => EmitField(field, isWrite: true),
            SemanticExpression.ArrayElement element when Emit(element) is ElementAccessExpressionSyntax slot => slot,
            SemanticExpression.Parameter parameter when ByRefParameterAccessFolding.IsByRef(parameter) => Emit(parameter),
            SemanticExpression.Local local when RefLocalBinding.IsRefLocal(local) => Emit(local),
            // 另一次按引用返回的调用：`return ref inner.Get();`、`ref T x = ref list.ElementAt(i);`。
            SemanticExpression.Call call when RefLocalBinding.IsByRefCall(call, out _, out _) => Emit(call),
            _ => null
        };

    private ExpressionSyntax EmitField(SemanticExpression.Field field, bool isWrite = false)
    {
        if (TryEmitArrayLength(field) is { } length)
        {
            return length;
        }

        if (!isWrite && TryEmitEnumValue(field) is { } underlying)
        {
            return underlying;
        }

        if (!CanEmitFieldDirectly(field))
        {
            return EmitGenericIntrinsic(
                field.Type,
                "Invoke",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal($"field.get:{field.Key}")),
                    field.Receiver is null
                        ? SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression)
                        : Emit(field.Receiver)
                ]);
        }

        // System.Linq.EmptyEnumerable<T>.Instance 是 Enumerable.Empty<T>() 内联后的内部类型静态字段，
        // 外部不可访问（CS0103），直接写回公开 API `System.Linq.Enumerable.Empty<T>()`。
        if (field.IsStatic
            && field.Key.Name == "Instance"
            && field.Key.DeclaringType is { Namespace: "System.Linq", Name: var linqOwner, Arguments: [var emptyElement] }
            && linqOwner.StartsWith("EmptyEnumerable", StringComparison.Ordinal))
        {
            return SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.ParseName("System.Linq.Enumerable"),
                    SyntaxFactory.GenericName("Empty")
                        .WithTypeArgumentList(SyntaxFactory.TypeArgumentList(
                            SyntaxFactory.SingletonSeparatedList(
                                CSharpTypeRenderer.RenderTypeArgument(
                                    new TypeConstraint.ManagedReference(emptyElement, field.Evidence)))))));
        }

        var receiver = field.IsStatic || IsTypeInfoStaticReceiver(field)
            ? (ExpressionSyntax)SyntaxFactory.ParseTypeName(
                CSharpTypeRenderer.RenderName(StaticFieldDeclaringType(field.Key.DeclaringType)))
            : field.Receiver is not null
                ? MemberReceiver(field.Receiver)
                : SyntaxFactory.ThisExpression();
        // Nullable<T> 的两个字段访问不到，读它们就是公开的那两个成员（内联的取值器；兼容 CoreCLR `hasValue` 与 Mono `has_value`）。
        if (!isWrite && !field.IsStatic && CSharpTypeRenderer.IsNullable(field.Key.DeclaringType))
        {
            if (field.Key.Name is "hasValue" or "has_value")
            {
                return SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, receiver, SyntaxFactory.IdentifierName("HasValue"));
            }

            if (field.Key.Name == "value")
            {
                return SyntaxFactory.InvocationExpression(
                    SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, receiver, SyntaxFactory.IdentifierName("GetValueOrDefault")));
            }
        }

        // 外部 Unity 结构体的私有后备字段（Plane.m_Normal/m_Distance、Ray.m_Origin/m_Direction）被内联暴露时，
        // 在外部调用点写回对应的公开读写属性（normal/distance、origin/direction），避免 CS0122。
        if (!field.IsStatic
            && TryProjectExternalPrivateField(field.Key.DeclaringType, field.Key.Name) is { } projectedProp)
        {
            return SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                receiver,
                SyntaxFactory.IdentifierName(projectedProp));
        }

        // C# 值类型不可继承：读取属于另一兼容值类型（如 Vector2 隐式转 Vector3 后读 .z）的字段时，
        // 补出目标值类型转换 `((Target)receiver).field`，避免在源结构体上发射不存在的成员（CS1061）。
        if (!isWrite
            && !field.IsStatic
            && !IsTypeInfoStaticReceiver(field)
            && field.Receiver is not null
            && TypeOf(field.Receiver) is TypeConstraint.ManagedValue { Type: var receiverStruct }
            && !TypeKey.SameDefinition(receiverStruct, field.Key.DeclaringType)
            && string.Equals(receiverStruct.Namespace, field.Key.DeclaringType.Namespace, StringComparison.Ordinal)
            && receiverStruct.Name is "Vector2" or "Vector3" or "Vector4"
            && field.Key.DeclaringType.Name is "Vector2" or "Vector3" or "Vector4")
        {
            receiver = SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.CastExpression(
                    SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(field.Key.DeclaringType)),
                    Parenthesized(receiver)));
        }
        // 引用类型 / 泛型类型形参在 `is Derived` 之后寄存器直接复用（如 `D config; if (config is CompositeCollectibleConfig) ... config.collectiblesIds`）：
        // 若接收者静态类型不能赋给字段声明类型（或为未绑定的类型形参），补出下行转换 `((Declaring)receiver).field`（类型形参经 `(object)` 中转），避免 CS1061；
        // 若接收者是声明类型的派生类且派生类用 `new` 隐藏了同名字段，也必须强转为 `((Declaring)receiver).field` 以访问基类字段！
        else if (!field.IsStatic
            && !IsTypeInfoStaticReceiver(field)
            && field.Receiver is not null
            && TypeOf(field.Receiver) is TypeConstraint.ManagedReference { Type: { } receiverRef }
            && !TypeKey.SameDefinition(receiverRef, field.Key.DeclaringType)
            && CSharpCoercion.IsValueType?.Invoke(field.Key.DeclaringType) != true
            && (CSharpCoercion.TypeHierarchy?.Invoke(receiverRef, field.Key.DeclaringType) == false
                || (_parameterDefaults as IMethodSignatureLookup)?.FieldHiddenBelow(receiverRef, field.Key) == true))
        {
            var castOperand = CSharpCoercion.IsUnboundTypeParameter(receiverRef)
                ? SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.CastExpression(
                        SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                        Parenthesized(receiver)))
                : Parenthesized(receiver);
            receiver = SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(new TypeConstraint.ManagedReference(field.Key.DeclaringType, field.Evidence)),
                    castOperand));
        }

        var memberKind = !field.IsStatic
            && !IsTypeInfoStaticReceiver(field)
            && field.Receiver is { Type: TypeConstraint.NativePointer }
            && CSharpTypeRenderer.IsPointer(field.Receiver.Type)
                ? SyntaxKind.PointerMemberAccessExpression
                : SyntaxKind.SimpleMemberAccessExpression;

        return SyntaxFactory.MemberAccessExpression(
            memberKind,
            receiver,
            SyntaxFactory.IdentifierName(
                CSharpNames.FieldMember(
                    field.Key.Name,
                    OwnAccessorField(field) ? _ownerProperty : null,
                    field.Key.DeclaringType,
                    isWrite)));
    }

    private string? TryProjectExternalPrivateField(TypeKey declaringType, string fieldName)
    {
        if (declaringType.Namespace != "UnityEngine"
            || (_declaringType is { } currentType && TypeKey.SameDefinition(currentType, declaringType)))
        {
            return null;
        }

        return (declaringType.Name, fieldName) switch
        {
            ("Plane", "m_Normal") => "normal",
            ("Plane", "m_Distance") => "distance",
            ("Ray", "m_Origin") => "origin",
            ("Ray", "m_Direction") => "direction",
            _ => null
        };
    }

    /// <summary>
    /// 读写的是正在发射的访问器自己那个属性的后备字段：this 上的（含基类声明的——覆写的访问器读基类后备字段，写成属性就递归），
    /// 或本类型的静态后备字段。只有这时才留字段名；别的对象 / 别的类型上同名的自动属性写成属性不会递归
    /// （SlotData.SlotOccupied 里的 <c>slotDef.&lt;SlotOccupied&gt;k__BackingField</c> 就是 <c>slotDef.SlotOccupied</c>）。
    /// </summary>
    private bool OwnAccessorField(SemanticExpression.Field field) =>
        field.IsStatic
            ? _declaringType is { } declaring && TypeKey.SameDefinition(field.Key.DeclaringType, declaring)
            : field.Receiver is null or SemanticExpression.Parameter { Index: -1 };

    /// <summary>
    /// 泛型类体内部经 RGCTX/FGS 访问本类自身的静态字段时，字段键的声明类型往往是开放定义（<c>SingletonAssist`1</c>，无实参）
    /// 或 FGS 占位实例（<c>SingletonAssist&lt;__Il2CppFullySharedGenericType&gt;</c>）。
    /// 直接渲染会被填成 <c>SingletonAssist&lt;object&gt;</c>（既无法被 <see cref="CSharpNameShortener"/> 简写成裸字段，也会触发 CS0029）。
    /// 用宿主类自己的类型形参（<c>T, T1, …</c>）闭合后，既类型正确，也能由命名缩短器自然化简为裸名。
    /// </summary>
    private TypeKey StaticFieldDeclaringType(TypeKey declaring)
    {
        if (_declaringType is { } owner
            && TypeKey.SameDefinition(declaring, owner)
            && (!declaring.IsConstructed || Semantics.FullySharedGenericAbi.IsFullySharedGenericType(declaring))
            && CSharpNames.OpenGenericArity(owner) is var arity and > 0)
        {
            var parameters = ImmutableArray.CreateBuilder<TypeKey>(arity);
            for (var i = 0; i < arity; i++)
            {
                parameters.Add(new TypeKey("", "", i == 0 ? "T" : $"T{i}"));
            }

            return declaring.Definition with { GenericArguments = parameters.MoveToImmutable() };
        }

        return declaring;
    }

    /// <summary>注解：这次 <c>(int)e</c> 读的是枚举 <c>e</c> 的底层值，数据是枚举的类型名（见 <see cref="CSharpCoercion.Apply"/>）。</summary>
    internal const string EnumValueAnnotation = "il2cpp.enum-value";

    /// <summary>这次字段访问是枚举（按 metadata）的 <c>value__</c>：源码里没有这个成员，读它是 <c>(int)e</c>，写它是给 <c>e</c> 整体赋值。</summary>
    /// metadata 里查不到时（泛型类型里嵌套的枚举、引擎程序集的枚举）名字本身就是依据：<c>value__</c> 是 ECMA-335 给枚举定的字段名，别的类型上没有。
    internal bool IsEnumValueField(SemanticExpression.Field field) =>
        field is { IsStatic: false, Key.Name: "value__", Receiver: not null, Type: TypeConstraint.Integer };

    /// <summary>
    /// 枚举的 <c>value__</c> 不是源码里的成员（ECMA-335 II.14.3：编译器给枚举生成的唯一实例字段）：读它就是把这颗枚举值当底层整数用，
    /// 源码写 <c>(int)e</c>（AdsRewardsManager 的 <c>(BombType)array[i].type.value__</c> 是 <c>array[i].type</c>）。挂上注解，
    /// 外层正要转回同一个枚举时 <see cref="CSharpCoercion.Apply"/> 直接写回 <c>e</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitEnumValue(SemanticExpression.Field field)
    {
        // 共享实例的枚举占位（value__ 定成 Int32Enum 之类）：枚举的值就是它自己。
        if (field is { IsStatic: false, Key.Name: "value__", Receiver: { } placeholderOwner } && field.Type is not TypeConstraint.Integer)
        {
            return MemberReceiver(placeholderOwner);
        }

        if (field is not { IsStatic: false, Key.Name: "value__", Receiver: { } receiver }
            || CSharpTypeRenderer.RenderName(field.Type) is not ("int" or "uint" or "long" or "ulong" or "short" or "ushort" or "byte" or "sbyte"))
        {
            return null;
        }

        var enumName = CSharpTypeRenderer.RenderName(new TypeConstraint.ManagedValue(field.Key.DeclaringType, field.Evidence));
        return SyntaxFactory.CastExpression(
                CSharpTypeRenderer.Render(field.Type),
                Parenthesized(MemberReceiver(receiver)))
            .WithAdditionalAnnotations(new SyntaxAnnotation(EnumValueAnnotation, enumName));
    }

    private static bool CanCastArrayElementType(TypeConstraint element) =>
        element switch
        {
            TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum => true,
            TypeConstraint.ManagedReference { Type: { } key } =>
                !string.IsNullOrEmpty(key.Assembly)
                && CSharpTypeRenderer.IsDirectTypeName(key),
            TypeConstraint.ManagedValue { Type: { } key } =>
                !string.IsNullOrEmpty(key.Assembly)
                && CSharpTypeRenderer.IsDirectTypeName(key),
            _ => false
        };

    /// <summary>
    /// 语义层从 64 位 <c>Il2CppArray.max_length@24</c> 合成的 <c>Length</c>。
    /// 接收者声明还是 object 时套数组类型，避免写出编不过的 <c>object.Length</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitArrayLength(SemanticExpression.Field field)
    {
        if (field.Receiver is not { } receiver
            || field.Key.Name != "Length"
            || ManagedArrayType.RankOf(field.Key.DeclaringType.Name) < 1)
        {
            return null;
        }

        ExpressionSyntax emitted;
        // ref 形参读出来的数组（`ref Mesh[] meshes`）按值定型，也是数组。
        if (ManagedArrayType.IsArray(TypeOf(receiver))
            || ManagedArrayType.IsArray(receiver.Type)
            || TypeOf(receiver) is TypeConstraint.ManagedValue { Type: var held } && ManagedArrayType.RankOf(held.Name) >= 1)
        {
            emitted = MemberReceiver(receiver);
        }
        else
        {
            var arrayType = new TypeConstraint.ManagedReference(
                field.Key.DeclaringType,
                field.Evidence);
            var rendered = CSharpTypeRenderer.RenderName(arrayType);
            if (rendered == "object")
            {
                return null;
            }

            emitted = SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(arrayType),
                    EmitOperand(receiver)));
        }

        return SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            emitted,
            SyntaxFactory.IdentifierName("Length"));
    }

    internal static bool CanEmitFieldDirectly(SemanticExpression.Field field) =>
        CSharpTypeRenderer.IsDirectTypeName(field.Key.DeclaringType)
        && (field.IsStatic
            || field.Receiver is null
            || IsTypeInfoStaticReceiver(field)
            || CanEmitFieldReceiver(field.Receiver));

    /// <summary>
    /// TypeInfo 槽当接收者、字段又属于该类型时，源码是 <c>T.Field</c>，
    /// 不是 <c>(typeof(T)).Field</c>。2020–6000 取静态字段都是
    /// <c>klass-&gt;static_fields + off</c>，IR 常把 TypeInfo 留在接收者上。
    /// </summary>
    private static bool IsTypeInfoStaticReceiver(SemanticExpression.Field field)
    {
        if (field.Receiver is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out var assembly,
                out var fullName)
            || FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName)
                is not { } type)
        {
            return false;
        }

        return TypeKey.SameDefinition(type, field.Key.DeclaringType);
    }

    /// <summary>
    /// 嵌套字段的接收者经常还停在 <c>Unknown</c> / leftover 读，但外层
    /// <c>FieldKey</c> 已经是 <c>RedeemData.Status</c>。按接收者类型拒掉会整句
    /// 退化成 <c>field.get</c> 占位。字段键已经定了，接收者能发成就写成成员访问。
    /// </summary>
    private static bool CanEmitFieldReceiver(SemanticExpression receiver) =>
        receiver is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.NewObject
            or SemanticExpression.Call
            or SemanticExpression.ArrayElement
            or SemanticExpression.Unknown
            or SemanticExpression.RuntimeIntrinsic
        || receiver is SemanticExpression.Field nested && CanEmitFieldDirectly(nested)
        || receiver.Type is TypeConstraint.ManagedValue managed
            && CSharpTypeRenderer.IsDirectTypeName(managed.Type)
        || receiver.Type is TypeConstraint.ManagedReference
            {
                Type: { } referenceType
            }
            && CSharpTypeRenderer.IsDirectTypeName(referenceType);

    private ExpressionSyntax MemberReceiver(SemanticExpression expression)
    {
        // new T?(x) 别处写成隐式转换 x（EmitNewObject）；当成员访问的接收者时它得是 T? 本身：
        // `(x - t).Value`、`0f.Value` 编不过，也不是同一个成员。
        if (expression is SemanticExpression.NewObject { Arguments.Length: 1 } created
            && CSharpTypeRenderer.IsNullable(created.ObjectType))
        {
            return SyntaxFactory.ParenthesizedExpression(
                SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.Render(new TypeConstraint.ManagedValue(created.ObjectType, created.Evidence)),
                    Parenthesized(Emit(expression))));
        }

        var emitted = Emit(expression);
        return emitted is IdentifierNameSyntax
                or ThisExpressionSyntax
                or MemberAccessExpressionSyntax
                or InvocationExpressionSyntax
                or ElementAccessExpressionSyntax
                or ObjectCreationExpressionSyntax
                or ParenthesizedExpressionSyntax
            || IsBareReceiverLiteral(emitted)
            ? emitted
            : SyntaxFactory.ParenthesizedExpression(emitted);
    }

    /// <summary>
    /// 不必加括号就能点成员的字面量：字符串、字符，以及不带负号的数（C# 的实数字面量小数点后必须是数字，<c>2.ToString()</c>
    /// 就是对 2 取成员；负数要括号，否则 <c>-1.ToString()</c> 是对 ToString 的结果取负）。源码写 <c>"/\\".ToCharArray()</c>。
    /// </summary>
    private static bool IsBareReceiverLiteral(ExpressionSyntax emitted) =>
        emitted is LiteralExpressionSyntax literal
        && (literal.IsKind(SyntaxKind.StringLiteralExpression)
            || literal.IsKind(SyntaxKind.CharacterLiteralExpression)
            || literal.IsKind(SyntaxKind.NumericLiteralExpression) && !literal.Token.Text.StartsWith('-'));

    /// <summary>
    /// 运算符优先级，数越大结合越紧。括号只在优先级要求时才加：<c>(a) &amp;&amp; (b)</c>、
    /// <c>((float)(x))</c> 这种到处套括号的写法编得过，但一条式子里套三层就没法读了。
    /// </summary>
    private static int Precedence(SyntaxKind kind) => kind switch
    {
        SyntaxKind.MultiplyExpression
            or SyntaxKind.DivideExpression
            or SyntaxKind.ModuloExpression => 12,
        SyntaxKind.AddExpression or SyntaxKind.SubtractExpression => 11,
        SyntaxKind.LeftShiftExpression or SyntaxKind.RightShiftExpression or SyntaxKind.UnsignedRightShiftExpression => 10,
        SyntaxKind.LessThanExpression
            or SyntaxKind.LessThanOrEqualExpression
            or SyntaxKind.GreaterThanExpression
            or SyntaxKind.GreaterThanOrEqualExpression
            or SyntaxKind.AsExpression
            or SyntaxKind.IsExpression => 9,
        SyntaxKind.EqualsExpression or SyntaxKind.NotEqualsExpression => 8,
        SyntaxKind.BitwiseAndExpression => 7,
        SyntaxKind.ExclusiveOrExpression => 6,
        SyntaxKind.BitwiseOrExpression => 5,
        SyntaxKind.LogicalAndExpression => 4,
        SyntaxKind.LogicalOrExpression => 3,
        SyntaxKind.CoalesceExpression => 2,
        SyntaxKind.ConditionalExpression => 1,
        SyntaxKind.CastExpression => 13,
        _ => 14
    };

    /// <summary>已发射表达式自身的优先级。</summary>
    private static int Precedence(ExpressionSyntax expression) => expression switch
    {
        BinaryExpressionSyntax binary => Precedence(binary.Kind()),
        IsPatternExpressionSyntax => 9,
        SwitchExpressionSyntax => 12,
        ConditionalExpressionSyntax => 1,
        AssignmentExpressionSyntax or LambdaExpressionSyntax or ThrowExpressionSyntax => 0,
        PrefixUnaryExpressionSyntax or CastExpressionSyntax or AwaitExpressionSyntax => 13,
        _ => 14
    };

    /// <summary>短路运算是结合的，右侧同优先级时不必加括号：<c>a &amp;&amp; b &amp;&amp; c</c>。</summary>
    private static bool IsAssociative(SyntaxKind kind) =>
        kind is SyntaxKind.LogicalAndExpression or SyntaxKind.LogicalOrExpression;

    private ExpressionSyntax EmitOperand(SemanticExpression expression) =>
        EmitOperand(expression, SyntaxKind.None, isRight: false);

    /// <summary>已发射的操作数按父运算的优先级加括号（右侧同优先级、父运算不结合时也加：<c>a - (b - c)</c>）。</summary>
    private static ExpressionSyntax OperandOf(ExpressionSyntax emitted, SyntaxKind parent, bool isRight) =>
        NeedsParentheses(emitted, parent, isRight)
            ? SyntaxFactory.ParenthesizedExpression(emitted)
            : emitted;

    /// <summary>
    /// 操作数要不要加括号：优先级不够（右侧同优先级、父运算不结合时也要），或者是位运算里套着另一种位运算 / 移位——
    /// <c>(flags &amp; -2) | bit</c>、<c>(count &lt;&lt; 2) | 2</c> 不加括号也对，但源码和读的人都按括号来分组。
    /// </summary>
    private static bool NeedsParentheses(ExpressionSyntax emitted, SyntaxKind parent, bool isRight)
    {
        var required = Precedence(parent);
        var actual = Precedence(emitted);
        return actual < required
            || actual == required && isRight && !IsAssociative(parent)
            || parent is SyntaxKind.BitwiseAndExpression or SyntaxKind.BitwiseOrExpression or SyntaxKind.ExclusiveOrExpression
                && emitted is BinaryExpressionSyntax inner
                && inner.Kind() != parent
                && inner.Kind() is SyntaxKind.BitwiseAndExpression or SyntaxKind.BitwiseOrExpression or SyntaxKind.ExclusiveOrExpression
                    or SyntaxKind.LeftShiftExpression or SyntaxKind.RightShiftExpression;
    }

    private ExpressionSyntax EmitOperand(
        SemanticExpression expression,
        SyntaxKind parent,
        bool isRight)
    {
        // 算术里的 `!x`（x 不是 bool）取的是 0/1 这个整数，写成比较式会变成 int 加 bool。
        var emitted = IsArithmetic(parent)
            && expression is SemanticExpression.Unary { Operator: "!" } negated
            && !IsBooleanValued(negated.Operand)
            && TypeOf(negated) is TypeConstraint.Integer { Width: > 1 }
                ? SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.ConditionalExpression(
                        Emit(expression),
                        SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(1)),
                        SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0))))
                : Emit(expression);
        return OperandOf(emitted, parent, isRight);
    }

    private static bool IsArithmetic(SyntaxKind kind) =>
        kind is SyntaxKind.AddExpression
            or SyntaxKind.SubtractExpression
            or SyntaxKind.MultiplyExpression
            or SyntaxKind.DivideExpression
            or SyntaxKind.ModuloExpression
            or SyntaxKind.LeftShiftExpression
            or SyntaxKind.RightShiftExpression
            or SyntaxKind.BitwiseAndExpression
            or SyntaxKind.BitwiseOrExpression
            or SyntaxKind.ExclusiveOrExpression;

    private bool MethodExposesAnonymousType(TypeKey anonymousType)
    {
        if (LambdaDepth > 0)
        {
            return true;
        }

        foreach (var localType in _localTypes.Values)
        {
            if (ConstraintMentionsTypeDefinition(localType, anonymousType))
            {
                return true;
            }
        }

        return false;
    }

    private static bool ConstraintMentionsTypeDefinition(TypeConstraint type, TypeKey target) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } r } => TypeKeyMentionsDefinition(r, target),
        TypeConstraint.ManagedValue { Type: var v } => TypeKeyMentionsDefinition(v, target),
        TypeConstraint.ManagedByRef { Type: { } b } => TypeKeyMentionsDefinition(b, target),
        _ => false
    };

    private static bool TypeKeyMentionsDefinition(TypeKey key, TypeKey target) =>
        TypeKey.SameDefinition(key, target)
        || (!key.Arguments.IsDefaultOrEmpty && key.Arguments.Any(arg => TypeKeyMentionsDefinition(arg, target)));

    private ExpressionSyntax EmitNewObject(SemanticExpression.NewObject creation)
    {
        if (TryEmitDelegateMethodGroup(creation) is { } methodGroup)
        {
            return methodGroup;
        }

        if (TryEmitCollectionInitializer(creation) is { } collection)
        {
            return collection;
        }

        // C# 匿名类型（`new <>f__AnonymousTypeN<...>(a, b)`）仅当方法内部局部/lambda 签名未按具名外壳类 `__f__AnonymousTypeN<...>`
        // 引用它时才还原为 `new { prop1 = a, prop2 = b }`；否则（如 LINQ lambda 返回 `Func<..., __f__AnonymousType0<...>>`）
        // 必须按具名外壳构造，避免匿名类型与具名类不兼容导致的 CS0029 / CS1662！
        if (creation.Members.IsDefaultOrEmpty
            && creation.CollectionItems.IsDefaultOrEmpty
            && CSharpNames.IsAnonymousTypeName(creation.ObjectType.Name)
            && !MethodExposesAnonymousType(creation.ObjectType)
            && CSharpNames.AnonymousTypeProperties?.Invoke(creation.ObjectType, creation.Arguments.Length) is { IsDefaultOrEmpty: false } anonProps
            && anonProps.Length == creation.Arguments.Length)
        {
            var declarators = new List<AnonymousObjectMemberDeclaratorSyntax>(anonProps.Length);
            var canUseAnonymous = true;
            for (var i = 0; i < anonProps.Length; i++)
            {
                var propIdent = CSharpNames.Identifier(anonProps[i], $"item{i}");
                var arg = creation.Arguments[i];
                if (arg is SemanticExpression.Lambda)
                {
                    canUseAnonymous = false;
                    break;
                }

                var argExpr = Emit(arg);
                // CS0828：匿名类型属性不允许直接赋无类型 `null`，按构造实参类型补强转 `(T)null`。
                if (argExpr.IsKind(SyntaxKind.NullLiteralExpression))
                {
                    var nullTarget = !creation.ParameterTypes.IsDefault && i < creation.ParameterTypes.Length
                        ? creation.ParameterTypes[i]
                        : !creation.ObjectType.Arguments.IsDefault && i < creation.ObjectType.Arguments.Length
                            ? new TypeConstraint.ManagedReference(creation.ObjectType.Arguments[i], creation.Evidence)
                            : new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Object"), creation.Evidence);
                    argExpr = SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(nullTarget), argExpr);
                }

                declarators.Add(SyntaxFactory.AnonymousObjectMemberDeclarator(
                    SyntaxFactory.NameEquals(SyntaxFactory.IdentifierName(propIdent)),
                    argExpr));
            }

            if (canUseAnonymous)
            {
                return SyntaxFactory.AnonymousObjectCreationExpression(SyntaxFactory.SeparatedList(declarators));
            }
        }

        // 对象初始化器 new T { a = x, b = y }：按成员类型写字面量。
        if (!creation.Members.IsDefault
            && creation.Members.Length == creation.Arguments.Length
            && CSharpTypeRenderer.IsDirectTypeName(creation.ObjectType))
        {
            var members = creation.Members.Select((member, index) => (ExpressionSyntax)SyntaxFactory.AssignmentExpression(
                SyntaxKind.SimpleAssignmentExpression,
                SyntaxFactory.IdentifierName(
                    TryProjectExternalPrivateField(member.DeclaringType, member.Name)
                    ?? CSharpNames.FieldMember(member.Name, _ownerProperty, member.DeclaringType, isWrite: true)),
                creation.ParameterTypes.IsDefaultOrEmpty || index >= creation.ParameterTypes.Length
                    ? Emit(creation.Arguments[index])
                    : InitializerMember(creation.ParameterTypes[index], creation.Arguments[index], index, creation.ParameterTypes)));
            var created = SyntaxFactory.ObjectCreationExpression(
                CSharpTypeRenderer.Render(new TypeConstraint.ManagedReference(creation.ObjectType, creation.Evidence)));
            return creation.Members.Length == 0
                ? created.WithArgumentList(SyntaxFactory.ArgumentList())
                : created.WithInitializer(SyntaxFactory.InitializerExpression(
                    SyntaxKind.ObjectInitializerExpression,
                    SyntaxFactory.SeparatedList(members)));
        }

        // 实参已经是 T 且其余实参均为占位/未知残渣时才是拼包残渣，写那颗实参；
        // 若后续实参含真实表达式（如修改结构体字段后重建 `new CustomMissionPlane(plane.prefabID, loadoutID, plane.level)`），绝不能静默丢弃后续实参。
        if (creation.Type is TypeConstraint.ManagedValue
            && creation.Arguments.Length > 0
            && TypeKeyOf(creation.Arguments[0].Type) is { } actual
            && TypeKey.SameDefinition(actual, creation.ObjectType)
            && creation.Arguments.Skip(1).All(arg => arg is SemanticExpression.Unknown)
            && !(creation.Members.IsDefault
                && !creation.ParameterTypes.IsDefaultOrEmpty
                && TypeKeyOf(creation.ParameterTypes[0]) is { } declared
                && TypeKey.SameDefinition(declared, creation.ObjectType)))
        {
            return Emit(creation.Arguments[0]);
        }

        // new Nullable<T>(x) 在 C# 里就是隐式的 T → T?，源码不会写构造。x 是 cset 出来的 bool、T 是数值 / 枚举时，那层
        // bool → T 本身得写出来（BoolExtensions.ToInt 的 <c>value.Value ? 1 : 0</c>），省掉就成了 bool → int?，编不过。
        if (creation.Arguments.Length == 1 && CSharpTypeRenderer.IsNullable(creation.ObjectType))
        {
            // 可空枚举用整数常量构造（`new TimerStatus?(2)`）：常量按枚举定型写成成员名。int → E? 没有隐式转换，
            // 照原样写成 `2` 编不过（导出只能补成 `(TimerStatus?)2`）。
            // 常量也可能按共享实例的枚举占位定型（被调的是 `Nullable<Int32Enum>..ctor`）：占位只说宽度，值按这里的枚举写。
            if (NullableInner(creation.ObjectType, creation.Evidence) is { } enumeration
                && IsEnumLike(enumeration)
                && creation.Arguments[0] is SemanticExpression.Constant constant
                && (constant.Type is TypeConstraint.Integer || IsSharedEnumPlaceholder(constant.Type)))
            {
                return Emit(constant with { Type = enumeration });
            }

            // 不是常量的整数实参同理（共享实例里按占位枚举算出来的 `num`）：先转成枚举，E → E? 才是隐式的。
            // 这颗构造已经按接它的声明定成闭合实例时外面不会再补 `(E?)`，原样写 `num` 编不过。
            if (NullableInner(creation.ObjectType, creation.Evidence) is { } element && IsEnumLike(element))
            {
                return AsDeclared([element], creation.Arguments[0], 0);
            }

            if (NullableInner(creation.ObjectType, creation.Evidence) is { } inner)
            {
                if (TryEmitBooleanAs(creation.Arguments[0], inner) is { } chosen)
                {
                    return chosen;
                }

                // 实参类型比 T 更宽（如 `new byte?(intVar)`）或不同数值类型（`new double?(5)`）：必须按 T 强制转换，否则 CS0266 或装箱错类型。
                var argType = TypeOf(creation.Arguments[0]);
                var argName = CSharpTypeRenderer.RenderName(argType);
                var innerName = CSharpTypeRenderer.RenderName(inner);
                if (argName != innerName && !CSharpCoercion.IsImplicitNumeric(argName, innerName))
                {
                    return AsDeclared([inner], creation.Arguments[0], 0);
                }
            }

            return Emit(creation.Arguments[0]);
        }

        // 枚举没有用户构造。TypeInfo + ABI 残留被收成 new E(live-in, …)
        // 时，这里按装箱载荷写成员，避免发一句编不过的 new。
        if (TryEmitBoxedEnum(creation) is { } boxed)
        {
            return boxed;
        }

        return !CSharpTypeRenderer.IsDirectTypeName(creation.ObjectType)
            ? EmitGenericIntrinsic(
                creation.Type,
                "Invoke",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal($"object.new:{creation.ObjectType}")),
                    .. creation.Arguments.Select(Emit)
                ])
            : SyntaxFactory.ObjectCreationExpression(
                    CSharpTypeRenderer.Render(
                        new TypeConstraint.ManagedReference(
                            creation.ObjectType,
                            creation.Evidence)))
                .WithArgumentList(
                    !creation.ParameterTypes.IsDefaultOrEmpty && creation.ParameterTypes.Length == creation.Arguments.Length
                        ? ConstructorArguments(creation, ClosedParameters(creation))
                        : Arguments(creation.Arguments));
    }

    private ArgumentListSyntax ConstructorArguments(SemanticExpression.NewObject creation, ImmutableArray<TypeConstraint> parameters)
    {
        var ctorKey = new MethodKey(creation.ObjectType, ".ctor");
        return SyntaxFactory.ArgumentList(
            SyntaxFactory.SeparatedList(
                creation.Arguments.Select((argument, index) =>
                {
                    if (parameters[index] is TypeConstraint.ManagedByRef byRef)
                    {
                        if (byRef.Direction == ByRefDirection.In)
                        {
                            TypeConstraint inTarget = byRef.Type is not { } inKey
                                ? argument.Type
                                : TypeOf(argument) is TypeConstraint.ManagedReference { Type: { } argRef } && TypeKey.SameDefinition(argRef, inKey)
                                    ? TypeOf(argument)
                                    : inKey is { Namespace: "System", Name: "String" or "Object" }
                                        ? new TypeConstraint.ManagedReference(inKey, byRef.Evidence)
                                        : new TypeConstraint.ManagedValue(inKey, byRef.Evidence);
                            return SyntaxFactory.Argument(AsDeclared(parameters.SetItem(index, inTarget), argument, index));
                        }

                        if (byRef.Direction == ByRefDirection.Out
                            && argument is SemanticExpression.Local outLocal
                            && Declares(outLocal))
                        {
                            return SyntaxFactory.Argument(
                                SyntaxFactory.DeclarationExpression(
                                    CSharpTypeRenderer.RenderStorage(TypeOf(outLocal)),
                                    SyntaxFactory.SingleVariableDesignation(SyntaxFactory.Identifier(_names.Local(outLocal)))))
                                .WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.OutKeyword));
                        }

                        return SyntaxFactory.Argument(Emit(argument))
                            .WithRefKindKeyword(SyntaxFactory.Token(ByRefKeyword(byRef.Direction)));
                    }

                    if (_parameterDefaults is IMethodSignatureLookup signatures
                        && signatures.HasOverloadAt(ctorKey, index)
                        && !signatures.IsUniformParameter(ctorKey, index, parameters[index])
                        && ContestedArgument(ctorKey, index, creation.Arguments.Length, argument, parameters[index]) is { } disambiguated)
                    {
                        return SyntaxFactory.Argument(disambiguated);
                    }

                    return SyntaxFactory.Argument(LongLiteralIn(ctorKey, parameters[index], argument, index, creation.Arguments.Length) is { } narrow
                        ? Emit(narrow)
                        // 寄存器里定不出类型的引用（object）接到具体的形参上：源码有过一次转换（as / 强转被内联成了不查的读）。
                        : IsScalarParameter(parameters[index]) || IsZeroConstant(argument) || parameters[index] is TypeConstraint.ManagedReference && IsObjectDeclared(TypeOf(argument))
                            ? AsDeclared(parameters, argument, index)
                            : Emit(argument));
                })));
    }

    /// <summary>
    /// 构造泛型类型的构造形参还写着类型形参占位（T、T1…按位置），或共享实例的枚举占位（<c>Int32Enum</c>）：这个实例上它就是对应的实参
    /// （<c>new Tuple&lt;RewardStatus, …&gt;(RewardStatus.X, …)</c>）。枚举占位要实参里只有一个枚举才定得下来。
    /// </summary>
    /// <summary>
    /// 构造形参表里光秃的类型形参有两种来历，写法一样：被构造类型自己的占位（T、T1…按位置，要换成这个实例的实参），或者调用点已经按实例
    /// 代换过、落在宿主作用域里的类型形参（共享泛型体里 <c>new ValueTuple&lt;int, T, T1, T2&gt;(2, default, default, result)</c> 的形参表是
    /// <c>(int, T, T1, T2)</c>）。后一种再按位置换一遍就错了位：<c>T</c> 换成了 <c>int</c>，<c>default(T)</c> 写成 <c>0</c>。
    /// 拿实参自己的类型作证：两种读法给出不同类型的那几格里，实参的类型和「不换」对得上、没有一格和「换」对得上，就是已经代换过的。
    /// </summary>
    private ImmutableArray<TypeConstraint> ClosedParameters(SemanticExpression.NewObject creation)
    {
        var closed = creation.ParameterTypes
            .Select(parameter => ClosedParameter(parameter, creation.ObjectType, creation.Evidence))
            .ToImmutableArray();
        var inScope = false;
        for (var index = 0; index < closed.Length; index++)
        {
            if (TypeKeyOf(creation.ParameterTypes[index]) is not { } written
                || TypeConstraintShape.Same(creation.ParameterTypes[index], closed[index]))
            {
                continue;
            }

            var argType = creation.Arguments[index].Type;
            if (TypeKeyOf(closed[index]) is { } replaced)
            {
                if (TypeKeyOf(argType) is { } actual)
                {
                    if (actual == replaced)
                    {
                        return closed;
                    }

                    inScope |= actual == written;
                }
            }
            else
            {
                // closed[index] 是基元类型（bool / int / float 等，TypeKeyOf 为 null）：
                // 实参本身已与该基元同形时，说明参数表仍是未代换的模板占位；
                // 实参类型就是 written（宿主作用域内的类型形参 T，如 `new ValueTuple<bool, T>(false, result)` 第 2 参），
                // 说明参数表早已按实例代换过，绝不可再按第 0 位替换成 bool（否则 result 被强转成 `result != null`）。
                if (TypeConstraintShape.Same(argType, closed[index]))
                {
                    return closed;
                }

                if (TypeKeyOf(argType) is { } actual && actual == written)
                {
                    inScope = true;
                }
            }
        }

        return inScope ? creation.ParameterTypes : closed;
    }

    private TypeConstraint ClosedParameter(TypeConstraint parameter, TypeKey owner, EvidenceSet evidence)
    {
        if (parameter is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: var shared } }
            && shared.EndsWith("Enum", StringComparison.Ordinal)
            && !owner.Arguments.IsDefaultOrEmpty
            && owner.Arguments.Where(argument => _enums?.IsEnum(argument) == true).ToArray() is [var only])
        {
            return new TypeConstraint.ManagedValue(only, evidence);
        }

        var placeholder = parameter switch
        {
            TypeConstraint.ManagedReference { Type: { Assembly: "" or null, Namespace: "" or null, Name: var name } } => name,
            TypeConstraint.ManagedValue { Type: { Assembly: "" or null, Namespace: "" or null, Name: var name } } => name,
            _ => null
        };
        if (placeholder is null || placeholder.Length == 0 || placeholder[0] != 'T' || owner.Arguments.IsDefaultOrEmpty)
        {
            return parameter;
        }

        var slot = placeholder.Length == 1 ? 0 : int.TryParse(placeholder.AsSpan(1), out var number) ? number : -1;
        return slot >= 0 && slot < owner.Arguments.Length ? ValueOf(owner.Arguments[slot], evidence) : parameter;
    }

    /// <summary>
    /// 集合初始化器 <c>new T(…) { a, { b, c } }</c>（<see cref="SemanticExpression.NewObject.CollectionItems"/>）：构造实参在前，
    /// 各项的实参依次接在后面。构造部分照普通的 new 写（没有构造实参时省掉括号，源码的写法）；每一项照对应那次 Add 调用的实参写，
    /// 一个实参写成元素本身，多个写成 <c>{ k, v }</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitCollectionInitializer(SemanticExpression.NewObject creation)
    {
        if (creation.CollectionItems.IsDefaultOrEmpty
            || creation.CollectionItems.Sum(item => item.Arity) is var itemArguments && itemArguments > creation.Arguments.Length)
        {
            return null;
        }

        var constructorArguments = creation.Arguments.Length - itemArguments;
        var types = creation.ParameterTypes.IsDefault ? [] : creation.ParameterTypes;
        if (EmitNewObject(creation with
            {
                Arguments = creation.Arguments[..constructorArguments],
                ParameterTypes = types.Length >= constructorArguments ? types[..constructorArguments] : default,
                CollectionItems = default
            }) is not ObjectCreationExpressionSyntax created)
        {
            return null;
        }

        var items = new List<ExpressionSyntax>();
        var at = constructorArguments;
        foreach (var item in creation.CollectionItems)
        {
            var add = new SemanticExpression.Call(
                item.Method,
                "Add",
                null,
                creation.Arguments.Slice(at, item.Arity),
                CallDispatch.Virtual,
                new TypeConstraint.Unknown(creation.Evidence),
                creation.Evidence,
                types.Length >= at + item.Arity ? types.Slice(at, item.Arity) : default);
            var values = add.Arguments.Select((argument, index) => EmitArgument(add, argument, index).Expression).ToList();
            items.Add(values.Count == 1
                ? values[0]
                : SyntaxFactory.InitializerExpression(SyntaxKind.ComplexElementInitializerExpression, SyntaxFactory.SeparatedList(values)));
            at += item.Arity;
        }

        return (constructorArguments == 0 ? created.WithArgumentList(null) : created)
            .WithInitializer(SyntaxFactory.InitializerExpression(SyntaxKind.CollectionInitializerExpression, SyntaxFactory.SeparatedList(items)));
    }

    /// <summary>
    /// 构造器形参里按声明类型写实参的那几种：数值、bool、枚举。构造器签名是按 arity 从 metadata 取的
    /// 未代换那一份，引用 / 泛型形参（<c>List&lt;T&gt;(IEnumerable&lt;T&gt;)</c> 擦成 <c>IEnumerable&lt;object&gt;</c>）
    /// 照它强转只会改坏重载，结构体形参也没有可改写的字面量，这些照旧原样写。
    /// </summary>
    private bool IsScalarParameter(TypeConstraint parameter) =>
        parameter is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
        || parameter is TypeConstraint.ManagedValue { Type: { } type } && _enums?.IsEnum(type) == true;

    /// <summary>
    /// 枚举装箱的载荷：唯一整数字面量，或全是占位时的默认 0。
    /// </summary>
    private ExpressionSyntax? TryEmitBoxedEnum(SemanticExpression.NewObject creation)
    {
        if (_enums?.IsEnum(creation.ObjectType) != true
            || creation.ObjectType.Namespace == "System"
                && creation.ObjectType.Name is "Enum" or "ValueType")
        {
            return null;
        }

        SemanticExpression? payload = null;
        foreach (var argument in creation.Arguments)
        {
            if (SemanticAbi.IsPlaceholder(argument)
                || argument is SemanticExpression.Unknown
                || argument.Type is TypeConstraint.Unknown or TypeConstraint.Conflict
                    or TypeConstraint.Float
                || argument is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "Default" or "Uninitialized"
                }
                || !SemanticConstants.TryInt64(argument, out _)
                    && creation.Arguments.Length > 1)
            {
                continue;
            }

            if (payload is not null)
            {
                payload = null;
                break;
            }

            payload = argument;
        }

        var type = new TypeConstraint.Enum(
            creation.ObjectType,
            new TypeConstraint.Integer(32, Signedness.Signed, creation.Evidence),
            creation.Evidence);
        if (payload is null)
        {
            return Emit(new SemanticExpression.Constant(0L, type, creation.Evidence));
        }

        return payload is SemanticExpression.Constant constant
            && CSharpLiteralTyping.Retype(constant, type, _enums) is { } typed
                ? Emit(typed)
                : CSharpCoercion.Apply(Emit(payload), TypeOf(payload), type);
    }

    /// <summary>
    /// <c>new Action(this, metadata.method:Type::OnFoo)</c> 在源码里是方法组
    /// <c>new Action(this.OnFoo)</c>。第二实参按 usage 名还原，不要把 MethodInfo 槽写成 Invoke。
    /// </summary>
    private ExpressionSyntax? TryEmitDelegateMethodGroup(SemanticExpression.NewObject creation)
    {
        // 委托是引用类型：值类型的两参构造（`new Vector2(float.Parse(a), float.Parse(b))`）不是
        // `new D(target, methodPtr)`，第二个实参是普通调用的结果，不是方法组。
        // 对象初始化器（Members 有值）的实参是各成员的值：`new AdNetworkPlatform { certified = c, version = RemoveVersionLastDigit(text) }`
        // 不是 `new D(c, RemoveVersionLastDigit)`。
        // 第二实参是普通的无参调用（不是 metadata.method 用法）时，它也可能真是一次调用：
        // `new AndroidJavaObject("…$Builder", Array.Empty<object>())` 不是 `"…$Builder".Empty`。那种写法只在类型看着是委托时才当方法组。
        if (creation.Type is TypeConstraint.ManagedValue
            || !creation.Members.IsDefault
            || creation.Arguments.Length is not (2 or 3)
            || creation.Arguments.Length == 3 && !IsNullTarget(creation.Arguments[2])
            || !CSharpTypeRenderer.IsDirectTypeName(creation.ObjectType)
            || !TryMethodGroupMember(creation.Arguments[1], out var typeFullName, out var methodName, out var typeArguments)
            || creation.Arguments[1] is SemanticExpression.Call
                && !DelegateTypes.IsDelegate(creation.ObjectType, DelegateFacts))
        {
            return null;
        }

        SimpleNameSyntax method = !typeArguments.IsDefaultOrEmpty
            && typeArguments.All(arg => CSharpTypeRenderer.IsDirectTypeName(arg)
                && !FullySharedGenericAbi.IsFullySharedGenericType(arg))
            ? SyntaxFactory.GenericName(
                SyntaxFactory.Identifier(CSharpNames.Identifier(methodName, "Method")),
                SyntaxFactory.TypeArgumentList(
                    SyntaxFactory.SeparatedList(
                        typeArguments.Select(arg => SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(arg))))))
            : SyntaxFactory.IdentifierName(CSharpNames.Identifier(methodName, "Method"));
        var target = creation.Arguments[0];
        ExpressionSyntax group;
        if (target is SemanticExpression.Parameter { Index: -1 })
        {
            group = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ThisExpression(),
                method);
        }
        else if (IsNullTarget(target))
        {
            group = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseTypeName(CSharpNames.TypeName(typeFullName)),
                method);
        }
        else
        {
            group = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                EmitOperand(target),
                method);
        }

        return group;
    }

    private static bool TryMethodGroupMember(
        SemanticExpression expression,
        out string typeFullName,
        out string methodName,
        out ImmutableArray<TypeKey> typeArguments)
    {
        typeFullName = "";
        methodName = "";
        typeArguments = default;
        if (TryMethodUsage(expression, out typeFullName, out methodName))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { UsageMethod: { } usageMethod })
            {
                if (usageMethod.IsConstructed)
                {
                    typeArguments = usageMethod.Arguments;
                }

                if (usageMethod.DeclaringType.IsConstructed)
                {
                    typeFullName = CSharpTypeRenderer.RenderName(usageMethod.DeclaringType);
                }
            }

            return true;
        }

        // 方法组已经折成命名调用 / 方法指针，不再带 metadata.method: 前缀。方法指针在通用寄存器里，
        // 结果是浮点 / 值类型的调用是真调用（`float.Parse(s)`），不是方法组。
        if (expression is SemanticExpression.Call call
            && call.Type is not (TypeConstraint.Float or TypeConstraint.ManagedValue)
            && (call.Arguments.IsDefaultOrEmpty || call.Arguments.Length <= 1)
            && !string.IsNullOrWhiteSpace(call.Method?.Name ?? Tail(call.DisplayName)))
        {
            var name = call.Method?.Name ?? Tail(call.DisplayName);
            if (name is ".ctor" or "ctor" or "_ctor" or "Invoke" or "BeginInvoke" or "EndInvoke")
            {
                return false;
            }

            methodName = name;
            typeFullName = call.Method is { } key
                ? CSharpTypeRenderer.RenderName(key.DeclaringType)
                : "";
            if (call.Method is { IsConstructed: true } constructed)
            {
                typeArguments = constructed.Arguments;
            }

            return true;
        }

        return false;
    }

    private static bool TryMethodUsage(
        SemanticExpression expression,
        out string typeFullName,
        out string methodName)
    {
        typeFullName = "";
        methodName = "";
        return expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && FactDbVirtualDispatchResolver.TryParseUsageName(
                intrinsic.Name,
                out _,
                out typeFullName,
                out methodName);
    }

    private static bool IsNullTarget(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0U or 0UL };

    private ExpressionSyntax EmitLambda(SemanticExpression.Lambda lambda, bool typed = false)
    {
        var emitted = EmitLambdaCore(lambda, typed);
        return emitted is ParenthesizedLambdaExpressionSyntax parenthesized && ContainsOwnAwait(parenthesized)
            ? parenthesized.WithAsyncKeyword(SyntaxFactory.Token(SyntaxKind.AsyncKeyword))
            : emitted;
    }

    /// <summary>lambda 体里本层的 await（不进嵌套的 lambda / 局部函数）：有就是 async lambda。</summary>
    private static bool ContainsOwnAwait(ParenthesizedLambdaExpressionSyntax lambda) =>
        lambda.Body
            .DescendantNodesAndSelf(node =>
                node == lambda.Body
                || node is not LambdaExpressionSyntax
                    and not AnonymousMethodExpressionSyntax
                    and not LocalFunctionStatementSyntax)
            .OfType<AwaitExpressionSyntax>()
            .Any();

    private ExpressionSyntax EmitLambdaCore(SemanticExpression.Lambda lambda, bool typed)
    {
        // 委托的形参带 ref / out / in 时，lambda 的形参表必须写出类型和同样的修饰符：隐式类型的形参表不能带修饰符，
        // 不带又对不上委托（ECMA-334 §12.19.3；CS1676）——`(ref Vector2Int r, int v) => r.x = v`，不是 `(r, v) => r.x = v`。
        // 形参表要么全写类型要么全不写，所以整张表都写。
        // 先进入参数作用域再构建形参表：避免未命名形参在头部全写成 "arg"（CS0100）、体里写成 "arg0"（CS0103）以及与外层局部重名（CS0136）。
        using var scope = _names.EnterParameters(lambda.Parameters);
        typed |= lambda.Parameters.Any(parameter => parameter.Type is TypeConstraint.ManagedByRef);
        var parameters = SyntaxFactory.ParameterList(
            SyntaxFactory.SeparatedList(
                lambda.Parameters.Select(parameter =>
                {
                    var declared = SyntaxFactory.Parameter(
                        SyntaxFactory.Identifier(_names.Parameter(parameter)));
                    if (typed && parameter.Type is TypeConstraint.ManagedByRef byRef)
                    {
                        TypeConstraint referent = byRef.Type is { } key
                            ? new TypeConstraint.ManagedValue(key, byRef.Evidence)
                            : new TypeConstraint.Unknown(byRef.Evidence);
                        return declared
                            .WithType(CSharpTypeRenderer.RenderStorage(referent))
                            .AddModifiers(SyntaxFactory.Token(ByRefKeyword(byRef.Direction)));
                    }

                    return typed ? declared.WithType(CSharpTypeRenderer.RenderStorage(parameter.Type)) : declared;
                })));
        if (lambda.StructuredBody is { } structured && LambdaBlockEmitter is { } emitBlock)
        {
            // lambda 体是自己的作用域（C#）：体里声明的局部出了体就不可见。同一段 lambda 在多处展开（编译器把外面的分支复制了）时，
            // 每一处都得各自声明；否则第二处只剩赋值，声明在兄弟作用域里，`x = Uninitialized` 也成了一句残留。
            var enclosing = DeclaredLocals.ToHashSet();
            var block = emitBlock(structured, CSharpEmitter.BodyReturnType(lambda));
            DeclaredLocals.IntersectWith(enclosing);
            if (block.Statements.Count == 1)
            {
                switch (block.Statements[0])
                {
                    case ExpressionStatementSyntax single:
                        return SyntaxFactory.ParenthesizedLambdaExpression(parameters, single.Expression);
                    case ReturnStatementSyntax { Expression: { } returned }:
                        return SyntaxFactory.ParenthesizedLambdaExpression(parameters, returned);
                }
            }

            return SyntaxFactory.ParenthesizedLambdaExpression(parameters, block);
        }

        if (lambda.Body.Length == 1)
        {
            switch (lambda.Body[0])
            {
                case SemanticStatement.Expression expression:
                    return SyntaxFactory.ParenthesizedLambdaExpression(parameters, Emit(expression.Value));
                case SemanticStatement.Return { Value: { } value }:
                    return SyntaxFactory.ParenthesizedLambdaExpression(parameters, Emit(value));
            }
        }

        // 直线体也是独立作用域：恢复 DeclaredLocals 防止局部泄漏到兄弟 lambda。
        var savedLocals = DeclaredLocals.ToHashSet();
        try
        {
            var bodyStatements = lambda.Body.Select(EmitLambdaStatement).ToArray();
            return SyntaxFactory.ParenthesizedLambdaExpression(
                parameters,
                CSharpEmitter.TrimTrailingReturn(SyntaxFactory.Block(bodyStatements)));
        }
        finally
        {
            DeclaredLocals.IntersectWith(savedLocals);
        }
    }

    private StatementSyntax EmitLambdaStatement(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression expression =>
                SyntaxFactory.ExpressionStatement(Emit(expression.Value)),
            SemanticStatement.Return { Value: null } => SyntaxFactory.ReturnStatement(),
            SemanticStatement.Return { Value: { } value } =>
                SyntaxFactory.ReturnStatement(Emit(value)),
            // 首次赋值的局部补声明，并按目标定型做强制转换（与方法体赋值一致）。
            SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal } assign when Declares(targetLocal) =>
                SyntaxFactory.LocalDeclarationStatement(
                    SyntaxFactory.VariableDeclaration(
                        CSharpTypeRenderer.RenderStorage(TypeOf(targetLocal)),
                        SyntaxFactory.SingletonSeparatedList(
                            SyntaxFactory.VariableDeclarator(SyntaxFactory.Identifier(_names.Local(targetLocal)))
                                .WithInitializer(SyntaxFactory.EqualsValueClause(Coerced(assign.Value, TypeOf(targetLocal))))))),
            SemanticStatement.Assign assign =>
                SyntaxFactory.ExpressionStatement(
                    SyntaxFactory.AssignmentExpression(
                        SyntaxKind.SimpleAssignmentExpression,
                        EmitStorage(assign.Target),
                        Coerced(assign.Value, TypeOf(assign.Target)))),
            SemanticStatement.Throw thrown => SyntaxFactory.ThrowStatement(Emit(thrown.Value)),
            SemanticStatement.StoreIntrinsic store =>
                SyntaxFactory.ExpressionStatement(EmitInvokeVoid(store.Name, store.Arguments)),
            _ => SyntaxFactory.EmptyStatement()
        };

    private InvocationExpressionSyntax EmitInvokeVoid(
        string name,
        ImmutableArray<SemanticExpression> arguments)
    {
        var target = SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            SyntaxFactory.IdentifierName("Il2CppIntrinsics"),
            SyntaxFactory.IdentifierName("InvokeVoid"));
        var emitted = new[]
        {
            SyntaxFactory.Argument(
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.StringLiteralExpression,
                    SyntaxFactory.Literal(name)))
        }.Concat(arguments.Select(argument => SyntaxFactory.Argument(EmitResidueArgument(argument))));
        return SyntaxFactory.InvocationExpression(
            target,
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(emitted)));
    }

    private static bool TryDimensionExtents(SemanticExpression.NewArray array, out int[] extents)
    {
        var dimensions = new List<int>(array.Rank);
        long product = 1;
        foreach (var dim in array.Lengths)
        {
            if (!SemanticConstants.TryInt64(dim, out var value) || value is <= 0 or > int.MaxValue)
            {
                extents = [];
                return false;
            }

            dimensions.Add((int)value);
            product *= value;
            if (product > array.Elements.Length)
            {
                extents = [];
                return false;
            }
        }

        if (product != array.Elements.Length)
        {
            extents = [];
            return false;
        }

        extents = [.. dimensions];
        return true;
    }

    private InitializerExpressionSyntax BuildMultiDimensionalInitializer(
        ImmutableArray<SemanticExpression> elements,
        TypeKey elementType,
        int[] extents,
        int dimension,
        int offset)
    {
        var count = extents[dimension];
        if (dimension == extents.Length - 1)
        {
            var leaves = new ExpressionSyntax[count];
            for (var i = 0; i < count; i++)
            {
                leaves[i] = InitializerElement(elements[offset + i], elementType);
            }

            return SyntaxFactory.InitializerExpression(
                SyntaxKind.ArrayInitializerExpression,
                SyntaxFactory.SeparatedList(leaves));
        }

        var stride = 1;
        for (var d = dimension + 1; d < extents.Length; d++)
        {
            stride *= extents[d];
        }

        var groups = new ExpressionSyntax[count];
        for (var i = 0; i < count; i++)
        {
            groups[i] = BuildMultiDimensionalInitializer(elements, elementType, extents, dimension + 1, offset + i * stride);
        }

        return SyntaxFactory.InitializerExpression(
            SyntaxKind.ArrayInitializerExpression,
            SyntaxFactory.SeparatedList(groups));
    }

    private ExpressionSyntax EmitNewArray(SemanticExpression.NewArray array)
    {
        if (!CSharpTypeRenderer.IsDirectTypeName(array.ElementType))
        {
            return EmitGenericIntrinsic(
                array.Type,
                "Invoke",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal($"array.new:{array.ElementType}")),
                    Emit(array.Length)
                ]);
        }

        var element = CSharpTypeRenderer.Render(
            new TypeConstraint.ManagedValue(array.ElementType, array.Evidence));
        if (array.HasInitializer)
        {
            // `new T[] { a, b, c }`：长度由初始化器给出，方括号留空；多维（二维及以上）按行主序依各维长度递归嵌套花括号。
            InitializerExpressionSyntax initializer;
            if (!array.RawByteElements.IsDefaultOrEmpty)
            {
                initializer = SyntaxFactory.InitializerExpression(
                    SyntaxKind.ArrayInitializerExpression,
                    SyntaxFactory.SingletonSeparatedList(CSharpRawByteArrays.PackMarker(array.RawByteElements)));
            }
            else if (array.Rank >= 2 && TryDimensionExtents(array, out var extents))
            {
                initializer = BuildMultiDimensionalInitializer(array.Elements, array.ElementType, extents, 0, 0);
            }
            else
            {
                initializer = SyntaxFactory.InitializerExpression(
                    SyntaxKind.ArrayInitializerExpression,
                    SyntaxFactory.SeparatedList(array.Elements.Select(item => InitializerElement(item, array.ElementType))));
            }

            var omitted = Enumerable.Range(0, array.Rank)
                .Select(_ => (ExpressionSyntax)SyntaxFactory.OmittedArraySizeExpression());
            var emptyRank = SyntaxFactory.ArrayRankSpecifier(SyntaxFactory.SeparatedList(omitted));
            var arrayType = element is ArrayTypeSyntax nestedElement
                ? nestedElement.WithRankSpecifiers(nestedElement.RankSpecifiers.Insert(0, emptyRank))
                : SyntaxFactory.ArrayType(element).WithRankSpecifiers(SyntaxFactory.SingletonList(emptyRank));
            return SyntaxFactory.ArrayCreationExpression(arrayType).WithInitializer(initializer);
        }

        // 多维数组的各维长度写在同一对方括号里：`new T[2, 7]`。
        var length = SyntaxFactory.ArrayRankSpecifier(
            SyntaxFactory.SeparatedList(array.Lengths.Select(Emit)));

        // 元素类型自己就是数组时，长度要排在它的方括号之前：`new T[n][]`。反过来写出的
        // `new T[][n]` 头一对方括号是空的，编译不过。
        return SyntaxFactory.ArrayCreationExpression(
            element is ArrayTypeSyntax nested
                ? nested.WithRankSpecifiers(nested.RankSpecifiers.Insert(0, length))
                : SyntaxFactory.ArrayType(element)
                    .WithRankSpecifiers(SyntaxFactory.SingletonList(length)));
    }

    private ExpressionSyntax EmitIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Name == "Default")
        {
            // 数值与 bool 的 default 就是零字面量（<c>0f</c>、<c>0L</c>、<c>false</c>）。带后缀的字面量在实参位置上选到的重载
            // 与 <c>default(T)</c> 相同；没有后缀的窄整数（short / byte / char）、枚举、结构体、引用照旧写 <c>default(T)</c>。
            object? zero = CSharpTypeRenderer.RenderName(intrinsic.Type) switch
            {
                "float" => 0f,
                "double" => 0.0,
                "int" => 0,
                "long" => 0L,
                "uint" => 0U,
                "ulong" => 0UL,
                "bool" => false,
                _ => null
            };
            // metadata 说是类的引用类型，default 就是 null（<c>UpdateView(null)</c>，不写 <c>(BaseEvent)(default(object))</c>）；
            // 类型形参、说不清或其实是值类型（约束定错了：Keyframe）照旧写 default(T)。
            if (zero is null
                && intrinsic.Type is TypeConstraint.ManagedReference { Type: { } reference }
                && !CSharpCoercion.IsUnboundTypeParameter(reference)
                && CSharpCoercion.IsValueType?.Invoke(reference) == false)
            {
                return SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression);
            }

            return zero is null
                ? SyntaxFactory.DefaultExpression(CSharpTypeRenderer.RenderStorage(intrinsic.Type))
                : CSharpExpressionPrimitives.Constant(new SemanticExpression.Constant(zero, intrinsic.Type, intrinsic.Evidence), _enums);
        }

        // Unity 2021.2–6000 kIl2CppMetadataUsageFieldRva（ldsflda HasFieldRVA 静态字段的数据指针）：
        // 发射全限定 System.Runtime.CompilerServices.Unsafe.AsPointer(ref System.Runtime.CompilerServices.Unsafe.AsRef(in DeclaringType.FieldName))。
        if (intrinsic is { Name: "metadata.field_data", UsageField: { } rvaField })
        {
            var fieldExpr = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                CSharpTypeRenderer.Render(new TypeConstraint.ManagedReference(rvaField.DeclaringType, intrinsic.Evidence)),
                SyntaxFactory.IdentifierName(CSharpNames.Identifier(rvaField.Name)));
            var unsafeType = SyntaxFactory.ParseName("System.Runtime.CompilerServices.Unsafe");
            var inArg = SyntaxFactory.Argument(fieldExpr)
                .WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.InKeyword));
            var asRefCall = SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    unsafeType,
                    SyntaxFactory.IdentifierName("AsRef")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(inArg)));
            var refArg = SyntaxFactory.Argument(asRefCall)
                .WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.RefKeyword));
            return SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    unsafeType,
                    SyntaxFactory.IdentifierName("AsPointer")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(refArg)));
        }

        // ECMA-335 localloc（字节数 → 元素个数）：localloc 的实参始终是字节数，而 C# `stackalloc T[n]` 接收的是元素个数；
        // 按元素字节宽折算元素个数，折不出整除时退回 `(T*)(stackalloc byte[bytes])`，杜绝多分配 sizeof(T) 倍导致栈溢出！
        if (intrinsic is { Name: "stackalloc", Arguments: [var stackAllocLength] })
        {
            if (intrinsic.Type is TypeConstraint.NativePointer { Pointee: { } pointee })
            {
                var elemSize = PointerElementSize(pointee);
                if (elemSize == 1)
                {
                    var rank = SyntaxFactory.ArrayRankSpecifier(
                        SyntaxFactory.SingletonSeparatedList(EmitArrayIndex(stackAllocLength)));
                    return SyntaxFactory.StackAllocArrayCreationExpression(
                        SyntaxFactory.ArrayType(CSharpTypeRenderer.RenderStorage(pointee), SyntaxFactory.SingletonList(rank)));
                }

                if (elemSize is > 1 and var size && ElementCount(stackAllocLength, size) is { } elementCount)
                {
                    var rank = SyntaxFactory.ArrayRankSpecifier(
                        SyntaxFactory.SingletonSeparatedList(elementCount));
                    return SyntaxFactory.StackAllocArrayCreationExpression(
                        SyntaxFactory.ArrayType(CSharpTypeRenderer.RenderStorage(pointee), SyntaxFactory.SingletonList(rank)));
                }

                var byteRank = SyntaxFactory.ArrayRankSpecifier(
                    SyntaxFactory.SingletonSeparatedList(EmitArrayIndex(stackAllocLength)));
                var rawAlloc = SyntaxFactory.StackAllocArrayCreationExpression(
                    SyntaxFactory.ArrayType(
                        SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ByteKeyword)),
                        SyntaxFactory.SingletonList(byteRank)));
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.RenderStorage(intrinsic.Type),
                    SyntaxFactory.ParenthesizedExpression(rawAlloc));
            }

            var lengthRank = SyntaxFactory.ArrayRankSpecifier(
                SyntaxFactory.SingletonSeparatedList(EmitArrayIndex(stackAllocLength)));
            return SyntaxFactory.StackAllocArrayCreationExpression(
                SyntaxFactory.ArrayType(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ByteKeyword)),
                    SyntaxFactory.SingletonList(lengthRank)));
        }

        // il2cpp 浮点 → 整数转换在 ARM 上的 +Inf 哨兵（ssa.select / cselect 都会是）：整个选择就是转换那一臂。
        if (FloatToIntSentinelFold.TryFoldSelect(intrinsic) is { } sentinelArm)
        {
            return Emit(sentinelArm);
        }

        if (TryEmitSelect(intrinsic) is { } selected)
        {
            return selected;
        }

        if (TryEmitMathRoundIntrinsic(intrinsic) is { } rounded)
        {
            return rounded;
        }

        // 源码里的字符串已经是 System.String。il2cpp 再 ldr 一次会被降成
        // load.unknown(s)，写成 Invoke 只是把 GetLocalizedString("ui_…") 读糊。
        if (TryEmitIdentityLoad(intrinsic) is { } loaded)
        {
            return loaded;
        }

        if (TryEmitCaughtLoad(intrinsic) is { } caught)
        {
            return caught;
        }

        if (TryEmitArm64Operator(intrinsic) is { } arm)
        {
            return arm;
        }

        if (NamedCallIntrinsicFolding.TryBind(
                intrinsic.Name,
                intrinsic.Arguments,
                intrinsic.Type,
                intrinsic.Evidence) is { } named)
        {
            return Emit(named);
        }

        // 返回值定型与方法返回类型不一致时留下的转换。C# 里这就是一次强制转换（bool 那侧是
        // 真值判断），照 intrinsic 写出来只是把一次转换藏进不可读的调用里。
        if (intrinsic is { Name: "abi.return_cast", Arguments: [var returned] })
        {
            return CSharpCoercion.Apply(
                Emit(returned),
                TypeOf(returned),
                intrinsic.Type);
        }

        if (TryEmitTypeof(intrinsic) is { } typeOf)
        {
            return typeOf;
        }

        if (TryEmitSizeof(intrinsic) is { } sizeOf)
        {
            return sizeOf;
        }

        if (TryEmitLeftoverConvert(intrinsic) is { } converted)
        {
            return converted;
        }

        if (TryEmitConstLookup(intrinsic) is { } lookup)
        {
            return lookup;
        }

        if (TryEmitMethodInfo(intrinsic) is { } methodInfo)
        {
            return methodInfo;
        }

        if (StructuredCxxPersonality.IsBeginCatch(intrinsic)
            || StructuredCxxPersonality.IsCaughtWrapper(intrinsic)
            || StructuredCxxPersonality.IsCaughtException(intrinsic))
        {
            return SyntaxFactory.IdentifierName("e");
        }

        if (intrinsic.Name == "cselect" && intrinsic.Arguments.Length == 3)
        {
            // `!c ? a : b` 就是 `c ? b : a`（ssa.select 那边见 TryEmitSelect）：csel 按条件码的哪一面选只是寄存器分配的结果。
            var (test, whenTrue, whenFalse) = intrinsic.Arguments[0] is SemanticExpression.Unary { Operator: "!", Operand: var positive }
                && IsBooleanValued(positive)
                    ? (positive, intrinsic.Arguments[2], intrinsic.Arguments[1])
                    : (intrinsic.Arguments[0], intrinsic.Arguments[1], intrinsic.Arguments[2]);
            // 条件写成 C# 得是 bool：定型是整数的局部（比较结果又当 0 / 1 用、声明成 int 的那种）写 `x != 0`，与 TryEmitSelect 同。
            var condition = Parenthesized(IsBooleanValued(test)
                ? Emit(test)
                : CSharpCoercion.Apply(Emit(test), TypeOf(test), new TypeConstraint.Integer(1, Signedness.Unsigned, test.Evidence)));
            if (UnrelatedIntegerArms(whenTrue, whenFalse, intrinsic) is { } common)
            {
                return SyntaxFactory.ConditionalExpression(condition, Parenthesized(Coerced(whenTrue, common)), Parenthesized(Coerced(whenFalse, common)));
            }

            return SyntaxFactory.ConditionalExpression(
                condition,
                Parenthesized(EmitSelectArm(whenTrue, whenFalse, TypeOf(intrinsic))),
                Parenthesized(EmitSelectArm(whenFalse, whenTrue, TypeOf(intrinsic))));
        }

        if (intrinsic.Name == "call.unknown")
        {
            Semantics.UnknownCallCensus.Current?.RecordResidual(intrinsic.Evidence);
        }

        TraceInvoke(intrinsic.Name, intrinsic.Arguments, intrinsic.Evidence);
        return EmitGenericIntrinsic(
            intrinsic.Type,
            "Invoke",
            [
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.StringLiteralExpression,
                    SyntaxFactory.Literal(intrinsic.Name)),
                .. intrinsic.Arguments.Select(EmitResidueArgument)
            ]);
    }

    /// <summary>
    /// 留成 <c>Il2CppIntrinsics</c> 调用的实参：那些形参是 object / long，C# 指针（<c>T*</c>）接不上去（CS1503），按地址写成 <c>(long)p</c>。
    /// </summary>
    internal ExpressionSyntax EmitResidueArgument(SemanticExpression argument) =>
        CSharpTypeRenderer.IsPointer(TypeOf(argument))
            ? SyntaxFactory.CastExpression(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.LongKeyword)), Parenthesized(Emit(argument)))
            : Emit(argument);

    private ExpressionSyntax EmitAwait(SemanticExpression.Await awaitExpression) =>
        SyntaxFactory.AwaitExpression(EmitOperand(awaitExpression.Expression));

    private ExpressionSyntax? TryEmitArm64Operator(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        // 留到发射的位域指令：按 ARM 手册写成移位与掩码。
        if (Arm64BitfieldSemantics.Lower(intrinsic) is { } bitfield)
        {
            return Emit(bitfield);
        }

        if (intrinsic.Name is "arm64.add" or "ptr.add" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "+",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.sub" or "ptr.subtract" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "-",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.mul" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "*",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.and" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "&",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.orr" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "|",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.eor" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "^",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.neg" or "arm64.fneg" && intrinsic.Arguments.Length == 1)
        {
            return Emit(
                new SemanticExpression.Unary(
                    "-",
                    intrinsic.Arguments[0],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.dup" or "arm64.lane_splat" && intrinsic.Arguments.Length == 1)
        {
            return Emit(SplatFloat(intrinsic) ?? intrinsic.Arguments[0]);
        }

        return null;
    }

    /// <summary>
    /// 数组初始化器的一个元素。C# 把每个元素隐式转换到元素类型，结果类型就是元素类型的用户 op_Implicit 是它自己会调的：
    /// <c>new ObscuredInt[] { (ObscuredInt)70, … }</c> 源码写 <c>{ 70, … }</c>（g3 的 ObscuredInt / ObscuredDouble 表上千处）。
    /// 实参按 op_Implicit 的形参类型写：字面量写成那个类型，别的值类型写法须与形参相同——类型正好是那个形参，重载解析选中的就是它。
    /// </summary>
    private ExpressionSyntax InitializerElement(SemanticExpression element, TypeKey elementType) =>
        element is SemanticExpression.Call { DisplayName: "op_Implicit", Arguments: [var operand] } call
        && call.Method is null or { Name: "op_Implicit" }
        && TypeKeyOf(call.Type) is { } produced
        && TypeKey.SameDefinition(produced, elementType)
        && !call.ParameterTypes.IsDefaultOrEmpty
        && (operand is SemanticExpression.Constant
            || CSharpTypeRenderer.RenderName(TypeOf(operand)) == CSharpTypeRenderer.RenderName(call.ParameterTypes[0]))
            ? AsDeclared(call.ParameterTypes, operand, 0)
            // 常数元素按数组的元素类型写（元素存储的立即数常按 32 / 64 位定型）：RTLFixerTool 的 `new char[] { 'ً', … }`
            // 原来写成 `new char[] { 1611, …, 64608L }`，long 接不到 char 上（CS0266）。
            : element is SemanticExpression.Constant constant
                && CSharpLiteralTyping.Retype(constant, ManagedArrayType.ConstraintOf(elementType, constant.Evidence), _enums) is { } typed
                ? Emit(typed)
                : element is not SemanticExpression.Constant
                    && ManagedArrayType.ConstraintOf(elementType, element.Evidence) is TypeConstraint.Integer { Width: < 32 } narrowElement
                    && TypeOf(element) is TypeConstraint.Integer or TypeConstraint.Unknown
                    ? CSharpCoercion.Apply(Emit(element), TypeOf(element), narrowElement)
                    : Emit(element);

    /// <summary>
    /// 对象初始化器的一个成员值（成员赋值，按成员类型写）。清零 / 丢失值的占位按成员类型写 <c>default(T)</c>，
    /// 与赋值句一致——否则占位自带的 object 类型会写成 <c>point = (Vector3)(default(object))</c>。
    /// </summary>
    /// <summary>初始化器里的成员赋值和普通赋值一样：后缀说的正是成员类型时不写（<c>new T { OnlineCount = 0 }</c>）。</summary>
    private ExpressionSyntax InitializerMember(TypeConstraint member, SemanticExpression value, int index, ImmutableArray<TypeConstraint> types) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default" } zero && member is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
            && !CSharpCoercion.BoxesTypeParameterZero(zero.Type, member)
            ? Emit(zero with { Type = member })
            : IsScalarParameter(member)
                ? CSharpLiteralSuffix.PlainFor(AsDeclared(types, value, index), CSharpTypeRenderer.RenderName(member))
                : CSharpCoercion.Apply(Emit(value), TypeOf(value), member);

    /// <summary>
    /// dup Vd.2S/4S, Wn 把通用寄存器的位串原样铺进 lane（ARM64 没有转换）。降层把 lane 定成浮点时，铺进来的整数常数
    /// 是那个 float 的编码：RestoreEnergy(int.MaxValue) 的 2147483648f 是 0x4F000000，按数值转写成 (float)1325400064L 值就错了。
    /// 按 float32 解读不是正规有限值（1、2 这类小整数是非正规位型，NaN）时不认。
    /// </summary>
    private static SemanticExpression.Constant? SplatFloat(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "arm64.dup" or "arm64.lane_splat",
            Arguments: [SemanticExpression.Constant { Type: TypeConstraint.Integer } constant],
            Type: TypeConstraint.Float
        }
        && SemanticConstants.TryInt64(constant, out var raw)
        && LaneFloat(raw) is { } lane
            ? new SemanticExpression.Constant(lane, new TypeConstraint.Float(32, constant.Evidence), constant.Evidence)
            : null;

    /// <summary>
    /// 32 位位串按 float32 解读：±0、±Inf 与正规有限值才给（指数全 0 而非零的非正规位型、NaN 不给）；超出 32 位（符号扩展的负数除外）不给。
    /// </summary>
    private static float? LaneFloat(long raw)
    {
        if (raw is < int.MinValue or > uint.MaxValue)
        {
            return null;
        }

        var bits = unchecked((uint)raw);
        var exponent = (bits >> 23) & 0xFF;
        var mantissa = bits & 0x7FFFFF;
        return exponent == 0 && mantissa != 0 || exponent == 0xFF && mantissa != 0
            ? null
            : BitConverter.UInt32BitsToSingle(bits);
    }

    /// <summary>
    /// 只有方法名、没有 <see cref="MethodKey"/> 的托管调用。源码就是
    /// <c>this.Get(args)</c> / <c>settings = value</c>，不能因为绑定没齐就写成
    /// <c>CallUnknown</c>。libc / memcpy 那些名字不会走到这里。
    /// </summary>
    private ExpressionSyntax? TryEmitUnboundNamedCall(SemanticExpression.Call call)
    {
        if (call.Method is not null
            || !NamedCallIntrinsicFolding.TryBareName(
                call.DisplayName.StartsWith("call.", StringComparison.Ordinal)
                    ? call.DisplayName
                    : "call." + call.DisplayName,
                out var name))
        {
            return null;
        }

        var property = CSharpNames.PropertyOf(name, call.Arguments.Length);
        var member = SyntaxFactory.IdentifierName(
            property ?? CSharpNames.MethodIdentifier(name, "UnknownCall"));
        ExpressionSyntax target;
        if (call.Receiver is { } receiver && CanEmitNamedReceiver(receiver))
        {
            target = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                MemberReceiver(receiver),
                member);
        }
        else if (call.Receiver is null)
        {
            target = member;
        }
        else
        {
            return null;
        }

        if (property is not null)
        {
            return call.Arguments.Length == 0
                ? target
                : SyntaxFactory.AssignmentExpression(
                    SyntaxKind.SimpleAssignmentExpression,
                    target,
                    Emit(call.Arguments[0]));
        }

        return SyntaxFactory.InvocationExpression(
            target,
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                call.Arguments.Select(argument => SyntaxFactory.Argument(Emit(argument))))));
    }

    private bool CanEmitNamedReceiver(SemanticExpression receiver) =>
        CanInvokeDirectly(receiver)
        || receiver is SemanticExpression.Parameter
            or SemanticExpression.Local
            or SemanticExpression.Field
            or SemanticExpression.NewObject
            or SemanticExpression.Call;

    /// <summary>
    /// <c>frintp</c>/<c>frintm</c>/<c>frintn</c> 就是 <c>Math.Ceiling/Floor/Round</c>。
    /// 内联 banker's rounding 没收干净时，至少不要把机器指令名印出来。
    /// </summary>
    private ExpressionSyntax? TryEmitMathRoundIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Arguments.Length != 1)
        {
            return null;
        }

        // fcvtms/u、fcvtps/u、fcvtns/u、fcvtas/u 是"按舍入模式取整再转整数"一条指令；
        // frinta / fcvtas / fcvtau 为 AwayFromZero（不同于默认的 ToEven 银行家舍入），必须显式传 MidpointRounding.AwayFromZero。
        var (method, toInteger, awayFromZero, unsigned) = intrinsic.Name switch
        {
            "arm64.frintp" => ("Ceiling", false, false, false),
            "arm64.frintm" => ("Floor", false, false, false),
            "arm64.frintn" or "arm64.frintx" or "arm64.frinti" or "arm64.frint32x" or "arm64.frint64x" => ("Round", false, false, false),
            "arm64.frinta" => ("Round", false, true, false),
            "arm64.frintz" or "arm64.frint32z" or "arm64.frint64z" => ("Truncate", false, false, false),
            "arm64.fcvtps" => ("Ceiling", true, false, false),
            "arm64.fcvtpu" => ("Ceiling", true, false, true),
            "arm64.fcvtms" => ("Floor", true, false, false),
            "arm64.fcvtmu" => ("Floor", true, false, true),
            "arm64.fcvtns" => ("Round", true, false, false),
            "arm64.fcvtnu" => ("Round", true, false, true),
            "arm64.fcvtas" => ("Round", true, true, false),
            "arm64.fcvtau" => ("Round", true, true, true),
            _ => (null, false, false, false)
        };
        if (method is null)
        {
            return null;
        }

        var args = awayFromZero
            ? SyntaxFactory.SeparatedList(
                [
                    SyntaxFactory.Argument(Emit(intrinsic.Arguments[0])),
                    SyntaxFactory.Argument(
                        SyntaxFactory.MemberAccessExpression(
                            SyntaxKind.SimpleMemberAccessExpression,
                            SyntaxFactory.ParseName("System.MidpointRounding"),
                            SyntaxFactory.IdentifierName("AwayFromZero")))
                ])
            : SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Argument(Emit(intrinsic.Arguments[0])));
        ExpressionSyntax rounded = SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseName("System.Math"),
                SyntaxFactory.IdentifierName(method)))
            .WithArgumentList(SyntaxFactory.ArgumentList(args));
        if (!toInteger)
        {
            // 单精度 float 取整：System.Math.Ceiling/Floor/Round 返回 double，赋回 float 会报 CS0266；补 (float) 兼容 netstandard2.0/2.1。
            return intrinsic.Type is TypeConstraint.Float { Width: 32 }
                || TypeOf(intrinsic.Arguments[0]) is TypeConstraint.Float { Width: 32 } && intrinsic.Type is not TypeConstraint.Float { Width: 64 }
                ? SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.FloatKeyword)),
                    rounded)
                : rounded;
        }

        var isUnsigned = unsigned || intrinsic.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
        var isWide = intrinsic.Type is TypeConstraint.Integer { Width: 64 };
        var integer = (isWide, isUnsigned) switch
        {
            (true, true) => SyntaxKind.ULongKeyword,
            (true, false) => SyntaxKind.LongKeyword,
            (false, true) => SyntaxKind.UIntKeyword,
            (false, false) => SyntaxKind.IntKeyword
        };
        return SyntaxFactory.CastExpression(SyntaxFactory.PredefinedType(SyntaxFactory.Token(integer)), rounded);
    }

    /// <summary>
    /// ARM 把 double 转 int32 时，Inf/NaN 写成 <c>bits == 0x7FF0… ? INT_MIN : (int)x</c>。
    /// C# 里就是 <c>(int)x</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitFloatToIntSentinel(
        SemanticExpression condition,
        SemanticExpression whenTrue,
        SemanticExpression whenFalse)
    {
        if (!FloatToIntSentinel.TryUnwrap(condition, whenTrue, whenFalse, out var value))
        {
            return null;
        }

        return SyntaxFactory.CastExpression(
            SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)),
            Parenthesized(Emit(value)));
    }

    /// <summary>
    /// wrapper 只有偏移 0 的 <c>ex</c>。落地点没被结构化收成 catch 时，
    /// <c>load.unknown(begin_catch)</c> / <c>load(wrapper)</c> 就是刚捕到的异常。
    /// </summary>
    private ExpressionSyntax? TryEmitCaughtLoad(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (!StructuredCxxPersonality.TryOffsetZeroLoad(intrinsic, out var source))
        {
            return null;
        }

        if (StructuredCxxPersonality.IsBeginCatch(source)
            || StructuredCxxPersonality.IsCaughtWrapper(source)
            || StructuredCxxPersonality.IsCaughtException(source))
        {
            return SyntaxFactory.IdentifierName("e");
        }

        return null;
    }

    private ExpressionSyntax? TryEmitIdentityLoad(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic is not
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var source]
            }
            || !IsManagedString(TypeOf(source))
            || !IsManagedString(intrinsic.Type) && intrinsic.Type is not TypeConstraint.Unknown)
        {
            return null;
        }

        return Emit(source);
    }

    /// <summary>
    /// IL 的 <c>ldtoken</c> + <c>GetTypeFromHandle</c> 在 C# 里就是 <c>typeof(T)</c>。
    /// 形参是 <c>RuntimeTypeHandle</c>，按声明转换会写成
    /// <c>(RuntimeTypeHandle)((object)typeof(T))</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitTypeFromHandle(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? Tail(call.DisplayName);
        if (!name.EndsWith("GetTypeFromHandle", StringComparison.Ordinal)
            || call.Arguments.Length != 1)
        {
            return null;
        }

        var inner = Emit(call.Arguments[0]);
        while (true)
        {
            switch (inner)
            {
                case ParenthesizedExpressionSyntax parenthesized:
                    inner = parenthesized.Expression;
                    continue;
                case CastExpressionSyntax cast:
                    inner = cast.Expression;
                    continue;
                case TypeOfExpressionSyntax typeOf:
                    return typeOf;
                default:
                    return null;
            }
        }
    }

    /// <summary>
    /// TypeInfo 槽在源码里就是 <c>typeof(T)</c>。写成
    /// <c>Invoke("metadata.type:…")</c> 既不可读，后面的 isinst / 委托构造也认不出来。
    /// </summary>
    private static ExpressionSyntax? TryEmitTypeof(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (!FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out _,
                out var fullName))
        {
            return null;
        }

        if (fullName == "System.Void")
        {
            return SyntaxFactory.TypeOfExpression(
                SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.VoidKeyword)));
        }

        // 数组后缀不能跟着名字一起做标识符安全化：`T[]` 会变成 `T__`，那不是类型。
        // 剥下来、安全化基名、再拼回去。
        var rank = ManagedArrayType.RankOf(fullName);
        if (rank >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            return SyntaxFactory.TypeOfExpression(
                SyntaxFactory.ParseTypeName(
                    CSharpNames.TypeName(fullName[..^suffix.Length]) + suffix));
        }

        // 名字后面带着实参表（见 TypeofName）：封闭的按实参写（typeof(SortedSet<PathNodeId>)），开放的定义实参位留空（typeof(List<>)）。
        if (TypeofName.TrySplit(fullName, out _, out _))
        {
            return SyntaxFactory.TypeOfExpression(SyntaxFactory.ParseTypeName(TypeofArgument(fullName)));
        }

        return SyntaxFactory.TypeOfExpression(
            SyntaxFactory.ParseTypeName(CSharpNames.TypeName(fullName)));
    }

    /// <summary>typeof 名字里的一个类型（含实参表、数组后缀）写成 C# 类型名；空串是开放的实参位。</summary>
    private static string TypeofArgument(string name)
    {
        if (name.Length == 0)
        {
            return string.Empty;
        }

        if (ManagedArrayType.RankOf(name) is var rank and >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            return TypeofArgument(name[..^suffix.Length]) + suffix;
        }

        return TypeofName.TrySplit(name, out var head, out var arguments)
            ? CSharpNames.GenericTypeName(string.Empty, head, [.. arguments.Select(TypeofArgument)])
            : CSharpTypeRenderer.ManagedName(name);
    }

    /// <summary>
    /// <c>il2cpp_codegen_sizeof</c> 在源码里就是 <c>sizeof(T)</c>。
    /// 2020–6000 都读 klass 上的体积域，发射成 Invoke 只是把开放 T 的体积藏起来。
    /// </summary>
    private ExpressionSyntax? TryEmitSizeof(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Name != "sizeof" || intrinsic.Arguments.Length < 1)
        {
            return null;
        }

        var type = intrinsic.Arguments[0] is SemanticExpression.RuntimeIntrinsic typeInfo
            && TryEmitTypeof(typeInfo) is TypeOfExpressionSyntax typeOf
                ? typeOf.Type
                : CSharpTypeRenderer.RenderStorage(intrinsic.Arguments[0].Type);
        return SyntaxFactory.SizeOfExpression(type);
    }

    /// <summary>
    /// 降层若没吃掉 fcvt 的舍入立即数，会留下 <c>ssa.float_convert(x, mode)</c>。
    /// C# 里就是一次强制转换，mode 不是源码操作数。
    /// </summary>
    private ExpressionSyntax? TryEmitLeftoverConvert(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Arguments.Length < 1)
        {
            return null;
        }

        var name = intrinsic.Name.StartsWith("ssa.", StringComparison.Ordinal)
            ? intrinsic.Name["ssa.".Length..]
            : intrinsic.Name;
        if (name is not ("float_convert" or "int_convert" or "uint_convert" or "cast"
            or "sign_extend" or "zero_extend" or "truncate" or "bit_cast"))
        {
            return null;
        }

        return Emit(
            new SemanticExpression.Unary(
                name,
                intrinsic.Arguments[0],
                intrinsic.Type,
                intrinsic.Evidence));
    }

    /// <summary>
    /// 只读常量表已经按越界检查读成了各项常数。源码是稠密 <c>switch</c>，
    /// 写成 <c>e switch { 0 => 100, … }</c> 才能和成员名对上。
    /// </summary>
    private ExpressionSyntax? TryEmitConstLookup(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Name != "const.lookup" || intrinsic.Arguments.Length < 3)
        {
            return null;
        }

        var index = intrinsic.Arguments[0];
        // 无符号越界检查常给枚举下标套一层非收窄整数转换（如 `(uint)easingFunction` / `(int)sound`）；
        // 查表外层守卫已证明下标落在表长内，剥回原枚举可按枚举成员名发射 switch 表达式。
        index = PeelEnumIndexCast(index);
        // 表从枚举的某个成员开始（下标是 `e - k` 或 `e + (-k)`，外层或操作数可能带非收窄转换）：源码按枚举成员写。
        long bias = 0;
        var unwrappedIndex = PeelNonNarrowingIntCast(index);
        if (unwrappedIndex is SemanticExpression.Binary { Operator: "-" or "+", Left: var minuend, Right: SemanticExpression.Constant subtrahend } offsetOp
            && PeelEnumIndexCast(minuend) is var peeledMinuend
            && EnumKey(TypeOf(peeledMinuend)) is not null
            && SemanticConstants.TryInt64(subtrahend, out var first))
        {
            index = peeledMinuend;
            bias = offsetOp.Operator == "-" ? first : -first;
        }

        var indexType = TypeOf(index);
        var arms = new SwitchExpressionArmSyntax[intrinsic.Arguments.Length];
        var enumTarget = CSharpLiteralTyping.IsEnumTarget(intrinsic.Type, _enums);
        for (var slot = 1; slot < intrinsic.Arguments.Length; slot++)
        {
            var pattern = SyntaxFactory.ConstantPattern(
                CSharpLiteralSuffix.Plain(CSharpExpressionPrimitives.Constant(
                    new SemanticExpression.Constant(
                        slot - 1 + bias,
                        indexType,
                        index.Evidence),
                    _enums)));
            var armExpr = intrinsic.Arguments[slot];
            if (enumTarget
                && armExpr is SemanticExpression.Constant slotConst
                && CSharpLiteralTyping.Retype(slotConst, intrinsic.Type, _enums) is { } retypedSlot)
            {
                armExpr = retypedSlot;
            }

            arms[slot - 1] = SyntaxFactory.SwitchExpressionArm(
                pattern,
                Emit(armExpr));
        }

        // 补 `_ => throw new System.ArgumentOutOfRangeException()` 弃元臂，消除 CS8509 并保证不改变 switch 表达式类型推断。
        arms[^1] = SyntaxFactory.SwitchExpressionArm(
            SyntaxFactory.DiscardPattern(),
            SyntaxFactory.ThrowExpression(
                SyntaxFactory.ObjectCreationExpression(
                    SyntaxFactory.ParseTypeName("System.ArgumentOutOfRangeException"))
                    .WithArgumentList(SyntaxFactory.ArgumentList())));

        // 带尾逗号：格式化才给最后一臂换行，右花括号才有自己的一行。
        return SyntaxFactory.SwitchExpression(
            Parenthesized(Emit(index)),
            SyntaxFactory.SeparatedList(arms, arms.Select(_ => SyntaxFactory.Token(SyntaxKind.CommaToken))));
    }

    private SemanticExpression PeelEnumIndexCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "truncate",
                Operand: var inner
            } unary
            && !(unary.Type is TypeConstraint.Integer { Width: > 0 and var dst }
                && inner.Type is TypeConstraint.Integer { Width: > 0 and var src }
                && dst < src))
        {
            if (EnumKey(TypeOf(inner)) is not null)
            {
                return inner;
            }

            current = inner;
        }

        return expression;
    }

    private static SemanticExpression PeelNonNarrowingIntCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "truncate",
                Operand: var inner
            } unary
            && !(unary.Type is TypeConstraint.Integer { Width: > 0 and var dst }
                && inner.Type is TypeConstraint.Integer { Width: > 0 and var src }
                && dst < src))
        {
            current = inner;
        }

        return current;
    }

    /// <summary>
    /// 已经解析出名字的 MethodInfo 槽在源码里就是方法组 <c>Type.Method</c>，
    /// 不要带着页地址再印成 <c>Invoke("metadata.method:…")</c>。
    /// </summary>
    private static ExpressionSyntax? TryEmitMethodInfo(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (!FactDbVirtualDispatchResolver.TryParseUsageName(
                intrinsic.Name,
                out _,
                out var fullName,
                out var methodName))
        {
            return null;
        }

        // 泛型方法的方法组在 C# 里写不出来：没有类型实参，它既不能当委托推断的源，也不能
        // 直接调用。留成 intrinsic 才编得过——`Array.Empty` 这种写出来两头都是编译错误。
        if (UsageGenericArity(intrinsic.Name) > 0)
        {
            return null;
        }

        var member = CSharpNames.PropertyOf(methodName, 0)
            ?? CSharpNames.MethodIdentifier(methodName, "Method");
        return SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            SyntaxFactory.ParseTypeName(CSharpNames.TypeName(fullName)),
            SyntaxFactory.IdentifierName(member));
    }

    /// <summary>
    /// usage 名末尾 <c>`N</c> 里的类型参数个数。带 token 的形态是 <c>`N[0x…]</c>，
    /// 方括号要先去掉。认不出就当 0。
    /// </summary>
    private static int UsageGenericArity(string usage)
    {
        var tick = usage.LastIndexOf('`');
        if (tick < 0)
        {
            return 0;
        }

        var rest = usage[(tick + 1)..];
        var bracket = rest.IndexOf('[', StringComparison.Ordinal);
        return int.TryParse(
            bracket >= 0 ? rest[..bracket] : rest,
            out var arity)
            ? arity
            : 0;
    }

    internal static bool IsManagedString(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } named }
        && named.Namespace == "System"
        && named.Name == "String";

    /// <summary>
    /// 条件选择写成三元表达式。<c>cond ? 1 : 0</c> 在结果本身就是 bool 时连三元都不必写——
    /// 那就是条件自己。
    /// </summary>
    private ExpressionSyntax? TryEmitNullCoalesce(
        SemanticExpression condition,
        SemanticExpression whenTrue,
        SemanticExpression whenFalse)
    {
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } comparison)
        {
            return null;
        }

        SemanticExpression? tested = null;
        if (IsNullConstant(comparison.Right))
        {
            tested = comparison.Left;
        }
        else if (IsNullConstant(comparison.Left))
        {
            tested = comparison.Right;
        }

        if (tested is null || TypeOf(tested) is not TypeConstraint.ManagedReference)
        {
            return null;
        }

        // `== null ? fallback : x` 与 `!= null ? x : fallback` 两种极性。
        var (same, fallback) = comparison.Operator == "==" ? (whenFalse, whenTrue) : (whenTrue, whenFalse);
        if (!SameReference(tested, same))
        {
            return null;
        }

        return SyntaxFactory.BinaryExpression(
            SyntaxKind.CoalesceExpression,
            Emit(tested),
            Emit(fallback));
    }

    private static bool IsNullConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var zero) && zero == 0;

    private static bool SameReference(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key == b.Key
                && (a.Receiver is null && b.Receiver is null
                    || a.Receiver is { } ar && b.Receiver is { } br && SameReference(ar, br)),
            _ => false
        };

    private ExpressionSyntax? TryEmitSelect(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic is not
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            })
        {
            return null;
        }

        // 条件是常量（前面的折叠把条件定成了真 / 假，NativeAds.Hide 的 `false ? (Guid?)default(Guid) : default(Guid?)`）：只有一臂会被选，写那一臂。
        if (condition is SemanticExpression.Constant { Value: bool decided })
        {
            var chosen = decided ? whenTrue : whenFalse;
            return Emit(CSharpTypeRenderer.RenderName(TypeOf(chosen)) == CSharpTypeRenderer.RenderName(TypeOf(intrinsic))
                || TypeOf(intrinsic) is TypeConstraint.Unknown or TypeConstraint.Conflict
                    ? chosen
                    : new SemanticExpression.Unary("cast", chosen, TypeOf(intrinsic), intrinsic.Evidence));
        }

        // `x == null ? y : x` / `x != null ? x : y` 就是 `x ?? y`（x 是引用）。
        if (TryEmitNullCoalesce(condition, whenTrue, whenFalse) is { } coalesced)
        {
            return coalesced;
        }

        // `x == null ? null : x.a` 就是 `x?.a`。
        if (CSharpNullConditional.NullTest(condition, TypeOf) is ({ } tested, var notNull)
            && (notNull ? (whenFalse, whenTrue) : (whenTrue, whenFalse)) is (SemanticExpression.Constant { Value: null or 0 or 0L or 0UL }, var access)
            // 结果是没有约束的类型形参时写不了 `?.`（CS8978）。
            && TypeOf(access) is TypeConstraint.ManagedReference { Type: var accessed } && !(accessed is { } open && CSharpCoercion.IsUnboundTypeParameter(open))
            && CSharpNullConditional.Bind(Emit(tested), Emit(access)) is { } conditionalAccess)
        {
            return conditionalAccess;
        }

        var testSource = condition;
        var trueArm = whenTrue;
        var falseArm = whenFalse;
        ExpressionSyntax test;
        if (TryUserConversionBooleanCompare(condition, out var conversionOperand, out var negated))
        {
            // `op_Implicit(x) == false` 是 C# 的 `x ? b : a`：比较字面量是
            // il2cpp 的 1-bit bool（2020–6000 都是 0/1 字节），不是整数相等。
            // 这里直接发操作数，不要再走 T → bool 的 ToPointer。
            if (negated)
            {
                trueArm = whenFalse;
                falseArm = whenTrue;
            }

            test = Emit(conversionOperand);
        }
        else
        {
            if (TryNegatedSelectCondition(condition, out var inner))
            {
                // `!c ? a : b` / `c == 0 ? a : b` 就是 `c ? b : a`。
                testSource = inner;
                trueArm = whenFalse;
                falseArm = whenTrue;
            }

            test = IsBooleanValued(testSource)
                ? Emit(testSource)
                : CSharpCoercion.Apply(
                    Emit(testSource),
                    TypeOf(testSource),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, testSource.Evidence));
        }
        if (IsBoolean(TypeOf(intrinsic))
            && IsLiteral(whenTrue, 1)
            && IsLiteral(whenFalse, 0))
        {
            return IsBooleanValued(condition)
                ? Emit(condition)
                : CSharpCoercion.Apply(
                    Emit(condition),
                    TypeOf(condition),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, condition.Evidence));
        }

        if (TryEmitFloatToIntSentinel(condition, whenTrue, whenFalse) is { } converted)
        {
            return converted;
        }

        // 选的是整颗值（一臂本身就是 select 的类型，FPSCounterData 的 `value ? new Vector2(…) : default(Vector2)`）：
        // 常量臂（清零的 0）跟着 select 的类型写，不按浮点偏好把整条式子拉成 float。
        if (!SelectsWholeValue(trueArm, falseArm, intrinsic)
            && PreferFloat(trueArm, falseArm, intrinsic) is { } floatType)
        {
            return SyntaxFactory.ConditionalExpression(
                Parenthesized(test),
                Parenthesized(Coerced(trueArm, floatType)),
                Parenthesized(Coerced(falseArm, floatType)));
        }

        // 两臂均为托管引用（或 null）而 select 节点本身仍停在整数/Unknown 时，绝不按整数把托管引用强转成 ToPointer：
        // 取两臂公共引用类型（同类型用原类型，否则退回 object）。
        // 若一臂是枚举、另一臂是整数（或两个不同枚举）且 selectType 未收敛，统一收成底层整数，避免 CS0173！
        var selectType = TypeOf(intrinsic);
        if (selectType is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Conflict)
        {
            var trueType = TypeOf(trueArm);
            var falseType = TypeOf(falseArm);
            var trueRefOrNull = trueType is TypeConstraint.ManagedReference
                || trueArm is SemanticExpression.Constant { Value: null };
            var falseRefOrNull = falseType is TypeConstraint.ManagedReference
                || falseArm is SemanticExpression.Constant { Value: null };
            if (trueRefOrNull && falseRefOrNull
                && (trueType is TypeConstraint.ManagedReference || falseType is TypeConstraint.ManagedReference))
            {
                if (trueType is TypeConstraint.ManagedReference { Type: { } tk }
                    && falseType is TypeConstraint.ManagedReference { Type: { } fk }
                    && !TypeKey.SameDefinition(tk, fk))
                {
                    selectType = new TypeConstraint.ManagedReference(
                        new TypeKey("mscorlib.dll", "System", "Object"),
                        intrinsic.Evidence);
                }
                else
                {
                    selectType = trueType is TypeConstraint.ManagedReference ? trueType : falseType;
                }
            }
            else if (selectType is TypeConstraint.Unknown or TypeConstraint.Conflict
                && ((IsEnumLike(trueType) && falseType is TypeConstraint.Integer { Width: >= 8 })
                    || (IsEnumLike(falseType) && trueType is TypeConstraint.Integer { Width: >= 8 })
                    || (EnumKey(trueType) is { } e1 && EnumKey(falseType) is { } e2 && !TypeKey.SameDefinition(e1, e2))))
            {
                selectType = EnumUnderlyingArithmeticType(trueType, falseType, selectType, intrinsic.Evidence);
            }
        }

        // 一臂是字面量、另一臂是 long：类型由另一臂定，`c ? x : 0` 不用写 `0L`。
        return SyntaxFactory.ConditionalExpression(
            Parenthesized(test),
            Parenthesized(CoercedArm(trueArm, falseArm, selectType)),
            Parenthesized(CoercedArm(falseArm, trueArm, selectType)));
    }

    private ExpressionSyntax CoercedArm(SemanticExpression arm, SemanticExpression other, TypeConstraint type)
    {
        if (arm is SemanticExpression.Constant literal && other is not SemanticExpression.Constant)
        {
            var otherType = TypeOf(other);
            if (CSharpTypeRenderer.IsPointer(otherType)
                && (literal.Value is null || (SemanticConstants.TryInt64(literal, out var zero) && zero == 0)))
            {
                return CSharpCoercion.Apply(Emit(literal), literal.Type, otherType);
            }

            if ((CSharpTypeRenderer.RenderName(otherType) == "long"
                 // ulong 那臂：非负的 int 常量能隐式转过去，`c ? 0 : u` 的类型还是 ulong。
                 || CSharpTypeRenderer.RenderName(otherType) == "ulong" && SemanticConstants.TryInt64(literal, out var bits) && bits >= 0)
                && CSharpLiteralTyping.InLongContext(literal) is { } plain)
            {
                return Emit(plain);
            }
        }

        return Coerced(arm, type);
    }

    /// <summary>
    /// <c>csel</c> 的一臂：字面量臂按另一臂（不是字面量时）的类型写——C# 条件表达式的类型由两臂定，
    /// 寄存器里的 0 对着引用臂 / 指针臂是 <c>null</c>（<c>incremental ? newestWheel : null</c>，写成 <c>0L</c> 是 CS0173），
    /// 对着 int / float 臂是 <c>0</c> / <c>0f</c>。写不成那个类型的字面量照原样。
    /// </summary>
    private ExpressionSyntax EmitSelectArm(SemanticExpression arm, SemanticExpression other, TypeConstraint? selectedType = null)
    {
        // ECMA-334 §12.18：条件表达式一臂是 bool（非字面量）、另一臂是数值或枚举
        // （0 / 1 以外的整数字面量，或任意非 bool 的整数/枚举/浮点表达式，如嵌套 ssa.select/cselect）时，
        // bool 与数值/枚举之间无公共隐式转换（CS0029 / CS1503）。把 bool 臂物化为目标数值/枚举（int 为 `cond ? 1 : 0`）。
        if (arm is not SemanticExpression.Constant && IsBooleanValued(arm))
        {
            TypeConstraint? numericTarget = null;
            if (other is SemanticExpression.Constant { Value: var otherValue }
                && SemanticConstants.TryInt64(otherValue, out var otherBits)
                && otherBits is not (0 or 1))
            {
                numericTarget = selectedType is TypeConstraint.Integer { Width: >= 8 } or TypeConstraint.Enum or TypeConstraint.Float
                    ? selectedType
                    : new TypeConstraint.Integer(32, Signedness.Signed, arm.Evidence);
            }
            else if (other is not SemanticExpression.Constant && !IsBooleanValued(other))
            {
                var otherType = TypeOf(other);
                if (otherType is TypeConstraint.Integer { Width: >= 8 } or TypeConstraint.Enum or TypeConstraint.Float)
                {
                    numericTarget = otherType;
                }
                else if (selectedType is TypeConstraint.Integer { Width: >= 8 } or TypeConstraint.Enum or TypeConstraint.Float)
                {
                    numericTarget = selectedType;
                }
            }

            if (numericTarget is not null)
            {
                return CSharpCoercion.Apply(
                    Emit(arm),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, arm.Evidence),
                    numericTarget);
            }
        }

        if (arm is not SemanticExpression.Constant constant || other is SemanticExpression.Constant)
        {
            return Emit(arm);
        }

        if (SemanticConstants.TryInt64(constant.Value, out var armBits) && armBits is not (0 or 1) && IsBooleanValued(other))
        {
            return Emit(arm);
        }

        var target = TypeOf(other);
        if (CSharpLiteralTyping.Retype(constant, target, _enums) is { } retyped)
        {
            return Emit(retyped);
        }

        // 另一臂不是字面量时条件表达式的类型由它定（int 常量能隐式转过去）：`c ? x : 0L` 的后缀不用写。
        return (target is TypeConstraint.ManagedReference
                || CSharpTypeRenderer.IsPointer(target)
                || TypeKeyOf(target) is { } parameter && CSharpCoercion.IsUnboundTypeParameter(parameter))
               && (constant.Value is null || (SemanticConstants.TryInt64(constant, out var bits) && bits == 0))
            ? CSharpCoercion.Apply(Emit(constant), constant.Type, target)
            : CSharpLiteralSuffix.PlainFor(Emit(arm), CSharpTypeRenderer.RenderName(target));
    }

    /// <summary>
    /// csel 两臂都不是字面量、C# 类型是两种互相没有隐式转换的整数（int 与 uint、long 与 ulong、short 与 ushort……）时，
    /// C# 定不出条件表达式的类型（ECMA-334 §12.18，CS0173；TextCore SaveSpriteVertexInfo 的 `(a > (uint)a2) ? num : a`）。
    /// 两臂都按选择本身的整数类型写：csel 选的是寄存器里的位，同宽的有无符号互换、加宽都不改选出来的那几位。
    /// 选择没定成整数时取两臂里宽的那种（一样宽取有符号的）。别的情况为 null，照常按另一臂写字面量臂。
    /// </summary>
    private TypeConstraint? UnrelatedIntegerArms(SemanticExpression whenTrue, SemanticExpression whenFalse, SemanticExpression.RuntimeIntrinsic select)
    {
        var trueType = TypeOf(whenTrue);
        var falseType = TypeOf(whenFalse);
        // 一臂是枚举、另一臂是整数（或两个不同的枚举）：C# 条件表达式无公共隐式转换（CS0173），统一按枚举底层整数类型发射。
        if ((IsEnumLike(trueType) && falseType is TypeConstraint.Integer { Width: >= 8 } && whenFalse is not SemanticExpression.Constant)
            || (IsEnumLike(falseType) && trueType is TypeConstraint.Integer { Width: >= 8 } && whenTrue is not SemanticExpression.Constant)
            || (EnumKey(trueType) is { } leftEnum && EnumKey(falseType) is { } rightEnum && !TypeKey.SameDefinition(leftEnum, rightEnum)))
        {
            return TypeOf(select) is TypeConstraint.Integer { Width: >= 8 } selInt
                ? selInt
                : EnumUnderlyingArithmeticType(trueType, falseType, TypeOf(select), select.Evidence);
        }

        if (whenTrue is SemanticExpression.Constant
            || whenFalse is SemanticExpression.Constant
            || trueType is not TypeConstraint.Integer { Width: >= 8 } left
            || falseType is not TypeConstraint.Integer { Width: >= 8 } right
            || CSharpTypeRenderer.RenderName(left) is var leftName && CSharpTypeRenderer.RenderName(right) is var rightName
                && (!IsIntegerName(leftName) || !IsIntegerName(rightName)
                    || CSharpCoercion.IsImplicitNumeric(leftName, rightName) || CSharpCoercion.IsImplicitNumeric(rightName, leftName)))
        {
            return null;
        }

        if (TypeOf(select) is TypeConstraint.Integer { Width: >= 8 } selected && IsIntegerName(CSharpTypeRenderer.RenderName(selected)))
        {
            return selected;
        }

        if (left.Width != right.Width)
        {
            return left.Width > right.Width ? left : right;
        }

        // 同宽异符号（如 int 与 uint）：不能强行把 uint 窄成有符号 int（0x80000000u 会变成负数），
        // 32 位以内统一扩宽到更大的有符号整数（short/ushort -> int, int/uint -> long）。
        if (left.Signedness != right.Signedness && left.Width <= 32)
        {
            return new TypeConstraint.Integer(left.Width < 32 ? 32 : 64, Signedness.Signed, select.Evidence);
        }

        return left.Signedness == Signedness.Signed ? left : right;

        static bool IsIntegerName(string name) => name is "byte" or "sbyte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "char";
    }

    private bool SelectsWholeValue(SemanticExpression whenTrue, SemanticExpression whenFalse, SemanticExpression.RuntimeIntrinsic intrinsic) =>
        TypeOf(intrinsic) is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference
        && new[] { whenTrue, whenFalse }.Any(arm => arm is not SemanticExpression.Constant
            && CSharpTypeRenderer.RenderName(TypeOf(arm)) == CSharpTypeRenderer.RenderName(TypeOf(intrinsic)));

    /// <summary>
    /// ARM 常用整数 0 和 float 常量做 <c>csel</c>。源码是 <c>cond ? 0f : 0.15f</c>，
    /// 不能先收成 long 再转回来。
    /// </summary>
    private TypeConstraint? PreferFloat(
        SemanticExpression whenTrue,
        SemanticExpression whenFalse,
        SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        // 宽度由非常量臂定：常量臂（`movi d1, #0` 清出来的 0.0）只是跟着另一臂走，按可精确表示改写成 0f；
        // 让它（或按 d 寄存器定宽的 select 本身）把整条式子拉成 double，赋回 float 就编译不过。
        // 选窄的那一臂不改值：常量能精确表示才改写，表示不了的照旧显式转换。
        var armWidths = new[] { whenTrue, whenFalse }
            .Where(arm => arm is not SemanticExpression.Constant && TypeOf(arm) is TypeConstraint.Float)
            .Select(arm => ((TypeConstraint.Float)TypeOf(arm)).Width)
            .ToArray();
        if (armWidths.Length > 0)
        {
            return new TypeConstraint.Float(armWidths.Max(), intrinsic.Evidence);
        }

        if (IsFloatType(TypeOf(intrinsic)))
        {
            return TypeOf(intrinsic);
        }

        var trueFloat = IsFloatType(TypeOf(whenTrue)) || whenTrue is SemanticExpression.Constant { Value: float or double };
        var falseFloat = IsFloatType(TypeOf(whenFalse)) || whenFalse is SemanticExpression.Constant { Value: float or double };
        if (!trueFloat && !falseFloat)
        {
            return null;
        }

        var width = TypeOf(whenTrue) is TypeConstraint.Float { Width: 64 }
            || TypeOf(whenFalse) is TypeConstraint.Float { Width: 64 }
            || whenTrue is SemanticExpression.Constant { Value: double }
            || whenFalse is SemanticExpression.Constant { Value: double }
            ? 64
            : 32;
        return new TypeConstraint.Float(width, intrinsic.Evidence);
    }

    private static bool IsFloatType(TypeConstraint type) => type is TypeConstraint.Float;

    private static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue { Type: { } key } => key,
        TypeConstraint.ManagedReference { Type: { } key } => key,
        _ => null
    };

    private ExpressionSyntax? TryDelegateMethodGroup(SemanticExpression expression) =>
        expression is SemanticExpression.NewObject created
            ? TryEmitDelegateMethodGroup(created)
            : expression is SemanticExpression.Unary unary
                ? TryDelegateMethodGroup(unary.Operand)
                : null;

    /// <summary>
    /// 只有一个实例字段的值类型 T（<c>DateTime { ulong _dateData }</c>）：y 的那个字段读出来就是 y 的全部位，接到要 T 的位置上就是 y 本身。
    /// 按寄存器传 T 时机器码是 <c>ldr x0, [dt]</c> 读那 8 字节，读折叠按布局落到了唯一的字段上；以前在要 DateTime 的实参位置写成
    /// <c>new DateTime { _dateData = dt._dateData }</c>（私有字段，CS1061）。枚举、基元不在此列（<see cref="CSharpCoercion.SoleField"/>）。
    /// </summary>
    internal SemanticExpression WholeOfSoleField(SemanticExpression value, TypeConstraint target) =>
        value is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var key }
        && target is TypeConstraint.ManagedValue { Type: var wanted }
        && (TypeOf(receiver) switch { TypeConstraint.ManagedValue { Type: var direct } => direct, TypeConstraint.ManagedByRef { Type: { } referenced } => referenced, _ => (TypeKey?)null }) is { } held
        && TypeKey.SameDefinition(wanted, held)
        && CSharpCoercion.SoleField?.Invoke(wanted) is var (soleName, _)
        && string.Equals(soleName, key.Name, StringComparison.Ordinal)
            ? receiver
            : value;

    private ExpressionSyntax Coerced(SemanticExpression value, TypeConstraint target) =>
        WholeOfSoleField(value, target) is var whole && !ReferenceEquals(whole, value)
            ? Emit(whole)
            : TryDelegateMethodGroup(value) is { } methodGroup
            ? methodGroup
            : value is SemanticExpression.Constant constant
                && CSharpLiteralTyping.Retype(constant, target, _enums) is { } retyped
                    ? Emit(retyped)
                    : TryNarrowedBinary(value, target) ?? CSharpCoercion.Apply(Emit(value), TypeOf(value), target);

    /// <summary>
    /// <c>!c ? a : b</c>、<c>c == 0 ? a : b</c> 就是 <c>c ? b : a</c>。
    /// </summary>
    private static bool TryNegatedSelectCondition(
        SemanticExpression condition,
        out SemanticExpression inner)
    {
        inner = condition;
        if (condition is SemanticExpression.Unary { Operator: "!", Operand: var negated })
        {
            inner = negated;
            return true;
        }

        if (condition is not SemanticExpression.Binary
            {
                Operator: "==" or "!=",
                Left: var left,
                Right: var right
            } binary)
        {
            return false;
        }

        var literalOnRight = IsLiteral(right, 0) || IsLiteral(right, 1);
        var literalOnLeft = IsLiteral(left, 0) || IsLiteral(left, 1);
        if (!literalOnRight && !literalOnLeft)
        {
            return false;
        }

        var literal = literalOnRight ? right : left;
        var value = literalOnRight ? left : right;
        var comparedZero = IsLiteral(literal, 0);
        var inverted = binary.Operator == "==" ? comparedZero : !comparedZero;
        if (!inverted)
        {
            return false;
        }

        // 只有布尔（1-bit）的 `== 0` / `!= 1` 才等价于 `!b`；
        // 对非布尔整数（无论有符号还是无符号）及浮点，`u != 1` 绝不等价于 `u == 0`（对 u >= 2 或 float f != 0 && f != 1 均静默出错），
        // 且浮点的 `f == 0` 反转成 `f != 0` 还会破坏 NaN 语义！
        if (value.Type is TypeConstraint.Float
            || value.Type is TypeConstraint.Integer { Width: > 1 }
            || !comparedZero && !IsBoolean(value.Type))
        {
            return false;
        }

        // 用户定义转换跟 i1 / 整数 0 比，由 TryUserConversionBooleanCompare
        // / TryEmitBooleanTest 按字面量宽度分流。这里剥掉会把
        // `op_Implicit(x) == false` 收成对包装类型做 ToPointer。
        if (IsUserConversion(value, out _))
        {
            return false;
        }

        // 只有条件本身已经是 bool / 整数真值时才剥掉 == 0。
        // 值类型局部 == 0 剥完再强制转 bool，会收成 ToPointer(struct) != 0。
        if (!IsBoolean(value.Type) && !IsNumeric(value.Type))
        {
            return false;
        }

        inner = value;
        return true;
    }

    /// <summary>
    /// il2cpp 的 bool 是 0/1 字节（2020–6000，codegen 与 <c>vm/Object.h</c> 一致）。
    /// 用户定义转换的结果常被装进 32 位寄存器，但比较立即数仍带着 1-bit 定型。
    /// 那是源码里的 <c>if (x)</c> / <c>x ? a : b</c>，不是 <c>(int)x != 0</c>。
    /// 跟 32 位 0 比才是整数相等，不动。
    /// </summary>
    private static bool TryUserConversionBooleanCompare(
        SemanticExpression condition,
        out SemanticExpression operand,
        out bool negated)
    {
        operand = condition;
        negated = false;
        if (condition is not SemanticExpression.Binary
            {
                Operator: "==" or "!=",
                Left: var left,
                Right: var right
            } binary)
        {
            return false;
        }

        SemanticExpression literal;
        if (IsUserConversion(left, out operand) && IsBooleanZeroOrOne(right))
        {
            literal = right;
        }
        else if (IsUserConversion(right, out operand) && IsBooleanZeroOrOne(left))
        {
            literal = left;
        }
        else
        {
            operand = condition;
            return false;
        }

        var comparedZero = IsLiteral(literal, 0);
        negated = binary.Operator == "==" ? comparedZero : !comparedZero;
        return true;
    }

    private static bool TryPeelBooleanConversion(
        SemanticExpression operand,
        SemanticExpression.Binary binary,
        out SemanticExpression inner) =>
        IsUserConversion(operand, out inner)
        && (IsBooleanZeroOrOne(binary.Left) || IsBooleanZeroOrOne(binary.Right));

    private static bool IsUserConversion(SemanticExpression expression, out SemanticExpression operand)
    {
        operand = expression;
        switch (expression)
        {
            case SemanticExpression.Call
            {
                Receiver: null,
                Arguments: [var argument]
            } call when IsUserConversionName(call.Method?.Name ?? call.DisplayName):
                operand = argument;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Arguments: [var argument]
            } intrinsic when IsUserConversionName(intrinsic.Name):
                operand = argument;
                return true;
            default:
                return false;
        }
    }

    private static bool IsUserConversionName(string name)
    {
        var simple = name;
        var separator = simple.LastIndexOf("::", StringComparison.Ordinal);
        if (separator >= 0)
        {
            simple = simple[(separator + 2)..];
        }

        var dot = simple.LastIndexOf('.');
        if (dot >= 0)
        {
            simple = simple[(dot + 1)..];
        }

        return simple is "op_Implicit" or "op_Explicit"
            or "op_CheckedExplicit" or "op_UncheckedExplicit";
    }

    private static bool IsBooleanZeroOrOne(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant
        && IsBoolean(constant.Type)
        && (IsLiteral(constant, 0) || IsLiteral(constant, 1));

    private static bool IsLiteral(SemanticExpression expression, long value) =>
        expression is SemanticExpression.Constant { Value: { } number }
        && SemanticConstants.TryInt64(number, out var bits)
        && bits == value;

    /// <summary>
    /// 调用破坏的 caller-saved、以及本方法从未写入的实参寄存器：单独成句时由语句发射端丢掉。
    /// 被当成值用的（进了表达式）是来源没接上的值——照实写成 <c>Il2CppIntrinsics.Unknown</c>，算残留。
    /// 以前这里一律写成 <c>default</c>：HFA 返回值的 lane（<c>new Vector4(default(float), y, v.z, v.w)</c>）、整颗返回值
    /// （<c>state.PositionDampingBypass = new Vector3(0f, 0f, 0f)</c>）、帧地址（<c>long info = default(long) - 144</c>）都被它掩成了看不出来的错码。
    /// 确实不存在的实参（调用点没给值）由语义层证明后写成显式的默认值（CallResultRegisterBinding / 降层的死实参），不靠这里兜。
    /// </summary>
    internal static bool IsAbiPlaceholder(SemanticExpression expression) =>
        SemanticAbi.IsPlaceholder(expression);

    /// <summary>
    /// IL2CPP_TRACE_INVOKE=1：语句发射端丢掉的 <c>局部 = 占位</c>，那颗局部在别处还有真的赋值（汇合局部）——
    /// 这条路上之后若还读它，读到的是前面留下的旧值或未赋值（看不出来）。先按全语料数，再决定按活跃性保留。
    /// </summary>
    internal void TraceDroppedPlaceholderAssign(SemanticExpression.Local local, SemanticExpression value)
    {
        if (s_traceInvoke && !IsProbe && value is SemanticExpression.Unknown unknown && _names.IsDefined(local))
        {
            Console.Error.WriteLine(
                $"[placeholder-assign]\t{_declaringType?.FullName}::{_ownerMethod}\t{unknown.Reason}\t0x{Disassembly.TailUnmerging.OriginalAddress(unknown.Address ?? 0):X}\t{local.PreferredName}#{local.Id}");
        }
    }

    private ExpressionSyntax EmitUnknown(SemanticExpression.Unknown unknown)
    {
        // IL2CPP_TRACE_INVOKE=1：进了产物的占位值每一处打一行（按全语料数来源没接上的值）。
        if (s_traceInvoke && !IsProbe && IsAbiPlaceholder(unknown))
        {
            Console.Error.WriteLine(
                $"[placeholder]\t{_declaringType?.FullName}::{_ownerMethod}\t{unknown.Reason}\t0x{Disassembly.TailUnmerging.OriginalAddress(unknown.Address ?? 0):X}\t{SemanticConversions.TargetText(unknown.Type)}");
        }

        var arguments = new List<ExpressionSyntax>
        {
            SyntaxFactory.LiteralExpression(
                SyntaxKind.StringLiteralExpression,
                SyntaxFactory.Literal(unknown.Reason))
        };
        if (unknown.Address is { } address)
        {
            // 拆尾拷贝出来的指令印原地址（产物里的地址要对得回镜像）。
            arguments.Add(CSharpExpressionPrimitives.Numeric($"0x{Disassembly.TailUnmerging.OriginalAddress(address):X}UL"));
        }

        return EmitGenericIntrinsic(unknown.Type, "Unknown", arguments);
    }

    /// <summary>
    /// 泛型参数占位没有程序集——metadata 解析出来的类型总带一个。这种名字（<c>T</c>）在非泛型
    /// 的发射上下文里压根不存在，写进类型实参就是一条 CS0411「无法从用法推断类型参数」。退成
    /// <c>object</c>：<c>Invoke&lt;object&gt;</c> 总编得过，而 intrinsic 的返回值本来也只是给
    /// 调用点接住的。
    /// </summary>
    private static bool IsUnboundTypeParameter(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
        && CSharpCoercion.IsUnboundTypeParameter(key);

    private static readonly bool s_traceInvoke = Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKE") == "1";

    /// <summary>残留探针借发射器试发一次（<see cref="CSharpResidueProbe"/>）：不是产物，不记 trace。</summary>
    internal bool IsProbe { get; init; }

    /// <summary>
    /// IL2CPP_TRACE_INVOKE=1：每一处落成 <c>Il2CppIntrinsics.Invoke</c> / <c>InvokeVoid</c> 的运行时指令（即产物里的残留）打一行：
    /// 方法、名字、产生它的指令地址、实参（语义 IR 写法）。只做观测。
    /// </summary>
    internal void TraceInvoke(string name, IEnumerable<SemanticExpression> arguments, EvidenceSet evidence)
    {
        if (!s_traceInvoke || IsProbe)
        {
            return;
        }

        var address = evidence.Items
            .Where(item => item.SourceKind == EvidenceSourceKind.Instruction && item.AddressStart is not null)
            .Select(item => item.AddressStart!.Value)
            .DefaultIfEmpty(0UL)
            .Min();
        // 只读对照（IL2CPP_TRACE_ORIGINS=1）：来源引擎对这条指令访问的地址的判断，接在后面三栏。
        var origin = Analysis.Origins.OriginTrace.Enabled
            ? "\t" + (Analysis.Origins.OriginTrace.DescribeAt(address, name.StartsWith("store", StringComparison.Ordinal)) ?? "no-site\t\t")
            : string.Empty;
        Console.Error.WriteLine(
            $"[invoke]\t{_declaringType?.FullName}::{_ownerMethod}\t{name}\t0x{Disassembly.TailUnmerging.OriginalAddress(address):X}\t{string.Join(" | ", arguments.Select(SemanticDump.Expression))}{origin}");
    }

    private static InvocationExpressionSyntax EmitGenericIntrinsic(
        TypeConstraint type,
        string method,
        IEnumerable<ExpressionSyntax> arguments)
    {
        var generic = SyntaxFactory.GenericName(CSharpNames.Identifier(method))
            .WithTypeArgumentList(
                SyntaxFactory.TypeArgumentList(
                    SyntaxFactory.SingletonSeparatedList(
                        CSharpTypeRenderer.RenderName(type) == "void"
                        || IsUnboundTypeParameter(type)
                            ? SyntaxFactory.PredefinedType(
                                SyntaxFactory.Token(SyntaxKind.ObjectKeyword))
                            : CSharpTypeRenderer.RenderTypeArgument(type))));
        var target = SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            SyntaxFactory.IdentifierName("Il2CppIntrinsics"),
            generic);
        return SyntaxFactory.InvocationExpression(
            target,
            SyntaxFactory.ArgumentList(
                SyntaxFactory.SeparatedList(arguments.Select(SyntaxFactory.Argument))));
    }

    private ArgumentListSyntax Arguments(IEnumerable<SemanticExpression> arguments) =>
        SyntaxFactory.ArgumentList(
            SyntaxFactory.SeparatedList(
                arguments.Select(item => SyntaxFactory.Argument(Emit(item)))));

    private static string Tail(string name)
    {
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        return separator < 0 ? name : name[(separator + 2)..];
    }
}
