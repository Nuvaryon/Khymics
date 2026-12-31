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

        if (!isWrite && IsPrimitiveValueField(field))
        {
            var inner = Emit(field.Receiver!);
            return CSharpCoercion.Apply(inner, TypeOf(field.Receiver!), field.Type);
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

        // Span<T> / ReadOnlySpan<T> 的私有字段 _length / _pointer 及 ByReference<T>._value 只读投影回公开成员（消除 CS1061）。
        if (!isWrite
            && !field.IsStatic
            && field.Key.Name == "_length"
            && Semantics.ArrayAddressing.IsSpanType(field.Key.DeclaringType))
        {
            return SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, receiver, SyntaxFactory.IdentifierName("Length"));
        }

        static ExpressionSyntax EmitSpanRawPointerAsInt64(ExpressionSyntax spanExpr)
        {
            var getRefCall = SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.ParseTypeName("System.Runtime.InteropServices.MemoryMarshal"),
                    SyntaxFactory.IdentifierName("GetReference")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(spanExpr))));
            var asPtrCall = SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.ParseTypeName("System.Runtime.CompilerServices.Unsafe"),
                    SyntaxFactory.IdentifierName("AsPointer")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(
                    SyntaxFactory.Argument(getRefCall).WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.RefKeyword)))));
            var voidPtrCast = SyntaxFactory.CastExpression(
                SyntaxFactory.PointerType(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.VoidKeyword))),
                asPtrCall);
            var nintCast = SyntaxFactory.CastExpression(SyntaxFactory.IdentifierName("nint"), voidPtrCast);
            return SyntaxFactory.CastExpression(
                SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.LongKeyword)),
                nintCast);
        }

        if (!isWrite
            && !field.IsStatic
            && field.Key.Name == "_pointer"
            && Semantics.ArrayAddressing.IsSpanType(field.Key.DeclaringType))
        {
            var ptrExpr = EmitSpanRawPointerAsInt64(receiver);
            if (field.Type is TypeConstraint.ManagedValue { Type: var ft } && Semantics.ArrayAddressing.IsByReferenceType(ft))
            {
                return ptrExpr;
            }

            return CSharpCoercion.Apply(ptrExpr, new TypeConstraint.Integer(64, Signedness.Signed, field.Evidence), field.Type);
        }

        if (!isWrite
            && !field.IsStatic
            && field.Key.Name is "_value" or "Value"
            && Semantics.ArrayAddressing.IsByReferenceType(field.Key.DeclaringType)
            && field.Receiver is not null)
        {
            ExpressionSyntax? spanReceiverExpr = null;
            if (field.Receiver is SemanticExpression.Field
                {
                    Key.Name: "_pointer",
                    IsStatic: false,
                    Receiver: { } spanOwner
                } spanPtrField
                && Semantics.ArrayAddressing.IsSpanType(spanPtrField.Key.DeclaringType))
            {
                spanReceiverExpr = MemberReceiver(spanOwner);
            }
            else if (Semantics.ArrayAddressing.IsSpanValue(TypeOf(field.Receiver))
                || Semantics.ArrayAddressing.IsSpanValue(field.Receiver.Type))
            {
                spanReceiverExpr = receiver;
            }

            if (field.Key.Name == "Value")
            {
                if (spanReceiverExpr is not null)
                {
                    return SyntaxFactory.InvocationExpression(
                        SyntaxFactory.MemberAccessExpression(
                            SyntaxKind.SimpleMemberAccessExpression,
                            SyntaxFactory.ParseTypeName("System.Runtime.InteropServices.MemoryMarshal"),
                            SyntaxFactory.IdentifierName("GetReference")),
                        SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(spanReceiverExpr))));
                }

                if (field.Key.DeclaringType.Arguments is [var byRefElemArg] && CanEmitTypeArgument(byRefElemArg))
                {
                    var elemSyntax = CSharpTypeRenderer.RenderTypeArgument(new TypeConstraint.ManagedReference(byRefElemArg, field.Evidence));
                    var voidPtr = SyntaxFactory.PointerType(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.VoidKeyword)));
                    var voidPtrArg = SyntaxFactory.CastExpression(
                        voidPtr,
                        Parenthesized(SyntaxFactory.CastExpression(SyntaxFactory.IdentifierName("nint"), Parenthesized(receiver))));
                    return SyntaxFactory.InvocationExpression(
                        SyntaxFactory.MemberAccessExpression(
                            SyntaxKind.SimpleMemberAccessExpression,
                            SyntaxFactory.ParseTypeName("System.Runtime.CompilerServices.Unsafe"),
                            SyntaxFactory.GenericName(
                                SyntaxFactory.Identifier("AsRef"),
                                SyntaxFactory.TypeArgumentList(SyntaxFactory.SingletonSeparatedList(elemSyntax)))),
                        SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(voidPtrArg))));
                }
            }

            if (spanReceiverExpr is not null)
            {
                var ptrExpr = EmitSpanRawPointerAsInt64(spanReceiverExpr);
                return CSharpCoercion.Apply(ptrExpr, new TypeConstraint.Integer(64, Signedness.Signed, field.Evidence), field.Type);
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
        // 引用类型 / object / 未定型接收者访问实例字段：若接收者静态类型未证明可赋给字段声明类型（或为未绑定的类型形参 / Unknown / Conflict / Integer / object），
        // 补出转换 `((Declaring)receiver).field`（类型形参经 `(object)` 中转，整数经 FromPointer），避免 CS1061；
        // 若接收者是声明类型的派生类且派生类用 `new` 隐藏了同名字段，也必须强转为 `((Declaring)receiver).field` 以访问基类字段！
        else if (!field.IsStatic
            && !IsTypeInfoStaticReceiver(field)
            && field.Receiver is not null
            && TypeOf(field.Receiver) is not TypeConstraint.NativePointer
            && IsNameableHere(field.Key.DeclaringType)
            && CSharpTypeRenderer.IsDirectTypeName(field.Key.DeclaringType))
        {
            var receiverType = TypeOf(field.Receiver);
            if (receiverType is TypeConstraint.ManagedReference { Type: { } receiverRef })
            {
                var isUnboundTypeParam = CSharpCoercion.IsUnboundTypeParameter(receiverRef);
                var hierarchyMatch = CSharpCoercion.TypeHierarchy?.Invoke(receiverRef, field.Key.DeclaringType);
                var fieldHidden = (_parameterDefaults as IMethodSignatureLookup)?.FieldHiddenBelow(receiverRef, field.Key) == true;
                // 受泛型约束的类型形参（如 where TSlot : UISkinSlot<TDef, TData>）若约束闭包已证明继承自字段声明类型的泛型定义，
                // 直接通过类型形参访问基类字段，绝不插入违反泛型约束的共享 `<object>` 强转（消除 CS0311）。
                var provenViaConstraint = isUnboundTypeParam && hierarchyMatch == true && !fieldHidden;
                if (!TypeKey.SameDefinition(receiverRef, field.Key.DeclaringType)
                    && CSharpCoercion.IsValueType?.Invoke(field.Key.DeclaringType) != true
                    && !provenViaConstraint
                    && (IsSystemObjectType(receiverRef)
                        || isUnboundTypeParam
                        || hierarchyMatch == false
                        || fieldHidden))
                {
                    var castOperand = isUnboundTypeParam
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
            }
            else if (receiverType is TypeConstraint.Unknown or TypeConstraint.Conflict or TypeConstraint.ManagedReference { Type: null }
                && (field.Receiver is not SemanticExpression.Field || _parameterDefaults is not null))
            {
                receiver = SyntaxFactory.ParenthesizedExpression(
                    SyntaxFactory.CastExpression(
                        CSharpTypeRenderer.Render(new TypeConstraint.ManagedReference(field.Key.DeclaringType, field.Evidence)),
                        Parenthesized(receiver)));
            }
            else if (receiverType is TypeConstraint.Integer && !IsEnumLike(receiverType))
            {
                receiver = SyntaxFactory.ParenthesizedExpression(
                    CSharpCoercion.Apply(
                        receiver,
                        receiverType,
                        new TypeConstraint.ManagedReference(field.Key.DeclaringType, field.Evidence)));
            }
        }

        var memberKind = !field.IsStatic
            && !IsTypeInfoStaticReceiver(field)
            && field.Receiver is not null
            && TypeOf(field.Receiver) is TypeConstraint.NativePointer recvPointerType
            && CSharpTypeRenderer.IsPointer(recvPointerType)
                ? SyntaxKind.PointerMemberAccessExpression
                : SyntaxKind.SimpleMemberAccessExpression;

        return SyntaxFactory.MemberAccessExpression(
            memberKind,
            receiver,
            BackingFieldAccess.Reference(
                _declaringType,
                field.Key,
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
    /// CLR 基元值类型（<c>System.Int64</c>、<c>System.Int32</c>、<c>System.Boolean</c> 等）的内部唯一实例字段
    /// <c>m_value</c>：在 IL2CPP 字节偏移 0 处按字段回推出来时，读写 <c>x.m_value</c> 在 C# 源码里就是直接读写 <c>x</c> 本身。
    /// </summary>
    internal static bool IsPrimitiveValueField(SemanticExpression.Field field) =>
        field is { IsStatic: false, Receiver: not null, Key: { Name: "m_value", DeclaringType: var owner } }
        && IsClrPrimitiveStruct(owner);

    private static bool IsClrPrimitiveStruct(TypeKey key) =>
        key.Namespace == "System"
        && key.Name is "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16" or "Int32" or "UInt32"
            or "Int64" or "UInt64" or "Single" or "Double" or "Char" or "IntPtr" or "UIntPtr";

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

    private static bool IsManagedArrayLength(SemanticExpression.Field field) =>
        !field.IsStatic && field.Key.Name == "Length"
        && ManagedArrayType.RankOf(field.Key.DeclaringType.Name) >= 1;

    /// <summary>
    /// 语义层从 64 位 <c>Il2CppArray.max_length@24</c> 合成的 <c>Length</c>。
    /// 接收者声明还是 object 时套数组类型，避免写出编不过的 <c>object.Length</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitArrayLength(SemanticExpression.Field field)
    {
        if (field.Receiver is not { } receiver || !IsManagedArrayLength(field))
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
            || literal.IsKind(SyntaxKind.TrueLiteralExpression)
            || literal.IsKind(SyntaxKind.FalseLiteralExpression)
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
        if (LambdaOwnLocals is not null)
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
}
