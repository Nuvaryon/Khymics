using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Emit.Hir;

public enum HirTypeKind
{
    Unknown,
    Void,
    Boolean,
    Character,
    SignedInteger,
    UnsignedInteger,
    Float,
    Reference,
    ValueStruct,
    Enum,
    Pointer,
    FunctionPointer,
    GenericParameter
}

public enum HirConversionKind
{
    Identity,
    Implicit,
    Explicit,
    As,
    BitReinterpret,
    AddressOf,
    PointerCast
}

/// <summary>
/// 不可变且与 C# 编译面一致的 HIR 类型视图：携带基础种类、规范名、位宽与泛型/引用/值语义属性，
/// 使合法化与预发射校验不再依赖对已打印语法树的字符串猜测。
/// </summary>
public sealed record HirType(
    HirTypeKind Kind,
    string FullName,
    TypeConstraint SourceConstraint,
    int BitWidth = 0,
    bool IsNullableValueType = false,
    bool IsGenericClassConstrained = false,
    bool IsGenericStructConstrained = false)
{
    public bool IsManagedReferenceLike =>
        Kind == HirTypeKind.Reference || IsGenericClassConstrained;

    public bool IsValueTypeLike =>
        Kind is HirTypeKind.Boolean or HirTypeKind.Character or HirTypeKind.SignedInteger
            or HirTypeKind.UnsignedInteger or HirTypeKind.Float or HirTypeKind.ValueStruct or HirTypeKind.Enum
        || IsGenericStructConstrained;

    public bool IsNumeric =>
        Kind is HirTypeKind.SignedInteger or HirTypeKind.UnsignedInteger or HirTypeKind.Float or HirTypeKind.Character;

    public bool IsPointerLike =>
        Kind is HirTypeKind.Pointer or HirTypeKind.FunctionPointer;

    public static HirType FromConstraint(
        TypeConstraint? constraint,
        IEnumMemberNamer? enums = null,
        IGenericConstraintLookup? genericConstraints = null,
        TypeKey? declaringType = null,
        MethodKey? enclosingMethod = null)
    {
        if (constraint is null or TypeConstraint.Unknown or TypeConstraint.Conflict)
        {
            return new HirType(HirTypeKind.Unknown, "object", constraint ?? new TypeConstraint.Unknown(EvidenceSet.Empty));
        }

        switch (constraint)
        {
            case TypeConstraint.Integer integer when integer.IsCharacter:
                return new HirType(HirTypeKind.Character, "System.Char", constraint, BitWidth: 16);
            case TypeConstraint.Integer integer when integer.Width == 1:
                return new HirType(HirTypeKind.Boolean, "System.Boolean", constraint, BitWidth: 1);
            case TypeConstraint.Integer integer:
                return new HirType(
                    integer.Signedness == Signedness.Unsigned ? HirTypeKind.UnsignedInteger : HirTypeKind.SignedInteger,
                    CSharpTypeRenderer.RenderName(constraint),
                    constraint,
                    BitWidth: integer.Width);
            case TypeConstraint.Float flt:
                return new HirType(HirTypeKind.Float, flt.Width == 32 ? "System.Single" : "System.Double", constraint, BitWidth: flt.Width);
            case TypeConstraint.NativePointer:
                return new HirType(HirTypeKind.Pointer, CSharpTypeRenderer.RenderName(constraint), constraint, BitWidth: 64);
            case TypeConstraint.FunctionPointer:
                return new HirType(HirTypeKind.FunctionPointer, CSharpTypeRenderer.RenderName(constraint), constraint, BitWidth: 64);
            case TypeConstraint.ManagedByRef byRef:
                return new HirType(
                    HirTypeKind.Pointer,
                    byRef.Type is { } bt ? bt.FullName + "&" : "nint",
                    constraint,
                    BitWidth: 64);
            case TypeConstraint.Enum enumType:
                return new HirType(HirTypeKind.Enum, enumType.Type.FullName, constraint, BitWidth: 32);
            case TypeConstraint.ManagedValue value:
            {
                var full = value.Type.FullName;
                if (full == "System.Void")
                {
                    return new HirType(HirTypeKind.Void, full, constraint);
                }

                if (enums?.IsEnum(value.Type) == true)
                {
                    return new HirType(HirTypeKind.Enum, full, constraint, BitWidth: 32);
                }

                var isNullable = value.Type is { Namespace: "System", Name: "Nullable`1" or "Nullable" };
                return new HirType(HirTypeKind.ValueStruct, full, constraint, IsNullableValueType: isNullable);
            }
            case TypeConstraint.ManagedReference reference:
            {
                if (reference.Type is not { } key)
                {
                    return new HirType(HirTypeKind.Reference, "System.Object", constraint);
                }

                if (enums?.IsEnum(key) == true)
                {
                    return new HirType(HirTypeKind.Enum, key.FullName, constraint, BitWidth: 32);
                }

                if (string.IsNullOrEmpty(key.Namespace) && IsBareGenericParameterName(key.Name))
                {
                    var isClass = false;
                    var isStruct = false;
                    if (genericConstraints is not null)
                    {
                        var scoped = genericConstraints.ResolveScopedParameter(key, enclosingMethod);
                        if (scoped is { } sp)
                        {
                            isClass = sp.HasReferenceTypeConstraint;
                            isStruct = sp.HasValueTypeConstraint;
                        }
                    }

                    return new HirType(
                        HirTypeKind.GenericParameter,
                        key.Name,
                        constraint,
                        IsGenericClassConstrained: isClass,
                        IsGenericStructConstrained: isStruct);
                }

                return new HirType(HirTypeKind.Reference, key.FullName, constraint);
            }
            default:
                return new HirType(HirTypeKind.Unknown, CSharpTypeRenderer.RenderName(constraint), constraint);
        }
    }

    private static bool IsBareGenericParameterName(string name)
    {
        if (string.IsNullOrEmpty(name) || name.Contains('.') || name.Contains('`') || name.Contains('['))
        {
            return false;
        }

        return name.Length <= 24 && (name[0] == 'T' || char.IsUpper(name[0])) && !name.Contains('+');
    }
}

public sealed record HirDiagnostic(
    string Code,
    string Message,
    string? Context = null);

public abstract record HirExpression(HirType Type, EvidenceSet Evidence)
{
    public sealed record Literal(object? Value, HirType Type, EvidenceSet Evidence) : HirExpression(Type, Evidence);
    public sealed record Local(int Id, string Name, HirType Type, EvidenceSet Evidence) : HirExpression(Type, Evidence);
    public sealed record Parameter(int Index, string Name, HirType Type, EvidenceSet Evidence) : HirExpression(Type, Evidence);
    public sealed record FieldAccess(FieldKey Key, HirExpression? Receiver, bool IsStatic, HirType Type, EvidenceSet Evidence) : HirExpression(Type, Evidence);
    public sealed record MethodCall(MethodKey Key, string DisplayName, HirExpression? Receiver, ImmutableArray<HirExpression> Arguments, HirType Type, EvidenceSet Evidence) : HirExpression(Type, Evidence);
    public sealed record ObjectCreation(TypeKey CreatedType, ImmutableArray<HirExpression> Arguments, HirType Type, EvidenceSet Evidence) : HirExpression(Type, Evidence);
    public sealed record Conversion(HirExpression Operand, HirConversionKind Kind, HirType TargetType, EvidenceSet Evidence) : HirExpression(TargetType, Evidence);
    public sealed record Binary(string Operator, HirExpression Left, HirExpression Right, HirType Type, EvidenceSet Evidence) : HirExpression(Type, Evidence);
    public sealed record Unary(string Operator, HirExpression Operand, HirType Type, EvidenceSet Evidence) : HirExpression(Type, Evidence);
    public sealed record ReferenceNullTest(ImmutableArray<HirExpression> Operands, bool IsAnyNotNull, HirType Type, EvidenceSet Evidence) : HirExpression(Type, Evidence);
    public sealed record Opaque(SemanticExpression Raw, HirType Type, EvidenceSet Evidence) : HirExpression(Type, Evidence);
}

public abstract record HirStatement(EvidenceSet Evidence)
{
    public sealed record Block(ImmutableArray<HirStatement> Statements, EvidenceSet Evidence) : HirStatement(Evidence);
    public sealed record Assign(HirExpression Target, HirExpression Value, EvidenceSet Evidence) : HirStatement(Evidence);
    public sealed record Eval(HirExpression Expression, EvidenceSet Evidence) : HirStatement(Evidence);
    public sealed record Return(HirExpression? Value, EvidenceSet Evidence) : HirStatement(Evidence);
    public sealed record Throw(HirExpression? Value, EvidenceSet Evidence) : HirStatement(Evidence);
    public sealed record If(HirExpression Condition, Block Then, Block? Else, EvidenceSet Evidence) : HirStatement(Evidence);
    public sealed record Opaque(StructuredStatement Raw, EvidenceSet Evidence) : HirStatement(Evidence);
}

public sealed record HirMethodBody(
    MethodKey Method,
    HirType ReturnType,
    bool IsAsync,
    HirStatement.Block Body,
    ImmutableArray<HirDiagnostic> Diagnostics);

/// <summary>
/// 将 <see cref="StructuredMethod"/> 降低为带不可变 <see cref="HirType"/> 的强类型 <see cref="HirMethodBody"/>，
/// 并在发射 C# 语法树前执行确定性静态合法性校验（HIR001–HIR007）。
/// </summary>
public static class HirVerifier
{
    public static HirMethodBody LowerAndVerify(
        StructuredMethod method,
        IReadOnlyDictionary<int, TypeConstraint>? localTypes = null,
        IEnumMemberNamer? enums = null,
        IGenericConstraintLookup? genericConstraints = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var locals = localTypes ?? DeclaredMemberCollector.LocalTypes(method.Body, method.Locals);
        var declaring = method.Method.DeclaringType;
        var enclosing = method.Method;
        var returnType = HirType.FromConstraint(method.ReturnType, enums, genericConstraints, declaring, enclosing);
        var isAsync = AsyncStateMachineFolding.IsFolded(method.Diagnostics);
        var diagnostics = ImmutableArray.CreateBuilder<HirDiagnostic>();

        if (isAsync && !IsLegalAsyncReturnType(returnType))
        {
            diagnostics.Add(new HirDiagnostic(
                "HIR007",
                $"async 方法返回类型 {returnType.FullName} 不是 void 或可等待任务类型",
                method.Method.ToString()));
        }

        HirType TypeOf(SemanticExpression expr)
        {
            var raw = expr is SemanticExpression.Local l && locals.TryGetValue(l.Id, out var u) ? u : expr.Type;
            return HirType.FromConstraint(raw, enums, genericConstraints, declaring, enclosing);
        }

        HirExpression LowerExpr(SemanticExpression expr)
        {
            var t = TypeOf(expr);
            switch (expr)
            {
                case SemanticExpression.Constant c:
                    return new HirExpression.Literal(c.Value, t, c.Evidence);
                case SemanticExpression.Local l:
                    return new HirExpression.Local(l.Id, l.PreferredName ?? $"v{l.Id}", t, l.Evidence);
                case SemanticExpression.Parameter p:
                    return new HirExpression.Parameter(p.Index, p.Name, t, p.Evidence);
                case SemanticExpression.Field f:
                {
                    var recv = f.Receiver is not null ? LowerExpr(f.Receiver) : null;
                    if (f.Key.Name is "_items" or "_size" or "_version" && CollectionAddFolding.IsList(f.Key.DeclaringType))
                    {
                        diagnostics.Add(new HirDiagnostic(
                            "HIR003",
                            $"残留私有 BCL 字段访问 {f.Key.DeclaringType.Name}.{f.Key.Name}",
                            method.Method.ToString()));
                    }

                    return new HirExpression.FieldAccess(f.Key, recv, f.IsStatic, t, f.Evidence);
                }
                case SemanticExpression.Binary b:
                {
                    var left = LowerExpr(b.Left);
                    var right = LowerExpr(b.Right);
                    if (b.Operator is "&" or "|" or "^"
                        && (left.Type.IsManagedReferenceLike || right.Type.IsManagedReferenceLike
                            || left.Type.Kind == HirTypeKind.GenericParameter || right.Type.Kind == HirTypeKind.GenericParameter))
                    {
                        diagnostics.Add(new HirDiagnostic(
                            "HIR001",
                            $"对托管引用/泛型形参执行位运算 {b.Operator}（{left.Type.FullName}, {right.Type.FullName}）",
                            method.Method.ToString()));
                    }

                    return new HirExpression.Binary(b.Operator, left, right, t, b.Evidence);
                }
                case SemanticExpression.Unary u:
                {
                    var op = LowerExpr(u.Operand);
                    if (u.Operator is "cast" or "bitcast" or "zext" or "sext" or "trunc")
                    {
                        var kind = u.Operator == "bitcast" ? HirConversionKind.BitReinterpret : HirConversionKind.Explicit;
                        if (t.IsPointerLike && (op.Type.Kind is HirTypeKind.ValueStruct or HirTypeKind.Reference or HirTypeKind.GenericParameter))
                        {
                            diagnostics.Add(new HirDiagnostic(
                                "HIR002",
                                $"非法直接指针强转 ({t.FullName})({op.Type.FullName})",
                                method.Method.ToString()));
                        }

                        return new HirExpression.Conversion(op, kind, t, u.Evidence);
                    }

                    return new HirExpression.Unary(u.Operator, op, t, u.Evidence);
                }
                case SemanticExpression.Call call:
                {
                    var recv = call.Receiver is not null ? LowerExpr(call.Receiver) : null;
                    var args = call.Arguments.Select(LowerExpr).ToImmutableArray();
                    if (call.Method is { } key && key.DeclaringType.Name is "Nullable`1" or "Nullable"
                        && !key.DeclaringType.Arguments.IsDefaultOrEmpty
                        && key.DeclaringType.Arguments.Length == 1
                        && key.DeclaringType.Arguments[0] is { Namespace: "System", Name: "Object" } targ)
                    {
                        diagnostics.Add(new HirDiagnostic(
                            "HIR006",
                            $"泛型值类型约束冲突 Nullable<{targ.FullName}>",
                            method.Method.ToString()));
                    }

                    return new HirExpression.MethodCall(
                        call.Method ?? new MethodKey(new TypeKey(string.Empty, string.Empty, "Unknown"), call.DisplayName),
                        call.DisplayName,
                        recv,
                        args,
                        t,
                        call.Evidence);
                }
                case SemanticExpression.NewObject no:
                {
                    var args = no.Arguments.Select(LowerExpr).ToImmutableArray();
                    return new HirExpression.ObjectCreation(no.ObjectType, args, t, no.Evidence);
                }
                case SemanticExpression.RuntimeIntrinsic ri when ri.Name.StartsWith("metadata.method:", StringComparison.Ordinal):
                    diagnostics.Add(new HirDiagnostic(
                        "HIR004",
                        $"未折叠的方法元数据句柄 {ri.Name}",
                        method.Method.ToString()));
                    return new HirExpression.Opaque(expr, t, expr.Evidence);
                default:
                    return new HirExpression.Opaque(expr, t, expr.Evidence);
            }
        }

        HirStatement.Block LowerBlock(StructuredStatement.Block block)
        {
            var builder = ImmutableArray.CreateBuilder<HirStatement>(block.Statements.Length);
            foreach (var stmt in block.Statements)
            {
                builder.Add(LowerStmt(stmt));
            }

            return new HirStatement.Block(builder.MoveToImmutable(), block.Evidence);
        }

        HirStatement LowerStmt(StructuredStatement stmt)
        {
            switch (stmt)
            {
                case StructuredStatement.Block b:
                    return LowerBlock(b);
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign a }:
                    return new HirStatement.Assign(LowerExpr(a.Target), LowerExpr(a.Value), a.Evidence);
                case StructuredStatement.Semantic { Statement: SemanticStatement.Expression e }:
                    return new HirStatement.Eval(LowerExpr(e.Value), e.Evidence);
                case StructuredStatement.Semantic { Statement: SemanticStatement.Return r }:
                    return new HirStatement.Return(r.Value is not null ? LowerExpr(r.Value) : null, r.Evidence);
                case StructuredStatement.Semantic { Statement: SemanticStatement.Throw th }:
                    return new HirStatement.Throw(th.IsRethrow ? null : LowerExpr(th.Value), th.Evidence);
                case StructuredStatement.If i:
                    return new HirStatement.If(
                        LowerExpr(i.Condition),
                        LowerBlock(i.Then),
                        i.Else is not null ? LowerBlock(i.Else) : null,
                        i.Evidence);
                default:
                    foreach (var expr in StructuredExpressionWalk.DirectRoots(stmt))
                    {
                        _ = LowerExpr(expr);
                    }

                    foreach (var child in StructuredStatementChildren(stmt))
                    {
                        _ = LowerBlock(child);
                    }

                    return new HirStatement.Opaque(stmt, stmt.Evidence);
            }
        }

        var lowered = LowerBlock(method.Body);
        return new HirMethodBody(method.Method, returnType, isAsync, lowered, diagnostics.ToImmutable());
    }

    private static IEnumerable<StructuredStatement.Block> StructuredStatementChildren(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.While w:
                yield return w.Body;
                break;
            case StructuredStatement.DoWhile dw:
                yield return dw.Body;
                break;
            case StructuredStatement.For f:
                yield return f.Body;
                break;
            case StructuredStatement.ForEach fe:
                yield return fe.Body;
                break;
            case StructuredStatement.Using u:
                yield return u.Body;
                break;
            case StructuredStatement.Switch sw:
                foreach (var c in sw.Cases)
                {
                    yield return c.Body;
                }

                yield return sw.Default;
                break;
            case StructuredStatement.Try t:
                yield return t.Body;
                foreach (var c in t.AllCatches())
                {
                    yield return c.Body;
                }

                if (t.EffectiveFinally is { } fin)
                {
                    yield return fin;
                }

                break;
        }
    }

    private static bool IsLegalAsyncReturnType(HirType type)
    {
        if (type.Kind == HirTypeKind.Void)
        {
            return true;
        }

        var full = type.FullName;
        var tick = full.IndexOf('`');
        var core = tick >= 0 ? full[..tick] : full;
        return core is "System.Threading.Tasks.Task"
            or "System.Threading.Tasks.ValueTask"
            or "Cysharp.Threading.Tasks.UniTask"
            or "Cysharp.Threading.Tasks.UniTaskVoid"
            or "UnityEngine.Awaitable"
            || core.EndsWith("Task", StringComparison.Ordinal)
            || core.EndsWith("TaskVoid", StringComparison.Ordinal)
            || core.EndsWith("Awaitable", StringComparison.Ordinal);
    }
}
