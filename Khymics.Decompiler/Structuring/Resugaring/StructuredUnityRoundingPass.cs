using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 单精度的取整按 Unity 的 <c>Mathf</c> 写回去。Unity 的 <c>Mathf.Floor(f)</c> 就是 <c>(float)Math.Floor(f)</c>、
/// <c>Mathf.RoundToInt(f)</c> 就是 <c>(int)Math.Round(f)</c>（2020–6000 同一实现，il2cpp 把它们内联成 <c>frintm s</c>、
/// banker's rounding 加 <c>fcvtzs</c>）。以前 <c>frintm s0, s0</c> 直接写成 <c>Math.Floor(x)</c>——那是 double 重载，赋回 float 局部就是 CS0266；
/// 内联的 RoundToInt 收成 <c>(int)Math.Round(x)</c>，源码里写的是 <c>Mathf.RoundToInt(x)</c>。
/// 规则只看运算本身与操作数是 32 位浮点：
/// <list type="bullet">
/// <item><c>(int)Math.Round/Floor/Ceiling((double)f)</c> → <c>Mathf.RoundToInt/FloorToInt/CeilToInt(f)</c>（转成 32 位整数）；</item>
/// <item><c>(float)Math.Round/Floor/Ceiling((double)f)</c> → <c>Mathf.Round/Floor/Ceil(f)</c>；</item>
/// <item>单精度的 <c>frintm / frintp / frintn</c> → <c>Mathf.Floor / Ceil / Round</c>，<c>fcvtms / fcvtps / fcvtns</c> → <c>…ToInt</c>。</item>
/// </list>
/// <c>frinta</c>（远离零舍入）不是 <c>Mathf.Round</c>（银行家舍入），不改。
/// 写成 Mathf 的哪个方法，本游戏 metadata 里就得有它：裁剪过的游戏里没有的方法源码没调过（链接器只留被 IL 引用的；jigsaw 没有 FloorToInt，
/// 源码是 <c>(int)Mathf.Floor</c>，clang 把 frintm + fcvtzs 合成了 fcvtms），按游戏自己的程序集编也不存在。没有时写指令本身的语义
/// <c>(int)Math.Floor((double)f)</c> / <c>(float)Math.Floor((double)f)</c>（float 取整后转 double 再转回是精确的，两种写法同值）。查不了 metadata 时照旧。
/// </summary>
public sealed class StructuredUnityRoundingPass : IStructuredResugaringPass
{
    private static readonly TypeKey Mathf = new("UnityEngine.CoreModule.dll", "UnityEngine", "Mathf");

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var methods = context.FieldLookup as IMethodDeclarationLookup;
        return StructuredExpressionMap.Map(body, expression => Rewrite(expression, methods));
    }

    private static SemanticExpression Rewrite(SemanticExpression expression, IMethodDeclarationLookup? methods) =>
        expression switch
        {
            SemanticExpression.Unary { Operator: "float_convert" or "int_convert", Type: TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } target } conversion
                when MathRounding(conversion.Operand) is ({ } name, { } single) =>
                Call(name switch { "Round" => "RoundToInt", "Floor" => "FloorToInt", _ => "CeilToInt" }, single, target, conversion, methods),
            SemanticExpression.Unary { Operator: "float_convert", Type: TypeConstraint.Float { Width: 32 } target } conversion
                when MathRounding(conversion.Operand) is ({ } name, { } single) =>
                Call(name == "Ceiling" ? "Ceil" : name, single, target, conversion, methods),
            SemanticExpression.RuntimeIntrinsic { Arguments: [var operand] } intrinsic
                when operand.Type is TypeConstraint.Float { Width: 32 } && RoundingInstruction(intrinsic.Name) is { } name =>
                Call(name, operand, Result(intrinsic.Type, name, operand), intrinsic, methods),
            _ => expression
        };

    /// <summary><c>Math.Round / Floor / Ceiling</c> 作用在一次单精度 → 双精度的转换上：返回方法名和那颗单精度值。</summary>
    private static (string? Name, SemanticExpression? Single) MathRounding(SemanticExpression expression) =>
        // 外面一层转回 float 的 `(float)Math.Floor((double)f)`（Mathf 没有 Floor 时就这么写）：float 取整的结果转 double 再转回是精确的，
        // 外层的 `(int)` 看穿它，仍是对 f 的取整。
        (expression is SemanticExpression.Unary { Operator: "float_convert", Type: TypeConstraint.Float { Width: 32 }, Operand: var narrowed } ? narrowed : expression)
            is SemanticExpression.Call
            {
                Method: { DeclaringType: { Namespace: "System", Name: "Math" }, Name: "Round" or "Floor" or "Ceiling" } method,
                Receiver: null,
                Arguments: [SemanticExpression.Unary { Operator: "float_convert", Type: TypeConstraint.Float { Width: 64 }, Operand: var single }]
            }
        && single.Type is TypeConstraint.Float { Width: 32 }
            ? (method.Name, single)
            : (null, null);

    private static string? RoundingInstruction(string name) =>
        name switch
        {
            "arm64.frintm" => "Floor",
            "arm64.frintp" => "Ceil",
            "arm64.frintn" => "Round",
            "arm64.fcvtms" => "FloorToInt",
            "arm64.fcvtps" => "CeilToInt",
            "arm64.fcvtns" => "RoundToInt",
            _ => null
        };

    /// <summary>取整到浮点的结果是 float；取整到整数的按指令写的整数宽度（只收 32 位，64 位整数不是 <c>…ToInt</c>）。</summary>
    private static TypeConstraint? Result(TypeConstraint type, string name, SemanticExpression operand) =>
        name.EndsWith("ToInt", StringComparison.Ordinal)
            ? type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } ? type : null
            : new TypeConstraint.Float(32, operand.Evidence);

    private static SemanticExpression Call(
        string name,
        SemanticExpression argument,
        TypeConstraint? type,
        SemanticExpression original,
        IMethodDeclarationLookup? methods)
    {
        if (type is null)
        {
            return original;
        }

        if (methods is not null && !methods.DeclaresMethod(Mathf, name, true, [new TypeConstraint.Float(32, argument.Evidence)]))
        {
            return MathCall(name, argument, type, original);
        }

        return MathfCall(name, argument, type, original);
    }

    /// <summary>
    /// Mathf 没有这个方法：写取整指令本身的语义。源式子已经是 <c>(T)Math.X((double)f)</c> 的照原样留着；单精度取整指令（frintm / fcvtms…）写成
    /// <c>(float)Math.Floor((double)f)</c> / <c>(int)Math.Floor((double)f)</c>（Round 都是银行家舍入，与 frintn / fcvtns 同）。
    /// </summary>
    private static SemanticExpression MathCall(string name, SemanticExpression argument, TypeConstraint type, SemanticExpression original)
    {
        if (original is SemanticExpression.Unary)
        {
            return original;
        }

        var operation = name.Replace("ToInt", string.Empty, StringComparison.Ordinal) switch
        {
            "Ceil" => "Ceiling",
            var other => other
        };
        var wide = new TypeConstraint.Float(64, argument.Evidence);
        var call = new SemanticExpression.Call(
            new MethodKey(new TypeKey("mscorlib.dll", "System", "Math"), operation),
            operation,
            null,
            [new SemanticExpression.Unary("float_convert", argument, wide, argument.Evidence)],
            CallDispatch.Direct,
            wide,
            original.Evidence,
            [wide]);
        return new SemanticExpression.Unary(
            type is TypeConstraint.Integer ? "int_convert" : "float_convert",
            call,
            type,
            original.Evidence);
    }

    private static SemanticExpression MathfCall(string name, SemanticExpression argument, TypeConstraint type, SemanticExpression original) =>
            new SemanticExpression.Call(
                new MethodKey(Mathf, name),
                name,
                null,
                [argument],
                CallDispatch.Direct,
                type,
                original.Evidence,
                [new TypeConstraint.Float(32, argument.Evidence)]);
}
