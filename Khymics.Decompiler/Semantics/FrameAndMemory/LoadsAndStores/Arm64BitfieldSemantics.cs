using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// ARM64 位域指令按 ARM 架构手册的定义写成移位与掩码（R 是寄存器宽度，M = 2^w - 1）：
/// <list type="bullet">
/// <item><c>ubfx(x, lsb, w)</c> = <c>(x &gt;&gt;&gt; lsb) &amp; M</c>；<c>sbfx</c> 是同一段按符号扩展：<c>(x &lt;&lt; (R-lsb-w)) &gt;&gt; (R-w)</c>；</item>
/// <item><c>ubfiz(x, lsb, w)</c> = <c>(x &amp; M) &lt;&lt; lsb</c>；<c>sbfiz</c> 先把低 w 位符号扩展（w = 32 就是 <c>(long)(int)x</c>）再左移；</item>
/// <item><c>bfi(d, x, lsb, w)</c> = <c>(d &amp; ~(M &lt;&lt; lsb)) | ((x &amp; M) &lt;&lt; lsb)</c>；
/// <c>bfxil(d, x, lsb, w)</c> = <c>(d &amp; ~M) | ((x &gt;&gt;&gt; lsb) &amp; M)</c>。</item>
/// </list>
/// 实参次序与提升一致：<c>ubfx/sbfx/ubfiz/sbfiz(源, lsb, 宽)</c>、<c>bfi/bfxil(目的, 源, lsb, 宽)</c>。
/// 只给前面没被别的趟认走、留到发射的那些用；立即数读不出或越界就不改。
/// </summary>
internal static class Arm64BitfieldSemantics
{
    public static SemanticExpression? Lower(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        var evidence = intrinsic.Evidence;
        var defaultWidth = intrinsic.Arguments.Length > 0 && intrinsic.Arguments[0] is var firstArg
            ? RegisterWidth(intrinsic, firstArg)
            : 32;
        if (intrinsic.Arguments.Any(argument => argument is not SemanticExpression.Constant)
            && intrinsic.Name is "arm64.ubfx" or "arm64.sbfx" or "arm64.ubfiz" or "arm64.sbfiz" or "arm64.bfi" or "arm64.bfxil" or "arm64.bfc")
        {
            intrinsic = intrinsic with { Arguments = [.. intrinsic.Arguments.Select(argument => AsInteger(argument, defaultWidth, evidence))] };
        }

        switch (intrinsic.Name)
        {
            case "arm64.ubfx" or "arm64.sbfx" or "arm64.ubfiz" or "arm64.sbfiz"
                when intrinsic.Arguments is [var source, var lsbArgument, var widthArgument]
                    && Field(lsbArgument, widthArgument, RegisterWidth(intrinsic, source)) is var (lsb, width, register):
            {
                var type = new TypeConstraint.Integer(register, Signedness.Signed, evidence);
                return intrinsic.Name switch
                {
                    "arm64.ubfx" => And(Shift(">>u", source, lsb, type, evidence), Mask(width, register, evidence), type, evidence),
                    "arm64.sbfx" => Shift(">>", Shift("<<", register == 32 ? NarrowTo32(source, evidence) : source, register - lsb - width, type, evidence), register - width, type, evidence),
                    "arm64.ubfiz" => Shift("<<", And(source, Mask(width, register, evidence), type, evidence), lsb, type, evidence),
                    _ => Shift("<<", SignExtendLow(source, width, register, type, evidence), lsb, type, evidence)
                };
            }

            case "arm64.bfc"
                when intrinsic.Arguments is [var dest, var bfcLsb, var bfcWidth]
                    && Field(bfcLsb, bfcWidth, RegisterWidth(intrinsic, dest)) is var (lsb, width, register):
            {
                var type = new TypeConstraint.Integer(register, Signedness.Signed, evidence);
                var mask = MaskValue(width, register);
                return And(dest, Constant(~(mask << lsb) & RegisterMask(register), register, evidence), type, evidence);
            }

            case "arm64.bfi" or "arm64.bfxil"
                when intrinsic.Arguments is [var destination, var source, var lsbArgument, var widthArgument]
                    && Field(lsbArgument, widthArgument, RegisterWidth(intrinsic, destination)) is var (lsb, width, register):
            {
                var type = new TypeConstraint.Integer(register, Signedness.Signed, evidence);
                var mask = MaskValue(width, register);
                if (intrinsic.Name == "arm64.bfi")
                {
                    var kept = And(destination, Constant(~(mask << lsb) & RegisterMask(register), register, evidence), type, evidence);
                    var inserted = Shift("<<", And(source, Mask(width, register, evidence), type, evidence), lsb, type, evidence);
                    return new SemanticExpression.Binary("|", kept, inserted, type, evidence);
                }

                var high = And(destination, Constant(~mask & RegisterMask(register), register, evidence), type, evidence);
                var low = And(Shift(">>u", source, lsb, type, evidence), Mask(width, register, evidence), type, evidence);
                return new SemanticExpression.Binary("|", high, low, type, evidence);
            }

            default:
                return null;
        }
    }

    /// <summary>
    /// 布尔进位运算要先变成 0/1：<c>b</c> 是 <c>b ? 1 : 0</c>，对布尔按位取反的 <c>~b</c>（<c>eor w, w, #1</c> 的结果）
    /// 是 <c>b ? 0 : 1</c>。不然发射出来就是 <c>long | bool</c>，编不过。
    /// </summary>
    private static SemanticExpression AsInteger(SemanticExpression value, int targetWidth, EvidenceSet evidence)
    {
        var width = targetWidth == 64 ? 64 : 32;
        var type = new TypeConstraint.Integer(width, Signedness.Signed, evidence);
        SemanticExpression Choose(SemanticExpression condition, long whenTrue, long whenFalse)
        {
            object tVal = width == 64 ? whenTrue : (int)whenTrue;
            object fVal = width == 64 ? whenFalse : (int)whenFalse;
            return new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                [condition, new SemanticExpression.Constant(tVal, type, evidence), new SemanticExpression.Constant(fVal, type, evidence)],
                type,
                evidence);
        }

        return value switch
        {
            SemanticExpression.Unary { Operator: "~" or "!", Operand: var flag } when IsBooleanValue(flag) => Choose(flag, 0, 1),
            _ when IsBooleanValue(value) => Choose(value, 1, 0),
            _ => value
        };
    }

    private static bool IsBooleanValue(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Integer { Width: 1 }
        || expression.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } key }
            && Model.TypeKey.IsCoreLibAssembly(key.Assembly);

    /// <summary>寄存器宽度：结果的整数宽度，其次是操作数的；都说不清按 64 位。</summary>
    private static int RegisterWidth(SemanticExpression.RuntimeIntrinsic intrinsic, SemanticExpression operand) =>
        intrinsic.Type is TypeConstraint.Integer { Width: 32 or 64 } result
            ? result.Width
            : operand.Type is TypeConstraint.Integer { Width: 32 or 64 } input
                ? input.Width
                : 64;

    private static (int Lsb, int Width, int Register)? Field(SemanticExpression lsbArgument, SemanticExpression widthArgument, int register) =>
        SemanticConstants.TryInt64(lsbArgument, out var lsb)
        && SemanticConstants.TryInt64(widthArgument, out var width)
        && lsb >= 0 && width >= 1 && lsb + width <= 64
            // 位域跨过 32 位就是 X 寄存器的指令（`mov w0, #1; bfi x0, x20, #32, #32`），类型看着是 32 位的只是目的寄存器上一次写的宽度。
            ? ((int)lsb, (int)width, lsb + width > register ? 64 : register)
            : null;

    private static long MaskValue(int width, int register) =>
        width >= 64 ? -1L : (1L << width) - 1;

    private static long RegisterMask(int register) => register >= 64 ? -1L : (1L << register) - 1;

    private static SemanticExpression Mask(int width, int register, EvidenceSet evidence) =>
        Constant(MaskValue(width, register), register, evidence);

    private static SemanticExpression Constant(long value, int register, EvidenceSet evidence) =>
        new SemanticExpression.Constant(
            register == 32 ? unchecked((int)value) : value,
            new TypeConstraint.Integer(register, Signedness.Signed, evidence),
            evidence);

    private static SemanticExpression And(SemanticExpression left, SemanticExpression right, TypeConstraint type, EvidenceSet evidence) =>
        new SemanticExpression.Binary("&", left, right, type, evidence);

    private static SemanticExpression Shift(string @operator, SemanticExpression value, int amount, TypeConstraint type, EvidenceSet evidence) =>
        amount == 0
            ? value
            : new SemanticExpression.Binary(
                @operator,
                value,
                new SemanticExpression.Constant(amount, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                type,
                evidence);

    private static SemanticExpression NarrowTo32(SemanticExpression value, EvidenceSet evidence) =>
        value.Type is TypeConstraint.Integer { Width: <= 32 }
            ? value
            : new SemanticExpression.Unary("truncate", value, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);

    /// <summary>低 w 位按符号扩展到寄存器宽度：w = 32、寄存器 64 位时就是 <c>(long)(int)x</c>。</summary>
    private static SemanticExpression SignExtendLow(SemanticExpression value, int width, int register, TypeConstraint type, EvidenceSet evidence)
    {
        if (width == register)
        {
            return value;
        }

        if (width == 32 && register == 64)
        {
            var narrow = new SemanticExpression.Unary(
                "truncate",
                value,
                new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                evidence);
            return new SemanticExpression.Unary("sign_extend", narrow, type, evidence);
        }

        var shiftedInput = register == 64 && value.Type is not TypeConstraint.Integer { Width: 64 }
            ? new SemanticExpression.Unary("cast", value, type, evidence)
            : value;
        return Shift(">>", Shift("<<", shiftedInput, register - width, type, evidence), register - width, type, evidence);
    }
}
