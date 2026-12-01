using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Benchmarking;

/// <summary>
/// C 运行时 <c>libm</c> 的 float/double 入口对应 BCL <c>MathF</c>/<c>Math</c>，
/// 以及 Unity <c>Mathf</c> 那一层同名包装。IL2CPP 常把 <c>Mathf.Sin</c> 内联成
/// 对 <c>sinf@PLT</c> 的直接 <c>bl</c>，script.json 里的包装入口对不上。
/// </summary>
public static class LibmMathBindings
{
    private static readonly TypeKey MathF = new("mscorlib.dll", "System", "MathF");
    private static readonly TypeKey Math = new("mscorlib.dll", "System", "Math");

    public static TypeKey? UnityMathfFrom(IEnumerable<ScriptMethodRecord> records)
    {
        foreach (var record in records)
        {
            if (record.Name.StartsWith("UnityEngine.Mathf$$", StringComparison.Ordinal))
            {
                return record.Method.DeclaringType;
            }
        }

        return null;
    }

    private static readonly Dictionary<string, LibmFunction> Functions =
        new(StringComparer.Ordinal)
        {
            ["sinf"] = new("Sin", 1, true),
            ["cosf"] = new("Cos", 1, true),
            ["tanf"] = new("Tan", 1, true),
            ["asinf"] = new("Asin", 1, true),
            ["acosf"] = new("Acos", 1, true),
            ["atanf"] = new("Atan", 1, true),
            ["atan2f"] = new("Atan2", 2, true),
            ["sinhf"] = new("Sinh", 1, true),
            ["coshf"] = new("Cosh", 1, true),
            ["tanhf"] = new("Tanh", 1, true),
            ["expf"] = new("Exp", 1, true),
            ["exp2f"] = new("Exp2", 1, true),
            ["logf"] = new("Log", 1, true),
            ["log10f"] = new("Log10", 1, true),
            ["powf"] = new("Pow", 2, true),
            ["sqrtf"] = new("Sqrt", 1, true),
            ["floorf"] = new("Floor", 1, true),
            ["ceilf"] = new("Ceil", 1, true),
            ["roundf"] = new("Round", 1, true),
            ["fabsf"] = new("Abs", 1, true),
            ["fminf"] = new("Min", 2, true),
            ["fmaxf"] = new("Max", 2, true),
            ["fmodf"] = new("fmod", 2, true),
            ["sin"] = new("Sin", 1, false),
            ["cos"] = new("Cos", 1, false),
            ["tan"] = new("Tan", 1, false),
            ["asin"] = new("Asin", 1, false),
            ["acos"] = new("Acos", 1, false),
            ["atan"] = new("Atan", 1, false),
            ["atan2"] = new("Atan2", 2, false),
            ["sinh"] = new("Sinh", 1, false),
            ["cosh"] = new("Cosh", 1, false),
            ["tanh"] = new("Tanh", 1, false),
            ["exp"] = new("Exp", 1, false),
            ["exp2"] = new("Exp2", 1, false),
            ["log"] = new("Log", 1, false),
            ["log10"] = new("Log10", 1, false),
            ["pow"] = new("Pow", 2, false),
            ["sqrt"] = new("Sqrt", 1, false),
            ["floor"] = new("Floor", 1, false),
            ["ceil"] = new("Ceil", 1, false),
            ["round"] = new("Round", 1, false),
            ["fabs"] = new("Abs", 1, false),
            ["fmin"] = new("Min", 2, false),
            ["fmax"] = new("Max", 2, false),
            ["fmod"] = new("fmod", 2, false)
        };

    public static bool TryBind(
        string symbol,
        TypeKey? unityMathf,
        EvidenceSet evidence,
        out CallTargetBinding binding)
    {
        binding = default!;
        var name = ElfPltSymbols.StripVersion(symbol);
        // ldexpf(x, n) = x·2ⁿ：x 在 s0 / d0、n 在 w0，结果在 s0 / d0。clang 把整数次幂的 powf(2, (float)n)（Mathf.Pow(2, n)、
        // Math.Pow(2, n)）规范成 ldexpf(1, n)；没绑上时结果那颗 v0 被当成调用破坏，`Invoke(name, (float)Math.Pow(2, k))` 的实参就丢了。
        // BCL 里一一对应的是 ScaleB(x, n)。
        if (name is "ldexpf" or "ldexp")
        {
            var single = name == "ldexpf";
            var real = new TypeConstraint.Float(single ? 32 : 64, evidence);
            binding = new CallTargetBinding(
                new MethodKey(single ? MathF : Math, "ScaleB"),
                "ScaleB",
                CallDispatch.Direct,
                null,
                [8, 0],
                real,
                [real, new TypeConstraint.Integer(32, Signedness.Signed, evidence)]);
            return true;
        }

        if (!Functions.TryGetValue(name, out var function))
        {
            return false;
        }

        var owner = function.IsFloat
            ? unityMathf ?? MathF
            : Math;
        var scalar = new TypeConstraint.Float(function.IsFloat ? 32 : 64, evidence);
        TypeConstraint typed = scalar;
        var parameters = ImmutableArray.CreateRange(
            Enumerable.Repeat(typed, function.Arity));
        var arguments = ImmutableArray.CreateRange(
            Enumerable.Range(0, function.Arity).Select(index => 8 + index));
        binding = new CallTargetBinding(
            new MethodKey(owner, function.Name),
            function.Name,
            CallDispatch.Direct,
            null,
            arguments,
            scalar,
            parameters);
        return true;
    }

    private readonly record struct LibmFunction(string Name, int Arity, bool IsFloat);
}
