using System.Collections.Immutable;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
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
            ["fmodf"] = new("fmod", 2, true, "%"),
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
            ["fmod"] = new("fmod", 2, false, "%")
        };

    public static bool TryBind(
        string symbol,
        TypeKey? unityMathf,
        EvidenceSet evidence,
        out CallTargetBinding binding) =>
        TryBind(symbol, unityMathf, evidence, out binding, "mscorlib.dll", 0, 8);

    public static bool TryBind(
        string symbol,
        TypeKey? unityMathf,
        EvidenceSet evidence,
        out CallTargetBinding binding,
        string coreLibAssembly,
        TargetAbiSpec abiSpec)
    {
        ArgumentNullException.ThrowIfNull(abiSpec);
        return TryBindCore(
            symbol,
            unityMathf,
            evidence,
            out binding,
            coreLibAssembly,
            abiSpec,
            abiSpec.IntArgBaseIndex,
            abiSpec.FloatArgBaseIndex);
    }

    public static bool TryBind(
        string symbol,
        TypeKey? unityMathf,
        EvidenceSet evidence,
        out CallTargetBinding binding,
        string coreLibAssembly,
        int intArgBase = 0,
        int floatArgBase = 8) =>
        TryBindCore(
            symbol,
            unityMathf,
            evidence,
            out binding,
            coreLibAssembly,
            abiSpec: null,
            intArgBase,
            floatArgBase);

    private static bool TryBindCore(
        string symbol,
        TypeKey? unityMathf,
        EvidenceSet evidence,
        out CallTargetBinding binding,
        string coreLibAssembly,
        TargetAbiSpec? abiSpec,
        int intArgBase,
        int floatArgBase)
    {
        binding = default!;
        var mathFType = coreLibAssembly == "mscorlib.dll" ? MathF : new TypeKey(coreLibAssembly, "System", "MathF");
        var mathType = coreLibAssembly == "mscorlib.dll" ? Math : new TypeKey(coreLibAssembly, "System", "Math");
        var name = ElfPltSymbols.StripVersion(symbol);
        if (name.Length > 1 && name[0] == '_' && name[1] != '_'
            && !Functions.ContainsKey(name)
            && (Functions.ContainsKey(name[1..]) || name[1..] is "ldexpf" or "ldexp"))
        {
            name = name[1..];
        }

        var isStackOnlyAbi = abiSpec is not null
            && abiSpec.FloatArgumentRegisters.Count == 0
            && abiSpec.IntArgumentRegisters.Count == 0;
        var isUnifiedSlots = abiSpec is { ShadowSpaceBytes: > 0 };

        // ldexpf(x, n) = x·2ⁿ：x 在 s0 / d0、n 在 w0，结果在 s0 / d0。clang 把整数次幂的 powf(2, (float)n)（Mathf.Pow(2, n)、
        // Math.Pow(2, n)）规范成 ldexpf(1, n)；没绑上时结果那颗 v0 被当成调用破坏，`Invoke(name, (float)Math.Pow(2, k))` 的实参就丢了。
        // BCL 里一一对应的是 ScaleB(x, n)。
        if (name is "ldexpf" or "ldexp")
        {
            var single = name == "ldexpf";
            var real = new TypeConstraint.Float(single ? 32 : 64, evidence);
            ImmutableArray<int> ldexpArgs;
            if (isUnifiedSlots)
            {
                // Win64 统一槽位：slot 0 -> xmm0 (floatArgBase + 0), slot 1 -> rdx (intArgBase + 1)
                ldexpArgs = [floatArgBase, intArgBase + 1];
            }
            else if (isStackOnlyAbi)
            {
                // x86 cdecl/stdcall：所有实参依次入栈（float 占 4B，double 占 8B）
                ldexpArgs =
                [
                    Aapcs64CallArgumentMap.StackInputIndex(0),
                    Aapcs64CallArgumentMap.StackInputIndex(single ? 4 : 8)
                ];
            }
            else
            {
                ldexpArgs = [floatArgBase, intArgBase];
            }

            binding = new CallTargetBinding(
                new MethodKey(single ? mathFType : mathType, "ScaleB"),
                "ScaleB",
                CallDispatch.Direct,
                null,
                ldexpArgs,
                real,
                [real, new TypeConstraint.Integer(32, Signedness.Signed, evidence)]);
            return true;
        }

        if (!Functions.TryGetValue(name, out var function))
        {
            return false;
        }

        var owner = function.IsFloat
            ? unityMathf ?? mathFType
            : mathType;
        var scalar = new TypeConstraint.Float(function.IsFloat ? 32 : 64, evidence);
        TypeConstraint typed = scalar;
        var parameters = ImmutableArray.CreateRange(
            Enumerable.Repeat(typed, function.Arity));
        ImmutableArray<int> arguments;
        if (isStackOnlyAbi)
        {
            var argBytes = function.IsFloat ? 4 : 8;
            arguments = ImmutableArray.CreateRange(
                Enumerable.Range(0, function.Arity)
                    .Select(index => Aapcs64CallArgumentMap.StackInputIndex(index * argBytes)));
        }
        else if (abiSpec?.Abi.Architecture == TargetArchitecture.Arm32 && !function.IsFloat)
        {
            // AAPCS32 VFP：s0..s15 下每个 double 占偶数对齐的一对 s 寄存器（d0=s0/s1, d1=s2/s3）
            var argBuilder = ImmutableArray.CreateBuilder<int>(function.Arity);
            var floatIndex = 0;
            for (var i = 0; i < function.Arity; i++)
            {
                floatIndex = (floatIndex + 1) & ~1;
                argBuilder.Add(floatArgBase + floatIndex);
                floatIndex += 2;
            }

            arguments = argBuilder.MoveToImmutable();
        }
        else
        {
            arguments = ImmutableArray.CreateRange(
                Enumerable.Range(0, function.Arity).Select(index => floatArgBase + index));
        }

        binding = new CallTargetBinding(
            new MethodKey(owner, function.Name),
            function.Name,
            CallDispatch.Direct,
            null,
            arguments,
            scalar,
            parameters)
        {
            LoweredBinaryOperator = function.BinaryOperator
        };
        return true;
    }

    private readonly record struct LibmFunction(string Name, int Arity, bool IsFloat, string? BinaryOperator = null);
}
