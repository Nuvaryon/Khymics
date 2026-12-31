using System.Reflection;
using System.Runtime.Loader;
using Khymics.Decompiler.Emit;
using Microsoft.CodeAnalysis;

namespace Khymics.Decompiler.Verification;

/// <summary>一次方法调用的运行结果（正常返回值或抛出的异常类型与消息），用于行为等价性比对。</summary>
public sealed record ExecutionOutcome(
    bool Threw,
    object? Value,
    Type? ExceptionType,
    string? ExceptionMessage)
{
    public static ExecutionOutcome Returned(object? value) => new(false, value, null, null);

    public static ExecutionOutcome Faulted(Exception exception) =>
        new(true, null, exception.GetType(), exception.Message);
}

/// <summary>
/// 已通过 Roslyn 实编并加载到可回收 <see cref="AssemblyLoadContext"/> 中的反编译程序集，
/// 支持真实调用方法验证运行行为等价性，并在 <see cref="Dispose"/> 时自动卸载。
/// </summary>
public sealed class LoadedDecompiledAssembly : IDisposable
{
    private readonly CollectibleLoadContext _context;

    internal LoadedDecompiledAssembly(
        CollectibleLoadContext context,
        Assembly assembly,
        WholeAssemblyAuditResult audit)
    {
        _context = context;
        Assembly = assembly;
        Audit = audit;
    }

    public Assembly Assembly { get; }

    public WholeAssemblyAuditResult Audit { get; }

    public Type GetRequiredType(string fullName) =>
        Assembly.GetType(fullName, throwOnError: false, ignoreCase: false)
        ?? throw new InvalidOperationException($"已编译程序集中不存在类型 {fullName}。");

    public object? InvokeStatic(string typeName, string methodName, params object?[]? arguments)
    {
        var type = GetRequiredType(typeName);
        var args = arguments ?? [];
        var method = ResolveMethod(type, methodName, BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static, args);
        try
        {
            return method.Invoke(null, args);
        }
        catch (TargetInvocationException tie) when (tie.InnerException is not null)
        {
            throw tie.InnerException;
        }
    }

    public object CreateInstance(string typeName, params object?[]? arguments)
    {
        var type = GetRequiredType(typeName);
        var instance = Activator.CreateInstance(
            type,
            BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance,
            binder: null,
            args: arguments,
            culture: null);
        return instance ?? throw new InvalidOperationException($"无法实例化类型 {typeName}。");
    }

    public object? InvokeInstance(object instance, string methodName, params object?[]? arguments)
    {
        ArgumentNullException.ThrowIfNull(instance);
        var args = arguments ?? [];
        var method = ResolveMethod(instance.GetType(), methodName, BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance, args);
        try
        {
            return method.Invoke(instance, args);
        }
        catch (TargetInvocationException tie) when (tie.InnerException is not null)
        {
            throw tie.InnerException;
        }
    }

    public void Dispose() => _context.Unload();

    private static MethodInfo ResolveMethod(Type type, string methodName, BindingFlags flags, object?[] args)
    {
        var candidates = type.GetMethods(flags)
            .Where(m => string.Equals(m.Name, methodName, StringComparison.Ordinal)
                && m.GetParameters().Length == args.Length)
            .ToArray();
        if (candidates.Length == 1)
        {
            return candidates[0];
        }

        var bestScore = -1;
        var bestMatches = new List<MethodInfo>();
        foreach (var candidate in candidates)
        {
            var parameters = candidate.GetParameters();
            var compatible = true;
            var score = 0;
            for (var i = 0; i < parameters.Length; i++)
            {
                var paramType = parameters[i].ParameterType;
                var targetType = paramType.IsByRef ? paramType.GetElementType()! : paramType;
                if (args[i] is null)
                {
                    if (targetType.IsValueType && Nullable.GetUnderlyingType(targetType) is null)
                    {
                        compatible = false;
                        break;
                    }

                    score += Nullable.GetUnderlyingType(targetType) is not null ? 2 : 1;
                }
                else
                {
                    var argType = args[i]!.GetType();
                    if (targetType == argType)
                    {
                        score += 3;
                    }
                    else if (targetType.IsInstanceOfType(args[i]))
                    {
                        score += 1;
                    }
                    else
                    {
                        compatible = false;
                        break;
                    }
                }
            }

            if (!compatible)
            {
                continue;
            }

            if (score > bestScore)
            {
                bestScore = score;
                bestMatches.Clear();
                bestMatches.Add(candidate);
            }
            else if (score == bestScore)
            {
                bestMatches.Add(candidate);
            }
        }

        if (bestMatches.Count > 1)
        {
            throw new AmbiguousMatchException($"方法 {type.FullName}.{methodName} 存在 {bestMatches.Count} 个同等匹配的重载。");
        }

        return bestMatches.Count == 1
            ? bestMatches[0]
            : throw new MissingMethodException(type.FullName, methodName);
    }

    internal sealed class CollectibleLoadContext() : AssemblyLoadContext(isCollectible: true)
    {
        protected override Assembly? Load(AssemblyName assemblyName) => null;
    }
}

/// <summary>
/// 端到端行为等价性验证夹具：将反编译产出的 C# 源码通过 Roslyn 真实编译为 .NET 程序集并加载执行，
/// 以真实运行时返回值/状态/异常来证明反编译代码不仅语法合法，而且行为与原始语义位级等价。
/// </summary>
public static class BehavioralEquivalenceHarness
{
    public static LoadedDecompiledAssembly CompileAndLoad(
        string source,
        IReadOnlyList<MetadataReference>? additionalReferences = null,
        bool includeIntrinsics = false,
        bool allowUnsafe = true,
        string assemblyName = "DecompiledEquivalence")
    {
        var sources = new Dictionary<string, string>(StringComparer.Ordinal)
        {
            ["Decompiled.cs"] = source
        };
        if (includeIntrinsics)
        {
            sources["Il2CppIntrinsics.g.cs"] = IntrinsicSupportSource.Source;
        }

        return CompileAndLoad(sources, additionalReferences, allowUnsafe, assemblyName);
    }

    public static LoadedDecompiledAssembly CompileAndLoad(
        IReadOnlyDictionary<string, string> sources,
        IReadOnlyList<MetadataReference>? additionalReferences = null,
        bool allowUnsafe = true,
        string assemblyName = "DecompiledEquivalence")
    {
        var audit = CSharpCompilationAudit.AuditAssembly(
            sources,
            additionalReferences,
            allowUnsafe: allowUnsafe,
            emitPe: true,
            assemblyName: assemblyName);
        if (!audit.EmitSucceeded || audit.EmittedAssemblyBytes is null)
        {
            var summary = string.Join(
                Environment.NewLine,
                audit.Errors.Select(e => $"{e.Id} {e.FilePath}:{e.Line}:{e.Column} {e.Message}"));
            var preview = string.Join(
                Environment.NewLine,
                sources.Select(kv => $"--- {kv.Key} ---{Environment.NewLine}{kv.Value}"));
            throw new InvalidOperationException($"反编译源码未通过 Roslyn 实编：{Environment.NewLine}{summary}{Environment.NewLine}{preview}");
        }

        var context = new LoadedDecompiledAssembly.CollectibleLoadContext();
        using var stream = new MemoryStream(audit.EmittedAssemblyBytes);
        var assembly = context.LoadFromStream(stream);
        return new LoadedDecompiledAssembly(context, assembly, audit);
    }

    public static ExecutionOutcome Capture(Func<object?> action)
    {
        ArgumentNullException.ThrowIfNull(action);
        try
        {
            return ExecutionOutcome.Returned(action());
        }
        catch (Exception ex)
        {
            return ExecutionOutcome.Faulted(ex);
        }
    }

    /// <summary>
    /// 位级等价性比对：正常返回要求值（含 float/double NaN 与 -0.0/+0.0 位模式、数组逐元素）完全一致；
    /// 异常返回要求异常类型一致（不强制要求本地化异常消息逐字一致，除非显式比对）。
    /// </summary>
    public static bool OutcomesMatch(ExecutionOutcome expected, ExecutionOutcome actual)
    {
        if (expected.Threw != actual.Threw)
        {
            return false;
        }

        if (expected.Threw)
        {
            return expected.ExceptionType == actual.ExceptionType
                || (expected.ExceptionType is not null
                    && actual.ExceptionType is not null
                    && string.Equals(expected.ExceptionType.FullName, actual.ExceptionType.FullName, StringComparison.Ordinal));
        }

        return ValuesBitEqual(expected.Value, actual.Value);
    }

    public static bool ValuesBitEqual(object? expected, object? actual)
    {
        if (ReferenceEquals(expected, actual))
        {
            return true;
        }

        if (expected is null || actual is null)
        {
            return false;
        }

        if (expected is float ef && actual is float af)
        {
            return BitConverter.SingleToInt32Bits(ef) == BitConverter.SingleToInt32Bits(af);
        }

        if (expected is double ed && actual is double ad)
        {
            return BitConverter.DoubleToInt64Bits(ed) == BitConverter.DoubleToInt64Bits(ad);
        }

        if (expected is Array ea && actual is Array aa)
        {
            if (ea.Rank != aa.Rank || ea.Length != aa.Length
                || !string.Equals(ea.GetType().FullName, aa.GetType().FullName, StringComparison.Ordinal))
            {
                return false;
            }

            if (ea.Rank == 1)
            {
                for (var i = 0; i < ea.Length; i++)
                {
                    if (!ValuesBitEqual(ea.GetValue(i), aa.GetValue(i)))
                    {
                        return false;
                    }
                }

                return true;
            }

            for (var dim = 0; dim < ea.Rank; dim++)
            {
                if (ea.GetLength(dim) != aa.GetLength(dim) || ea.GetLowerBound(dim) != aa.GetLowerBound(dim))
                {
                    return false;
                }
            }

            var indices = new int[ea.Rank];
            for (var dim = 0; dim < ea.Rank; dim++)
            {
                indices[dim] = ea.GetLowerBound(dim);
            }

            for (var flat = 0; flat < ea.Length; flat++)
            {
                if (!ValuesBitEqual(ea.GetValue(indices), aa.GetValue(indices)))
                {
                    return false;
                }

                for (var dim = ea.Rank - 1; dim >= 0; dim--)
                {
                    indices[dim]++;
                    if (indices[dim] < ea.GetLowerBound(dim) + ea.GetLength(dim))
                    {
                        break;
                    }

                    indices[dim] = ea.GetLowerBound(dim);
                }
            }

            return true;
        }

        // 值类型结构体按字段递归做位级比对（捕获 struct 内 -0.0f vs +0.0f、NaN、以及跨 ALC 的同构值类型）。
        var expectedType = expected.GetType();
        var actualType = actual.GetType();
        if (expectedType.IsValueType && actualType.IsValueType
            && !expectedType.IsPrimitive && !expectedType.IsEnum && expected is not decimal
            && string.Equals(expectedType.FullName, actualType.FullName, StringComparison.Ordinal))
        {
            const System.Reflection.BindingFlags fieldFlags =
                System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.Public | System.Reflection.BindingFlags.NonPublic;
            var expectedFields = expectedType.GetFields(fieldFlags);
            var actualFields = actualType.GetFields(fieldFlags);
            if (expectedFields.Length == actualFields.Length)
            {
                var actualByName = actualFields.ToDictionary(f => f.Name, StringComparer.Ordinal);
                for (var i = 0; i < expectedFields.Length; i++)
                {
                    if (!actualByName.TryGetValue(expectedFields[i].Name, out var actualField)
                        || !ValuesBitEqual(expectedFields[i].GetValue(expected), actualField.GetValue(actual)))
                    {
                        return false;
                    }
                }

                return true;
            }
        }

        return Equals(expected, actual);
    }

    public static BehavioralEquivalenceMetrics VerifyDifferentialCases(
        LoadedDecompiledAssembly loaded,
        string typeName,
        string methodName,
        IEnumerable<(string Label, object?[] Arguments, Func<object?> Reference)> cases)
    {
        var total = 0;
        var passed = 0;
        var failures = new List<string>();
        foreach (var (label, arguments, reference) in cases)
        {
            total++;
            // 在调用参考实现前先深拷贝可变参数（数组等），防止 reference 就地修改入参污染待测反编译方法的输入。
            var actualArgs = CloneArguments(arguments);
            var expected = Capture(reference);
            var actual = Capture(() => loaded.InvokeStatic(typeName, methodName, actualArgs));
            if (OutcomesMatch(expected, actual))
            {
                passed++;
            }
            else
            {
                failures.Add($"{typeName}.{methodName}[{label}]: expected={FormatOutcome(expected)}, actual={FormatOutcome(actual)}");
            }
        }

        return new BehavioralEquivalenceMetrics(total, passed, total - passed, failures);
    }

    private static object?[] CloneArguments(object?[] arguments)
    {
        if (arguments.Length == 0)
        {
            return arguments;
        }

        var copy = new object?[arguments.Length];
        for (var i = 0; i < arguments.Length; i++)
        {
            copy[i] = CloneValue(arguments[i]);
        }

        return copy;
    }

    private static object? CloneValue(object? value)
    {
        if (value is Array array)
        {
            var cloned = (Array)array.Clone();
            var elementType = array.GetType().GetElementType()!;
            if (!elementType.IsValueType && cloned.Length > 0)
            {
                if (array.Rank == 1)
                {
                    for (var i = 0; i < cloned.Length; i++)
                    {
                        cloned.SetValue(CloneValue(cloned.GetValue(i)), i);
                    }
                }
                else
                {
                    var indices = new int[array.Rank];
                    for (var dim = 0; dim < array.Rank; dim++)
                    {
                        indices[dim] = array.GetLowerBound(dim);
                    }

                    for (var flat = 0; flat < cloned.Length; flat++)
                    {
                        cloned.SetValue(CloneValue(cloned.GetValue(indices)), indices);
                        for (var dim = array.Rank - 1; dim >= 0; dim--)
                        {
                            indices[dim]++;
                            if (indices[dim] < array.GetLowerBound(dim) + array.GetLength(dim))
                            {
                                break;
                            }

                            indices[dim] = array.GetLowerBound(dim);
                        }
                    }
                }
            }

            return cloned;
        }

        return value is ICloneable cloneable ? cloneable.Clone() : value;
    }

    private static string FormatOutcome(ExecutionOutcome outcome) =>
        outcome.Threw
            ? $"throws {outcome.ExceptionType?.Name}({outcome.ExceptionMessage})"
            : $"returns {outcome.Value ?? "<null>"}";
}
