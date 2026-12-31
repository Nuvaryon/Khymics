using System.Collections.Concurrent;
using Khymics.Decompiler.Benchmarking;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 经传参寄存器交给直接调用的帧对象至少有多大（metadata 签名 + 目标 ABI）：值类型实例方法的 this 指着整颗声明类型的值，
/// sret 缓冲（如 AAPCS64 <c>x8</c>、AAPCS32 <c>r0</c>、Win64 <c>rcx</c>、SysV x64 <c>rdi</c>）是整颗返回值，
/// 按引用传的间接值类型实参、ref / out 值类型形参指着整颗形参类型的值。
/// 被调方的机器码只说明它读写到哪儿（<see cref="ElfPointerExtent"/>）：按被调方碰到的范围切会把大结构体散成几段，
/// 对象的范围取两者中大的那个。
/// 为保证 ICF（相同代码折叠）安全，地址级查询仅在同址全部候选记录一致同意同一字节大小时才给出下限，分歧则返回 <see langword="null"/>；
/// 已知目标记录或 <see cref="MethodKey"/> 时可直接调用单记录重载消除 ICF 混淆。
/// </summary>
internal sealed class DeclaredArgumentObjects(
    IEnumerable<ScriptMethodRecord> records,
    ScriptSignatureTypeModel signatures,
    IAbiLayoutClassifier abi,
    IInstanceFieldLookup? fields,
    TargetAbiSpec? targetAbi = null,
    IAbiClassifier? abiClassifier = null)
{
    private readonly TargetAbiSpec _abiSpec = targetAbi
        ?? abi.AbiClassifier?.AbiSpec
        ?? abi.AbiDescriptor.Abi.ToSpec();

    private readonly TargetAbiDescriptor _abiDescriptor = targetAbi is not null
        ? TargetAbiDescriptor.For(targetAbi.Abi)
        : abi.AbiDescriptor;

    private readonly IAbiClassifier _abiClassifier = abiClassifier
        ?? abi.AbiClassifier
        ?? MachineAnalysisBackendRegistry.TryCreate(
            (targetAbi ?? abi.AbiDescriptor.Abi.ToSpec()).Abi.Architecture,
            (targetAbi ?? abi.AbiDescriptor.Abi.ToSpec()).Abi)?.GetAbiClassifier((targetAbi ?? abi.AbiDescriptor.Abi.ToSpec()).Abi)
        ?? Aapcs64Abi.Instance;

    private readonly IAbiValueTypeLayout _abiLayout = ValueTypeAbiLayout.For(
        targetAbi ?? abi.AbiClassifier?.AbiSpec ?? abi.AbiDescriptor.Abi.ToSpec());

    private readonly Dictionary<ulong, ScriptMethodRecord[]> _records = records
        .Where(record => record.Address != 0)
        .GroupBy(record => record.Address)
        .ToDictionary(group => group.Key, group => group.ToArray());

    private readonly ConcurrentDictionary<(ulong Target, string Register), long?> _cache = new();

    /// <summary>交给 <paramref name="target"/> 的 <paramref name="register"/> 指着的对象至少多少字节；ICF 分歧或说不清时为 null。</summary>
    public long? Bytes(ulong target, string register) =>
        _cache.GetOrAdd((target, register), key => Compute(key.Target, key.Register));

    /// <summary>按已解析出的具体 <see cref="ScriptMethodRecord"/> 查询 <paramref name="register"/> 指着的对象至少多少字节，不与同址 ICF 兄弟记录混淆。</summary>
    public long? Bytes(ScriptMethodRecord record, string register)
    {
        ArgumentNullException.ThrowIfNull(record);
        return signatures.TryGetCallSignature(record, out var signature, out _)
            ? Bytes(record, signature, register)
            : null;
    }

    /// <summary>按具体 <see cref="MethodKey"/> 与目标地址查询 <paramref name="register"/> 指着的对象至少多少字节。</summary>
    public long? Bytes(MethodKey method, ulong target, string register)
    {
        if (!_records.TryGetValue(target, out var candidates))
        {
            return null;
        }

        var matched = candidates.FirstOrDefault(candidate => candidate.Method == method)
            ?? candidates.FirstOrDefault(candidate => candidate.Method.Token is { } tok && tok == method.Token);
        return matched is not null ? Bytes(matched, register) : Bytes(target, register);
    }

    /// <summary>IL2CPP_TRACE_DECLAREDOBJ=1：每次查询的结果与原因。</summary>
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DECLAREDOBJ") == "1";

    private long? Compute(ulong target, string register)
    {
        if (!_records.TryGetValue(target, out var candidates) || candidates.Length == 0)
        {
            if (Trace)
            {
                Console.Error.WriteLine($"[declared-obj] 0x{target:X} {register} → 无脚本记录");
            }

            return null;
        }

        long? agreed = null;
        var hasValue = false;
        foreach (var record in candidates)
        {
            if (!signatures.TryGetCallSignature(record, out var signature, out _))
            {
                if (Trace)
                {
                    Console.Error.WriteLine($"[declared-obj] 0x{target:X} {register} {record.Method} → 签名解析不出");
                }

                // 多条 ICF 记录中只要有记录无法解析签名，就不能把同址其它记录的大小强加给它。
                if (candidates.Length > 1)
                {
                    return null;
                }

                continue;
            }

            var bytes = Bytes(record, signature, register);
            if (Trace)
            {
                Console.Error.WriteLine($"[declared-obj] 0x{target:X} {register} {record.Method} static={signature.IsStatic} → {bytes?.ToString() ?? "-"}");
            }

            if (bytes is not { } found)
            {
                // 同址一个候选在该寄存器上没有值类型范围（例如 object/非值类型），与有值的兄弟分歧时保守退回 null。
                if (hasValue)
                {
                    return null;
                }

                continue;
            }

            if (!hasValue)
            {
                agreed = found;
                hasValue = true;
            }
            else if (agreed != found)
            {
                return null;
            }
        }

        // 若首个候选为 null 而后续候选给出大小，candidates.Length > 1 时亦存在分歧，只有单候选或全部一致同意才返回。
        if (hasValue && candidates.Length > 1)
        {
            foreach (var record in candidates)
            {
                if (!signatures.TryGetCallSignature(record, out var sig, out _) || Bytes(record, sig, register) != agreed)
                {
                    return null;
                }
            }
        }

        return agreed;
    }

    private long? Bytes(ScriptMethodRecord record, ScriptSignatureTypeModel.ScriptParsedSignature signature, string register)
    {
        var canonicalRegister = _abiDescriptor.CanonicalArgumentRegister(register) ?? register;
        var returnAbi = ClassifyReturnType(signature.ReturnType);
        var layout = _abiClassifier.Classify(new Aapcs64MethodSignature(
            returnAbi,
            signature.Parameters.Select(parameter => new Aapcs64Parameter(parameter.Name, abi.ClassifyParameter(parameter.Type))),
            hasThis: !signature.IsStatic));

        if (layout.StructureReturn is { } sret
            && sret.Location.Registers.Any(r => RegisterMatches(r, canonicalRegister)))
        {
            return IndirectReturnBytes(signature.ReturnType);
        }

        var thisParam = layout.Parameters.FirstOrDefault(entry => entry.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.This);
        if (!signature.IsStatic
            && thisParam is not null
            && thisParam.Location.Registers.Any(r => RegisterMatches(r, canonicalRegister)))
        {
            return fields?.IsValueType(record.Method.DeclaringType) == true
                ? ValueBytes(record.Method.DeclaringType)
                : null;
        }

        var users = layout.Parameters.Where(entry => entry.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.None).ToArray();
        for (var index = 0; index < users.Length && index < signature.Parameters.Length; index++)
        {
            if (!users[index].Location.Registers.Any(r => RegisterMatches(r, canonicalRegister)))
            {
                continue;
            }

            return signature.Parameters[index].Type switch
            {
                TypeConstraint.ManagedByRef { Type: { } referenced } when fields?.IsValueType(referenced) == true => ValueBytes(referenced),
                var type => IndirectParameterBytes(type, users[index].Location.Kind)
            };
        }

        return null;
    }

    private bool RegisterMatches(string abiRegister, string canonicalWanted)
    {
        var canonicalAbi = _abiDescriptor.CanonicalArgumentRegister(abiRegister) ?? abiRegister;
        return string.Equals(canonicalAbi, canonicalWanted, StringComparison.OrdinalIgnoreCase);
    }

    private Aapcs64Type ClassifyReturnType(TypeConstraint returnType)
    {
        if (returnType is TypeConstraint.ManagedValue managedReturn
            && !(managedReturn.Type.Namespace == "System" && managedReturn.Type.Name == "Void")
            && abi.TryClassifyValueTypeReturn(managedReturn) is { } classified)
        {
            return classified;
        }

        return abi.Classify(returnType);
    }

    private long? IndirectReturnBytes(TypeConstraint type)
    {
        if (type is not TypeConstraint.ManagedValue { Type: { } key })
        {
            return null;
        }

        if (_abiSpec.SupportsHomogeneousFloatAggregate && abi.Classify(type).IsHomogeneousFloatingAggregate)
        {
            return null;
        }

        if (ValueBytes(key) is not { } bytes || bytes <= 0)
        {
            return null;
        }

        var classified = _abiLayout.FromUnboxedSize((int)Math.Min(bytes, int.MaxValue));
        return _abiLayout.IsIndirectStructureReturn(classified) ? bytes : null;
    }

    private long? IndirectParameterBytes(TypeConstraint type, Aapcs64LocationKind locationKind)
    {
        if (type is not TypeConstraint.ManagedValue { Type: { } key })
        {
            return null;
        }

        if (_abiSpec.SupportsHomogeneousFloatAggregate && abi.Classify(type).IsHomogeneousFloatingAggregate)
        {
            return null;
        }

        if (ValueBytes(key) is not { } bytes || bytes <= 0)
        {
            return null;
        }

        if (locationKind == Aapcs64LocationKind.IndirectStack)
        {
            return bytes;
        }

        var classified = _abiLayout.FromUnboxedSize((int)Math.Min(bytes, int.MaxValue));
        return _abiLayout.IsIndirectStructureReturn(classified) ? bytes : null;
    }

    /// <summary>值类型未装箱的体积（metadata 的 instance_size 去掉对象头）。</summary>
    private long? ValueBytes(Model.TypeKey key) =>
        fields?.UnboxedInstanceSize(key) is > 0 and var size ? size : null;
}
