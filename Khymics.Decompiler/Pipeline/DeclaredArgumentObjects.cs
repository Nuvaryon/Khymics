using System.Collections.Concurrent;
using Khymics.Decompiler.Benchmarking;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 经传参寄存器交给直接调用的帧对象至少有多大（metadata 签名 + AAPCS64）：值类型实例方法的 this 指着整颗声明类型的值，
/// sret 缓冲（x8）是整颗返回值，按引用传的 &gt;16 字节值类型实参、ref / out 值类型形参指着整颗形参类型的值。
/// 被调方的机器码只说明它读写到哪儿（<see cref="ElfPointerExtent"/>）：spine MecanimTranslator 把 36 字节的 AnimatorStateInfo 交给
/// <c>get_fullPathHash</c>（只碰前 12 字节）、<c>get_normalizedTime</c>（16 字节），按被调方碰到的范围切，这颗值在帧上就散成几段，整颗拷贝认不出来、
/// 逐字段抄出私有字段（CS0122）。对象的范围取两者中大的那个。地址上没有脚本记录、签名解析不出来时不给下限（只用机器码的范围）。
/// </summary>
internal sealed class DeclaredArgumentObjects(
    IEnumerable<ScriptMethodRecord> records,
    ScriptSignatureTypeModel signatures,
    IAbiLayoutClassifier abi,
    IInstanceFieldLookup? fields)
{
    private readonly Dictionary<ulong, ScriptMethodRecord[]> _records = records
        .Where(record => record.Address != 0)
        .GroupBy(record => record.Address)
        .ToDictionary(group => group.Key, group => group.ToArray());

    private readonly ConcurrentDictionary<(ulong Target, string Register), long?> _cache = new();

    /// <summary>交给 <paramref name="target"/> 的 <paramref name="register"/>（x0–x8）指着的对象至少多少字节；说不清时为 null。</summary>
    public long? Bytes(ulong target, string register) =>
        _cache.GetOrAdd((target, register), key => Compute(key.Target, key.Register));

    /// <summary>IL2CPP_TRACE_DECLAREDOBJ=1：每次查询的结果与原因。</summary>
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DECLAREDOBJ") == "1";

    private long? Compute(ulong target, string register)
    {
        if (!_records.TryGetValue(target, out var candidates))
        {
            if (Trace)
            {
                Console.Error.WriteLine($"[declared-obj] 0x{target:X} {register} → 无脚本记录");
            }

            return null;
        }

        long? largest = null;
        foreach (var record in candidates)
        {
            if (!signatures.TryGetCallSignature(record, out var signature, out _))
            {
                if (Trace)
                {
                    Console.Error.WriteLine($"[declared-obj] 0x{target:X} {register} {record.Method} → 签名解析不出");
                }

                continue;
            }

            var bytes = Bytes(record, signature, register);
            if (Trace)
            {
                Console.Error.WriteLine($"[declared-obj] 0x{target:X} {register} {record.Method} static={signature.IsStatic} → {bytes?.ToString() ?? "-"}");
            }

            if (bytes is { } found)
            {
                largest = Math.Max(largest ?? 0, found);
            }
        }

        return largest;
    }

    private long? Bytes(ScriptMethodRecord record, ScriptSignatureTypeModel.ScriptParsedSignature signature, string register)
    {
        if (register == "x8")
        {
            return IndirectBytes(signature.ReturnType);
        }

        if (register == "x0" && !signature.IsStatic)
        {
            return fields?.IsValueType(record.Method.DeclaringType) == true
                ? ValueBytes(record.Method.DeclaringType)
                : null;
        }

        var layout = Aapcs64Abi.Instance.Classify(new Aapcs64MethodSignature(
            abi.Classify(signature.ReturnType),
            signature.Parameters.Select(parameter => new Aapcs64Parameter(parameter.Name, abi.ClassifyParameter(parameter.Type))),
            hasThis: !signature.IsStatic));
        var users = layout.Parameters.Where(entry => entry.Parameter.HiddenKind == Aapcs64HiddenArgumentKind.None).ToArray();
        for (var index = 0; index < users.Length && index < signature.Parameters.Length; index++)
        {
            if (!users[index].Location.Registers.Contains(register))
            {
                continue;
            }

            return signature.Parameters[index].Type switch
            {
                TypeConstraint.ManagedByRef { Type: { } referenced } when fields?.IsValueType(referenced) == true => ValueBytes(referenced),
                var type => IndirectBytes(type)
            };
        }

        return null;
    }

    /// <summary>
    /// 按值传 / 返回的值类型经指针间接传递（AAPCS64：不是 HFA、大于 16 字节的复合值）时，那颗副本有多大。
    /// </summary>
    private long? IndirectBytes(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { } key }
        && !abi.Classify(type).IsHomogeneousFloatingAggregate
        && ValueBytes(key) is > 16 and var bytes
            ? bytes
            : null;

    /// <summary>值类型未装箱的体积（metadata 的 instance_size 去掉对象头）。</summary>
    private long? ValueBytes(Model.TypeKey key) =>
        fields?.UnboxedInstanceSize(key) is > 0 and var size ? size : null;
}
