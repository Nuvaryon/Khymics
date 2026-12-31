using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 泛型类的静态字段按实例化各有一份存储（libil2cpp 每个膨胀类各自的 <c>static_fields</c>），字段声明里的 T
/// 要换成那个实例化的实参：<c>SingletonComponent&lt;DayTimeManager&gt;.Singleton</c> 读出来是 DayTimeManager，不是 T。
/// <see cref="StorageOwner"/> 只给出类型定义；这里沿同样的三条 klass 来路把实例化带上——
/// TypeInfo 槽里的 Il2CppType（GENERICINST）、usage 里膨胀方法的 <c>MethodInfo*</c>（methodSpec 的 class_inst），
/// 以及 <c>klass-&gt;rgctx_data[i]</c>（表按定义记，项里的 T 按表所在类的实例化代换，libil2cpp <c>GenericMetadata::InflateRGCTX</c>）。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    /// <summary>
    /// 静态存储基址所属类的实例化（带实参的类型键）。说不清，或者算出来的不是 <paramref name="storageOwner"/> 这个定义时为空。
    /// </summary>
    private TypeKey? ClosedStorageInstance(SsaMethod method, SsaValueId storage, long staticFields, int storageOwner) =>
        ClosedStorageKlass(method, storage, staticFields) is { IsConstructed: true } closed
        && TypeKeyFor(storageOwner) is { } owner
        && TypeKey.SameDefinition(owner, closed)
            ? closed
            : null;

    /// <summary>静态字段的类型按存储所属类的实例化代换；代换不完整时为空（调用方照旧按声明解析）。</summary>
    private TypeConstraint? ClosedStaticFieldType(TypeKey? closed, ProvenFact<FieldDefinition> field) =>
        closed is { } instance
        && field.Value.TypeIndex is { } typeIndex
        && _facts.TypeModels.TryGetValue(typeIndex, out var model)
            ? SubstitutedType(typeIndex, model, new MethodKey(instance, ".cctor"), field.Evidence)
            : null;

    private TypeKey? ClosedStorageKlass(SsaMethod method, SsaValueId storage, long staticFields) =>
        Producer(method, storage) is { Opcode: MachineOpcode.Load } definition
        && TryAttributeInt(definition, "displacement", out var displacement)
        && displacement == staticFields
        && AddressInput(definition) is { } klass
            ? ClosedKlass(method, klass, 0)
            : null;

    /// <summary>
    /// 与 <see cref="KlassOwner(SsaMethod, SsaValueId, int, bool)"/> 走同样的来路，给出带实参的类型键：类初始化守卫两侧各读一次 klass 汇成 φ、
    /// 慢路径原样返回 klass（被调方机器码证明的才算，见 PassedFirstArgument），按相等网（<see cref="PhiWeb"/>）各来源一致才算。
    /// </summary>
    private TypeKey? ClosedKlass(SsaMethod method, SsaValueId value, int depth) =>
        depth <= 6
        && PhiWeb.TryAgree<TypeKey>(
            value,
            id => Producer(method, id),
            (_, definition) => definition switch
            {
                null => PhiWebStep<TypeKey>.Unknown,
                { Opcode: MachineOpcode.Call } call => PassedFirstArgument(method, call) is { } passed
                    ? PhiWebStep<TypeKey>.SameAs(passed)
                    : PhiWebStep<TypeKey>.Unknown,
                _ => ClosedKlassOf(method, definition, depth) is { } found
                    ? PhiWebStep<TypeKey>.Known(found)
                    : PhiWebStep<TypeKey>.Unknown
            },
            static (left, right) => left == right,
            out var closed)
            ? (TypeKey?)closed
            : null;

    private TypeKey? ClosedKlassOf(SsaMethod method, SsaOperation definition, int depth)
    {
        if (definition.Opcode != MachineOpcode.Load
            || !TryAttributeInt(definition, "displacement", out var displacement))
        {
            return null;
        }

        var slot = TypeInfoSlot(method, definition);
        if (slot is null
            && displacement == 0
            && AddressInput(definition) is { } address
            && Producer(method, address) is { } producer)
        {
            slot = TypeInfoSlot(method, producer);
        }

        if (slot is not null)
        {
            return TypeKeyForTypeIndex(checked((int)slot.Value.Index));
        }

        if (AddressInput(definition) is not { } input)
        {
            return null;
        }

        if (_runtimeLayout?.MethodInfoKlass is { } klassOffset && displacement == klassOffset)
        {
            return MethodUsageOf(method, input) is { } usage && TryInflatedGenericMethod(usage, out _, out var inflated)
                ? inflated
                : null;
        }

        if (_runtimeLayout is not { PointerSize: var pointer }
            || pointer <= 0
            || displacement < 0
            || displacement % pointer != 0
            || !TryClassRgctxTable(method, input, out var table)
            || ClosedKlass(method, table, depth + 1) is not { } tableOwner)
        {
            return null;
        }

        return RgctxClassInstance(tableOwner, checked((int)(displacement / pointer)));
    }

    /// <summary>类 RGCTX 第 <paramref name="index"/> 项（TYPE / CLASS）按表所在类的实例化膨胀后的类型键。</summary>
    private TypeKey? RgctxClassInstance(TypeKey owner, int index)
    {
        if (!owner.IsConstructed || MatchUniqueType(owner) is not { Token: { } token } type)
        {
            return null;
        }

        var module = string.IsNullOrWhiteSpace(type.AssemblyName) ? owner.Assembly : type.AssemblyName;
        if (string.IsNullOrWhiteSpace(module)
            || !_facts.TryGetRgctx(module, token, index, out var entry)
            || entry.Value.Kind is not (Il2CppRgctxDataType.Type or Il2CppRgctxDataType.Class)
            || !_facts.TypeModels.TryGetValue(entry.Value.DataIndex, out var model))
        {
            return null;
        }

        return SubstitutedType(entry.Value.DataIndex, model, new MethodKey(owner, ".rgctx"), model.Evidence, parametersInScope: true) switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue { Type: var value } => value,
            TypeConstraint.Enum { Type: var enumeration } => enumeration,
            _ => null
        };
    }
}
