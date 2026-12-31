using System.Collections.Immutable;
using System.Text.RegularExpressions;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Semantics.JointSolver;

namespace Khymics.Decompiler.Benchmarking;

/// <summary>
/// Temporary parity signature provider. It is enabled only after the complete
/// CodeGenModule method-pointer array exactly matches script file order and the
/// token/name/type identity independently matches metadata facts.
/// </summary>
public sealed partial class ScriptSignatureTypeModel : ISemanticTypeModel
{
    private readonly FactDb _facts;
    private readonly FactDbSemanticAdapters _fallback;
    private readonly SharedIndex _shared;
    private readonly string _coreLibAssembly;
    private readonly TargetAbiSpec _abiSpec;

    public ScriptSignatureTypeModel(
        FactDb facts,
        FactDbSemanticAdapters fallback,
        IEnumerable<ScriptMethodRecord> records,
        TargetAbiSpec? abiSpec = null)
        : this(
            facts ?? throw new ArgumentNullException(nameof(facts)),
            fallback ?? throw new ArgumentNullException(nameof(fallback)),
            CreateSharedIndex(facts, records ?? throw new ArgumentNullException(nameof(records))),
            abiSpec)
    {
    }

    internal ScriptSignatureTypeModel(
        FactDb facts,
        FactDbSemanticAdapters fallback,
        SharedIndex sharedIndex,
        TargetAbiSpec? abiSpec = null)
    {
        _facts = facts ?? throw new ArgumentNullException(nameof(facts));
        _fallback = fallback ?? throw new ArgumentNullException(nameof(fallback));
        _shared = sharedIndex ?? throw new ArgumentNullException(nameof(sharedIndex));
        _coreLibAssembly = sharedIndex.CoreLibAssembly;
        _abiSpec = abiSpec ?? TargetAbiSpec.Aapcs64;
    }

    internal static SharedIndex CreateSharedIndex(FactDb facts, IEnumerable<ScriptMethodRecord> records) =>
        new(facts, records);

    internal sealed class SharedIndex
    {
        private readonly FactDb _facts;
        private CppTypeNameSnapshot? _cppTypeNameSnapshot;

        public SharedIndex(FactDb facts, IEnumerable<ScriptMethodRecord> records)
        {
            _facts = facts ?? throw new ArgumentNullException(nameof(facts));
            ArgumentNullException.ThrowIfNull(records);
            CoreLibAssembly = ResolveCoreLibAssembly(facts);

            var byAddress = new Dictionary<ulong, List<ScriptMethodRecord>>();
            var byIdentity = new Dictionary<(uint? Token, TypeKey DeclaringType, string Name), List<ScriptMethodRecord>>();
            foreach (var item in records)
            {
                if (item.Address == 0)
                {
                    continue;
                }

                if (!byAddress.TryGetValue(item.Address, out var addrList))
                {
                    byAddress[item.Address] = addrList = [];
                }

                addrList.Add(item);

                var idKey = (item.Token, item.Method.DeclaringType, item.Method.Name);
                if (!byIdentity.TryGetValue(idKey, out var idList))
                {
                    byIdentity[idKey] = idList = [];
                }

                idList.Add(item);
            }

            ByAddress = byAddress.ToDictionary(pair => pair.Key, pair => pair.Value.ToArray());
            ByIdentity = byIdentity.ToDictionary(pair => pair.Key, pair => pair.Value.ToArray());
        }

        public string CoreLibAssembly { get; }

        public IReadOnlyDictionary<ulong, ScriptMethodRecord[]> ByAddress { get; }

        public IReadOnlyDictionary<(uint? Token, TypeKey DeclaringType, string Name), ScriptMethodRecord[]> ByIdentity { get; }

        public void Warmup() => _ = GetCppTypeNameSnapshot();

        public CppTypeNameSnapshot GetCppTypeNameSnapshot()
        {
            var count = _facts.Types.Count;
            var snapshot = Volatile.Read(ref _cppTypeNameSnapshot);
            if (snapshot is not null && snapshot.Version == count)
            {
                return snapshot;
            }

            var index = new Dictionary<string, List<ProvenFact<TypeDefinition>>>(StringComparer.Ordinal);
            var uniqueSuffix = new Dictionary<string, TypeDefinition?>(StringComparer.Ordinal);
            foreach (var candidate in _facts.Types.Values)
            {
                if (!candidate.CanRewrite)
                {
                    continue;
                }

                var fullName = string.IsNullOrWhiteSpace(candidate.Value.Namespace)
                    ? candidate.Value.Name
                    : $"{candidate.Value.Namespace}.{candidate.Value.Name}";
                var key = fullName
                    .Replace('.', '_')
                    .Replace('/', '_')
                    .Replace('+', '_');
                AddCppName(index, key, candidate);
                var nested = CppIdentifier(_facts, candidate.Value);
                if (!string.Equals(nested, key, StringComparison.Ordinal))
                {
                    AddCppName(index, nested, candidate);
                }

                RegisterSuffixes(uniqueSuffix, nested, candidate.Value);
            }

            snapshot = new CppTypeNameSnapshot(
                count,
                index.ToDictionary(entry => entry.Key, entry => entry.Value.ToArray(), StringComparer.Ordinal),
                uniqueSuffix);
            Volatile.Write(ref _cppTypeNameSnapshot, snapshot);
            return snapshot;
        }

        private static void RegisterSuffixes(
            Dictionary<string, TypeDefinition?> uniqueSuffix,
            string identifier,
            TypeDefinition definition)
        {
            RecordSuffix(uniqueSuffix, identifier, definition);
            for (var i = 0; i < identifier.Length; i++)
            {
                if (identifier[i] == '_' && i + 1 < identifier.Length)
                {
                    RecordSuffix(uniqueSuffix, identifier[(i + 1)..], definition);
                }
            }
        }

        private static void RecordSuffix(
            Dictionary<string, TypeDefinition?> uniqueSuffix,
            string token,
            TypeDefinition definition)
        {
            if (!uniqueSuffix.TryGetValue(token, out var existing))
            {
                uniqueSuffix[token] = definition;
            }
            else if (existing is not null && existing.Index != definition.Index)
            {
                uniqueSuffix[token] = null;
            }
        }
    }

    public TargetAbiSpec AbiSpec => _abiSpec;

    /// <summary>
    /// 调用实参的寄存器下标必须用同一套 ABI 分类器。生产路径里
    /// <c>ScriptCallTargetResolver</c> 的 fallback 是 PLT 包装，本身不是分类器。
    /// </summary>
    public IAbiLayoutClassifier Abi => _fallback;

    public SemanticMethodModel DescribeMethod(SsaMethod method)
    {
        ScriptMethodRecord[] record;
        if (method.EntryAddress is { } entryAddress)
        {
            if (entryAddress == 0 || !_shared.ByAddress.TryGetValue(entryAddress, out var atAddress))
            {
                record = [];
            }
            else if (atAddress.Length == 1
                && atAddress[0].Token == method.Method.Token
                && atAddress[0].Method.DeclaringType == method.Method.DeclaringType
                && string.Equals(atAddress[0].Method.Name, method.Method.Name, StringComparison.Ordinal))
            {
                record = atAddress;
            }
            else
            {
                List<ScriptMethodRecord>? matches = null;
                foreach (var item in atAddress)
                {
                    if (item.Token == method.Method.Token
                        && item.Method.DeclaringType == method.Method.DeclaringType
                        && string.Equals(item.Method.Name, method.Method.Name, StringComparison.Ordinal))
                    {
                        (matches ??= []).Add(item);
                    }
                }

                record = matches is null ? [] : [.. matches];
            }
        }
        else
        {
            record = _shared.ByIdentity.TryGetValue(
                (method.Method.Token, method.Method.DeclaringType, method.Method.Name),
                out var byId)
                ? byId
                : [];
        }

        if (record.Length != 1)
        {
            method.Diagnostics.Warn(
                "SIG001",
                $"入口 0x{method.EntryAddress.GetValueOrDefault():X} 的 script 签名候选数为 "
                + $"{record.Length}；保持 metadata 类型模型。");
            return _fallback.DescribeMethod(method);
        }

        // 正在反编译的这一份入口地址在 script.json 里是唯一的。共享泛型的
        // MethodDefinition 对不上 NativeAddress（object / FullySharedGeneric /
        // 值类型闭包共用一条定义），不能因此丢掉 C++ 签名里的用户形参，否则
        // 第一个实参会被标成隐藏的 MethodInfo*。
        if (!TryGetCallSignature(record[0], out var signature, out _))
        {
            method.Diagnostics.Warn(
                "SIG002",
                $"入口 0x{record[0].Address:X} 的 C++ 签名无法解析；保持 metadata 类型模型。");
            return _fallback.DescribeMethod(method);
        }

        var metadata = _fallback.DescribeMethod(method, record[0].ClassArguments, record[0].MethodArguments);
        var general = signature.IsStatic ? 0 : 1;
        var vector = 0;
        var slot = signature.IsStatic ? 0 : 1;
        var intRegs = _abiSpec.IntArgumentRegisters;
        var floatRegs = _abiSpec.FloatArgumentRegisters;
        var unifiedSlots = _abiSpec.ShadowSpaceBytes > 0;
        var ptrStride = _abiSpec.PointerSize;
        // 形参个数与 metadata 对得上时，寄存器分配（含 struct/HFA 的多寄存器摊分）直接沿用
        // metadata 模型——它已按目标 ABI + 值类型布局把 Color 这类摊到寄存器。这里只把类型
        // 覆盖成 script 更精确的那个；自己按 Float→浮点寄存器/其它→通用寄存器重算会把 struct 参数压回单寄存器。
        var reuseAbi = signature.Parameters.Length == metadata.Parameters.Length;
        // 自己排寄存器时，排到栈上的实参按目标指针宽各占一个槽（整数、指针、标量浮点）；按值的结构体槽宽说不清，之后的栈位移就不给。
        long? stack = _abiSpec.ShadowSpaceBytes;
        var parameters = ImmutableArray.CreateBuilder<SemanticParameterModel>();
        for (var index = 0; index < signature.Parameters.Length; index++)
        {
            var parameter = signature.Parameters[index];
            var type = PreferredEntry(parameter.Type, MetadataType(metadata, signature, index));
            if (reuseAbi)
            {
                var abi = metadata.Parameters[index];
                parameters.Add(new SemanticParameterModel(
                    index,
                    parameter.Name,
                    type,
                    abi.SourceValue,
                    abi.ComponentValues));
                continue;
            }

            string? register;
            if (unifiedSlots)
            {
                register = slot < intRegs.Count
                    ? (type is TypeConstraint.Float ? floatRegs[slot] : intRegs[slot])
                    : null;
                slot++;
            }
            else
            {
                register = type is TypeConstraint.Float
                    ? vector < floatRegs.Count ? floatRegs[vector++] : null
                    : general < intRegs.Count ? intRegs[general++] : null;
            }

            if (register is null)
            {
                stack = type is TypeConstraint.ManagedValue or TypeConstraint.Unknown ? null : stack + ptrStride;
            }

            parameters.Add(new SemanticParameterModel(
                index,
                parameter.Name,
                type,
                register is null ? null : FindInput(method, register)));
        }

        SsaValueId? runtimeMethodValue;
        SsaValueId? sharedGenericReturnValue = metadata.SharedGenericReturnValue;
        // 隐藏实参排到入口栈上时（前面的实参把寄存器占满）相对入口 sp 的位移。形参个数对得上时元数据模型按同一套 ABI 算过，原样带上；
        // 以前这里重建模型时把它丢了，MethodInfo* 落在栈上的共享泛型方法（LightLambda.Run6…Run15、UniTask WhenAll 的多元重载）方法级 RGCTX 全没有根。
        long? runtimeMethodStackOffset = null;
        long? sharedGenericReturnStackOffset = null;
        if (reuseAbi)
        {
            runtimeMethodValue = metadata.RuntimeMethodValue;
            runtimeMethodStackOffset = metadata.RuntimeMethodStackOffset;
            sharedGenericReturnStackOffset = metadata.SharedGenericReturnStackOffset;
        }
        else
        {
            var gprIndex = unifiedSlots ? slot : general;
            // script 形参个数对不上时仍要给完整共享返回留一格，否则 MethodInfo*
            // 会落到 ret 指针上。
            if (sharedGenericReturnValue is not null
                || metadata.SharedGenericReturnStackOffset is not null
                || FullySharedGenericAbi.ReturnsByHiddenBuffer(
                    method.Method,
                    metadata.ReturnType))
            {
                if (gprIndex < intRegs.Count)
                {
                    sharedGenericReturnValue = FindInput(method, intRegs[gprIndex++]);
                }
                else
                {
                    sharedGenericReturnValue = null;
                    sharedGenericReturnStackOffset = stack;
                    stack += ptrStride;
                }
            }

            runtimeMethodValue = gprIndex < intRegs.Count
                ? FindInput(method, intRegs[gprIndex])
                : null;
            runtimeMethodStackOffset = gprIndex < intRegs.Count ? null : stack;
        }

        var receiverValue = !signature.IsStatic && intRegs.Count > 0
            ? FindInput(method, intRegs[0])
            : null;
        return new SemanticMethodModel(
            signature.IsStatic,
            // 返回类型同样以 metadata 为准：script 的 C++ 签名把托管返回值一律写成
            // `Il2CppObject*`，而返回值类型决定了接收者能不能继续解字段、认数组下标。
            PreferredEntry(signature.ReturnType, metadata.ReturnType),
            parameters.ToImmutable(),
            receiverValue,
            runtimeMethodValue,
            sharedGenericReturnValue,
            metadata.StructureReturnValue,
            runtimeMethodStackOffset,
            sharedGenericReturnStackOffset,
            metadata.IsFullySharedGeneric || IsFullySharedRecord(record[0]));
    }

    internal static TypeConstraint PreferredEntry(TypeConstraint abi, TypeConstraint? declaration) =>
        declaration is not null && SharedStorageFacts.BindsEnumDeclaration(abi, declaration)
            ? declaration : Preferred(abi, declaration);

    /// <summary>
    /// script 的 C++ 签名把枚举、结构体一律写成 <c>Il2CppObject*</c>，形参就都成了
    /// <c>object</c>；metadata 的形参类型索引指到真正的类型。两边形参个数对得上时，
    /// 以 metadata 为准。
    /// </summary>
    private static TypeConstraint? MetadataType(
        SemanticMethodModel metadata,
        ScriptParsedSignature signature,
        int index) =>
        metadata.Parameters.Length == signature.Parameters.Length
        && index < metadata.Parameters.Length
            ? metadata.Parameters[index].Type
            : null;

    /// <summary>
    /// script 把枚举写成 <c>Il2CppObject*</c>（<c>ManagedReference(null)</c>），
    /// metadata 的形参类型索引才是 <c>SoundType</c>／<c>ForceMode</c>。
    /// 调用点必须用这边，<c>PlaySoundAtPosition(80)</c> 才能收成成员名。
    /// </summary>
    internal static TypeConstraint Preferred(TypeConstraint script, TypeConstraint? metadata)
    {
        if (metadata is null or TypeConstraint.Unknown)
        {
            return script;
        }

        // metadata 的 byref 是形参方向的事实；script 的 C++ 签名常把 `out Hit` 写成
        // `Hit_o*`，会盖成普通引用，调用点就收不成 out 槽。
        if (metadata is TypeConstraint.ManagedByRef)
        {
            return metadata;
        }

        // ECMA-335 ELEMENT_TYPE_PTR（T* / void*）：metadata 才是指针类型的权威事实。
        // script.json 把值类型指针印成 `SimulationMessage_o*`（解析成 ManagedReference）、把 `char*` 印成 `uint16_t*`（NativePointer(null)），
        // 都丢掉了非托管指针的身份或元素类型。
        if (metadata is TypeConstraint.NativePointer { Pointee: not null }
            || (metadata is TypeConstraint.NativePointer && script is not TypeConstraint.NativePointer { Pointee: not null }))
        {
            return metadata;
        }

        if (script is TypeConstraint.ManagedReference { Type: { } array }
            && metadata is TypeConstraint.ManagedReference { Type: { } declaration }
            && SharedStorageFacts.TryBindArrayDeclaration(array, declaration, out var compatible))
        {
            return compatible ? metadata : script;
        }

        // 完全共享实例的 C++ 签名把开放的 T 写成占位（Il2CppFullySharedGenericAny），分不出是第几个类型形参；metadata 的形参类型
        // （VAR / MVAR）说得出。占着占位的形参到了调用点就和被调方按位置的 T1 对不上，发射成 `(T2)((object)endValue)`。
        // 按指针传的排法由 ABI 那边按实例算，不受影响；struct 约束的占位留着——值模型靠它认「这个形参就是数据指针」。
        if (script is TypeConstraint.ManagedValue { Type: { IsConstructed: false, Name: FullySharedGenericAbi.AnyTypeName } }
                or TypeConstraint.ManagedReference { Type: { IsConstructed: false, Name: FullySharedGenericAbi.AnyTypeName } }
            && metadata is TypeConstraint.ManagedReference { Type: { } open }
            && FactDbSemanticAdapters.IsBareTypeParameter(open))
        {
            return metadata;
        }

        // C++ 签名把枚举写成 `int32_t`，托管身份就丢在那儿了；metadata 的形参类型索引才是
        // 托管签名的事实。按值传的 struct 在 C++ 里写成 `T_o` / `T_t` 而不是 `int32_t`，基元
        // 的 metadata 类型也仍是整数——所以「script 是整数、metadata 是值类型」这个组合基本
        // 只出现在枚举上。
        //
        // 但不能直接换成 metadata 的值类型：枚举在寄存器上就是它的底层整数，当成结构体的话
        // ABI 会按多寄存器或按引用去映射实参，整个调用就绑不上了。所以两样都留——身份取
        // metadata 的类型键，宽度取 script 那个整数。
        if (script is TypeConstraint.Integer underlying
            && metadata is TypeConstraint.ManagedValue managed)
        {
            return new TypeConstraint.Enum(managed.Type, underlying, metadata.Evidence);
        }

        if (script is TypeConstraint.Integer && metadata is TypeConstraint.Enum)
        {
            return metadata;
        }

        // il2cpp 2020–6000 的 Il2CppChar 在 api-types.h 里是 wchar_t / char16_t / uint16_t，
        // dump 出来的 C++ 签名因此写成 uint16_t。托管形参仍是 ELEMENT_TYPE_CHAR（0x03）。
        // 宽度两边都是 16，但 script 丢掉了「这是字符」；留着 uint16，字面量就只能写成 46，
        // 写不成 '.'。ABI 映射用的是 script 原类型，这里只改调用点的托管定型。
        if (metadata is TypeConstraint.Integer { IsCharacter: true } character
            && script is TypeConstraint.Integer)
        {
            return character;
        }

        // script 把枚举写成类型名（ManagedValue），metadata 已经标成 Enum。
        // 身份用 metadata，否则 GetTemporaryRT 的 format 会走 FromPointer。
        if (metadata is TypeConstraint.Enum enumeration
            && script is TypeConstraint.ManagedValue { Type: { } named }
            && TypeKey.SameDefinition(named, enumeration.Type))
        {
            return metadata;
        }

        // C++ 名字里的泛型实例（`System_Nullable_float__o`）解不全时只剩开放的定义 `Nullable`1`；metadata 的 GENERICINST
        // 带着类型实参（ECMA-335 II.23.2.12），是同一个类型更完整的写法。值类型的体积、x0 / x0:x1 的返回方式都随实参变
        //（Nullable<float> 8 字节、Nullable<double> 16 字节），只按开放定义算会算错。
        // 解得全也一样：C++ 名字里的实参只剩简单名（`System_Nullable_DateTime__o`），按名字能挑到别的同名类型
        //（System.Net.Http.Headers.Parser.DateTime），实参以 metadata 为准。
        if (script.GetType() == metadata.GetType()
            && ManagedKey(script) is { } scripted
            && ManagedKey(metadata) is { GenericArguments.IsDefaultOrEmpty: false } closed
            && TypeKey.SameDefinition(scripted, closed))
        {
            return metadata;
        }

        // C++ 名字（`System_Single_array*`）分不出维数，都按一维解；metadata 的 ARRAY（ECMA-335 II.23.2.13）带着维数。
        if (script is TypeConstraint.ManagedReference { Type: { } oneDimensional }
            && metadata is TypeConstraint.ManagedReference { Type: { } ranked }
            && ManagedArrayType.RankOf(oneDimensional.Name) == 1
            && ManagedArrayType.RankOf(ranked.Name) >= 2)
        {
            return metadata;
        }

        // script 只说得出"是个托管引用"的地方，metadata 说得出是哪一个类型。
        return script is TypeConstraint.Unknown
               or TypeConstraint.ManagedReference { Type: null }
            ? metadata
            : script;

        static TypeKey? ManagedKey(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedValue { Type: { } key } => key,
            TypeConstraint.ManagedReference { Type: { } key } => key,
            _ => null
        };
    }

    public ProvenFact<SemanticConstant>? ResolveConstant(
        SsaMethod method,
        SsaValue value) =>
        _fallback.ResolveConstant(method, value);

    internal bool TryGetVerifiedSignature(
        ScriptMethodRecord record,
        out ScriptParsedSignature signature,
        out EvidenceSet evidence)
    {
        if (TryMetadataProof(record, out evidence)
            && TryParse(record, evidence, out signature, _coreLibAssembly, _abiSpec.PointerSize, _abiSpec.LongSizeBytes))
        {
            signature = RefineManagedTypes(signature, evidence, record);
            return true;
        }

        signature = default!;
        return false;
    }

    /// <summary>
    /// 调用点和正在反编译的入口都按地址查 script.json。地址在 dump 里唯一时，
    /// 方法名与 C++ 签名就是这条边的事实——不必再等 CodeGenModule 指针表给
    /// 被调方绑上 <c>NativeAddress</c>。共享泛型、mscorlib / UnityEngine 经常
    /// 整模块对不上指针表，但入口地址仍然是唯一的。
    /// </summary>
    internal bool TryGetCallSignature(
        ScriptMethodRecord record,
        out ScriptParsedSignature signature,
        out EvidenceSet evidence)
    {
        if (TryGetVerifiedSignature(record, out signature, out evidence))
        {
            return true;
        }

        evidence = new EvidenceSet(
        [
            new EvidenceRef(
                EvidenceSourceKind.Derived,
                EvidenceConfidence.Fact,
                "parity.script-call",
                "script.json 地址唯一对应方法名与 C++ 签名",
                AddressStart: record.Address,
                AddressEnd: record.Address)
        ]);
        if (!TryParse(record, evidence, out signature, _coreLibAssembly, _abiSpec.PointerSize, _abiSpec.LongSizeBytes))
        {
            return string.IsNullOrWhiteSpace(record.Signature)
                && TryMetadataSignature(record, out signature, out evidence);
        }

        signature = RefineManagedTypes(signature, evidence, record);
        return true;
    }

    /// <summary>
    /// 这条记录的方法是否经隐藏的 <c>il2cppRetVal</c> 交回返回值。转储的 C++ 签名里没有这一格（隐藏形参只写了末尾的 <c>const MethodInfo* method</c>），
    /// 调用一侧要知道隐藏的 <c>MethodInfo*</c> 与 <c>il2cppRetVal</c> 排在哪，得把它算上：答案与这个入口自己被反编译时排入参用的是同一个。
    /// 合成记录已有确切的 <see cref="ScriptMethodRecord.MethodDefinitionIndex"/>，直接取它的声明返回类型下标，避免按带打印实参的名字查偏。
    /// </summary>
    internal bool ReturnsThroughSharedBuffer(ScriptMethodRecord record)
    {
        if (MetadataDefinition(record) is { Value.ReturnTypeIndex: { } returnIndex } definition)
        {
            return _fallback.ReturnsThroughSharedBuffer(record.Method, returnIndex, definition.Evidence, record.Address);
        }

        return _fallback.ReturnsThroughSharedBuffer(record.Method, record.Address);
    }

    internal ImmutableArray<MethodKey> CallSiteMethodUsages(SsaMethod method, SsaOperation operation) =>
        _fallback.CallSiteMethodUsages(method, operation);

    internal bool IsFullySharedRecord(ScriptMethodRecord record) =>
        FullySharedGenericAbi.IsFullySharedGenericMethod(record.Method)
        || record.ClassArguments.Concat(record.MethodArguments).Any(argument =>
            _fallback.ManagedTypeAt(argument) is { } key && FullySharedGenericAbi.IsFullySharedGenericType(key));

    internal bool IsReferenceSharedCanonical(ScriptMethodRecord record)
    {
        var args = record.ClassArguments.Concat(record.MethodArguments).ToArray();
        if (args.Length == 0)
        {
            return false;
        }

        var sawObject = false;
        foreach (var argument in args)
        {
            if (_fallback.ManagedTypeAt(argument) is not { } key)
            {
                return false;
            }

            if (key is { Namespace: "System", Name: "Object", Arguments.IsEmpty: true })
            {
                sawObject = true;
                continue;
            }

            // 混合共享（如 Dictionary<object, float>）：值类型实参保持具体值类型，引用实参应为 object。
            if (_fallback.IsValueType(key) != true)
            {
                return false;
            }
        }

        return sawObject;
    }

    /// <summary>
    /// 转储里只有方法名、没有 C++ 签名（只有方法表的 script.json；按 registration 合成的泛型实例）：签名就是 metadata 里
    /// 那个方法定义的——是否静态、各形参与返回值的类型；泛型实例把 VAR / MVAR 代成它的类 / 方法实参。
    /// 方法定义按合成时记下的下标，或按 token + 名字 + 所有者 + 镜像唯一认出。
    /// 完全共享（<c>__Il2CppFullySharedGenericType</c> / <c>__Il2CppFullySharedGenericStructType</c>）的实例也按同一套
    /// metadata 签名推导出形参与返回值类型：开放的 <c>T</c> 与布局随 <c>T</c> 变的值类型经 <see cref="IAbiLayoutClassifier.ClassifyParameter"/>
    /// 自动归为单指针（1 GPR），具体实参按正常 AAPCS64 分配，返回值若走 <c>il2cppRetVal</c> 则由 <see cref="ReturnsThroughSharedBuffer"/> 绑定隐藏返回槽。
    /// </summary>
    private bool TryMetadataSignature(
        ScriptMethodRecord record,
        out ScriptParsedSignature signature,
        out EvidenceSet evidence)
    {
        signature = default!;
        evidence = EvidenceSet.Empty;
        // 没有形参的方法（GetComponent<T>()、FindObjectOfType<T>()）metadata 里不建形参类型表，是空表不是「不知道」。
        if (MetadataDefinition(record) is not { } definition
            || definition.Value.IsStatic is not { } isStatic
            || (definition.Value.ParameterTypeIndices.IsDefault ? 0 : definition.Value.ParameterTypeIndices.Length)
                != Math.Max(0, definition.Value.Parameters.Count))
        {
            return false;
        }

        evidence = definition.Evidence.Add(new EvidenceRef(
            EvidenceSourceKind.Derived,
            EvidenceConfidence.Fact,
            "parity.metadata-signature",
            "转储没有 C++ 签名：按 metadata 方法定义（含泛型实参代换）得出调用签名",
            AddressStart: record.Address,
            AddressEnd: record.Address));
        var proof = evidence;
        var names = definition.Value.ParameterNames.IsDefault ? [] : definition.Value.ParameterNames;
        var parameters = (definition.Value.ParameterTypeIndices.IsDefault ? [] : definition.Value.ParameterTypeIndices)
            .Select((typeIndex, index) => new ScriptParsedParameter(
                index < names.Length ? names[index] : $"p{index}",
                string.Empty,
                _fallback.ResolveInstantiatedType(typeIndex, record.ClassArguments, record.MethodArguments, proof)))
            .ToImmutableArray();
        if (parameters.Any(parameter => parameter.Type is TypeConstraint.Unknown))
        {
            return false;
        }

        var returnType = definition.Value.ReturnTypeIndex is { } returnIndex
            ? _fallback.ResolveInstantiatedType(returnIndex, record.ClassArguments, record.MethodArguments, proof)
            : new TypeConstraint.Unknown(proof);
        signature = new ScriptParsedSignature(isStatic, returnType, string.Empty, parameters);
        return true;
    }

    /// <summary>
    /// 共享泛型实例（<c>SetEase&lt;object&gt;</c>）的入口按地址在 metadata 里找不到方法定义，调用点只有 C++ 签名：枚举形参成了
    /// <c>int32_t</c>，<c>SetEase(tween, 27)</c> 编不过（CS1503）。按 token / 名字 / 所属类型认出 metadata 方法定义，取它声明的枚举形参
    /// （与 C++ 签名的合并照 <see cref="Preferred"/>）；别的位置是 Unknown（照旧用 C++ 签名）——不取类型形参，就不会把 T 带进调用点。
    /// 认不出定义、形参个数对不上时是空表。
    /// </summary>
    internal ImmutableArray<TypeConstraint> DeclaredEnumParameters(ScriptMethodRecord record, ScriptParsedSignature signature)
    {
        if (MetadataDefinition(record) is not { } definition
            || definition.Value.ParameterTypeIndices.IsDefault
            || definition.Value.ParameterTypeIndices.Length != signature.Parameters.Length)
        {
            return [];
        }

        return
        [
            .. signature.Parameters.Select((_, index) =>
                _fallback.ResolveInstantiatedType(
                        definition.Value.ParameterTypeIndices[index],
                        record.ClassArguments,
                        record.MethodArguments,
                        definition.Evidence) is TypeConstraint.ManagedValue declared
                && _fallback.IsEnumValue(declared)
                    ? declared
                    : (TypeConstraint)new TypeConstraint.Unknown(definition.Evidence))
        ];
    }

    /// <summary>
    /// 返回位上的同一件事（见 <see cref="DeclaredEnumParameters"/>）：共享泛型实例的入口按地址在 metadata 里找不到方法定义，调用点只有 C++ 签名，
    /// 枚举返回值成了 <c>int32_t</c>（<c>AsyncOperationHandle&lt;T&gt;.Status</c> 读出来是 int，<c>handle.Status != 1</c> 编不过，CS0019）。
    /// 记录认得出的方法定义在返回位上写的就是一个枚举定义（ELEMENT_TYPE_VALUETYPE，不是类型形参代出来的——那是共享实例的占位）时给出它；
    /// 与 C++ 签名的合并照 <see cref="Preferred"/>：身份取枚举，宽度取 C++ 的整数，寄存器上本来就是底层整数，ABI 不变。
    /// </summary>
    internal TypeConstraint? DeclaredEnumReturn(ScriptMethodRecord record) =>
        MetadataDefinition(record) is { Value.ReturnTypeIndex: { } index } definition
        && _facts.TypeModels.TryGetValue(index, out var model)
        && model.Value.Kind == 0x11
        && _fallback.ResolveInstantiatedType(index, record.ClassArguments, record.MethodArguments, definition.Evidence) is TypeConstraint.ManagedValue declared
        && _fallback.IsEnumValue(declared)
            ? declared
            : null;

    /// <summary>
    /// 按记录认出的 metadata 方法定义的各形参类型（泛型实例按记录的类 / 方法实参代换）。认不出定义、形参个数对不上时是空表。
    /// </summary>
    internal ImmutableArray<TypeConstraint> DeclaredParameters(ScriptMethodRecord record, ScriptParsedSignature signature)
    {
        if (MetadataDefinition(record) is not { } definition
            || definition.Value.ParameterTypeIndices.IsDefault
            || definition.Value.ParameterTypeIndices.Length != signature.Parameters.Length)
        {
            return [];
        }

        return
        [
            .. definition.Value.ParameterTypeIndices.Select(typeIndex => _fallback.ResolveInstantiatedType(
                typeIndex,
                record.ClassArguments,
                record.MethodArguments,
                definition.Evidence))
        ];
    }

    private ProvenFact<MethodDefinition>? MetadataDefinition(ScriptMethodRecord record)
    {
        if (record.MethodDefinitionIndex is { } index)
        {
            return _facts.Methods.TryGetValue(index, out var synthesized) ? synthesized : null;
        }

        var name = record.Method.Name;
        var generic = name.IndexOf('<', StringComparison.Ordinal);
        if (generic > 0)
        {
            name = name[..generic];
        }

        var candidates = _facts
            .FindMethods(record.Token, name)
            .Where(method => method.CanRewrite
                && _facts.Types.TryGetValue(method.Value.DeclaringTypeIndex, out var owner)
                && owner.CanRewrite
                && string.Equals(owner.Value.AssemblyName, record.ImageName, StringComparison.Ordinal)
                && OwnerMatches(StripPrintedArguments(record.Method.DeclaringType), owner.Value with { Name = WithoutArity(owner.Value.Name) }))
            .ToArray();
        return candidates.Length == 1 ? candidates[0] : null;
    }

    /// <summary>metadata 的定义名带 arity（<c>List`1</c>），去掉末尾实参的转储名不带。</summary>
    private static string WithoutArity(string name) =>
        name.IndexOf('`', StringComparison.Ordinal) is > 0 and var tick ? name[..tick] : name;

    /// <summary>转储写的泛型实例所有者 <c>List&lt;int&gt;</c> 对的是定义 <c>List`1</c>：比名字前去掉末尾那组实参。</summary>
    private static TypeKey StripPrintedArguments(TypeKey type) =>
        PrintedGenericTypeKeys.TryParse(type, out var constructed) ? constructed.Definition : type;

    private bool TryMetadataProof(
        ScriptMethodRecord record,
        out EvidenceSet evidence)
    {
        evidence = EvidenceSet.Empty;
        var identityCandidates = _facts
            .FindMethods(record.Token, record.Method.Name)
            .Where(method => method.CanRewrite)
            .Where(method =>
                method.Value.NativeAddress == record.Address)
            .ToArray();
        var ownerCandidates = identityCandidates
            .Where(method =>
                _facts.Types.TryGetValue(
                    method.Value.DeclaringTypeIndex,
                    out var owner)
                && owner.CanRewrite
                && OwnerMatches(record.Method.DeclaringType, owner.Value))
            .ToArray();
        var candidates = ownerCandidates.Length > 0
            ? ownerCandidates
            : identityCandidates.Length == 1
                ? identityCandidates
                : [];
        if (candidates.Length != 1)
        {
            return false;
        }

        evidence = candidates[0].Evidence.Add(new EvidenceRef(
            EvidenceSourceKind.Derived,
            EvidenceConfidence.Fact,
            "parity.script-signature",
            "token/name/type/native address 已由 metadata 与完整 module 指针序交叉验证",
            AddressStart: record.Address,
            AddressEnd: record.Address));
        return true;
    }

    private static bool OwnerMatches(
        TypeKey scriptType,
        TypeDefinition metadataType)
    {
        if (metadataType.Namespace == scriptType.Namespace
            && metadataType.Name == scriptType.Name)
        {
            return true;
        }

        var scriptName = string.IsNullOrWhiteSpace(scriptType.Namespace)
            ? scriptType.Name
            : $"{scriptType.Namespace}.{scriptType.Name}";
        var metadataName = string.IsNullOrWhiteSpace(metadataType.Namespace)
            ? metadataType.Name
            : $"{metadataType.Namespace}.{metadataType.Name}";
        return scriptName.EndsWith(
            $".{metadataName}",
            StringComparison.Ordinal);
    }

    internal static bool TryParse(
        ScriptMethodRecord record,
        EvidenceSet evidence,
        out ScriptParsedSignature result) =>
        TryParse(record, evidence, out result, "System.Private.CoreLib", 8, 8);

    internal static bool TryParse(
        ScriptMethodRecord record,
        EvidenceSet evidence,
        out ScriptParsedSignature result,
        string coreLibAssembly,
        int pointerSize = 8,
        int longSize = 8)
    {
        result = default!;
        var open = record.Signature.IndexOf('(');
        var close = record.Signature.LastIndexOf(')');
        if (open <= 0 || close < open)
        {
            return false;
        }

        var prefix = record.Signature[..open].Trim();
        var separator = prefix.LastIndexOf(' ');
        if (separator <= 0)
        {
            return false;
        }

        var returnType = ParseType(prefix[..separator], evidence, coreLibAssembly, pointerSize, longSize);
        var rawParameters = SplitParameters(
                record.Signature[(open + 1)..close])
            .Where(parameter =>
                !string.IsNullOrWhiteSpace(parameter)
                && !string.Equals(
                    parameter.Trim(),
                    "void",
                    StringComparison.Ordinal))
            .ToArray();
        var parsedValues = rawParameters
            .Select(parameter => ParseParameter(parameter, evidence, coreLibAssembly, pointerSize, longSize))
            .ToArray();
        if (parsedValues.Any(parameter => parameter is null))
        {
            return false;
        }

        var parsed = parsedValues.Select(parameter => parameter!).ToList();
        var isStatic = parsed.Count == 0
            || !string.Equals(parsed[0].Name, "__this", StringComparison.Ordinal);
        if (!isStatic)
        {
            parsed.RemoveAt(0);
        }

        if (parsed.Count > 0
            && (parsed[^1].TypeText.Contains("MethodInfo", StringComparison.Ordinal)
                || parsed[^1].TypeText.Contains("RuntimeMethod", StringComparison.Ordinal))
            && string.Equals(parsed[^1].Name, "method", StringComparison.Ordinal))
        {
            parsed.RemoveAt(parsed.Count - 1);
        }

        result = new ScriptParsedSignature(
            isStatic,
            returnType,
            prefix[..separator].Trim(),
            parsed.Select(parameter =>
                new ScriptParsedParameter(
                    parameter.Name,
                    parameter.TypeText,
                    parameter.Type)).ToImmutableArray());
        return true;
    }

    private ScriptParsedSignature RefineManagedTypes(
        ScriptParsedSignature signature,
        EvidenceSet evidence,
        ScriptMethodRecord record) =>
        signature with
        {
            // 返回类型位置用带外层链的嵌套键。实测：光杆键会让 9–16 字节的嵌套结构体返回被
            // 判成 sret（>16 字节的间接返回），一整族 runtime.structure_return 就是这么来的
            // （game_1：14 处 → 0，7 个 getter 恢复成 `return this.m_Settings`）。
            ReturnType = ReturnedAddress(
                RefineManagedType(
                    signature.ReturnType,
                    signature.ReturnTypeText,
                    evidence,
                    nestedKeys: true),
                signature.ReturnTypeText,
                record),
            // 形参位置同样用带外层链的嵌套键：光杆键（"Entry"）会撞上别处同名的嵌套结构体，字段按错的布局解
            // （game_2 StaticShadowMapCache::Store 曾写出 `entry.key`），帧槽的类型也和调用侧对不上
            // （TerrainGLBExporter.CollectMeshEntries 的 List.Add 因此折不回去）。量出真实布局之后，按值拷贝的
            // 那几段（`ldp q0, q1` 每路 16 字节）由推类型与统一内存布局事实
            // 按访存宽度处理，不会再被拆成单字段。
            Parameters = signature.Parameters
                .Select(parameter => parameter with
                {
                    Type = RefineManagedType(
                        parameter.Type,
                        parameter.TypeText,
                        evidence,
                        nestedKeys: true)
                })
                .ToImmutableArray()
        };

    /// <summary>
    /// 返回位上指向值类型的指针（C++ 的 <c>T_o*</c>，T 是值类型）交回来的是一处 T 的地址，不是对象引用：值类型的对象引用只有装箱一种，
    /// 那在 C++ 里是 <c>Il2CppObject*</c>。与 <c>Foo_o**</c>（对一枚引用的 byref，见 <see cref="ParseType"/>）是同一件事——
    /// C++ 的指针层数减去类型自己占的那一层（引用类型一层、值类型零层），剩下的才是托管签名里的间接层。
    /// 按引用类型定型的话，接结果的局部到后面会按类型键改成「一颗 T」，经它的写（<c>M().Value = v</c>）就成了对局部的赋值，写丢了
    /// （<c>SharedStatic&lt;TypeIndex&gt;.Data</c> 这类共享泛型实例按入口地址找不到方法定义，调用点只有这份 C++ 签名）。
    /// 是 byref 还是非托管指针（<c>T*</c>）C++ 里分不出：按记录认得出的 metadata 方法定义说返回的是指针（ELEMENT_TYPE_PTR）时不动，
    /// 其余按 byref（方向 C++ 里看不出，按 ref，与 <c>Foo_o**</c> 同一口径）。
    /// </summary>
    private TypeConstraint ReturnedAddress(TypeConstraint refined, string cppType, ScriptMethodRecord record)
    {
        if (refined is not TypeConstraint.ManagedReference { Type: { } returned } reference
            || ManagedArrayType.RankOf(returned.Name) > 0
            || cppType.Count(character => character == '*') != 1
            || _fallback.IsValueType(returned) != true)
        {
            return refined;
        }

        if (MetadataDefinition(record) is { Value.ReturnTypeIndex: { } declared }
            && _facts.TypeModels.TryGetValue(declared, out var model)
            && model.Value.Kind == 0x0F)
        {
            return refined;
        }

        return new TypeConstraint.ManagedByRef(returned, reference.Evidence, ByRefDirection.Ref);
    }

    private TypeConstraint RefineManagedType(
        TypeConstraint type,
        string cppType,
        EvidenceSet evidence,
        bool nestedKeys)
    {
        var stripped = cppType
            .Replace("const", string.Empty, StringComparison.Ordinal)
            .Trim();
        var byValueStruct = !stripped.Contains('*', StringComparison.Ordinal)
            && stripped.EndsWith("_o", StringComparison.Ordinal);
        if (type is TypeConstraint.Unknown && !byValueStruct)
        {
            return type;
        }

        // 对托管引用的 byref（`Foo_o**`）：元素按去掉一层 `*` 的那个名字细化。
        if (type is TypeConstraint.ManagedByRef { Type: null } byRef
            && stripped.Replace(" ", string.Empty, StringComparison.Ordinal) is var compact
            && compact.EndsWith("**", StringComparison.Ordinal))
        {
            return RefineManagedType(new TypeConstraint.ManagedReference(null, evidence), compact[..^1], evidence, nestedKeys)
                is TypeConstraint.ManagedReference { Type: { } element }
                    ? byRef with { Type = element }
                    : type;
        }

        if (type is not TypeConstraint.ManagedReference { Type: null }
            && type is not TypeConstraint.Unknown)
        {
            return type;
        }

        var normalized = cppType
            .Replace("const", string.Empty, StringComparison.Ordinal)
            .Replace("*", string.Empty, StringComparison.Ordinal)
            .Trim();
        var isArray = false;
        if (normalized.EndsWith("_o", StringComparison.Ordinal))
        {
            normalized = normalized[..^2];
        }
        else if (normalized.EndsWith("_array", StringComparison.Ordinal))
        {
            // `Char_array*` 说的是 `char[]`，名字部分是元素类型。丢掉数组这一层，
            // 后面 `arr.Length`、`arr[i]` 就都认不出来了——那两处都要求类型是数组。
            normalized = normalized[..^6];
            isArray = true;
        }

        var matches = MatchCppTypeName(normalized);
        if (matches.Length != 1)
        {
            var shared = normalized.TrimEnd('_');
            if (shared.EndsWith("_T", StringComparison.Ordinal))
            {
                matches = MatchCppTypeName(shared[..^2] + "`1");
            }
        }

        // Il2CppDumper 把按值返回的泛型结构写成
        // `Outer_Inner_arg1__arg2__o`（没有 `*`）。共享方法的 metadata 返回类型
        // 仍是形参 T、被收成引用，AAPCS64 却用 x0+x1 交回 9–16 字节的值。
        // 对上定义才换成构造后的值类型；对不上保持原来的类型。
        if (matches.Length != 1
            && byValueStruct
            && TryCppGenericValueType(normalized, evidence, out var genericValue))
        {
            return genericValue;
        }

        if (matches.Length != 1)
        {
            return type;
        }

        // 键带不带外层链由调用位置决定（见 RefineManagedTypes）。带链时走 DeclaringKey：
        // metadata 里嵌套类型的 namespace 位是空的，拿 Name/Namespace 拼出来是「Settings」
        // 这种光杆键，会和同名嵌套结构体（一个游戏里二十来个 Settings/Enumerator）撞车，
        // 解析器只能按名字挑一个，ABI 体积、字段偏移、HFA 判定全跟着错。
        var resolved = nestedKeys
            ? DeclaringKey(matches[0].Value)
            : new TypeKey(
                matches[0].Value.AssemblyName,
                matches[0].Value.Namespace,
                matches[0].Value.Name);
        if (byValueStruct)
        {
            return new TypeConstraint.ManagedValue(
                resolved,
                evidence.Union(matches[0].Evidence));
        }

        return new TypeConstraint.ManagedReference(
            isArray ? resolved with { Name = resolved.Name + "[]" } : resolved,
            evidence.Union(matches[0].Evidence));
    }

    internal sealed record CppTypeNameSnapshot(
        int Version,
        Dictionary<string, ProvenFact<TypeDefinition>[]> Index,
        Dictionary<string, TypeDefinition?> UniqueSuffix);

    /// <summary>
    /// C++ 签名里的类型名（<c>Namespace_Type_o</c>）→ metadata 类型。按规范化全名在共享索引中建一次快照，
    /// 并行工作线程直接复用同一份不可变字典。
    /// </summary>
    private ProvenFact<TypeDefinition>[] MatchCppTypeName(string normalized) =>
        _shared.GetCppTypeNameSnapshot().Index.TryGetValue(normalized, out var matches) ? matches : [];

    private static void AddCppName(
        Dictionary<string, List<ProvenFact<TypeDefinition>>> index,
        string key,
        ProvenFact<TypeDefinition> candidate)
    {
        if (!index.TryGetValue(key, out var list))
        {
            list = [];
            index[key] = list;
        }

        if (list.Any(item => item.Value.Index == candidate.Value.Index))
        {
            return;
        }

        list.Add(candidate);
    }

    /// <summary>
    /// 嵌套类型的 metadata 命名空间是空的，C++ 名却把外层拼在前面：
    /// <c>GameSerializationData_Data`2</c>。最外层的命名空间仍用下划线展开。
    /// </summary>
    private static string CppIdentifier(FactDb facts, TypeDefinition definition)
    {
        var names = new List<string>();
        var current = definition;
        for (var guard = 0; guard < 8; guard++)
        {
            names.Add(current.Name);
            if (current.DeclaringTypeIndex is not { } outer
                || outer == current.Index
                || !facts.Types.TryGetValue(outer, out var parent)
                || !parent.CanRewrite)
            {
                break;
            }

            current = parent.Value;
        }

        names.Reverse();
        var joined = string.Join("_", names);
        if (!string.IsNullOrEmpty(current.Namespace))
        {
            joined = current.Namespace
                    .Replace('.', '_')
                    .Replace('/', '_')
                    .Replace('+', '_')
                + "_"
                + joined;
        }

        return joined;
    }

    /// <summary>
    /// <c>Outer_Name_arg1__arg2__o</c> 去掉 <c>_o</c> 之后还留着 <c>&gt;</c> 变成的尾下划线。
    /// 实参之间是 <c>__</c>，第一个实参和类型名之间是单个 <c>_</c>。从右往左切，
    /// 直到前缀对上 arity 相符的值类型定义。
    /// </summary>
    private bool TryCppGenericValueType(
        string withoutObjectSuffix,
        EvidenceSet evidence,
        out TypeConstraint constructed)
    {
        constructed = default!;
        if (!withoutObjectSuffix.EndsWith('_'))
        {
            return false;
        }

        var body = withoutObjectSuffix[..^1];
        if (body.Length == 0 || body.Contains("___", StringComparison.Ordinal))
        {
            return false;
        }

        var parts = body.Split("__", StringSplitOptions.None);
        if (parts.Any(part => part.Length == 0))
        {
            return false;
        }

        var head = parts[0];
        for (var cut = head.LastIndexOf('_'); cut > 0; cut = head.LastIndexOf('_', cut - 1))
        {
            var prefix = head[..cut];
            var first = head[(cut + 1)..];
            var matches = MatchCppTypeName(prefix + "`" + parts.Length);
            if (matches.Length != 1 || !IsValueTypeDefinition(matches[0].Value))
            {
                continue;
            }

            var arguments = new TypeKey[parts.Length];
            if (!TryCppTypeToken(first, out arguments[0]))
            {
                continue;
            }

            var matched = true;
            for (var index = 1; index < parts.Length; index++)
            {
                if (!TryCppTypeToken(parts[index], out arguments[index]))
                {
                    matched = false;
                    break;
                }
            }

            if (!matched)
            {
                continue;
            }

            constructed = new TypeConstraint.ManagedValue(
                DeclaringKey(matches[0].Value) with
                {
                    GenericArguments = arguments.ToImmutableArray()
                },
                evidence.Union(matches[0].Evidence));
            return true;
        }

        return false;
    }

    private bool IsValueTypeDefinition(TypeDefinition definition)
    {
        if (definition.IsValueTypeFlag is { } flag)
        {
            return flag;
        }

        return _fallback.IsValueType(DeclaringKey(definition)) == true;
    }

    private TypeKey DeclaringKey(TypeDefinition definition)
    {
        var names = new List<string>();
        var current = definition;
        for (var guard = 0; guard < 8; guard++)
        {
            names.Add(current.Name);
            if (current.DeclaringTypeIndex is not { } outer
                || outer == current.Index
                || !_facts.Types.TryGetValue(outer, out var parent)
                || !parent.CanRewrite)
            {
                break;
            }

            current = parent.Value;
        }

        names.Reverse();
        var ns = current.Namespace;
        if (names.Count > 1)
        {
            var parentName = string.Join(".", names.Take(names.Count - 1));
            ns = string.IsNullOrEmpty(ns) ? parentName : ns + "." + parentName;
        }

        return new TypeKey(current.AssemblyName, ns, names[^1]);
    }

    /// <summary>
    /// C++ 实参里的基元用 C# 关键字（<c>int</c>、<c>object</c>）。其余名字先按全名对，
    /// 再按唯一的后缀对（<c>Vector2</c> → <c>UnityEngine_Vector2</c>）。不止一个就不猜。
    /// </summary>
    private bool TryCppTypeToken(string token, out TypeKey key)
    {
        key = default;
        if (token.Length == 0 || token == "T")
        {
            return false;
        }

        var keyword = token switch
        {
            "object" or "Object" => "Object",
            "string" or "String" => "String",
            "bool" or "Boolean" => "Boolean",
            "byte" or "Byte" => "Byte",
            "sbyte" or "SByte" => "SByte",
            "char" or "Char" => "Char",
            "short" or "Int16" => "Int16",
            "ushort" or "UInt16" => "UInt16",
            "int" or "Int32" => "Int32",
            "uint" or "UInt32" => "UInt32",
            "long" or "Int64" => "Int64",
            "ulong" or "UInt64" => "UInt64",
            "float" or "Single" => "Single",
            "double" or "Double" => "Double",
            _ => null
        };
        if (keyword is not null)
        {
            key = new TypeKey(_coreLibAssembly, "System", keyword);
            return true;
        }

        var matches = MatchCppTypeName(token);
        if (matches.Length == 1)
        {
            key = DeclaringKey(matches[0].Value);
            return true;
        }

        if (_shared.GetCppTypeNameSnapshot().UniqueSuffix.TryGetValue(token, out var found) && found is not null)
        {
            key = DeclaringKey(found);
            return true;
        }

        return false;
    }

    private static string ResolveCoreLibAssembly(FactDb? facts)
    {
        if (facts is not null)
        {
            foreach (var fact in facts.Types.Values)
            {
                if (fact.CanRewrite && TypeKey.IsCoreLibAssembly(fact.Value.AssemblyName))
                {
                    return fact.Value.AssemblyName;
                }
            }
        }

        return "mscorlib.dll";
    }

    private static ParsedRawParameter? ParseParameter(
        string parameter,
        EvidenceSet evidence,
        string coreLibAssembly = "System.Private.CoreLib",
        int pointerSize = 8,
        int longSize = 8)
    {
        var value = parameter.Trim();
        if (value.Length == 0 || value == "void")
        {
            return null;
        }

        var match = ParameterNameRegex().Match(value);
        if (!match.Success)
        {
            return null;
        }

        var name = match.Groups["name"].Value;
        var type = value[..match.Index].Trim();
        return new ParsedRawParameter(name, type, ParseType(type, evidence, coreLibAssembly, pointerSize, longSize));
    }

    private static TypeConstraint ParseType(
        string type,
        EvidenceSet evidence,
        string coreLibAssembly = "System.Private.CoreLib",
        int pointerSize = 8,
        int longSize = 8)
    {
        var normalized = type
            .Replace("const", string.Empty, StringComparison.Ordinal)
            .Trim();
        if (normalized == "void")
        {
            return new TypeConstraint.ManagedValue(
                new TypeKey(coreLibAssembly, "System", "Void"),
                evidence);
        }

        if (normalized is "float")
        {
            return new TypeConstraint.Float(32, evidence);
        }

        // 引用类型的 ref / out 形参在 il2cpp 的 C++ 里多一层指针（`Il2CppObject** item1`、`Foo_o** value`）：那是对一枚
        // 托管引用的 byref——按值当引用读会把槽地址当成对象，当裸指针又认不出是哪个托管类型的槽。共享泛型（同一入口
        // 多条 metadata、只能靠这份签名）的 `out T` 就是 `Il2CppObject**`。去掉一层 `*` 仍是托管引用时整体是对它的 byref；
        // 方向（ref / out）C++ 里看不出，按 ref。
        // `Il2CppObject` 只说明「某个引用类型」（共享实参擦成的那一份），不是 object：元素留空，由隐藏 MethodInfo* 的实例或用法定。
        var compact = normalized.Replace(" ", string.Empty, StringComparison.Ordinal);
        if (compact.EndsWith("**", StringComparison.Ordinal)
            && ParseType(compact[..^1], evidence, coreLibAssembly, pointerSize, longSize) is TypeConstraint.ManagedReference referent)
        {
            return new TypeConstraint.ManagedByRef(referent.Type, evidence, ByRefDirection.Ref) { ErasedReference = referent.Type is null };
        }

        if (normalized is "double")
        {
            return new TypeConstraint.Float(64, evidence);
        }

        if (normalized.Contains("Il2CppString", StringComparison.Ordinal))
        {
            return new TypeConstraint.ManagedReference(
                new TypeKey(coreLibAssembly, "System", "String"),
                evidence);
        }

        if (normalized.Contains("Il2CppObject", StringComparison.Ordinal)
            || normalized.EndsWith("_o*", StringComparison.Ordinal)
            || normalized.EndsWith("_array*", StringComparison.Ordinal))
        {
            return new TypeConstraint.ManagedReference(null, evidence);
        }

        if (normalized.Contains('*'))
        {
            return new TypeConstraint.NativePointer(
                null,
                MemoryRegion.UnknownHeap,
                evidence);
        }

        // 基元按 C++ 的确切拼写认。按子串认的话，按值结构体的名字里带 bool / 数字就成了整数：
        // `CodeStage_AntiCheat_ObscuredTypes_ObscuredBool_o`（12 字节，x0 + x1 返回）当成 bool，再和 metadata 的值类型拼成「枚举」，
        // 第二个返回寄存器就再也接不上；`UnityEngine_Color32_o`、`ACTkByte8_o`、`Unity_Mathematics_bool4_o`、`Hash128_o` 同理。
        if (normalized == "bool")
        {
            return new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
        }

        if (TryInteger(normalized, evidence, pointerSize, longSize, out var integer))
        {
            return integer;
        }

        return new TypeConstraint.Unknown(evidence);
    }

    /// <summary>il2cpp 生成的 C++ 签名里的整数基元（stdint、指针宽度别名、Il2CppChar 与 C 整型）。</summary>
    private static readonly HashSet<string> IntegerSpellings =
    [
        "int8_t", "uint8_t", "int16_t", "uint16_t", "int32_t", "uint32_t", "int64_t", "uint64_t",
        "int", "unsigned int", "char", "unsigned char",
        "Il2CppChar", "size_t", "intptr_t", "uintptr_t", "ptrdiff_t",
        "long", "long int", "unsigned long", "unsigned long int"
    ];

    private static bool TryInteger(
        string type,
        EvidenceSet evidence,
        int pointerSize,
        int longSize,
        out TypeConstraint.Integer result)
    {
        result = default!;
        if (!IntegerSpellings.Contains(type))
        {
            return false;
        }

        if (type == "Il2CppChar")
        {
            result = new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true);
            return true;
        }

        if (type is "size_t" or "uintptr_t")
        {
            result = new TypeConstraint.Integer(pointerSize * 8, Signedness.Unsigned, evidence);
            return true;
        }

        if (type is "intptr_t" or "ptrdiff_t")
        {
            result = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, evidence);
            return true;
        }

        if (type is "long" or "long int")
        {
            result = new TypeConstraint.Integer(longSize * 8, Signedness.Signed, evidence);
            return true;
        }

        if (type is "unsigned long" or "unsigned long int")
        {
            result = new TypeConstraint.Integer(longSize * 8, Signedness.Unsigned, evidence);
            return true;
        }

        var signedness = type.Contains("uint", StringComparison.OrdinalIgnoreCase)
            || type.Contains("unsigned", StringComparison.OrdinalIgnoreCase)
                ? Signedness.Unsigned
                : Signedness.Signed;
        var width = type.Contains("64", StringComparison.Ordinal) ? 64
            : type.Contains("32", StringComparison.Ordinal) || type is "int" or "unsigned int" ? 32
            : type.Contains("16", StringComparison.Ordinal) ? 16
            : type.Contains("8", StringComparison.Ordinal)
                || type is "char" or "unsigned char" ? 8
            : 0;
        if (width == 0)
        {
            return false;
        }

        result = new TypeConstraint.Integer(width, signedness, evidence);
        return true;
    }

    private static IEnumerable<string> SplitParameters(string value)
    {
        var start = 0;
        var depth = 0;
        for (var index = 0; index < value.Length; index++)
        {
            depth += value[index] switch
            {
                '<' or '(' or '[' => 1,
                '>' or ')' or ']' => -1,
                _ => 0
            };
            if (value[index] == ',' && depth == 0)
            {
                yield return value[start..index];
                start = index + 1;
            }
        }

        yield return value[start..];
    }

    private static SsaValueId? FindInput(SsaMethod method, string register)
    {
        var values = method.Values.Values
            .Where(value => value.Version == 0 && value.Variable == register)
            .Select(value => value.Id)
            .ToArray();
        return values.Length == 1 ? values[0] : null;
    }

    [GeneratedRegex(@"(?<name>[A-Za-z_]\w*)\s*$", RegexOptions.CultureInvariant)]
    private static partial Regex ParameterNameRegex();

    private sealed record ParsedRawParameter(
        string Name,
        string TypeText,
        TypeConstraint Type);

    internal sealed record ScriptParsedParameter(
        string Name,
        string TypeText,
        TypeConstraint Type);

    internal sealed record ScriptParsedSignature(
        bool IsStatic,
        TypeConstraint ReturnType,
        string ReturnTypeText,
        ImmutableArray<ScriptParsedParameter> Parameters);
}
