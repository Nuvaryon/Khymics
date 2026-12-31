using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Benchmarking;

/// 调用点按 <c>bl</c> 目标查 script.json。地址唯一时用 dump 里的名字与 C++ 签名，
/// 不必等被调方在 CodeGenModule 指针表里绑上 <c>NativeAddress</c>。
/// icall 包装常是四字节 <c>b PLT</c>，调用方会直接 <c>bl PLT</c>——此时用
/// <paramref name="branchThunks"/> 把 PLT 映回唯一的包装入口。
public sealed class ScriptCallTargetResolver(
    IEnumerable<ScriptMethodRecord> records,
    ScriptSignatureTypeModel signatures,
    ICallTargetResolver fallback,
    IReadOnlyDictionary<ulong, ScriptMethodRecord>? branchThunks = null,
    IMethodCloneRecognizer? methodClones = null,
    Func<string, ScriptMethodRecord, bool>? isAccessibleClone = null,
    IBinaryImage? image = null,
    TargetAbiSpec? abiSpec = null) : ICallTargetResolver
{
    private readonly IReadOnlyDictionary<ulong, ScriptMethodRecord[]> _records =
        (records ?? throw new ArgumentNullException(nameof(records)))
        .Where(record => record.Address != 0)
        .GroupBy(record => record.Address)
        .ToDictionary(group => group.Key, group => group.ToArray());
    private readonly ScriptSignatureTypeModel _signatures =
        signatures ?? throw new ArgumentNullException(nameof(signatures));
    private readonly ICallTargetResolver _fallback =
        fallback ?? throw new ArgumentNullException(nameof(fallback));
    private readonly IReadOnlyDictionary<ulong, ScriptMethodRecord> _branchThunks =
        branchThunks ?? new Dictionary<ulong, ScriptMethodRecord>();
    private readonly IMethodCloneRecognizer? _methodClones = methodClones;
    private readonly Func<string, ScriptMethodRecord, bool>? _isAccessibleClone = isAccessibleClone;
    private readonly IBinaryImage? _image = image;
    private readonly TargetAbiSpec _abiSpec = abiSpec
        ?? (image is not null ? TargetAbiSpec.From(image.Format, image.Architecture, image.IsLittleEndian) : signatures.AbiSpec);
    private readonly ICallAbiMapper _abiMapper = BinaryTargetFactory.CallAbiMapper(
        abiSpec ?? (image is not null ? TargetAbiSpec.From(image.Format, image.Architecture, image.IsLittleEndian) : signatures.AbiSpec));

    public ProvenFact<CallTargetBinding>? ResolveCall(
        SsaMethod method,
        SsaOperation operation)
    {
        if (operation.Attributes?.TryGetValue("target", out var text) != true
            || text is null
            || !TryAddress(text, out var address))
        {
            return _fallback.ResolveCall(method, operation);
        }

        if (_image is not null && !VeneerResolver.IsValidExecutableTarget(_image, address))
        {
            return null;
        }

        // 解析优先级：精确 script.json 入口 / 多记录共享泛型或 ICF 按 MethodInfo* 消歧 / 1..4 跳分支与远跳 veneer > _fallback（PLT 数学函数 / metadata 事实）> 跨编译单元副本匹配。
        // 避免副本匹配抢在已识别的 PLT / 元数据目标之前误绑。
        ScriptMethodRecord? record;
        if (!TryDirectRecord(method, operation, address, out record))
        {
            var peeled = _image is not null ? VeneerResolver.ResolveTarget(_image, address) : address;
            if (peeled != address && TryDirectRecord(method, operation, peeled, out record))
            {
                address = peeled;
            }
            else
            {
                var fallbackOp = peeled != address && operation.Attributes is not null
                    ? operation with { Attributes = operation.Attributes.SetItem("target", $"0x{peeled:X}") }
                    : operation;
                if (_fallback.ResolveCall(method, fallbackOp) is { } directFallback)
                {
                    return directFallback;
                }

                var cloneTarget = peeled != address ? peeled : address;
                if (_methodClones is null
                    || !_methodClones.TryResolve(cloneTarget, out record)
                    || _isAccessibleClone is not null && !_isAccessibleClone(method.Method.DeclaringType.Assembly, record))
                {
                    return null;
                }
            }
        }

        if (!_signatures.TryGetCallSignature(
                record,
                out var signature,
                out var proof)
            || _signatures.DeclaredParameters(record, signature) is var instantiated
                && !TryArguments(
                    record,
                    signature,
                    instantiated,
                    out var receiver,
                    out var arguments,
                    out var runtimeMethodStack,
                    out var sharedGenericReturnInput,
                    out var sharedGenericReturnStack))
        {
            return _fallback.ResolveCall(method, operation);
        }

        // 经 branchThunk / methodClones 映回规范入口时，按规范地址查 metadata，
        // 才能拿回 out/ref 方向、枚举、char、T* 元素类型等托管形参事实（否则 _fallback 按克隆地址查不到）。
        var metadataOperation = record.Address != address && operation.Attributes is not null
            ? operation with { Attributes = operation.Attributes.SetItem("target", $"0x{record.Address:X}") }
            : operation;
        var metadata = _fallback.ResolveCall(method, metadataOperation);
        // 当地址发生 ICF 碰撞（如 SqlInt32..ctor 与 Nullable<int>..ctor 共址）且我们已按 MethodInfo* 选中了与
        // metadata 按地址返回不同的方法定义时，不可把另一个 ICF 碰撞方的 metadata 形参/返回类型混进来。
        if (metadata is { Value.Method: { } metaMethod }
            && !SameDefinitionIdentity(metaMethod, record.Method))
        {
            metadata = null;
        }
        var declared = metadata?.Value.ParameterTypes ?? [];
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_CALLSIG") == "1")
        {
            Console.Error.WriteLine($"[callsig] {record.Method} 形参 [{string.Join(" | ", signature.Parameters.Select(parameter => parameter.TypeText + " → " + Describe(parameter.Type)))}]"
                + $" 实例 [{string.Join(" | ", instantiated.Select(Describe))}] metadata [{string.Join(" | ", declared.Select(Describe))}]");
        }

        static string Describe(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedValue { Type: var key } => "val " + key.FullName + (key.IsConstructed ? "<" + string.Join(",", key.Arguments.Select(argument => argument.Name)) + ">" : string.Empty),
            TypeConstraint.ManagedReference { Type: { } key } => "ref " + key.FullName + (key.IsConstructed ? "<" + string.Join(",", key.Arguments.Select(argument => argument.Name)) + ">" : string.Empty),
            _ => type.GetType().Name
        };
        // 泛型实例的 C++ 签名把枚举也写成 Il2CppObject*，按地址解出的调用不一定带得回来：记录认得出的方法定义里这一格是枚举（<c>NativeArray&lt;T&gt;(T[], Allocator)</c>）。
        var enums = _signatures.DeclaredEnumParameters(record, signature);
        var boundParameters = ImmutableArray.CreateBuilder<TypeConstraint>(signature.Parameters.Length);
        for (var index = 0; index < signature.Parameters.Length; index++)
        {
            var parameter = signature.Parameters[index];
            boundParameters.Add(BoundShape(
                ScriptSignatureTypeModel.Preferred(
                    parameter.Type,
                    index < enums.Length && enums[index] is TypeConstraint.ManagedValue enumeration
                        && (index >= declared.Length || declared[index] is TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null })
                            ? enumeration
                            : index < declared.Length ? declared[index] : null),
                parameter,
                index < instantiated.Length ? instantiated[index] : null));
        }

        var boundParameterTypes = boundParameters.MoveToImmutable();
        var isFullySharedCallee = FullySharedGenericAbi.IsFullySharedGenericMethod(record.Method)
            || (metadata?.Value.IsFullySharedCallee ?? false);
        System.Numerics.BigInteger sharedGenericPointerParamMask = metadata?.Value.SharedGenericPointerParamBits ?? 0;
        if (isFullySharedCallee && metadata is null && sharedGenericPointerParamMask == 0)
        {
            var fieldLookup = _signatures.Abi as IInstanceFieldLookup;
            var maskCount = boundParameterTypes.Length;
            for (var pIdx = 0; pIdx < maskCount; pIdx++)
            {
                var pType = boundParameterTypes[pIdx];
                if (pType is not TypeConstraint.ManagedByRef
                    && (pType is TypeConstraint.ManagedReference { Type: { } rKey }
                            && (FullySharedGenericAbi.IsFullySharedGenericType(rKey)
                                || (SharedGenericUseFolding.IsTypeParameter(rKey)
                                    && FullySharedGenericAbi.LayoutVariesWithShared(rKey, fieldLookup, record.Method.DeclaringType)))
                        || pType is TypeConstraint.ManagedValue { Type: var vKey }
                            && FullySharedGenericAbi.LayoutVariesWithShared(vKey, fieldLookup, record.Method.DeclaringType)))
                {
                    sharedGenericPointerParamMask |= System.Numerics.BigInteger.One << pIdx;
                }
            }
        }

        return new ProvenFact<CallTargetBinding>(
            new CallTargetBinding(
                record.Method,
                record.Method.Name,
                CallDispatch.Direct,
                receiver,
                arguments,
                ScriptSignatureTypeModel.Preferred(
                    signature.ReturnType,
                    metadata?.Value.ReturnType is null or TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null }
                        ? _signatures.DeclaredEnumReturn(record) ?? metadata?.Value.ReturnType
                        : metadata.Value.ReturnType),
                boundParameterTypes)
            {
                RuntimeMethodStackOffset = runtimeMethodStack,
                SharedGenericReturnInputIndex = sharedGenericReturnInput,
                SharedGenericReturnStackOffset = sharedGenericReturnStack,
                IsFullySharedCallee = isFullySharedCallee,
                SharedGenericPointerParamBits = sharedGenericPointerParamMask
            },
            EvidenceConfidence.Fact,
            operation.Evidence.Union(proof));
    }

    private bool TryDirectRecord(SsaMethod method, SsaOperation operation, ulong address, out ScriptMethodRecord record)
    {
        if (_records.TryGetValue(address, out var records))
        {
            if (records.Length == 1)
            {
                record = records[0];
                return true;
            }

            if (records.Length > 1)
            {
                // 1) 同地址的多条记录名字与镜像完全一致（重复转储或主入口+合成记录）：无歧义，取带完整签名的一条。
                if (records.All(item => string.Equals(item.Name, records[0].Name, StringComparison.Ordinal)
                    && string.Equals(item.ImageName, records[0].ImageName, StringComparison.Ordinal)))
                {
                    record = records.FirstOrDefault(item => !string.IsNullOrEmpty(item.Signature)) ?? records[0];
                    return true;
                }

                // 2) 多条记录同址（共享泛型入口被多个 MethodSpec 指向，或 LLD ICF 合并了不同方法如 SqlInt32..ctor 与 Nullable<int>..ctor）：
                //    优先用调用点传入的隐藏 MethodInfo* usage 精确锚定所属方法定义组。
                var usages = _signatures.CallSiteMethodUsages(method, operation);
                if (!usages.IsDefaultOrEmpty)
                {
                    var matchedByUsage = new List<ScriptMethodRecord>();
                    foreach (var usage in usages)
                    {
                        foreach (var candidate in records)
                        {
                            if (SameDefinitionIdentity(usage, candidate.Method) && !matchedByUsage.Contains(candidate))
                            {
                                matchedByUsage.Add(candidate);
                            }
                        }
                    }

                    if (matchedByUsage.Count > 0 && AllSameMethodDefinition(matchedByUsage))
                    {
                        record = SelectCanonicalRecord(matchedByUsage, usages);
                        return true;
                    }
                }

                // 3) 同地址的所有记录都属于同一个方法定义（多个泛型实例共用同一份共享泛型机器码入口）：
                //    无定义歧义，选出反映真实本机 ABI 的规范代表（若含完全共享占位则优先 FGS 记录，否则优先签名/引用共享规范记录），
                //    调用点具体闭合类型实参由 SemanticLoweringSession.ProvenInstance 再从隐藏 MethodInfo* 精确收窄。
                if (AllSameMethodDefinition(records))
                {
                    record = SelectCanonicalRecord(records, usages);
                    return true;
                }

                // 4) 仅剩 1 个非泛型原生 CodeGenModule 入口（其余皆为因 ICF 共址而保留的合成泛型实例），且调用点未给出矛盾的 MethodInfo*：
                //    注意无 script.json 模式下 NativeMethodCatalog 也会为非泛型入口填 MethodDefinitionIndex，
                //    不能只按 MethodDefinitionIndex is null 过滤，需同步识别「无类/方法泛型实参且名中无 <...>」的原生非泛型记录。
                var nonSynthesized = records.Where(item => item.MethodDefinitionIndex is null).ToArray();
                if (nonSynthesized.Length == 0)
                {
                    nonSynthesized = records
                        .Where(item => item.ClassArguments.IsDefaultOrEmpty
                            && item.MethodArguments.IsDefaultOrEmpty
                            && !item.Name.Contains('<', StringComparison.Ordinal))
                        .ToArray();
                }

                if (nonSynthesized.Length > 0
                    && nonSynthesized.All(item => string.Equals(item.Name, nonSynthesized[0].Name, StringComparison.Ordinal)
                        && string.Equals(item.ImageName, nonSynthesized[0].ImageName, StringComparison.Ordinal)))
                {
                    record = nonSynthesized.FirstOrDefault(item => !string.IsNullOrEmpty(item.Signature)) ?? nonSynthesized[0];
                    return true;
                }
            }
        }

        if (_branchThunks.TryGetValue(address, out record!))
        {
            return true;
        }

        // >128MB 大二进制中 LLD 生成的跨方法长跳 veneer（adrp x16/x17; add/ldr; br/braaz/brabz）：
        // 若当前地址不在方法表中，按镜像解码一次跳板目标并递归查找目标方法（防自环）。
        if (_image is not null
            && ScriptBranchThunks.TryBranchTarget(_image, address, out var veneerTarget)
            && veneerTarget != address
            && (_records.ContainsKey(veneerTarget) || _branchThunks.ContainsKey(veneerTarget)))
        {
            return TryDirectRecord(method, operation, veneerTarget, out record);
        }

        record = null!;
        return false;
    }

    private ScriptMethodRecord SelectCanonicalRecord(
        IReadOnlyList<ScriptMethodRecord> group,
        ImmutableArray<MethodKey> usages)
    {
        // 如果同一入口指针同时服务于完全共享泛型占位（__Il2CppFullySharedGeneric*）与具体实例，
        // 机器码实际编译为 FGS ABI（开放 T 传指针、开放返回走 il2cppRetVal），必须以 FGS 记录排布 ABI。
        foreach (var candidate in group)
        {
            if (_signatures.IsFullySharedRecord(candidate))
            {
                return candidate;
            }
        }

        // 优先精确匹配调用点 MethodInfo* 所指实例（当非 FGS 且实参匹配时）。
        if (!usages.IsDefaultOrEmpty)
        {
            foreach (var usage in usages)
            {
                foreach (var candidate in group)
                {
                    if (ExactInstanceMatch(usage, candidate.Method))
                    {
                        return candidate;
                    }
                }
            }
        }

        // 其次优先已有 C++ 签名或引用共享规范形（<object>），确保开放引用位保持开放供 ProvenInstance 收窄。
        foreach (var candidate in group)
        {
            if (!string.IsNullOrEmpty(candidate.Signature))
            {
                return candidate;
            }
        }

        foreach (var candidate in group)
        {
            if (_signatures.IsReferenceSharedCanonical(candidate))
            {
                return candidate;
            }
        }

        return group[0];
    }

    private static bool AllSameMethodDefinition(IReadOnlyList<ScriptMethodRecord> records)
    {
        if (records.Count <= 1)
        {
            return true;
        }

        var first = records[0];
        for (var index = 1; index < records.Count; index++)
        {
            var current = records[index];
            if (first.MethodDefinitionIndex is { } leftDef && current.MethodDefinitionIndex is { } rightDef)
            {
                if (leftDef != rightDef)
                {
                    return false;
                }

                continue;
            }

            if (!string.Equals(first.ImageName, current.ImageName, StringComparison.Ordinal)
                || first.Token is { } leftToken && current.Token is { } rightToken && leftToken != rightToken
                || !SameDefinitionIdentity(first.Method, current.Method))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameDefinitionIdentity(MethodKey left, MethodKey right) =>
        string.Equals(
            SharedGenericUseFolding.MethodDefinitionName(left.Name),
            SharedGenericUseFolding.MethodDefinitionName(right.Name),
            StringComparison.Ordinal)
        && SameTypeDefinition(left.DeclaringType, right.DeclaringType);

    private static bool ExactInstanceMatch(MethodKey usage, MethodKey candidate)
    {
        if (!SameDefinitionIdentity(usage, candidate))
        {
            return false;
        }

        var normUsageOwner = PrintedGenericTypeKeys.Normalize(usage.DeclaringType);
        var normCandOwner = PrintedGenericTypeKeys.Normalize(candidate.DeclaringType);
        return normUsageOwner.Arguments.SequenceEqual(normCandOwner.Arguments)
            && usage.Arguments.SequenceEqual(candidate.Arguments);
    }

    private static bool SameTypeDefinition(TypeKey left, TypeKey right)
    {
        var leftNorm = PrintedGenericTypeKeys.Normalize(left);
        var rightNorm = PrintedGenericTypeKeys.Normalize(right);
        return TypeKey.SameDefinition(leftNorm, rightNorm);
    }

    /// <summary>
    /// AAPCS64 对 ≤16 字节复合类型的实参与返回用同一套分类：9–16 字节的非 HFA 值类型（Decimal、两颗引用的结构体、
    /// <c>long?</c> / <c>KeyValuePair&lt;int, string&gt;</c> 这类实参已定的泛型实例）按值占两个相邻通用寄存器。
    /// <see cref="IAbiLayoutClassifier.Classify"/> 对它们兜底成一枚指针，其后的实参与隐藏 <c>MethodInfo*</c> 就全错一格。
    /// 类型里还有没绑定的类型形参 / 完整共享占位时（共享实现按指针传）照旧。
    /// </summary>
    private static Aapcs64Type ParameterAbiType(IAbiLayoutClassifier abi, TypeConstraint type) =>
        abi.ClassifyParameter(type);

    /// <summary>
    /// 排寄存器用的形参类型。C++ 签名里按值传的泛型结构体名常常认不全：实参只写短名（<c>System_ValueTuple_Type__string__o</c>、
    /// <c>Unity_Collections_NativeSlice_Vertex__o</c>——Type、Vertex 在一个游戏里各有好几个），或者是没代换的 T（<c>System_Nullable_T__o</c>），
    /// 解出来是 Unknown 或光杆的泛型定义，只能按一枚指针排；9–16 字节的值本该占两个通用寄存器、>16 字节的传地址，其后的实参整排错一格
    /// （game_2 <c>Internal_TestPlanesAABB(ReadOnlySpan&lt;Plane&gt;, ref Bounds)</c> 把 span 的长度当成了 bounds 的地址，bounds 丢了）。
    /// 按记录认出的 metadata 方法定义里，同一个形参（泛型实例按记录的实参代换）是实参都已绑定的值类型时按它排。
    /// </summary>
    private static TypeConstraint AbiShape(ScriptSignatureTypeModel.ScriptParsedParameter parameter, TypeConstraint? declared) =>
        IsByValueStruct(parameter.TypeText)
        && !IsBoundValueType(parameter.Type)
        && declared is not null
        && IsBoundValueType(declared)
            ? declared
            : parameter.Type;

    /// <summary>
    /// 交给调用点的形参类型要和排寄存器用的（<see cref="AbiShape"/>）是同一个：C++ 签名里没代换的 <c>System_Nullable_T__o</c> 按实例代换成
    /// <c>Nullable&lt;int&gt;</c>。两边不一致时，寄存器按 8 字节的 <c>int?</c> 排了一格，降层却按「实参没绑定的 <c>Nullable&lt;T&gt;</c>」去拼两格，
    /// 把后面那格隐藏的 <c>MethodInfo*</c> 当成了第二格（g3 VoodooAnalyticsProvider：<c>AddIfNotNull&lt;int&gt;(d, "ad_count", info.AdCount)</c>
    /// 的实参成了 <c>insert(insert(default(Nullable&lt;object&gt;), 0, info.AdCount), 1, MethodInfo)</c>）。
    /// </summary>
    private static TypeConstraint BoundShape(
        TypeConstraint resolved,
        ScriptSignatureTypeModel.ScriptParsedParameter parameter,
        TypeConstraint? instantiated) =>
        instantiated is not null && ReferenceEquals(AbiShape(parameter, instantiated), instantiated)
            ? instantiated
            : resolved;

    private static bool IsBoundValueType(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: var key }
        && AbiTypeKeys.IsFullyBound(key)
        && !(key.Arguments.Length == 0 && key.Name.Contains('`', StringComparison.Ordinal));

    private static bool IsByValueStruct(string cppType)
    {
        var stripped = cppType.Replace("const", string.Empty, StringComparison.Ordinal).Trim();
        return !stripped.Contains('*', StringComparison.Ordinal) && stripped.EndsWith("_o", StringComparison.Ordinal);
    }

    private bool TryArguments(
        ScriptMethodRecord record,
        ScriptSignatureTypeModel.ScriptParsedSignature signature,
        ImmutableArray<TypeConstraint> declared,
        out int? receiver,
        out ImmutableArray<int> arguments,
        out long? runtimeMethodStack,
        out int? sharedGenericReturnInput,
        out long? sharedGenericReturnStack)
    {
        receiver = signature.IsStatic ? null : 0;
        runtimeMethodStack = null;
        sharedGenericReturnInput = null;
        sharedGenericReturnStack = null;
        var abi = _fallback as IAbiLayoutClassifier ?? _signatures.Abi;
        var types = signature.Parameters
            .Select((parameter, index) => ParameterAbiType(
                abi,
                AbiShape(parameter, index < declared.Length ? declared[index] : null)))
            .ToArray();
        var returnsThroughShared = _signatures.ReturnsThroughSharedBuffer(record);
        if (_abiMapper.TryMapArguments(
                signature.IsStatic,
                types,
                returnsThroughShared,
                out receiver,
                out arguments,
                out runtimeMethodStack,
                out sharedGenericReturnInput,
                out sharedGenericReturnStack))
        {
            return true;
        }

        var general = signature.IsStatic ? 0 : 1;
        var vector = 0;
        var intLimit = _abiSpec.IntArgumentRegisters.Count;
        var floatLimit = _abiSpec.FloatArgumentRegisters.Count;
        var result = ImmutableArray.CreateBuilder<int>();
        foreach (var parameter in signature.Parameters)
        {
            if (parameter.Type is TypeConstraint.Float)
            {
                if (vector >= floatLimit)
                {
                    arguments = [];
                    return false;
                }

                result.Add(_abiSpec.FloatArgBaseIndex + vector++);
            }
            else
            {
                if (general >= intLimit)
                {
                    arguments = [];
                    return false;
                }

                result.Add(_abiSpec.IntArgBaseIndex + general++);
            }
        }

        arguments = result.ToImmutable();
        return true;
    }

    private static bool TryAddress(string value, out ulong address)
    {
        var text = value.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? value[2..]
            : value;
        return ulong.TryParse(
            text,
            NumberStyles.AllowHexSpecifier,
            CultureInfo.InvariantCulture,
            out address);
    }
}
