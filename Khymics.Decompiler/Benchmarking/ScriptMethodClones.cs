using System.Buffers.Binary;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Benchmarking;

/// <summary>
/// il2cpp 把程序集拆进多个编译单元，并给跨单元复用的辅助方法标了 <c>inline</c>：
/// clang 未内联时在调用方编译单元落出完整本地副本，其地址不在 script.json 方法表里，但机器码与原方法
/// 按绝对目标归一化所有 PC 相对指令后逐条完全一致。
///
/// 归一化保持完整语义等价（绝不抹除目标）：
/// - 函数内相对跳转保持原 32 位编码（相对偏移完全相同）；
/// - 外部 <c>bl</c> / 尾调 <c>b</c> 归一化为「操作码 + 绝对目标地址」；
/// - <c>adrp</c> / <c>adr</c> / <c>ldr literal</c> 归一化为「操作码与目的寄存器 + 绝对页/地址（函数内则相对起点）」。
/// 仅当完整函数（长度 ≥ 16 字节、按 <c>.eh_frame</c> FDE 定界）与 script.json 中**唯一**一条方法定义完全一致时才绑定，
/// 共享泛型 / ICF 合并项记为歧义永不误绑。索引惰性构建，无未知调用时零开销。
/// </summary>
public sealed class ScriptMethodClones(
    IBinaryImage image,
    IEnumerable<ScriptMethodRecord> records,
    Func<ulong, bool>? isRuntimeHelper = null,
    Func<ScriptMethodRecord, (string ReturnType, int ParamCount, bool HasPointerParam, bool IsStatic)?>? describeMethod = null,
    IReadOnlyDictionary<ulong, ulong>? precomputedBounds = null) : IMethodCloneRecognizer
{
    private const int MinimumBytes = 16;

    private readonly IBinaryImage _image = image ?? throw new ArgumentNullException(nameof(image));
    private readonly ScriptMethodRecord[] _records = [.. (records ?? throw new ArgumentNullException(nameof(records))).Where(r => r.Address != 0)];
    private readonly Func<ulong, bool>? _isRuntimeHelper = isRuntimeHelper;
    private readonly Func<ScriptMethodRecord, (string ReturnType, int ParamCount, bool HasPointerParam, bool IsStatic)?>? _describeMethod = describeMethod;
    private readonly IReadOnlyDictionary<ulong, ulong>? _precomputedBounds = precomputedBounds;
    private readonly Lock _gate = new();
    private readonly System.Collections.Concurrent.ConcurrentDictionary<ulong, ScriptMethodRecord?> _cache = new();
    private IReadOnlyDictionary<ulong, ulong>? _bounds;
    private Dictionary<ulong, List<IndexedFunction>>? _index;
    private Dictionary<ulong, List<CanonicalFunction>>? _canonicalIndex;
    private Dictionary<ulong, List<CanonicalFunction>>? _metadataCallIndex;
    private (ulong Start, ulong End)[]? _bssRanges;
    private (ulong Start, ulong End)[]? _gotRanges;

    /// <summary>在并行导出启动前一次性预热只读索引，避免多个工作线程在单方法时间预算内排队等待首次建索引。</summary>
    public void Warmup()
    {
        EnsureIndex();
        EnsureCanonicalIndex();
    }

    private readonly record struct IndexedFunction(ulong Start, ulong End, ScriptMethodRecord? UniqueRecord);
    private readonly record struct CanonicalFunction(
        ulong Start,
        ulong End,
        ulong[] Tokens,
        ulong[] InitEntries,
        ulong[] GlobalSymbols,
        ulong[] NonLeafCalls,
        int LeafCallCount,
        ScriptMethodRecord? UniqueRecord);

    public bool TryResolve(ulong address, out ScriptMethodRecord record)
    {
        record = null!;
        if (address == 0)
        {
            return false;
        }

        if (_cache.TryGetValue(address, out var cached))
        {
            if (cached is null)
            {
                return false;
            }

            record = cached;
            return true;
        }

        EnsureIndex();
        var resolved = ResolveCore(address);
        _cache.TryAdd(address, resolved);
        if (resolved is null)
        {
            return false;
        }

        record = resolved;
        return true;
    }

    private void EnsureIndex()
    {
        if (Volatile.Read(ref _index) is not null)
        {
            return;
        }

        lock (_gate)
        {
            if (_index is not null)
            {
                return;
            }

            if (_image.Architecture != BinaryArchitecture.AArch64)
            {
                _bounds = new Dictionary<ulong, ulong>();
                Volatile.Write(ref _index, new Dictionary<ulong, List<IndexedFunction>>());
                return;
            }

            var bounds = _precomputedBounds
                ?? new BinaryUnwindReader().ReadFunctionBounds(_image);
            var built = new Dictionary<ulong, List<IndexedFunction>>();

            foreach (var group in _records.GroupBy(r => r.Address))
            {
                var start = group.Key;
                if (!bounds.TryGetValue(start, out var end)
                    || !TryHashFunction(start, end, out var hash))
                {
                    continue;
                }

                var items = group.ToArray();
                var unique = items.Length == 1 ? items[0] : null;
                if (!built.TryGetValue(hash, out var bucket))
                {
                    bucket = [];
                    built[hash] = bucket;
                }

                bucket.Add(new IndexedFunction(start, end, unique));
            }

            _bounds = bounds;
            Volatile.Write(ref _index, built);
        }
    }

    private ScriptMethodRecord? ResolveCore(ulong address)
    {
        // 已被 HelperWrapperBinder 识别为 il2cpp 运行时助手（如 outlined NullCheck / ClassInit / WriteBarrier / Throw）的地址
        // 绝不能被跨编译单元副本匹配劫持到恰好同字节的内部 BCL 方法（例如 System.Linq.Expressions.Interpreter.Instruction.NullCheck）。
        if (_isRuntimeHelper?.Invoke(address) == true)
        {
            return null;
        }

        if (_bounds is null
            || _index is null
            || !_bounds.TryGetValue(address, out var end))
        {
            return null;
        }

        if (TryHashFunction(address, end, out var hash)
            && _index.TryGetValue(hash, out var bucket))
        {
            ScriptMethodRecord? matched = null;
            var ambiguous = false;
            foreach (var candidate in bucket)
            {
                if (candidate.End - candidate.Start != end - address
                    || !NormalizedEqual(address, end, candidate.Start, candidate.End))
                {
                    continue;
                }

                // 命中了 ICF / 共享泛型多义项，或命中了第二个不同的方法定义：拒绝绑定。
                if (candidate.UniqueRecord is null)
                {
                    ambiguous = true;
                    break;
                }

                if (matched is not null && matched.Method != candidate.UniqueRecord.Method)
                {
                    ambiguous = true;
                    break;
                }

                matched = candidate.UniqueRecord;
            }

            if (ambiguous)
            {
                return null;
            }

            if (matched is not null)
            {
                return matched;
            }
        }

        return ResolveCanonicalCore(address, end);
    }

    /// <summary>
    /// 第二阶段：跨编译单元 <c>_inline</c> 副本归一化。
    /// il2cpp 在不同编译单元生成的同方法副本可能仅差三处：
    /// 1) 各自编译单元的 <c>.bss</c> <c>s_Il2CppMethodInitialized</c> 标志位地址及 <c>cbnz</c>/<c>tbnz</c>；
    /// 2) 本单元直接 <c>adrp+add</c> 寻址元数据槽 vs 跨单元经 <c>.got</c> <c>adrp+ldr</c> 间接取同一元数据槽；
    /// 3) 因此多/少保存一个 callee-saved 寄存器导致的序言/尾声与寄存器号差异。
    /// 提取初始化元数据列表、解析后的非 BSS 全局符号集合、全部外部调用绝对目标及去序言/寄存器号后的体指令序列，
    /// 仅当与 script.json 中唯一方法定义 100% 逐项一致时才绑定。
    /// </summary>
    private ScriptMethodRecord? ResolveCanonicalCore(ulong address, ulong end)
    {
        EnsureCanonicalIndex();
        var trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_CLONES") == "1";
        if (_canonicalIndex is null
            || !TryBuildCanonicalTokens(address, end, out var parsed, out var hash))
        {
            if (trace)
            {
                Console.Error.WriteLine($"[clones] 0x{address:X}..0x{end:X}: TryBuildCanonicalTokens=false");
            }

            return null;
        }

        // 第二阶段剥离了寄存器号与序言/尾声；零符号身份的纯算术叶函数（无元数据初始化、无全局符号、无任何调用）
        // 在剥离寄存器号后会与无关程序集的 internal 辅助方法（例如 Mathf.RoundToInt(float) 撞上
        // ComputedTransitionUtils.ConvertTransitionTime(TimeValue)）产生灾难性误绑，必须拒绝。
        if (parsed.InitEntries.Length == 0
            && parsed.GlobalSymbols.Length == 0
            && parsed.NonLeafCalls.Length == 0
            && parsed.LeafCallCount == 0)
        {
            if (trace)
            {
                Console.Error.WriteLine($"[clones] 0x{address:X}: skip canonical match for zero-identity leaf (len={parsed.Tokens.Length})");
            }

            return null;
        }

        var queryReadsArgs = ReadsInputArgRegisters(address, end);
        var tokens = parsed.Tokens;
        if (!_canonicalIndex.TryGetValue(hash, out var bucket))
        {
            if (trace)
            {
                Console.Error.WriteLine($"[clones] 0x{address:X}..0x{end:X}: no hash bucket (len={tokens.Length}, hash=0x{hash:X}, tok0..5={string.Join(",", tokens.Take(6).Select(t => $"0x{t:X}"))})");
            }

            return ResolveByMetadataAndCallsCore(address, end, parsed, trace);
        }

        var matches = new List<ScriptMethodRecord>();
        var sawAmbiguousAddress = false;
        foreach (var candidate in bucket)
        {
            if (candidate.Tokens.Length != tokens.Length
                || !candidate.Tokens.AsSpan().SequenceEqual(tokens)
                || ReadsInputArgRegisters(candidate.Start, candidate.End) != queryReadsArgs)
            {
                continue;
            }

            if (candidate.UniqueRecord is null)
            {
                sawAmbiguousAddress = true;
                continue;
            }

            if (!matches.Any(m => m.Method == candidate.UniqueRecord.Method))
            {
                matches.Add(candidate.UniqueRecord);
            }
        }

        if (sawAmbiguousAddress || matches.Count == 0)
        {
            if (trace)
            {
                Console.Error.WriteLine($"[clones] 0x{address:X}: matched=null (ambig={sawAmbiguousAddress}, count={matches.Count})");
            }

            return sawAmbiguousAddress ? null : ResolveByMetadataAndCallsCore(address, end, parsed, trace);
        }

        if (matches.Count == 1)
        {
            if (trace)
            {
                Console.Error.WriteLine($"[clones] 0x{address:X}: matched={matches[0].Method}");
            }

            return matches[0];
        }

        var disambiguated = DisambiguateIdenticalCode(address, end, matches);
        if (trace)
        {
            Console.Error.WriteLine($"[clones] 0x{address:X}: disambiguated={disambiguated?.Method.ToString() ?? "null"} from [{string.Join(", ", matches.Select(m => m.Method))}]");
        }

        return disambiguated;
    }

    /// <summary>
    /// 第三阶段：跨编译单元叶内联差异副本识别。
    /// 同一 C++ inline 方法在调用方单元与原定义单元可能唯一差在某个极短无调用叶辅助（如值类型小 .ctor）
    /// 一边被内联、另一边保留为 <c>bl leaf</c>。当两份函数拥有 ≥ 2 条完全一致的元数据初始化序列、
    /// ≥ 2 个完全一致的全局非 BSS 符号集合、≥ 1 条完全一致的非叶外部调用序列，且至少一侧存在叶调用、
    /// 并在 script.json 中命中唯一非多义方法定义时，判定为同一方法副本。
    /// </summary>
    private ScriptMethodRecord? ResolveByMetadataAndCallsCore(ulong address, ulong end, CanonicalFunction parsed, bool trace)
    {
        if (_metadataCallIndex is null
            || parsed.InitEntries.Length < 4
            || parsed.GlobalSymbols.Length < 2
            || parsed.NonLeafCalls.Length < 1)
        {
            return null;
        }

        var sigHash = HashMetadataAndCalls(parsed.InitEntries, parsed.GlobalSymbols, parsed.NonLeafCalls);
        if (!_metadataCallIndex.TryGetValue(sigHash, out var bucket))
        {
            return null;
        }

        var queryReadsArgs = ReadsInputArgRegisters(address, end);
        var matches = new List<ScriptMethodRecord>();
        var sawAmbiguous = false;
        foreach (var candidate in bucket)
        {
            if (!candidate.InitEntries.AsSpan().SequenceEqual(parsed.InitEntries)
                || !candidate.GlobalSymbols.AsSpan().SequenceEqual(parsed.GlobalSymbols)
                || !candidate.NonLeafCalls.AsSpan().SequenceEqual(parsed.NonLeafCalls))
            {
                continue;
            }

            if (candidate.UniqueRecord is null)
            {
                sawAmbiguous = true;
                break;
            }

            if (parsed.LeafCallCount == 0 && candidate.LeafCallCount == 0)
            {
                continue;
            }

            if (ReadsInputArgRegisters(candidate.Start, candidate.End) != queryReadsArgs)
            {
                continue;
            }

            if (!matches.Any(m => m.Method == candidate.UniqueRecord.Method))
            {
                matches.Add(candidate.UniqueRecord);
            }
        }

        if (sawAmbiguous || matches.Count != 1)
        {
            if (trace)
            {
                Console.Error.WriteLine($"[clones] 0x{address:X}: pass3 matched=null (ambig={sawAmbiguous}, count={matches.Count}, init={parsed.InitEntries.Length}, globals={parsed.GlobalSymbols.Length}, nonLeaf={parsed.NonLeafCalls.Length}, leaf={parsed.LeafCallCount})");
            }

            return null;
        }

        if (trace)
        {
            Console.Error.WriteLine($"[clones] 0x{address:X}: pass3 matched={matches[0].Method} (init={parsed.InitEntries.Length}, globals={parsed.GlobalSymbols.Length}, nonLeaf={parsed.NonLeafCalls.Length}, leaf={parsed.LeafCallCount})");
        }

        return matches[0];
    }

    private static ulong HashMetadataAndCalls(ulong[] initEntries, ulong[] globalSymbols, ulong[] nonLeafCalls)
    {
        const ulong offsetBasis = 14695981039346656037UL;
        const ulong prime = 1099511628211UL;
        var h = offsetBasis ^ ((ulong)initEntries.Length << 32) ^ ((ulong)globalSymbols.Length << 16) ^ (ulong)nonLeafCalls.Length;
        h *= prime;
        foreach (var item in initEntries)
        {
            h ^= item;
            h *= prime;
        }

        h ^= 0xCC01_0000_0000_0000UL;
        h *= prime;
        foreach (var item in globalSymbols)
        {
            h ^= item;
            h *= prime;
        }

        h ^= 0xCC02_0000_0000_0000UL;
        h *= prime;
        foreach (var item in nonLeafCalls)
        {
            h ^= item;
            h *= prime;
        }

        return h;
    }

    /// <summary>纯无调用、无分支、无全局引用的极短叶函数（如小结构体 <c>.ctor</c>，长度 ≤ 64 字节、末尾为 <c>ret</c>）。</summary>
    private bool IsTinyLeafHelper(ulong target)
    {
        if (_bounds is null || !_bounds.TryGetValue(target, out var end))
        {
            return false;
        }

        var byteLength = end - target;
        if (byteLength is < 4 or > 64 || (byteLength & 3) != 0)
        {
            return false;
        }

        ReadOnlySpan<byte> bytes;
        try
        {
            bytes = _image.ReadBytes(target, (int)byteLength).Span;
        }
        catch (InvalidDataException)
        {
            return false;
        }

        var count = bytes.Length / 4;
        if (BinaryPrimitives.ReadUInt32LittleEndian(bytes[((count - 1) * 4)..]) != 0xD65F03C0u)
        {
            return false;
        }

        for (var i = 0; i < count - 1; i++)
        {
            var w = BinaryPrimitives.ReadUInt32LittleEndian(bytes[(i * 4)..]);
            // 拒绝任何分支 / 调用 / 间接跳转 / adrp 全局引用
            if ((w & 0x7C000000u) == 0x14000000u // b / bl
                || (w & 0xFE000000u) == 0xD6000000u // br / blr / ret
                || (w & 0xFF000010u) == 0x54000000u // b.cond
                || (w & 0x7E000000u) == 0x34000000u // cbz / cbnz
                || (w & 0x7E000000u) == 0x36000000u // tbz / tbnz
                || (w & 0x9F000000u) == 0x90000000u) // adrp
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 多个方法定义拥有 100% 相同的规范化机器码、初始化元数据、全局符号与外部调用（语义完全等价）时的确定性消歧：
    /// <ol>
    ///   <li>若函数体根本不读任何入参寄存器（纯常量/静态字段读取器，如 <c>Vector3.get_zero</c> 与若干仅写 <c>return Vector3.zero;</c>
    ///       的实例包装方法），且候选中恰好只有唯一一个无用户形参的静态方法，选该静态方法；</li>
    ///   <li>若全部候选都声明在同一类型上且参数个数与返回类型相同（如 <c>Vector3.get_normalized()</c> 与内部 <c>Vector3.Normalize(Vector3*)</c>），
    ///       优先唯一不带原始指针形参的属性 getter / 实例方法。</li>
    /// </ol>
    /// </summary>
    private ScriptMethodRecord? DisambiguateIdenticalCode(ulong address, ulong end, List<ScriptMethodRecord> matches)
    {
        if (!ReadsInputArgRegisters(address, end))
        {
            var staticZeroArg = matches.Where(m =>
                IsStaticZeroArgSignature(m.Signature)
                || (string.IsNullOrEmpty(m.Signature)
                    && _describeMethod?.Invoke(m) is { IsStatic: true, ParamCount: 0 })).ToList();
            if (staticZeroArg.Count == 1)
            {
                return staticZeroArg[0];
            }
        }

        var firstType = matches[0].Method.DeclaringType;
        if (matches.All(m => m.Method.DeclaringType == firstType))
        {
            var parsed = matches.Select(m =>
            {
                var fromText = ParseSignatureShape(m.Signature);
                if (fromText is not null)
                {
                    return (Record: m, Sig: fromText);
                }

                if (_describeMethod?.Invoke(m) is { } meta)
                {
                    return (Record: m, Sig: ((string ReturnType, int ParamCount, bool HasPointerParam)?)(meta.ReturnType, meta.ParamCount, meta.HasPointerParam));
                }

                return (Record: m, Sig: null);
            }).ToList();
            if (parsed.All(p => p.Sig is not null)
                && parsed.All(p => p.Sig!.Value.ReturnType == parsed[0].Sig!.Value.ReturnType
                    && p.Sig!.Value.ParamCount == parsed[0].Sig!.Value.ParamCount))
            {
                var nonPointerGetters = parsed
                    .Where(p => !p.Sig!.Value.HasPointerParam && p.Record.Method.Name.StartsWith("get_", StringComparison.Ordinal))
                    .Select(p => p.Record)
                    .ToList();
                if (nonPointerGetters.Count == 1)
                {
                    return nonPointerGetters[0];
                }

                var nonPointer = parsed
                    .Where(p => !p.Sig!.Value.HasPointerParam)
                    .Select(p => p.Record)
                    .ToList();
                if (nonPointer.Count == 1)
                {
                    return nonPointer[0];
                }

                // Unity 6000+ 在值类型上新增了 `static R Foo(in T value)` 重载，与实例属性 `readonly R get_foo()`
                // 在 AAPCS64 下签名完全同形（均接收 `T*` 于 x0、返回同型 R）且体指令逐条等价；
                // 二者语义 100% 等价，择唯一的 `get_*` 属性读取器可避免退回 call.unknown 并还原自然属性写法。
                if (parsed.All(p => p.Sig!.Value.HasPointerParam == parsed[0].Sig!.Value.HasPointerParam))
                {
                    var getters = parsed
                        .Where(p => p.Record.Method.Name.StartsWith("get_", StringComparison.Ordinal))
                        .Select(p => p.Record)
                        .ToList();
                    if (getters.Count == 1)
                    {
                        return getters[0];
                    }
                }
            }
        }

        return null;
    }

    private static bool IsStaticZeroArgSignature(string signature)
    {
        var open = signature.IndexOf('(');
        var close = signature.LastIndexOf(')');
        if (open < 0 || close <= open)
        {
            return false;
        }

        var inner = signature[(open + 1)..close].Trim();
        return inner.Length == 0 || inner is "const MethodInfo* method" or "const MethodInfo*";
    }

    private static (string ReturnType, int ParamCount, bool HasPointerParam)? ParseSignatureShape(string signature)
    {
        var open = signature.IndexOf('(');
        var close = signature.LastIndexOf(')');
        if (open <= 0 || close <= open)
        {
            return null;
        }

        var prefix = signature[..open].Trim();
        var lastSpace = prefix.LastIndexOf(' ');
        if (lastSpace <= 0)
        {
            return null;
        }

        var retType = prefix[..lastSpace].Trim();
        var parts = signature[(open + 1)..close]
            .Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries)
            .Where(p => !p.StartsWith("const MethodInfo*", StringComparison.Ordinal))
            .ToArray();
        var hasPtr = parts.Any(p => p.Contains('*', StringComparison.Ordinal));
        return (retType, parts.Length, hasPtr);
    }

    /// <summary>
    /// 粗略而保守地判定函数是否在写入前读取了任何 AAPCS64 入参寄存器（<c>x0..x7</c> / <c>v0..v7</c>）。
    /// 返回 <c>false</c> 仅当在首个调用/分支前没有任何指令以未写入的 <c>x0..x7</c> / <c>v0..v7</c> 为源操作数，
    /// 或整段函数体中所有对 <c>x0..x7</c> / <c>v0..v7</c> 的访问都在其被定值之后。
    /// </summary>
    private bool ReadsInputArgRegisters(ulong start, ulong end)
    {
        if (end <= start || end - start > 512)
        {
            return true;
        }

        ReadOnlySpan<byte> bytes;
        try
        {
            bytes = _image.ReadBytes(start, (int)(end - start)).Span;
        }
        catch (InvalidDataException)
        {
            return true;
        }

        // 仅允许极简静态读取器（如 Vector3.get_zero）的指令子集：任何未识别指令保守视为读取入参。
        var writtenGpr = 0u; // bit r = 1 表示 x{r} 已被先写
        var count = bytes.Length / 4;
        for (var i = 0; i < count; i++)
        {
            var w = BinaryPrimitives.ReadUInt32LittleEndian(bytes[(i * 4)..]);
            if (w == 0xD65F03C0u) // ret
            {
                continue;
            }

            if (IsCalleeSavedStackOp(w)
                || ((w & 0xFFC00000u) == 0xD1000000u && (w & 0x3FFu) == 0x3FFu)
                || ((w & 0xFFC00000u) == 0x91000000u && (w & 0x3FFu) == 0x3FFu))
            {
                continue;
            }

            // adrp xD, page
            if ((w & 0x9F000000u) == 0x90000000u)
            {
                writtenGpr |= 1u << (int)(w & 0x1Fu);
                continue;
            }

            // movz wD/xD, #imm
            if ((w & 0x7F800000u) == 0x52800000u)
            {
                writtenGpr |= 1u << (int)(w & 0x1Fu);
                continue;
            }

            // add xD, xN, #imm12
            if ((w & 0xFFC00000u) == 0x91000000u)
            {
                var rn = (int)((w >> 5) & 0x1Fu);
                if (rn < 8 && (writtenGpr & (1u << rn)) == 0)
                {
                    return true;
                }

                writtenGpr |= 1u << (int)(w & 0x1Fu);
                continue;
            }

            // ldr / ldrb / strb / ldr s (unsigned offset): base Rn must not be unwritten x0..x7
            if ((w & 0x3B000000u) == 0x39000000u)
            {
                var rn = (int)((w >> 5) & 0x1Fu);
                if (rn < 8 && (writtenGpr & (1u << rn)) == 0)
                {
                    return true;
                }

                var isLoad = ((w >> 22) & 1u) != 0;
                var isSimd = ((w >> 26) & 1u) != 0;
                var rt = (int)(w & 0x1Fu);
                if (!isLoad && !isSimd && rt < 8 && (writtenGpr & (1u << rt)) == 0)
                {
                    return true;
                }

                if (isLoad && !isSimd)
                {
                    writtenGpr |= 1u << rt;
                }

                continue;
            }

            // ldp s/d/q, [xN, #imm]
            if ((w & 0x3E400000u) == 0x2C400000u)
            {
                var rn = (int)((w >> 5) & 0x1Fu);
                if (rn < 8 && (writtenGpr & (1u << rn)) == 0)
                {
                    return true;
                }

                continue;
            }

            // cbz/cbnz/tbz/tbnz
            if ((w & 0x7E000000u) == 0x34000000u || (w & 0x7E000000u) == 0x36000000u)
            {
                var rt = (int)(w & 0x1Fu);
                if (rt < 8 && (writtenGpr & (1u << rt)) == 0)
                {
                    return true;
                }

                continue;
            }

            // bl target (uses x0..x7 if not written? Inside init guard only x0 is passed, already written by adrp+add/ldr)
            if ((w & 0xFC000000u) == 0x94000000u)
            {
                if ((writtenGpr & 1u) == 0)
                {
                    return true;
                }

                continue;
            }

            return true;
        }

        return false;
    }

    private void EnsureCanonicalIndex()
    {
        if (Volatile.Read(ref _canonicalIndex) is not null)
        {
            return;
        }

        lock (_gate)
        {
            if (_canonicalIndex is not null)
            {
                return;
            }

            if (_image.Architecture != BinaryArchitecture.AArch64)
            {
                _metadataCallIndex = new Dictionary<ulong, List<CanonicalFunction>>();
                Volatile.Write(ref _canonicalIndex, new Dictionary<ulong, List<CanonicalFunction>>());
                return;
            }

            _bssRanges = [.. _image.Sections
                .Where(s => (s.IsNoBits || s.Name is ".bss" or "__bss") && s.Size > 0)
                .Select(s => (s.VirtualAddress, s.VirtualAddress + s.Size))];
            _gotRanges = _image is ElfImage elfImage && !elfImage.GotRanges.IsDefaultOrEmpty
                ? [.. elfImage.GotRanges.Select(r => (r.Start, r.Start + r.Size))]
                : [];
            if (_gotRanges.Length == 0)
            {
                _gotRanges = [.. _image.Sections
                    .Where(s => s.Name is ".got" or ".got.plt" or "__got" or "__la_symbol_ptr" && s.Size > 0)
                    .Select(s => (s.VirtualAddress, s.VirtualAddress + s.Size))];
            }

            var builtCanonical = new Dictionary<ulong, List<CanonicalFunction>>();
            var builtMetadataCall = new Dictionary<ulong, List<CanonicalFunction>>();
            if (_bounds is not null)
            {
                foreach (var group in _records.GroupBy(r => r.Address))
                {
                    var start = group.Key;
                    if (!_bounds.TryGetValue(start, out var end)
                        || !TryBuildCanonicalTokens(start, end, out var parsed, out var hash))
                    {
                        continue;
                    }

                    var items = group.ToArray();
                    var unique = items.Length == 1 ? items[0] : null;
                    var entry = parsed with { UniqueRecord = unique };
                    if (!builtCanonical.TryGetValue(hash, out var bucket))
                    {
                        bucket = [];
                        builtCanonical[hash] = bucket;
                    }

                    bucket.Add(entry);

                    if (entry.InitEntries.Length >= 4 && entry.GlobalSymbols.Length >= 2 && entry.NonLeafCalls.Length >= 1)
                    {
                        var sigHash = HashMetadataAndCalls(entry.InitEntries, entry.GlobalSymbols, entry.NonLeafCalls);
                        if (!builtMetadataCall.TryGetValue(sigHash, out var sigBucket))
                        {
                            sigBucket = [];
                            builtMetadataCall[sigHash] = sigBucket;
                        }

                        sigBucket.Add(entry);
                    }
                }
            }

            _metadataCallIndex = builtMetadataCall;
            Volatile.Write(ref _canonicalIndex, builtCanonical);
        }
    }

    /// <summary>清除指令覆写的通用寄存器上残留的 <c>adrp</c> 页基址，防止寄存器复用作普通对象指针后把 <c>[xR, #0]</c> 误认成静态全局地址。</summary>
    private static void ClearWrittenAdrpPages(uint w, ulong?[] adrpPage, ulong?[]? resolvedReg)
    {
        void Clear(int reg)
        {
            if (reg is >= 0 and < 31)
            {
                adrpPage[reg] = null;
                if (resolvedReg is not null)
                {
                    resolvedReg[reg] = null;
                }
            }
        }

        // Data processing (immediate): bit[28:26] == 100 (adrp 已在调用前处理)
        if ((w & 0x1C000000u) == 0x10000000u)
        {
            Clear((int)(w & 0x1Fu));
            return;
        }

        // Data processing (register): bit[27:25] == 101
        if ((w & 0x0E000000u) == 0x0A000000u)
        {
            Clear((int)(w & 0x1Fu));
            return;
        }

        // Load/Store (bit[27] == 1, bit[25] == 0): 非 SIMD 的加载与回写基址
        if ((w & 0x0A000000u) == 0x08000000u)
        {
            var isSimd = ((w >> 26) & 1u) != 0;
            // Load/store register pair (bit[29:27] == x01 → bit[29] & bit[28:27] == 01)
            if ((w & 0x3A000000u) == 0x28000000u)
            {
                var isLoad = ((w >> 22) & 1u) != 0;
                if (isLoad && !isSimd)
                {
                    Clear((int)(w & 0x1Fu));
                    Clear((int)((w >> 10) & 0x1Fu));
                }

                // pre-index (11) or post-index (01) writeback updates Rn
                if (((w >> 23) & 1u) != 0)
                {
                    Clear((int)((w >> 5) & 0x1Fu));
                }

                return;
            }

            // Single register load/store (unsigned offset / pre/post/unscaled / reg offset)
            if ((w & 0x3B000000u) == 0x39000000u || (w & 0x3B200000u) == 0x38000000u)
            {
                var opc = (w >> 22) & 3u;
                var isLoad = opc != 0;
                if (isLoad && !isSimd)
                {
                    Clear((int)(w & 0x1Fu));
                }

                // pre/post-index writeback on unscaled/imm9 form: bit[24]==0 && bit[11:10] is 01 or 11
                if ((w & 0x01000000u) == 0 && ((w >> 10) & 1u) != 0)
                {
                    Clear((int)((w >> 5) & 0x1Fu));
                }
            }
        }
    }

    private bool IsBssAddress(ulong address)
    {
        if (_bssRanges is null)
        {
            return false;
        }

        foreach (var (s, e) in _bssRanges)
        {
            if (address >= s && address < e)
            {
                return true;
            }
        }

        return false;
    }

    private bool IsGotAddress(ulong address)
    {
        if (_gotRanges is null)
        {
            return false;
        }

        foreach (var (s, e) in _gotRanges)
        {
            if (address >= s && address < e)
            {
                return true;
            }
        }

        return false;
    }

    private bool TryResolveGot(ulong slot, out ulong target)
    {
        if (_image.TryGetRelocationTarget(slot, out target) && target != 0)
        {
            return true;
        }

        return _image.TryReadPointer(slot, out target) && target != 0;
    }

    private bool TryBuildCanonicalTokens(ulong start, ulong end, out CanonicalFunction canonical, out ulong hash)
    {
        canonical = default;
        hash = 0;
        if (end <= start)
        {
            return false;
        }

        var byteLength = end - start;
        if (byteLength < MinimumBytes || (byteLength & 3) != 0 || byteLength > 8192)
        {
            return false;
        }

        ReadOnlySpan<byte> bytes;
        try
        {
            bytes = _image.ReadBytes(start, (int)byteLength).Span;
        }
        catch (InvalidDataException)
        {
            return false;
        }

        var count = bytes.Length / 4;
        var words = new uint[count];
        for (var i = 0; i < count; i++)
        {
            words[i] = BinaryPrimitives.ReadUInt32LittleEndian(bytes[(i * 4)..]);
        }

        // 第 1 遍：跟踪 adrp 页基址，识别所有标准 s_Il2CppMethodInitialized 守卫块（含内联辅助带入的多处 .bss 守卫），
        // 并收集解析后的全局非 BSS 符号。
        var adrpPage = new ulong?[32];
        var resolvedReg = new ulong?[32];
        var bssLoadReg = -1;
        var bssFlagAddr = 0UL;
        var bssLoadIdx = -1;
        var activeGuardBranchIdx = -1;
        var activeSkipIdx = -1;
        var guardRanges = new List<(int BranchStart, int SkipEnd, int LoadIdx)>();

        var globalSymbols = new SortedSet<ulong>();
        var initEntries = new List<ulong>();
        var bodyStartIdx = 0;

        for (var i = 0; i < count; i++)
        {
            if (activeSkipIdx >= 0 && i >= activeSkipIdx)
            {
                activeGuardBranchIdx = -1;
                activeSkipIdx = -1;
            }

            var w = words[i];
            var pc = start + (ulong)(i * 4);
            // adrp xD, page
            if ((w & 0x9F000000u) == 0x90000000u)
            {
                var rd = (int)(w & 0x1Fu);
                var immlo = (w >> 29) & 0x3u;
                var immhi = (w >> 5) & 0x7FFFFu;
                var imm21 = SignExtend((immhi << 2) | immlo, 21);
                adrpPage[rd] = unchecked((ulong)((long)(pc & ~0xFFFUL) + (imm21 << 12)));
                resolvedReg[rd] = null;
                continue;
            }

            // add xD, xN, #imm12
            if ((w & 0xFFC00000u) == 0x91000000u)
            {
                var rd = (int)(w & 0x1Fu);
                var rn = (int)((w >> 5) & 0x1Fu);
                if (rn != 31 && adrpPage[rn] is { } page)
                {
                    var addr = page + ((w >> 10) & 0xFFFu);
                    if (rd != 31)
                    {
                        adrpPage[rd] = null;
                        resolvedReg[rd] = addr;
                    }

                    if (!IsBssAddress(addr))
                    {
                        globalSymbols.Add(addr);
                    }
                }
                else if (rd != 31)
                {
                    adrpPage[rd] = null;
                    resolvedReg[rd] = null;
                }

                continue;
            }

            // ldr xD, [xN, #imm12*8]
            if ((w & 0xFFC00000u) == 0xF9400000u)
            {
                var rd = (int)(w & 0x1Fu);
                var rn = (int)((w >> 5) & 0x1Fu);
                if (rn != 31 && adrpPage[rn] is { } page)
                {
                    var slot = page + (((w >> 10) & 0xFFFu) << 3);
                    adrpPage[rd] = null;
                    if (IsGotAddress(slot) && TryResolveGot(slot, out var gotTarget))
                    {
                        resolvedReg[rd] = gotTarget;
                        if (!IsBssAddress(gotTarget))
                        {
                            globalSymbols.Add(gotTarget);
                        }
                    }
                    else
                    {
                        resolvedReg[rd] = slot;
                        if (!IsBssAddress(slot))
                        {
                            globalSymbols.Add(slot);
                        }
                    }
                }
                else
                {
                    adrpPage[rd] = null;
                    resolvedReg[rd] = null;
                }

                continue;
            }

            // ldrb wD, [xN, #imm12] 或 ldarb wD, [xN] — 识别 .bss 标志读（不限于入口前 16 条：内联辅助会带入多处 .bss 守卫）
            if ((w & 0xFFC00000u) == 0x39400000u)
            {
                var rd = (int)(w & 0x1Fu);
                var rn = (int)((w >> 5) & 0x1Fu);
                if (activeGuardBranchIdx < 0 && rn != 31 && adrpPage[rn] is { } page)
                {
                    var addr = page + ((w >> 10) & 0xFFFu);
                    if (IsBssAddress(addr))
                    {
                        bssLoadReg = rd;
                        bssFlagAddr = addr;
                        bssLoadIdx = i;
                    }
                }

                adrpPage[rd] = null;
                resolvedReg[rd] = null;
                continue;
            }

            if ((w & 0xFFFFFC00u) == 0x08DFFC00u)
            {
                var rd = (int)(w & 0x1Fu);
                var rn = (int)((w >> 5) & 0x1Fu);
                if (activeGuardBranchIdx < 0 && rn != 31 && (resolvedReg[rn] ?? adrpPage[rn]) is { } addr && IsBssAddress(addr))
                {
                    bssLoadReg = rd;
                    bssFlagAddr = addr;
                    bssLoadIdx = i;
                }

                if (rd != 31)
                {
                    adrpPage[rd] = null;
                    resolvedReg[rd] = null;
                }

                continue;
            }

            // cbnz wT, skip / tbnz wT, #0, skip（跳过初始化块）
            // 以及入口处的反向极性 cbz wT, initStart / tbz wT, #0, initStart（跨过复制的快速路径跳进初始化块，末尾 strb/stlrb 写同一 .bss 标志后即正文）。
            if (activeGuardBranchIdx < 0 && bssLoadIdx >= 0 && i - bssLoadIdx <= 4)
            {
                var rt = (int)(w & 0x1Fu);
                ulong? target = null;
                var jumpsToInit = false;
                if ((w & 0xFF000000u) == 0x35000000u && rt == bssLoadReg)
                {
                    var imm19 = SignExtend((w >> 5) & 0x7FFFFu, 19);
                    target = unchecked((ulong)((long)pc + (imm19 << 2)));
                }
                else if ((w & 0xFFF80000u) == 0x37000000u && rt == bssLoadReg)
                {
                    var imm14 = SignExtend((w >> 5) & 0x3FFFu, 14);
                    target = unchecked((ulong)((long)pc + (imm14 << 2)));
                }
                else if (bssLoadIdx < 16 && guardRanges.Count == 0 && (w & 0xFF000000u) == 0x34000000u && rt == bssLoadReg)
                {
                    var imm19 = SignExtend((w >> 5) & 0x7FFFFu, 19);
                    target = unchecked((ulong)((long)pc + (imm19 << 2)));
                    jumpsToInit = true;
                }
                else if (bssLoadIdx < 16 && guardRanges.Count == 0 && (w & 0xFFF80000u) == 0x36000000u && rt == bssLoadReg)
                {
                    var imm14 = SignExtend((w >> 5) & 0x3FFFu, 14);
                    target = unchecked((ulong)((long)pc + (imm14 << 2)));
                    jumpsToInit = true;
                }

                if (target is { } branchTarget && branchTarget > pc && branchTarget < end && ((branchTarget - start) & 3) == 0)
                {
                    var targetIdx = (int)((branchTarget - start) / 4);
                    if (!jumpsToInit)
                    {
                        // 验证跳转前最后一条写回的是同一 .bss 标志（strb w, [xBss, #off] 或 stlrb w, [xBss]）
                        if (targetIdx >= i + 3)
                        {
                            var scanAdrp = (ulong?[])adrpPage.Clone();
                            var scanResolved = (ulong?[])resolvedReg.Clone();
                            for (var k = i + 1; k < targetIdx - 1; k++)
                            {
                                AdvanceAdrpAddTracking(words[k], start + (ulong)(k * 4), scanAdrp, scanResolved);
                            }

                            var lastWord = words[targetIdx - 1];
                            if (TryMatchBssFlagStore(lastWord, scanAdrp, scanResolved, bssFlagAddr))
                            {
                                activeGuardBranchIdx = i;
                                activeSkipIdx = targetIdx;
                                if (guardRanges.Count == 0 && bssLoadIdx < 16)
                                {
                                    bodyStartIdx = targetIdx;
                                }

                                guardRanges.Add((i, targetIdx, bssLoadIdx));
                                bssLoadIdx = -1;
                            }
                        }
                    }
                    else if (targetIdx <= i + 6)
                    {
                        // 正向扫描 init 块直至写回同一 .bss 标志的 strb / stlrb，并跟踪块内 adrp / add 对基址寄存器的更新。
                        var limit = Math.Min(count, targetIdx + 96);
                        var scanAdrp = (ulong?[])adrpPage.Clone();
                        var scanResolved = (ulong?[])resolvedReg.Clone();
                        for (var k = targetIdx; k < limit; k++)
                        {
                            var kw = words[k];
                            var kpc = start + (ulong)(k * 4);
                            if (TryMatchBssFlagStore(kw, scanAdrp, scanResolved, bssFlagAddr) && k >= targetIdx + 2)
                            {
                                activeGuardBranchIdx = targetIdx - 1;
                                activeSkipIdx = k + 1;
                                bodyStartIdx = k + 1;
                                guardRanges.Add((targetIdx - 1, k + 1, bssLoadIdx));
                                bssLoadIdx = -1;
                                break;
                            }

                            AdvanceAdrpAddTracking(kw, kpc, scanAdrp, scanResolved);
                        }
                    }
                }
            }

            // bl target（在任意守卫块内记录 (target, x0)）
            if ((w & 0xFC000000u) == 0x94000000u)
            {
                var imm26 = SignExtend(w & 0x03FFFFFFu, 26);
                var target = unchecked((ulong)((long)pc + (imm26 << 2)));
                if (activeGuardBranchIdx >= 0 && i > activeGuardBranchIdx && i < activeSkipIdx)
                {
                    initEntries.Add(target);
                    if (resolvedReg[0] is { } initSym)
                    {
                        initEntries.Add(initSym);
                    }
                }

                // caller-saved x0..x18 清空
                for (var r = 0; r <= 18; r++)
                {
                    adrpPage[r] = null;
                    resolvedReg[r] = null;
                }

                continue;
            }

            // 其它任何覆写通用寄存器的指令（如 `mov x22, x0`、`ldp`、`ldr w`、算术/位运算等）必须清掉该寄存器上残留的 adrp 页基址，
            // 否则后续 `[x22, #0]`（例如读数组对象头）会被误算成 `.bss` 页基址并污染 globalSymbols。
            ClearWrittenAdrpPages(w, adrpPage, resolvedReg);
        }

        bool IsInsideGuard(int idx)
        {
            foreach (var (branchStart, skipEnd, loadIdx) in guardRanges)
            {
                if (idx == loadIdx || (idx >= branchStart && idx < skipEnd))
                {
                    return true;
                }
            }

            return false;
        }

        // 第 2 遍：为 [bodyStartIdx, count) 生成规范化指令流（忽略序言/尾声、全部 .bss 守卫、纯寄存器搬移、adrp/GOT 物化与寄存器号）。
        var bodyTokens = new List<ulong>(count + globalSymbols.Count + initEntries.Count + 4);
        var externalCalls = 0;
        var nonLeafCalls = new List<ulong>();
        var leafCallCount = 0;
        var postAdrp = new ulong?[32];

        // 先放初始化元数据摘要 + 全局非 BSS 符号集合（两者都是确定性排序/保序的绝对地址）。
        bodyTokens.Add(0xAA01_0000_0000_0000UL | (ulong)(uint)initEntries.Count);
        foreach (var entry in initEntries)
        {
            bodyTokens.Add(entry);
        }

        bodyTokens.Add(0xAA02_0000_0000_0000UL | (ulong)(uint)globalSymbols.Count);
        foreach (var sym in globalSymbols)
        {
            bodyTokens.Add(sym);
        }

        bodyTokens.Add(0xAA03_0000_0000_0000UL);
        var bodyOpCount = 0;
        for (var i = bodyStartIdx; i < count; i++)
        {
            if (IsInsideGuard(i))
            {
                continue;
            }

            var w = words[i];
            var pc = start + (ulong)(i * 4);

            // 忽略 adrp 及基于 adrp 的 add / GOT-ldr（已由 globalSymbols 精确表达）
            if ((w & 0x9F000000u) == 0x90000000u)
            {
                var rd = (int)(w & 0x1Fu);
                var immlo = (w >> 29) & 0x3u;
                var immhi = (w >> 5) & 0x7FFFFu;
                var imm21 = SignExtend((immhi << 2) | immlo, 21);
                postAdrp[rd] = unchecked((ulong)((long)(pc & ~0xFFFUL) + (imm21 << 12)));
                continue;
            }

            if ((w & 0xFFC00000u) == 0x91000000u)
            {
                var rd = (int)(w & 0x1Fu);
                var rn = (int)((w >> 5) & 0x1Fu);
                if (rn != 31 && postAdrp[rn] is not null)
                {
                    if (rd != 31)
                    {
                        postAdrp[rd] = null;
                    }

                    continue;
                }

                if (rd != 31)
                {
                    postAdrp[rd] = null;
                }

                // 忽略 add sp, sp, #imm 栈帧恢复
                if (rd == 31 && rn == 31)
                {
                    continue;
                }
            }

            if ((w & 0xFFC00000u) == 0xD1000000u && (w & 0x3FFu) == 0x3FFu)
            {
                // sub sp, sp, #imm 栈帧分配
                continue;
            }

            if ((w & 0xFFC00000u) == 0xF9400000u)
            {
                var rd = (int)(w & 0x1Fu);
                var rn = (int)((w >> 5) & 0x1Fu);
                if (rn != 31 && postAdrp[rn] is { } pPage)
                {
                    var slot = pPage + (((w >> 10) & 0xFFFu) << 3);
                    postAdrp[rd] = null;
                    if (IsGotAddress(slot))
                    {
                        continue;
                    }
                }
                else
                {
                    postAdrp[rd] = null;
                }
            }

            // 忽略纯寄存器搬移 mov xD/wD, xM/wM (orr Rd, xzr/wzr, Rm)
            if ((w & 0x7FE0FFE0u) == 0x2A0003E0u)
            {
                var rd = (int)(w & 0x1Fu);
                if (rd != 31)
                {
                    postAdrp[rd] = null;
                }

                continue;
            }

            // 忽略尾声/序言 callee-saved 栈存取（stp/ldp/str/ldr 基址为 sp 且寄存器为 x19..x30）
            if (IsCalleeSavedStackOp(w))
            {
                ClearWrittenAdrpPages(w, postAdrp, null);
                continue;
            }

            // 外部 bl / 尾调 b
            if ((w & 0x7C000000u) == 0x14000000u)
            {
                var imm26 = SignExtend(w & 0x03FFFFFFu, 26);
                var target = unchecked((ulong)((long)pc + (imm26 << 2)));
                if ((w & 0x80000000u) == 0 && target >= start && target < end)
                {
                    bodyTokens.Add(target >= pc ? 0xBB01_0000_0000_0001UL : 0xBB01_0000_0000_0002UL);
                }
                else
                {
                    externalCalls++;
                    if (IsTinyLeafHelper(target))
                    {
                        leafCallCount++;
                    }
                    else
                    {
                        nonLeafCalls.Add(target);
                    }

                    bodyTokens.Add(0xBB02_0000_0000_0000UL | (w & 0xFC000000u));
                    bodyTokens.Add(target);
                }

                if ((w & 0x80000000u) != 0)
                {
                    for (var r = 0; r <= 18; r++)
                    {
                        postAdrp[r] = null;
                    }
                }

                bodyOpCount++;
                continue;
            }

            ClearWrittenAdrpPages(w, postAdrp, null);

            // b.cond / cbz / cbnz / tbz / tbnz：保留操作码+条件+方向（抹寄存器号和具体位移）
            if ((w & 0xFF000010u) == 0x54000000u)
            {
                var imm19 = SignExtend((w >> 5) & 0x7FFFFu, 19);
                bodyTokens.Add(0xBB03_0000_0000_0000UL | (w & 0xFu) | (imm19 >= 0 ? 0x100UL : 0x200UL));
                bodyOpCount++;
                continue;
            }

            if ((w & 0x7E000000u) == 0x34000000u)
            {
                var imm19 = SignExtend((w >> 5) & 0x7FFFFu, 19);
                // 统一 32/64 位 cbz/cbnz（不区分寄存器号）
                bodyTokens.Add(0xBB04_0000_0000_0000UL | ((w >> 24) & 0xFFu) | (imm19 >= 0 ? 0x1000UL : 0x2000UL));
                bodyOpCount++;
                continue;
            }

            if ((w & 0x7E000000u) == 0x36000000u)
            {
                var imm14 = SignExtend((w >> 5) & 0x3FFFu, 14);
                bodyTokens.Add(0xBB05_0000_0000_0000UL | ((w >> 19) & 0x1FFFu) | (imm14 >= 0 ? 0x100000UL : 0x200000UL));
                bodyOpCount++;
                continue;
            }

            // 无符号立即数偏移 load/store（保留操作码、宽度、符号与完整 12 位偏移，仅抹 Rt/Rn）
            if ((w & 0x3B000000u) == 0x39000000u)
            {
                bodyTokens.Add(0xBB06_0000_0000_0000UL | (ulong)(w & 0xFFFFFC00u));
                bodyOpCount++;
                continue;
            }

            // ret
            if (w == 0xD65F03C0u)
            {
                bodyTokens.Add(0xBBFF_0000_0000_0000UL);
                bodyOpCount++;
                continue;
            }

            // 其它指令：保留操作码与立即数字段，抹去通用/浮点目标与源寄存器号（低 10 位）
            bodyTokens.Add(0xBB07_0000_0000_0000UL | (ulong)(w & 0xFFFFFC00u));
            bodyOpCount++;
        }

        // 必须有至少 1 个全局非 BSS 符号或外部调用，且体长度足够，杜绝极短 getter 误撞。
        if ((globalSymbols.Count == 0 && externalCalls == 0) || bodyOpCount < 4)
        {
            return false;
        }

        var tokens = bodyTokens.ToArray();
        const ulong offsetBasis = 14695981039346656037UL;
        const ulong prime = 1099511628211UL;
        var h = offsetBasis ^ (ulong)tokens.Length;
        h *= prime;
        foreach (var token in tokens)
        {
            h ^= token;
            h *= prime;
        }

        hash = h;
        canonical = new CanonicalFunction(
            start,
            end,
            tokens,
            [.. initEntries],
            [.. globalSymbols],
            [.. nonLeafCalls],
            leafCallCount,
            UniqueRecord: null);
        return true;
    }

    private static bool IsCalleeSavedStackOp(uint w)
    {
        var rn = (int)((w >> 5) & 0x1Fu);
        if (rn != 31)
        {
            return false;
        }

        // stp / ldp with base sp: bits[29:27]=101 (GPR) or 001/101 (SIMD)
        if ((w & 0x3A000000u) == 0x28000000u)
        {
            var rt = (int)(w & 0x1Fu);
            var rt2 = (int)((w >> 10) & 0x1Fu);
            return IsCalleeSavedReg(rt) && IsCalleeSavedReg(rt2);
        }

        // str / ldr pre/post-indexed or unsigned-offset with base sp
        if ((w & 0x3B200400u) == 0x38000400u || (w & 0x3B000000u) == 0x39000000u)
        {
            var rt = (int)(w & 0x1Fu);
            return IsCalleeSavedReg(rt);
        }

        return false;
    }

    private static bool IsCalleeSavedReg(int reg) => reg is >= 19 and <= 30;

    private bool TryHashFunction(ulong start, ulong end, out ulong hash)
    {
        hash = 0;
        if (end <= start)
        {
            return false;
        }

        var byteLength = end - start;
        if (byteLength < MinimumBytes || (byteLength & 3) != 0 || byteLength > int.MaxValue)
        {
            return false;
        }

        ReadOnlySpan<byte> bytes;
        try
        {
            bytes = _image.ReadBytes(start, (int)byteLength).Span;
        }
        catch (InvalidDataException)
        {
            return false;
        }

        const ulong offsetBasis = 14695981039346656037UL;
        const ulong prime = 1099511628211UL;
        var h = offsetBasis ^ byteLength;
        h *= prime;

        for (var offset = 0; offset < bytes.Length; offset += 4)
        {
            var word = BinaryPrimitives.ReadUInt32LittleEndian(bytes[offset..]);
            var (normalizedWord, target) = NormalizeInstruction(word, start + (ulong)offset, start, end);
            h ^= normalizedWord;
            h *= prime;
            if (target != 0)
            {
                h ^= target;
                h *= prime;
            }
        }

        hash = h;
        return true;
    }

    private bool NormalizedEqual(ulong startA, ulong endA, ulong startB, ulong endB)
    {
        var byteLength = endA - startA;
        if (byteLength != endB - startB || byteLength > int.MaxValue)
        {
            return false;
        }

        ReadOnlySpan<byte> bytesA;
        ReadOnlySpan<byte> bytesB;
        try
        {
            bytesA = _image.ReadBytes(startA, (int)byteLength).Span;
            bytesB = _image.ReadBytes(startB, (int)byteLength).Span;
        }
        catch (InvalidDataException)
        {
            return false;
        }

        for (var offset = 0; offset < bytesA.Length; offset += 4)
        {
            var wordA = BinaryPrimitives.ReadUInt32LittleEndian(bytesA[offset..]);
            var wordB = BinaryPrimitives.ReadUInt32LittleEndian(bytesB[offset..]);
            var normA = NormalizeInstruction(wordA, startA + (ulong)offset, startA, endA);
            var normB = NormalizeInstruction(wordB, startB + (ulong)offset, startB, endB);
            if (normA != normB)
            {
                return false;
            }
        }

        return true;
    }

    private static (uint Word, ulong Target) NormalizeInstruction(uint word, ulong pc, ulong start, ulong end)
    {
        // b (000101) / bl (100101)
        if ((word & 0x7C000000u) == 0x14000000u)
        {
            var imm26 = SignExtend(word & 0x03FFFFFFu, 26);
            var target = unchecked((ulong)((long)pc + (imm26 << 2)));
            if ((word & 0x80000000u) == 0 && target >= start && target < end)
            {
                return (word, 0UL);
            }

            return (word & 0xFC000000u, target);
        }

        // adr (op=0, bits[28:24]=10000) / adrp (op=1, bits[28:24]=10000)
        if ((word & 0x1F000000u) == 0x10000000u)
        {
            var immlo = (word >> 29) & 0x3u;
            var immhi = (word >> 5) & 0x7FFFFu;
            var imm21 = SignExtend((immhi << 2) | immlo, 21);
            if ((word & 0x80000000u) != 0)
            {
                var page = unchecked((ulong)((long)(pc & ~0xFFFUL) + (imm21 << 12)));
                return (word & 0x9F00001Fu, page);
            }

            var target = unchecked((ulong)((long)pc + imm21));
            return target >= start && target < end
                ? (word & 0x9F00001Fu, (target - start) | (1UL << 63))
                : (word & 0x9F00001Fu, target);
        }

        // ldr (literal): bits[29:27]=011, bit[25]=0, bit[24]=0 => (word & 0x3B000000) == 0x18000000
        if ((word & 0x3B000000u) == 0x18000000u)
        {
            var imm19 = SignExtend((word >> 5) & 0x7FFFFu, 19);
            var target = unchecked((ulong)((long)pc + (imm19 << 2)));
            return target >= start && target < end
                ? (word & 0xFF00001Fu, (target - start) | (1UL << 63))
                : (word & 0xFF00001Fu, target);
        }

        return (word, 0UL);
    }

    private static void AdvanceAdrpAddTracking(
        uint kw,
        ulong kpc,
        ulong?[] scanAdrp,
        ulong?[] scanResolved)
    {
        if ((kw & 0x9F000000u) == 0x90000000u)
        {
            var krd = (int)(kw & 0x1Fu);
            var kimmlo = (kw >> 29) & 0x3u;
            var kimmhi = (kw >> 5) & 0x7FFFFu;
            var kimm21 = SignExtend((kimmhi << 2) | kimmlo, 21);
            if (krd != 31)
            {
                scanAdrp[krd] = unchecked((ulong)((long)(kpc & ~0xFFFUL) + (kimm21 << 12)));
                scanResolved[krd] = null;
            }
        }
        else if ((kw & 0xFFC00000u) == 0x91000000u)
        {
            var krd = (int)(kw & 0x1Fu);
            var krn = (int)((kw >> 5) & 0x1Fu);
            if (krd != 31)
            {
                if (krn != 31 && scanAdrp[krn] is { } kpage)
                {
                    scanResolved[krd] = kpage + ((kw >> 10) & 0xFFFu);
                    scanAdrp[krd] = null;
                }
                else
                {
                    scanAdrp[krd] = null;
                    scanResolved[krd] = null;
                }
            }
        }
        else
        {
            ClearWrittenAdrpPages(kw, scanAdrp, scanResolved);
        }
    }

    private static bool TryMatchBssFlagStore(
        uint word,
        ulong?[] adrpPage,
        ulong?[] resolvedReg,
        ulong bssFlagAddr)
    {
        if ((word & 0xFFC00000u) == 0x39000000u)
        {
            var srn = (int)((word >> 5) & 0x1Fu);
            var soff = (word >> 10) & 0xFFFu;
            return srn != 31 && adrpPage[srn] is { } sPage && sPage + soff == bssFlagAddr;
        }

        if ((word & 0xFFFFFC00u) == 0x089FFC00u)
        {
            var srn = (int)((word >> 5) & 0x1Fu);
            return srn != 31
                && ((resolvedReg[srn] is { } r && r == bssFlagAddr)
                    || (adrpPage[srn] is { } p && p == bssFlagAddr));
        }

        return false;
    }

    private static long SignExtend(uint value, int bits)
    {
        var shift = 64 - bits;
        return ((long)value << shift) >> shift;
    }
}
