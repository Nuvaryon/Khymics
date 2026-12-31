using System.Collections.Concurrent;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>
/// 只读对照（docs/ORIGIN_ENGINE.md 的 M0）：<c>IL2CPP_TRACE_ORIGINS=1</c> 时降层入口记下每个方法的来源事实，
/// 残留普查（<c>[access]</c> 行）在每条没解开的访存后面补上「按来源它的地址是什么」。不改任何行为，只为量引擎答得出多少。
/// 接管落地（M2）之后事实改为显式传递，这个按方法键的表随之删除。
/// </summary>
public static class OriginTrace
{
    public static readonly bool Enabled = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

    private static readonly ConcurrentDictionary<MethodKey, (OriginFacts Facts, ILookup<ulong, MemorySite> ByAddress, Semantics.SemanticMethodModel Model, Semantics.SemanticResolverSet Resolvers)> s_methods = new();

    public static void Remember(SsaMethod method, Semantics.SemanticMethodModel model, Semantics.SemanticResolverSet resolvers)
    {
        if (!Enabled)
        {
            return;
        }

        var facts = OriginFacts.Run(method);
        var byAddress = facts.Sites
            .SelectMany(site => Addresses(site.Operation.Evidence).Select(address => (address, site)))
            .ToLookup(pair => pair.address, pair => pair.site);
        if (s_methods.TryGetValue(method.Method, out var previous))
        {
            foreach (var group in previous.ByAddress)
            {
                if (!byAddress.Contains(group.Key))
                {
                    s_owners.TryRemove(new KeyValuePair<ulong, MethodKey>(group.Key, method.Method));
                }
            }
        }

        s_methods[method.Method] = (facts, byAddress, model, resolvers);
        foreach (var group in byAddress)
        {
            s_owners[group.Key] = method.Method;
        }
    }

    public static void Forget(MethodKey method)
    {
        if (s_methods.TryRemove(method, out var removed))
        {
            foreach (var group in removed.ByAddress)
            {
                s_owners.TryRemove(new KeyValuePair<ulong, MethodKey>(group.Key, method));
            }
        }
    }

    /// <summary>指令地址 → 记下的方法（发射点只知道残留来自哪条指令，不知道方法键）。</summary>
    private static readonly ConcurrentDictionary<ulong, MethodKey> s_owners = new();

    /// <summary>
    /// 发射点的对照：产物里一处残留来自地址 <paramref name="address"/> 的指令，按来源它访问的是什么。
    /// 普查在语义 IR 上数（含后来被结构化丢掉的跳转表簿记），这里只数真正写进产物的。
    /// </summary>
    public static string? DescribeAt(ulong address, bool store)
    {
        if (!Enabled || !s_owners.TryGetValue(address, out var owner) || !s_methods.TryGetValue(owner, out var entry))
        {
            return null;
        }

        var sites = entry.ByAddress[address].Where(site => site.IsStore == store).ToList();
        if (sites.Count == 0)
        {
            sites = entry.ByAddress[address].ToList();
        }

        if (sites.Count == 0)
        {
            return null;
        }

        var types = entry.Resolvers.Abi is Semantics.IInstanceFieldLookup lookup
            ? new OriginTypes(entry.Facts, entry.Model, lookup, entry.Resolvers.Calls, entry.Resolvers.MetadataUsages, lookup as Semantics.IRuntimeStructureFacts)
            : null;
        return string.Join(" ; ", sites.Select(site => Verdict(entry.Facts, types, site)));
    }

    private static string Verdict(OriginFacts facts, OriginTypes? types, MemorySite site)
    {
        var address = facts.Classify(site.Address);
        var kind = address.Kind is AddressKind.Rooted or AddressKind.Indexed ? $"{address.Kind}:{address.Base.Kind}" : address.Kind.ToString();
        var verdict = types is null ? "untyped" : types.Resolve(site).ToString();
        return $"{kind}\t{verdict}\t{facts.Describe(site.Address)}{Reaching(facts, types, site, address)}";
    }

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<OriginFacts, FrameContents> s_frames = new();

    /// <summary>帧上的读：帧模型（FrameContents）说这段字节是谁写的——只读对照，逐路列出到达定义。</summary>
    private static string Reaching(OriginFacts facts, OriginTypes? types, MemorySite site, AddressClass address)
    {
        if (site.IsStore || address.Kind != AddressKind.Frame || site.Size <= 0 || site.Values.Length == 0)
        {
            return string.Empty;
        }

        var contents = s_frames.GetValue(facts, key => types is null ? FrameContents.Run(key) : types.Frame);
        if (!contents.IsUsable)
        {
            return " ⇐ 帧模型不成立";
        }

        var lane = site.Size / site.Values.Length;
        var parts = new List<string>();
        for (var index = 0; index < site.Values.Length; index++)
        {
            var start = address.Offset + (long)index * lane;
            var reaching = contents.ReachingAt(site.Operation, start, start + lane);
            parts.Add(reaching.Count == 0
                ? "?"
                : string.Join("|", reaching.Select(definition => definition.Kind switch
                {
                    FrameDefinitionKind.Store => $"写@0x{OriginFacts.CallAddress(definition.Operation!) ?? 0:X}",
                    FrameDefinitionKind.CallResult => $"调用结果@0x{OriginFacts.CallAddress(definition.Operation!) ?? 0:X}",
                    FrameDefinitionKind.Clobbered => $"可能被改@0x{OriginFacts.CallAddress(definition.Operation!) ?? 0:X}",
                    FrameDefinitionKind.Copied => $"搬来@0x{OriginFacts.CallAddress(definition.Operation!) ?? 0:X}",
                    FrameDefinitionKind.Filled => $"填@0x{OriginFacts.CallAddress(definition.Operation!) ?? 0:X}",
                    _ => "入口内容"
                })));
        }

        return " ⇐ " + string.Join(" , ", parts);
    }

    private static readonly bool s_frame = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAMEMODEL") == "1";

    /// <summary>
    /// <c>IL2CPP_TRACE_FRAMEMODEL=1</c>：帧模型对这个方法的全部结论——每条帧上的读各路到达的定义、每次拿到帧地址的调用之前地址是否已流出去。
    /// 只读对照用（查「这次读为什么落不了地」）。
    /// </summary>
    public static void DumpFrame(OriginFacts facts, OriginTypes? types)
    {
        if (!s_frame)
        {
            return;
        }

        var contents = types?.Frame ?? FrameContents.Run(facts);
        Console.Error.WriteLine($"[frame-model] {facts.Method.Method} usable={contents.IsUsable} definitions={contents.Definitions.Count}");
        if (!contents.IsUsable)
        {
            return;
        }

        var abi = TargetAbiDescriptor.For(facts.Method.Abi);
        string Where(SsaOperation? operation) => operation is null ? "入口" : $"0x{OriginFacts.CallAddress(operation) ?? 0:X}";
        foreach (var value in facts.Method.Values.Values.Where(value => abi.IsStackPointerRegister(value.Variable)).OrderBy(value => value.Id.Id))
        {
            var definition = facts.DefinitionOf(value.Id);
            Console.Error.WriteLine($"[frame-model-sp] {value.Id} v{value.Version} w{value.Width} = {facts.Describe(facts.FormOf(value.Id))} ← {(definition is var (operation, _) ? $"{operation.Opcode}@{Where(operation)}" : "入口")}");
        }

        foreach (var site in facts.Sites)
        {
            // 帧上的读：地址字面上是帧地址的，和经必然等于某个帧地址的指针的。
            if (site.IsStore || contents.AccessOf(site.Operation) is not { } lanes)
            {
                continue;
            }

            var parts = new List<string>();
            foreach (var (start, end) in lanes)
            {
                var reaching = contents.ReachingAt(site.Operation, start, end);
                parts.Add(reaching.Count == 0
                    ? "?"
                    : string.Join("|", reaching.Select(definition => definition.Kind switch
                    {
                        FrameDefinitionKind.Store => $"写@{Where(definition.Operation)}={(definition.Value is { } value ? facts.Describe(facts.FormOf(value)) : "?")}",
                        FrameDefinitionKind.CallResult => $"调用结果@{Where(definition.Operation)}",
                        FrameDefinitionKind.Clobbered => $"可能被改@{Where(definition.Operation)}",
                        FrameDefinitionKind.Copied => $"搬来@{Where(definition.Operation)}{(contents.CopySourceOf(definition) is { } from ? $"←帧{from:+#;-#;+0}" : string.Empty)}",
                        FrameDefinitionKind.Filled => $"填@{Where(definition.Operation)}={contents.FillByteOf(definition)?.ToString() ?? "?"}",
                        _ => "入口内容"
                    })));
            }

            Console.Error.WriteLine(
                $"[frame-model-read] {Where(site.Operation)} [{facts.Describe(site.Address)}]:{site.Size}"
                + (contents.IsThroughPointer(site.Operation) ? $" 经指针=帧{lanes[0].Start:+#;-#;+0}" : string.Empty)
                + (contents.IsRetainedBefore(site.Operation) ? " 已流出" : string.Empty)
                + $" ⇐ {string.Join(" , ", parts)}");
        }

        foreach (var site in facts.Sites)
        {
            if (site.IsStore && contents.IsThroughPointer(site.Operation) && contents.AccessOf(site.Operation) is [var (start, end), ..])
            {
                Console.Error.WriteLine($"[frame-model-write] {Where(site.Operation)} [{facts.Describe(site.Address)}]:{site.Size} 经指针=帧{start:+#;-#;+0}");
            }
        }

        foreach (var operation in facts.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            if (operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall or MachineOpcode.Store && contents.Explain(operation) is { } explained)
            {
                Console.Error.WriteLine($"[frame-model-effect] {operation.Opcode}@{Where(operation)}{(contents.IsRetainedBefore(operation) ? " 已流出" : string.Empty)} {explained}");
            }
        }
    }

    /// <summary>
    /// 这条残留对应的访存点按来源是什么：<c>类别 \t 地址的来历</c>。残留结点的证据里带着原指令的地址；
    /// 一条残留可以盖住几条指令（折过的表达式），逐个列出。找不到访存点时为空。
    /// </summary>
    public static string? Describe(MethodKey method, EvidenceSet evidence, bool store, Semantics.IInstanceFieldLookup? lookup = null)
    {
        if (!Enabled || !s_methods.TryGetValue(method, out var entry))
        {
            return null;
        }

        var sites = Addresses(evidence)
            .SelectMany(address => entry.ByAddress[address])
            .Where(site => site.IsStore == store)
            .Distinct()
            .ToList();
        if (sites.Count == 0)
        {
            return null;
        }

        var types = lookup is null ? null : new OriginTypes(entry.Facts, entry.Model, lookup, entry.Resolvers.Calls, entry.Resolvers.MetadataUsages, lookup as Semantics.IRuntimeStructureFacts);
        return string.Join(" ; ", sites.Select(site =>
        {
            var address = entry.Facts.Classify(site.Address);
            var kind = address.Kind is AddressKind.Rooted or AddressKind.Indexed ? $"{address.Kind}:{address.Base.Kind}" : address.Kind.ToString();
            // 第三栏：按「根的定性 + 布局」这处访存落在哪个字段，或者第一处缺的事实。
            var verdict = types is null ? "untyped" : types.Resolve(site).ToString();
            return $"{kind}\t{verdict}\t{entry.Facts.Describe(site.Address)}";
        }));
    }

    private static IEnumerable<ulong> Addresses(EvidenceSet evidence) =>
        evidence.Items
            .Where(item => item.SourceKind == EvidenceSourceKind.Instruction && item.AddressStart is not null)
            .Select(item => item.AddressStart!.Value)
            .Distinct();
}
