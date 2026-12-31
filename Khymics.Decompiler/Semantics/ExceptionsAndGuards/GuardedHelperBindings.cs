using System.Text;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>A call-site proof must never leak into the unconditional address table.</summary>
internal sealed class GuardedHelperBindings
{
    private readonly IBinaryImage _image;
    private readonly string _coreLib;
    private readonly Dictionary<ulong, (ulong Start, ulong End)> _candidates = [];
    private readonly Dictionary<ulong, ulong> _corlib = [];
    private readonly Dictionary<ulong, ulong> _factory = [];

    private GuardedHelperBindings(IBinaryImage image, string coreLib) =>
        (_image, _coreLib) = (image, coreLib);

    internal static GuardedHelperBindings? Create(IBinaryImage image, IEnumerable<BinarySymbol> exports,
        IReadOnlyDictionary<ulong, ulong> ends, IEnumerable<ulong> sites, Func<ulong, bool> isBindable, string coreLib)
    {
        if (image.Architecture != BinaryArchitecture.AArch64 || !image.IsLittleEndian) return null;
        var bindings = new GuardedHelperBindings(image, coreLib);
        foreach (var symbol in exports)
        {
            var table = symbol.NormalizedName switch
            {
                "il2cpp_get_corlib" => bindings._corlib,
                "il2cpp_exception_from_name_msg" => bindings._factory,
                _ => null
            };
            if (table is null || symbol.IsImported || symbol.VirtualAddress == 0) continue;
            foreach (var address in AliasChain(symbol.VirtualAddress))
                table[address] = symbol.VirtualAddress;
        }
        if (bindings._corlib.Count == 0 || bindings._factory.Count == 0
            || bindings._corlib.Keys.Any(bindings._factory.ContainsKey))
            return null;

        // Index only unresolved native callees whose first call can obtain the core image.
        // No per-method state or full function-boundary table is retained.
        foreach (var site in sites)
        {
            if (!isBindable(site)) continue;
            var start = AliasChain(site).TakeWhile(isBindable).LastOrDefault();
            if (start == 0 || !ends.TryGetValue(start, out var end) || end <= start || (end - start) % 4 != 0)
                continue;
            var prefix = HelperBodyTrace.Read(image, start, end);
            if (prefix.Calls.Length > 0 && bindings._corlib.ContainsKey(prefix.Calls[0].Target))
                bindings._candidates[site] = (start, end);
        }
        return bindings._candidates.Count > 0 ? bindings : null;

        IEnumerable<ulong> AliasChain(ulong address)
        {
            for (var hop = 0; hop < 8 && image.IsExecutableVirtualAddress(address); hop++)
            {
                yield return address;
                if (!image.TryReadUInt32(address, out var word)
                    || !HelperBodyTrace.TryBranch(word, address, out var next, out var link) || link)
                    yield break;
                address = next;
            }
        }
    }

    internal bool IsCandidate(ulong address) => _candidates.ContainsKey(address);

    internal HelperAddressBinding? Resolve(ulong address, Func<int, ulong?> argument)
    {
        if (!_candidates.TryGetValue(address, out var body)) return null;
        var trace = HelperBodyTrace.ReadForCall(_image, body.Start, body.End, argument);
        if (trace.Opaque || trace.Calls is not [var imageCall, var create]
            || !_corlib.TryGetValue(imageCall.Target, out var getCorlib)
            || !_factory.TryGetValue(create.Target, out var fromName)
            || create.Arguments[0] is not HelperBodyTrace.Source.Result(0)
            || !create.IsTail && (!trace.Returns || trace.ResultSource is not HelperBodyTrace.Source.Result(1))
            || Text(create.Arguments[1]) is not { Length: > 0 } ns
            || Text(create.Arguments[2]) is not { Length: > 0 } name
            || Text(create.Arguments[3]) is not { } message)
            return null;

        var key = new TypeKey(_coreLib, ns, name);
        var identity = new HelperIdentity(RuntimeOperation.ExceptionNew, "il2cpp_exception_from_name_msg",
            HelperOperationMap.DefaultEffects(RuntimeOperation.ExceptionNew), ArgumentCount: 0,
            ManagedType: key, Message: string.IsNullOrEmpty(message) ? null : message);
        return new HelperAddressBinding(address, identity, EvidenceConfidence.Fact, new EvidenceSet(
        [
            new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, "helper.guarded-return",
                $"0x{address:X} returns {key.FullName} from il2cpp_exception_from_name_msg (0x{fromName:X})"
                + $" with il2cpp_get_corlib (0x{getCorlib:X}) and proven call-site inputs",
                AddressStart: body.Start, AddressEnd: body.End)
        ]));
    }

    private string? Text(HelperBodyTrace.Source source)
    {
        if (source is not HelperBodyTrace.Source.Address(var address) || address == 0
            || !_image.IsReadOnlyVirtualAddress(address)
            || !_image.TryReadCString(address, out var text) || text is null)
            return null;
        var bytes = Encoding.UTF8.GetBytes(text);
        return address <= ulong.MaxValue - (ulong)bytes.Length
            && _image.IsReadOnlyVirtualAddress(address + (ulong)bytes.Length)
            && _image.TryReadBytes(address, bytes.Length + 1, out var raw)
            && raw.Length == bytes.Length + 1 && raw.Span[^1] == 0 && raw.Span[..^1].SequenceEqual(bytes)
            ? text : null;
    }
}
