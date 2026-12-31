using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>Facts for one immutable IR revision. A word is available only at a proven use point.</summary>
internal sealed partial class FrameSlotFacts
{
    internal readonly record struct Word(long Offset, int Block, int Index, SemanticExpression Value, bool Single);
    private readonly int _bytes;
    private readonly SemanticCfg _cfg;
    private readonly SemanticDominators _dominators;
    private readonly Dictionary<int, AddressForm> _expanded = [];
    private readonly Dictionary<int, HashSet<int>> _earlyExits = [];
    private readonly HashSet<int> _reachable;
    private readonly HashSet<long> _storedPointers = [];
    private readonly List<FrameByteInterval> _pointerSlots = [];
    private readonly Dictionary<int, int> _singleDefinitions = [];
    private readonly Dictionary<int, bool> _cyclic = [];
    private readonly Dictionary<(int Read, int Definition), bool> _backEdges = [];
    private readonly Dictionary<long, Word> _words = [];
    private readonly HashSet<int> _uncertain = [];
    private readonly HashSet<int> _blockedDefinitions = [];
    private readonly Dictionary<int, List<SemanticExpression>> _alternatives = [];
    private readonly Dictionary<int, DynamicRegion?> _regions = [];
    private readonly long? _sizeOffset;
    private readonly int _alignment;
    private readonly record struct DynamicRegion(SemanticExpression Token, long Top, bool Address);
    private readonly HashSet<int> _mutableParameters = [];
    private long _dynamicTop = long.MinValue;
    private readonly List<FrameByteInterval> _writes = [];
    private bool _complete;
    internal bool IsComplete => _complete;
    internal long DynamicTop => _dynamicTop;
    public bool Unwritten(long offset) => _complete && offset >= _dynamicTop && offset <= long.MaxValue - _bytes
        && !_writes.Any(w => w.Overlaps(offset, offset + _bytes));
    public bool StableParameter(int index) => _complete && !_mutableParameters.Contains(index);
    public bool MutableParameter(int index) => _mutableParameters.Contains(index);
    public bool TryWord(long offset, int block, int index, out Word word)
        => _words.TryGetValue(offset, out word) && Available(word, block, index);

    public IReadOnlyDictionary<int, SemanticExpression> Definitions { get; }
    internal SemanticCfg Cfg => _cfg;
    internal bool Dominates(int dominator, int block) => _dominators.Dominates(dominator, block);
    public IEnumerable<Word> Words => _words.Values;
    public bool Reachable(int id) => _reachable.Contains(id);
    public bool AddressSaved(long offset) => _storedPointers.Any(p => p >= offset && p < offset + _bytes);
    public AddressForm Form(SemanticExpression value) => AddressForm.Of(value, Definitions, _expanded, _bytes);

    internal FrameSlotFacts(SemanticMethod method, int bytes, long? sizeOffset = null)
    {
        _bytes = bytes;
        _sizeOffset = sizeOffset;
        _alignment = TargetAbiSpec.From(method.Abi).StackAlignmentBytes;
        _cfg = SemanticCfg.Build(method);
        _dominators = SemanticDominators.Compute(method);
        _reachable = _cfg.ReachableFrom(method.EntryBlockId);
        Definitions = CollectDefinitions(method);
        if (_cfg.HasUnresolvedIndirectBranch || bytes is not (4 or 8)) return;

        // A pointer can reach a consumer in a block listed before its producer.
        // Index the storage, separately from the pointed-to bytes, before asking alias questions.
        var stores = new List<SemanticStatement.StoreIntrinsic>();
        foreach (var block in method.Blocks.Where(b => Reachable(b.Id)))
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                _singleDefinitions[target.Id] = _singleDefinitions.ContainsKey(target.Id) ? -1 : block.Id;
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter argument })
                _mutableParameters.Add(argument.Index);
            foreach (var node in SemanticExpressionWalk.Evaluated(statement))
                RecordParameterWrites(node);
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
                stores.Add(store);
        }

        // Stable() needs the complete definition index, even for a spill in the entry block.
        foreach (var store in stores)
        {
            var count = ValueCount(store);
            if (count < 1 || count >= store.Arguments.Length) return;
            for (var lane = 0; lane < count; ++lane)
            {
                var value = store.Arguments[lane];
                var pointer = Form(value);
                if (!pointer.IsFrame && Region(value) is null) continue;
                if (!TryInterval(store.Arguments, count, count * bytes, out var storage)) return;
                var start = storage.Start + lane * bytes;
                _pointerSlots.Add(new(start, start + bytes));
                if (pointer.IsFrame) _storedPointers.Add(pointer.Constant);
            }
        }

        var writes = _writes;
        var candidates = new List<Word>();
        foreach (var block in method.Blocks)
        {
            if (!Reachable(block.Id)) continue;
            for (var index = 0; index < block.Statements.Length; ++index)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.StoreIntrinsic store
                    && !RecordStore(store, block.Id, index, writes, candidates)) return;
                if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } assign
                    && (MayReferToFrame(assign.Target) || MayReferToFrame(assign.Value))) return;
                foreach (var node in SemanticExpressionWalk.Evaluated(statement))
                {
                    RecordParameterWrites(node);
                    if (node is SemanticExpression.Lambda lambda
                        && SemanticExpressionWalk.Children(lambda).Any(MayReferToFrame)) return;
                    // Boxing copies its source. The address is read, never retained by the result.
                    if (IsBoxCopy(node)) continue;
                    // A resolved call writes its return buffer starting at the supplied
                    // address. Unknown capacity blocks every higher byte, never a lower spill.
                    if (TryFixedReturnWrite(node, out var write))
                    {
                        writes.Add(write);
                        continue;
                    }
                    if (TryIsolateCall(node, out var bound))
                    {
                        _dynamicTop = Math.Max(_dynamicTop, bound);
                        continue;
                    }
                    if (sizeOffset is > 0 && TryRawBlockTransfer(node, out var destination, out _, out var length, out _))
                    {
                        if (!MayReferToFrame(destination)) continue;
                        if (Fgs.FgsProtocolLifter.SizeToken(length, Definitions, sizeOffset.Value) is not { } token
                            || Region(destination) is not { Address: true } region
                            || !SameToken(token, region.Token)) return;
                        _dynamicTop = Math.Max(_dynamicTop, region.Top);
                        continue;
                    }
                    if (sizeOffset is > 0 && node is SemanticExpression.RuntimeIntrinsic ubCall
                        && RuntimeOperandFacts.TryBufferedUnbox(ubCall, out var ubObj, out var ubType, out var ubStorage, Definitions)
                        && !MayReferToFrame(ubObj) && !MayReferToFrame(ubType))
                    {
                        if (!MayReferToFrame(ubStorage)) continue;
                        if (Fgs.FgsProtocolLifter.TryTypeToken(ubType, Definitions) is not { } ubToken
                            || Region(ubStorage) is not { Address: true } ubRegion
                            || !SameToken(ubToken, ubRegion.Token)) return;
                        _dynamicTop = Math.Max(_dynamicTop, ubRegion.Top);
                        continue;
                    }
                    if ((EvaluationEffects.WritesMemory(node) || node is SemanticExpression.Call or SemanticExpression.NewObject)
                        && SemanticExpressionWalk.Children(node).Any(MayReferToFrame)) return;
                }
            }
        }

        _complete = true;
        // Count all overlapping writes, not just stores starting at the same byte.
        var starts = writes.Select(w => w.Start).Order().ToArray();
        var ends = writes.Select(w => w.End).Order().ToArray();
        foreach (var word in candidates)
            if (word.Offset >= _dynamicTop && LowerBound(starts, word.Offset + bytes) - LowerBound(ends, word.Offset + 1) == 1)
                _words[word.Offset] = word;
    }

    internal static bool TryRawBlockTransfer(
        SemanticExpression node,
        out SemanticExpression destination,
        out SemanticExpression sourceOrFill,
        out SemanticExpression length,
        out bool isCopy)
    {
        destination = sourceOrFill = length = default!;
        isCopy = false;
        if (node is SemanticExpression.RuntimeIntrinsic
            {
                Name: ("call.memcpy" or "call.memmove" or "call.memset") and var intrName,
                Arguments: [var d, var s, var l],
                Operation: null,
                StructureReturn: null,
                FloatRegisters.IsDefaultOrEmpty: true,
                IsSlotAddress: false,
                Access: null,
                CallsResolvedMethod: false
            })
        {
            destination = UnwrapPointerCast(d);
            isCopy = intrName is not "call.memset";
            sourceOrFill = isCopy ? UnwrapPointerCast(s) : s;
            length = l;
            return true;
        }

        if (node is SemanticExpression.Call
            {
                Receiver: null,
                StructureReturn: null,
                Method:
                {
                    DeclaringType: { Namespace: "System.Runtime.CompilerServices", Name: "Unsafe" },
                    Name: ("CopyBlock" or "CopyBlockUnaligned" or "InitBlock" or "InitBlockUnaligned") and var unsafeName
                },
                Arguments: [var ud, var us, var ul]
            } unsafeCall
            && !StackArgumentBinding.HasPendingStackArguments(unsafeCall))
        {
            destination = UnwrapPointerCast(ud);
            isCopy = unsafeName is "CopyBlock" or "CopyBlockUnaligned";
            sourceOrFill = isCopy ? UnwrapPointerCast(us) : us;
            length = ul;
            return true;
        }

        return false;
    }

    internal static SemanticExpression UnwrapPointerCast(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary
            {
                Operator: "cast" or "copy" or "int_convert" or "uint_convert" or "conv.u" or "conv.i" or "conv.u8" or "conv.i8",
                Type: TypeConstraint.NativePointer
                    or TypeConstraint.ManagedByRef
                    or TypeConstraint.Unknown
                    or TypeConstraint.Integer { Width: 64 }
                    or TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } },
                Operand: var inner
            })
        {
            expression = inner;
        }

        return expression;
    }

    internal long? DynamicRegionTop(SemanticExpression value) => Region(value)?.Top;

    internal long? DynamicAddressRegionTop(SemanticExpression value) =>
        Region(value) is { Address: true, Top: var top } ? top : null;

    // Meet the allocation provenance of every reaching copy, including phi inputs.
    // A single word dereference can supply a managed argument on the reference-type FGS path,
    // while address consumers require Address == true across every reaching path.
    private DynamicRegion? Region(SemanticExpression value)
    {
        value = UnwrapPointerCast(value);
        if (_sizeOffset is not > 0 || value is not SemanticExpression.Local root) return null;
        if (_regions.TryGetValue(root.Id, out var known)) return known;
        var pending = new Stack<(SemanticExpression Expr, bool Dereferenced)>();
        var seen = new HashSet<(int Id, bool Dereferenced)>();
        pending.Push((root, false));
        DynamicRegion? result = null;
        while (pending.TryPop(out var item))
        {
            var current = UnwrapPointerCast(item.Expr);
            var dereferenced = item.Dereferenced;
            if (current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var source] } read
                && Fgs.FgsProtocolLifter.IsPlain(read) && !FrameByteIntervals.IsVolatileOrAcquireLoad(read)
                && (read.AccessWidth == _bytes && FitsWord(read) || read.AccessWidth == 0 && FitsWord(read)))
            {
                if (dereferenced) return _regions[root.Id] = null;
                current = UnwrapPointerCast(source);
                dereferenced = true;
            }
            if (current is not SemanticExpression.Local local) return _regions[root.Id] = null;
            if (!TryDynamicSlot(this, local, _sizeOffset.Value, _alignment, out var token, out var top))
            {
                if (_blockedDefinitions.Contains(local.Id) || !_alternatives.TryGetValue(local.Id, out var values))
                    return _regions[root.Id] = null;
                if (seen.Add((local.Id, dereferenced)))
                    foreach (var alternative in values) pending.Push((alternative, dereferenced));
                continue;
            }
            var address = !dereferenced;
            if (result is { } previous)
            {
                if (!SameToken(token, previous.Token)) return _regions[root.Id] = null;
                top = Math.Max(top, previous.Top);
                address &= previous.Address;
            }
            result = new(token, top, address);
        }
        return _regions[root.Id] = result;
    }

    internal bool TryFixedReturnWrite(SemanticExpression node, out FrameByteInterval write)
    {
        write = default;
        if (node is not SemanticExpression.Call { Method: not null, StructureReturn: { } buffer } call
            || StackArgumentBinding.HasPendingStackArguments(call)
            || call.Receiver is { } receiver && MayReferToFrame(receiver)
            || call.HiddenMethodInfo is { } info && MayReferToFrame(info)
            || call.Arguments.Any(MayReferToFrame)
            || !PureAddress(buffer) || Form(buffer) is not { IsFrame: true, Constant: < 0 and var start }) return false;
        // A reference-shaped type can stand for a runtime-sized generic value.
        // Only bound the end for scalar results whose representation is explicit.
        var width = call.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
            ? FrameByteIntervals.ConservativeTypeBytes(call.Type, pointerSize: _bytes) : null;
        write = new(start, width is > 0 ? start + width.Value : long.MaxValue);
        return true;
    }

    // The bound belongs to the call site. A failed proof cannot change other queries.
    internal bool TryIsolateCall(SemanticExpression node, out long top,
        IReadOnlyDictionary<SemanticExpression, TypeKey>? provenReads = null)
    {
        top = long.MinValue;
        if (_sizeOffset is not > 0) return false;
        if (node is SemanticExpression.NewObject created)
            return IsolatedArguments(created.Arguments, created.ParameterTypes, provenReads, ref top);
        if (node is not SemanticExpression.Call { Method: not null } call
            || call.HiddenMethodInfo is { } info && MayReferToFrame(info)
            || StackArgumentBinding.HasPendingStackArguments(call)) return false;
        if (call.Receiver is { } receiver && MayReferToFrame(receiver))
        {
            var expectedRecvKey = ManagedArrayType.KeyOf(receiver.Type) ?? call.Method.Value.DeclaringType;
            if (Region(receiver) is not { Address: true } recvRegion
                || ManagedArrayType.KeyOf(recvRegion.Token.Type) is not { } recvKey
                || !CompatibleRegionType(recvKey, expectedRecvKey))
                return false;
            top = Math.Max(top, recvRegion.Top);
        }
        if (call.StructureReturn is { } output && MayReferToFrame(output))
        {
            if (Region(output) is not { Address: true } buffer
                || ManagedArrayType.KeyOf(buffer.Token.Type) is not { } key
                || ManagedArrayType.KeyOf(call.Type) is not { } expectedOutKey
                || !CompatibleRegionType(key, expectedOutKey))
                return false;
            top = Math.Max(top, buffer.Top);
        }
        return IsolatedArguments(call.Arguments, call.ParameterTypes, provenReads, ref top);
    }

    private bool IsolatedArguments(ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> types,
        IReadOnlyDictionary<SemanticExpression, TypeKey>? provenReads, ref long top)
    {
        for (int i = 0; i < arguments.Length; i++)
        {
            var argument = arguments[i];
            if (!MayReferToFrame(argument)) continue;
            if (types.IsDefaultOrEmpty || i >= types.Length || types[i] is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer
                || ManagedArrayType.KeyOf(types[i]) is not { } type) return false;
            if (provenReads is not null && TryProjectedRead(argument, provenReads, out var actual) && CompatibleRegionType(actual, type)) continue;
            if (Region(argument) is not { } region
                || ManagedArrayType.KeyOf(region.Token.Type) is not { } regionKey
                || !CompatibleRegionType(regionKey, type)) return false;
            top = Math.Max(top, region.Top);
        }
        return true;
    }

    private static bool CompatibleRegionType(TypeKey regionKey, TypeKey expectedKey)
    {
        regionKey = PrintedGenericTypeKeys.Normalize(regionKey);
        expectedKey = PrintedGenericTypeKeys.Normalize(expectedKey);
        if (regionKey == expectedKey) return true;
        if (SharedStorageFacts.Marker(expectedKey))
            return SharedStorageFacts.Marker(regionKey) || FactDbSemanticAdapters.IsBareTypeParameter(regionKey);
        if (SharedStorageFacts.Marker(regionKey))
            return FactDbSemanticAdapters.IsBareTypeParameter(expectedKey);
        if (regionKey.IsConstructed && expectedKey.IsConstructed)
        {
            if (regionKey.Arguments.Length != expectedKey.Arguments.Length
                || !TypeKey.SameDefinition(regionKey, expectedKey)
                || !TypeKey.SameAssemblyOrCoreLib(regionKey.Assembly, expectedKey.Assembly))
                return false;
            for (var i = 0; i < regionKey.Arguments.Length; i++)
                if (!CompatibleRegionType(regionKey.Arguments[i], expectedKey.Arguments[i])) return false;
            return true;
        }
        if (regionKey.IsConstructed != expectedKey.IsConstructed)
            return SharedStorageFacts.OpenDefinitionOf(regionKey, expectedKey)
                || SharedStorageFacts.OpenDefinitionOf(expectedKey, regionKey);
        return regionKey.Namespace == expectedKey.Namespace
            && regionKey.Name == expectedKey.Name
            && TypeKey.SameAssemblyOrCoreLib(regionKey.Assembly, expectedKey.Assembly);
    }

    private void RecordParameterWrites(SemanticExpression node)
    {
        if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Parameter address })
            _mutableParameters.Add(address.Index);
        if (node is SemanticExpression.Unary { Operand: SemanticExpression.Parameter operand } && EvaluationEffects.WritesMemory(node))
            _mutableParameters.Add(operand.Index);
        var (arguments, types) = node switch
        {
            SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
            SemanticExpression.NewObject created => (created.Arguments, created.ParameterTypes),
            _ => default
        };
        if (types.IsDefaultOrEmpty) return;
        for (int index = 0; index < Math.Min(arguments.Length, types.Length); ++index)
            if (types[index] is TypeConstraint.ManagedByRef && arguments[index] is SemanticExpression.Parameter p)
                _mutableParameters.Add(p.Index);
    }

    // Called on the revision after substitution. Any remaining address consumer may observe
    // a wider region than its starting byte. Keep the store unless every use is understood.
    public bool Unobserved(SemanticMethod method, Word word)
    {
        if (!_complete || !word.Single || AddressSaved(word.Offset)) return false;
        var storage = new FrameByteInterval(word.Offset, word.Offset + _bytes);
        foreach (var block in method.Blocks.Where(b => Reachable(b.Id)))
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store)
            {
                if (store.Arguments.Take(ValueCount(store)).Any(MayReferToFrame)) return false;
            }
            else if (SemanticExpressionWalk.Roots(statement).Any(MayReferToFrame)) return false;
            foreach (var node in SemanticExpressionWalk.Evaluated(statement))
            {
                if (FrameByteIntervals.CallMayUseOutgoingStackArea(node)) return false;
                if (node is not SemanticExpression.RuntimeIntrinsic load
                    || !load.Name.StartsWith("load.", StringComparison.Ordinal)) continue;
                if (TryInterval(load.Arguments, 0, FrameByteIntervals.ConservativeLoadWidth(load, pointerSize: _bytes), out var read))
                {
                    if (read.Overlaps(storage)) return false;
                }
                else if (load.Arguments.Any(MayReferToFrame)) return false;
            }
        }
        return true;
    }

    private static int LowerBound(long[] sorted, long key)
    {
        var lo = 0;
        var hi = sorted.Length;
        while (lo < hi)
        {
            var mid = lo + (hi - lo) / 2;
            if (sorted[mid] < key) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }

    internal bool TryNestedStorage(SemanticExpression address, out long capacity, out long top)
    {
        capacity = top = 0;
        if (address is not SemanticExpression.Local local || !Stable(local)
            || SemanticDefinitions.Deref(local, Definitions) is not SemanticExpression.Binary { Operator: "-" or "sub" } sub
            || !SemanticConstants.TryInt64(sub.Right, out var bytes) || bytes <= 0 || bytes > int.MaxValue
            || bytes % _alignment != 0 || Region(sub.Left) is not { Address: true } parent) return false;
        capacity = bytes;
        top = parent.Top;
        return true;
    }

    internal bool TryNestedStore(SemanticStatement.StoreIntrinsic store, out long top)
    {
        top = long.MinValue;
        var count = ValueCount(store);
        var args = store.Arguments;
        if (count < 1 || count >= args.Length || args.Take(count).Any(MayReferToFrame)
            || !TryNestedStorage(args[count], out var capacity, out var bound)
            || !TryOffset(args, count, 0, out var offset) || offset < 0) return false;
        var width = FrameByteIntervals.ConservativeStoreWidth(store, pointerSize: _bytes);
        if (width <= 0 || offset > capacity - width) return false;
        top = bound;
        return true;
    }

    private bool RecordStore(SemanticStatement.StoreIntrinsic store, int block, int index,
        List<FrameByteInterval> writes, List<Word> candidates)
    {
        var args = store.Arguments;
        if (store.Name is not ("store.unknown" or "store.compound"))
            return !args.Any(MayReferToFrame);
        var count = ValueCount(store);
        if (count < 1 || count >= args.Length) return false;
        var basis = Form(args[count]);
        if (!basis.IsFrame)
        {
            if (!TryNestedStore(store, out var top)) return !args.Any(MayReferToFrame);
            _dynamicTop = Math.Max(_dynamicTop, top);
            return true;
        }
        if (!PureAddress(args[count]) || !TryOffset(args, count, basis.Constant, out var offset)) return false;
        var width = FrameByteIntervals.ConservativeStoreWidth(store, pointerSize: _bytes);
        if (width <= 0 || offset > long.MaxValue - width) return false;
        writes.Add(new(offset, offset + width));
        var complete = width == count * _bytes && store.ZeroFrom == 0
            && (store.AccessWidth > 0 || args.Take(count).All(IsWord));
        for (var lane = 0; lane < count; lane++)
        {
            var value = args[lane];
            if (Form(value).IsFrame)
            {
                if (!complete || !PureAddress(value)) return false;
            }
            else if (MayReferToFrame(value))
            {
                // The spill holds a dynamic address or its reference representation.
                // Never substitute it as a fixed word or assume that a reload is harmless.
                if (!complete || value is not SemanticExpression.Local || Region(value) is not { } region) return false;
                _dynamicTop = Math.Max(_dynamicTop, region.Top);
                continue;
            }
            if (complete) candidates.Add(new(offset + lane * _bytes, block, index, value, count == 1));
        }
        return true;
    }

    private static int ValueCount(SemanticStatement.StoreIntrinsic store) =>
        store.KnownAddressStart ?? (store.Name == "store.unknown" ? 1 : FrameByteIntervals.ValueOperandCount(store));

    private static bool PureAddress(SemanticExpression value) =>
        !SemanticExpressionWalk.Evaluated(value).Any(n => EvaluationEffects.IsObservable(n)
            || n is SemanticExpression.Call or SemanticExpression.Field or SemanticExpression.ArrayElement
                or SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" });

    public bool TryInterval(ImmutableArray<SemanticExpression> args, int start, int width, out FrameByteInterval range)
    {
        range = default;
        if (width <= 0 || start >= args.Length || !PureAddress(args[start])
            || Form(args[start]) is not { IsFrame: true } basis
            || !TryOffset(args, start, basis.Constant, out var offset)
            || offset > long.MaxValue - width) return false;
        range = new(offset, offset + width);
        return true;
    }

    public bool DefinedOnce(int id)
        => _singleDefinitions.TryGetValue(id, out var block) && block >= 0 && Definitions.ContainsKey(id);

    // A single instruction in a loop can still supply a different value on every visit.
    public bool Stable(SemanticExpression value)
    {
        if (value is SemanticExpression.Constant || value is SemanticExpression.RuntimeIntrinsic
            { Name: "runtime.methodinfo", Arguments.IsEmpty: true } info && IsPlain(info)) return true;
        if (value is not SemanticExpression.Local local || !DefinedOnce(local.Id)) return false;
        var block = _singleDefinitions[local.Id];
        if (!_cyclic.TryGetValue(block, out var cyclic))
            _cyclic[block] = cyclic = _cfg.ReachableFrom(block, includeSelf: false).Contains(block);
        return !cyclic;
    }

    internal bool CanForward(Word word) => FitsWord(word.Value)
        && (Stable(word.Value) || word.Value is SemanticExpression.Local local && DefinedOnce(local.Id));

    // Available proves the store dominates this read, including early exceptional exits.
    // With a unique definition dominating the store, every path from a new definition
    // to this read must refresh the store first. Keep loop-exit snapshots conservative.
    internal bool StableAtRead(Word word, int block)
    {
        if (Stable(word.Value)) return true;
        if (word.Value is not SemanticExpression.Local local || !DefinedOnce(local.Id)) return false;
        var definition = _singleDefinitions[local.Id];
        if (!_dominators.Dominates(definition, word.Block)) return false;
        if (!_backEdges.TryGetValue((block, definition), out var reaches))
            _backEdges[(block, definition)] = reaches = _cfg.ReachableFrom(block).Contains(definition);
        return reaches;
    }

    private static bool IsPlain(SemanticExpression.RuntimeIntrinsic node) =>
        !node.MarksReference && Fgs.FgsProtocolLifter.IsPlain(node);

    private bool FitsWord(SemanticExpression node) => node.Type is TypeConstraint.Unknown || IsWord(node);

    private bool IsWord(SemanticExpression value) =>
        value.Type is not TypeConstraint.Float && FrameByteIntervals.ConservativeValueBytes(value, pointerSize: _bytes) == _bytes;

    private static bool TryOffset(ImmutableArray<SemanticExpression> args, int start, long basis, out long offset)
    {
        offset = basis;
        if (args.Length == start + 1) return true;
        if (args.Length != start + 2 || !SemanticConstants.TryInt64(args[start + 1], out var delta)) return false;
        offset = unchecked(basis + delta);
        return delta >= 0 ? offset >= basis : offset <= basis;
    }

    public bool IsWordRead(SemanticExpression.RuntimeIntrinsic load) =>
        load is { Name: "load.unknown", Arguments.Length: 1 or 2 } && IsPlain(load)
        && (load.AccessWidth == _bytes && FitsWord(load) || load.AccessWidth == 0 && IsWord(load))
        && !FrameByteIntervals.IsVolatileOrAcquireLoad(load);

    public bool TryRead(SemanticExpression.RuntimeIntrinsic load, int block, int index, out Word word)
    {
        word = default;
        if (!IsWordRead(load)) return false;
        var address = load.Arguments[0];
        var form = Form(address);
        var basis = form.Constant;
        if (form.IsFrame && !PureAddress(address)) return false;
        if (!form.IsFrame)
        {
            // The nested load is evaluated here. Never move a local's earlier read to the outer use.
            if (address is not SemanticExpression.RuntimeIntrinsic inner || !IsWordRead(inner)
                || !PureAddress(inner.Arguments[0]) || Form(inner.Arguments[0]) is not { IsFrame: true } innerBase
                || !TryOffset(inner.Arguments, 0, innerBase.Constant, out var slot)
                || !_words.TryGetValue(slot, out var saved) || !Available(saved, block, index)
                || Form(saved.Value) is not { IsFrame: true } pointer) return false;
            basis = pointer.Constant;
        }
        return TryOffset(load.Arguments, 0, basis, out var start)
            && _words.TryGetValue(start, out word) && Available(word, block, index);
    }

    public bool Available(Word word, int block, int index)
        => Available(word.Block, word.Index, block, index);

    public bool Available(int sourceBlock, int sourceIndex, int block, int index)
    {
        if (block == sourceBlock) return sourceIndex < index;
        if (!_dominators.Dominates(sourceBlock, block)) return false;
        var source = _cfg.Blocks[sourceBlock];
        if (source.ExceptionSuccessors.IsDefaultOrEmpty) return true;
        if (!_earlyExits.TryGetValue(source.Id, out var exits))
        {
            exits = _earlyExits[source.Id] = ReachableWithoutPassingSource(source.ExceptionSuccessors, source.Id);
        }
        if (!exits.Contains(block)) return true;
        // A handler can observe a prefix of this block, including argument evaluation at the store.
        for (var i = 0; i <= sourceIndex; i++)
        {
            var statement = source.Statements[i];
            if (statement is SemanticStatement.Throw ||
                SemanticExpressionWalk.Evaluated(statement).Any(n =>
                    n is SemanticExpression.Call or SemanticExpression.Field or SemanticExpression.ArrayElement
                        or SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }
                    || EvaluationEffects.IsObservable(n))) return false;
        }
        return true;
    }

    /// <summary>
    /// 计算从异常处理器 <paramref name="roots"/> 出发、在不穿过支配源块 <paramref name="sourceBlockId"/> 正常出边的前提下可达的基本块集合。
    /// 若循环内的 <c>catch</c> 绕回循环头并重新进入 <paramref name="sourceBlockId"/>：一旦正常走出 <paramref name="sourceBlockId"/> 则其前缀语句已重新完整执行；
    /// 若中途再次抛异常则仍跳回 <paramref name="roots"/>，因此绝不能穿过 <paramref name="sourceBlockId"/> 的出边误伤其严格支配的后继块。
    /// </summary>
    private HashSet<int> ReachableWithoutPassingSource(ImmutableArray<int> roots, int sourceBlockId)
    {
        var visited = new HashSet<int>();
        var pending = new Stack<int>();
        foreach (var root in roots)
        {
            if (visited.Add(root))
            {
                pending.Push(root);
            }
        }

        while (pending.TryPop(out var current))
        {
            if (current == sourceBlockId || !_cfg.Blocks.TryGetValue(current, out var currentBlock))
            {
                continue;
            }

            foreach (var next in _cfg.SuccessorsOf(current))
            {
                if (visited.Add(next))
                {
                    pending.Push(next);
                }
            }

            if (!currentBlock.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var handler in currentBlock.ExceptionSuccessors)
                {
                    if (visited.Add(handler))
                    {
                        pending.Push(handler);
                    }
                }
            }
        }

        return visited;
    }

    private static bool IsBoxCopy(SemanticExpression value) => value is SemanticExpression.RuntimeIntrinsic
        { Operation: RuntimeOperation.Box } box && BoxingFacts.HasTwoOperands(box);

    // Follow ambiguous address producers as well. A load may itself recover a saved frame pointer.
    internal bool MayReferToFrame(SemanticExpression expression)
        => MayReferToFrame(expression, includeDynamicReloads: true);

    // A saved alloca pointer may alias its own allocation, but not the fixed
    // word holding it. The caller must prove the dynamic upper bound separately.
    internal bool MayReferToFixedFrame(SemanticExpression expression)
        => MayReferToFrame(expression, includeDynamicReloads: false);

    private bool MayReferToFrame(SemanticExpression expression, bool includeDynamicReloads)
    {
        var pending = new Stack<SemanticExpression>();
        pending.Push(expression);
        var seen = new HashSet<int>();
        while (pending.TryPop(out var value))
        {
            if (value is SemanticExpression.Local local)
            {
                if (!seen.Add(local.Id)) continue;
                if (_uncertain.Contains(local.Id)) return true;
                if (Definitions.TryGetValue(local.Id, out var def)) pending.Push(def);
                else if (_alternatives.TryGetValue(local.Id, out var alternatives))
                    foreach (var alternative in alternatives) pending.Push(alternative);
            }
            if (value is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.StackAlloc || IsBoxCopy(value))
                continue;
            if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load)
            {
                if (_pointerSlots.Count == 0 || !includeDynamicReloads && _storedPointers.Count == 0) continue;
                if (!TryInterval(load.Arguments, 0, FrameByteIntervals.ConservativeLoadWidth(load, pointerSize: _bytes), out var range))
                {
                    foreach (var argument in load.Arguments) pending.Push(argument);
                }
                else if (_pointerSlots.Any(s => s.Overlaps(range))) return true;
                continue;
            }
            var form = Form(value);
            if (form.Terms.ContainsKey(AddressForm.FrameAtom)) return true;
            foreach (var child in SemanticExpressionWalk.Children(value)) pending.Push(child);
        }
        return false;
    }

    private Dictionary<int, SemanticExpression> CollectDefinitions(SemanticMethod method)
    {
        var defs = SemanticDefinitions.Collect(method, _reachable);
        var blocked = SemanticDefinitions.ByRefArguments(method, _reachable);
        blocked.UnionWith(SemanticDefinitions.PartiallyWritten(method, _reachable));
        var values = _alternatives;
        foreach (var block in method.Blocks.Where(b => Reachable(b.Id)))
        foreach (var statement in block.Statements)
        {
            foreach (var lambda in SemanticExpressionWalk.Evaluated(statement).OfType<SemanticExpression.Lambda>())
                foreach (var capture in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    blocked.Add(capture.Id);
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign) continue;
            if (!values.TryGetValue(local.Id, out var list)) values[local.Id] = list = [];
            list.Add(assign.Value);
        }
        blocked.UnionWith(SemanticDefUse.ReadBeforeDefinition(method, values.Keys.ToHashSet()));
        foreach (var id in blocked) defs.Remove(id);

        // Revisit dependents, including copies through single-definition locals, as facts become known.
        var users = new Dictionary<int, HashSet<int>>();
        foreach (var (id, alternatives) in values)
        foreach (var local in alternatives.SelectMany(SemanticExpressionWalk.Evaluated).OfType<SemanticExpression.Local>())
        {
            if (!users.TryGetValue(local.Id, out var set)) users[local.Id] = set = [];
            set.Add(id);
        }
        var queue = new Queue<int>(values.Keys);
        var settled = new HashSet<int>();
        while (queue.TryDequeue(out var id))
        {
            if (settled.Contains(id) || blocked.Contains(id)) continue;
            var alternatives = values[id];
            if (alternatives.Count == 1 && !defs.ContainsKey(id)) continue;
            var first = AddressForm.Of(alternatives[0], defs, _bytes);
            if (!first.IsFrame || alternatives.Skip(1).Any(v => !AddressForm.Of(v, defs, _bytes).SameAs(first))) continue;
            defs[id] = alternatives[0];
            settled.Add(id);
            if (users.TryGetValue(id, out var dependents))
                foreach (var dependent in dependents) queue.Enqueue(dependent);
        }
        // For a normal merge, follow all alternatives in MayReferToFrame. Only a
        // partial/escaped definition can hide writes not represented by that list.
        _blockedDefinitions.UnionWith(blocked);
        foreach (var (id, alternatives) in values)
            if (blocked.Contains(id) && alternatives.Any(v => SemanticExpressionWalk.Evaluated(v)
                    .Any(e => AddressForm.Of(e, defs, _bytes).Terms.ContainsKey(AddressForm.FrameAtom))))
                _uncertain.Add(id);
        var uncertain = new Queue<int>(_uncertain);
        while (uncertain.TryDequeue(out var id))
            if (users.TryGetValue(id, out var dependents))
                foreach (var dependent in dependents)
                    if (_uncertain.Add(dependent)) uncertain.Enqueue(dependent);
        return defs;
    }

    internal static bool SameToken(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.RuntimeIntrinsic a && right is SemanticExpression.RuntimeIntrinsic b
        && BoxingFacts.TypeOf(a) is { } x && BoxingFacts.TypeOf(b) is { } y
        && SharedStorageFacts.Same(x, y, null)
        && (a.Type is TypeConstraint.ManagedValue) == (b.Type is TypeConstraint.ManagedValue)
        && (a.Type is TypeConstraint.ManagedReference) == (b.Type is TypeConstraint.ManagedReference);

    internal static bool IsDynamicStackAllocation(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression is SemanticExpression.Local ? SemanticDefinitions.Deref(expression, definitions) : expression;
        return current is SemanticExpression.Binary { Operator: "-" or "sub" } subtract
            && AlignedDynamicAmount(subtract.Right, definitions) is not null;
    }

    internal static bool TryDynamicSlot(
        FrameSlotFacts facts,
        SemanticExpression expression,
        long sizeOffset,
        int alignment,
        out SemanticExpression token,
        out long top)
    {
        token = null!;
        top = default;
        var definitions = facts.Definitions;
        var seen = new HashSet<int>();
        while (expression is SemanticExpression.Local part && facts.Stable(part) && seen.Add(part.Id)
            && SemanticDefinitions.Deref(part, definitions) is SemanticExpression.Binary { Operator: "-" or "sub" } sub)
        {
            if (SharedAmount(sub.Right, definitions, sizeOffset, alignment, requireCapacity: token is null) is var (sized, extra))
            {
                if (token is null && extra != 0) return false;
                token ??= sized;
            }
            else if (token is null || !SemanticConstants.TryInt64(sub.Right, out var gap)
                || gap <= 0 || gap > int.MaxValue || gap % alignment != 0) return false;
            expression = sub.Left;
            if (facts.Form(expression) is not { IsFrame: true } frame) continue;
            top = frame.Constant;
            return true;
        }
        return false;
    }

    internal static (SemanticExpression Token, long Extra)? SharedAmount(
        SemanticExpression amount,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long sizeOffset,
        int alignment,
        bool namingOnly = false,
        bool requireCapacity = true) =>
        AlignedDynamicAmount(amount, definitions, alignment, namingOnly: namingOnly, requireCapacity: requireCapacity) is var (size, extra)
            && !(requireCapacity && SemanticDefinitions.Deref(size, definitions) is SemanticExpression.Unary { Operator: "sign_extend" or "sext" })
            && Fgs.FgsProtocolLifter.SizeToken(size, definitions, sizeOffset) is { } token
                ? (token, extra) : null;

    internal static (SemanticExpression Size, long Extra)? AlignedDynamicAmount(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int stackAlignmentBytes = 16,
        HashSet<int>? inputs = null,
        bool namingOnly = false,
        bool requireCapacity = false)
    {
        while (expression is SemanticExpression.Local alias && definitions.TryGetValue(alias.Id, out var source))
        {
            if (inputs == null)
            {
                expression = SemanticDefinitions.Deref(expression, definitions);
                break;
            }
            if (!inputs.Add(alias.Id)) return null;
            expression = source;
        }
        if (expression is not SemanticExpression.Binary { Operator: "&" or "and" } mask
            || requireCapacity && mask.Type is TypeConstraint.Integer { Width: < 33 }
            || (SemanticConstants.TryInt64(mask.Right, out var bits) ? mask.Left
                : SemanticConstants.TryInt64(mask.Left, out bits) ? mask.Right : null) is not { } padded
            || !IsAlignmentMask(bits, stackAlignmentBytes, namingOnly)
            || !TryDynamicSum(padded, definitions, true, out var padding, out var terms, inputs, requireCapacity)
            || padding < stackAlignmentBytes - 1 || padding > uint.MaxValue)
            return null;
        return (terms[0], padding - (stackAlignmentBytes - 1));
    }

    private static bool IsAlignmentMask(long bits, int alignment, bool namingOnly)
    {
        if (alignment <= 0 || (alignment & (alignment - 1)) != 0) return false;
        var low = (ulong)(alignment - 1);
        var mask = unchecked((ulong)bits);
        if (namingOnly && mask != 0) low = Math.Max(low, (mask & unchecked(0UL - mask)) - 1);
        var full = mask | low;
        return (mask & low) == 0 && full > uint.MaxValue && (full & unchecked(full + 1)) == 0;
    }

    private readonly record struct DynamicSumFact(long Offset, SemanticExpression? First = null,
        SemanticExpression? Second = null, bool Leaf = false)
    {
        public int Count => Second != null ? 2 : First != null ? 1 : 0;
    }

    internal static bool TryDynamicSum(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool size,
        out long displacement,
        out List<SemanticExpression> terms,
        HashSet<int>? inputs = null,
        bool requireCapacity = false)
    {
        terms = [];
        displacement = 0;
        (SemanticExpression?, SemanticExpression?) Operands(SemanticExpression node)
        {
            switch (node)
            {
                case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var source):
                    inputs?.Add(local.Id);
                    return (source, null);
                case SemanticExpression.Binary { Operator: "+" or "add" } add:
                    return (add.Left, add.Right);
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] } pointer
                    when !size && Fgs.FgsProtocolLifter.IsPlain(pointer):
                    return (first, second);
                case SemanticExpression.Unary
                    {
                        Operator: "zero_extend" or "cast" or "truncate" or "uint_convert" or "int_convert" or "copy",
                        Operand: var operand
                    } widen
                    when size && widen.Type is TypeConstraint.Unknown or TypeConstraint.Integer { Width: >= 32 }:
                    return (operand, null);
                default:
                    return default;
            }
        }

        DynamicSumFact? Reduce(SemanticExpression node, DynamicSumFact? left, DynamicSumFact? right)
        {
            if (left is not { } a)
            {
                if (SemanticConstants.TryInt64(node, out var number)) return number < 0 ? null : new(number);
                return new(0, node, Leaf: true);
            }
            if (right is not { } b) return !size && a.Leaf ? a with { First = node } : a;
            if (requireCapacity && node.Type is TypeConstraint.Integer { Width: < 33 }) return null;
            if (a.Count + b.Count > (size ? 1 : 2) || b.Offset > long.MaxValue - a.Offset) return null;
            return new(a.Offset + b.Offset, a.First ?? b.First, a.First == null ? b.Second : a.Second ?? b.First);
        }

        if (!ExpressionDagSolver.TrySolve<DynamicSumFact>(expression, Operands, Reduce, out var result)) return false;
        displacement = result.Offset;
        if (result.First != null) terms.Add(result.First);
        if (result.Second != null) terms.Add(result.Second);
        return terms.Count > 0;
    }
}
