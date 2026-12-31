using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using E = Khymics.Decompiler.Ir.SemanticExpression;
using S = Khymics.Decompiler.Ir.SemanticStatement;

namespace Khymics.Decompiler.Semantics;

public static partial class StackByRefFolding
{
    // A complete value transfer is a definition at the copy site. The address
    // and layout must survive the same proof for every access to that slot.
    private static Dictionary<S, S.Assign>? PlanValueTransfers(
        SemanticMethod method, IReadOnlyDictionary<int, E> definitions, SlotTable slots,
        HashSet<S> writes, IInstanceFieldLookup lookup)
    {
        int? uniqueAllocLocalId = null;
        long uniqueAllocOffset = 0;
        var multipleAllocations = false;
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is S.Assign { Target: E.Local t, Value: var definition }
                && FramePointerAddressFolding.TryLostStackPointer(definition, out var allocOff))
            {
                if (uniqueAllocLocalId is not null)
                {
                    multipleAllocations = true;
                    break;
                }

                uniqueAllocLocalId = t.Id;
                uniqueAllocOffset = allocOff;
            }
        }

        if (multipleAllocations || uniqueAllocLocalId is not { } frameLocalId || uniqueAllocOffset >= 0 || uniqueAllocOffset == long.MinValue)
            return null;

        var candidates = new Dictionary<S, S.Assign>(ReferenceEqualityComparer.Instance);
        var intervals = new Dictionary<AddressKey, FrameByteInterval>();
        foreach (var statement in writes)
        {
            if (statement is not S.Expression { Value: E.RuntimeIntrinsic op }
                || !PlainCopy(op, out var size)
                || !TryStorage(op.Arguments[0], out var destination, out var local)
                || local is not E.Local { Type: TypeConstraint.ManagedValue { Type: var type } }
                || !TryStorage(op.Arguments[1], out var source, out var value) || source == destination
                || value.Type is not TypeConstraint.ManagedValue { Type: var actual } || type != actual
                || slots.SizeAt(destination) != size || slots.SizeAt(source) != size
                || lookup.IsValueType(type, method.Method.DeclaringType) != true
                || FrameByteIntervals.IsPointerOrByRefLikeType(local.Type, lookup)
                || !IsFrameSlot(destination, size)
                || source.Kind is AddressKind.Local or AddressKind.EntryStack && (!IsFrameSlot(source, size) || source.Kind != destination.Kind || source.Id != destination.Id)
                || source.Kind == AddressKind.Parameter && (op.Arguments[1] is not E.Parameter { Type: TypeConstraint.ManagedValue parameter }
                    || parameter.Type != type || !method.Parameters.Any(p => p.Index == source.Id
                        && p.Type is TypeConstraint.ManagedValue declared && declared.Type == type)))
                continue;
            intervals[destination] = new(destination.Offset, destination.Offset + size);
            if (source.Kind is AddressKind.Local or AddressKind.EntryStack)
                intervals[source] = new(source.Offset, source.Offset + size);
            candidates[statement] = new S.Assign(
                local,
                source.Kind == AddressKind.Parameter ? op.Arguments[1] : value,
                statement.Evidence);
        }
        if (candidates.Count == 0) return null;

        // Keep related transfers atomic. A raw read or write through another
        // name for the frame must not outlive promotion of an intermediate.
        foreach (var (key, interval) in intervals)
        foreach (var other in slots.Keys)
        {
            if (key == other || other.Kind != key.Kind || other.Id != key.Id || other.Offset >= interval.End) continue;
            if (slots.SizeAt(other) is not (> 0 and var width) || other.Offset > interval.Start - width)
                return null;
        }
        var frameId = frameLocalId;
        var allocated = false;
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is S.Assign { Target: E.Local t, Value: var definition }
                && FramePointerAddressFolding.IsLostStackAllocation(definition))
            {
                if (allocated || t.Id != frameId) return null;
                allocated = true;
                continue;
            }
            if (statement is S.Expression { Value: E.RuntimeIntrinsic copy } && PlainCopy(copy, out var size))
            {
                if (!SafeAccess(copy.Arguments[0], size, candidates.ContainsKey(statement))
                    || !SafeAccess(copy.Arguments[1], size, true)) return null;
                continue;
            }
            if (SemanticExpressionWalk.All(statement).Any(FrameByteIntervals.CallMayUseOutgoingStackArea))
                return null;
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                if (root is E.Call call && !FrameByteIntervals.CallMayRetainFramePointer(call, lookup))
                {
                    if (call.StructureReturn is { } buffer && !SafeTyped(buffer, call.Type)
                        || RetainsFrame(call.Receiver) || RetainsFrame(call.HiddenMethodInfo)) return null;
                    for (var i = 0; i < call.Arguments.Length; ++i)
                        if (!SafeTyped(call.Arguments[i], !call.ParameterTypes.IsDefault && i < call.ParameterTypes.Length
                            ? call.ParameterTypes[i] : null)) return null;
                }
                else if (RetainsFrame(root)) return null;
            }
        }
        return allocated ? candidates : null;

        bool IsFrameSlot(AddressKey key, long size) =>
            key.Kind switch
            {
                AddressKind.Local => key.Id == frameLocalId && key.Offset >= 0 && key.Offset <= -uniqueAllocOffset - size,
                AddressKind.EntryStack => key.Offset >= uniqueAllocOffset && key.Offset <= -size,
                _ => false
            };

        bool TryStorage(E operand, out AddressKey key, out E value)
        {
            value = default!;
            return TryCanonicalAddress(operand, definitions, null, out key) && slots.TryGetValue(key, out value!);
        }

        bool SafeTyped(E argument, TypeConstraint? expected)
        {
            if (expected is TypeConstraint.ManagedValue { Type: var type }
                && TryStorage(argument, out var key, out var slot)
                && slot.Type is TypeConstraint.ManagedValue { Type: var actual } && type == actual
                && slots.SizeAt(key) is > 0 and var bytes)
                return SafeAccess(argument, bytes, true);
            return !RetainsFrame(argument);
        }

        bool SafeAccess(E operand, long size, bool translated)
        {
            if (!TryCanonicalAddress(operand, definitions, null, out var address) || address.Offset > long.MaxValue - size)
                return !RetainsFrame(operand);
            foreach (var (key, interval) in intervals)
                if (address.Kind == key.Kind && address.Id == key.Id
                    && interval.Overlaps(address.Offset, address.Offset + size)
                    && (!translated || address != key || interval.Length != size))
                    return false;
            return true;
        }

        bool RetainsFrame(E? expression) => SemanticExpressionWalk.All(expression).Any(node =>
            node is E.Local local && local.Id == frameId || FramePointerAddressFolding.IsStackPointerLiveIn(node));

        static bool PlainCopy(E.RuntimeIntrinsic op, out long size)
        {
            size = 0;
            return op.Kind is SemanticIntrinsicKind.CallMemcpy or SemanticIntrinsicKind.CallMemmove
                && op.Arguments is [_, _, E.Constant count]
                && SemanticConstants.TryInt64(count, out size) && size is > 0 and <= int.MaxValue
                && !op.MarksReference && Fgs.FgsProtocolLifter.IsPlain(op with { DirectCallSite = null });
        }
    }

    private static SemanticMethod RewriteLambdaGraph(
        SemanticMethod graph,
        IReadOnlyDictionary<AddressKey, E> replacements,
        IReadOnlyDictionary<int, E> definitions,
        TargetAbiDescriptor abi,
        ref int folded)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in graph.Blocks)
        {
            var nextStatements = RewriteStatements(block.Statements, replacements, definitions, abi, ref folded);
            if (!ReferenceEquals(nextStatements, block.Statements) && nextStatements != block.Statements)
            {
                rewritten[block.Id] = block with { Statements = nextStatements };
            }
        }

        return rewritten.Count == 0 ? graph : SemanticReachability.KeepReachable(graph, rewritten);
    }

    /// <summary>
    /// 折叠 IL2CPP 栈上伪装箱实例调用接收者（<c>Il2CppFakeBox&lt;T&gt;</c>）：
    /// <c>[sp + off] = typeof(T); [sp + off + ptrSize] = -1 (IL2CPP_FAKE_BOX_SENTRY); [sp + off + headerSize] = val; (sp + off).CompareTo(...)</c>
    /// → <c>val.CompareTo(...)</c>，并同步递归覆盖已内联的 <see cref="E.Lambda"/> 体与块图。
    /// </summary>
    private static SemanticMethod FoldFakeBoxReceivers(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        out int folded)
    {
        var nestedFolded = 0;
        var hasTopLevelStore = false;
        var hasLambda = false;
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is S.StoreIntrinsic)
                {
                    hasTopLevelStore = true;
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is E.Lambda)
                    {
                        hasLambda = true;
                    }
                }
            }
        }

        if (hasLambda)
        {
            method = SemanticExpressionMap.Map(
                method,
                expr =>
                {
                    if (expr is not E.Lambda lambda)
                    {
                        return expr;
                    }

                    if (lambda.Graph is { } graph)
                    {
                        var graphResult = Apply(graph, lookup);
                        if (graphResult.Folded > 0)
                        {
                            nestedFolded += graphResult.Folded;
                            return lambda with { Graph = graphResult.Method };
                        }

                        return expr;
                    }

                    if (!lambda.Body.IsDefaultOrEmpty && lambda.Body.Any(s => s is S.StoreIntrinsic))
                    {
                        var temp = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, lambda.Parameters)
                        {
                            EntryBlockId = 0,
                            Abi = method.Abi
                        };
                        temp.AddBlock(new SemanticBlock(0, lambda.Body));
                        var bodyResult = Apply(temp, lookup);
                        if (bodyResult.Folded > 0 && bodyResult.Method.Blocks.Count == 1)
                        {
                            nestedFolded += bodyResult.Folded;
                            return lambda with { Body = bodyResult.Method.Blocks[0].Statements };
                        }
                    }

                    return expr;
                },
                descendIntoLambdas: false);
        }

        if (!hasTopLevelStore)
        {
            folded = nestedFolded;
            return method;
        }

        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var objectHeaderSize = SemanticLayoutHelper.ResolveObjectHeaderSize(method, lookup, pointerSize: pointerSize);
        var abi = TargetAbiDescriptor.For(method.Abi);
        var context = method.Method.DeclaringType;

        var hasCandidateHeader = false;
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is S.StoreIntrinsic { Name: "store.compound" } comp
                    && StoreLeftover(comp) is { } lo
                    && IsFakeBoxSentry(lo, pointerSize))
                {
                    hasCandidateHeader = true;
                    break;
                }

                if (stmt is S.StoreIntrinsic { Name: "store.unknown", Arguments.Length: >= 2 } unk
                    && IsFakeBoxSentry(unk.Arguments[0], pointerSize))
                {
                    hasCandidateHeader = true;
                    break;
                }
            }

            if (hasCandidateHeader)
            {
                break;
            }
        }

        if (!hasCandidateHeader)
        {
            folded = nestedFolded;
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var nextLocalId = NextLocalId(method);
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        var localFolded = 0;

        foreach (var block in method.Blocks)
        {
            var count = block.Statements.Length;
            if (count < 3)
            {
                continue;
            }

            var defsAt = new Dictionary<int, E>[count];
            var runningDefs = new Dictionary<int, E>();
            var blockHasSentry = false;
            for (var i = 0; i < count; i++)
            {
                defsAt[i] = new Dictionary<int, E>(runningDefs);
                var s = block.Statements[i];
                if (s is S.StoreIntrinsic st
                    && ((st.Name == "store.compound" && StoreLeftover(st) is { } slo && IsFakeBoxSentry(slo, pointerSize))
                        || (st.Name == "store.unknown" && st.Arguments.Length >= 2 && IsFakeBoxSentry(st.Arguments[0], pointerSize))))
                {
                    blockHasSentry = true;
                }

                RememberAssign(s, runningDefs);
            }

            if (!blockHasSentry)
            {
                continue;
            }

            var droppedIndices = new HashSet<int>();
            var replacedStatements = new Dictionary<int, S>();

            for (var hIdx = 0; hIdx < count; hIdx++)
            {
                if (droppedIndices.Contains(hIdx) || replacedStatements.ContainsKey(hIdx))
                {
                    continue;
                }

                AddressKey boxAddr;
                TypeKey boxedType;
                int? sentryIdxOpt = null;

                var hStmt = block.Statements[hIdx];
                if (hStmt is S.StoreIntrinsic { Name: "store.compound", Arguments.Length: >= 3 } compHeader
                    && StoreLeftover(compHeader) is { } compSentry
                    && IsFakeBoxSentry(compSentry, pointerSize)
                    && TryFakeBoxTypeKey(compHeader.Arguments[0], definitions, defsAt[hIdx], out boxedType)
                    && lookup?.IsValueType(boxedType, context) != false
                    && TryStoreAddress(compHeader, definitions, defsAt[hIdx], out boxAddr, out _)
                    && IsFakeBoxStackRoot(boxAddr, definitions, pointerSize, abi, compHeader.Evidence))
                {
                    // Coalesced [klass, -1] header store.
                }
                else if (hStmt is S.StoreIntrinsic { Name: "store.unknown", Arguments.Length: >= 2 } klassHeader
                    && (klassHeader.AccessWidth == 0 || klassHeader.AccessWidth == pointerSize)
                    && TryFakeBoxTypeKey(klassHeader.Arguments[0], definitions, defsAt[hIdx], out boxedType)
                    && lookup?.IsValueType(boxedType, context) != false
                    && TryStoreAddress(klassHeader, definitions, defsAt[hIdx], out boxAddr, out _)
                    && IsFakeBoxStackRoot(boxAddr, definitions, pointerSize, abi, klassHeader.Evidence))
                {
                    var expectedSentryAddr = boxAddr with { Offset = boxAddr.Offset + pointerSize };
                    for (var sSearch = 0; sSearch < count; sSearch++)
                    {
                        if (sSearch == hIdx || droppedIndices.Contains(sSearch) || replacedStatements.ContainsKey(sSearch))
                        {
                            continue;
                        }

                        if (block.Statements[sSearch] is S.StoreIntrinsic { Name: "store.unknown", Arguments.Length: >= 2 } sCand
                            && (sCand.AccessWidth == 0 || sCand.AccessWidth == pointerSize)
                            && IsFakeBoxSentry(sCand.Arguments[0], pointerSize)
                            && TryStoreAddress(sCand, definitions, defsAt[sSearch], out var sAddr, out _)
                            && sAddr == expectedSentryAddr)
                        {
                            sentryIdxOpt = sSearch;
                            break;
                        }
                    }

                    if (sentryIdxOpt is null)
                    {
                        continue;
                    }
                }
                else
                {
                    continue;
                }

                var payloadSize = FakeBoxPayloadSize(boxedType, lookup, context, pointerSize);
                var payloadAddr = boxAddr with { Offset = boxAddr.Offset + objectHeaderSize };
                var boxEnd = payloadAddr.Offset + payloadSize;
                var headerReadyAfter = Math.Max(hIdx, sentryIdxOpt ?? hIdx);

                // Find the call consuming boxAddr after headerReadyAfter, and the latest payload store before that call.
                var matchedCallIdx = -1;
                E.Call? matchedDirectCall = null;
                E.RuntimeIntrinsic? matchedIntrinsicCall = null;
                string matchedMethodName = string.Empty;
                ImmutableArray<E> matchedCleanArgs = default;
                ImmutableArray<TypeConstraint> matchedCleanParamTypes = default;

                for (var cIdx = headerReadyAfter + 1; cIdx < count; cIdx++)
                {
                    if (droppedIndices.Contains(cIdx) || replacedStatements.ContainsKey(cIdx))
                    {
                        continue;
                    }

                    var cStmt = block.Statements[cIdx];
                    foreach (var expr in SemanticExpressionWalk.All(cStmt))
                    {
                        if (expr is E.Call { Receiver: { } callRecv } candidateCall
                            && TryCanonicalAddress(callRecv, definitions, defsAt[cIdx], out var recvAddr)
                            && recvAddr == boxAddr
                            && TryMatchFakeBoxMethod(candidateCall, boxedType, out var mName, out var cArgs, out var cParams))
                        {
                            matchedCallIdx = cIdx;
                            matchedDirectCall = candidateCall;
                            matchedMethodName = mName;
                            matchedCleanArgs = cArgs;
                            matchedCleanParamTypes = cParams;
                            break;
                        }

                        if (expr is E.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect", Arguments: [var intrRecv, ..] } intrCall
                            && TryCanonicalAddress(intrRecv, definitions, defsAt[cIdx], out var intrRecvAddr)
                            && intrRecvAddr == boxAddr
                            && TryMatchFakeBoxIntrinsicMethod(intrCall, out var intrMethodName, out var intrCleanArgs))
                        {
                            matchedCallIdx = cIdx;
                            matchedIntrinsicCall = intrCall;
                            matchedMethodName = intrMethodName;
                            matchedCleanArgs = intrCleanArgs;
                            break;
                        }
                    }

                    if (matchedCallIdx >= 0)
                    {
                        break;
                    }
                }

                if (matchedCallIdx < 0)
                {
                    continue;
                }

                var payloadIdx = -1;
                E? rawPayload = null;
                for (var pSearch = matchedCallIdx - 1; pSearch >= 0; pSearch--)
                {
                    if (pSearch == hIdx || pSearch == sentryIdxOpt
                        || droppedIndices.Contains(pSearch) || replacedStatements.ContainsKey(pSearch))
                    {
                        continue;
                    }

                    if (block.Statements[pSearch] is S.StoreIntrinsic { Name: "store.unknown" } pCand
                        && TryStoreAddress(pCand, definitions, defsAt[pSearch], out var pAddr, out var pVal)
                        && pAddr == payloadAddr
                        && (pCand.AccessWidth == 0 || pCand.AccessWidth <= payloadSize))
                    {
                        payloadIdx = pSearch;
                        rawPayload = pVal;
                        break;
                    }
                }

                if (payloadIdx < 0
                    || rawPayload is null
                    || CoerceFakeBoxPayload(rawPayload, boxedType, lookup, context) is not { } coercedPayload)
                {
                    continue;
                }

                // Verify no statement in the entire method (other than hIdx, sentryIdxOpt, pIdx, and the matched receiver)
                // reads, writes, or escapes [boxAddr.Offset, boxEnd) on (boxAddr.Kind, boxAddr.Id).
                var targetExprToReplace = (E?)matchedDirectCall ?? matchedIntrinsicCall!;
                if (!FakeBoxIntervalIsIsolated(
                        method,
                        definitions,
                        lookup,
                        context,
                        pointerSize,
                        objectHeaderSize,
                        boxAddr,
                        boxEnd,
                        block.Id,
                        hIdx,
                        sentryIdxOpt,
                        payloadIdx,
                        matchedCallIdx,
                        targetExprToReplace))
                {
                    continue;
                }

                var canInlinePayloadDirectly = CanForwardFakeBoxPayloadDirectly(rawPayload, block.Statements, payloadIdx, matchedCallIdx);
                E receiverExpr;
                if (canInlinePayloadDirectly)
                {
                    receiverExpr = coercedPayload;
                    droppedIndices.Add(payloadIdx);
                }
                else
                {
                    var tempLocal = new E.Local(nextLocalId++, null, coercedPayload.Type, block.Statements[payloadIdx].Evidence);
                    replacedStatements[payloadIdx] = new S.Assign(tempLocal, coercedPayload, block.Statements[payloadIdx].Evidence);
                    receiverExpr = tempLocal;
                }

                droppedIndices.Add(hIdx);
                if (sentryIdxOpt is { } sIdxToDrop)
                {
                    droppedIndices.Add(sIdxToDrop);
                }

                E replacementCall = matchedDirectCall is not null
                    ? matchedDirectCall with
                    {
                        Receiver = receiverExpr,
                        Method = new MethodKey(boxedType, matchedMethodName),
                        DisplayName = matchedMethodName,
                        Dispatch = CallDispatch.Direct,
                        Arguments = matchedCleanArgs,
                        ParameterTypes = matchedCleanParamTypes
                    }
                    : new E.Call(
                        new MethodKey(boxedType, matchedMethodName),
                        matchedMethodName,
                        receiverExpr,
                        matchedCleanArgs,
                        CallDispatch.Direct,
                        matchedIntrinsicCall!.Type,
                        matchedIntrinsicCall.Evidence);

                var baseCallStmt = replacedStatements.GetValueOrDefault(matchedCallIdx) ?? block.Statements[matchedCallIdx];
                replacedStatements[matchedCallIdx] = SemanticExpressionMap.Map(
                    baseCallStmt,
                    node => ReferenceEquals(node, targetExprToReplace) ? replacementCall : node,
                    descendIntoLambdas: false);
                localFolded++;
            }

            if (droppedIndices.Count > 0 || replacedStatements.Count > 0)
            {
                var rebuilt = ImmutableArray.CreateBuilder<S>(count);
                for (var i = 0; i < count; i++)
                {
                    if (droppedIndices.Contains(i))
                    {
                        continue;
                    }

                    rebuilt.Add(replacedStatements.GetValueOrDefault(i) ?? block.Statements[i]);
                }

                rewrittenBlocks[block.Id] = block with { Statements = rebuilt.ToImmutable() };
            }
        }

        folded = nestedFolded + localFolded;
        return localFolded == 0 ? method : SemanticReachability.KeepReachable(method, rewrittenBlocks);
    }

    private static bool IsFakeBoxSentry(E expr, int pointerSize) =>
        SemanticConstants.TryInt64(expr, out var sentry)
        && (sentry == -1L || (pointerSize == 4 && sentry == 0xFFFFFFFFL));

    private static bool IsFakeBoxStackRoot(
        AddressKey boxAddr,
        IReadOnlyDictionary<int, E> definitions,
        int pointerSize,
        TargetAbiDescriptor abi,
        EvidenceSet evidence) =>
        boxAddr.Kind == AddressKind.EntryStack
        || (boxAddr.Kind == AddressKind.Local
            && IsStackPointerBasis(
                new E.Local(boxAddr.Id, null, new TypeConstraint.Unknown(evidence), evidence),
                definitions,
                pointerSize,
                abi));

    private static bool TryFakeBoxTypeKey(
        E expr,
        IReadOnlyDictionary<int, E> definitions,
        IReadOnlyDictionary<int, E>? blockDefs,
        out TypeKey type)
    {
        type = default;
        var current = Deref(expr, definitions, blockDefs);
        if (current is E.Call { Arguments: [var handleArg] } getTypeCall
            && (getTypeCall.Method?.Name ?? getTypeCall.DisplayName).EndsWith("GetTypeFromHandle", StringComparison.Ordinal))
        {
            current = Deref(handleArg, definitions, blockDefs);
        }

        if (current is E.RuntimeIntrinsic intrinsic)
        {
            if (Metadata.FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out var asm, out var fullName)
                && Metadata.FactDbVirtualDispatchResolver.TypeKeyFromFullName(asm, fullName) is { Name.Length: > 0 } parsed
                && !IsDisallowedFakeBoxType(parsed))
            {
                type = parsed;
                return true;
            }

            const string typeofPrefix = "typeof:";
            if (intrinsic.Name.StartsWith(typeofPrefix, StringComparison.Ordinal))
            {
                var rawName = intrinsic.Name[typeofPrefix.Length..];
                if (!string.IsNullOrWhiteSpace(rawName)
                    && Metadata.FactDbVirtualDispatchResolver.TypeKeyFromFullName(string.Empty, rawName) is { Name.Length: > 0 } fromTypeof
                    && !IsDisallowedFakeBoxType(fromTypeof))
                {
                    type = fromTypeof;
                    return true;
                }
            }
        }

        TypeKey? fromConstraint = current.Type switch
        {
            TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } v } => v,
            TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } r } => r,
            TypeConstraint.Enum { Type: { Name.Length: > 0 } e } => e,
            _ => null
        };
        if (fromConstraint is { } resolved && !IsDisallowedFakeBoxType(resolved))
        {
            type = resolved;
            return true;
        }

        return false;

        static bool IsDisallowedFakeBoxType(TypeKey candidate) =>
            candidate.Namespace == "System"
            && candidate.Name is "Object" or "ValueType" or "Enum" or "Void" or "String"
                or "Type" or "RuntimeType" or "RuntimeTypeHandle" or "Array" or "Delegate" or "MulticastDelegate";
    }

    private static int FakeBoxPayloadSize(
        TypeKey boxedType,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        int pointerSize)
    {
        if (lookup?.UnboxedInstanceSize(boxedType, context) is > 0 and var measured)
        {
            return measured;
        }

        if (boxedType.Namespace == "System")
        {
            return boxedType.Name switch
            {
                "Boolean" or "Byte" or "SByte" => 1,
                "Int16" or "UInt16" or "Char" => 2,
                "Int32" or "UInt32" or "Single" => 4,
                "Int64" or "UInt64" or "Double" => 8,
                "IntPtr" or "UIntPtr" => pointerSize,
                "Decimal" or "Guid" => 16,
                _ => pointerSize
            };
        }

        return 4;
    }

    private static bool TryMatchFakeBoxMethod(
        E.Call call,
        TypeKey boxedType,
        out string methodName,
        out ImmutableArray<E> cleanArgs,
        out ImmutableArray<TypeConstraint> cleanParamTypes)
    {
        methodName = string.Empty;
        cleanArgs = default;
        cleanParamTypes = default;

        var rawName = call.Method?.Name ?? call.DisplayName;
        var dot = rawName.LastIndexOf('.');
        var simple = dot >= 0 ? rawName[(dot + 1)..] : rawName;
        if (!IsSupportedFakeBoxMethodName(simple))
        {
            return false;
        }

        if (call.Method is { DeclaringType: var decl }
            && !TypeKey.SameDefinition(decl, boxedType)
            && !IsBoxBaseOrValueInterface(decl))
        {
            return false;
        }

        var args = call.Arguments.IsDefaultOrEmpty
            ? ImmutableArray<E>.Empty
            : [.. call.Arguments.Where(a => !IsFakeBoxMetadataArg(a))];
        if (!SupportsFakeBoxMethodArity(simple, args.Length))
        {
            return false;
        }

        methodName = simple;
        cleanArgs = args;
        cleanParamTypes = !call.ParameterTypes.IsDefaultOrEmpty && call.ParameterTypes.Length >= args.Length
            ? [.. call.ParameterTypes.Take(args.Length)]
            : call.ParameterTypes;
        return true;
    }

    private static bool TryMatchFakeBoxIntrinsicMethod(
        E.RuntimeIntrinsic intrCall,
        out string methodName,
        out ImmutableArray<E> cleanArgs)
    {
        methodName = string.Empty;
        cleanArgs = default;
        if (SemanticCallNames.MethodName(intrCall) is not { } rawName)
        {
            return false;
        }

        var dot = rawName.LastIndexOf('.');
        var simple = dot >= 0 ? rawName[(dot + 1)..] : rawName;
        if (!IsSupportedFakeBoxMethodName(simple))
        {
            return false;
        }

        var args = intrCall.Arguments.Skip(1).Where(a => !IsFakeBoxMetadataArg(a)).ToImmutableArray();
        if (!SupportsFakeBoxMethodArity(simple, args.Length))
        {
            return false;
        }

        methodName = simple;
        cleanArgs = args;
        return true;
    }

    private static bool IsSupportedFakeBoxMethodName(string simple) =>
        simple is "CompareTo" or "HasFlag" or "GetTypeCode" or "Equals" or "GetHashCode" or "ToString" or "GetType";

    private static bool SupportsFakeBoxMethodArity(string simple, int userArgCount) =>
        simple switch
        {
            "GetHashCode" or "GetType" or "GetTypeCode" => userArgCount == 0,
            "CompareTo" or "HasFlag" or "Equals" => userArgCount == 1,
            "ToString" => userArgCount <= 2,
            _ => false
        };

    private static bool IsBoxBaseOrValueInterface(TypeKey declaring) =>
        declaring.Namespace == "System"
        && declaring.Name is "Enum" or "ValueType" or "Object"
            or "IComparable" or "IComparable`1" or "IEquatable`1" or "IFormattable" or "IConvertible";

    private static bool IsFakeBoxMetadataArg(E arg) =>
        arg is E.RuntimeIntrinsic { Name: var n }
        && (n.StartsWith("metadata.", StringComparison.Ordinal)
            || n.StartsWith("typeof:", StringComparison.Ordinal)
            || n is "runtime.methodinfo");

    private static E? CoerceFakeBoxPayload(
        E rawPayload,
        TypeKey boxedType,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (rawPayload.Type is TypeConstraint.ManagedValue { Type: var mv } && TypeKey.SameDefinition(mv, boxedType))
        {
            return rawPayload;
        }

        if (rawPayload.Type is TypeConstraint.Enum { Type: var ev } && TypeKey.SameDefinition(ev, boxedType))
        {
            return rawPayload;
        }

        if (boxedType.Namespace == "System"
            && boxedType.Name is "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16" or "Char"
                or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr"
            && rawPayload.Type is TypeConstraint.Integer or TypeConstraint.Float)
        {
            return rawPayload;
        }

        if (lookup?.FindInstanceFieldByName(boxedType, "value__") is not null
            && rawPayload.Type is TypeConstraint.Integer or TypeConstraint.Unknown)
        {
            return new E.Unary("cast", rawPayload, new TypeConstraint.ManagedValue(boxedType, rawPayload.Evidence), rawPayload.Evidence);
        }

        if (IsZero(rawPayload) && lookup?.IsValueType(boxedType, context) == true)
        {
            return new E.RuntimeIntrinsic("Default", [], new TypeConstraint.ManagedValue(boxedType, rawPayload.Evidence), rawPayload.Evidence);
        }

        return null;
    }

    private static bool CanForwardFakeBoxPayloadDirectly(
        E rawPayload,
        ImmutableArray<S> statements,
        int payloadIdx,
        int callIdx)
    {
        switch (rawPayload)
        {
            case E.Constant:
            case E.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }:
                return true;
            case E.Parameter param:
                for (var i = payloadIdx + 1; i < callIdx; i++)
                {
                    if (statements[i] is S.Assign { Target: E.Parameter p } && p.Index == param.Index)
                    {
                        return false;
                    }
                }

                return true;
            case E.Local local:
                for (var i = payloadIdx + 1; i < callIdx; i++)
                {
                    if (statements[i] is S.Assign { Target: E.Local l } && l.Id == local.Id)
                    {
                        return false;
                    }
                }

                return true;
            default:
                return false;
        }
    }

    private static bool FakeBoxIntervalIsIsolated(
        SemanticMethod method,
        IReadOnlyDictionary<int, E> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        int pointerSize,
        int objectHeaderSize,
        AddressKey boxAddr,
        long boxEnd,
        int ownerBlockId,
        int hIdx,
        int? sentryIdxOpt,
        int payloadIdx,
        int callIdx,
        E matchedCallExpr)
    {
        var frameBackedLocals = boxAddr.Kind == AddressKind.Local
            ? new HashSet<int> { boxAddr.Id }
            : new HashSet<int>();
        foreach (var (locId, defExpr) in definitions)
        {
            if (TryCanonicalAddress(defExpr, definitions, null, out var cAddr)
                && cAddr.Kind == boxAddr.Kind
                && cAddr.Id == boxAddr.Id)
            {
                frameBackedLocals.Add(locId);
            }
        }

        bool MentionsAnyFrameLocal(E? expr) =>
            expr is not null
            && SemanticExpressionWalk.All(expr).Any(n =>
                (n is E.Local l && frameBackedLocals.Contains(l.Id))
                || (boxAddr.Kind == AddressKind.EntryStack && FramePointerAddressFolding.IsStackPointerLiveIn(n)));

        bool SafeDisjointExpression(E expr)
        {
            if (!MentionsAnyFrameLocal(expr))
            {
                return true;
            }

            if (IsLoad(expr is E.RuntimeIntrinsic ri ? ri.Name : string.Empty)
                && expr is E.RuntimeIntrinsic loadIntr)
            {
                if (loadIntr.Name == "load.compound_part" && loadIntr.Arguments.Length >= 1)
                {
                    return SafeDisjointExpression(loadIntr.Arguments[0]);
                }

                if (!TryLoadAddress(loadIntr, definitions, null, out var loadAddr)
                    || loadAddr.Kind != boxAddr.Kind
                    || loadAddr.Id != boxAddr.Id)
                {
                    return false;
                }

                var loadWidth = loadIntr.AccessWidth > 0
                    ? loadIntr.AccessWidth
                    : (loadIntr.Name == "load.compound" ? 2 * pointerSize : pointerSize);
                return loadAddr.Offset + loadWidth <= boxAddr.Offset || loadAddr.Offset >= boxEnd;
            }

            switch (expr)
            {
                case E.Call call:
                    if (call.Receiver is { } r && MentionsAnyFrameLocal(r) && !SafePointerOperand(r, null))
                    {
                        return false;
                    }

                    if (call.StructureReturn is { } sr && MentionsAnyFrameLocal(sr) && !SafePointerOperand(sr, SizeOfType(call.Type)))
                    {
                        return false;
                    }

                    if (MentionsAnyFrameLocal(call.HiddenMethodInfo))
                    {
                        return false;
                    }

                    for (var i = 0; i < call.Arguments.Length; i++)
                    {
                        if (MentionsAnyFrameLocal(call.Arguments[i]))
                        {
                            var expected = !call.ParameterTypes.IsDefaultOrEmpty && i < call.ParameterTypes.Length
                                ? SizeOfType(call.ParameterTypes[i])
                                : null;
                            if (!SafePointerOperand(call.Arguments[i], expected))
                            {
                                return false;
                            }
                        }
                    }

                    return true;

                case E.NewObject created:
                    for (var i = 0; i < created.Arguments.Length; i++)
                    {
                        if (MentionsAnyFrameLocal(created.Arguments[i]))
                        {
                            var expected = !created.ParameterTypes.IsDefaultOrEmpty && i < created.ParameterTypes.Length
                                ? SizeOfType(created.ParameterTypes[i])
                                : null;
                            if (!SafePointerOperand(created.Arguments[i], expected))
                            {
                                return false;
                            }
                        }
                    }

                    return true;

                case E.RuntimeIntrinsic intr:
                    if (intr.StructureReturn is { } isr && MentionsAnyFrameLocal(isr) && !SafePointerOperand(isr, SizeOfType(intr.Type)))
                    {
                        return false;
                    }

                    for (var i = 0; i < intr.Arguments.Length; i++)
                    {
                        if (MentionsAnyFrameLocal(intr.Arguments[i]))
                        {
                            int? intrBytes = i == 1
                                && intr.Operation == RuntimeOperation.Box
                                && TryFakeBoxTypeKey(intr.Arguments[0], definitions, null, out var boxArgType)
                                    ? FakeBoxPayloadSize(boxArgType, lookup, context, pointerSize)
                                    : null;
                            if (!SafePointerOperand(intr.Arguments[i], intrBytes))
                            {
                                return false;
                            }
                        }
                    }

                    return true;

                case E.Binary bin:
                    return SafeDisjointExpression(bin.Left) && SafeDisjointExpression(bin.Right);

                case E.Unary un:
                    return un.Operator is not ("deref" or "&" or "addr") && SafeDisjointExpression(un.Operand);

                case E.Field { Receiver: { } fr }:
                    return !MentionsAnyFrameLocal(fr);

                default:
                    return false;
            }
        }

        bool SafePointerOperand(E operand, int? knownAccessBytes)
        {
            if (!TryCanonicalAddress(operand, definitions, null, out var opAddr)
                || opAddr.Kind != boxAddr.Kind
                || opAddr.Id != boxAddr.Id)
            {
                return false;
            }

            if (opAddr.Offset >= boxEnd)
            {
                return true;
            }

            return knownAccessBytes is > 0 and var bytes && opAddr.Offset + bytes <= boxAddr.Offset;
        }

        int? SizeOfType(TypeConstraint tc) =>
            tc switch
            {
                TypeConstraint.ManagedByRef { Type: { } rt } => lookup?.UnboxedInstanceSize(rt, context) ?? pointerSize,
                TypeConstraint.ManagedValue { Type: var vt } => lookup?.UnboxedInstanceSize(vt, context),
                TypeConstraint.Integer { Width: > 0 and var w } => Math.Max(1, w / 8),
                TypeConstraint.Float { Width: > 0 and var fw } => Math.Max(1, fw / 8),
                _ => null
            };

        foreach (var b in method.Blocks)
        {
            for (var i = 0; i < b.Statements.Length; i++)
            {
                if (b.Id == ownerBlockId && (i == hIdx || i == sentryIdxOpt || i == payloadIdx))
                {
                    continue;
                }

                var stmt = b.Statements[i];
                if (b.Id == ownerBlockId && i == callIdx)
                {
                    var sanitizedCall = matchedCallExpr switch
                    {
                        E.Call dc => dc with { Receiver = Constant(0, dc.Evidence) },
                        E.RuntimeIntrinsic ic => ic with { Arguments = ic.Arguments.SetItem(0, Constant(0, ic.Evidence)) },
                        _ => matchedCallExpr
                    };
                    stmt = SemanticExpressionMap.Map(
                        stmt,
                        n => ReferenceEquals(n, matchedCallExpr) ? sanitizedCall : n,
                        descendIntoLambdas: false);
                }

                if (stmt is S.Assign { Target: E.Local defTarget, Value: var defRhs })
                {
                    if (defTarget.Id == boxAddr.Id
                        && (FramePointerAddressFolding.IsLostStackAllocation(defRhs) || FramePointerAddressFolding.IsFrameAddress(defRhs)))
                    {
                        continue;
                    }

                    if (frameBackedLocals.Contains(defTarget.Id)
                        && definitions.ContainsKey(defTarget.Id)
                        && TryCanonicalAddress(defRhs, definitions, null, out var rhsAddr)
                        && rhsAddr.Kind == boxAddr.Kind
                        && rhsAddr.Id == boxAddr.Id)
                    {
                        continue;
                    }
                }

                if (stmt is S.StoreIntrinsic otherStore)
                {
                    var valCount = otherStore.Name == "store.compound" ? 2 : 1;
                    for (var v = 0; v < valCount && v < otherStore.Arguments.Length; v++)
                    {
                        if (!SafeDisjointExpression(otherStore.Arguments[v]))
                        {
                            return false;
                        }
                    }

                    if (!TryStoreAddress(otherStore, definitions, null, out var otherAddr, out _))
                    {
                        for (var a = valCount; a < otherStore.Arguments.Length; a++)
                        {
                            if (MentionsAnyFrameLocal(otherStore.Arguments[a]))
                            {
                                return false;
                            }
                        }

                        continue;
                    }

                    if (otherAddr.Kind == boxAddr.Kind && otherAddr.Id == boxAddr.Id)
                    {
                        var cw = FrameByteIntervals.ConservativeStoreWidth(otherStore, lookup, context, pointerSize);
                        var otherWidth = cw > 0 ? cw : objectHeaderSize;
                        if (otherAddr.Offset < boxEnd && boxAddr.Offset < otherAddr.Offset + otherWidth)
                        {
                            return false;
                        }
                    }

                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    if (!SafeDisjointExpression(root))
                    {
                        return false;
                    }
                }
            }
        }

        return true;
    }
}
