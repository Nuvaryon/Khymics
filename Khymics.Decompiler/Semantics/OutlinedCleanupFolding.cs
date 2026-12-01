using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record OutlinedCleanupFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// il2cpp 把 <c>try/finally</c> 里的释放描成一个不进 script.json 的小函数：
/// <c>x0</c> 指向栈上的指针表，按固定位移取出「局部的地址」再间接读出对象，
/// 然后 <c>bl</c> 到 <c>DestroyTexture</c> / <c>ReleaseMeshEntries</c> 这种清理方法。
/// 调用点只剩 <c>call.unknown(&amp;sp+N)</c>。
/// 形状只看 AArch64 编码和 metadata 里的方法入口，不看游戏、Unity 版本。
/// </summary>
public static class OutlinedCleanupFolding
{
    public readonly record struct Step(int FieldOffset, ulong Callee);

    public static OutlinedCleanupFoldingResult Apply(
        SemanticMethod method,
        IConstantMemoryReader? image,
        INamedMethodResolver? methods)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (image is null || methods is null)
        {
            return new OutlinedCleanupFoldingResult(method, 0);
        }

        var definitions = UniqueDefinitions(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic intrinsic } 
                    && TryExpand(method, intrinsic, image, methods, definitions, out var calls))
                {
                    changed = true;
                    folded++;
                    statements.AddRange(calls);
                    continue;
                }

                statements.Add(statement);
            }

            if (!changed)
            {
                continue;
            }

            rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
        }

        if (folded == 0)
        {
            return new OutlinedCleanupFoldingResult(method, 0);
        }

        // 填进清理表的「局部地址」写，展开之后没有读者。留着会被当成值类型字段。
        var consumedStores = ConsumedStores(method, image, definitions);
        if (consumedStores.Count > 0)
        {
            foreach (var block in method.Blocks)
            {
                var source = rewritten.TryGetValue(block.Id, out var updated) ? updated : block;
                var kept = source.Statements.Where(statement => !consumedStores.Contains(statement)).ToImmutableArray();
                if (kept.Length == source.Statements.Length)
                {
                    continue;
                }

                rewritten[block.Id] = new SemanticBlock(block.Id, kept, block.ExceptionSuccessors);
            }
        }

        return new OutlinedCleanupFoldingResult(
            SemanticReachability.KeepReachable(method, rewritten),
            folded);
    }

    /// <summary>
    /// 从入口往下认清理表。至少两次「<c>ldr xt, [base, #off]; ldr x1, [xt]; bl</c>」，
    /// 然后可以是 <c>ret</c>，或读 <c>[base]</c> 做一次空检查再 <c>ret</c>。
    /// </summary>
    public static bool TryMatch(Func<ulong, uint?> read, ulong entry, out ImmutableArray<Step> steps)
    {
        steps = [];
        var found = new List<Step>();
        var baseRegister = 0;
        int? fieldRegister = null;
        int? fieldOffset = null;
        var wantCall = false;
        var epilogue = false;
        for (var index = 0; index < 80; index++)
        {
            var pc = entry + (ulong)(index * 4);
            if (read(pc) is not { } word)
            {
                return false;
            }

            if (word == 0xD65F03C0)
            {
                if (found.Count < 2 || wantCall)
                {
                    return false;
                }

                steps = found.ToImmutableArray();
                return true;
            }

            if (epilogue)
            {
                if (IsStackPair(word) || IsCompareBranch(word))
                {
                    continue;
                }

                return false;
            }

            if (IsStackPair(word))
            {
                continue;
            }

            if (!wantCall
                && found.Count == 0
                && TryMovRegister(word, out var moved, out var source)
                && source == 0
                && moved is >= 19 and <= 28)
            {
                baseRegister = moved;
                continue;
            }

            if (!wantCall
                && TryLdrUnsigned(word, out var loaded, out var loadBase, out var loadOffset)
                && loadBase == baseRegister)
            {
                fieldRegister = loaded;
                fieldOffset = loadOffset;
                continue;
            }

            if (!wantCall
                && fieldRegister is { } temp
                && fieldOffset is { } offset
                && TryLdrUnsigned(word, out var argument, out var argumentBase, out var argumentOffset)
                && argument == 1
                && argumentBase == temp
                && argumentOffset == 0)
            {
                wantCall = true;
                continue;
            }

            if (wantCall && TryBranchLink(word, pc, out var target))
            {
                found.Add(new Step(fieldOffset!.Value, target));
                fieldRegister = null;
                fieldOffset = null;
                wantCall = false;
                continue;
            }

            if (!wantCall && found.Count >= 2 && IsCompareBranch(word))
            {
                epilogue = true;
                fieldRegister = null;
                fieldOffset = null;
                continue;
            }

            return false;
        }

        return false;
    }

    private static bool TryExpand(
        SemanticMethod method,
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IConstantMemoryReader image,
        INamedMethodResolver methods,
        Dictionary<int, SemanticExpression> definitions,
        out ImmutableArray<SemanticStatement> calls)
    {
        calls = [];
        if (intrinsic.Name != "call.unknown"
            || intrinsic.Arguments.Length != 1
            || TargetAddress(intrinsic.Evidence) is not { } entry
            || !TryMatch(address => ReadWord(image, address), entry, out var steps))
        {
            return false;
        }

        if (!TryOffset(intrinsic.Arguments[0], definitions, out var structBase))
        {
            return false;
        }

        var pointers = PointerSlots(method, definitions);
        var receiver = InstanceReceiver(method);
        var built = ImmutableArray.CreateBuilder<SemanticStatement>(steps.Length);
        foreach (var step in steps)
        {
            if (methods.MethodAt(step.Callee) is not { } callee
                || callee.IsStatic == true
                || callee.ParameterCount != 1
                || !TypeKey.SameDefinition(callee.Method.DeclaringType, method.Method.DeclaringType)
                || receiver is null
                || !pointers.TryGetValue(structBase + step.FieldOffset, out var pointee))
            {
                return false;
            }

            var parameter = callee.ParameterTypes.Length == 1
                ? callee.ParameterTypes[0]
                : new TypeConstraint.Unknown(intrinsic.Evidence);
            built.Add(new SemanticStatement.Expression(
                new SemanticExpression.Call(
                    callee.Method,
                    callee.Name,
                    receiver,
                    [Load(pointee, parameter, intrinsic.Evidence)],
                    CallDispatch.Direct,
                    callee.ReturnType ?? new TypeConstraint.ManagedValue(
                        new TypeKey("mscorlib.dll", "System", "Void"),
                        intrinsic.Evidence),
                    intrinsic.Evidence,
                    callee.ParameterTypes.Length == 1 ? callee.ParameterTypes : default),
                intrinsic.Evidence));
        }

        calls = built.ToImmutable();
        return true;
    }

    private static HashSet<SemanticStatement> ConsumedStores(
        SemanticMethod method,
        IConstantMemoryReader image,
        Dictionary<int, SemanticExpression> definitions)
    {
        var consumed = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic intrinsic }
                || intrinsic.Name != "call.unknown"
                || intrinsic.Arguments.Length != 1
                || TargetAddress(intrinsic.Evidence) is not { } entry
                || !TryMatch(address => ReadWord(image, address), entry, out var steps)
                || !TryOffset(intrinsic.Arguments[0], definitions, out var structBase))
            {
                continue;
            }

            var needed = steps.Select(step => structBase + step.FieldOffset).ToHashSet();
            foreach (var store in method.Blocks.SelectMany(block => block.Statements))
            {
                var writes = PointerWrites(store, definitions);
                if (writes.Count > 0
                    && writes.Any(write => needed.Contains(write.At))
                    && writes.All(write => needed.Contains(write.At) || IsIntegerZero(write.Value)))
                {
                    consumed.Add(store);
                }
            }
        }

        return consumed;
    }

    private readonly record struct PointerWrite(long At, SemanticExpression Value);

    private static List<PointerWrite> PointerWrites(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression> definitions)
    {
        var writes = new List<PointerWrite>();
        if (statement is not SemanticStatement.StoreIntrinsic store)
        {
            return writes;
        }

        if (store.Name == "store.unknown" && store.Arguments.Length is 2 or 3)
        {
            var offset = 0L;
            var basis = store.Arguments.Length == 3 ? store.Arguments[1] : store.Arguments[1];
            if (store.Arguments.Length == 3 && !SemanticConstants.TryInt64(store.Arguments[2], out offset))
            {
                return writes;
            }

            if (store.Arguments.Length == 2)
            {
                basis = store.Arguments[1];
            }

            if (TryOffset(basis, definitions, out var at))
            {
                writes.Add(new PointerWrite(at + offset, store.Arguments[0]));
            }

            return writes;
        }

        if (store.Name == "store.compound"
            && store.Arguments.Length == 4
            && store.Arguments[2] is var compoundBase
            && SemanticConstants.TryInt64(store.Arguments[3], out var compoundOffset)
            && TryOffset(compoundBase, definitions, out var compoundAt))
        {
            writes.Add(new PointerWrite(compoundAt + compoundOffset, store.Arguments[0]));
            writes.Add(new PointerWrite(compoundAt + compoundOffset + 8, store.Arguments[1]));
        }

        return writes;
    }

    private static Dictionary<long, SemanticExpression> PointerSlots(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> definitions)
    {
        var slots = new Dictionary<long, SemanticExpression>();
        var ambiguous = new HashSet<long>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var write in PointerWrites(statement, definitions))
            {
                if (IsIntegerZero(write.Value) || !TryOffset(write.Value, definitions, out _))
                {
                    continue;
                }

                if (slots.TryGetValue(write.At, out var existing) && !SameExpression(existing, write.Value, definitions))
                {
                    ambiguous.Add(write.At);
                    continue;
                }

                slots[write.At] = write.Value;
            }
        }

        foreach (var at in ambiguous)
        {
            slots.Remove(at);
        }

        return slots;
    }

    private static SemanticExpression Load(SemanticExpression address, TypeConstraint type, EvidenceSet evidence)
    {
        if (address is SemanticExpression.Binary { Operator: "+" or "add" } add
            && SemanticConstants.TryInt64(add.Right, out var displacement))
        {
            return new SemanticExpression.RuntimeIntrinsic(
                "load.unknown",
                [add.Left, new SemanticExpression.Constant(displacement, add.Right.Type, evidence)],
                type,
                evidence);
        }

        if (address is SemanticExpression.Binary { Operator: "+" or "add" } swapped
            && SemanticConstants.TryInt64(swapped.Left, out displacement))
        {
            return new SemanticExpression.RuntimeIntrinsic(
                "load.unknown",
                [swapped.Right, new SemanticExpression.Constant(displacement, swapped.Left.Type, evidence)],
                type,
                evidence);
        }

        return new SemanticExpression.RuntimeIntrinsic(LoadUnknownTrace.Name("OutlinedCleanupFolding"), [address], type, evidence);
    }

    private static SemanticExpression? InstanceReceiver(SemanticMethod method)
    {
        if (method.IsStatic)
        {
            return null;
        }

        foreach (var parameter in method.Parameters)
        {
            if (parameter.Index < 0)
            {
                return parameter;
            }
        }

        return new SemanticExpression.Parameter(
            -1,
            "this",
            new TypeConstraint.ManagedReference(method.Method.DeclaringType, EvidenceSet.Empty),
            EvidenceSet.Empty);
    }

    private static ulong? TargetAddress(EvidenceSet evidence)
    {
        foreach (var item in evidence.Items)
        {
            if (item.RuleId == "call.target" && item.AddressStart is { } address)
            {
                return address;
            }
        }

        return null;
    }

    private static uint? ReadWord(IConstantMemoryReader image, ulong address) =>
        image.TryRead(address, 4, out var bytes) && bytes.Length >= 4
            ? System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes)
            : null;

    private static Dictionary<int, SemanticExpression> UniqueDefinitions(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                continue;
            }

            counts[target.Id] = counts.GetValueOrDefault(target.Id) + 1;
            values[target.Id] = assign.Value;
        }

        foreach (var (id, count) in counts)
        {
            if (count != 1)
            {
                values.Remove(id);
            }
        }

        return values;
    }

    private static bool SameExpression(
        SemanticExpression left,
        SemanticExpression right,
        Dictionary<int, SemanticExpression> definitions) =>
        TryOffset(left, definitions, out var leftOffset)
        && TryOffset(right, definitions, out var rightOffset)
        && leftOffset == rightOffset;

    private static bool TryOffset(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression> definitions,
        out long offset,
        int depth = 0)
    {
        offset = 0;
        if (depth > 8)
        {
            return false;
        }

        switch (expression)
        {
            case SemanticExpression.Local local:
                return definitions.TryGetValue(local.Id, out var definition)
                    && TryOffset(definition, definitions, out offset, depth + 1);
            case SemanticExpression.Binary { Operator: "+" or "add" } add
                when SemanticConstants.TryInt64(add.Right, out var added) && TryOffset(add.Left, definitions, out offset, depth + 1):
                offset += added;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } add
                when SemanticConstants.TryInt64(add.Left, out var addedLeft) && TryOffset(add.Right, definitions, out offset, depth + 1):
                offset += addedLeft;
                return true;
            case SemanticExpression.Binary { Operator: "-" or "sub" } sub
                when SemanticConstants.TryInt64(sub.Right, out var subtracted) && TryOffset(sub.Left, definitions, out offset, depth + 1):
                offset -= subtracted;
                return true;
            case SemanticExpression.Binary { Operator: "-" or "sub" } sub
                when FramePointerAddressFolding.IsLostStackAllocation(sub):
                return FramePointerAddressFolding.TryLostStackPointer(sub, out offset);
            default:
                return FramePointerAddressFolding.TryLostStackPointer(expression, out offset);
        }
    }

    private static bool IsIntegerZero(SemanticExpression value) =>
        SemanticConstants.TryInt64(value, out var zero) && zero == 0;

    private static bool IsStackPair(uint word) =>
        (word & 0xFFC003E0) == 0xA98003E0
        || (word & 0xFFC003E0) == 0xA90003E0
        || (word & 0xFFC003E0) == 0xA8C003E0
        || (word & 0xFFC003E0) == 0xA94003E0;

    private static bool IsCompareBranch(uint word) =>
        (word & 0x7E000000) == 0x34000000;

    private static bool TryMovRegister(uint word, out int rd, out int rm)
    {
        rd = (int)(word & 0x1F);
        rm = (int)((word >> 16) & 0x1F);
        return (word & 0x7FE0FFE0) == 0x2A0003E0;
    }

    private static bool TryLdrUnsigned(uint word, out int rt, out int rn, out int offset)
    {
        rt = (int)(word & 0x1F);
        rn = (int)((word >> 5) & 0x1F);
        offset = (int)(((word >> 10) & 0xFFF) * 8);
        return (word & 0xFFC00000) == 0xF9400000;
    }

    private static bool TryBranchLink(uint word, ulong pc, out ulong target)
    {
        target = 0;
        if ((word >> 26) != 0b100101)
        {
            return false;
        }

        var imm26 = (int)(word & 0x3FFFFFF);
        if ((imm26 & (1 << 25)) != 0)
        {
            imm26 |= unchecked((int)0xFC000000);
        }

        target = unchecked(pc + (ulong)((long)imm26 * 4));
        return true;
    }
}
