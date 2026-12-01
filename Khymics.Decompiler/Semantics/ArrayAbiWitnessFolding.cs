using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ArrayAbiWitnessFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 运行期的 <c>Il2CppClass*</c> 可以不唯一，数组对象的布局却是死的。
///
/// 64 位 il2cpp（2020–6000，<c>il2cpp-object-internals.h</c> 的 <c>Il2CppArray</c>）
/// 一律是 <c>max_length</c> 在 +24、<c>vector</c> 在 +32。一条偏移对得上很多类型，
/// 所以按“这个基址是不是某个唯一类”去折，基址一旦是无类型指针就整段留下。
/// 这里改成看<b>同一基址上的联合见证</b>：既有一处 4/8 字节的 <c>+24</c> 读
/// （长度），又有 <c>+32 + index * stride</c> 的元素访存，并且步长和访问类型
/// 收得拢成同一种元素，才把这一基址整段收成 <c>T[]</c>。
/// 少任何一条都不动——<c>NativeArray</c> 没有 +24 的长度槽，普通对象字段也不会
/// 同时走出这个头。符号对不上、步长不止一种、基址已经有具体类类型、或者基址是
/// 丢失的帧指针，一律放弃。
/// </summary>
public static class ArrayAbiWitnessFolding
{
    private readonly record struct RootId(bool Parameter, int Id);

    private readonly record struct Piece(RootId? Root, SemanticExpression Node, long Scale);

    private sealed class Vote
    {
        public TypeConstraint? Type;
        public bool SignOpen;
        public bool Conflict;
        public bool Length;
        public bool Element;
    }

    public static ArrayAbiWitnessFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? sizes = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var facts = new AccessPathFacts(method);
        var votes = Collect(method, facts);
        var induction = Induction.Collect(method);
        var folded = new Counter();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                statements.Add(RewriteStatement(statement, facts, votes, sizes, induction, folded));
            }

            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors);
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ARRAYABI") == "1" && folded.Value > 0)
        {
            Console.Error.WriteLine($"[array-abi] {method.Method} folded={folded.Value} regions={votes.Count}");
        }

        return folded.Value == 0
            ? new ArrayAbiWitnessFoldingResult(method, 0)
            : new ArrayAbiWitnessFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded.Value);
    }

    private sealed class Counter
    {
        public int Value;
    }

    private static Dictionary<RootId, Vote> Collect(SemanticMethod method, AccessPathFacts facts)
    {
        var votes = new Dictionary<RootId, Vote>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                    && TryParseLoad(load, out var address, out var offset))
                {
                    Note(facts, votes, address, offset, load.Type, load.AccessWidth, store: false);
                }
            }

            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                && TryParseStore(store, out var stored, out var destination, out var storeOffset))
            {
                Note(facts, votes, destination, storeOffset, stored.Type, store.AccessWidth, store: true);
            }
        }

        foreach (var (id, vote) in votes.ToArray())
        {
            if (!vote.Length || !vote.Element || vote.Conflict || vote.Type is null || vote.SignOpen)
            {
                votes.Remove(id);
            }
        }

        return votes;
    }

    private static void Note(
        AccessPathFacts facts,
        Dictionary<RootId, Vote> votes,
        SemanticExpression address,
        long offset,
        TypeConstraint access,
        int accessWidth,
        bool store)
    {
        if (!TrySum(address, facts, out var pieces, out var extra))
        {
            return;
        }

        var constant = unchecked(extra + offset);
        if (!TryRoot(pieces, out var id, out var rootNode))
        {
            return;
        }

        if (!Eligible(facts, new Piece(id, rootNode, 1)))
        {
            return;
        }

        var indexes = pieces.Where(piece => piece.Scale != 1 || piece.Root is null).ToArray();
        var vote = votes.GetValueOrDefault(id) ?? new Vote();
        votes[id] = vote;
        if (indexes.Length == 0 && !store && constant == ManagedArrayType.LengthOffset && IsLengthLoad(access, accessWidth))
        {
            vote.Length = true;
            return;
        }

        if (indexes.Length == 1
            && constant == ManagedArrayType.VectorOffset
            && indexes[0].Scale is 1 or 2 or 4 or 8
            && TryElement(indexes[0].Scale, access, accessWidth, out var element, out var signOpen))
        {
            vote.Element = true;
            Merge(vote, element, signOpen);
        }
    }

    private static bool Eligible(AccessPathFacts facts, Piece root)
    {
        if (root.Root is not { } id || !UntypedPointer(root.Node.Type))
        {
            return false;
        }

        // 负 id 是「帧槽里的那个指针」，不是帧地址本身。同一槽上的 +24/+32
        // 是 Il2CppArray 的头，2020–6000 布局不变。帧地址自己当基址仍由下面的
        // IsLostStackAllocation 拒绝。
        if (id.Id < 0)
        {
            return true;
        }

        if (!facts.IsStable(root.Node))
        {
            return false;
        }

        return id.Parameter
            || facts.SingleDefinition(id.Id) is not { } definition
            || !FramePointerAddressFolding.IsLostStackAllocation(definition);
    }

    /// <summary>还没有具体类类型的指针。已经定成某个类的，交给字段布局，不在这里抢。</summary>
    private static bool UntypedPointer(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.NativePointer => true,
        TypeConstraint.ManagedReference { Type: null } => true,
        TypeConstraint.ManagedReference { Type: { } key } when ManagedArrayType.IsArray(key) => true,
        _ => false
    };

    private static bool IsLengthLoad(TypeConstraint access, int accessWidth) =>
        access is TypeConstraint.Integer && accessWidth is 0 or 4 or 8;

    private static bool TryElement(
        long stride,
        TypeConstraint access,
        int accessWidth,
        out TypeConstraint? element,
        out bool signOpen)
    {
        element = null;
        signOpen = false;
        var bytes = accessWidth > 0 ? accessWidth : ByteSize(access);
        if (bytes != stride)
        {
            return false;
        }

        switch (access)
        {
            case TypeConstraint.Float { Width: 32 } when stride == 4:
                element = new TypeConstraint.Float(32, access.Evidence);
                return true;
            case TypeConstraint.Float { Width: 64 } when stride == 8:
                element = new TypeConstraint.Float(64, access.Evidence);
                return true;
            case TypeConstraint.Integer integer when stride == integer.Width / 8 && integer.Width is 8 or 16 or 32 or 64:
                signOpen = integer.Signedness == Signedness.Unknown;
                element = new TypeConstraint.Integer(
                    integer.Width,
                    integer.Signedness == Signedness.Unsigned ? Signedness.Unsigned : Signedness.Signed,
                    access.Evidence,
                    integer.IsCharacter);
                return true;
            case TypeConstraint.ManagedReference { Type: { } key } when stride == 8 && !string.IsNullOrEmpty(key.Name):
                element = new TypeConstraint.ManagedReference(key, access.Evidence);
                return true;
            default:
                return false;
        }
    }

    private static int ByteSize(TypeConstraint access) => access switch
    {
        TypeConstraint.Integer integer => integer.Width / 8,
        TypeConstraint.Float floating => floating.Width / 8,
        TypeConstraint.ManagedReference => 8,
        _ => 0
    };

    private static int? TargetSlotBytes(TypeConstraint type, IInstanceFieldLookup? sizes) => type switch
    {
        TypeConstraint.Float { Width: > 0 and var bits } => bits / 8,
        TypeConstraint.Integer { Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
        TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => Math.Max(1, (bits + 7) / 8),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        TypeConstraint.ManagedValue { Type: { } key } => sizes?.UnboxedInstanceSize(key),
        _ => null
    };

    private static void Merge(Vote vote, TypeConstraint? element, bool signOpen)
    {
        if (element is null)
        {
            vote.Conflict = true;
            return;
        }

        if (vote.Type is null)
        {
            vote.Type = element;
            vote.SignOpen = signOpen;
            return;
        }

        if (TypeConstraintShape.Same(vote.Type, element))
        {
            vote.SignOpen &= signOpen;
            return;
        }

        // 符号未知的整数访问可以并进已经确定符号的同宽整数，不能自己单独定型。
        if (SameIntegerWidth(vote.Type, element)
            && (vote.SignOpen || signOpen)
            && !(vote.SignOpen && signOpen))
        {
            if (vote.SignOpen)
            {
                vote.Type = element;
            }

            vote.SignOpen = false;
            return;
        }

        vote.Conflict = true;
    }

    private static bool SameIntegerWidth(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Integer a
        && right is TypeConstraint.Integer b
        && a.Width == b.Width
        && a.IsCharacter == b.IsCharacter;

    private static SemanticStatement RewriteStatement(
        SemanticStatement statement,
        AccessPathFacts facts,
        Dictionary<RootId, Vote> votes,
        IInstanceFieldLookup? sizes,
        IReadOnlyDictionary<int, Induction> induction,
        Counter folded)
    {
        var rewritten = SemanticExpressionRewrite.Statement(
            statement,
            expression => FoldLoad(expression, facts, votes, sizes, induction, folded));
        if (rewritten is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
            && TrySplitStore(store, out var value, out var destination, out var displacement)
            && TryTypedElement(facts, sizes, induction, destination, displacement, value.Type, out var typedTarget)
            && !(store.AccessWidth > 0
                && TargetSlotBytes(typedTarget.Type, sizes) is > 0 and var slotBytes
                && slotBytes < store.AccessWidth))
        {
            folded.Value++;
            return new SemanticStatement.Assign(typedTarget, value, store.Evidence);
        }

        if (rewritten is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } untyped
            && TryParseStore(untyped, out var untypedValue, out var untypedDestination, out var untypedOffset)
            && TryElementAccess(facts, votes, untypedDestination, untypedOffset, untypedValue.Type, untyped.AccessWidth, out var element, out var array, out var index))
        {
            folded.Value++;
            return new SemanticStatement.Assign(
                new SemanticExpression.ArrayElement(array, index, element, untyped.Evidence),
                untypedValue,
                untyped.Evidence);
        }

        return rewritten;
    }

    private static SemanticExpression FoldLoad(
        SemanticExpression expression,
        AccessPathFacts facts,
        Dictionary<RootId, Vote> votes,
        IInstanceFieldLookup? sizes,
        IReadOnlyDictionary<int, Induction> induction,
        Counter folded)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
            || !TryParseLoad(load, out var address, out var offset))
        {
            return expression;
        }

        if (TryTypedElement(facts, sizes, induction, address, load.Arguments.Length == 2 ? load.Arguments[1] : null, load.Type, out var typedTarget))
        {
            folded.Value++;
            return typedTarget;
        }

        if (TryLength(facts, votes, address, offset, load.Type, load.AccessWidth, out var length))
        {
            folded.Value++;
            return length;
        }

        if (TryElementAccess(facts, votes, address, offset, load.Type, load.AccessWidth, out var element, out var array, out var index))
        {
            folded.Value++;
            return new SemanticExpression.ArrayElement(array, index, element, load.Evidence);
        }

        return expression;
    }

    private static bool TryLength(
        AccessPathFacts facts,
        Dictionary<RootId, Vote> votes,
        SemanticExpression address,
        long offset,
        TypeConstraint access,
        int accessWidth,
        out SemanticExpression length)
    {
        length = null!;
        if (!IsLengthLoad(access, accessWidth)
            || !TrySum(address, facts, out var pieces, out var extra)
            || unchecked(extra + offset) != ManagedArrayType.LengthOffset
            || !TryRoot(pieces, out var id, out var root)
            || !votes.TryGetValue(id, out var vote)
            || vote.Type is null
            || !ManagedArrayType.TryCreate(vote.Type, out var arrayKey))
        {
            return false;
        }

        length = new SemanticExpression.Field(
            new FieldKey(arrayKey, "Length"),
            root,
            false,
            new TypeConstraint.Integer(32, Signedness.Signed, access.Evidence),
            access.Evidence);
        return true;
    }

    private static bool TryElementAccess(
        AccessPathFacts facts,
        Dictionary<RootId, Vote> votes,
        SemanticExpression address,
        long offset,
        TypeConstraint access,
        int accessWidth,
        out TypeConstraint element,
        out SemanticExpression array,
        out SemanticExpression index)
    {
        element = null!;
        array = null!;
        index = null!;
        if (!TrySum(address, facts, out var pieces, out var extra)
            || unchecked(extra + offset) != ManagedArrayType.VectorOffset
            || !TryRoot(pieces, out var id, out array)
            || !votes.TryGetValue(id, out var vote)
            || vote.Type is null)
        {
            return false;
        }

        var indexes = pieces.Where(piece => piece.Scale != 1 || piece.Root is null).ToArray();
        if (indexes.Length != 1 || indexes[0].Scale is not (1 or 2 or 4 or 8))
        {
            return false;
        }

        if (!TryElement(indexes[0].Scale, access, accessWidth, out var voted, out _)
            || voted is null
            || !Compatible(vote.Type, voted))
        {
            return false;
        }

        element = vote.Type;
        index = indexes[0].Node;
        return true;
    }

    private static bool Compatible(TypeConstraint decided, TypeConstraint access)
    {
        if (TypeConstraintShape.Same(decided, access))
        {
            return true;
        }

        return SameIntegerWidth(decided, access);
    }

    private static bool TryRoot(List<Piece> pieces, out RootId id, out SemanticExpression node)
    {
        id = default;
        node = null!;
        var roots = pieces.Where(piece => piece.Root is not null && piece.Scale == 1).ToArray();
        if (roots.Length != 1 || roots[0].Root is not { } found)
        {
            return false;
        }

        id = found;
        node = roots[0].Node;
        return true;
    }

    private static bool TryParseLoad(
        SemanticExpression.RuntimeIntrinsic load,
        out SemanticExpression address,
        out long offset)
    {
        address = null!;
        offset = 0;
        if (load.Arguments.Length is < 1 or > 2)
        {
            return false;
        }

        address = load.Arguments[0];
        return load.Arguments.Length == 1 || AccessPathFacts.TryInteger(load.Arguments[1], out offset);
    }

    private static bool TryParseStore(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression value,
        out SemanticExpression destination,
        out long offset)
    {
        value = null!;
        destination = null!;
        offset = 0;
        if (store.Arguments.Length is not (2 or 3))
        {
            return false;
        }

        value = store.Arguments[0];
        destination = store.Arguments[1];
        return store.Arguments.Length == 2 || AccessPathFacts.TryInteger(store.Arguments[2], out offset);
    }

    private static bool TrySum(
        SemanticExpression expression,
        AccessPathFacts facts,
        out List<Piece> pieces,
        out long offset)
    {
        pieces = [];
        offset = 0;
        if (!Decompose(expression, 1, facts, [], pieces, ref offset, 0))
        {
            return false;
        }

        pieces = Coalesce(pieces);
        return true;
    }

    /// <summary>同一指针被加上两次时系数合并。<c>(i&lt;&lt;1)+(i&lt;&lt;1)</c> 是步长 4，不是两个下标。</summary>
    private static List<Piece> Coalesce(List<Piece> pieces)
    {
        var scales = new Dictionary<RootId, (SemanticExpression Node, long Scale)>();
        var merged = new List<Piece>();
        foreach (var piece in pieces)
        {
            if (piece.Root is not { } id)
            {
                if (piece.Scale != 0)
                {
                    merged.Add(piece);
                }

                continue;
            }

            if (scales.TryGetValue(id, out var existing))
            {
                scales[id] = (existing.Node, unchecked(existing.Scale + piece.Scale));
            }
            else
            {
                scales[id] = (piece.Node, piece.Scale);
            }
        }

        foreach (var (id, (node, scale)) in scales)
        {
            if (scale != 0)
            {
                merged.Add(new Piece(id, node, scale));
            }
        }

        return merged;
    }

    private static bool Decompose(
        SemanticExpression expression,
        long factor,
        AccessPathFacts facts,
        HashSet<int> expanding,
        List<Piece> pieces,
        ref long offset,
        int depth)
    {
        if (depth > 32 || factor == 0)
        {
            return factor == 0;
        }

        switch (expression)
        {
            case SemanticExpression.Constant when AccessPathFacts.TryInteger(expression, out var value):
                offset = unchecked(offset + value * factor);
                return true;
            case SemanticExpression.Local local when expanding.Add(local.Id):
                var definition = facts.SingleDefinition(local.Id);
                var before = pieces.Count;
                var offsetBefore = offset;
                var expanded = definition is not null
                    && Decompose(definition, factor, facts, expanding, pieces, ref offset, depth + 1)
                    && LinearOnly(pieces, before);
                expanding.Remove(local.Id);
                if (!expanded)
                {
                    if (pieces.Count > before)
                    {
                        pieces.RemoveRange(before, pieces.Count - before);
                    }

                    offset = offsetBefore;
                    pieces.Add(new Piece(new RootId(false, local.Id), local, factor));
                }

                return true;
            case SemanticExpression.Local local:
                pieces.Add(new Piece(new RootId(false, local.Id), local, factor));
                return true;
            case SemanticExpression.Parameter parameter:
                pieces.Add(new Piece(new RootId(true, parameter.Index), parameter, factor));
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } add:
                return Decompose(add.Left, factor, facts, expanding, pieces, ref offset, depth + 1)
                    && Decompose(add.Right, factor, facts, expanding, pieces, ref offset, depth + 1);
            case SemanticExpression.Binary { Operator: "-" or "sub" } sub:
                return Decompose(sub.Left, factor, facts, expanding, pieces, ref offset, depth + 1)
                    && Decompose(sub.Right, unchecked(-factor), facts, expanding, pieces, ref offset, depth + 1);
            case SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
                when AccessPathFacts.TryInteger(shift.Right, out var amount) && amount is >= 0 and <= 16:
                return Decompose(shift.Left, unchecked(factor * (1L << (int)amount)), facts, expanding, pieces, ref offset, depth + 1);
            // sbfiz：(x << 32) >> s 是把 32 位下标符号扩展后再乘 2^(32-s)。下标取 x 本身。
            case SemanticExpression.Binary
            {
                Operator: ">>" or "lsr" or "asr",
                Left: SemanticExpression.Binary { Operator: "<<" or "lsl" } widened
            } narrow
                when AccessPathFacts.TryInteger(widened.Right, out var up) && up == 32
                    && AccessPathFacts.TryInteger(narrow.Right, out var down) && down is >= 16 and <= 32:
                return Decompose(
                    widened.Left,
                    unchecked(factor * (1L << (int)(32 - down))),
                    facts,
                    expanding,
                    pieces,
                    ref offset,
                    depth + 1);
            case SemanticExpression.Binary { Operator: "*" or "mul" } mul when AccessPathFacts.TryInteger(mul.Right, out var right):
                return Decompose(mul.Left, unchecked(factor * right), facts, expanding, pieces, ref offset, depth + 1);
            case SemanticExpression.Binary { Operator: "*" or "mul" } mul when AccessPathFacts.TryInteger(mul.Left, out var left):
                return Decompose(mul.Right, unchecked(factor * left), facts, expanding, pieces, ref offset, depth + 1);
            case SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } unary:
                return Decompose(unary.Operand, factor, facts, expanding, pieces, ref offset, depth + 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.sbfiz", Arguments: [var shifted, var shiftAmount, var width] }
                when AccessPathFacts.TryInteger(shiftAmount, out var bits) && bits is >= 0 and <= 16
                    && AccessPathFacts.TryInteger(width, out var kept) && kept == 32:
                return Decompose(shifted, unchecked(factor * (1L << (int)bits)), facts, expanding, pieces, ref offset, depth + 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 2 } loaded
                when TryFrameSlotRoot(loaded, facts, out var slotRoot):
                pieces.Add(new Piece(slotRoot, loaded, factor));
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments.Length: 2 } pointer:
                return Decompose(pointer.Arguments[0], factor, facts, expanding, pieces, ref offset, depth + 1)
                    && Decompose(pointer.Arguments[1], factor, facts, expanding, pieces, ref offset, depth + 1);
            default:
                pieces.Add(new Piece(null, expression, factor));
                return true;
        }
    }

    /// <summary>
    /// <c>load.unknown(sp, slot)</c> 读出的是槽里的对象，不是 sp 本身。
    /// 局部编号非负，槽键用负数，避免和 SSA 局部撞号。
    /// </summary>
    private static bool TryFrameSlotRoot(
        SemanticExpression.RuntimeIntrinsic load,
        AccessPathFacts facts,
        out RootId id)
    {
        id = default;
        if (!AccessPathFacts.TryInteger(load.Arguments[1], out var slot) || slot is < 0 or > 1_000_000)
        {
            return false;
        }

        var basis = load.Arguments[0];
        if (basis is SemanticExpression.Local local && facts.SingleDefinition(local.Id) is { } definition)
        {
            basis = definition;
        }

        if (!FramePointerAddressFolding.IsLostStackAllocation(basis))
        {
            return false;
        }

        id = new RootId(false, -1 - (int)slot);
        return true;
    }

    private static bool TrySplitStore(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression value,
        out SemanticExpression destination,
        out SemanticExpression? displacement)
    {
        value = null!;
        destination = null!;
        displacement = null;
        if (store.Arguments.Length is not (2 or 3))
        {
            return false;
        }

        value = store.Arguments[0];
        destination = store.Arguments[1];
        if (store.Arguments.Length == 3)
        {
            displacement = store.Arguments[2];
        }

        return true;
    }

    /// <summary>
    /// 地址里已经有一颗 <c>T[]</c>，其余全是整数线性式。
    /// <c>array + 32 + Σ coeff·term</c> 能被元素体积整除时，商就是下标。
    /// 类型是地址里带着的，不靠运行期 klass 再唯一一次。
    /// </summary>
    /// <summary>
    /// <c>p = p + sizeof(T)</c> 与 <c>i = i + 1</c> 锁在同一些块里时，<c>p</c> 就是 <c>sizeof(T) * i</c>。
    /// 步长来自赋值本身，元素体积来自地址里的 <c>T[]</c>，两边对得上才代入。
    /// 余数不是 0 时，只在元素值类型的字段表上有唯一同宽字段才写成 <c>arr[i].field</c>。
    /// </summary>
    private sealed class Induction
    {
        public SemanticExpression Counter { get; init; } = null!;

        public long Scale { get; init; }

        public long Constant { get; init; }

        public static Dictionary<int, Induction> Collect(SemanticMethod method)
        {
            var raw = new Dictionary<int, Raw>();
            foreach (var block in method.Blocks)
            {
                foreach (var statement in block.Statements)
                {
                    if (statement is not SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local local,
                            Value: var value
                        })
                    {
                        continue;
                    }

                    if (!raw.TryGetValue(local.Id, out var cursor))
                    {
                        cursor = new Raw { Node = local };
                        raw[local.Id] = cursor;
                    }

                    if (TrySelfStep(value, local.Id, out var step))
                    {
                        if (cursor.Step is { } previous && previous != step)
                        {
                            cursor.Bad = true;
                        }

                        cursor.Step = step;
                        cursor.StepBlocks.Add(block.Id);
                    }
                    else if (!ContainsLocal(value, local.Id) && AccessPathFacts.TryInteger(value, out var init))
                    {
                        if (cursor.Init is { } previous && previous != init)
                        {
                            cursor.Bad = true;
                        }

                        cursor.Init = init;
                    }
                    else
                    {
                        cursor.Bad = true;
                    }
                }
            }

            var paired = new Dictionary<int, Induction>();
            foreach (var (id, cursor) in raw)
            {
                if (cursor.Bad || cursor.Step is not { } step || step == 0 || cursor.Init is not { } init || cursor.Node is null)
                {
                    continue;
                }

                Raw? partner = null;
                var ambiguous = false;
                foreach (var (otherId, other) in raw)
                {
                    if (otherId == id
                        || other.Bad
                        || other.Step is not { } otherStep
                        || otherStep == 0
                        || other.Init is null
                        || other.Node is null
                        || step % otherStep != 0
                        || !other.StepBlocks.SetEquals(cursor.StepBlocks))
                    {
                        continue;
                    }

                    if (partner is null)
                    {
                        partner = other;
                    }
                    else if (other.Step == 1 && partner.Step != 1)
                    {
                        partner = other;
                    }
                    else if (partner.Step != 1 || other.Step == 1)
                    {
                        ambiguous = true;
                        break;
                    }
                }

                if (ambiguous || partner?.Step is not { } partnerStep || partner.Init is not { } partnerInit || partner.Node is null)
                {
                    continue;
                }

                var factor = step / partnerStep;
                paired[id] = new Induction
                {
                    Counter = partner.Node,
                    Scale = factor,
                    Constant = init - factor * partnerInit
                };
            }

            return paired;
        }

        private sealed class Raw
        {
            public SemanticExpression.Local? Node;
            public long? Init;
            public long? Step;
            public bool Bad;
            public HashSet<int> StepBlocks { get; } = [];
        }
    }

    private static bool TryTypedElement(
        AccessPathFacts facts,
        IInstanceFieldLookup? sizes,
        IReadOnlyDictionary<int, Induction> induction,
        SemanticExpression address,
        SemanticExpression? displacement,
        TypeConstraint value,
        out SemanticExpression target)
    {
        target = null!;
        if (!TrySum(address, facts, out var addressPieces, out var addressConstant))
        {
            return false;
        }

        if (TrySolve(facts, sizes, induction, addressPieces, addressConstant, displacement, value, out target))
        {
            return true;
        }

        // 第三路是下标而不是字节（步长不是 sizeof(T)，所以按字节加进去除不尽）。
        // 地址自己已经落在元素边界上时，把这一路加进下标。纯常量位移不算下标。
        return displacement is not null
            && !AccessPathFacts.TryInteger(displacement, out _)
            && TrySum(displacement, facts, out var indexPieces, out var indexConstant)
            && indexConstant == 0
            && indexPieces.Count > 0
            && indexPieces.All(piece => piece.Scale == 1)
            && TrySolve(facts, sizes, induction, addressPieces, addressConstant, displacement: null, value, out var without)
            && AttachIndex(without, indexPieces, value.Evidence, out target);
    }

    private static bool TrySolve(
        AccessPathFacts facts,
        IInstanceFieldLookup? sizes,
        IReadOnlyDictionary<int, Induction> induction,
        List<Piece> addressPieces,
        long addressConstant,
        SemanticExpression? displacement,
        TypeConstraint value,
        out SemanticExpression target)
    {
        target = null!;
        var pieces = addressPieces.ToList();
        var constant = addressConstant;
        if (displacement is not null)
        {
            if (AccessPathFacts.TryInteger(displacement, out var extra))
            {
                constant = unchecked(constant + extra);
            }
            else if (TrySum(displacement, facts, out var more, out var moreOffset))
            {
                pieces = Coalesce([.. pieces, .. more]);
                constant = unchecked(constant + moreOffset);
            }
            else
            {
                return false;
            }
        }

        var arrayAt = -1;
        for (var i = 0; i < pieces.Count; i++)
        {
            if (pieces[i].Scale != 1 || !ManagedArrayType.IsSingleDimensional(pieces[i].Node.Type))
            {
                continue;
            }

            if (arrayAt >= 0)
            {
                return false;
            }

            arrayAt = i;
        }

        if (arrayAt < 0
            || !ManagedArrayType.TryElement(pieces[arrayAt].Node.Type, out var element)
            || Stride(element, sizes) is not int stride
            || stride <= 0)
        {
            return false;
        }

        pieces = ApplyInduction(pieces, induction, ref constant);
        arrayAt = -1;
        for (var i = 0; i < pieces.Count; i++)
        {
            if (pieces[i].Scale == 1 && ManagedArrayType.IsSingleDimensional(pieces[i].Node.Type))
            {
                if (arrayAt >= 0)
                {
                    return false;
                }

                arrayAt = i;
            }
        }

        if (arrayAt < 0 || constant < ManagedArrayType.VectorOffset)
        {
            return false;
        }

        var relative = constant - ManagedArrayType.VectorOffset;
        SemanticExpression? built = Term(relative / stride, value.Evidence);
        for (var i = 0; i < pieces.Count; i++)
        {
            if (i == arrayAt)
            {
                continue;
            }

            if (pieces[i].Scale % stride != 0)
            {
                return false;
            }

            built = AddTerm(built, pieces[i].Node, pieces[i].Scale / stride, value.Evidence);
        }

        var fieldOffset = relative % stride;
        var index = built ?? new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, value.Evidence), value.Evidence);
        var slotType = SlotType(element, sizes);
        var slot = new SemanticExpression.ArrayElement(pieces[arrayAt].Node, index, slotType, value.Evidence);
        if (fieldOffset == 0)
        {
            if (!Fits(value, element))
            {
                return false;
            }

            target = slot;
            return true;
        }

        if (ManagedArrayType.KeyOf(element) is not { } elementKey
            || sizes?.FindInstanceField(elementKey, fieldOffset) is not { } field
            || !Fits(value, field.Type))
        {
            return false;
        }

        target = new SemanticExpression.Field(field.Key, slot, false, field.Type, value.Evidence);
        return true;
    }

    /// <summary>
    /// 定义里出现除不尽的运算（移位、调用）就停在这颗局部上，不把步长拆碎。
    /// 数组引用可以留下：它是基址，不是系数。但只留读出来的引用（字段、元素、局部）：
    /// 局部的定义是 <c>new T[n]</c> / 调用时，展开等于在每个访存点再分配一次，基址要停在那颗局部上。
    /// </summary>
    private static bool LinearOnly(List<Piece> pieces, int from)
    {
        for (var i = from; i < pieces.Count; i++)
        {
            if (pieces[i].Root is null
                && !(ManagedArrayType.IsSingleDimensional(pieces[i].Node.Type) && IsReadReference(pieces[i].Node)))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsReadReference(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsReadReference(receiver),
            SemanticExpression.ArrayElement element => IsReadReference(element.Array),
            _ => false
        };

    private static List<Piece> ApplyInduction(
        List<Piece> pieces,
        IReadOnlyDictionary<int, Induction> induction,
        ref long constant)
    {
        var rewritten = new List<Piece>(pieces.Count);
        foreach (var piece in pieces)
        {
            if (piece.Root is { Parameter: false } root
                && induction.TryGetValue(root.Id, out var affine))
            {
                constant = unchecked(constant + piece.Scale * affine.Constant);
                if (affine.Counter is SemanticExpression.Local counter)
                {
                    rewritten.Add(new Piece(new RootId(false, counter.Id), affine.Counter, unchecked(piece.Scale * affine.Scale)));
                    continue;
                }
            }

            rewritten.Add(piece);
        }

        return Coalesce(rewritten);
    }

    private static SemanticExpression? AddTerm(
        SemanticExpression? built,
        SemanticExpression node,
        long coefficient,
        Evidence.EvidenceSet evidence)
    {
        if (coefficient == 0)
        {
            return built;
        }

        var term = coefficient == 1
            ? node
            : new SemanticExpression.Binary(
                "*",
                node,
                new SemanticExpression.Constant(coefficient, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence),
                node.Type,
                evidence);
        return built is null
            ? term
            : new SemanticExpression.Binary("+", built, term, term.Type, evidence);
    }

    private static bool AttachIndex(
        SemanticExpression target,
        List<Piece> indexPieces,
        Evidence.EvidenceSet evidence,
        out SemanticExpression combined)
    {
        combined = target;
        SemanticExpression? extra = null;
        foreach (var piece in indexPieces)
        {
            extra = AddTerm(extra, piece.Node, piece.Scale, evidence);
        }

        if (extra is null)
        {
            return true;
        }

        switch (target)
        {
            // 往下标上再加一段是一维元素的事：T[,] 的两个下标各管一维，没有「线性下标」可加。
            case SemanticExpression.ArrayElement { Second: null } element:
                combined = element with { Index = CombineIndex(element.Index, extra, evidence) };
                return true;
            case SemanticExpression.Field { Receiver: SemanticExpression.ArrayElement { Second: null } element } field:
                combined = field with { Receiver = element with { Index = CombineIndex(element.Index, extra, evidence) } };
                return true;
            default:
                return false;
        }
    }

    private static SemanticExpression CombineIndex(
        SemanticExpression index,
        SemanticExpression extra,
        Evidence.EvidenceSet evidence) =>
        index is SemanticExpression.Constant constant && AccessPathFacts.TryInteger(constant, out var value) && value == 0
            ? extra
            : AddTerm(index, extra, 1, evidence)!;

    private static TypeConstraint SlotType(TypeConstraint element, IInstanceFieldLookup? sizes)
    {
        if (element is TypeConstraint.ManagedReference { Type: { } key } && sizes?.IsValueType(key) == true)
        {
            return new TypeConstraint.ManagedValue(key, element.Evidence);
        }

        return element;
    }

    private static bool TrySelfStep(SemanticExpression value, int local, out long step)
    {
        step = 0;
        if (value is SemanticExpression.Binary { Operator: "+" or "add" } add)
        {
            if (add.Left is SemanticExpression.Local left && left.Id == local && AccessPathFacts.TryInteger(add.Right, out step))
            {
                return step != 0;
            }

            if (add.Right is SemanticExpression.Local right && right.Id == local && AccessPathFacts.TryInteger(add.Left, out step))
            {
                return step != 0;
            }
        }

        if (value is SemanticExpression.Binary { Operator: "-" or "sub" } sub
            && sub.Left is SemanticExpression.Local self && self.Id == local
            && AccessPathFacts.TryInteger(sub.Right, out var subtracted))
        {
            step = -subtracted;
            return step != 0;
        }

        return false;
    }

    private static bool ContainsLocal(SemanticExpression expression, int local)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is SemanticExpression.Local found && found.Id == local)
            {
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression? Term(long coefficient, Evidence.EvidenceSet evidence) =>
        coefficient == 0
            ? null
            : new SemanticExpression.Constant(coefficient, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence);

    private static int? Stride(TypeConstraint element, IInstanceFieldLookup? sizes)
    {
        switch (element)
        {
            case TypeConstraint.Integer integer when integer.Width is 8 or 16 or 32 or 64:
                return integer.Width / 8;
            case TypeConstraint.Float floating when floating.Width is 32 or 64:
                return floating.Width / 8;
            case TypeConstraint.ManagedValue value:
                return sizes?.UnboxedInstanceSize(value.Type);
            case TypeConstraint.ManagedReference { Type: { } key }:
                if (sizes?.IsValueType(key) == true)
                {
                    return sizes.UnboxedInstanceSize(key);
                }

                return sizes?.IsValueType(key) == false ? 8 : null;
            default:
                return null;
        }
    }

    private static bool Fits(TypeConstraint value, TypeConstraint element)
    {
        if (TypeConstraintShape.Same(value, element) || SameIntegerWidth(value, element))
        {
            return true;
        }

        var left = ManagedArrayType.KeyOf(value);
        var right = ManagedArrayType.KeyOf(element);
        return left is { } leftKey && right is { } rightKey && AccessPathFacts.SameType(leftKey, rightKey);
    }
}
