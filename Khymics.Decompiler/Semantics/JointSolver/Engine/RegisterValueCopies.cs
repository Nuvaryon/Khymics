using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics.JointSolver;

// Adjacent stores may copy a register-sized struct in either order. Prove that source
// and destination agree byte for byte, including any padding, before folding the stores.
internal static class RegisterValueCopies
{
    public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method, IInstanceFieldLookup fields, int pointerSize)
    {
        if (pointerSize != 8)
        {
            return (method, 0);
        }

        Dictionary<int, SemanticExpression>? definitions = null;
        SemanticValueStability? stability = null;
        Dictionary<int, SemanticBlock>? rewritten = null;
        var count = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            ImmutableArray<SemanticStatement>.Builder? edited = null;
            for (var i = 0; i + 1 < statements.Length; i++)
            {
                if (statements[i + 1] is not SemanticStatement.StoreIntrinsic
                    || !TryPiece(statements[i], out var head))
                {
                    continue;
                }

                definitions ??= SemanticDefinitions.Collect(method);
                stability ??= new SemanticValueStability(method);
                var stable = stability.MemoryCheckedAddressDefinitionsAt(definitions, block.Id, i);
                var address = AddressForm.Of(head.Base, stable, pointerSize).Offset(head.Offset - head.Start);
                if (!address.TrySingleBase(out _, out var owner, out var offset)
                    || owner is not (SemanticExpression.Local or SemanticExpression.Parameter)
                    || owner.Type is not TypeConstraint.ManagedReference { Type: { } type }
                    || fields.UnboxedInstanceSize(head.Type, method.Method.DeclaringType) is not (> 1 and <= 8 and var size)
                    || fields.FindInstanceField(type, offset, method.Method.DeclaringType) is not { Type: TypeConstraint.ManagedValue { Type: var target } }
                    || target != head.Type
                    || offset < 0 || offset > long.MaxValue - size
                    || fields.InstanceFieldsAt(type, offset, method.Method.DeclaringType).Count > 1
                    || HasInteriorField(fields, type, offset, size, method.Method.DeclaringType))
                {
                    continue;
                }

                var fullMask = (1 << size) - 1;
                var mask = head.Mask;
                var evidence = head.Store.Evidence;
                for (var next = i + 1; next < statements.Length && TryPiece(statements[next], out var piece); next++)
                {
                    if (head.Type != piece.Type || !SemanticDefinitions.StructurallyEqual(head.Source, piece.Source)
                        || !SemanticDefinitions.StructurallyEqual(head.Base, piece.Base)
                        || head.Offset - head.Start != piece.Offset - piece.Start || (mask & piece.Mask) != 0)
                    {
                        break;
                    }

                    mask |= piece.Mask;
                    evidence = evidence.Union(piece.Store.Evidence);
                    if (mask != fullMask)
                    {
                        continue;
                    }

                    var targetField = InstanceOffsetFields.Resolve(type, offset, owner, fields, method.Method.DeclaringType, evidence);
                    if (targetField?.Type is not TypeConstraint.ManagedValue { Type: var valueType } || valueType != head.Type)
                    {
                        break;
                    }

                    edited ??= statements.ToBuilder();
                    var pos = i - (statements.Length - edited.Count);
                    edited[pos] = new SemanticStatement.Assign(targetField, head.Source, evidence);
                    edited.RemoveRange(pos + 1, next - i);
                    i = next;
                    count++;
                    break;
                }
            }

            if (edited is not null)
            {
                rewritten ??= new();
                rewritten[block.Id] = block with { Statements = edited.ToImmutable() };
            }
        }

        return rewritten is null
            ? (method, 0)
            : (SemanticReachability.WithBlocks(method, method.Blocks.Select(b => rewritten.GetValueOrDefault(b.Id, b))), count);
    }

    private static bool HasInteriorField(IInstanceFieldLookup fields, TypeKey owner, long offset, int size, TypeKey context)
    {
        for (var i = 1; i < size; i++)
        {
            if (fields.FindInstanceField(owner, offset + i, context) is not null
                || fields.InstanceFieldsAt(owner, offset + i, context).Count > 0)
            {
                return true;
            }
        }

        return false;
    }

    private readonly record struct Piece(SemanticStatement.StoreIntrinsic Store, SemanticExpression Source,
        TypeKey Type, SemanticExpression Base, long Offset, int Start)
    {
        public int Mask => ((1 << Store.AccessWidth) - 1) << Start;
    }

    private static bool TryPiece(SemanticStatement statement, out Piece piece)
    {
        piece = default;
        if (statement is not SemanticStatement.StoreIntrinsic
            { Name: "store.unknown", ValueCount: 1, AccessWidth: > 0 and < 8, ZeroFrom: 0,
                Arguments: [var source, var basis, var displacement] } store
            || basis is not (SemanticExpression.Local or SemanticExpression.Parameter)
            || !SemanticConstants.TryInt64(displacement, out var offset))
        {
            return false;
        }

        var start = 0;
        if (source is SemanticExpression.Binary { Operator: ">>u", Left: var word, Right: var shift } shifted)
        {
            if (!SemanticConstants.TryInt64(shift, out var bits) || bits is <= 0 or >= 64 || bits % 8 != 0
                || shifted.Type is not TypeConstraint.Integer { Width: 64 })
            {
                return false;
            }

            start = (int)(bits / 8);
            source = word;
        }

        if (start + store.AccessWidth > 8 || offset < long.MinValue + start
            || source is not (SemanticExpression.Parameter or SemanticExpression.Local)
            || source.Type is not TypeConstraint.ManagedValue { Type: { } key })
        {
            return false;
        }

        piece = new Piece(store, source, key, basis, offset, start);
        return true;
    }
}
