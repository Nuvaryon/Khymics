using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Semantics;

public readonly record struct SizeOfTypeFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把还挂着的 <c>il2cpp_codegen_sizeof</c> 收成 <c>sizeof(T)</c>。
///
/// 2022+ 是 <c>klass-&gt;stack_slot_size</c>；2021 是
/// <c>instance_size - sizeof(Il2CppObject)</c>。位移来自画像，
/// 2020 没有 <c>stack_slot_size</c> 时只认减过头的 instance_size。
/// 源码里开放 T 的体积就是 <c>sizeof(T)</c>，不是
/// <c>load.unknown(typeof(T), 252)</c>。
/// </summary>
public static class SizeOfTypeFolding
{
    public static SizeOfTypeFoldingResult Apply(
        SemanticMethod method,
        IStaticFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null
            || lookup.ClassStackSlotSizeDisplacement is not > 0
                && lookup.ClassInstanceSizeDisplacement is not > 0)
        {
            return new SizeOfTypeFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        // klass 常先放进局部（`x8 = metadata.type::T(); load(x8, stack_slot_size)`）：顺着只赋值一次的局部看。
        var definitions = SemanticDefinitions.Collect(method);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => Fold(expression, lookup, definitions, ref folded));
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new SizeOfTypeFoldingResult(method, 0)
            : new SizeOfTypeFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticExpression Fold(
        SemanticExpression expression,
        IStaticFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (!TrySizeofType(expression, lookup, definitions, out var type))
        {
            return expression;
        }

        folded++;
        return new SemanticExpression.RuntimeIntrinsic(
            "sizeof",
            [type],
            new TypeConstraint.Integer(32, Signedness.Unsigned, expression.Evidence),
            expression.Evidence);
    }

    private static bool TrySizeofType(
        SemanticExpression expression,
        IStaticFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression type)
    {
        type = default!;
        if (expression is SemanticExpression.Binary { Operator: "-" } subtract
            && lookup.ObjectHeaderSize is { } header
            && header > 0
            && SemanticConstants.TryInt64(subtract.Right, out var right)
            && right == header
            && IsClassWord(subtract.Left, lookup.ClassInstanceSizeDisplacement, definitions, out type))
        {
            return true;
        }

        return IsClassWord(expression, lookup.ClassStackSlotSizeDisplacement, definitions, out type);
    }

    private static bool IsClassWord(
        SemanticExpression expression,
        long? offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression type)
    {
        type = default!;
        if (offset is not { } displacement || displacement <= 0)
        {
            return false;
        }

        return expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            && SemanticConstants.TryInt64(load.Arguments[1], out var seen)
            && seen == displacement
            && IsTypeInfo(load.Arguments[0], definitions, out type);
    }

    private static bool IsTypeInfo(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions, out SemanticExpression type)
    {
        type = default!;
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            current = SemanticDefinitions.Deref(current, definitions);
            if (current is SemanticExpression.RuntimeIntrinsic intrinsic
                && (intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
                    || intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                    || FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                        intrinsic.Name,
                        out _,
                        out _)))
            {
                type = current;
                return true;
            }

            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } load)
            {
                return false;
            }

            current = load.Arguments[0];
        }

        return false;
    }
}
