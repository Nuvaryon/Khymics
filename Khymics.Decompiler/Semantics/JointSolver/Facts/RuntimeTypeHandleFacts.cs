using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>Type identity is invariant through copies and Class::InitFromCodegen.
/// This fact never substitutes an expression or moves initialization.</summary>
internal sealed class RuntimeTypeHandleFacts(
    SemanticMethod method,
    IReadOnlyDictionary<int, ImmutableArray<SemanticExpression>> definitions,
    long pointerSize)
{
    private HashSet<int>? _invalid;
    private readonly HashSet<int> _checked = [];

    internal static SemanticExpression? InitializedClass(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Operation: RuntimeOperation.TypeInit, Arguments: [var klass], StructureReturn: null,
            IsSlotAddress: false, CallsResolvedMethod: false, IsTailCall: false,
            Type: TypeConstraint.Unknown or TypeConstraint.NativePointer or TypeConstraint.Integer { Width: 32 or 64 }
        } ? klass : null;

    // A cycle needs a real source. Every path to a read must supply a definition, and
    // a conflicting value anywhere in the dependency graph invalidates the identity.
    internal TypeKey? Resolve(SemanticExpression expression)
    {
        TypeKey? known = null;
        var seen = new HashSet<int>();
        var pending = new Stack<SemanticExpression>();
        pending.Push(expression);
        while (pending.TryPop(out var value))
        {
            switch (value)
            {
                case SemanticExpression.Local local:
                    if (!seen.Add(local.Id)) continue;
                    if (!definitions.TryGetValue(local.Id, out var sources) || sources.IsDefaultOrEmpty) return null;
                    foreach (var source in sources) pending.Push(source);
                    continue;
                case SemanticExpression.Unary { Operator: "copy" or "cast", Operand: var operand }
                    when IsHandleWidth(value.Type):
                    pending.Push(operand);
                    continue;
                case SemanticExpression.RuntimeIntrinsic token when InitializedClass(token) is { } klass
                    && IsHandleWidth(token.Type):
                    pending.Push(klass);
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Operation: null, IsSlotAddress: false,
                        StructureReturn: null, CallsResolvedMethod: false, IsTailCall: false } metadata
                    when FactDbVirtualDispatchResolver.TryParseTypeUsageName(metadata.Name, out var assembly, out var fullName)
                        && FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is { } parsed:
                    var type = RuntimeHelperCallFolding.RefineTypeInfo(parsed, metadata.Type);
                    if (known is { } previous && previous != type) return null;
                    known = type;
                    continue;
                default:
                    return null;
            }
        }
        if (known is null || seen.Count == 0) return known;
        _invalid ??= InvalidLocals();
        if (_invalid.Overlaps(seen)) return null;
        seen.ExceptWith(_checked);
        if (seen.Count == 0) return known;
        var missing = SemanticDefUse.ReadBeforeDefinition(method, seen);
        _checked.UnionWith(seen);
        _invalid.UnionWith(missing);
        return missing.Count == 0 ? known : null;
    }

    private bool IsHandleWidth(TypeConstraint type) =>
        type is TypeConstraint.Unknown or TypeConstraint.NativePointer
        || type is TypeConstraint.Integer integer && integer.Width == pointerSize * 8;

    private HashSet<int> InvalidLocals()
    {
        var invalid = SemanticDefinitions.ByRefArguments(method);
        invalid.UnionWith(SemanticDefinitions.PartiallyWritten(method));
        foreach (var lambda in method.Blocks.SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Lambda>())
            foreach (var assignment in lambda.BodyStatements.OfType<SemanticStatement.Assign>())
                if (assignment.Target is SemanticExpression.Local local) invalid.Add(local.Id);
        return invalid;
    }
}
