using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using E = Khymics.Decompiler.Ir.SemanticExpression;

namespace Khymics.Decompiler.Emit;

public sealed record RuntimeDelegateProof(
    string Owner, uint Member, uint Invoke, uint Begin, uint End, string Operation, ulong Target, string Profile);

public sealed record RuntimeDelegateDeclaration(DelegateDeclarationSyntax Declaration, RuntimeDelegateProof Proof,
    MemberDeclarationSyntax Root, string Namespace)
{
    public static RuntimeDelegateDeclaration? Recover(StructuredMethod method, FactDbSemanticAdapters facts)
    {
        if (method.IsStatic || method.Method.Name is not ("BeginInvoke" or "EndInvoke")
            || method.EdgeCoverage is not { IsComplete: true }
            || UnreachableBlockCensus.Of(method).Total != 0
            || method.Diagnostics.Any(d => d.Severity == Model.DiagnosticSeverity.Error)
            || facts.RuntimeDelegate(method.Method) is not { } signature
            || signature.Owner.Visibility is not int visibility
            || signature.Member.ParameterTypeIndices.Length != method.Parameters.Length
            || !TypeConstraintShape.Same(facts.TypeFromIndex(signature.Member.ReturnTypeIndex!.Value), method.ReturnType))
            return null;
        for (var i = 0; i < method.Parameters.Length; i++)
        {
            if (method.Parameters[i].Index != i
                || !TypeConstraintShape.Same(facts.TypeFromIndex(signature.Member.ParameterTypeIndices[i]), method.Parameters[i].Type))
                return null;
        }

        if (Protocol(method) is not { Operation: { } op } call
            || call.Name != op.IntrinsicName()
            || !TryVerifyDelegateForwarderTarget(call, op, method.Method.Token, facts, out var target, out var profile))
            return null;

        var invoke = signature.Invoke;
        var parameters = invoke.ParameterTypeIndices.Select((type, i) =>
            SyntaxFactory.Parameter(SyntaxFactory.Identifier(CSharpNames.Identifier(invoke.ParameterNames[i], $"arg{i}")))
                .WithType(CSharpTypeRenderer.RenderStorage(facts.TypeFromIndex(type)))).ToArray();
        if (parameters.Select(p => p.Identifier.ValueText).Distinct().Count() != parameters.Length)
            return null;
        var declaration = SyntaxFactory.DelegateDeclaration(
                CSharpTypeRenderer.Render(facts.TypeFromIndex(invoke.ReturnTypeIndex!.Value)),
                CSharpNames.Identifier(signature.Owner.Name, "Delegate"))
            .WithModifiers(SyntaxFactory.TokenList(CSharpTypeShellEmitter.TypeAccessibility(
                visibility, signature.Owner.DeclaringTypeIndex.HasValue)))
            .AddParameterListParameters(parameters);
        var enclosing = signature.Owner;
        var name = enclosing.Name;
        MemberDeclarationSyntax root = declaration;
        var seen = new HashSet<int>();
        while (enclosing.DeclaringTypeIndex is int index)
        {
            if (!seen.Add(index) || facts.RuntimeDelegateParent(index) is not
                { IsInterfaceFlag: false, IsValueTypeFlag: false, Visibility: int outerVisibility } outer)
                return null;
            enclosing = outer;
            name = outer.Name + "+" + name;
            root = SyntaxFactory.ClassDeclaration(CSharpNames.Identifier(outer.Name, "Owner"))
                .WithModifiers(SyntaxFactory.TokenList(CSharpTypeShellEmitter.TypeAccessibility(
                    outerVisibility, outer.DeclaringTypeIndex.HasValue)))
                .AddModifiers(SyntaxFactory.Token(SyntaxKind.PartialKeyword))
                .AddMembers(root);
        }
        if (!string.IsNullOrEmpty(enclosing.Namespace))
            name = enclosing.Namespace + "." + name;
        return new(declaration, new(name, method.Method.Token!.Value, invoke.Token!.Value,
            signature.BeginToken, signature.EndToken, op.CanonicalName(), target, profile), root, enclosing.Namespace);
    }

    public static string[] VerifiedPairs(IEnumerable<RuntimeDelegateDeclaration> declarations, Compilation? compilation)
    {
        if (compilation is null) return [];
        return declarations.GroupBy(d => d.Proof.Owner).Where(group =>
        {
            var members = group.OrderBy(d => d.Proof.Operation, StringComparer.Ordinal).ToArray();
            return members is [var first, var second]
                && first.Proof.Operation == RuntimeOperation.DelegateBeginInvoke.CanonicalName()
                && second.Proof.Operation == RuntimeOperation.DelegateEndInvoke.CanonicalName()
                && first.Proof.Member == first.Proof.Begin && second.Proof.Member == second.Proof.End
                && first.Proof.Invoke == second.Proof.Invoke && first.Proof.Begin == second.Proof.Begin
                && first.Proof.End == second.Proof.End && first.Proof.Profile == second.Proof.Profile
                && first.Proof.Target != second.Proof.Target
                && SyntaxFactory.AreEquivalent(first.Declaration, second.Declaration)
                && first.Matches(compilation);
        }).Select(group => group.Key).Order(StringComparer.Ordinal).ToArray();
    }

    private bool Matches(Compilation compilation)
    {
        var symbol = compilation.Assembly.GetTypeByMetadataName(Proof.Owner);
        if (symbol is not { TypeKind: TypeKind.Delegate, DelegateInvokeMethod: { } invoke }
            || !symbol.Locations.Any(location => location.IsInSource)
            || invoke.Parameters.Length != Declaration.ParameterList.Parameters.Count
            || !Match(invoke.ReturnType, Declaration.ReturnType))
            return false;
        for (var i = 0; i < invoke.Parameters.Length; i++)
        {
            var actual = invoke.Parameters[i];
            if (actual.RefKind != RefKind.None || !Match(actual.Type, Declaration.ParameterList.Parameters[i].Type))
                return false;
        }
        return true;

        static bool Match(ITypeSymbol actual, TypeSyntax? expected) =>
            actual.TypeKind != TypeKind.Error && expected is not null
            && SyntaxFactory.AreEquivalent(
                SyntaxFactory.ParseTypeName(actual.ToDisplayString(SymbolDisplayFormat.FullyQualifiedFormat)
                    .Replace("global::", string.Empty, StringComparison.Ordinal)),
                SyntaxFactory.ParseTypeName(expected.ToString().Replace("global::", string.Empty, StringComparison.Ordinal)));
    }

    // There must be exactly one externally visible effect. The CLR supplies
    // that effect through the generated BeginInvoke/EndInvoke pair.
    internal static E.RuntimeIntrinsic? Protocol(StructuredMethod method)
    {
        var steps = method.Body.Statements;
        var args = method.Parameters;
        if (method.Method.Name == "BeginInvoke")
        {
            if (args.Length < 2 || steps is not [StructuredStatement.Semantic
                { Statement: SemanticStatement.Return { Value: E.RuntimeIntrinsic
                    { Operation: RuntimeOperation.DelegateBeginInvoke,
                      Arguments: [E.Parameter { Index: -1, Type: TypeConstraint.ManagedReference { Type: var owner } },
                        E.NewArray { Rank: 1, ElementType: { Namespace: "System", Name: "Object" } element } buffer,
                        var callback, var state] } begin } }]
                || owner != method.Method.DeclaringType || !TypeKey.IsCoreLibAssembly(element.Assembly)
                || !TypeConstraintShape.Same(begin.Type, method.ReturnType)
                || buffer.Length is not E.Constant || !SemanticConstants.TryInt64(buffer.Length, out var length)
                || length != args.Length - 1 || !buffer.RawByteElements.IsDefaultOrEmpty
                || buffer.Elements.Length != length || buffer.Elements[^1] is not E.Constant { Value: null }
                || !Matches(callback, args[^2]) || !Matches(state, args[^1]))
                return null;
            for (var i = 0; i < args.Length - 2; i++)
                if (!Matches(buffer.Elements[i], args[i])) return null;
            return begin;
        }
        if (method.Method.Name != "EndInvoke" || args is not [var result])
            return null;
        var isVoid = method.ReturnType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } };
        var value = steps switch
        {
            [StructuredStatement.Semantic { Statement: SemanticStatement.Expression expr },
             StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }] when isVoid => expr.Value,
            [StructuredStatement.Semantic { Statement: SemanticStatement.Return
                { Value: E.Unary { Operator: "cast" } cast } }]
                when !isVoid && TypeConstraintShape.Same(cast.Type, method.ReturnType) => cast.Operand,
            _ => null
        };
        return value is E.RuntimeIntrinsic { Operation: RuntimeOperation.DelegateEndInvoke,
            Arguments: [var input, E.Constant { Value: null, Type: TypeConstraint.NativePointer }] } end
            && Matches(input, result) ? end : null;

        static bool Matches(E actual, E.Parameter expected) =>
            (actual is E.Unary { Operator: "box", Operand: var unboxed } && expected.Type is not TypeConstraint.ManagedReference
                ? unboxed
                : actual) is E.Parameter p
            && p.Index == expected.Index
            && TypeConstraintShape.Same(p.Type, expected.Type);
    }

    private static bool TryVerifyDelegateForwarderTarget(
        E.RuntimeIntrinsic call,
        RuntimeOperation op,
        uint? methodToken,
        FactDbSemanticAdapters facts,
        out ulong target,
        out string profile)
    {
        target = 0;
        profile = string.Empty;
        if (call.DirectCallSite is { } site)
        {
            if (((IRuntimeDelegateLookup)facts).DelegateForwarder(site.Target, op) is not { UnityProfile: { Length: > 0 } siteProfile } verified
                || !call.Evidence.Items.Contains(verified with { MetadataToken = methodToken })
                || call.Evidence.Items.Where(e => e.RuleId == "call.target").ToArray() is not
                    [{ Confidence: EvidenceConfidence.Fact, SourceKind: EvidenceSourceKind.Instruction, AddressStart: { } instrTarget }]
                || instrTarget != site.Target)
            {
                return false;
            }

            target = site.Target;
            profile = siteProfile;
            return true;
        }

        // HelperWrapperBinder 在降层期已将 `il2cpp_codegen_delegate_begin_invoke` / `end_invoke` 锚定为具名 RuntimeIntrinsic 时，
        // 调用证据中直接持有该 helper 目标地址事实，仍须经 `DelegateForwarder` 核验其为合法运行时转发桩。
        var expectedRule = op switch
        {
            RuntimeOperation.DelegateBeginInvoke => "helper.delegate-begin-invoke",
            RuntimeOperation.DelegateEndInvoke => "helper.delegate-end-invoke",
            _ => null
        };
        if (expectedRule is null
            || call.Evidence.Items.Where(e => e.RuleId == expectedRule && e.Confidence == EvidenceConfidence.Fact).ToArray() is not
                [{ AddressStart: > 0 and var helperTarget }]
            || ((IRuntimeDelegateLookup)facts).DelegateForwarder(helperTarget, op) is not { UnityProfile: { Length: > 0 } helperProfile })
        {
            return false;
        }

        target = helperTarget;
        profile = helperProfile;
        return true;
    }
}
