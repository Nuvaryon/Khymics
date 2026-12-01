using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class RuntimeHelperCallFolding
{
    private static readonly TypeKey ExactTypeObject = new("mscorlib.dll", "System", "Object");

    private static readonly TypeKey ExactTypeSystemType = new("mscorlib.dll", "System", "Type");

    /// <summary>
    /// 对象头比类型：<c>o-&gt;klass == T</c>。Il2CppObject 的位移 0 就是 klass，类的 usage 就是那个 Il2CppClass*，
    /// klass 与运行时类型一一对应，所以这次指针比较就是 <c>o.GetType() == typeof(T)</c>（o 为空时两边都在读对象头时抛）。
    /// 密封类的 isinst、catch 过滤的内联快路径都是它（<c>firstDS4 is DualShock4Extension</c>、<c>exception is ThreadAbortException</c>），
    /// 以前留成 <c>(object)load.unknown(o) == (object)typeof(T)</c>。两个对象头互比（<c>a-&gt;klass == b-&gt;klass</c>）同理。
    /// 要排在类检查与密封强转的抛出识别（它们按 klass 读认形状）都跑完之后。
    /// </summary>
    public static SemanticMethod FoldExactTypeTests(SemanticMethod method, IInstanceFieldLookup? layout)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => ExactTypeTest(expression, definitions, layout) ?? expression);
                if (ReferenceEquals(next, statement))
                {
                    continue;
                }

                statements ??= block.Statements.ToBuilder();
                statements[index] = next;
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression? ExactTypeTest(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? layout)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" } binary)
        {
            return null;
        }

        var left = PeelExactTypeOperand(binary.Left);
        var right = PeelExactTypeOperand(binary.Right);
        var leftOwner = KlassOwner(left, definitions, layout);
        var rightOwner = KlassOwner(right, definitions, layout);
        if (leftOwner is null && rightOwner is null)
        {
            return null;
        }

        var leftSide = leftOwner is { } l ? GetTypeCall(l, binary.Evidence) : IsTypeUsage(left, definitions) ? left : null;
        var rightSide = rightOwner is { } r ? GetTypeCall(r, binary.Evidence) : IsTypeUsage(right, definitions) ? right : null;
        return leftSide is null || rightSide is null
            ? null
            : binary with { Left = leftSide, Right = rightSide };
    }

    /// <summary>比较两边常被包上 <c>(object)</c> / 宽度转换：指针比较与它们无关。</summary>
    private static SemanticExpression PeelExactTypeOperand(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    /// <summary>读的是哪个托管对象的对象头（无位移的指针宽读，对象是引用类型的实例）；不是返回 null。</summary>
    private static SemanticExpression? KlassOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? layout)
    {
        var read = SemanticDefinitions.Deref(expression, definitions);
        if (read is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                AccessWidth: 0 or 8,
                Arguments: var arguments
            })
        {
            return null;
        }

        SemanticExpression owner;
        if (arguments is [var single])
        {
            owner = single;
        }
        else if (arguments is [var basis, var offset]
            && SemanticConstants.TryInt64(offset, out var at)
            && at == 0)
        {
            owner = basis;
        }
        else
        {
            return null;
        }

        var ownerDefinition = SemanticDefinitions.Deref(owner, definitions);
        if (ownerDefinition is SemanticExpression.RuntimeIntrinsic { Name: { } name }
            && (name.StartsWith("metadata.type:", StringComparison.Ordinal) || name.StartsWith("typeof:", StringComparison.Ordinal)))
        {
            return null;
        }

        var ownerType = owner.Type is TypeConstraint.ManagedReference
            ? owner.Type
            : ownerDefinition.Type;
        return ownerType is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key }
            && layout?.IsValueType(key) != true
                ? owner
                : null;
    }

    private static bool IsTypeUsage(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        expression.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Type" } }
        || SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.RuntimeIntrinsic { Name: { } name }
            && (name.StartsWith("metadata.type:", StringComparison.Ordinal) || name.StartsWith("typeof:", StringComparison.Ordinal));

    private static SemanticExpression.Call GetTypeCall(SemanticExpression owner, Evidence.EvidenceSet evidence) =>
        new(
            new MethodKey(ExactTypeObject, "GetType"),
            "GetType",
            owner,
            [],
            CallDispatch.Direct,
            new TypeConstraint.ManagedReference(ExactTypeSystemType, evidence),
            evidence);
}
