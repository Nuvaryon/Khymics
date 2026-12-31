using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义方法的完整遍历工具：递归展开外层基本块与所有 <see cref="SemanticExpression.Lambda"/>
/// 直线体 / 块图（<see cref="SemanticExpression.Lambda.Graph"/>），供各趟收集赋值、写键与取地址局部时复用。
/// </summary>
internal static class SemanticMethodWalk
{
    public static IEnumerable<SemanticStatement> AllStatements(SemanticMethod method) =>
        StatementsWithScope(method).Select(item => item.Statement);

    /// <summary>块图的 return 只受本图签名约束。直线 lambda 不保留签名，此时 Scope 为空。</summary>
    public static IEnumerable<(SemanticStatement Statement, SemanticMethod? Scope)> StatementsWithScope(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pending = new Stack<(SemanticStatement Statement, SemanticMethod? Scope)>();
        for (var b = method.Blocks.Count - 1; b >= 0; b--)
        {
            var block = method.Blocks[b];
            for (var s = block.Statements.Length - 1; s >= 0; s--)
            {
                pending.Push((block.Statements[s], method));
            }
        }

        while (pending.Count > 0)
        {
            var item = pending.Pop();
            yield return item;
            // 内层 lambda 在出栈时展开一次，避免多重嵌套体沿每层父语句重复入栈。
            List<(SemanticStatement, SemanticMethod?)>? nested = null;
            foreach (var expr in SemanticExpressionWalk.Evaluated(item.Statement))
            {
                if (expr is SemanticExpression.Lambda lambda)
                {
                    nested ??= [];
                    foreach (var statement in lambda.BodyStatements)
                    {
                        nested.Add((statement, lambda.Graph));
                    }
                }
            }

            if (nested is null)
            {
                continue;
            }

            for (var i = nested.Count - 1; i >= 0; i--)
            {
                pending.Push(nested[i]);
            }
        }
    }

    public static IEnumerable<SemanticExpression> AllExpressions(SemanticMethod method) =>
        method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All);

    public static bool IsAddressTakenUnary(SemanticExpression.Unary unary) =>
        unary.Operator.Contains("addr", StringComparison.OrdinalIgnoreCase)
        || unary.Operator is "&" or "ref" or "out";

    public static bool IsPointerAdd(string? name) =>
        name is "ptr.add" or "arm64.add";

    public static bool IsPointerSubtract(string? name) =>
        name is "ptr.subtract" or "ptr.sub" or "arm64.sub";

    public static bool IsWritebackIntrinsic(string? name) =>
        name is "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback";

    public static HashSet<int> CollectAddressTakenLocals(SemanticMethod method)
    {
        var locals = new HashSet<int>();
        CollectAddressTakenLocals(method, locals);
        return locals;
    }

    public static void CollectAddressTakenLocals(SemanticMethod method, HashSet<int> locals)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(locals);
        locals.UnionWith(SemanticDefinitions.ByRefArguments(method));
        foreach (var statement in AllStatements(method))
        {
            CollectAddressTakenInStatement(statement, locals);
        }
    }

    public static void CollectAddressTakenInStatement(SemanticStatement statement, HashSet<int> locals)
    {
        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            switch (expr)
            {
                case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed }:
                    locals.Add(addressed.Id);
                    break;
                case SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary
                    when IsAddressTakenUnary(unary):
                    locals.Add(operand.Id);
                    break;
            }
        }
    }
}

/// <summary>
/// 跨 M4c 各趟共用的 ABI 指针宽度、数组/对象头布局、CoreLib 判定与地址来源 Provenance 辅助。
/// </summary>
internal static class SemanticLayoutHelper
{
    internal const string AddressOriginRuleId = "address.origin";

    private static readonly EvidenceRef AddressOriginRef = new(
        EvidenceSourceKind.Derived,
        EvidenceConfidence.Fact,
        AddressOriginRuleId,
        "folded from explicit address formation");

    public static int ResolvePointerSize(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        IAbiLayoutClassifier? abi = null,
        int? pointerSize = null)
    {
        if (pointerSize is > 0)
        {
            return pointerSize.Value;
        }

        if (abi is { PointerSize: > 0 })
        {
            return abi.PointerSize;
        }

        if (lookup is IAbiLayoutClassifier { PointerSize: > 0 } abiLookup)
        {
            return abiLookup.PointerSize;
        }

        if (lookup is IStaticFieldLookup { PointerSize: > 0 } staticLookup)
        {
            return checked((int)staticLookup.PointerSize);
        }

        return TargetAbiDescriptor.For(method.Abi).PointerSize;
    }

    public static int ResolveObjectHeaderSize(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        IAbiLayoutClassifier? abi = null,
        int? pointerSize = null)
    {
        if (pointerSize is > 0)
        {
            return pointerSize.Value * 2;
        }

        if (abi is { PointerSize: > 0 })
        {
            return abi.PointerSize * 2;
        }

        if (lookup is IStaticFieldLookup { ObjectHeaderSize: > 0 } staticLookup)
        {
            return checked((int)staticLookup.ObjectHeaderSize);
        }

        if (lookup is IRuntimeStructureFacts { RuntimeLayout.ObjectHeaderSize: > 0 } runtimeFacts)
        {
            return checked((int)runtimeFacts.RuntimeLayout.ObjectHeaderSize);
        }

        return ResolvePointerSize(method, lookup, abi, pointerSize) * 2;
    }

    public static ManagedArrayType.ManagedArrayLayout ArrayLayout(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        IAbiLayoutClassifier? abi = null,
        int? pointerSize = null) =>
        ManagedArrayType.LayoutFor(ResolvePointerSize(method, lookup, abi, pointerSize));

    private static TypeKey? ManagedTypeOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference r => r.Type,
        TypeConstraint.ManagedValue v => v.Type,
        TypeConstraint.ManagedByRef b => b.Type,
        TypeConstraint.Enum e => e.Type,
        _ => null
    };

    public static string CoreLibAssembly(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        if (TypeKey.IsCoreLibAssembly(method.Method.DeclaringType.Assembly))
        {
            return method.Method.DeclaringType.Assembly;
        }

        if (ManagedTypeOf(method.ReturnType) is { } retType && TypeKey.IsCoreLibAssembly(retType.Assembly))
        {
            return retType.Assembly;
        }

        foreach (var parameter in method.Parameters)
        {
            if (ManagedTypeOf(parameter.Type) is { } paramType && TypeKey.IsCoreLibAssembly(paramType.Assembly))
            {
                return paramType.Assembly;
            }
        }

        foreach (var expr in SemanticMethodWalk.AllExpressions(method))
        {
            if (ManagedTypeOf(expr.Type) is { } exprType && TypeKey.IsCoreLibAssembly(exprType.Assembly))
            {
                return exprType.Assembly;
            }
        }

        return lookup is IRuntimeStructureFacts ? "System.Private.CoreLib.dll" : "mscorlib.dll";
    }

    public static bool IsPointerSizedInteger(TypeConstraint type, int pointerSize) =>
        type is TypeConstraint.Integer integer && integer.Width == pointerSize * 8;

    public static bool IsPointerSizedType(TypeConstraint type, int pointerSize) => type switch
    {
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => true,
        TypeConstraint.Integer integer => integer.Width == pointerSize * 8,
        _ => false
    };

    public static bool IsIntPtrType(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } };

    /// <summary>
    /// 仅接受可安全按标量/数组整体直接赋读的按引用形参槽：
    /// 1) 拒绝任何 <see cref="SemanticExpression.Local"/>（防止 <c>t1 = this.fIntPtr</c> 或多定义局部被当成槽本身）；
    /// 2) 拒绝未带 <c>param.byref</c> 证据的按值 <c>IntPtr</c>/<c>UIntPtr</c> 形参；
    /// 3) 拒绝未定型/纯整数等非 <c>ManagedByRef</c>/<c>ManagedValue</c>（且无 <c>param.byref</c>）的裸指针形参。
    /// </summary>
    public static bool IsVerifiedScalarByRefSlot(SemanticExpression expression) =>
        expression is SemanticExpression.Parameter parameter
        && RuntimeStructureQueries.IsScalarByRefSlot(parameter)
        && (!IsIntPtrType(parameter.Type) || ByRefParameterAccessFolding.IsByRef(parameter))
        && (parameter.Type is TypeConstraint.ManagedByRef or TypeConstraint.ManagedValue
            || ByRefParameterAccessFolding.IsByRef(parameter));

    public static bool HasAddressOrigin(SemanticExpression expression) =>
        expression.Evidence.Items.Any(item => string.Equals(item.RuleId, AddressOriginRuleId, StringComparison.Ordinal));

    public static SemanticExpression.Field MarkAddressOrigin(SemanticExpression.Field field) =>
        HasAddressOrigin(field) ? field : field with { Evidence = field.Evidence.Add(AddressOriginRef) };

    public static SemanticExpression.ArrayElement MarkAddressOrigin(SemanticExpression.ArrayElement element) =>
        HasAddressOrigin(element) ? element : element with { Evidence = element.Evidence.Add(AddressOriginRef) };

    public static SemanticExpression.Constant IntPtrConstant(long value, int pointerSize, EvidenceSet evidence) =>
        new(pointerSize <= 4 ? unchecked((int)value) : value,
            new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, evidence),
            evidence);

    public static ProposalVerifier? CreateVerifier(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        int pointerSize) =>
        lookup is IAnalystCatalog catalog
            ? new ProposalVerifier(definitions, catalog, lookup, method.Method.DeclaringType, static e => e.ToString(), pointerSize)
            : null;

    /// <summary>
    /// 统一校验单一标量加载提案是否与原始 <c>load.*</c> 残留的线性地址、位宽与语义类别一致。
    /// 仅当 <see cref="ProposalVerifier.Access"/> 支持该提案（实例字段、1D 数组元素、Array.Length）时门控；
    /// 对静态字段、多维数组等 <c>ProposalVerifier</c> 未建模形态返回 <c>true</c>（不误杀）。
    /// </summary>
    public static bool VerifyLoadProposal(
        ProposalVerifier? verifier,
        SemanticExpression.RuntimeIntrinsic load,
        SemanticExpression proposal)
    {
        if (verifier is null || load.Arguments.Length is not (1 or 2) || HasManagedValueRoot(proposal))
        {
            return true;
        }

        var unwrapped = proposal;
        while (unwrapped is SemanticExpression.Unary { Operator: "cast", Operand: var operand })
        {
            unwrapped = operand;
        }

        if (verifier.Access(unwrapped, out _) is null)
        {
            return true;
        }

        var address = verifier.Sum(load.Arguments, 0);
        var residue = new MemoryAccess(address, load.AccessWidth, load.ToString());
        var residueType = load.Type is TypeConstraint.Integer && unwrapped.Type is not TypeConstraint.Integer
            ? new TypeConstraint.Unknown(load.Evidence)
            : load.Type;
        return verifier.VerifyLoad(residue, residueType, proposal) is null;
    }

    /// <summary>
    /// 统一校验单条标量存储改写提案是否与原始 <c>store.*</c> 残留的地址、位宽与写入值一致。
    /// 仅当 <see cref="ProposalVerifier.Access"/> 支持目标写位（实例字段、1D 数组元素）时门控。
    /// </summary>
    public static bool VerifyStoreProposal(
        ProposalVerifier? verifier,
        SemanticStatement.StoreIntrinsic store,
        SemanticStatement.Assign assign,
        int pointerSize)
    {
        if (verifier is null || HasManagedValueRoot(assign.Target))
        {
            return true;
        }

        if (verifier.Access(assign.Target, out _) is null)
        {
            return true;
        }

        var addressStart = store.KnownAddressStart
            ?? (store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _)
                ? store.Arguments.Length - 2
                : store.Arguments.Length >= 2 ? 1 : -1);
        if (addressStart <= 0 || addressStart >= store.Arguments.Length)
        {
            return true;
        }

        var valueCount = addressStart;
        var lanes = new List<(int Offset, int Width, SemanticExpression Value)>(valueCount);
        var offset = 0;
        for (var i = 0; i < valueCount; i++)
        {
            var arg = store.Arguments[i];
            var laneWidth = valueCount == 1 && store.AccessWidth > 0
                ? store.AccessWidth
                : ProposalVerifier.WidthOf(arg.Type, pointerSize);
            if (laneWidth <= 0)
            {
                return true;
            }

            lanes.Add((offset, laneWidth, arg));
            offset += laneWidth;
        }

        var totalWidth = store.AccessWidth > 0 ? store.AccessWidth : offset;
        var checkedAssign = assign;
        if (assign.Value is SemanticExpression.Unary { Operator: "cast" or "truncate", Operand: var inner }
            && assign.Value.Type is TypeConstraint.Integer or TypeConstraint.Enum
            && inner.Type is TypeConstraint.Integer or TypeConstraint.Unknown
            && ProposalVerifier.WidthOf(assign.Value.Type, pointerSize) == totalWidth)
        {
            checkedAssign = assign with { Value = inner };
        }

        var address = verifier.Sum(store.Arguments, addressStart);
        var residue = new MemoryAccess(address, totalWidth, store.ToString());
        return verifier.VerifyStore(residue, lanes, [checkedAssign]) is null;
    }

    private static bool HasManagedValueRoot(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast", Operand: var inner })
        {
            expression = inner;
        }

        while (expression is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
        {
            expression = receiver;
        }

        return expression is SemanticExpression.Local or SemanticExpression.Parameter
            && expression.Type is TypeConstraint.ManagedValue;
    }
}
