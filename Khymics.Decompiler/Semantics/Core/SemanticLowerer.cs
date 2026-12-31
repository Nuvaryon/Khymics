using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 将 SSA 降到稳定的语义 IR。所有外部地址知识均由解析接口注入。
/// </summary>
public sealed class SemanticLowerer(
    ISemanticTypeModel typeModel,
    SemanticResolverSet? resolvers = null,
    HelperAddressBindingTable? helperBindings = null,
    Disassembly.JumpTableRegistry? jumpTables = null)
{
    private readonly ISemanticTypeModel _typeModel =
        typeModel ?? throw new ArgumentNullException(nameof(typeModel));
    private readonly SemanticResolverSet _resolvers = resolvers ?? new SemanticResolverSet();
    private readonly HelperAddressBindingTable _helperBindings = helperBindings ?? new();

    /// <summary>IL2CPP_TRACE_SSA=1：降层前把 SSA 逐条打出来（每颗值带寄存器、版本、宽度和类型），查定型 / 宽度从哪来时用。</summary>
    private static readonly bool TraceSsa = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SSA") == "1";

    /// <summary>方法的签名模型（形参占哪些入口寄存器、隐藏实参）。来源引擎给根定性时用。</summary>
    public SemanticMethodModel Describe(SsaMethod method) => _typeModel.DescribeMethod(method);

    /// <summary>降层用的解析器集合（调用目标、metadata usage……）。</summary>
    public SemanticResolverSet Resolvers => _resolvers;

    public SemanticMethod Lower(SsaMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (TraceSsa)
        {
            DumpSsa(method);
        }

        if (Analysis.Origins.OriginTrace.Enabled)
        {
            Analysis.Origins.OriginTrace.Remember(method, FullySharedGenericAbi.WithPrivateReturnBuffer(method, _typeModel.DescribeMethod(method)), _resolvers);
        }

        return new SemanticLoweringSession(
            method,
            _typeModel,
            _resolvers,
            _helperBindings,
            jumpTables).Lower();
    }

    private static void DumpSsa(SsaMethod method)
    {
        string Value(SsaValueId id) =>
            method.Values.TryGetValue(id, out var value)
                ? $"{value.Variable}#{value.Id.Id}:w{value.Width}:{TypeName(value.Type)}"
                : $"?{id.Id}";
        static string TypeName(TypeConstraint type) => type switch
        {
            TypeConstraint.Integer integer => $"i{integer.Width}{integer.Signedness switch { Signedness.Signed => "s", Signedness.Unsigned => "u", _ => "" }}",
            TypeConstraint.Float floating => $"f{floating.Width}",
            TypeConstraint.Unknown => "?",
            _ => type.GetType().Name
        };

        Console.Error.WriteLine($"[ssa] {method.Method}");
        foreach (var block in method.Blocks.Values.OrderBy(block => block.Id.Id))
        {
            Console.Error.WriteLine($"[ssa] block {block.Id.Id}");
            foreach (var operation in block.Operations)
            {
                var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic");
                var phis = operation.PhiInputs.IsDefaultOrEmpty ? "" : " φ(" + string.Join(", ", operation.PhiInputs.Select(input => $"b{input.Predecessor.Id}:{Value(input.Value)}")) + ")";
                Console.Error.WriteLine(
                    $"[ssa]   {string.Join(", ", operation.Outputs.Select(Value))} = {operation.Opcode}{(mnemonic is null ? "" : "/" + mnemonic)}"
                    + $"({string.Join(", ", operation.Inputs.Select(Value))}){phis}");
            }
        }
    }
}
