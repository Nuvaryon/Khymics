using System.Collections.Immutable;
using System.Globalization;
using System.Text;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 语义 IR 的文本转储（CLI 的 <c>.semantic.txt</c> 与 <c>IL2CPP_TRACE_SEMANTIC</c> 共用一份格式）。
/// 只为排查服务，不参与任何折叠判断。
/// </summary>
public static class SemanticDump
{
    /// <summary><c>IL2CPP_TRACE_WIDTHS=1</c>：访存与 lane 内建名后面带上指令宽度（<c>load.compound_part/8(…)</c>），查 lane 下标的单位用。</summary>
    private static readonly bool Widths = Environment.GetEnvironmentVariable("IL2CPP_TRACE_WIDTHS") == "1";

    private static string Width(int bytes) => Widths && bytes > 0 ? $"/{bytes}" : string.Empty;

    /// <summary><c>IL2CPP_TRACE_EXPRTYPES=1</c>：二元 / 一元运算后面带上它自己的类型（<c>(a /f b):f64</c>），查运算宽度被改写到哪一趟用。</summary>
    private static readonly bool ExpressionTypes = Environment.GetEnvironmentVariable("IL2CPP_TRACE_EXPRTYPES") == "1";

    private static string OwnType(SemanticExpression expression) => ExpressionTypes ? $":{Type(expression.Type)}" : string.Empty;

    public static string Render(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var builder = new StringBuilder();
        builder.AppendLine(method.Method.ToString());
        builder.AppendLine($"entry=B{method.EntryBlockId} blocks={method.Blocks.Count}");
        foreach (var block in method.Blocks.OrderBy(item => item.Id))
        {
            builder.AppendLine($"B{block.Id}:");
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                builder.Append("  exc ")
                    .AppendLine(string.Join(",", block.ExceptionSuccessors.Select(id => $"B{id}")));
            }

            foreach (var statement in block.Statements)
            {
                builder.Append("  ").AppendLine(Statement(statement));
            }
        }

        return builder.ToString();
    }

    public static string Statement(SemanticStatement statement) => statement switch
    {
        SemanticStatement.Assign assign =>
            $"assign {Expression(assign.Target)} = {Expression(assign.Value)}",
        SemanticStatement.Expression expression =>
            $"expr {Expression(expression.Value)}",
        SemanticStatement.Return { Value: { } value } =>
            $"return {Expression(value)}",
        SemanticStatement.Return => "return",
        SemanticStatement.Throw thrown =>
            $"throw {Expression(thrown.Value)}",
        SemanticStatement.Branch branch =>
            $"goto B{branch.TargetBlock}",
        SemanticStatement.ConditionalBranch branch =>
            $"if ({Expression(branch.Condition)}) goto B{branch.TrueBlock} else B{branch.FalseBlock}",
        SemanticStatement.StoreIntrinsic store =>
            $"{store.Name}{Width(store.AccessWidth)}({string.Join(", ", store.Arguments.Select(Expression))})",
        _ => statement.GetType().Name
    };

    public static string Type(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => $"ref {Key(key)}",
        TypeConstraint.ManagedValue { Type: { } key } => $"val {Key(key)}",
        TypeConstraint.Integer integer => $"i{integer.Width}:{integer.Signedness}",
        TypeConstraint.Float real => $"f{real.Width}",
        TypeConstraint.NativePointer { Pointee: { } pointee } => $"ptr<{Type(pointee)}>",
        TypeConstraint.NativePointer => "ptr",
        _ => type.GetType().Name
    };

    private static string MethodArguments(SemanticExpression.Call call) =>
        (PrintTypeArguments && call.Method is { IsConstructed: true } method ? $"<{string.Join(",", method.Arguments.Select(argument => argument.Name))}>" : string.Empty)
        + Usage(call.UsageInstance)
        + Signature(call.ParameterTypes);

    /// <summary>IL2CPP_DUMP_SIGNATURES=1：调用 / 构造带着的形参类型（发射时实参照它转换；查「这个转换是哪一趟定的」时用）。</summary>
    private static string Signature(ImmutableArray<TypeConstraint> parameters) =>
        PrintSignatures && !parameters.IsDefaultOrEmpty
            ? $"{{sig {string.Join(", ", parameters.Select(parameter => parameter is TypeConstraint.ManagedByRef { Type: { } referent } ? $"byref {Key(referent)}" : Type(parameter)))}}}"
            : string.Empty;

    private static readonly bool PrintSignatures = Environment.GetEnvironmentVariable("IL2CPP_DUMP_SIGNATURES") == "1";

    /// <summary>IL2CPP_DUMP_TYPEARGS=1：usage 说的方法实例（声明类型实参、方法实参）——名字里只有方法定义，查「实例丢在哪一趟」时用。</summary>
    private static string Usage(Khymics.Decompiler.Model.MethodKey? usage) =>
        PrintTypeArguments && usage is { } spec && (spec.IsConstructed || spec.DeclaringType.IsConstructed)
            ? $"{{usage {Key(spec.DeclaringType)}::{spec.Name}{(spec.IsConstructed ? $"<{string.Join(",", spec.Arguments.Select(Key))}>" : string.Empty)}}}"
            : string.Empty;

    private static readonly bool PrintTypeArguments = Environment.GetEnvironmentVariable("IL2CPP_DUMP_TYPEARGS") == "1";

    /// <summary>IL2CPP_DUMP_TYPEARGS=1：类型带上泛型实参（查「局部是不是闭合类型」时用）。</summary>
    private static string Key(Khymics.Decompiler.Model.TypeKey key) =>
        PrintTypeArguments && key.IsConstructed ? $"{key.Name}<{string.Join(",", key.Arguments.Select(Key))}>" : key.Name;

    private static readonly bool PrintStructureReturns = Environment.GetEnvironmentVariable("IL2CPP_DUMP_SRET") == "1";

    /// <summary>IL2CPP_DUMP_SRET=1：调用带上它的间接结果缓冲（x8），查「sret 接到哪儿去了」时用。</summary>
    private static string StructureReturn(SemanticExpression? buffer) =>
        PrintStructureReturns && buffer is not null ? $"[sret: {Expression(buffer)}]" : string.Empty;

    public static string Expression(SemanticExpression? expression) => expression switch
    {
        null => "null",
        SemanticExpression.Constant constant =>
            constant.Type is TypeConstraint.Integer integer
                ? $"{constant.Value?.GetType().Name}/i{integer.Width}:{integer.Signedness}={Convert.ToString(constant.Value, CultureInfo.InvariantCulture)}"
                : $"{constant.Value?.GetType().Name}/{constant.Type.GetType().Name}={Convert.ToString(constant.Value, CultureInfo.InvariantCulture)}",
        SemanticExpression.Local local =>
            (local.PreferredName is { Length: > 0 } name ? $"{name}#{local.Id}" : $"t{local.Id}")
            + ":" + Type(local.Type),
        SemanticExpression.Parameter parameter =>
            (parameter.Index < 0 ? "this" : parameter.Name) + ":" + Type(parameter.Type),
        SemanticExpression.Field field =>
            field.Receiver is null
                ? $"{field.Key.DeclaringType.Name}.{field.Key.Name}:{Type(field.Type)}"
                : $"{Expression(field.Receiver)}.{field.Key.Name}:{Type(field.Type)}",
        SemanticExpression.Binary binary =>
            $"({Expression(binary.Left)} {binary.Operator} {Expression(binary.Right)}){OwnType(binary)}",
        SemanticExpression.Unary unary =>
            $"{unary.Operator}{Expression(unary.Operand)}{OwnType(unary)}",
        SemanticExpression.Call call =>
            (call.Receiver is null
                ? $"{call.DisplayName}{MethodArguments(call)}({string.Join(", ", call.Arguments.Select(Expression))}):{Type(call.Type)}"
                : $"{Expression(call.Receiver)}.{call.DisplayName}{MethodArguments(call)}({string.Join(", ", call.Arguments.Select(Expression))}):{Type(call.Type)}")
            + StructureReturn(call.StructureReturn)
            + (call.HiddenMethodInfo is { } hidden ? $" {{hidden {Expression(hidden)}}}" : string.Empty)
            + (call.RuntimeMethodStackOffset is { } onStack ? $" {{method@sp+{onStack}}}" : string.Empty),
        SemanticExpression.NewObject created =>
            $"new {Key(created.ObjectType)}({string.Join(", ", created.Arguments.Select(Expression))})" + Signature(created.ParameterTypes),
        SemanticExpression.Lambda lambda =>
            $"({string.Join(", ", lambda.Parameters.Select(item => item.Name))}) => {{ {string.Join("; ", lambda.BodyStatements.Select(Statement))} }}",
        SemanticExpression.RuntimeIntrinsic intrinsic =>
            $"{intrinsic.Name}{Width(intrinsic.AccessWidth)}{(intrinsic.Operation is { } operation ? $"<{operation.CanonicalName()}>" : string.Empty)}({string.Join(", ", intrinsic.Arguments.Select(Expression))})"
            + (intrinsic.FloatRegisters.IsDefaultOrEmpty ? string.Empty : $"[v: {string.Join(", ", intrinsic.FloatRegisters.Select(Expression))}]")
            + StructureReturn(intrinsic.StructureReturn)
            + Usage(intrinsic.UsageMethod),
        SemanticExpression.ArrayElement element =>
            element.Second is { } second
                ? $"{Expression(element.Array)}[{Expression(element.Index)}, {Expression(second)}]"
                : $"{Expression(element.Array)}[{Expression(element.Index)}]",
        SemanticExpression.NewArray { HasInitializer: true } created =>
            $"new {created.ElementType.Name}[] {{ {string.Join(", ", created.Elements.Select(Expression))} }}",
        SemanticExpression.NewArray created =>
            $"new {created.ElementType.Name}[{string.Join(", ", created.Lengths.Select(Expression))}]",
        SemanticExpression.Unknown unknown =>
            $"unknown({unknown.Reason})",
        _ => expression.GetType().Name
    };
}
