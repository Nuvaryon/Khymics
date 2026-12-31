using System.Globalization;
using System.Text;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化树的紧凑文本。<see cref="Render(StructuredStatement)"/> 给诊断用（<c>IL2CPP_TRACE_STRUCTURE</c>）：表达式只写形状——
/// 局部号、字段名、调用名、常量，不追求可编译。<see cref="Key"/> 给「是不是同一句」用（TryFinallyPass 认正常路 / 异常路上的两份 finally、
/// 出口块合并先按它分组、几趟改写用它判有没有变化）：两句不同的语句写出来必须不同，所以把诊断文本里省掉的都写上——
/// 调的是哪个类型上的静态方法、转成哪个类型、常量是字符串还是数、对象初始化器写的是哪些成员、访存多宽。
/// 以前判等也用诊断文本，只差在这些地方的两句是同一把键。
/// </summary>
internal static class StructuredDump
{
    public static string Render(StructuredStatement statement) => RenderCore(statement, strict: false);

    /// <summary>判等用的键：文本相同的两句是同一句（局部编号也在里面）。</summary>
    public static string Key(StructuredStatement statement) => RenderCore(statement, strict: true);

    private static string RenderCore(StructuredStatement statement, bool strict)
    {
        var builder = new StringBuilder();
        Render(statement, 0, builder, strict);
        return builder.ToString();
    }

    private static void Render(StructuredStatement statement, int indent, StringBuilder builder, bool strict)
    {
        var pad = new string(' ', indent);
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    Render(child, indent, builder, strict);
                }

                break;
            case StructuredStatement.If conditional:
                builder.Append(pad).Append("if (").Append(Expression(conditional.Condition, strict)).Append(")\n");
                Render(conditional.Then, indent + 2, builder, strict);
                if (conditional.Else is { } otherwise)
                {
                    builder.Append(pad).Append("else\n");
                    Render(otherwise, indent + 2, builder, strict);
                }

                break;
            case StructuredStatement.While loop:
                builder.Append(pad).Append("while (").Append(Expression(loop.Condition, strict)).Append(")\n");
                Render(loop.Body, indent + 2, builder, strict);
                break;
            case StructuredStatement.DoWhile loop:
                builder.Append(pad).Append("do\n");
                Render(loop.Body, indent + 2, builder, strict);
                builder.Append(pad).Append("while (").Append(Expression(loop.Condition, strict)).Append(")\n");
                break;
            case StructuredStatement.For loop:
                builder.Append(pad).Append("for (")
                    .Append(Statement(loop.Initializer, strict));
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extraInit in loop.ExtraInitializers)
                    {
                        builder.Append(", ").Append(Statement(extraInit, strict));
                    }
                }

                builder.Append("; ")
                    .Append(Expression(loop.Condition, strict)).Append("; ")
                    .Append(Statement(loop.Iterator, strict));
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extraIter in loop.ExtraIterators)
                    {
                        builder.Append(", ").Append(Statement(extraIter, strict));
                    }
                }

                builder.Append(")\n");
                Render(loop.Body, indent + 2, builder, strict);
                break;
            case StructuredStatement.ForEach loop:
                builder.Append(pad).Append("foreach (")
                    .Append(loop.Item is { } element ? Expression(element, strict) : "_")
                    .Append(" in ").Append(Expression(loop.Collection, strict)).Append(")\n");
                Render(loop.Body, indent + 2, builder, strict);
                break;
            case StructuredStatement.Using scoped:
                builder.Append(pad).Append(scoped.IsLock ? "lock (" : "using (").Append(Expression(scoped.Resource, strict))
                    .Append(" = ").Append(Expression(scoped.Initializer, strict)).Append(")\n");
                Render(scoped.Body, indent + 2, builder, strict);
                break;
            case StructuredStatement.Switch selection:
                builder.Append(pad).Append("switch (").Append(Expression(selection.Selector, strict)).Append(")\n");
                foreach (var item in selection.Cases)
                {
                    builder.Append(pad).Append("  case ")
                        .Append(string.Join(", ", item.Matches.Select(match => Expression(match, strict))))
                        .Append(item.IncludesDefault ? ", default:\n" : ":\n");
                    Render(item.Body, indent + 4, builder, strict);
                }

                if (selection.Default.Statements.Length > 0)
                {
                    builder.Append(pad).Append("  default:\n");
                    Render(selection.Default, indent + 4, builder, strict);
                }

                break;
            case StructuredStatement.Semantic semantic:
                builder.Append(pad).Append(Statement(semantic.Statement, strict)).Append('\n');
                break;
            case StructuredStatement.Break:
                builder.Append(pad).Append("break\n");
                break;
            case StructuredStatement.Continue:
                builder.Append(pad).Append("continue\n");
                break;
            case StructuredStatement.Goto jump:
                builder.Append(pad).Append("goto ").Append(jump.TargetLabel).Append('\n');
                break;
            case StructuredStatement.GotoCase gotoCase:
                builder.Append(pad).Append(gotoCase.CaseValue is { } caseValue ? "goto case " + Expression(caseValue, strict) : "goto default").Append('\n');
                break;
            case StructuredStatement.Label label:
                builder.Append(pad).Append(label.Name).Append(":\n");
                break;
            case StructuredStatement.Try guarded:
                builder.Append(pad).Append("try\n");
                Render(guarded.Body, indent + 2, builder, strict);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        builder.Append(pad).Append("catch");
                        if (clause.Exception is not null || clause.CatchType is not null)
                        {
                            builder.Append(" (")
                                .Append(clause.CatchType is { } caught ? Semantics.SemanticDump.Type(caught) : "*")
                                .Append(clause.Exception is { } bound ? " " + Expression(bound, strict) : string.Empty)
                                .Append(')');
                        }

                        if (clause.Filter is { } filter)
                        {
                            builder.Append(" when (").Append(Expression(filter, strict)).Append(')');
                        }

                        builder.Append('\n');
                        Render(clause.Body, indent + 2, builder, strict);
                    }

                    if (guarded.EffectiveFinally is { } multiFinally)
                    {
                        builder.Append(pad).Append(guarded.IsFault ? "fault\n" : "finally\n");
                        Render(multiFinally, indent + 2, builder, strict);
                    }
                }
                else
                {
                    // catch 头是处理器的一部分：接住什么类型、异常绑在哪颗局部上。两个只差在这里的 try 不是同一句。
                    builder.Append(pad).Append(guarded.IsFault ? "fault" : guarded.IsFinally ? "finally" : "handler");
                    if (guarded.Exception is not null || guarded.CatchType is not null)
                    {
                        builder.Append(" (")
                            .Append(guarded.CatchType is { } caught ? Semantics.SemanticDump.Type(caught) : "*")
                            .Append(guarded.Exception is { } bound ? " " + Expression(bound, strict) : string.Empty)
                            .Append(')');
                    }

                    builder.Append('\n');
                    Render(guarded.Handler, indent + 2, builder, strict);
                    if (guarded.Finally is { } combinedFinally && !ReferenceEquals(combinedFinally, guarded.Handler))
                    {
                        builder.Append(pad).Append(guarded.IsFault ? "fault\n" : "finally\n");
                        Render(combinedFinally, indent + 2, builder, strict);
                    }
                }

                break;
            default:
                builder.Append(pad).Append(statement.GetType().Name).Append('\n');
                break;
        }
    }

    private static string Statement(SemanticStatement statement, bool strict) => statement switch
    {
        SemanticStatement.Assign assign =>
            Expression(assign.Target, strict) + " = " + Expression(assign.Value, strict),
        SemanticStatement.Expression expression => Expression(expression.Value, strict),
        SemanticStatement.Return { Value: { } value } => "return " + Expression(value, strict),
        SemanticStatement.Return => "return",
        SemanticStatement.Throw { IsRethrow: true } when strict => "rethrow",
        SemanticStatement.Throw { RuntimeRaised: true } thrown when strict => "throw[rt] " + Expression(thrown.Value, strict),
        SemanticStatement.Throw thrown => "throw " + Expression(thrown.Value, strict),
        SemanticStatement.MemoryFence => "memory_fence",
        SemanticStatement.StoreIntrinsic store =>
            store.Name + Width(store.AccessWidth, strict) + "(" + string.Join(", ", store.Arguments.Select(arg => Expression(arg, strict))) + ")",
        SemanticStatement.Branch branch => "goto B" + branch.TargetBlock,
        SemanticStatement.ConditionalBranch branch =>
            "if (" + Expression(branch.Condition, strict) + ") B" + branch.TrueBlock + " else B" + branch.FalseBlock,
        _ => statement.GetType().Name
    };

    private static string Expression(SemanticExpression? expression, bool strict) => expression switch
    {
        null => "null",
        SemanticExpression.Local local => (local.PreferredName ?? "t") + "#" + local.Id,
        SemanticExpression.Parameter parameter => parameter.Name,
        SemanticExpression.Constant constant when strict => Constant(constant.Value),
        SemanticExpression.Constant constant =>
            Convert.ToString(constant.Value, CultureInfo.InvariantCulture) ?? "null",
        SemanticExpression.Binary binary =>
            "(" + Expression(binary.Left, strict) + " " + binary.Operator + " " + Expression(binary.Right, strict) + ")",
        // 转换的目标是运算的一部分（SemanticConversions）：`x as A` 与 `x as B` 不是同一个值。
        SemanticExpression.Unary unary when strict && SemanticConversions.IsConversion(unary.Operator) =>
            unary.Operator + "<" + SemanticConversions.TargetText(unary.Operator, unary.Type) + ">(" + Expression(unary.Operand, strict) + ")",
        SemanticExpression.Unary unary => unary.Operator + "(" + Expression(unary.Operand, strict) + ")",
        SemanticExpression.Await awaited => "await(" + Expression(awaited.Expression, strict) + ")",
        SemanticExpression.Lambda lambda => "(" + (strict ? string.Join(", ", lambda.Parameters.Select(parameter => parameter.Name)) : string.Empty) + ") => " + (lambda.StructuredBody is { } structured
            ? "{\n" + RenderCore(structured, strict) + "}"
            : "{ " + string.Join("; ", lambda.BodyStatements.Select(stmt => Statement(stmt, strict))) + " }"),
        SemanticExpression.Field field =>
            (strict && field.IsStatic ? "static:" : string.Empty)
            + (field.Receiver is null ? (strict ? QualifiedTypeName(field.Key.DeclaringType) : field.Key.DeclaringType.Name) : Expression(field.Receiver, strict))
            + "." + field.Key.Name,
        SemanticExpression.ArrayElement element =>
            Expression(element.Array, strict) + "[" + Expression(element.Index, strict)
            + (element.Second is { } second ? ", " + Expression(second, strict) : string.Empty)
            + (element.ExtraIndices.IsDefaultOrEmpty ? string.Empty : ", " + string.Join(", ", element.ExtraIndices.Select(idx => Expression(idx, strict)))) + "]",
        // 没有接收者的调用写上声明类型：`A.Reset()` 与 `B.Reset()` 是两个方法。
        SemanticExpression.Call call =>
            (call.Receiver is null ? strict && call.Method is { DeclaringType: var declaring } ? QualifiedTypeName(declaring) + "." : "" : Expression(call.Receiver, strict) + ".")
            + call.DisplayName + "(" + string.Join(", ", call.Arguments.Select(arg => Expression(arg, strict))) + ")"
            + (strict && call.StructureReturn is { } callSret ? " -> " + Expression(callSret, strict) : string.Empty),
        SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true } intrinsic when strict =>
            "Default<" + SemanticConversions.TargetText(intrinsic.Type) + ">()",
        SemanticExpression.RuntimeIntrinsic intrinsic =>
            intrinsic.Name + Width(intrinsic.AccessWidth, strict) + "(" + string.Join(", ", intrinsic.Arguments.Select(arg => Expression(arg, strict))) + ")"
            + (strict && intrinsic.StructureReturn is { } intrinsicSret ? " -> " + Expression(intrinsicSret, strict) : string.Empty),
        SemanticExpression.NewObject created when strict =>
            "new " + QualifiedTypeName(created.ObjectType) + "(" + string.Join(", ", created.Arguments.Select(arg => Expression(arg, strict))) + ")"
            + (created.Members.IsDefaultOrEmpty ? string.Empty : " { " + string.Join(", ", created.Members.Select(member => member.Name)) + " }")
            + (created.CollectionItems.IsDefaultOrEmpty ? string.Empty : " { " + string.Join(", ", created.CollectionItems.Select(item => item.Method?.Name + "/" + item.Arity)) + " }"),
        SemanticExpression.NewObject created =>
            "new " + created.ObjectType.Name + "(" + string.Join(", ", created.Arguments.Select(arg => Expression(arg, strict))) + ")",
        SemanticExpression.NewArray array =>
            "new " + (strict ? QualifiedTypeName(array.ElementType) : array.ElementType.Name) + "[" + string.Join(", ", array.Lengths.Select(len => Expression(len, strict))) + "]"
            + (array.HasInitializer ? " { " + string.Join(", ", array.Elements.Select(elem => Expression(elem, strict))) + " }" : string.Empty)
            + (!array.RawByteElements.IsDefaultOrEmpty ? " [raw:" + Convert.ToHexString(array.RawByteElements.AsSpan()) + "]" : string.Empty),
        SemanticExpression.Dereference deref =>
            "*" + (strict ? "<" + SemanticConversions.TargetText(deref.Type) + ">" : string.Empty) + "(" + Expression(deref.Pointer, strict) + ")",
        SemanticExpression.AddressOf addr => "&(" + Expression(addr.Target, strict) + ")",
        SemanticExpression.StackAlloc stackAlloc =>
            "stackalloc " + Semantics.SemanticDump.Type(stackAlloc.ElementType) + "[" + Expression(stackAlloc.Count, strict) + "]",
        SemanticExpression.Unknown unknown => "unknown(" + unknown.Reason + (strict && unknown.Address is { } address ? "@" + address.ToString("X", CultureInfo.InvariantCulture) : string.Empty) + ")",
        _ => expression.GetType().Name
    };

    /// <summary>访存宽度（字节），只写在键里；不知道（0）不写。</summary>
    private static string Width(int width, bool strict) => strict && width > 0 ? "/" + width.ToString(CultureInfo.InvariantCulture) : string.Empty;

    private static string QualifiedTypeName(Model.TypeKey type) =>
        (string.IsNullOrEmpty(type.Namespace) ? string.Empty : type.Namespace + ".") + TypeName(type);

    private static string TypeName(Model.TypeKey type) =>
        type.IsConstructed ? type.Name + "<" + string.Join(",", type.Arguments.Select(TypeName)) + ">" : type.Name;

    /// <summary>
    /// 常量：字符串带引号（<c>"null"</c> 不是 null、<c>"1"</c> 不是 1），浮点带后缀（<c>1f</c> 不是整数 1），区分 -0.0 与 +0.0。
    /// 整数不分装箱类型——立即数装成 int 还是 long 只是来路的痕迹（见 StructuralEquality）。
    /// </summary>
    private static string Constant(object? value) =>
        value switch
        {
            null => "null",
            string text => "\"" + text.Replace("\\", "\\\\", StringComparison.Ordinal).Replace("\"", "\\\"", StringComparison.Ordinal) + "\"",
            float single => (BitConverter.SingleToInt32Bits(single) == unchecked((int)0x80000000) ? "-0" : single.ToString("R", CultureInfo.InvariantCulture)) + "f",
            double number => (BitConverter.DoubleToInt64Bits(number) == unchecked((long)0x8000000000000000L) ? "-0" : number.ToString("R", CultureInfo.InvariantCulture)) + "d",
            decimal dec => dec.ToString(CultureInfo.InvariantCulture) + "m",
            char character => "'" + ((int)character).ToString(CultureInfo.InvariantCulture) + "'",
            _ => Convert.ToString(value, CultureInfo.InvariantCulture) ?? "null"
        };
}
