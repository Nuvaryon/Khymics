using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 按位读浮点：<c>ldr x8, [x0, #0x10]</c> 把 double 字段读进通用寄存器，接着做整数运算（内联的 <c>Double.GetHashCode</c>：<c>neg x9, x8; and x10, x8, #0x7ff0…</c>）。
/// 局部按字段定成了 f64，发射出来是 <c>(long)m_Data &amp; …</c>，C# 里那是数值转换，不是按位读（错码）。
/// 通用寄存器里的浮点局部只要当整数运算的操作数，它就是位模式：局部改成同宽的整数，定义处写成 <c>BitConverter.DoubleToInt64Bits</c>。
/// 还有浮点方式的读（当实参、参加浮点运算、赋给浮点目标）的不动：那是普通的值搬运。
/// </summary>
public static class FloatBitViewFolding
{
    private static readonly TypeKey BitConverter = new("mscorlib.dll", "System", "BitConverter");

    public static SemanticMethod Apply(SemanticMethod method, IMethodDeclarationLookup? methodLookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var views = new HashSet<int>();
        var floatDefinedGprs = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var rhs
                }
                && !IsSimdRegisterName(target.PreferredName)
                && rhs.Type is TypeConstraint.Float { Width: (32 or 64) and var floatWidth }
                && (target.Type is TypeConstraint.Float { Width: var targetFloat } && targetFloat == floatWidth
                    || target.Type is TypeConstraint.Integer { Width: var targetInt } && targetInt == floatWidth))
            {
                floatDefinedGprs[target.Id] = floatWidth;
            }
        }

        var all = method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).ToArray();
        foreach (var expr in all)
        {
            if (expr is SemanticExpression.Binary { Operator: "&" or "|" or "^" or "<<" or ">>" or ">>u" or "+" or "-", Type: TypeConstraint.Integer } binary)
            {
                Seed(binary.Left);
                Seed(binary.Right);
            }
            else if (expr is SemanticExpression.Unary { Operator: "~" } complement)
            {
                Seed(complement.Operand);
            }
            else if (expr is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" } compare)
            {
                // 仅当另一侧是明确的位掩码整数常数（如 0x7FFFFFFF / 0x7F800000 / 0x80000000）或同款位视图时，
                // 才把浮点局部视作整数位模式，避免把普通 `f == 0` 误判成位比较。
                if (IsBitPatternIntegerConstant(compare.Right))
                {
                    Seed(compare.Left);
                }

                if (IsBitPatternIntegerConstant(compare.Left))
                {
                    Seed(compare.Right);
                }
            }
        }

        if (views.Count == 0)
        {
            return method;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var yes, var no] } }
                && views.Contains(target.Id))
            {
                Seed(yes);
                Seed(no);
            }
        }

        // 向量 lane 搬进通用寄存器（`fmov w9, s2`）：浮点定型只是按寄存器名猜的，lane 上常是比较掩码（`fcmle` / `mvn`），交给折掩码的那几层。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local lane, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } })
            {
                views.Remove(lane.Id);
            }
        }

        foreach (var expression in all)
        {
            var read = expression switch
            {
                SemanticExpression.Call call => call.Arguments.Append(call.Receiver),
                SemanticExpression.NewObject created => created.Arguments,
                SemanticExpression.Binary { Type: TypeConstraint.Float } binary => [binary.Left, binary.Right],
                _ => []
            };
            foreach (var operand in read)
            {
                if (operand is SemanticExpression.Local local)
                {
                    views.Remove(local.Id);
                }
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Local copied } && !IsView(target))
            {
                views.Remove(copied.Id);
            }
        }

        if (views.Count == 0)
        {
            return method;
        }

        var updatedBlocks = new List<SemanticBlock>(method.Blocks.Count);
        var changed = false;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign && views.Contains(target.Id))
                {
                    var converted = Bits(assign.Value);
                    if (!ReferenceEquals(converted, assign.Value))
                    {
                        changed = true;
                        statements.Add(assign with { Value = converted });
                        continue;
                    }
                }

                statements.Add(statement);
            }

            updatedBlocks.Add(block with { Statements = statements.ToImmutable() });
        }

        var rewritten = changed ? AccessPathFolding.WithBlocks(method, updatedBlocks) : method;
        return SemanticExpressionMap.Map(rewritten, expression => expression is SemanticExpression.Local { Type: TypeConstraint.Float { Width: var width } } local && views.Contains(local.Id)
            ? local with { Type = new TypeConstraint.Integer(width, Signedness.Signed, local.Evidence) }
            : expression);

        void Seed(SemanticExpression operand)
        {
            if (operand is SemanticExpression.Local local
                && !IsSimdRegisterName(local.PreferredName)
                && (local.Type is TypeConstraint.Float { Width: 32 or 64 }
                    || floatDefinedGprs.ContainsKey(local.Id)))
            {
                views.Add(local.Id);
            }
        }

        bool IsView(SemanticExpression target) => target is SemanticExpression.Local { Id: var id } && views.Contains(id);

        SemanticExpression Bits(SemanticExpression value) => value switch
        {
            SemanticExpression.Local { Id: var id } when views.Contains(id) => value,
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var yes, var no] } select => select with
            {
                Arguments = [condition, Bits(yes), Bits(no)],
                Type = new TypeConstraint.Integer(WidthOf(yes, no), Signedness.Signed, select.Evidence)
            },
            { Type: TypeConstraint.Float { Width: 64 } } => new SemanticExpression.Call(
                new MethodKey(BitConverter, "DoubleToInt64Bits"),
                "DoubleToInt64Bits",
                null,
                [value],
                CallDispatch.Direct,
                new TypeConstraint.Integer(64, Signedness.Signed, value.Evidence),
                value.Evidence),
            { Type: TypeConstraint.Float { Width: 32 } } => EmitSingleToInt32Bits(value, methodLookup),
            _ => value
        };
    }

    private static SemanticExpression EmitSingleToInt32Bits(SemanticExpression value, IMethodDeclarationLookup? methodLookup)
    {
        var ev = value.Evidence;
        var int32 = new TypeConstraint.Integer(32, Signedness.Signed, ev);
        var float32 = new TypeConstraint.Float(32, ev);
        if (methodLookup is null || methodLookup.DeclaresMethod(BitConverter, "SingleToInt32Bits", isStatic: true, [float32]))
        {
            return new SemanticExpression.Call(
                new MethodKey(BitConverter, "SingleToInt32Bits"),
                "SingleToInt32Bits",
                null,
                [value],
                CallDispatch.Direct,
                int32,
                ev,
                [float32]);
        }

        // Unity .NET Standard 2.0 / .NET 4.x 缺少 BitConverter.SingleToInt32Bits，回退到全版本通用的 BitConverter.ToInt32(BitConverter.GetBytes(value), 0)。
        var byteArray = new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Byte[]"), ev);
        var bytesCall = new SemanticExpression.Call(
            new MethodKey(BitConverter, "GetBytes"),
            "GetBytes",
            null,
            [value],
            CallDispatch.Direct,
            byteArray,
            ev,
            [float32]);
        return new SemanticExpression.Call(
            new MethodKey(BitConverter, "ToInt32"),
            "ToInt32",
            null,
            [bytesCall, new SemanticExpression.Constant(0L, int32, ev)],
            CallDispatch.Direct,
            int32,
            ev,
            [byteArray, int32]);
    }

    private static bool IsSimdRegisterName(string? name) =>
        name is { Length: >= 2 }
        && name[0] is 'v' or 'q' or 'd' or 's' or 'h' or 'b'
        && name.Skip(1).All(char.IsDigit);

    private static bool IsBitPatternIntegerConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Type: TypeConstraint.Integer } constant
        && SemanticConstants.TryInt64(constant, out var bits)
        && (bits >= 0x0080_0000L || bits <= -0x0080_0000L || bits == 0x007F_FFFFL);

    private static int WidthOf(SemanticExpression yes, SemanticExpression no) =>
        yes.Type is TypeConstraint.Float { Width: var first } ? first
        : no.Type is TypeConstraint.Float { Width: var second } ? second
        : yes.Type is TypeConstraint.Integer { Width: var integer } ? integer
        : 64;
}
