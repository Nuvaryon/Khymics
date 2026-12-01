using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「只被赋过整数」却停在 Conflict 上的局部收成整数。
///
/// switch 各臂往同一个汇合下标写 <c>0</c> / <c>i</c> 时，SSA 常把
/// 64 位立即数和 32 位迭代器并成 Conflict。发射层看到 <c>object</c>，
/// 下标就得写成 <c>(int)x</c>。所有到达定义都是整数时，声明就是
/// <c>int</c>。出现托管 / 浮点 / 指针赋值的不动。
/// 整数运算也算整数定义：TrackTerrain 被溢出到栈上的计数器 <c>i = 0; …; i = 1 + i</c>（x8 在循环头上和 adrp 页地址共用一个 φ，
/// SSA 把它染成了 Conflict，发出来是 <c>object stack_sp__248_4 = 0UL</c>）。宽度取运算本身的宽度，64 位的随后由
/// <see cref="StructuredWidenedCounterPass"/> 收回 int。
/// </summary>
public sealed class StructuredIntegerJoinTypingPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var integers = new Dictionary<int, TypeConstraint.Integer>();
        // 作 bool / ref bool 形参的实参（metadata 的签名）就是 bool：只赋过 0 / 1 也不收成 int，
        // 否则 `bool hasProjectedPoint = false; Foo(ref hasProjectedPoint)` 会成 `int …; Foo(ref hasProjectedPoint != 0)`。
        var rejected = BooleanArguments(body);
        BooleanLiterals(body, rejected);
        for (var round = 0; round < 8; round++)
        {
            var before = integers.Count;
            Collect(body, integers, rejected);
            if (integers.Count == before)
            {
                break;
            }
        }

        // 没有要收的局部，运算节点自己也可能停在 Conflict（见 Typed），照样走一遍。
        return integers.Count == 0 && !StructuredExpressionWalk.All(body).Any(IsUntypedArithmetic) ? body : Apply(body, integers);
    }

    private static HashSet<int> BooleanArguments(StructuredStatement body)
    {
        var booleans = new HashSet<int>();
        foreach (var call in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Call>())
        {
            if (call.ParameterTypes.IsDefaultOrEmpty)
            {
                continue;
            }

            var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
            for (var index = 0; index < count; index++)
            {
                if (call.Arguments[index] is SemanticExpression.Local local && IsBoolean(call.ParameterTypes[index]))
                {
                    booleans.Add(local.Id);
                }
            }
        }

        return booleans;
    }

    /// <summary>
    /// lambda 体里被赋过布尔常量的局部：C# 的整数接不住 true / false，它就是 bool（外层的这种赋值 <see cref="Observe"/> 自己就拒：布尔常量不是整数）。
    /// GameManager.Start 的 <c>bool touched = false; SubToInteract(d =&gt; touched = true); yield return new WaitUntil(() =&gt; touched);</c>：
    /// 外层只有 <c>touched = 0</c> 这一句（清零的 wzr），写 true 的在 lambda 里，以前收成了 int，<c>() =&gt; touched</c> 就编不过。
    /// 写的是布尔式子也一样（sa SpawnManager：<c>success = handler.GetSpawnPosition(…)</c>，以前写成 <c>int success = 0; … ? 1 : 0; return success != 0;</c>）。
    /// </summary>
    private static void BooleanLiterals(StructuredStatement body, HashSet<int> booleans)
    {
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            var assigned = lambda.BodyStatements
                .OfType<SemanticStatement.Assign>()
                .Where(statement => statement.Target is SemanticExpression.Local)
                .ToList();
            foreach (var statement in assigned)
            {
                // 寄存器局部先接住调用的结果再写进捕获的局部。
                var value = statement.Value is SemanticExpression.Local { Id: var carrier }
                    && assigned.Where(other => other.Target is SemanticExpression.Local { Id: var id } && id == carrier).ToList() is [var only]
                        ? only.Value
                        : statement.Value;
                if (value is SemanticExpression.Constant { Value: bool } or { Type: TypeConstraint.Integer { Width: 1 } })
                {
                    booleans.Add(((SemanticExpression.Local)statement.Target).Id);
                }
            }
        }
    }

    private static bool IsBoolean(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
        || type is TypeConstraint.ManagedByRef { Type: { Namespace: "System", Name: "Boolean" } }
        || type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };

    private static void Collect(
        StructuredStatement statement,
        Dictionary<int, TypeConstraint.Integer> integers,
        HashSet<int> rejected)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
            }:
                Observe(local, value, integers, rejected);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    Collect(child, integers, rejected);
                }

                break;
            case StructuredStatement.If conditional:
                Collect(conditional.Then, integers, rejected);
                if (conditional.Else is { } otherwise)
                {
                    Collect(otherwise, integers, rejected);
                }

                break;
            case StructuredStatement.While loop:
                Collect(loop.Body, integers, rejected);
                break;
            case StructuredStatement.DoWhile loop:
                Collect(loop.Body, integers, rejected);
                break;
            case StructuredStatement.For loop:
                Observe(
                    loop.Initializer.Target as SemanticExpression.Local,
                    loop.Initializer.Value,
                    integers,
                    rejected);
                Observe(
                    loop.Iterator.Target as SemanticExpression.Local,
                    loop.Iterator.Value,
                    integers,
                    rejected);
                Collect(loop.Body, integers, rejected);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    Collect(item.Body, integers, rejected);
                }

                Collect(selection.Default, integers, rejected);
                break;
            case StructuredStatement.Try guarded:
                Collect(guarded.Body, integers, rejected);
                Collect(guarded.Handler, integers, rejected);
                break;
        }
    }

    private static void Observe(
        SemanticExpression.Local? local,
        SemanticExpression value,
        Dictionary<int, TypeConstraint.Integer> integers,
        HashSet<int> rejected)
    {
        if (local is null
            || rejected.Contains(local.Id)
            || IsNonIntegerStorage(local.Type)
            || IsDefault(value))
        {
            return;
        }

        if (!TryInteger(value, integers, out var integer, local.Id))
        {
            rejected.Add(local.Id);
            integers.Remove(local.Id);
            return;
        }

        if (local.Type is TypeConstraint.Integer { Width: not 1 })
        {
            return;
        }

        if (integers.TryGetValue(local.Id, out var existing))
        {
            integers[local.Id] = existing.Width >= integer.Width ? existing : integer;
            return;
        }

        integers[local.Id] = integer;
    }

    private static bool IsNonIntegerStorage(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue or TypeConstraint.ManagedReference
            or TypeConstraint.ManagedByRef or TypeConstraint.Enum
            or TypeConstraint.NativePointer or TypeConstraint.Float => true,
        _ => false
    };

    private static bool IsDefault(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized"
        };

    /// <param name="self">正在被赋值的局部：作运算的一侧时（步进 <c>i = 1 + i</c>）不拦，它的整数性由别的定义决定。</param>
    private static bool TryInteger(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers,
        out TypeConstraint.Integer integer,
        int self = -1)
    {
        var peeled = Peel(expression);
        if (peeled is SemanticExpression.Constant { Value: { } raw }
            && SemanticConstants.TryInt64(raw, out var bits))
        {
            var width = bits is >= int.MinValue and <= int.MaxValue ? 32 : 64;
            integer = new TypeConstraint.Integer(
                width,
                Signedness.Signed,
                peeled.Evidence);
            return true;
        }

        if (peeled is SemanticExpression.Local local)
        {
            if (integers.TryGetValue(local.Id, out integer!))
            {
                return true;
            }

            if (local.Type is TypeConstraint.Integer { Width: not 1 } typed)
            {
                integer = typed;
                return true;
            }
        }

        if (peeled is SemanticExpression.Parameter
            {
                Type: TypeConstraint.Integer { Width: not 1 } parameter
            })
        {
            integer = parameter;
            return true;
        }

        if (peeled is SemanticExpression.Binary { Operator: "+" or "-" or "*" or "&" or "|" or "^" or "<<" or ">>" or ">>u" } arithmetic
            && Operand(arithmetic.Left) is { } left
            && Operand(arithmetic.Right) is { } right)
        {
            var width = Math.Max(left, right);
            width = arithmetic.Type is TypeConstraint.Integer { Width: > 1 and var own } ? Math.Max(width, own) : width;
            if (width > 1)
            {
                integer = new TypeConstraint.Integer(width, Signedness.Signed, arithmetic.Evidence);
                return true;
            }
        }

        integer = null!;
        return false;

        // 运算一侧的宽度：整数给它的宽度，被赋值的局部自己给 0（不定宽）；不是整数给 null。
        int? Operand(SemanticExpression operand) =>
            Peel(operand) is SemanticExpression.Local { Id: var id } && id == self && !integers.ContainsKey(id) ? 0
            : TryInteger(operand, integers, out var found, self) ? found.Width
            : null;
    }

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Unary
            {
                Operator: "truncate" or "zero_extend" or "sign_extend"
                    or "int_convert" or "uint_convert" or "cast"
            } unary)
        {
            return Peel(unary.Operand);
        }

        if (expression is SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit",
                Arguments: [var inner]
            })
        {
            return Peel(inner);
        }

        return expression;
    }

    private static StructuredStatement.Block Apply(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(statement => Apply(statement, integers)));

    private static StructuredStatement Apply(
        StructuredStatement statement,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = Apply(semantic.Statement, integers)
            },
            StructuredStatement.Block block => Apply(block, integers),
            StructuredStatement.If conditional => new StructuredStatement.If(
                Retype(conditional.Condition, integers),
                Apply(conditional.Then, integers),
                conditional.Else is { } otherwise ? Apply(otherwise, integers) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = Retype(loop.Condition, integers),
                Body = Apply(loop.Body, integers)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Condition = Retype(loop.Condition, integers),
                Body = Apply(loop.Body, integers)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)Apply(loop.Initializer, integers),
                Condition = Retype(loop.Condition, integers),
                Iterator = (SemanticStatement.Assign)Apply(loop.Iterator, integers),
                Body = Apply(loop.Body, integers)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Retype(selection.Selector, integers),
                Cases = selection.Cases
                    .Select(item => item with { Body = Apply(item.Body, integers) })
                    .ToImmutableArray(),
                Default = Apply(selection.Default, integers)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Apply(guarded.Body, integers),
                Handler = Apply(guarded.Handler, integers)
            },
            _ => statement
        };

    private static SemanticStatement Apply(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Retype(assign.Target, integers),
                Value = Retype(assign.Value, integers)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Retype(expression.Value, integers)
            },
            SemanticStatement.Return returned => returned with
            {
                Value = returned.Value is null ? null : Retype(returned.Value, integers)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Retype(thrown.Value, integers)
            },
            _ => statement
        };

    /// <summary>
    /// 整数运算节点自己也停在 Conflict / 未定（随停在 Conflict 的局部一起没定下来）：两侧收成整数之后它就是整数，宽度取两侧的
    /// （字面量按值放不放得进 int），有一侧是无符号局部 / 形参时取无符号。本来就定了类型的不动——那是指令本身的宽度。
    /// StaticShadowMap.RedistributeTileCentersEvenly 的 <c>array[(int)(object)(num6 + 1)]</c> 成 <c>array[num6 + 1]</c>。
    /// </summary>
    private static SemanticExpression Typed(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers)
    {
        if (!IsUntypedArithmetic(binary) || !TryInteger(binary, integers, out var integer))
        {
            return binary;
        }

        var unsigned = new[] { binary.Left, binary.Right }
            .Select(Peel)
            .Any(operand => operand is SemanticExpression.Local or SemanticExpression.Parameter
                && operand.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned });
        return binary with { Type = unsigned ? integer with { Signedness = Signedness.Unsigned } : integer };
    }

    private static bool IsUntypedArithmetic(SemanticExpression expression) =>
        expression is SemanticExpression.Binary
        {
            Type: TypeConstraint.Conflict or TypeConstraint.Unknown,
            Operator: "+" or "-" or "*" or "&" or "|" or "^" or "<<" or ">>" or ">>u"
        };

    /// <summary>
    /// 收成整数的局部换上整数类型，未定型的整数运算节点随之定型（自底向上；子表达式种类交给通用改写，不漏——
    /// 手写分派以前漏了 <c>new T(…)</c> 的实参、<c>new T[n]</c> 的长度、await、sret 与第二下标）。
    /// </summary>
    private static SemanticExpression Retype(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers) =>
        SemanticExpressionRewrite.Expression(expression, node => node switch
        {
            SemanticExpression.Local local when integers.TryGetValue(local.Id, out var integer) => local with { Type = integer },
            SemanticExpression.Binary binary => Typed(binary, integers),
            _ => node
        });
}
