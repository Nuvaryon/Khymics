using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把计数 <c>for</c> 的循环变量收成整数。
///
/// il2cpp（2020–6000）把 <c>for (int i = 0; i &lt; n; i++)</c> 编进 64 位寄存器，
/// SSA 再和别的宽度并成 Conflict。发射层看到 <c>object i</c>，步进就只能写成
/// <c>i = (long)((long)i + 1L)</c>，C# 也不能对 object 做 <c>i++</c>。
///
/// 判据只看循环自己：初值是整数、条件是整数上界（Length / GetValues / 整型局部）、
/// 步进是 ±1。不猜脚本、不改已经是托管类型的迭代器。
/// </summary>
public sealed class StructuredForIteratorTypingPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var integers = new Dictionary<int, TypeConstraint.Integer>();
        Collect(body, integers);
        return integers.Count == 0 ? body : Apply(body, integers);
    }

    private static void Collect(
        StructuredStatement statement,
        Dictionary<int, TypeConstraint.Integer> integers)
    {
        switch (statement)
        {
            case StructuredStatement.For loop
                when loop.Initializer.Target is SemanticExpression.Local iterator
                    && TryIntegerCounter(loop, iterator) is { } integer:
                integers.TryAdd(iterator.Id, integer);
                Collect(loop.Body, integers);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    Collect(child, integers);
                }

                break;
            case StructuredStatement.If conditional:
                Collect(conditional.Then, integers);
                if (conditional.Else is { } otherwise)
                {
                    Collect(otherwise, integers);
                }

                break;
            case StructuredStatement.While loop:
                Collect(loop.Body, integers);
                break;
            case StructuredStatement.DoWhile loop:
                Collect(loop.Body, integers);
                break;
            case StructuredStatement.For loop:
                Collect(loop.Body, integers);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    Collect(item.Body, integers);
                }

                Collect(selection.Default, integers);
                break;
            case StructuredStatement.Try guarded:
                Collect(guarded.Body, integers);
                Collect(guarded.Handler, integers);
                break;
        }
    }

    private static TypeConstraint.Integer? TryIntegerCounter(
        StructuredStatement.For loop,
        SemanticExpression.Local iterator)
    {
        if (IsNonCountable(iterator.Type)
            || !IsIntegerValue(loop.Initializer.Value)
            || !IsUnitStep(loop.Iterator, iterator.Id)
            || !TryIntegerBound(loop.Condition, iterator.Id, out var bound))
        {
            return null;
        }

        if (iterator.Type is TypeConstraint.Integer { Width: 32 } already)
        {
            return already;
        }

        // ARM64 把 int 循环变量放进 X 寄存器。上界是 CLR 的 Length/Count
        // （或 Length - 1）时，源码就是 32 位；真正的 long 上界保持 64。
        var width = bound is TypeConstraint.Integer { Width: 64 } ? 64 : 32;
        return new TypeConstraint.Integer(width, Signedness.Signed, iterator.Evidence);
    }

    /// <summary>
    /// 指针、浮点、托管对象上的 for 不是 C# 计数循环。已经是枚举的迭代器
    /// 也不改——源码就是 <c>for (E e = …)</c>。
    /// </summary>
    private static bool IsNonCountable(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue or TypeConstraint.ManagedReference
            or TypeConstraint.ManagedByRef or TypeConstraint.Enum
            or TypeConstraint.NativePointer or TypeConstraint.Float => true,
        _ => false
    };

    private static bool IsIntegerValue(SemanticExpression expression)
    {
        var peeled = Peel(expression);
        return peeled is SemanticExpression.Constant { Value: { } value }
                && value is byte or sbyte or short or ushort or int or uint or long or ulong
            || peeled.Type is TypeConstraint.Integer { Width: not 1 }
            || peeled is SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized"
            };
    }

    private static bool IsUnitStep(SemanticStatement.Assign iterator, int localId)
    {
        if (Peel(iterator.Value) is not SemanticExpression.Binary
            {
                Operator: "+" or "-"
            } binary)
        {
            return false;
        }

        var left = Peel(binary.Left);
        var right = Peel(binary.Right);
        return binary.Operator == "+"
            && (IsLocal(left, localId) && IsOne(right)
                || IsOne(left) && IsLocal(right, localId))
            || binary.Operator == "-"
                && IsLocal(left, localId)
                && IsOne(right);
    }

    private static bool TryIntegerBound(
        SemanticExpression condition,
        int iteratorId,
        out TypeConstraint bound)
    {
        bound = condition.Type;
        if (Peel(condition) is not SemanticExpression.Binary
            {
                Operator: "<" or "<=" or ">" or ">="
            } compare)
        {
            return false;
        }

        var left = Peel(compare.Left);
        var right = Peel(compare.Right);
        if (IsLocal(left, iteratorId) && !UsesLocal(right, iteratorId))
        {
            bound = CountLikeType(right) ?? right.Type;
            return IsIntegerBound(right);
        }

        if (IsLocal(right, iteratorId) && !UsesLocal(left, iteratorId))
        {
            bound = CountLikeType(left) ?? left.Type;
            return IsIntegerBound(left);
        }

        return false;
    }

    private static bool IsIntegerBound(SemanticExpression expression)
    {
        var peeled = Peel(expression);
        if (peeled is SemanticExpression.Binary
            {
                Operator: "+" or "-"
            } binary)
        {
            if (IsIntegerLiteral(binary.Right))
            {
                return IsIntegerBound(binary.Left);
            }

            if (binary.Operator == "+" && IsIntegerLiteral(binary.Left))
            {
                return IsIntegerBound(binary.Right);
            }
        }

        if (CountLikeType(peeled) is not null)
        {
            return true;
        }

        if (peeled.Type is TypeConstraint.Integer { Width: not 1 })
        {
            return true;
        }

        if (peeled is SemanticExpression.Call { DisplayName: "GetValues" })
        {
            return true;
        }

        if (peeled is SemanticExpression.Constant)
        {
            return true;
        }

        return peeled is SemanticExpression.Local or SemanticExpression.Parameter
            && peeled.Type is TypeConstraint.Integer { Width: not 1 }
                or TypeConstraint.Unknown
                or TypeConstraint.Conflict;
    }

    /// <summary>
    /// <c>s.Length</c> / <c>list.Count</c> 在 CLR 里是 Int32。ARM64 把
    /// <c>i &lt; Length - 1</c> 算成 i64 并不改变上界是 32 位计数。
    /// </summary>
    private static TypeConstraint? CountLikeType(SemanticExpression expression)
    {
        var peeled = Peel(expression);
        if (peeled is SemanticExpression.Binary
            {
                Operator: "+" or "-"
            } binary)
        {
            if (IsIntegerLiteral(binary.Right))
            {
                return CountLikeType(binary.Left);
            }

            if (binary.Operator == "+" && IsIntegerLiteral(binary.Left))
            {
                return CountLikeType(binary.Right);
            }
        }

        if (peeled is SemanticExpression.Call
            {
                DisplayName: "get_Length" or "get_Count" or "Length" or "Count"
            })
        {
            return new TypeConstraint.Integer(32, Signedness.Signed, peeled.Evidence);
        }

        if (peeled is SemanticExpression.Field
            {
                Key.Name: "Length" or "Count" or "_size"
            })
        {
            return new TypeConstraint.Integer(32, Signedness.Signed, peeled.Evidence);
        }

        return peeled.Type is TypeConstraint.Integer { Width: not 1 } integer
            ? integer
            : null;
    }

    private static bool IsIntegerLiteral(SemanticExpression expression) =>
        Peel(expression) is SemanticExpression.Constant { Value: { } value }
        && SemanticConstants.TryInt64(value, out _);

    private static bool IsLocal(SemanticExpression expression, int id) =>
        expression is SemanticExpression.Local local && local.Id == id;

    private static bool IsOne(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && SemanticConstants.TryInt64(value, out var number)
        && number == 1;

    private static bool UsesLocal(SemanticExpression expression, int id)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.Local { Id: var local } && local == id)
            {
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Unary
            {
                Operator: "truncate" or "zero_extend" or "sign_extend"
                    or "float_convert" or "int_convert" or "uint_convert" or "cast"
            } unary)
        {
            return Peel(unary.Operand);
        }

        if (expression is SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit",
                Arguments: [var callInner]
            })
        {
            return Peel(callInner);
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "op_Implicit" or "op_Explicit" or "abi.return_cast",
                Arguments: [var intrinsicInner]
            })
        {
            return Peel(intrinsicInner);
        }

        return expression;
    }

    private static bool IsIntegerConversion(string op) =>
        op is "truncate" or "zero_extend" or "sign_extend"
            or "int_convert" or "uint_convert" or "cast";

    /// <summary>
    /// 步进 <c>i + 1</c> 的结果常停在 Conflict。发射层拿这个类型决定能不能写成
    /// <c>i++</c>，必须跟迭代器一起收成整数。
    /// </summary>
    private static bool KeepsWideArithmetic(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers) =>
        binary.Operator is "*" or "/" or "%" or "&" or "|" or "^" or "<<" or ">>"
        && binary.Type is TypeConstraint.Integer { Width: 64 }
        && (NarrowedIterator(binary.Left, integers) || NarrowedIterator(binary.Right, integers));

    private static bool NarrowedIterator(
        SemanticExpression operand,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers) =>
        Peel(operand) is SemanticExpression.Local local
        && integers.TryGetValue(local.Id, out var integer)
        && integer.Width < 64;

    private static SemanticExpression Widened(
        SemanticExpression operand,
        TypeConstraint type,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers) =>
        operand is SemanticExpression.Local local && integers.TryGetValue(local.Id, out var integer) && integer.Width < 64
            ? new SemanticExpression.Unary("sign_extend", operand, type, operand.Evidence)
            : operand;

    private static TypeConstraint RetypedArithmetic(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers)
    {
        if (binary.Operator is not ("+" or "-" or "*" or "/" or "%"
                or "&" or "|" or "^" or "<<" or ">>")
            || binary.Type is TypeConstraint.NativePointer or TypeConstraint.ManagedByRef)
        {
            return binary.Type;
        }

        if (Peel(binary.Left) is SemanticExpression.Local left
            && integers.TryGetValue(left.Id, out var fromLeft))
        {
            return fromLeft;
        }

        return Peel(binary.Right) is SemanticExpression.Local right
            && integers.TryGetValue(right.Id, out var fromRight)
                ? fromRight
                : binary.Type;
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
                Value = NarrowIteratorConstant(
                    assign.Target,
                    Retype(assign.Value, integers),
                    integers)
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
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = store.Arguments
                    .Select(item => Retype(item, integers))
                    .ToImmutableArray()
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Retype(branch.Condition, integers)
            },
            _ => statement
        };

    private static SemanticExpression Retype(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers) =>
        expression switch
        {
            SemanticExpression.Local local
                when integers.TryGetValue(local.Id, out var integer) =>
                local with { Type = integer },
            SemanticExpression.Unary unary
                when IsIntegerConversion(unary.Operator)
                    && Peel(unary.Operand) is SemanticExpression.Local local
                    && integers.ContainsKey(local.Id) =>
                Retype(unary.Operand, integers),
            SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit",
                Arguments: [var converted]
            } when Peel(converted) is SemanticExpression.Local implicitLocal
                && integers.ContainsKey(implicitLocal.Id)
                && expression.Type is TypeConstraint.Integer
                    or TypeConstraint.Unknown
                    or TypeConstraint.Conflict =>
                Retype(converted, integers),
            // 确定是 64 位的乘除、位运算（LLVM 把 i % 15 强度削减成 (i * 0x88888889) >> 35）：迭代器收窄成 32 位之后
            // 这条运算仍是 64 位的，收窄它就成了会溢出的 32 位乘法。保留运算的宽度，迭代器写成 (long)i。
            // 加减照旧跟着收窄：步进 i + 1 要写成 i++，下标偏移 i - 1 在 32 位上取模一致。
            // 移位量只取低几位（A64 的 LSLV / ASRV / LSRV 与 C# 的移位都按宽度取模）：迭代器当移位量时不必扩展回 long，
            // 扩展了只多出 rtW >> (int)i 这层转换。
            SemanticExpression.Binary binary when KeepsWideArithmetic(binary, integers) => binary with
            {
                Left = Widened(Retype(binary.Left, integers), binary.Type, integers),
                Right = binary.Operator is "<<" or ">>"
                    ? Retype(binary.Right, integers)
                    : Widened(Retype(binary.Right, integers), binary.Type, integers)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Retype(binary.Left, integers),
                Right = Retype(binary.Right, integers),
                Type = RetypedArithmetic(binary, integers)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Retype(unary.Operand, integers)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is null ? null : Retype(call.Receiver, integers),
                Arguments = call.Arguments
                    .Select(item => Retype(item, integers))
                    .ToImmutableArray()
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments
                    .Select(item => Retype(item, integers))
                    .ToImmutableArray()
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is null ? null : Retype(field.Receiver, integers)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Retype(element.Array, integers),
                Index = Retype(element.Index, integers),
                Second = element.Second is { } trailing ? Retype(trailing, integers) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = created.Arguments
                    .Select(item => Retype(item, integers))
                    .ToImmutableArray()
            },
            SemanticExpression.NewArray array => array.MapOperands(operand => Retype(operand, integers)),
            _ => expression
        };

    /// <summary>
    /// 迭代器已经收成 32 位时，初值 <c>1L</c> 必须跟着写成 32 位，否则发射出
    /// <c>int i = 1L</c>（CS0266）。
    /// </summary>
    private static SemanticExpression NarrowIteratorConstant(
        SemanticExpression target,
        SemanticExpression value,
        IReadOnlyDictionary<int, TypeConstraint.Integer> integers)
    {
        if (target is not SemanticExpression.Local local
            || !integers.TryGetValue(local.Id, out var integer)
            || integer.Width >= 64
            || value is not SemanticExpression.Constant constant
            || !SemanticConstants.TryInt64(constant.Value, out var number))
        {
            return value;
        }

        if (integer.Width == 32
            && number is >= int.MinValue and <= int.MaxValue)
        {
            return constant with
            {
                Value = (int)number,
                Type = integer,
                Evidence = constant.Evidence.Union(integer.Evidence)
            };
        }

        return value;
    }
}
