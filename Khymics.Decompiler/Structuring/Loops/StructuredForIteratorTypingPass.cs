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
public sealed partial class StructuredForIteratorTypingPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var disallowed = CollectDisallowedLocals(body);
        body = RewriteHighWordCounters(body, disallowed);
        body = NarrowWidenedIntegers(body, context, disallowed);

        var integers = new Dictionary<int, TypeConstraint.Integer>();
        Collect(body, integers);
        if (integers.Count == 0)
        {
            return body;
        }

        foreach (var id in disallowed)
        {
            integers.Remove(id);
        }

        return integers.Count == 0 ? body : Apply(body, integers);
    }

    private static HashSet<int> CollectDisallowedLocals(StructuredStatement.Block body)
    {
        var disallowed = new HashSet<int>();
        var dummyParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, disallowed, dummyParams);
        foreach (var expr in StructuredExpressionWalk.All(body))
        {
            if (expr is SemanticExpression.Lambda lambda)
            {
                foreach (var inner in lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All)
                    .Concat(lambda.StructuredBody is { } sb ? StructuredExpressionWalk.All(sb) : [])
                    .OfType<SemanticExpression.Local>())
                {
                    disallowed.Add(inner.Id);
                }
            }
        }

        CollectBoundLocals(body, disallowed);
        return disallowed;
    }

    private static void CollectBoundLocals(StructuredStatement statement, HashSet<int> disallowed)
    {
        switch (statement)
        {
            case StructuredStatement.ForEach loop:
                if (loop.Item is { } item)
                {
                    disallowed.Add(item.Id);
                }

                break;
            case StructuredStatement.Using scope:
                disallowed.Add(scope.Resource.Id);
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is { } ex)
                {
                    disallowed.Add(ex.Id);
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var c in guarded.Catches)
                    {
                        if (c.Exception is { } ce)
                        {
                            disallowed.Add(ce.Id);
                        }
                    }
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectBoundLocals(child, disallowed);
                }

                return;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectBoundLocals(child, disallowed);
        }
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
            case StructuredStatement.ForEach loop:
                Collect(loop.Body, integers);
                break;
            case StructuredStatement.Using scope:
                Collect(scope.Body, integers);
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
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        Collect(clause.Body, integers);
                    }
                }
                else
                {
                    Collect(guarded.Handler, integers);
                }

                if (guarded.EffectiveFinally is { } fin)
                {
                    Collect(fin, integers);
                }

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

        if (iterator.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false } already)
        {
            var needsRetype = loop.Initializer.Value.Type is not TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false }
                || loop.Iterator.Value.Type is not TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false }
                || StructuredExpressionWalk.All(loop).OfType<SemanticExpression.Local>()
                    .Any(l => l.Id == iterator.Id && l.Type is not TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false })
                || StructuredExpressionWalk.All(loop).OfType<SemanticExpression.Binary>()
                    .Any(b => b.Type is TypeConstraint.Conflict or TypeConstraint.Unknown
                        && (Peel(b.Left) is SemanticExpression.Local bl && bl.Id == iterator.Id
                            || Peel(b.Right) is SemanticExpression.Local br && br.Id == iterator.Id));
            return needsRetype ? already : null;
        }

        if (iterator.Type is TypeConstraint.Integer { Width: 32 } alreadyOther)
        {
            return alreadyOther;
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
        // The narrowing on each step is observable at the signed upper bound.
        TypeConstraint.Integer { Width: < 32 } or TypeConstraint.Integer { IsCharacter: true } => true,
        TypeConstraint.Integer { Signedness: Signedness.Unsigned } => true,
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
            if (left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                || compare.Operator is "<u" or "<=u" or ">u" or ">=u")
            {
                return false;
            }

            bound = CountLikeType(right) ?? right.Type;
            return !IsUnsignedOrFloatBound(right, bound) && IsIntegerBound(right);
        }

        if (IsLocal(right, iteratorId) && !UsesLocal(left, iteratorId))
        {
            if (right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                || compare.Operator is "<u" or "<=u" or ">u" or ">=u")
            {
                return false;
            }

            bound = CountLikeType(left) ?? left.Type;
            return !IsUnsignedOrFloatBound(left, bound) && IsIntegerBound(left);
        }

        return false;
    }

    private static bool IsUnsignedOrFloatBound(SemanticExpression expr, TypeConstraint bound) =>
        bound is TypeConstraint.Float
            or TypeConstraint.Integer { IsCharacter: true }
        || (bound is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            && Peel(expr) is not SemanticExpression.Constant)
        || expr.Type is TypeConstraint.Float
            or TypeConstraint.Integer { IsCharacter: true };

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
        binary.Operator is "*" or "/" or "/u" or "%" or "%u" or "&" or "|" or "^" or "<<" or ">>" or ">>u"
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
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(extra => (SemanticStatement.Assign)Apply(extra, integers))],
                Condition = Retype(loop.Condition, integers),
                Iterator = (SemanticStatement.Assign)Apply(loop.Iterator, integers),
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(extra => (SemanticStatement.Assign)Apply(extra, integers))],
                Body = Apply(loop.Body, integers)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Collection = Retype(loop.Collection, integers),
                Body = Apply(loop.Body, integers)
            },
            StructuredStatement.Using scope => scope with
            {
                Initializer = Retype(scope.Initializer, integers),
                Body = Apply(scope.Body, integers)
            },
            StructuredStatement.GotoCase { CaseValue: { } caseValue } gotoCase => gotoCase with
            {
                CaseValue = Retype(caseValue, integers)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Retype(selection.Selector, integers),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = [.. item.Matches.Select(match => Retype(match, integers))],
                        Body = Apply(item.Body, integers)
                    })
                    .ToImmutableArray(),
                Default = Apply(selection.Default, integers)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Apply(guarded.Body, integers),
                Handler = Apply(guarded.Handler, integers),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Filter = clause.Filter is { } filter ? Retype(filter, integers) : null,
                        Body = Apply(clause.Body, integers)
                    })],
                Finally = guarded.Finally is { } finallyBlock ? Apply(finallyBlock, integers) : null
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
                    && integers.TryGetValue(local.Id, out var targetInt)
                    && !IsNarrowingOrSignChangingConversion(unary, targetInt) =>
                Retype(unary.Operand, integers),
            SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit",
                Arguments: [var converted]
            } when Peel(converted) is SemanticExpression.Local implicitLocal
                && integers.TryGetValue(implicitLocal.Id, out var implTarget)
                && expression.Type is TypeConstraint.Integer implInt
                && !implInt.IsCharacter
                && implInt.Width >= implTarget.Width
                && (implInt.Width > implTarget.Width || implInt.Signedness == implTarget.Signedness) =>
                Retype(converted, integers),
            SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit",
                Arguments: [var converted]
            } when Peel(converted) is SemanticExpression.Local implicitLocal
                && integers.ContainsKey(implicitLocal.Id)
                && expression.Type is TypeConstraint.Unknown or TypeConstraint.Conflict =>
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
                    .ToImmutableArray(),
                StructureReturn = call.StructureReturn is null ? null : Retype(call.StructureReturn, integers)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments
                    .Select(item => Retype(item, integers))
                    .ToImmutableArray(),
                StructureReturn = intrinsic.StructureReturn is null ? null : Retype(intrinsic.StructureReturn, integers)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is null ? null : Retype(field.Receiver, integers)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Retype(element.Array, integers),
                Index = Retype(element.Index, integers),
                Second = element.Second is { } trailing ? Retype(trailing, integers) : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : [.. element.ExtraIndices.Select(item => Retype(item, integers))]
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = created.Arguments
                    .Select(item => Retype(item, integers))
                    .ToImmutableArray()
            },
            SemanticExpression.NewArray array => array.MapOperands(operand => Retype(operand, integers)),
            SemanticExpression.AddressOf addressOf => addressOf with { Target = Retype(addressOf.Target, integers) },
            SemanticExpression.Dereference deref => deref with { Pointer = Retype(deref.Pointer, integers) },
            SemanticExpression.StackAlloc stackAlloc => stackAlloc with { Count = Retype(stackAlloc.Count, integers) },
            SemanticExpression.Await awaited => awaited with { Expression = Retype(awaited.Expression, integers) },
            _ => expression
        };

    private static bool IsNarrowingOrSignChangingConversion(
        SemanticExpression.Unary unary,
        TypeConstraint.Integer target)
    {
        if (unary.Type is TypeConstraint.Integer result)
        {
            if (result.IsCharacter)
            {
                return true;
            }

            if (result.Width < target.Width)
            {
                return true;
            }

            if (result.Width == target.Width && result.Signedness == Signedness.Unsigned && target.Signedness == Signedness.Signed)
            {
                return true;
            }

            return false;
        }

        // Unknown / Conflict 类型只在已知非截断/非转无符号算子上安全剥离。
        return unary.Type is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
            || unary.Operator is "truncate" or "uint_convert";
    }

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
            || constant.Value is null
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

    private static StructuredStatement.Block RewriteHighWordCounters(
        StructuredStatement.Block body,
        HashSet<int> disallowed)
    {
        var assigns = new Dictionary<int, List<SemanticStatement.Assign>>();
        var nonAssignWritten = new HashSet<int>();
        var candidateLocals = new Dictionary<int, SemanticExpression.Local>();

        void CollectStatements(StructuredStatement stmt)
        {
            switch (stmt)
            {
                case StructuredStatement.Block blk:
                    foreach (var s in blk.Statements)
                    {
                        CollectStatements(s);
                    }
                    return;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local loc } assign }:
                    if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsEmpty: true })
                    {
                        return;
                    }

                    if (loc.Type is TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unsigned, IsCharacter: false })
                    {
                        candidateLocals.TryAdd(loc.Id, loc);
                        if (!assigns.TryGetValue(loc.Id, out var list))
                        {
                            assigns[loc.Id] = list = [];
                        }
                        list.Add(assign);
                    }
                    else
                    {
                        nonAssignWritten.Add(loc.Id);
                    }
                    return;
                case StructuredStatement.For forLoop:
                    CollectStatements(new StructuredStatement.Semantic(forLoop.Initializer, forLoop.Evidence));
                    if (!forLoop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in forLoop.ExtraInitializers)
                        {
                            CollectStatements(new StructuredStatement.Semantic(extra, forLoop.Evidence));
                        }
                    }
                    CollectStatements(new StructuredStatement.Semantic(forLoop.Iterator, forLoop.Evidence));
                    if (!forLoop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extraIt in forLoop.ExtraIterators)
                        {
                            CollectStatements(new StructuredStatement.Semantic(extraIt, forLoop.Evidence));
                        }
                    }
                    CollectStatements(forLoop.Body);
                    return;
            }

            var immediateExprs = ImmediateHeaderExpressions(stmt);
            foreach (var writtenId in StructuredLocalWrites.AnalyzeWrites(
                immediateExprs,
                stmt is StructuredStatement.Semantic semChild ? semChild.Statement : null).Locals)
            {
                nonAssignWritten.Add(writtenId);
            }

            foreach (var ch in StructuredBlocks.Children(stmt))
            {
                CollectStatements(ch);
            }
        }

        CollectStatements(body);
        if (candidateLocals.Count == 0)
        {
            return body;
        }

        var accepted = new HashSet<int>();
        foreach (var (id, loc) in candidateLocals)
        {
            if (disallowed.Contains(id)
                || nonAssignWritten.Contains(id)
                || !assigns.TryGetValue(id, out var defs)
                || defs.Count < 2)
            {
                continue;
            }

            var hasInit = false;
            var hasStep = false;
            var defsOk = true;
            foreach (var a in defs)
            {
                if (TryHighWordInit(a.Value, id, out _))
                {
                    hasInit = true;
                }
                else if (TryHighWordStep(a.Value, id, out _, out _))
                {
                    hasStep = true;
                }
                else
                {
                    defsOk = false;
                    break;
                }
            }

            if (!defsOk || !hasInit || !hasStep)
            {
                continue;
            }

            var readCount = 0;
            var readsOk = true;
            void CheckExpr(SemanticExpression expr, SemanticExpression? parent)
            {
                if (!readsOk)
                {
                    return;
                }

                if (expr is SemanticExpression.Binary { Operator: ">>", Left: SemanticExpression.Local sLoc, Right: var shAmt } shift
                    && sLoc.Id == id
                    && SemanticConstants.TryInt64(shAmt, out var amt) && amt == 32)
                {
                    if (shift.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                        || parent is SemanticExpression.Unary
                        {
                            Operator: "truncate" or "cast" or "uint_convert" or "zero_extend",
                            Type: TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                        })
                    {
                        readsOk = false;
                        return;
                    }

                    readCount++;
                    return;
                }

                if (expr is SemanticExpression.Local l && l.Id == id)
                {
                    readsOk = false;
                    return;
                }

                foreach (var child in SemanticExpressionWalk.Children(expr))
                {
                    CheckExpr(child, expr);
                }
            }

            void WalkReads(StructuredStatement stmt)
            {
                if (!readsOk)
                {
                    return;
                }

                if (stmt is StructuredStatement.Block blk)
                {
                    foreach (var s in blk.Statements)
                    {
                        WalkReads(s);
                    }
                    return;
                }

                if (stmt is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Expression
                        {
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "__test.keep_alive__" }
                        }
                    })
                {
                    return;
                }

                if (stmt is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local tLoc } assignStmt }
                    && tLoc.Id == id)
                {
                    if (TryHighWordInit(assignStmt.Value, id, out var init32))
                    {
                        CheckExpr(init32, null);
                    }
                    return;
                }

                if (stmt is StructuredStatement.For fl)
                {
                    WalkReads(new StructuredStatement.Semantic(fl.Initializer, fl.Evidence));
                    if (!fl.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var ex in fl.ExtraInitializers)
                        {
                            WalkReads(new StructuredStatement.Semantic(ex, fl.Evidence));
                        }
                    }
                    CheckExpr(fl.Condition, null);
                    WalkReads(new StructuredStatement.Semantic(fl.Iterator, fl.Evidence));
                    if (!fl.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var exIt in fl.ExtraIterators)
                        {
                            WalkReads(new StructuredStatement.Semantic(exIt, fl.Evidence));
                        }
                    }
                    WalkReads(fl.Body);
                    return;
                }

                foreach (var root in ImmediateHeaderExpressions(stmt))
                {
                    CheckExpr(root, null);
                }

                foreach (var ch in StructuredBlocks.Children(stmt))
                {
                    WalkReads(ch);
                }
            }

            WalkReads(body);
            if (readsOk && readCount > 0)
            {
                accepted.Add(id);
            }
        }

        if (accepted.Count == 0)
        {
            return body;
        }

        static IEnumerable<SemanticExpression> ImmediateHeaderExpressions(StructuredStatement st) => st switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var aVal } } => [aVal],
            StructuredStatement.Semantic sem => SemanticExpressionWalk.Roots(sem.Statement),
            StructuredStatement.If iff => [iff.Condition],
            StructuredStatement.While w => [w.Condition],
            StructuredStatement.DoWhile dw => [dw.Condition],
            StructuredStatement.ForEach fe => [fe.Collection],
            StructuredStatement.Using u => [u.Initializer],
            StructuredStatement.Switch sw => sw.Cases.SelectMany(c => c.Matches).Prepend(sw.Selector),
            StructuredStatement.GotoCase { CaseValue: { } cv } => [cv],
            StructuredStatement.Try tr => tr.Catches.IsDefaultOrEmpty
                ? []
                : tr.Catches.Where(c => c.Filter is not null).Select(c => c.Filter!),
            _ => []
        };

        SemanticStatement RewriteHighWordSem(SemanticStatement sem)
        {
            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc } assignStmt
                && accepted.Contains(tLoc.Id))
            {
                var i32 = new TypeConstraint.Integer(32, Signedness.Signed, tLoc.Evidence);
                var newTarget = tLoc with { Type = i32 };
                if (assignStmt.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsEmpty: true } uninit)
                {
                    return assignStmt with { Target = newTarget, Value = uninit with { Type = i32 } };
                }

                if (TryHighWordInit(assignStmt.Value, tLoc.Id, out var init32))
                {
                    return assignStmt with { Target = newTarget, Value = RewriteHighWordExpr(init32) };
                }

                if (TryHighWordStep(assignStmt.Value, tLoc.Id, out var op, out var step32))
                {
                    var absStep = step32 < 0 ? -(long)step32 : step32;
                    var effectiveOp = step32 < 0 ? (op == "+" ? "-" : "+") : op;
                    if (absStep <= int.MaxValue)
                    {
                        return assignStmt with
                        {
                            Target = newTarget,
                            Value = new SemanticExpression.Binary(
                                effectiveOp,
                                newTarget,
                                new SemanticExpression.Constant((int)absStep, i32, assignStmt.Value.Evidence),
                                i32,
                                assignStmt.Value.Evidence)
                        };
                    }
                }
            }

            return sem switch
            {
                SemanticStatement.Assign a => a with { Target = RewriteHighWordExpr(a.Target), Value = RewriteHighWordExpr(a.Value) },
                SemanticStatement.Expression e => e with { Value = RewriteHighWordExpr(e.Value) },
                SemanticStatement.Return r => r with { Value = r.Value is null ? null : RewriteHighWordExpr(r.Value) },
                SemanticStatement.Throw t => t with { Value = RewriteHighWordExpr(t.Value) },
                SemanticStatement.StoreIntrinsic st => st with { Arguments = [.. st.Arguments.Select(RewriteHighWordExpr)] },
                SemanticStatement.ConditionalBranch cb => cb with { Condition = RewriteHighWordExpr(cb.Condition) },
                _ => sem
            };
        }

        SemanticExpression RewriteHighWordExpr(SemanticExpression expr)
        {
            if (expr is SemanticExpression.Unary
                {
                    Operator: "truncate" or "cast" or "int_convert",
                    Type: TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } dst32,
                    Operand: var truncOp
                }
                && ((truncOp is SemanticExpression.Binary { Operator: ">>", Left: SemanticExpression.Local uLoc, Right: var uAmt }
                        && accepted.Contains(uLoc.Id)
                        && SemanticConstants.TryInt64(uAmt, out var uShift) && uShift == 32)
                    || (truncOp is SemanticExpression.Unary { Operator: "sign_extend", Operand: SemanticExpression.Local uLoc2 }
                        && accepted.Contains(uLoc2.Id)
                        && (uLoc = uLoc2) is not null)))
            {
                return uLoc with { Type = dst32 };
            }

            if (expr is SemanticExpression.Binary { Operator: ">>", Left: SemanticExpression.Local sLoc, Right: var sAmt } shift
                && accepted.Contains(sLoc.Id)
                && SemanticConstants.TryInt64(sAmt, out var sShift) && sShift == 32)
            {
                var i32 = new TypeConstraint.Integer(32, Signedness.Signed, sLoc.Evidence);
                var narrowed = sLoc with { Type = i32 };
                return shift.Type is TypeConstraint.Integer { Width: 32 }
                    ? narrowed
                    : new SemanticExpression.Unary("sign_extend", narrowed, shift.Type, shift.Evidence);
            }

            return expr switch
            {
                SemanticExpression.Unary u => u with { Operand = RewriteHighWordExpr(u.Operand) },
                SemanticExpression.Binary b => b with { Left = RewriteHighWordExpr(b.Left), Right = RewriteHighWordExpr(b.Right) },
                SemanticExpression.Call c => c with
                {
                    Receiver = c.Receiver is null ? null : RewriteHighWordExpr(c.Receiver),
                    Arguments = [.. c.Arguments.Select(RewriteHighWordExpr)],
                    StructureReturn = c.StructureReturn is null ? null : RewriteHighWordExpr(c.StructureReturn)
                },
                SemanticExpression.RuntimeIntrinsic r => r with
                {
                    Arguments = [.. r.Arguments.Select(RewriteHighWordExpr)],
                    StructureReturn = r.StructureReturn is null ? null : RewriteHighWordExpr(r.StructureReturn)
                },
                SemanticExpression.Field f => f with { Receiver = f.Receiver is null ? null : RewriteHighWordExpr(f.Receiver) },
                SemanticExpression.ArrayElement a => a with
                {
                    Array = RewriteHighWordExpr(a.Array),
                    Index = RewriteHighWordExpr(a.Index),
                    Second = a.Second is null ? null : RewriteHighWordExpr(a.Second),
                    ExtraIndices = a.ExtraIndices.IsDefaultOrEmpty ? a.ExtraIndices : [.. a.ExtraIndices.Select(RewriteHighWordExpr)]
                },
                SemanticExpression.NewObject n => n with { Arguments = [.. n.Arguments.Select(RewriteHighWordExpr)] },
                SemanticExpression.NewArray na => na.MapOperands(RewriteHighWordExpr),
                SemanticExpression.AddressOf ao => ao with { Target = RewriteHighWordExpr(ao.Target) },
                SemanticExpression.Dereference d => d with { Pointer = RewriteHighWordExpr(d.Pointer) },
                SemanticExpression.StackAlloc sa => sa with { Count = RewriteHighWordExpr(sa.Count) },
                SemanticExpression.Await aw => aw with { Expression = RewriteHighWordExpr(aw.Expression) },
                SemanticExpression.Local l when accepted.Contains(l.Id) =>
                    l with { Type = new TypeConstraint.Integer(32, Signedness.Signed, l.Evidence) },
                _ => expr
            };
        }

        StructuredStatement.Block RewriteBlock(StructuredStatement.Block blk) =>
            blk with
            {
                Statements = [.. blk.Statements.Select(RewriteStmt)]
            };

        StructuredStatement RewriteStmt(StructuredStatement st) => st switch
        {
            StructuredStatement.Block b => RewriteBlock(b),
            StructuredStatement.Semantic s => s with { Statement = RewriteHighWordSem(s.Statement) },
            StructuredStatement.If iff => iff with
            {
                Condition = RewriteHighWordExpr(iff.Condition),
                Then = RewriteBlock(iff.Then),
                Else = iff.Else is null ? null : RewriteBlock(iff.Else)
            },
            StructuredStatement.While w => w with
            {
                Condition = RewriteHighWordExpr(w.Condition),
                Body = RewriteBlock(w.Body)
            },
            StructuredStatement.DoWhile dw => dw with
            {
                Condition = RewriteHighWordExpr(dw.Condition),
                Body = RewriteBlock(dw.Body)
            },
            StructuredStatement.For fl => fl with
            {
                Initializer = (SemanticStatement.Assign)RewriteHighWordSem(fl.Initializer),
                ExtraInitializers = fl.ExtraInitializers.IsDefaultOrEmpty
                    ? fl.ExtraInitializers
                    : [.. fl.ExtraInitializers.Select(a => (SemanticStatement.Assign)RewriteHighWordSem(a))],
                Condition = RewriteHighWordExpr(fl.Condition),
                Iterator = (SemanticStatement.Assign)RewriteHighWordSem(fl.Iterator),
                ExtraIterators = fl.ExtraIterators.IsDefaultOrEmpty
                    ? fl.ExtraIterators
                    : [.. fl.ExtraIterators.Select(a => (SemanticStatement.Assign)RewriteHighWordSem(a))],
                Body = RewriteBlock(fl.Body)
            },
            StructuredStatement.Switch sw => sw with
            {
                Selector = RewriteHighWordExpr(sw.Selector),
                Cases = [.. sw.Cases.Select(c => c with { Body = RewriteBlock(c.Body) })],
                Default = RewriteBlock(sw.Default)
            },
            StructuredStatement.Try tr => tr with
            {
                Body = RewriteBlock(tr.Body),
                Handler = RewriteBlock(tr.Handler),
                Catches = tr.Catches.IsDefaultOrEmpty
                    ? tr.Catches
                    : [.. tr.Catches.Select(c => c with
                    {
                        Filter = c.Filter is null ? null : RewriteHighWordExpr(c.Filter),
                        Body = RewriteBlock(c.Body)
                    })],
                Finally = tr.Finally is null ? null : RewriteBlock(tr.Finally)
            },
            _ => st
        };

        return RewriteBlock(body);

        static bool TryHighWordInit(SemanticExpression rhs, int targetId, out SemanticExpression init32)
        {
            init32 = default!;
            if (SemanticConstants.TryInt64(rhs, out var rawConst) && (rawConst & 0xFFFFFFFFL) == 0)
            {
                var i32 = new TypeConstraint.Integer(32, Signedness.Signed, rhs.Evidence);
                init32 = new SemanticExpression.Constant(unchecked((int)(rawConst >> 32)), i32, rhs.Evidence);
                return true;
            }

            if (TryShiftedIntBase(rhs, targetId, out init32))
            {
                return true;
            }

            if (rhs is SemanticExpression.Binary { Operator: ("+" or "-") and var bOp, Left: var bLeft, Right: var bRight })
            {
                SemanticExpression? baseExpr = null;
                long signedOffset = 0;
                if (TryShiftedIntBase(bLeft, targetId, out var leftBase)
                    && SemanticConstants.TryInt64(bRight, out var rightConst)
                    && (rightConst & 0xFFFFFFFFL) == 0)
                {
                    baseExpr = leftBase;
                    var d = unchecked((int)(rightConst >> 32));
                    signedOffset = bOp == "-" ? -(long)d : d;
                }
                else if (bOp == "+"
                    && SemanticConstants.TryInt64(bLeft, out var leftConst)
                    && (leftConst & 0xFFFFFFFFL) == 0
                    && TryShiftedIntBase(bRight, targetId, out var rightBase))
                {
                    baseExpr = rightBase;
                    signedOffset = unchecked((int)(leftConst >> 32));
                }

                if (baseExpr is not null && signedOffset >= int.MinValue && signedOffset <= int.MaxValue)
                {
                    if (signedOffset == 0)
                    {
                        init32 = baseExpr;
                        return true;
                    }

                    var i32 = new TypeConstraint.Integer(32, Signedness.Signed, rhs.Evidence);
                    if (signedOffset > 0)
                    {
                        init32 = new SemanticExpression.Binary(
                            "+",
                            baseExpr,
                            new SemanticExpression.Constant((int)signedOffset, i32, rhs.Evidence),
                            i32,
                            rhs.Evidence);
                        return true;
                    }

                    if (-signedOffset <= int.MaxValue)
                    {
                        init32 = new SemanticExpression.Binary(
                            "-",
                            baseExpr,
                            new SemanticExpression.Constant((int)(-signedOffset), i32, rhs.Evidence),
                            i32,
                            rhs.Evidence);
                        return true;
                    }
                }
            }

            return false;
        }

        static bool TryShiftedIntBase(SemanticExpression expr, int targetId, out SemanticExpression base32)
        {
            base32 = default!;
            if (expr is SemanticExpression.Binary { Operator: "<<", Left: var shLeft, Right: var shRight }
                && SemanticConstants.TryInt64(shRight, out var amt) && amt == 32
                && !SemanticExpressionWalk.All(shLeft).Any(e => e is SemanticExpression.Local l && l.Id == targetId))
            {
                var peeled = shLeft;
                while (peeled is SemanticExpression.Unary
                    {
                        Operator: "sign_extend" or "zero_extend" or "int_convert" or "cast",
                        Operand: var inner
                    }
                    && inner.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false })
                {
                    peeled = inner;
                }

                if (peeled.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed, IsCharacter: false })
                {
                    base32 = peeled;
                    return true;
                }
            }

            return false;
        }

        static bool TryHighWordStep(SemanticExpression rhs, int targetId, out string op, out int step32)
        {
            op = "+";
            step32 = 0;
            if (rhs is not SemanticExpression.Binary { Operator: "+" or "-" } bin)
            {
                return false;
            }

            long rawDelta;
            if (bin.Left is SemanticExpression.Local lLeft && lLeft.Id == targetId
                && SemanticConstants.TryInt64(bin.Right, out rawDelta))
            {
                op = bin.Operator;
            }
            else if (bin.Operator == "+"
                && bin.Right is SemanticExpression.Local lRight && lRight.Id == targetId
                && SemanticConstants.TryInt64(bin.Left, out rawDelta))
            {
                op = "+";
            }
            else
            {
                return false;
            }

            if (rawDelta == 0 || (rawDelta & 0xFFFFFFFFL) != 0)
            {
                return false;
            }

            step32 = unchecked((int)(rawDelta >> 32));
            return step32 != 0;
        }
    }
}
