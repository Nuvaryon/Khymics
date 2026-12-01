using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ArrayLocalRetypingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把已经能定成 <c>T[]</c> 的局部类型写回每一次使用。
///
/// <c>il2cpp_array_new</c> 折成 <c>new T[n]</c> 之后，SSA 仍会把指针抄进
/// callee-saved / φ 局部，那些拷贝的类型还是 <c>object</c>。
/// <c>load.unknown(copy, 24)</c> 和 <c>store.unknown(v, copy, 40)</c> 因此对不上
/// 数组布局。类型一写回去，Length / 元素读写和越界检查就能按同一套协议收。
/// </summary>
public static class ArrayLocalRetyping
{
    public static ArrayLocalRetypingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var types = Infer(method, lookup);
        if (types.Count == 0)
        {
            return new ArrayLocalRetypingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Rewrite(statement, types, ref folded);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new ArrayLocalRetypingResult(method, 0)
            : new ArrayLocalRetypingResult(
                rewritten.Count == 0
                    ? method
                    : SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    internal static Dictionary<int, TypeConstraint> Infer(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        var found = new Dictionary<int, TypeConstraint?>();
        var copies = new List<(int Destination, int Source)>();
        var notArray = new HashSet<int>();
        // 两个具体数组类型合并出的 object[] 是公共基，不是擦除标注：再遇到具体类型
        // 时不能被拉回去，否则合并不幂等，收敛循环会在两个类型之间来回跳。
        var widened = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign assign)
            {
                if (assign.Target is SemanticExpression.Local destination)
                {
                    if (IsClearlyNotArray(assign.Value) || IsClassInstance(assign.Value.Type, lookup))
                    {
                        notArray.Add(destination.Id);
                    }
                    else
                    {
                        Mark(found, widened, destination.Id, destination.Type);
                        Mark(found, widened, destination.Id, assign.Value.Type);
                        if (assign.Value is SemanticExpression.NewArray created)
                        {
                            Mark(found, widened, destination.Id, created.Type);
                        }
                    }

                    if (assign.Value is SemanticExpression.Local source)
                    {
                        copies.Add((destination.Id, source.Id));
                    }
                }
                else if (assign.Value is SemanticExpression.Local copied)
                {
                    Mark(found, widened, copied.Id, assign.Target.Type);
                }
            }
            else if (statement is SemanticStatement.Return
                {
                    Value: SemanticExpression.Local returned
                })
            {
                Mark(found, widened, returned.Id, method.ReturnType);
            }
        }

        bool changed;
        do
        {
            changed = false;
            foreach (var (destination, source) in copies)
            {
                if (notArray.Contains(source))
                {
                    // 回边上 `x = cond` 会把数组指针那格和 0/1 写到同一个 SSA 名。
                    // 只把目的地作废，不能顺着把真正的 T[] 源也抹掉。
                    changed |= notArray.Add(destination);
                    if (found.ContainsKey(destination))
                    {
                        found[destination] = null;
                    }

                    continue;
                }

                if (notArray.Contains(destination))
                {
                    continue;
                }

                changed |= Propagate(found, widened, destination, source);
                changed |= Propagate(found, widened, source, destination);
            }
        }
        while (changed);

        foreach (var id in notArray)
        {
            found[id] = null;
        }

        return found
            .Where(entry => entry.Value is not null)
            .ToDictionary(entry => entry.Key, entry => entry.Value!);
    }

    /// <summary>
    /// 比较、整数、取反这类定义成不了数组指针。ARM64 常把 <c>op_Inequality</c>
    /// 的 0/1 写回刚才装着 <c>T[]</c> 的那个寄存器，双向拷贝会把 bool 定成
    /// <c>T[]</c>，发射就变成 <c>FromPointer&lt;T[]&gt;(cond ? 1 : 0)</c>。
    /// </summary>
    private static bool IsClearlyNotArray(SemanticExpression value)
    {
        if (ManagedArrayType.IsArray(value.Type))
        {
            return false;
        }

        if (value is SemanticExpression.Call call && IsComparisonCall(call))
        {
            return true;
        }

        return value is SemanticExpression.Binary
            or SemanticExpression.Unary
            or SemanticExpression.Constant
            || value.Type is TypeConstraint.Integer
                or TypeConstraint.Float
                or TypeConstraint.Enum
                or TypeConstraint.ManagedValue { Type.FullName: "System.Boolean" };
    }

    /// <summary>
    /// 值的类型是认得出的一个类（不是 object / System.Array、查得到不是接口）：类的实例不是数组。<c>x0 = list.get_Item(i)</c>
    /// 经汇合的寄存器拷贝连到别处定成 <c>char[]</c> 的局部时，不能顺着拷贝把它也定成 <c>char[]</c>（g3 RTLFixerTool 随后把
    /// <c>item.tashkeel</c> 当 char[] 上对不上的字段读化掉，写成了 <c>(object)item == (object)1615</c>）。
    /// </summary>
    private static bool IsClassInstance(TypeConstraint type, IInstanceFieldLookup? lookup) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
        && !ManagedArrayType.IsArray(type)
        && !(key.Namespace == "System" && key.Name is "Object" or "Array")
        && lookup?.IsInterface(key) == false;

    private static bool IsComparisonCall(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        var mark = name.LastIndexOf('.');
        var simple = mark >= 0 ? name[(mark + 1)..] : name;
        return simple is "op_Equality" or "op_Inequality"
            or "op_GreaterThan" or "op_GreaterThanOrEqual"
            or "op_LessThan" or "op_LessThanOrEqual";
    }

    private static void Mark(
        Dictionary<int, TypeConstraint?> found,
        HashSet<int> widened,
        int id,
        TypeConstraint type)
    {
        if (!ManagedArrayType.IsArray(type))
        {
            return;
        }

        if (!found.TryGetValue(id, out var existing))
        {
            found[id] = type;
            return;
        }

        if (existing is null
            || widened.Contains(id)
            || TypeConstraintShape.Same(existing, type))
        {
            return;
        }

        found[id] = Widen(existing, type, id, widened);
    }

    /// <summary>
    /// 合并两个候选，并记下结果是不是"两个具体类型退出来的公共基"。
    /// </summary>
    private static TypeConstraint? Widen(
        TypeConstraint existing,
        TypeConstraint type,
        int id,
        HashSet<int> widened)
    {
        var merged = Merge(existing, type);
        if (merged is not null
            && IsObjectArray(merged)
            && !IsObjectArray(existing)
            && !IsObjectArray(type))
        {
            widened.Add(id);
        }

        return merged;
    }

    private static bool IsObjectArray(TypeConstraint type) =>
        ManagedArrayType.TryElement(type, out var element) && IsObjectElement(element);

    /// <summary>
    /// 同一个 SSA 名上出现两种数组类型。
    ///
    /// 引用元素的数组在 CLR 里是协变的（<c>T[]</c> 可以赋给 <c>object[]</c>），
    /// codegen 因此经常把 <c>GetComponentsInChildren&lt;T&gt;()</c> 的返回标成
    /// <c>Object[]</c>，随后又从字段读回具体的 <c>T[]</c>，两次写进同一个寄存器。
    /// 这不是两个不同的数组：<c>max_length</c>@24、元素区@32、引用元素宽 8
    /// 三者完全一致，作废掉只会让 Length 和元素访问全部退回 <c>load.unknown</c>。
    ///
    /// 一侧是 <c>object[]</c> 时取另一侧（更具体，且擦除方向合法）；两侧都具体
    /// 就退到公共基 <c>object[]</c>。值类型元素不协变、元素宽也不同，
    /// 只要有一侧是值类型数组且两者不同，仍旧作废。
    /// </summary>
    private static TypeConstraint? Merge(TypeConstraint existing, TypeConstraint type)
    {
        if (!ManagedArrayType.TryElement(existing, out var left)
            || !ManagedArrayType.TryElement(type, out var right)
            || !IsReferenceElement(left)
            || !IsReferenceElement(right))
        {
            return null;
        }

        if (IsObjectElement(left))
        {
            return type;
        }

        if (IsObjectElement(right))
        {
            return existing;
        }

        return ManagedArrayType.TryCreate(
            new TypeConstraint.ManagedReference(ObjectKey, existing.Evidence),
            out var shared)
            ? new TypeConstraint.ManagedReference(shared, existing.Evidence)
            : null;
    }

    private static readonly TypeKey ObjectKey =
        new("System.Private.CoreLib", "System", "Object");

    private static bool IsReferenceElement(TypeConstraint element) =>
        element is TypeConstraint.ManagedReference;

    private static bool IsObjectElement(TypeConstraint element) =>
        element is TypeConstraint.ManagedReference { Type.FullName: "System.Object" };

    private static bool Propagate(
        Dictionary<int, TypeConstraint?> found,
        HashSet<int> widened,
        int from,
        int to)
    {
        if (!found.TryGetValue(from, out var type) || type is null)
        {
            return false;
        }

        if (!found.TryGetValue(to, out var existing))
        {
            found[to] = type;
            return true;
        }

        if (existing is null
            || widened.Contains(to)
            || TypeConstraintShape.Same(existing, type))
        {
            return false;
        }

        // 合并结果只可能是两侧之一或公共基，取值集合有限；再按结构比较判是否真变，
        // 不然每轮都报"变了"，收敛循环就停不下来。
        var merged = Widen(existing, type, to, widened);
        if (TypeConstraintShape.Same(existing, merged))
        {
            return false;
        }

        found[to] = merged;
        return true;
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeConstraint> types,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Rewrite(assign.Target, types, ref folded),
                Value = Rewrite(assign.Value, types, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, types, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, types, ref folded) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, types, ref folded) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, types, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, types, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, TypeConstraint> types,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], types, ref folded);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticStatement> RewriteLambdaBody(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, TypeConstraint> types,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], types, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> types,
        ref int folded)
    {
        if (expression is SemanticExpression.Local local
            && types.TryGetValue(local.Id, out var type)
            && !TypeConstraintShape.Same(local.Type, type))
        {
            folded++;
            expression = local with { Type = type };
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, types, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, types, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, types, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, types, ref folded),
                Right = Rewrite(binary.Right, types, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, types, ref folded) },
            SemanticExpression.NewObject created =>
                created with { Arguments = Rewrite(created.Arguments, types, ref folded) },
            SemanticExpression.NewArray created => created with
            {
                Length = Rewrite(created.Length, types, ref folded),
                ExtraLengths = Rewrite(created.ExtraLengths, types, ref folded),
                Elements = Rewrite(created.Elements, types, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, types, ref folded) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, types, ref folded),
                Index = Rewrite(element.Index, types, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, types, ref folded) : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambdaBody(lambda.Body, types, ref folded)
            },
            SemanticExpression.Await awaitExpression => awaitExpression with
            {
                Expression = Rewrite(awaitExpression.Expression, types, ref folded)
            },
            _ => expression
        };
    }
}
