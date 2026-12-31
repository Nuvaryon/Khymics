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
        SemanticExpression Rewrite(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.Local local
                || !types.TryGetValue(local.Id, out var type)
                || TypeConstraintShape.Same(local.Type, type))
            {
                return expression;
            }

            folded++;
            return local with { Type = type };
        }

        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = SemanticExpressionMap.Map(statement, Rewrite);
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
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup);
        var found = new Dictionary<int, TypeConstraint?>();
        var copies = new List<(int Destination, int Source)>();
        var notArray = SemanticMethodWalk.CollectAddressTakenLocals(method);
        // 两个具体数组类型合并出的 object[] 是公共基，不是擦除标注：再遇到具体类型
        // 时不能被拉回去，否则合并不幂等，收敛循环会在两个类型之间来回跳。
        var widened = new HashSet<int>();
        foreach (var (statement, scope) in SemanticMethodWalk.StatementsWithScope(method))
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
                        Mark(found, widened, destination.Id, destination.Type, coreLib);
                        Mark(found, widened, destination.Id, assign.Value.Type, coreLib);
                        if (assign.Value is SemanticExpression.NewArray created)
                        {
                            Mark(found, widened, destination.Id, created.Type, coreLib);
                        }
                    }

                    if (assign.Value is SemanticExpression.Local source)
                    {
                        copies.Add((destination.Id, source.Id));
                    }
                }
                else
                {
                    if (IsClearlyNotArrayType(assign.Target.Type) || IsClassInstance(assign.Target.Type, lookup))
                    {
                        foreach (var readLocal in SemanticExpressionWalk.All(assign.Value).OfType<SemanticExpression.Local>())
                        {
                            if (assign.Value is SemanticExpression.Local directRead && directRead.Id == readLocal.Id)
                            {
                                notArray.Add(readLocal.Id);
                            }
                        }
                    }

                    if (assign.Value is SemanticExpression.Local copied)
                    {
                        Mark(found, widened, copied.Id, assign.Target.Type, coreLib);
                    }
                }
            }
            else if (statement is SemanticStatement.Return
                {
                    Value: SemanticExpression.Local returned
                } && scope is not null)
            {
                Mark(found, widened, returned.Id, scope.ReturnType, coreLib);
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

                changed |= Propagate(found, widened, destination, source, coreLib);
                changed |= Propagate(found, widened, source, destination, coreLib);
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
    private static bool IsClearlyNotArrayType(TypeConstraint type) =>
        type is TypeConstraint.Integer
            or TypeConstraint.Float
            or TypeConstraint.Enum
            or TypeConstraint.ManagedValue;

    private static bool IsClearlyNotArray(SemanticExpression value)
    {
        if (IsNonIdentityPointerOrArithmetic(value))
        {
            return true;
        }

        if (ManagedArrayType.IsArray(value.Type))
        {
            return false;
        }

        if (value is SemanticExpression.Call call && IsComparisonCall(call))
        {
            return true;
        }

        return value is SemanticExpression.Binary { Operator: not "??" }
            or SemanticExpression.Unary
            or SemanticExpression.Constant
            || IsClearlyNotArrayType(value.Type);
    }

    internal static bool IsNonIdentityPointerOrArithmetic(SemanticExpression value)
    {
        while (value is SemanticExpression.Unary { Operator: "cast" or "copy" or "int_convert" or "uint_convert" } unary)
        {
            value = unary.Operand;
        }

        switch (value)
        {
            case SemanticExpression.Binary { Operator: not "??" } bin:
                if (bin.Operator == "+"
                    && (SemanticConstants.TryInt64(bin.Left, out var zLeft) && zLeft == 0
                        || SemanticConstants.TryInt64(bin.Right, out var zRight) && zRight == 0))
                {
                    return false;
                }

                if (bin.Operator == "-"
                    && SemanticConstants.TryInt64(bin.Right, out var zSub) && zSub == 0)
                {
                    return false;
                }

                return true;

            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub" or "arm64.store_writeback" or "arm64.load_writeback",
                    Arguments: [_, var delta, ..]
                }:
                return !(SemanticConstants.TryInt64(delta, out var zDelta) && zDelta == 0);

            default:
                return false;
        }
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
        TypeConstraint type,
        string coreLib)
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

        found[id] = Widen(existing, type, id, widened, coreLib);
    }

    /// <summary>
    /// 合并两个候选，并记下结果是不是"两个具体类型退出来的公共基"。
    /// </summary>
    private static TypeConstraint? Widen(
        TypeConstraint existing,
        TypeConstraint type,
        int id,
        HashSet<int> widened,
        string coreLib)
    {
        var merged = Merge(existing, type, coreLib);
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
    private static TypeConstraint? Merge(TypeConstraint existing, TypeConstraint type, string coreLib)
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
            new TypeConstraint.ManagedReference(ObjectKeyFor(existing, coreLib), existing.Evidence),
            out var shared)
            ? new TypeConstraint.ManagedReference(shared, existing.Evidence)
            : null;
    }

    private static TypeKey ObjectKeyFor(TypeConstraint hint, string coreLib)
    {
        if (hint is TypeConstraint.ManagedReference { Type: { } key }
            && TypeKey.IsCoreLibAssembly(key.Assembly))
        {
            return new TypeKey(key.Assembly, "System", "Object");
        }

        return new TypeKey(coreLib, "System", "Object");
    }

    private static bool IsReferenceElement(TypeConstraint element) =>
        element is TypeConstraint.ManagedReference;

    private static bool IsObjectElement(TypeConstraint element) =>
        element is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } } or TypeConstraint.ManagedReference { Type.FullName: "System.Object" };

    private static bool Propagate(
        Dictionary<int, TypeConstraint?> found,
        HashSet<int> widened,
        int from,
        int to,
        string coreLib)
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
        var merged = Widen(existing, type, to, widened, coreLib);
        if (TypeConstraintShape.Same(existing, merged))
        {
            return false;
        }

        found[to] = merged;
        return true;
    }
}
