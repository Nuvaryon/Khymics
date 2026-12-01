using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 汇合时共用一个寄存器的几颗值拆成各自的局部之后，按各段自己的定义定类型。
///
/// 下沉的公共代码（两条臂的虚调用沉到汇合块 blr 一次）让接收者经 φ 并进一个局部，类型取了各定义的公共超类型
/// （<c>activeSubPanel</c> 与 <c>currentNavigationController</c> 合成 <c>ConfiguredMonoBehaviour</c>）。调用拆回各臂、web 拆开之后，
/// 每段只剩一种定义，合并出来的类型却还挂着：虚槽在基类上查不到，查到了也要补一次强转。
/// 合并的类型是寄存器分配的产物，不是源码里的声明，所以只动这次拆分改了定义集的局部：每次赋值都是同一个引用类型 T、
/// T 能当原类型用（metadata 的超类型闭包）时，这段定成 T。
/// 值类型同理：一个 v 寄存器一条路上装整颗 Rect（<c>ldr q4</c>）、另一条路上装一个 float 分量，并出来的局部定成 f32；拆开之后
/// 每次赋值都是同一颗值类型 T 的那段定成 T，否则 HFA 打包按 f32 把整颗值截成第 0 个分量。
/// </summary>
public static class SplitWebTyping
{
    public static SemanticMethod Apply(SemanticMethod before, SemanticMethod after, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(before);
        ArgumentNullException.ThrowIfNull(after);
        if (ReferenceEquals(before, after))
        {
            return after;
        }

        var countsBefore = Assignments(before).ToDictionary(pair => pair.Key, pair => pair.Value.Count);
        var context = after.Method.DeclaringType;
        var narrowed = new Dictionary<int, TypeConstraint>();
        foreach (var (id, values) in Assignments(after))
        {
            if (countsBefore.GetValueOrDefault(id) == values.Count)
            {
                continue;
            }

            if (values[0].Type is TypeConstraint.ManagedValue { Type: { } valueType } whole
                && !IsPrimitive(valueType)
                && values.All(value => value.Type is TypeConstraint.ManagedValue { Type: { } other } && other.Equals(valueType)))
            {
                narrowed[id] = whole;
                continue;
            }

            // 引用收窄要查超类型闭包，没有字段查询就不做。
            if (lookup is null
                || values[0].Type is not TypeConstraint.ManagedReference { Type: { } type } reference
                || values.Any(value => value.Type is not TypeConstraint.ManagedReference { Type: { } other } || !other.Equals(type)))
            {
                continue;
            }

            narrowed[id] = reference;
        }

        // 引用：每次出现都得是能装下 T 的引用类型，换成 T 只是收窄。值类型：每次出现都还是合并出来的标量 / 没定型（或已是 T）。
        foreach (var local in after.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>())
        {
            if (!narrowed.TryGetValue(local.Id, out var type))
            {
                continue;
            }

            var keeps = type switch
            {
                TypeConstraint.ManagedReference { Type: { } wanted } => local.Type is TypeConstraint.ManagedReference { Type: { } held }
                    && (held.Equals(wanted) || lookup?.IsAssignableTo(wanted, held, context) == true),
                // 合并出来的是另一颗非基元值类型（JToken.ToObject 各 case 的 16 字节 op_Explicit 结果都经 x0：并成 BigInteger，拆开后
                // TimeSpan? 那段还挂着 BigInteger，装箱认不出）：值类型之间没有子类型，这段每次定义都是 T，寄存器里就是 T。
                TypeConstraint.ManagedValue { Type: var wanted } => local.Type is TypeConstraint.Float or TypeConstraint.Unknown
                    || local.Type is TypeConstraint.ManagedValue { Type: var held } && (held.Equals(wanted) || !IsPrimitive(held)),
                _ => false
            };
            if (!keeps)
            {
                narrowed.Remove(local.Id);
            }
        }

        return narrowed.Count == 0
            ? after
            : SemanticExpressionMap.Map(after, expression =>
                expression is SemanticExpression.Local local && narrowed.TryGetValue(local.Id, out var type)
                    ? local with { Type = type }
                    : expression);
    }

    /// <summary>基元按标量处理（<c>System.Single</c> 这颗值类型就是 float），不在这里换。</summary>
    private static bool IsPrimitive(TypeKey type) =>
        type.Namespace == "System"
        && type.Name is "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32"
            or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr";

    private static Dictionary<int, List<SemanticExpression>> Assignments(SemanticMethod method)
    {
        var result = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!result.TryGetValue(target.Id, out var values))
                {
                    result[target.Id] = values = [];
                }

                values.Add(value);
            }
        }

        return result;
    }
}
