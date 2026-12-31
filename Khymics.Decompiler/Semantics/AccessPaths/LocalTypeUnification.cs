using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 引擎二（类型）的第一步：同一个局部的类型按 id 统一。
///
/// 语义 IR 里每次出现的局部各自带类型，某一趟把定义重定型（<c>GenArrayNew</c> 的返回
/// <c>System.Array</c> → <c>ObscuredInt[,]</c>）时，别处的出现可能还停在旧类型上，后面按使用点类型查布局的趟
/// 就会失败。局部的值在各出现之间不变，所以：所有出现里恰好有一种硬托管类型（具体类 / 数组，不是
/// object / Array），且每次赋值的值类型与它一致或更弱时，把更弱的出现（Unknown、64 位整数、原生指针、
/// object / Array）改成它。只消除矛盾，不发明类型；有两种不同的硬类型就不动。
///
/// 非基元的值类型同理：寄存器里装着的小结构体，按寄存器用的那几次出现停在 64 位整数 / Unknown 上
/// （SkillDataSO 的 <c>x0 = arr[i]</c> 定成 <c>SkillUpgradeData</c>，比较里那次还是 <c>truncate(x0:i64)</c>），
/// 那就是这颗值的首个寄存器字（位切片寄存器格按值类型解成字段）。值类型只收这两种弱出现：
/// 原生指针 / 引用类型的出现说明那颗值是它的地址，不是它。
/// </summary>
public static class LocalTypeUnification
{
    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IAbiLayoutClassifier? abi = null,
        int? pointerSize = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerBits = SemanticLayoutHelper.ResolvePointerSize(method, null, abi, pointerSize) * 8;
        var strong = new Dictionary<int, TypeConstraint>();
        var conflicted = new HashSet<int>();
        foreach (var expr in SemanticMethodWalk.AllStatements(method)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            switch (expr)
            {
                case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed }:
                    conflicted.Add(addressed.Id);
                    break;
                case SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary
                    when SemanticMethodWalk.IsAddressTakenUnary(unary):
                    conflicted.Add(operand.Id);
                    break;
                case SemanticExpression.Local local when IsStrong(local.StorageType):
                    if (strong.TryGetValue(local.Id, out var seen) && !SameStrong(seen, local.StorageType))
                    {
                        conflicted.Add(local.Id);
                    }

                    strong.TryAdd(local.Id, local.StorageType);
                    break;
            }
        }

        // out/ref 实参写入不在 Assign 左侧出现，不能跨活区间强行统一。
        conflicted.UnionWith(SemanticDefinitions.ByRefArguments(method));

        foreach (var statement in SemanticMethodWalk.AllStatements(method))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && strong.TryGetValue(target.Id, out var type)
                && !IsCompatibleAssignedValue(type, target.StorageType,
                    value is SemanticExpression.Local read ? read.WithoutRefinement() : value, pointerBits))
            {
                conflicted.Add(target.Id);
            }
        }

        // 非严格 SSA：有使用没被定义覆盖的局部，同号在别处可能是另一个值，不统一。
        conflicted.UnionWith(DefinitionCoverage.Uncovered(method));
        foreach (var id in conflicted)
        {
            strong.Remove(id);
        }

        if (strong.Count == 0)
        {
            return (method, 0);
        }

        var folded = 0;
        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement => SemanticExpressionRewrite.Statement(statement, expression =>
            {
                if (expression is SemanticExpression.Local local
                    && strong.TryGetValue(local.Id, out var unified)
                    && IsWeakFor(unified, local.StorageType, pointerBits))
                {
                    folded++;
                    var storage = local.WithoutRefinement() with { Type = unified };
                    return ReferenceEquals(local.StorageType, local.Type) ? storage : storage.AtRead(local.Type);
                }

                return expression;
            }, descendIntoLambdas: true))]
        }).ToList();
        return folded == 0
            ? (method, 0)
            : (SemanticReachability.WithBlocks(method, blocks), folded);
    }

    /// <summary>
    /// 校验对硬类型局部 <paramref name="strong"/> 的单次赋值右值是否相容：
    /// 避免把复用寄存器上另一活区间的真实 64 位整数 / 算术 / <c>object</c> / <c>System.Array</c> / 非托管指针定义误判为“弱出现”并压扁成 <paramref name="strong"/>。
    /// </summary>
    private static bool IsCompatibleAssignedValue(
        TypeConstraint strong,
        TypeConstraint targetType,
        SemanticExpression value,
        int pointerBits)
    {
        if (ArrayLocalRetyping.IsNonIdentityPointerOrArithmetic(value))
        {
            return false;
        }

        if (SameStrong(strong, value.Type))
        {
            return true;
        }

        if (!IsWeakFor(strong, value.Type, pointerBits))
        {
            return false;
        }

        if (strong is TypeConstraint.ManagedValue)
        {
            return value.Type is TypeConstraint.Unknown
                || (value is SemanticExpression.Local
                    or SemanticExpression.RuntimeIntrinsic
                    or SemanticExpression.Call { Method: null }
                    && value.Type is TypeConstraint.Integer { Width: var w } && w == pointerBits);
        }

        // ManagedReference: null / 0 常量恒相容
        if (value is SemanticExpression.Constant c
            && (c.Value is null || (AccessPathFacts.TryInteger(c, out var zero) && zero == 0)))
        {
            return true;
        }

        // 明确的非引用运算 / 常量 / 地址
        if (value is SemanticExpression.Constant
            or SemanticExpression.Binary
            or SemanticExpression.AddressOf
            or SemanticExpression.StackAlloc
            or SemanticExpression.Unary { Operator: not ("cast" or "copy" or "as") })
        {
            return false;
        }

        if (value.Type is TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null })
        {
            return true;
        }

        if (value.Type is TypeConstraint.ManagedReference { Type: { } rhsKey })
        {
            if (rhsKey.FullName == "System.Array")
            {
                return ManagedArrayType.IsArray(strong)
                    && (SameStrong(strong, targetType) || value is SemanticExpression.Call or SemanticExpression.Local);
            }

            if (rhsKey.FullName == "System.Object")
            {
                return SameStrong(strong, targetType) || value is SemanticExpression.Local;
            }
        }

        // Integer(64) / NativePointer(null): 仅当右值是未解析临时/局部拷贝，或该次赋值目标已明确带硬类型（如窄化后的调用结果）时才相容；
        // 真正的 long / void* 形参、字段或已解析调用赋给弱目标说明是另一个活区间。
        return value is SemanticExpression.Local
            or SemanticExpression.RuntimeIntrinsic
            or SemanticExpression.Call { Method: null }
            || SameStrong(strong, targetType);
    }

    private static bool IsStrong(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key } && !IsGenericRoot(key)
        || type is TypeConstraint.ManagedValue { Type: var value } && !IsPrimitiveValue(value);

    /// <summary>对 <paramref name="strong"/> 这种硬类型来说，<paramref name="type"/> 这次出现是不是只是没定下来。</summary>
    private static bool IsWeakFor(TypeConstraint strong, TypeConstraint type, int pointerBits) =>
        strong is TypeConstraint.ManagedValue
            ? type is TypeConstraint.Unknown
                || (type is TypeConstraint.Integer { Width: var w } && w == pointerBits)
                || (type is TypeConstraint.Conflict conflict && IsRefinableConflict(conflict))
            : IsWeak(type, pointerBits);

    private static bool IsPrimitiveValue(Model.TypeKey key) =>
        key.Namespace == "System"
        && key.Name is "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32"
            or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr" or "Void";

    private static bool IsWeak(TypeConstraint type, int pointerBits) => type switch
    {
        TypeConstraint.Unknown or TypeConstraint.NativePointer { Pointee: null } => true,
        TypeConstraint.Integer { Width: var w } when w == pointerBits => true,
        TypeConstraint.Conflict conflict => IsRefinableConflict(conflict),
        TypeConstraint.ManagedReference { Type: null } => true,
        TypeConstraint.ManagedReference { Type: { } key } => IsGenericRoot(key),
        _ => false
    };

    private static bool IsRefinableConflict(TypeConstraint type, int depth = 0) =>
        depth < 8 && type switch
        {
            TypeConstraint.Unknown or TypeConstraint.NativePointer or TypeConstraint.Integer or TypeConstraint.Float => true,
            TypeConstraint.Conflict conflict => IsRefinableConflict(conflict.Left, depth + 1)
                && IsRefinableConflict(conflict.Right, depth + 1),
            _ => false
        };

    private static bool IsGenericRoot(Model.TypeKey key) =>
        key.FullName is "System.Object" or "System.Array";

    private static bool SameStrong(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.ManagedReference { Type: var a }
            && right is TypeConstraint.ManagedReference { Type: var b }
            && AccessPathFacts.SameType(a, b)
        || left is TypeConstraint.ManagedValue { Type: var x }
            && right is TypeConstraint.ManagedValue { Type: var y }
            && AccessPathFacts.SameType(x, y);
}
