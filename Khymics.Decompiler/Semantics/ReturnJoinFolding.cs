using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record ReturnJoinFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「两臂给同一个局部赋返回值，再跳进只 return 它的汇合块」收成各臂直接 return。
///
/// il2cpp 的 bool 返回常是 <c>x0=1 / x0=0</c> 再共用一条 <c>ret</c>。源码是
/// <c>return true</c> / <c>return false</c>。结构化把光秃 return 当自然单出口，
/// 不会去拆；这里只动「前驱末尾刚写了被返回的那个局部」的边，事先算好的
/// <c>if (c) A(); else B(); return x;</c> 不会被拆成两份 return。
///
/// 返回类型与寄存器类型不同时（返回枚举、小结构体），汇合块是 <c>return abi.return_cast(x)</c>：沉进各臂时这层
/// 「转成返回类型」原样包在各臂的值外面（<c>return abi.return_cast(2)</c>，发射端按返回类型写字面量）。只沉字面量类的值
/// （常量、零值占位、常量两臂的选择），或值与返回类型都是标量、都是引用的（引用到 object 只是隐式引用转换：TinyJson 的
/// ParseAnonymousValue 各臂返回 List / Dictionary / string，不沉就并成一个定成公共接口的局部，<c>Add</c> 都找不到）：
/// 结构体当 float 返回（HFA 只取了 x 分量）、打包进 x0 的 <c>int?</c>，
/// 这层是按位重解释，拆成几处 return 只是把同一个写不出来的转换抄几遍（UIAnimation 的 <c>return (float)vector3</c>）。
///
/// 另一类菱形：一臂已经收成 <c>return src</c>，另一臂还留着从未读过的
/// <c>T tmp = new T(...)</c> 再落到那条 return。源码是各臂各自 return
/// （枚举器 <c>get_Current</c> 的 Array / Object 臂）。值类型构造没有副作用，
/// 未读的那颗就是这一臂的返回值。不绑某个脚本或类型名。
/// </summary>
public static class ReturnJoinFolding
{
    public static ReturnJoinFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var returned = ReturnOnlyLocals(method);
        var returnBlocks = ReturnOnlyBlocks(method);
        var unread = CollectUnreadLocals(method);
        if (returned.Count == 0 && returnBlocks.Count == 0)
        {
            return new ReturnJoinFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            if (TrySink(block, returned, out var next)
                || TrySinkUnusedConstructedValue(
                    block,
                    method.ReturnType,
                    returnBlocks,
                    returned,
                    unread,
                    out next))
            {
                folded++;
                rewritten[block.Id] = next;
            }
        }

        return folded == 0
            ? new ReturnJoinFoldingResult(method, 0)
            : new ReturnJoinFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static Dictionary<int, ReturnedLocal> ReturnOnlyLocals(SemanticMethod method)
    {
        var result = new Dictionary<int, ReturnedLocal>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Length == 1
                && block.Statements[0] is SemanticStatement.Return { Value: { } value }
                && value switch
                {
                    SemanticExpression.Local local => new ReturnedLocal(local.Id, null),
                    SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Local local] } cast =>
                        new ReturnedLocal(local.Id, cast),
                    _ => (ReturnedLocal?)null
                } is { } returned)
            {
                result[block.Id] = returned;
            }
        }

        return result;
    }

    /// <summary>汇合块 return 的局部；返回值外面包着 <c>abi.return_cast</c> 时连同它一起记下。</summary>
    private readonly record struct ReturnedLocal(int Id, SemanticExpression.RuntimeIntrinsic? Cast)
    {
        public SemanticExpression Wrap(SemanticExpression value) =>
            Cast is null ? value : Cast with { Arguments = [value] };
    }

    private static bool TrySink(
        SemanticBlock block,
        IReadOnlyDictionary<int, ReturnedLocal> returned,
        out SemanticBlock rewritten)
    {
        rewritten = block;
        if (block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch branch
            || !returned.TryGetValue(branch.TargetBlock, out var local)
            || block.Statements[^2] is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: var value
            } assign
            || target.Id != local.Id
            || local.Cast is { } cast
                && !LiteralLike(value)
                && !(IsScalar(value.Type) && IsScalar(cast.Type))
                && !(value.Type is TypeConstraint.ManagedReference && cast.Type is TypeConstraint.ManagedReference))
        {
            return false;
        }

        // 汇合局部的类型就是那次赋值的意思：引用类型局部上的 0 是 null。沉成各臂的 return 之后没有局部了，
        // 常量得自己带着它——写成 null 字面量，而不是带引用类型的整数 0（那会被写成 (T)0）。
        if (value is SemanticExpression.Constant { Type: TypeConstraint.Integer or TypeConstraint.Unknown } zero
            && target.Type is TypeConstraint.ManagedReference
            && SemanticConstants.TryInt64(zero, out var bits)
            && bits == 0)
        {
            value = zero with { Value = null, Type = target.Type };
        }

        var statements = block.Statements[..^2]
            .Add(new SemanticStatement.Return(
                local.Wrap(value),
                assign.Evidence.Union(branch.Evidence)));
        rewritten = new SemanticBlock(block.Id, statements, block.ExceptionSuccessors);
        return true;
    }

    private static bool LiteralLike(SemanticExpression value) =>
        value is SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true }
        || value is SemanticExpression.RuntimeIntrinsic
        {
            Name: "ssa.select" or "cselect",
            Arguments: [_, SemanticExpression.Constant, SemanticExpression.Constant]
        };

    private static bool IsScalar(TypeConstraint type) =>
        type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum;

    private static HashSet<int> ReturnOnlyBlocks(SemanticMethod method)
    {
        var result = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Length == 1
                && block.Statements[0] is SemanticStatement.Return)
            {
                result.Add(block.Id);
            }
        }

        return result;
    }

    private static HashSet<int> CollectUnreadLocals(SemanticMethod method)
    {
        var assigned = new HashSet<int>();
        var read = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign)
            {
                assigned.Add(target.Id);
                foreach (var expression in SemanticExpressionWalk.All(assign.Value))
                {
                    if (expression is SemanticExpression.Local local)
                    {
                        read.Add(local.Id);
                    }
                }

                continue;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local local)
                {
                    read.Add(local.Id);
                }
            }
        }

        assigned.ExceptWith(read);
        return assigned;
    }

    /// <summary>
    /// <c>tmp = new T(...); goto join; return other</c>：<c>tmp</c> 从未读过，
    /// 方法返回值类型，这一臂的源码就是 <c>return new T(...)</c>。
    /// </summary>
    private static bool TrySinkUnusedConstructedValue(
        SemanticBlock block,
        TypeConstraint returnType,
        IReadOnlySet<int> returnBlocks,
        IReadOnlyDictionary<int, ReturnedLocal> returnedLocals,
        IReadOnlySet<int> unread,
        out SemanticBlock rewritten)
    {
        rewritten = block;
        if (block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch branch
            || !returnBlocks.Contains(branch.TargetBlock)
            || block.Statements[^2] is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: var value
            } assign
            || !unread.Contains(target.Id)
            || !IsConstructedValue(value)
            || !IsValueTypedConstruction(value, returnType)
            || returnedLocals.TryGetValue(branch.TargetBlock, out var joinLocal)
                && joinLocal.Id == target.Id)
        {
            return false;
        }

        var statements = block.Statements[..^2]
            .Add(new SemanticStatement.Return(
                value,
                assign.Evidence.Union(branch.Evidence)));
        rewritten = new SemanticBlock(block.Id, statements, block.ExceptionSuccessors);
        return true;
    }

    private static bool IsConstructedValue(SemanticExpression value) =>
        value is SemanticExpression.NewObject
        || value is SemanticExpression.Call
        {
            Method.Name: ".ctor" or "ctor"
        }
        || value is SemanticExpression.Call { DisplayName: ".ctor" or "ctor" };

    private static bool IsValueTypedConstruction(
        SemanticExpression value,
        TypeConstraint returnType)
    {
        if (returnType is not TypeConstraint.ManagedValue { Type: { Name: not "Void" } returnedType })
        {
            return false;
        }

        return value.Type is TypeConstraint.ManagedValue { Type: var valueType }
            ? Model.TypeKey.SameDefinition(valueType, returnedType)
            : value is SemanticExpression.NewObject { ObjectType: var constructedType }
                && Model.TypeKey.SameDefinition(constructedType, returnedType);
    }
}
