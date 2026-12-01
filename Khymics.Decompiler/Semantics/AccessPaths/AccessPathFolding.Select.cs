using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// <c>load(c ? &amp;a : &amp;b)</c>：clang 用 csel 在两个地址之间选、再读一次（<c>applyRTL ? x + y : y + x</c>）。
    /// 两臂都是托管槽时读哪个都没有副作用，等价于 <c>c ? a : b</c>。
    /// 臂先按地址解（线性形 + 布局）；已经是字段 / 元素表达式的臂按「槽本身」用，前提是另一臂解出的槽类型和它一致
    /// （若它代表的是值而不是地址，零偏移读出的是对象头，不会是同类型的槽）。至少一臂要按地址解出来。
    /// select 在写一次的局部里时，挪到使用点要求条件与各臂只由稳定局部 / 形参 / 字段地址组成——地址不变，读仍在使用点。
    /// </summary>
    private static SemanticExpression? TrySelectLoad(
        SemanticExpression expression,
        AddressEvaluator evaluator,
        AccessPathResolver resolver)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 1 or 2 } load)
        {
            return null;
        }

        // 2 参偏移选择：`load.unknown(base, cond ? off1 : off2)` → `cond ? load(base, off1) : load(base, off2)`。
        if (load.Arguments.Length == 2)
        {
            var disp = load.Arguments[1];
            var movedDisp = false;
            if (disp is SemanticExpression.Local dispLocal
                && evaluator.Use is { } dispUse
                && evaluator.Facts.Reaching.TryResolve(dispLocal.Id, dispUse, out var dispReached)
                && dispReached is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" } dispDef)
            {
                disp = dispDef;
                movedDisp = true;
            }

            if (disp is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var offCond, var trueOff, var falseOff]
                }
                && AccessPathFacts.TryInteger(trueOff, out var firstOff)
                && AccessPathFacts.TryInteger(falseOff, out var secondOff)
                && (!movedDisp || IsPureOperand(offCond)))
            {
                var prevBytes = resolver.AccessBytes;
                var prevExact = resolver.ExactWidth;
                resolver.AccessBytes = load.AccessWidth;
                resolver.ExactWidth = load.AccessWidth > 0;
                try
                {
                    var first = evaluator.Evaluate(load.Arguments[0], firstOff, out _) is { } addr1
                        ? resolver.Resolve(addr1, load.Type, load.Evidence, out _)
                        : null;
                    var second = evaluator.Evaluate(load.Arguments[0], secondOff, out _) is { } addr2
                        ? resolver.Resolve(addr2, load.Type, load.Evidence, out _)
                        : null;
                    if (first is not null && second is not null && SameSlotType(first.Type, second.Type))
                    {
                        return new SemanticExpression.RuntimeIntrinsic("ssa.select", [offCond, first, second], first.Type, load.Evidence);
                    }
                }
                finally
                {
                    resolver.AccessBytes = prevBytes;
                    resolver.ExactWidth = prevExact;
                }

                return null;
            }
        }

        var extraOffset = 0L;
        if (load.Arguments.Length == 2 && !AccessPathFacts.TryInteger(load.Arguments[1], out extraOffset))
        {
            return null;
        }

        var address = load.Arguments[0];
        var moved = false;
        // select 在局部里：在这个使用点唯一到达、且它引用的局部从定义到使用都没被改（到达定义的透明性检查）。
        if (address is SemanticExpression.Local local
            && evaluator.Use is { } use
            && evaluator.Facts.Reaching.TryResolve(local.Id, use, out var reached)
            && reached is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" } defined)
        {
            address = defined;
            moved = true;
        }

        if (address is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var condition, var whenTrue, var whenFalse]
            })
        {
            return null;
        }

        // 挪到使用点：条件与各臂不能有访存 / 调用（透明性已保证引用的局部没变）。
        if (moved && !(IsPureOperand(condition) && IsAddressArm(whenTrue) && IsAddressArm(whenFalse)))
        {
            return null;
        }

        var firstArm = ResolveArm(whenTrue, extraOffset, load, evaluator, resolver, out var firstByAddress);
        var secondArm = ResolveArm(whenFalse, extraOffset, load, evaluator, resolver, out var secondByAddress);
        if (firstArm is null || secondArm is null || !(firstByAddress || secondByAddress) || !SameSlotType(firstArm.Type, secondArm.Type))
        {
            return null;
        }

        return new SemanticExpression.RuntimeIntrinsic("ssa.select", [condition, firstArm, secondArm], firstArm.Type, load.Evidence);
    }

    private static SemanticExpression? ResolveArm(
        SemanticExpression arm,
        long extraOffset,
        SemanticExpression.RuntimeIntrinsic load,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        out bool byAddress)
    {
        byAddress = false;
        if (evaluator.Evaluate(arm, extraOffset, out _) is { } address)
        {
            var prevBytes = resolver.AccessBytes;
            var prevExact = resolver.ExactWidth;
            resolver.AccessBytes = load.AccessWidth;
            resolver.ExactWidth = load.AccessWidth > 0;
            try
            {
                if (resolver.Resolve(address, load.Type, load.Evidence, out _) is { } lvalue)
                {
                    byAddress = true;
                    return lvalue;
                }
            }
            finally
            {
                resolver.AccessBytes = prevBytes;
                resolver.ExactWidth = prevExact;
            }
        }

        return extraOffset == 0 && arm is SemanticExpression.Field or SemanticExpression.ArrayElement ? arm : null;
    }

    private static bool SameSlotType(TypeConstraint left, TypeConstraint right) => (left, right) switch
    {
        (TypeConstraint.ManagedReference { Type: var a }, TypeConstraint.ManagedReference { Type: var b }) =>
            AccessPathFacts.SameType(a, b),
        (TypeConstraint.Integer a, TypeConstraint.Integer b) =>
            a.Width == b.Width && a.Signedness == b.Signedness && a.IsCharacter == b.IsCharacter,
        (TypeConstraint.Enum a, TypeConstraint.Enum b) => AccessPathFacts.SameType(a.Type, b.Type),
        (TypeConstraint.Float a, TypeConstraint.Float b) => a.Width == b.Width,
        (TypeConstraint.ManagedValue a, TypeConstraint.ManagedValue b) => AccessPathFacts.SameType(a.Type, b.Type),
        (TypeConstraint.Unknown, TypeConstraint.Unknown) => true,
        _ => false
    };

    /// <summary>只由常量、局部 / 形参和纯运算组成（没有访存、调用）。</summary>
    private static bool IsPureOperand(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(item => item is SemanticExpression.Constant
            or SemanticExpression.Binary or SemanticExpression.Unary
            or SemanticExpression.Local or SemanticExpression.Parameter);

    /// <summary>
    /// 臂是地址：纯算术，或本身就是值类型内嵌存储地址的字段链（取 <c>&amp;obj.structField</c> 不解引用内存）；
    /// 引用类型字段（<c>obj.refField</c>）会读取堆内存，跨写搬移不安全，不视为纯地址。
    /// </summary>
    private static bool IsAddressArm(SemanticExpression arm) => arm switch
    {
        SemanticExpression.Field { Type: TypeConstraint.ManagedValue, IsStatic: true } => true,
        SemanticExpression.Field { Type: TypeConstraint.ManagedValue, Receiver: { } receiver } => IsAddressArm(receiver),
        SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" } pointer =>
            pointer.Arguments.All(IsPureOperand),
        _ => IsPureOperand(arm)
    };
}
