using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 一条语句会不会改写某个局部的值。整体赋值之外还有：
/// <list type="bullet">
/// <item>值类型局部的字段写：<c>t.m00 = x</c> 改的就是 t 这颗值（引用类型局部的字段写改的是对象，不算）；</item>
/// <item>以它为地址的存储；</item>
/// <item>作为实参交给调用：形参是 ref / out / in（按地址传）；形参类型不知道时，值类型局部保守按会写算。</item>
/// </list>
/// 拷贝 <c>t = s</c> 只能在 t、s 都没被这样改写之前把 t 换成 s。
/// </summary>
internal static class StructuredLocalWrites
{
    public static bool Writes(StructuredStatement statement, int id) => Writes(statement, LocalNumbered(id));

    /// <summary>同上，对 <paramref name="same"/> 认出的那一个局部或按值形参。</summary>
    public static bool Writes(StructuredStatement statement, Func<SemanticExpression, bool> same) => statement switch
    {
        StructuredStatement.Semantic semantic => Writes(semantic.Statement, same),
        StructuredStatement.Block block => block.Statements.Any(item => Writes(item, same)),
        StructuredStatement.If conditional =>
            Passes(conditional.Condition, same)
            || Writes(conditional.Then, same)
            || conditional.Else is { } otherwise && Writes(otherwise, same),
        StructuredStatement.While loop => Passes(loop.Condition, same) || Writes(loop.Body, same),
        StructuredStatement.DoWhile loop => Passes(loop.Condition, same) || Writes(loop.Body, same),
        StructuredStatement.For loop =>
            Writes(loop.Initializer, same)
            || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(e => Writes(e, same)))
            || Passes(loop.Condition, same)
            || Writes(loop.Iterator, same)
            || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(e => Writes(e, same)))
            || Writes(loop.Body, same),
        StructuredStatement.ForEach loop => loop.Item is { } item && same(item) || Passes(loop.Collection, same) || Writes(loop.Body, same),
        StructuredStatement.Using scope => same(scope.Resource) || Passes(scope.Initializer, same) || Writes(scope.Body, same),
        StructuredStatement.Switch selection =>
            Passes(selection.Selector, same)
            || selection.Cases.Any(item => Writes(item.Body, same))
            || Writes(selection.Default, same),
        StructuredStatement.Try guarded =>
            guarded.Exception is { } caught && same(caught)
            || Writes(guarded.Body, same)
            || Writes(guarded.Handler, same)
            || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c =>
                (c.Exception is { } ce && same(ce))
                || (c.Filter is { } cf && Passes(cf, same))
                || Writes(c.Body, same)))
            || (guarded.Finally is { } fin && Writes(fin, same)),
        _ => false
    };

    public static bool Writes(SemanticStatement statement, int id) => Writes(statement, LocalNumbered(id));

    public static bool Writes(SemanticExpression expression, int id) => Passes(expression, LocalNumbered(id));

    /// <summary>同上，对 <paramref name="same"/> 认出的那一个局部或按值形参。</summary>
    public static bool Writes(SemanticStatement statement, Func<SemanticExpression, bool> same) => statement switch
    {
        SemanticStatement.Assign assign => Rooted(assign.Target, same) || Passes(assign.Target, same) || Passes(assign.Value, same),
        SemanticStatement.StoreIntrinsic store => store.Arguments.Any(argument => Rooted(argument, same) || Passes(argument, same)),
        _ => SemanticExpressionWalk.All(statement).Any(expression => MutatesOrPassesByAddress(expression, same))
    };

    /// <summary>写到这个位置就是改写局部 <paramref name="id"/>：局部本身，或值类型局部里的字段（逐层）。</summary>
    public static bool IsRootedAt(SemanticExpression target, int id) => Rooted(target, LocalNumbered(id));

    private static Func<SemanticExpression, bool> LocalNumbered(int id) =>
        expression => expression is SemanticExpression.Local local && local.Id == id;

    /// <summary>
    /// 表达式所在的栈上值类型：按值存放的值类型局部 / 形参本身，或逐层值类型字段读的那个局部 / 形参（<c>forward.y</c> → forward）。
    /// <c>this</c> 不算——值类型方法里它是调用方存储的地址。不是这样的读时为 null。
    /// </summary>
    public static SemanticExpression? StackRoot(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver })
        {
            current = receiver;
        }

        return current is SemanticExpression.Local { Type: TypeConstraint.ManagedValue }
            or SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.ManagedValue }
            ? current
            : null;
    }

    /// <summary>
    /// 语句把栈上值类型 <paramref name="root"/>（<see cref="StackRoot"/>，或它里面的字段）按地址交出去、被调方借此可能改写它：
    /// 当实例方法的接收者（属性取值与按 .NET 约定不改 this 的方法除外）、按 ref / out / in 传（形参类型不知道时整颗值类型实参保守按会写算）、
    /// 交给未建模的内建或存储。整颗赋值、字段写不在这里（<see cref="Writes(SemanticStatement, int)"/>）。
    /// </summary>
    public static bool HandsOut(SemanticStatement statement, SemanticExpression root)
    {
        bool Same(SemanticExpression? found) =>
            found is SemanticExpression.Local local && root is SemanticExpression.Local rootLocal && local.Id == rootLocal.Id
            || found is SemanticExpression.Parameter parameter && root is SemanticExpression.Parameter rootParameter
                && parameter.Index == rootParameter.Index;

        bool Within(SemanticExpression? expression) => expression is not null && Same(StackRoot(expression));

        bool ByAddress(ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> parameters) =>
            !arguments.IsDefaultOrEmpty
            && arguments.Select((argument, slot) => (argument, slot)).Any(item => Within(item.argument)
                && (!parameters.IsDefault && item.slot < parameters.Length && parameters[item.slot] is not TypeConstraint.Unknown
                    ? parameters[item.slot] is TypeConstraint.ManagedByRef
                    : item.argument.Type is TypeConstraint.ManagedValue));

        bool Mentions(SemanticExpression expression) => SemanticExpressionWalk.All(expression).Any(Same);

        return statement is SemanticStatement.StoreIntrinsic store && store.Arguments.Any(Mentions)
            || SemanticExpressionWalk.All(statement).Any(node => node switch
            {
                SemanticExpression.Call call => Within(call.Receiver) && !Semantics.ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call)
                    || ByAddress(call.Arguments, call.ParameterTypes),
                SemanticExpression.NewObject created => ByAddress(created.Arguments, created.ParameterTypes),
                SemanticExpression.RuntimeIntrinsic intrinsic => !Semantics.SemanticSubstitution.IsSelect(intrinsic.Name)
                    && intrinsic.Name is not ("int_convert" or "float_convert" or "abi.return_cast")
                    && intrinsic.Arguments.Any(Mentions),
                _ => false
            });
    }

    private static bool Rooted(SemanticExpression target, Func<SemanticExpression, bool> same) => target switch
    {
        SemanticExpression.Local or SemanticExpression.Parameter => same(target),
        SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef } receiver } => Rooted(receiver, same),
        SemanticExpression.Dereference { Pointer: SemanticExpression.AddressOf { Target: var inner } } => Rooted(inner, same),
        _ => false
    };

    private static bool Passes(SemanticExpression expression, Func<SemanticExpression, bool> same) =>
        SemanticExpressionWalk.All(expression).Any(item => MutatesOrPassesByAddress(item, same));

    /// <summary>
    /// 表达式直接改写或按地址交出目标变量：
    /// 涵盖 <c>++</c>/<c>--</c>、取址 <c>&amp;x</c>/<c>&amp;s.f</c>、值类型变异实例调用 <c>s.Mutate()</c>、
    /// 调用/构造的 <c>ref</c>/<c>out</c> 实参（含 <c>ref s.f</c>）、以及闭包体内部对捕获变量的写入。
    /// </summary>
    private static bool MutatesOrPassesByAddress(SemanticExpression expression, Func<SemanticExpression, bool> same)
    {
        switch (expression)
        {
            case SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec", Operand: var op }
                when Rooted(op, same):
                return true;
            case SemanticExpression.AddressOf { Target: var target } when Rooted(target, same):
                return true;
            case SemanticExpression.Lambda lambda when lambda.StructuredBody is { } structured
                ? Writes(structured, same)
                : lambda.BodyStatements.Any(stmt => Writes(stmt, same)):
                return true;
            case SemanticExpression.Call { Receiver: { } receiver } call
                when receiver.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.Unknown
                    && Rooted(receiver, same)
                    && !Semantics.ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call):
                return true;
        }

        return PassedByAddress(expression, same);
    }

    /// <summary>调用把那个局部 / 形参（或其值类型子字段）交出去且可能写它：形参是 ref/out，或它是值类型/byref（按地址传）。</summary>
    private static bool PassedByAddress(SemanticExpression expression, Func<SemanticExpression, bool> same)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic pureIntrinsic
            && (Semantics.SemanticSubstitution.IsSelect(pureIntrinsic.Name)
                || pureIntrinsic.Name is "int_convert" or "uint_convert" or "float_convert" or "abi.return_cast" or "Default"))
        {
            return false;
        }

        var (arguments, parameters) = expression switch
        {
            SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
            SemanticExpression.NewObject created => (created.Arguments, created.ParameterTypes),
            SemanticExpression.RuntimeIntrinsic intrinsic => (intrinsic.Arguments, default),
            _ => (default, default)
        };
        if (arguments.IsDefaultOrEmpty)
        {
            return false;
        }

        for (var index = 0; index < arguments.Length; index++)
        {
            if (!Rooted(arguments[index], same))
            {
                continue;
            }

            // 形参类型已知时按它：只有 ref / out / in 是按地址；不知道时值类型或 byref 实参保守按会写算。
            // 注意：按值传入 RuntimeIntrinsic（如 call.__cxa_throw(ex, 0, 0)）的引用类型局部不是按地址传参，不改写该局部。
            var known = !parameters.IsDefault && index < parameters.Length && parameters[index] is not TypeConstraint.Unknown;
            if (known
                ? parameters[index] is TypeConstraint.ManagedByRef
                : arguments[index].Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef)
            {
                return true;
            }
        }

        return false;
    }
}
