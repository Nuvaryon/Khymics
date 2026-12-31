using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 求值一个表达式结点的效果——各趟问「这次求值纯不纯」都问这里，不再各自列一份「哪些调用算纯」。
///
/// 两个问题，答案出自同一组事实：
/// <list type="bullet">
/// <item><see cref="WritesMemory"/>：这次求值可能改掉别的读会读到的东西吗（别名 / 稳定性分析问它）。</item>
/// <item><see cref="IsObservable"/>：结果没人用时，把这次求值删掉会改变程序的行为吗（没人读的赋值、结果不用的语句、空分支的条件问它）。</item>
/// </list>
/// 事实的来处：
/// <list type="bullet">
/// <item>折回的内联访问器在机器码里只是一次字段读（<see cref="SemanticExpression.Call.InlinedAccessor"/>）；</item>
/// <item>库函数按公开契约（<see cref="KnownPureCalls"/>）；</item>
/// <item>已由全程序 helper 识别绑定的运行时操作按操作的效果表（<see cref="HelperOperationMap.DefaultEffects"/>）——
/// 结点名字还写着 <c>call.unknown</c> 不等于它是一次不明的调用；</item>
/// <item>其余运行期内建按它是哪一类指令（读、指针算术、条件码……不写内存）。</item>
/// </list>
/// 都只说这一个结点本身，子表达式另算（<see cref="AnyObservable"/> 算整颗）。
/// </summary>
public static class EvaluationEffects
{
    /// <summary>运行时操作的效果里「改变了状态」的那几位：写内存、分配、初始化运行时、派发 / 进入托管代码、不返回。</summary>
    private const HelperEffect Mutating =
        HelperEffect.WritesMemory
        | HelperEffect.Allocates
        | HelperEffect.InitializesRuntime
        | HelperEffect.DispatchesCall
        | HelperEffect.InvokesManagedCode
        | HelperEffect.NoReturn;

    /// <summary>求值这一个结点本身可能写内存：调用 / 分配 / 挂起 / 不明的运行期调用。</summary>
    public static bool WritesMemory(SemanticExpression node) =>
        node switch
        {
            // 折回的 getter 在二进制里只是一次字段读。
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter } => false,
            SemanticExpression.Call known when KnownPureCalls.IsPure(known) || KnownPureCalls.IsPureValueQuery(known) => false,
            SemanticExpression.NewObject known when KnownPureCalls.IsPure(known) => false,
            SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.StackAlloc
                or SemanticExpression.Await => true,
            SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.IsDefaultOrEmpty: true } => false,
            SemanticExpression.RuntimeIntrinsic { Operation: { } operation } =>
                (HelperOperationMap.DefaultEffects(operation) & Mutating) != 0,
            SemanticExpression.RuntimeIntrinsic { Name: var name } => !SemanticValueStability.IsPureIntrinsic(name),
            _ => false
        };

    /// <summary>
    /// 结果没人用时这次求值还有没有可观察的效果。读、算术、条件码、地址运算没有（它们带的空引用 / 越界异常与字段读同账）；
    /// 调用 / 分配 / lambda / await / 指针解引用 / 可抛强转拆箱 有，除非上面那组事实证明没有；已绑定的运行时操作只读（类型查询、rgctx 查询、拆箱读）时没有，
    /// 会抛的（castclass）算有——删掉就丢了那次异常。
    /// </summary>
    public static bool IsObservable(SemanticExpression node) =>
        node switch
        {
            SemanticExpression.Lambda or SemanticExpression.Dereference => true,
            SemanticExpression.Unary { Operator: "cast" or "unbox" or "throw" } => true,
            SemanticExpression.Binary
            {
                Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem",
                Type: not TypeConstraint.Float,
                Left.Type: not TypeConstraint.Float,
                Right: var divisor
            } when divisor.Type is not TypeConstraint.Float
                && !(SemanticConstants.TryInt64(divisor, out var value) && value is >= 1 and <= int.MaxValue) => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.IsDefaultOrEmpty: true } => false,
            SemanticExpression.RuntimeIntrinsic { Operation: { } operation } =>
                (HelperOperationMap.DefaultEffects(operation) & (Mutating | HelperEffect.MayThrow)) != 0,
            SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } => !SemanticValueStability.IsPureIntrinsic(name),
            _ => WritesMemory(node)
        };

    /// <summary>整颗表达式里有没有哪个结点的求值是可观察的。</summary>
    public static bool AnyObservable(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(IsObservable);
}
