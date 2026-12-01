using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 溢出到帧上再读回的值就是存进去的那颗（docs/ORIGIN_ENGINE.md §8.2 的「存储值是别的 SSA 值的读」）。
///
/// 事实来自帧模型：这次读执行之前，那几个字节上唯一到达的定义是一条存储指令、范围正好、存的是一颗同样宽的 SSA 值。
/// 唯一到达 ⇒ 那条存储支配这次读（否则入口内容也到得了）；值的定义支配存储 ⇒ 读的时候那颗 SSA 值还是存进去的那一次。
/// 语义层由一颗局部承载它：存储那一句写下去的操作数正是那颗值的局部，而且这颗局部全方法只赋值一次——读就换成它。
///
/// 为什么放在降层刚出来的地方：SSA 构造时能提升的栈格（<c>StackReloadForwarding</c>）早就没有读回了；剩下的是提升不了的帧
/// ——有 alloca 的方法（完全共享泛型的方法全是）、带栈保护的、取过地址的。那里 klass / MethodInfo / RGCTX 指针、块指针、大小都是存一次、
/// 用时读回，后面的每一趟（运行时结构、值模型、调用绑定）看到的都是一颗说不清的 <c>load.unknown(sp + N)</c>，要等某一趟槽转发跑过才认得——
/// 于是有了「运行时结构那一趟必须在每次槽转发之后各跑一遍」。这里按事实一次换掉，谁先跑都一样。
/// 只换读，不动写：没人读的写由原来的死写清理去掉。
/// </summary>
public static class OriginSpillReloadLanding
{
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

    public static (SemanticMethod Method, int Landed) Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (OriginScope.Current is not { } facts
            || OriginScope.CurrentTypes is not { } types
            || !method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).Any(IsRead))
        {
            return (method, 0);
        }

        var frame = OriginSemanticFrame.For(facts, types, method);
        if (!frame.IsUsable)
        {
            return (method, 0);
        }

        var nodes = new OriginFrameNodes(facts, method, frame);
        // 存储指令 → 写它的那一句（同一条指令对上两句的不认）。
        var written = new Dictionary<SsaOperation, SemanticStatement.StoreIntrinsic?>(ReferenceEqualityComparer.Instance);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store && OriginFrameNodes.StoreOperation(facts, store) is { } operation)
            {
                written[operation] = written.ContainsKey(operation) ? null : store;
            }
        }

        var landed = 0;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            if (!IsRead(expression)
                || nodes.Read(expression) is not var (position, start, end)
                || frame.ReachingAt(position, start, end) is not [{ Kind: FrameDefinitionKind.Store, Operation: { } source, Value: { } stored } only]
                || only.Start != start
                || only.End != end
                || !facts.Method.Values.TryGetValue(stored, out var described)
                || described.Width != 8 * (end - start)
                || !IsScalarWord(facts, types, stored)
                || !written.TryGetValue(source, out var statement)
                || statement is not { KnownAddressStart: { } values }
                || facts.SiteOfOperation(source) is not { } site
                || site.Values.IndexOf(stored) is not (>= 0 and var lane)
                || lane >= values
                || statement.Arguments[lane] is not SemanticExpression.Local carrier
                || !OriginScope.TryValue(carrier, out _, out var carried)
                || carried != stored
                || nodes.Assignments.GetValueOrDefault(carrier.Id) != 1
                // 读出来的那颗值也得同样宽（`ldr w8` 读一格 8 字节的写的低半不在此列）。
                || facts.SiteOfOperation(position) is not { } read
                || read.Values.Any(value => facts.Method.Values.TryGetValue(value, out var loaded) && loaded.Width != described.Width))
            {
                return expression;
            }

            landed++;
            if (s_trace)
            {
                Console.Error.WriteLine($"[origin-reload] {method.Method.Name} [SP0{start:+#;-#;+0}]:{end - start} ⇐ {carrier.PreferredName}#{carrier.Id}");
            }

            return carrier;
        });
        return landed == 0 ? (method, 0) : (result, landed);
    }

    private static bool IsRead(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" };

    /// <summary>
    /// 存进去的那颗值本身就是一个寄存器字那么大的标量：运行时结构的指针或它里面的一格（klass / MethodInfo / RGCTX 表项、大小、标志）、
    /// 栈上的地址（运行期栈块的指针）、指进对象里的地址、托管引用 / 指针 / 整数 / 浮点 / 枚举、常数。
    /// 值类型的一段字节不是（<c>ldr x9, [静态存储块]</c> 读出 Vector3 的前 8 字节，接着 <c>str x9, [sp, #0x30]</c>）：那一格是一颗结构体变量的一部分，
    /// 整颗的拷贝由帧变量那一层按内存认；按片转发之后那一层看到的只剩几颗说不清的寄存器字（Cinemachine CameraState.Default 的对象初始化器散成逐字段赋值，
    /// Lerp 留下裸读）。说不出是什么的（算出来的浮点、没解出的调用结果）也不转发，留给帧变量。
    /// </summary>
    private static bool IsScalarWord(OriginFacts facts, OriginTypes types, SsaValueId value)
    {
        var form = types.Through(facts.FormOf(value));
        if (form.IsConstant || facts.Classify(form).Kind is AddressKind.Frame or AddressKind.StackRegion)
        {
            return true;
        }

        if (!form.TrySingleRoot(out var root, out var offset))
        {
            return false;
        }

        var type = types.TypeOf(root);
        if (type.Runtime is not null)
        {
            return true;
        }

        if (type.Type is { } managed)
        {
            // 对象引用 + 位移是指进对象里的地址；别的标量得是整颗（位移 0）。
            return managed is TypeConstraint.ManagedReference
                || offset == 0 && managed is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum;
        }

        // 运行时结构里的一格（大小、标志——画像里没给名字的成员）：地址的根是运行时结构。静态存储块里放的是托管值，按字段的类型说（上面），说不出的不算。
        return offset == 0
            && root.Kind == OriginRootKind.Memory
            && facts.LoadOf(root.Value) is { } site
            && facts.Classify(types.Through(site.Address)) is { Kind: AddressKind.Rooted, Base: var holder }
            && types.TypeOf(holder).Runtime is { } owner
            && owner is not (RuntimeKind.StaticStorage or RuntimeKind.ValuePointer);
    }
}
