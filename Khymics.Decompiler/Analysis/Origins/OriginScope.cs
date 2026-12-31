using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>
/// 当前正在分析的方法的来源事实（docs/ORIGIN_ENGINE.md 的迁移桥）。语义阶段进入一个方法时压栈、离开时弹出；
/// 嵌套分析（被调方体、lambda 体）各压各的。事实由 SSA 一次算出、只读——它不是「某一趟填、另一趟读」的阶段表，谁在什么时候查结果都一样。
/// 旧的各趟还拿不到显式的事实对象，先经这里问；等落地（M2）改成显式传递后，这个环境量删除。
/// </summary>
public static class OriginScope
{
    private static readonly AsyncLocal<Method?> s_current = new();

    /// <summary>进入了环境的一个方法：事实、定性、降层公布的入口值，以及它各版语义方法的帧内容。</summary>
    private sealed class Method(OriginFacts facts, OriginTypes? types, Method? parent)
    {
        public OriginFacts Facts { get; } = facts;

        public OriginTypes? Types { get; } = types;

        public Method? Parent { get; } = parent;

        public Dictionary<SsaValueId, SemanticExpression> Entries { get; } = [];

        /// <summary>用到才建（弱表带终结器，多数嵌套分析不问帧）。</summary>
        public System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, FrameContents>? Frames { get; set; }
    }

    public static OriginFacts? Current => s_current.Value?.Facts;

    /// <summary>当前方法的根的定性（没有布局查询时为空）。</summary>
    public static OriginTypes? CurrentTypes => s_current.Value?.Types;

    /// <summary>进入一个方法：事实现算（测试与没有管线的调用方用；管线里同一份 SSA 的事实由 <see cref="MethodOriginState"/> 带着）。</summary>
    public static IDisposable Enter(SsaMethod method, Func<OriginFacts, OriginTypes?>? types = null)
    {
        var facts = OriginFacts.Run(method);
        return Enter(facts, types?.Invoke(facts));
    }

    /// <summary>进入一个方法，事实与定性已经备好。</summary>
    public static IDisposable Enter(OriginFacts facts, OriginTypes? types)
    {
        ArgumentNullException.ThrowIfNull(facts);
        var entered = new Method(facts, types, s_current.Value);
        s_current.Value = entered;
        return new Exit(entered);
    }

    /// <summary>
    /// 当前方法各版语义方法的帧内容表（<see cref="Semantics.OriginSemanticFrame"/> 的缓存）：只在 <paramref name="facts"/> 正是当前环境的那份事实时给出。
    /// 这张表归这一次进入环境所有，离开时清空——帧内容攥着定性的回调（进而攥着会话的布局 / 调用查询），不能跟着语义方法对象活到环境之外：
    /// 最后分析的那个语义方法被各趟「上一个方法」的单格缓存留着，挂在它上面的弱表值经键活着，会话释放之后整套事实都回收不了。
    /// 按语义方法的实例弱引用：分析一个大方法期间弃掉的各版，帧内容随之回收。
    /// </summary>
    internal static System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, FrameContents>? FramesOf(OriginFacts facts) =>
        s_current.Value is { } current && ReferenceEquals(current.Facts, facts)
            ? current.Frames ??= new System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, FrameContents>()
            : null;

    /// <summary>
    /// 降层公布：入口时这颗寄存器里的值在语义层叫什么（this、形参、隐藏的 MethodInfo）。这是降层对入口值的命名本身（一次定下、之后只读），
    /// 来源引擎把「线性形正好是这颗入口值」的东西落成同一个结点。只收整颗占一颗寄存器的（多寄存器的结构体形参各寄存器是它的一部分，不在此列）。
    /// </summary>
    public static void BindEntry(SsaMethod method, SsaValueId value, SemanticExpression expression)
    {
        if (s_current.Value is { } current && ReferenceEquals(current.Facts.Method, method))
        {
            current.Entries.TryAdd(value, expression);
        }
    }

    /// <summary>入口值 <paramref name="value"/> 在语义层的结点（见 <see cref="BindEntry"/>）；没公布过为空。</summary>
    public static SemanticExpression? EntryExpression(SsaValueId value) =>
        s_current.Value is { } current && current.Entries.TryGetValue(value, out var expression) ? expression : null;

    /// <summary>
    /// 语义层的一颗表达式按来源是什么：SSA 局部直接问；还没解开的读（<c>load.*</c> 结点，证据里带着原指令地址）问它读出来的那颗值。
    /// 只在表达式正好是一个根（没有再加位移）时回答；问不出为空。旧的各趟拿它判「基址是什么」，不再靠表达式自己被标成了什么型。
    /// </summary>
    public static RootType? KindOf(SemanticExpression expression)
    {
        if (CurrentTypes is not { } types || Current is not { } facts)
        {
            return null;
        }

        LinearForm? form = expression switch
        {
            SemanticExpression.Local local when TryValue(local, out _, out var value) => facts.FormOf(value),
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load => LoadedForm(facts, load),
            _ => null
        };
        return form is not null && form.TrySingleRoot(out var root, out var offset) && offset == 0
            ? types.TypeOf(root)
            : null;
    }

    /// <summary>
    /// 一颗地址表达式指进去的那个结构按来源是什么：线性形唯一的根的定性，位移不论（<see cref="KindOf"/> 只答位移为零的）。
    /// 「这次访存落在运行时结构里还是托管数据里」问的是它。问不出为空。
    /// </summary>
    public static RootType? ContainerOf(SemanticExpression address) =>
        CurrentTypes is { } types
        && FormOf(address) is { } form
        && form.TrySingleRoot(out var root, out _)
            ? types.TypeOf(root)
            : null;

    /// <summary>
    /// 这颗表达式就是某个形参入口时的值（寄存器之间抄来抄去、经过相同来源的汇合都一样）：给出那个形参。
    /// </summary>
    public static Semantics.SemanticParameterModel? ParameterOf(SemanticExpression expression) =>
        CurrentTypes is { } types
        && FormOf(expression) is { } form
        && form.TrySingleRoot(out var root, out var offset)
        && offset == 0
            ? types.ParameterOf(root)
            : null;

    /// <summary>
    /// 语义层的一颗地址表达式的线性形：SSA 局部、常数、加减、还没解开的读。别的（已经被改写成别的结点的）问不出，为空。
    /// </summary>
    public static LinearForm? FormOf(SemanticExpression expression)
    {
        if (Current is not { } facts)
        {
            return null;
        }

        var pointerBits = facts.Abi.PointerBits;
        switch (expression)
        {
            case SemanticExpression.Local local when TryValue(local, out _, out var value):
                return PointerSized(facts.FormOf(value));
            // 形参结点：入口时那颗寄存器里的值（按地址传的结构体形参就是那份拷贝的地址）。
            case SemanticExpression.Parameter parameter when CurrentTypes?.EntryValueOf(parameter.Index) is { } entry:
                return PointerSized(facts.FormOf(entry));
            case SemanticExpression.Constant constant when Semantics.SemanticConstants.TryInt64(constant, out var bits):
            {
                var width = constant.Type switch
                {
                    TypeConstraint.Integer { Width: > 0 and <= 64 and var w } => w,
                    TypeConstraint.Enum { Underlying.Width: > 0 and <= 64 and var ew } => ew,
                    _ => pointerBits
                };
                return LinearForm.Const(bits, width);
            }
            case SemanticExpression.Binary { Operator: "+" or "-" } binary:
                return CombineBinary(binary.Left, binary.Right, binary.Operator == "+");

            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract", Arguments: [var lhs, var rhs] } ptr:
                return CombineBinary(lhs, rhs, ptr.Name == "ptr.add");

            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load:
                return LoadedForm(facts, load) is { } loaded ? PointerSized(loaded) : null;
            default:
                return null;
        }

        LinearForm? PointerSized(LinearForm form) => form.Width == pointerBits ? form : null;

        LinearForm? CombineBinary(SemanticExpression lhsExpr, SemanticExpression rhsExpr, bool add)
        {
            var left = FormOf(lhsExpr);
            var right = FormOf(rhsExpr);
            if (left is null || right is null)
            {
                return null;
            }

            if (left.Width != right.Width)
            {
                if (right.IsConstant)
                {
                    var rhsBits = rhsExpr is SemanticExpression.Constant rc && Semantics.SemanticConstants.TryInt64(rc, out var rawRhs)
                        ? rawRhs
                        : right.Constant;
                    right = LinearForm.Const(rhsBits, left.Width);
                }
                else if (left.IsConstant)
                {
                    var lhsBits = lhsExpr is SemanticExpression.Constant lc && Semantics.SemanticConstants.TryInt64(lc, out var rawLhs)
                        ? rawLhs
                        : left.Constant;
                    left = LinearForm.Const(lhsBits, right.Width);
                }
                else
                {
                    return null;
                }
            }

            return add ? left.Plus(right) : left.Minus(right);
        }
    }

    /// <summary>一个读结点读出来的值：支持多条指令证据及多路并行读（<c>ldp</c>/<c>ldrd</c>）按字节偏移匹配对应车道。</summary>
    private static LinearForm? LoadedForm(OriginFacts facts, SemanticExpression.RuntimeIntrinsic load)
    {
        LinearForm? loadAddress = null;
        if (load.Name == "load.unknown" && load.Arguments.Length is 1 or 2)
        {
            loadAddress = FormOf(load.Arguments[0]);
            if (loadAddress is not null && load.Arguments.Length == 2)
            {
                loadAddress = Semantics.SemanticConstants.TryInt64(load.Arguments[1], out var disp)
                    ? loadAddress.Offset(disp)
                    : null;
            }
        }

        LinearForm? agreed = null;
        foreach (var item in load.Evidence.Items)
        {
            if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
            {
                continue;
            }

            foreach (var site in facts.SitesAt(address))
            {
                if (site.IsStore)
                {
                    continue;
                }

                LinearForm? candidate = null;
                if (load.Name == "load.compound")
                {
                    if (site.Values.Length == 1)
                    {
                        candidate = facts.FormOf(site.Values[0]);
                    }
                }
                else if (site.Values.Length == 1)
                {
                    if (load.AccessWidth == 0 || load.AccessWidth == site.Size)
                    {
                        candidate = facts.FormOf(site.Values[0]);
                    }
                }
                else if (site.Values.Length > 1 && site.Size > 0 && site.Size % site.Values.Length == 0)
                {
                    var laneBytes = site.Size / site.Values.Length;
                    if ((load.AccessWidth == 0 || load.AccessWidth == laneBytes)
                        && loadAddress is not null
                        && loadAddress.Width == site.Address.Width
                        && loadAddress.Minus(site.Address) is { IsConstant: true, Constant: var delta }
                        && delta >= 0
                        && delta % laneBytes == 0)
                    {
                        var laneIndex = (int)(delta / laneBytes);
                        if (laneIndex < site.Values.Length)
                        {
                            candidate = facts.FormOf(site.Values[laneIndex]);
                        }
                    }
                }

                if (candidate is null)
                {
                    continue;
                }

                if (agreed is null)
                {
                    agreed = candidate;
                }
                else if (!agreed.Equals(candidate))
                {
                    return null;
                }
            }
        }

        return agreed;
    }

    /// <summary>
    /// 当前方法里 SSA 值 <paramref name="value"/> 的身份记号（降层造局部时盖上，见 <see cref="SemanticExpression.Local.SsaIdentity"/>）；
    /// 没有进入方法、或正在降层的 <paramref name="method"/> 不是当前这份事实的方法（没各自进入环境的嵌套降层）时为 0。
    /// </summary>
    public static long IdentityOf(SsaMethod method, SsaValueId value) =>
        Current is { } facts && ReferenceEquals(facts.Method, method) ? Identity(facts.Token, value.Id) : 0;

    private static long Identity(int token, int id) => ((long)token << 32) | (uint)(id + 1);

    /// <summary>
    /// 这颗语义局部是不是当前方法里那颗 SSA 值：带着本方法盖的身份记号（值号与结点现在的编号一致），值表里有它、寄存器名对得上。
    /// 后面的趟新造的局部（拆网、帧变量、嵌套体换过号的）没有记号或记号对不上编号——以前只比「编号在值表里 + 寄存器名相同」，
    /// 并进来的被调方局部（换号后仍叫 x8）、沿用寄存器名的新局部会撞上本方法另一颗同名的值。问不出就交回旧的判定。
    /// </summary>
    public static bool TryValue(SemanticExpression.Local local, out OriginFacts facts, out SsaValueId value)
    {
        value = new SsaValueId(local.Id);
        facts = Current!;
        return facts is not null
            && local.SsaIdentity != 0
            && local.SsaIdentity == Identity(facts.Token, local.Id)
            && facts.Method.Values.ContainsKey(value);
    }

    /// <summary>
    /// 这颗局部是不是一枚通用寄存器的值（当前方法里的一颗指针宽度的通用寄存器 SSA 值）：是 / 不是；
    /// 问不出（不是 SSA 值——成对读的令牌、后面的趟新造的局部）为空。
    /// </summary>
    public static bool? IsGeneralRegisterWord(SemanticExpression.Local local) =>
        TryValue(local, out var facts, out var value)
            ? facts.Method.Values[value] is { Width: var width, Variable: var register }
              && width == facts.Abi.PointerBits
              && CallResultRoles.Register(register, facts.Abi) is (false, _)
            : null;

    /// <summary>
    /// 这颗局部是不是装在通用寄存器里的值类型（≤16 字节、按值放进 x 寄存器，装的是第 0 个字的内容而不是这块存储的地址）：
    /// 线性形是零位移的单根、不是帧地址也不是内部地址、根不是 ValuePointer/StaticStorage，且根定性成托管值类型。
    /// </summary>
    public static bool IsRegisterHeldValue(SemanticExpression expression)
    {
        // 非 this 的值类型形参（AAPCS64 下 ≤16 字节按值放进 x(n):x(n+1)，不是 &struct）：
        // 入口值在来源定性里是裸 ManagedValue（无 ValuePointer），按寄存器里的第 0 个字解。
        if (expression is SemanticExpression.Parameter { Index: >= 0 } parameter
            && Current is { } paramFacts
            && CurrentTypes is { } paramTypes
            && paramTypes.EntryValueOf(parameter.Index) is { } entryValue)
        {
            var entryAddress = paramFacts.Classify(paramTypes.Through(paramFacts.FormOf(entryValue)));
            if (entryAddress.Kind == AddressKind.Rooted && entryAddress.Offset == 0)
            {
                var entryKind = paramTypes.TypeOf(entryAddress.Base);
                return entryKind.Runtime is null && entryKind.Type is TypeConstraint.ManagedValue;
            }
        }

        if (expression is not SemanticExpression.Local local
            || IsGeneralRegisterWord(local) != true
            || !TryValue(local, out var facts, out var value)
            || CurrentTypes is not { } types)
        {
            return false;
        }

        var address = facts.Classify(types.Through(facts.FormOf(value)));
        if (address.Kind != AddressKind.Rooted || address.Offset != 0)
        {
            return false;
        }

        var kind = types.TypeOf(address.Base);
        return kind.Runtime is null && kind.Type is TypeConstraint.ManagedValue;
    }

    /// <summary>
    /// 这颗局部是不是「入口 sp + 常数」：是，给出位移；不是（运行期栈地址、读出来的值、别的对象上的地址……）给 false；
    /// 问不出（不是 SSA 值）给 null。答案来自线性形，与定义链多长、中间经过几版 sp 无关。
    /// </summary>
    public static bool? IsFrameAddress(SemanticExpression.Local local, out long offset)
    {
        offset = 0;
        if (!TryValue(local, out var facts, out var value))
        {
            return null;
        }

        var address = facts.Classify(facts.FormOf(value));
        if (address.Kind != AddressKind.Frame)
        {
            return false;
        }

        offset = address.Offset;
        return true;
    }

    /// <summary>
    /// 这颗局部是不是「指向一块存储的根 + 非零常数」：那块存储里固定位移上的一处（一个字段所在）的地址。根是托管对象引用、
    /// 指向一颗值类型的值的指针（值类型实例方法的 this、ref / out / in 形参、按地址传的大结构体）、或一个类的静态存储块。是，给出位移；
    /// 不是（读出来的值、调用结果、根本身、整数运算、帧地址……）给 false；问不出（不是 SSA 值、没有定性层）给 null。
    /// 答案来自线性形与根的定性，与地址是哪条指令算出来的（<c>add</c>、前变址写回、溢出到帧上再读回）无关。
    /// 它装的是地址，不是那一处存储里的值：后面的趟把它的定义收成「那个字段」时，它是字段的别名，不是一份拷贝
    /// （见 <see cref="Semantics.InteriorAddressAliasFolding"/>）。
    /// </summary>
    public static bool? IsInteriorAddress(SemanticExpression.Local local, out long offset)
    {
        offset = 0;
        if (!TryValue(local, out var facts, out var value) || CurrentTypes is not { } types)
        {
            return null;
        }

        var address = facts.Classify(types.Through(facts.FormOf(value)));
        if (address.Kind != AddressKind.Rooted || address.Offset == 0)
        {
            return false;
        }

        var pointed = types.TypeOf(address.Base);
        if (pointed.Object is null
            && pointed.Type is not TypeConstraint.ManagedByRef
            && pointed.Runtime is not (RuntimeKind.ValuePointer or RuntimeKind.StaticStorage))
        {
            return false;
        }

        offset = address.Offset;
        return true;
    }

    /// <summary>诊断用：这颗局部的地址分类与根的定性（<see cref="IsInteriorAddress"/> 的依据）；不是 SSA 值为空。</summary>
    public static string? DescribeAddress(SemanticExpression.Local local)
    {
        if (!TryValue(local, out var facts, out var value))
        {
            return null;
        }

        var form = facts.FormOf(value);
        var address = facts.Classify(CurrentTypes?.Through(form) ?? form);
        return $"{address.Kind}+{address.Offset} 根={address.Base.Kind}#{address.Base.Value.Id} 定性={CurrentTypes?.TypeOf(address.Base).ToString() ?? "没有定性层"}";
    }

    private sealed class Exit(Method entered) : IDisposable
    {
        private bool _done;

        public void Dispose()
        {
            if (!_done)
            {
                // 弱表的每一项是一枚依赖句柄：表不清，键还活着时值就一直活着（与表本身还有没有人引用无关）。
                entered.Frames?.Clear();
                if (ReferenceEquals(s_current.Value, entered))
                {
                    s_current.Value = entered.Parent;
                }

                _done = true;
            }
        }
    }
}
