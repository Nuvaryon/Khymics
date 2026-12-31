using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record DeadReceiverFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 LTO 死实参消除留下的接收者换回真正的对象。
///
/// 被调方法的体里不碰 <c>this</c>（只用形参、静态成员）时，LLVM 的 deadargelim 允许调用点给 <c>x0</c>
/// 传任意东西——常见的是上一次调用的返回值原样留在 <c>x0</c> 里：<c>text = handler.text; Check(x0 = text, x1 = text)</c>，
/// 产物成了 <c>text.Check(text)</c>；显示类的 lambda 里则是 <c>x8 = this.&lt;&gt;4__this; cbz x8; b Outer.M</c>，
/// <c>x0</c> 还是显示类自己。这是 il2cpp 以外的编译器行为，任何 Unity 版本都会出现。
///
/// 判据只用类型：直接调用（非虚）的接收者静态类型已知、且按 metadata 的继承链**确定**不能当被调方法的声明类型用
/// （<c>String</c> 不是 <c>AppsFlyerManager</c>），那这个接收者就是垃圾。换成什么：当前方法的 <c>this</c> 能当声明类型用
/// 就换 <c>this</c>；否则在调用点之前（同块或沿唯一前驱往回几块）找最近一个静态类型能当声明类型用的局部——
/// 编译器为它留下的空检查就是那次真正的接收者读。继承链算不出（泛型基类断链等）就不动。
///
/// 接收者还没定型、只是上一次调用留在 x0 里的返回值（<c>textPrice.text = text</c> 的 set_text 是虚调用，早趟还认不出它返回 void）时，
/// 类型说明不了什么，判据换成 il2cpp 的空检查：实例调用是 <c>NullCheck(L); M(L, …)</c>，新鲜的调用结果没法证明非空，
/// 源码的接收者若真是那次返回值，紧挨着调用查的就是它。查的却是另一颗能当声明类型用的值（<c>UpgradesManager.Instance</c>），
/// 那一颗才是接收者；从那次调用到这里一次空检查都没有、被调方法又在当前类型（或它的基类）上，接收者是不被检查的 this
/// （SVG 里 <c>VectorAngle</c> 前一次调用是 sincosf）。这只能在空检查还没折掉的早趟看。
/// </summary>
public static class DeadReceiverFolding
{
    private const int PredecessorHops = 4;

    /// <summary>
    /// 降层给「调用点没有给接收者赋值」的那一格写的原因：被调方的入口不读 x0，调用点上 x0 里又只是上一次调用留下的东西
    /// （SemanticLoweringSession.EliminatedReceiver）。当前方法的 this 当不了声明类型时降层给不出值，留这个记号；
    /// 这里趁空检查还在，按 il2cpp 的 <c>NullCheck(L); M(L, …)</c> 认回来。
    /// </summary>
    internal const string EliminatedReceiverReason = "调用点没有给接收者赋值（被调方不读 this）";

    private static bool IsEliminatedReceiver(SemanticExpression receiver) =>
        receiver is SemanticExpression.Unknown { Reason: EliminatedReceiverReason };

    /// <summary>IL2CPP_TRACE_DEADRECV=1：每一处换接收者（哪条规则、被调方读不读 this、换之前之后）；被「被调方读 this」拦下的也列。</summary>
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DEADRECV") == "1";

    /// <summary>
    /// 被调方的机器码读 this（<see cref="SemanticExpression.Call.ReceiverRead"/> 为 true）：寄存器里的就是接收者，哪条规则都不换。
    /// 类型看着当不了声明类型，是前面定型的事——照着换成 this 或附近类型合适的值，换出来的是另一个对象上的调用，没有任何残留标记。
    /// </summary>
    private static bool ReadsReceiver(SemanticExpression.Call call, string rule, TypeKey owner)
    {
        if (call.ReceiverRead != true)
        {
            return false;
        }

        if (s_trace)
        {
            Console.Error.WriteLine($"[dead-recv gated] {rule} {owner.FullName} → {call.Method} 接收者 {SemanticDump.Expression(call.Receiver!)}");
        }

        return true;
    }

    private static SemanticExpression Noted(SemanticExpression.Call call, SemanticExpression receiver, string rule, TypeKey owner)
    {
        if (s_trace)
        {
            var read = call.ReceiverRead switch { true => "读", false => "不读", null => "?" };
            Console.Error.WriteLine(
                $"[dead-recv] {rule} read={read} {owner.FullName} → {call.Method} {SemanticDump.Expression(call.Receiver!)} ⇒ {SemanticDump.Expression(receiver)}");
        }

        return call with { Receiver = receiver };
    }

    /// <summary>状态机 / 显示类上捕获的外层对象 <c>this.&lt;&gt;4__this</c>，类型能当 <paramref name="declaring"/> 用时。</summary>
    private static SemanticExpression? OuterThis(
        SemanticExpression? self,
        TypeKey owner,
        TypeKey declaring,
        IInstanceFieldLookup lookup,
        Evidence.EvidenceSet evidence) =>
        self is not null
        && lookup.FindInstanceFieldByName(owner, "<>4__this") is { Type: TypeConstraint.ManagedReference { Type: { } captured } } outer
        && (TypeKey.SameDefinition(captured, declaring) || lookup.IsAssignableTo(captured, declaring, owner) == true)
            ? new SemanticExpression.Field(outer.Key, self, false, outer.Type, evidence)
            : null;

    /// <summary>从上一次调用的定义走到这次调用，最多扫这么多块。</summary>
    private const int StaleRegionBlocks = 16;

    /// <param name="nullChecksIntact">il2cpp 的 <c>NullCheck</c> 分支还在 IR 里（<see cref="ImplicitCheckFolding"/> 之前）。</param>
    public static DeadReceiverFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup, bool nullChecksIntact = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        // NativeCalleeInlining 提升的无元数据原生函数（<native>::sub_...）没有真实签名：
        // 入口的 x0 / x1 被占位绑成了 this:ref <native> 与 runtime.methodinfo()，实际是调用方传入的任意寄存器实参。
        // 在内联替换前绝不能把 runtime.methodinfo() 当作死 MethodInfo* 指针清成 0（否则会破坏 x1 实参，如 ReadOnlySpan._length）；
        // 内联进真实宿主方法后会用真实实参再跑本趟。
        if (lookup is null
            || method.Method.DeclaringType is { Assembly: "", Name: "<native>" })
        {
            return new DeadReceiverFoldingResult(method, 0);
        }

        var owner = method.Method.DeclaringType;
        var self = method.IsStatic
            ? null
            : method.Parameters.FirstOrDefault(parameter => parameter.Index == -1)
                ?? new SemanticExpression.Parameter(
                    -1,
                    "this",
                    new TypeConstraint.ManagedReference(owner, method.ReturnType.Evidence),
                    method.ReturnType.Evidence);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    list = [];
                    predecessors[successor] = list;
                }

                list.Add(block.Id);
            }
        }

        var undefined = SemanticDefUse.UndefinedReads(method);
        // 跳转表的边不在语句后继里，从定义到调用的那一段扫不全：有间接分支的方法不认陈旧接收者。
        var single = SingleDefinitions(method);
        var definitions = nullChecksIntact
            && !method.Blocks.Any(block => block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch)
            ? single
            : null;
        var webs = CopyWebs.Of(method);
        var narrowOnly = NarrowOnlyLocals(method);
        var reads = LocalReads(method);
        var dominators = new Lazy<SemanticDominators>(() => SemanticDominators.Compute(method));
        var nextLocal = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Where(l => l.Id < SemanticLocalRenumbering.NestedBase)
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var phiState = new ReceiverPhiState(nextLocal);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var count = folded;
                var position = index;
                List<SemanticStatement>? hoistedBefore = null;
                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => Rewrite(expression, owner, self, lookup, undefined, single, definitions, webs, narrowOnly, block, position, blocks, predecessors, reads, dominators, phiState, statement.Evidence, ref hoistedBefore, ref count));
                if (next is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: var assignedVoid
                    } voidAssign
                    && IsDirectVoidCall(assignedVoid))
                {
                    next = new SemanticStatement.Expression(assignedVoid, voidAssign.Evidence);
                    count++;
                }

                if (hoistedBefore is { Count: > 0 })
                {
                    foreach (var hoisted in hoistedBefore)
                    {
                        statements.Add(hoisted);
                    }

                    changed = true;
                }

                folded = count;
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (phiState.Insertions.Count > 0)
        {
            foreach (var (predId, assigns) in phiState.Insertions)
            {
                var source = rewritten.GetValueOrDefault(predId, blocks[predId]);
                var builder = source.Statements.ToBuilder();
                var insertAt = builder.Count > 0 && IsTerminator(builder[^1]) ? builder.Count - 1 : builder.Count;
                foreach (var assign in assigns)
                {
                    builder.Insert(insertAt++, assign);
                }

                rewritten[predId] = new SemanticBlock(predId, builder.ToImmutable(), source.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new DeadReceiverFoldingResult(method, 0)
            : new DeadReceiverFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private sealed class ReceiverPhiState(int nextLocal)
    {
        public int NextLocal = nextLocal;
        public Dictionary<int, List<SemanticStatement>> Insertions { get; } = new();
    }

    private static bool IsTerminator(SemanticStatement statement) =>
        statement is SemanticStatement.Branch
            or SemanticStatement.ConditionalBranch
            or SemanticStatement.IndirectBranch
            or SemanticStatement.Return
            or SemanticStatement.Throw;

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        TypeKey owner,
        SemanticExpression.Parameter? self,
        IInstanceFieldLookup lookup,
        IReadOnlySet<int> undefined,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)>? definitions,
        CopyWebs? webs,
        IReadOnlySet<int> narrowOnly,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlyDictionary<int, int> reads,
        Lazy<SemanticDominators> dominators,
        ReceiverPhiState phiState,
        Evidence.EvidenceSet statementEvidence,
        ref List<SemanticStatement>? hoistedBefore,
        ref int folded)
    {
        // 死实参消除同样落在普通实参上：被调方法不读的形参，调用点传什么都行，寄存器里剩的常是刚为类初始化检查读出的
        // TypeInfo（`LeanTween.internalOnLevelWasLoaded(scene.buildIndex)` 只剩 `(int)typeof(LeanTween)`，
        // `SetupPlayerCohort(-1, false)` 的 -1 同样）。metadata 指针在 C# 里当不了标量：那一格写成形参类型的 default。
        if (expression is SemanticExpression.Call
            {
                Dispatch: CallDispatch.Direct,
                ParameterTypes: { IsDefault: false } parameterTypes
            } argumented
            && parameterTypes.Length == argumented.Arguments.Length
            && DeadScalarArguments(argumented.Arguments, parameterTypes, single) is { } revivedArguments)
        {
            folded++;
            expression = argumented with { Arguments = revivedArguments };
        }

        if (expression is SemanticExpression.Call
            {
                Dispatch: CallDispatch.Direct or CallDispatch.Virtual,
                Receiver: { } clobberReceiver,
                Method: { DeclaringType: { } clobberDeclaring }
            } clobbered
            && (IsDeadCallerSavedReceiver(clobberReceiver, undefined, single, block, statementIndex, blocks, predecessors)
                // `mov x0, xzr; bl Outer.M`：被调方不读 this，LTO 把这一格写成了 0。
                || clobberReceiver is SemanticExpression.Constant { Value: null or 0L or 0UL or 0 }
                || IsDirectVoidCall(clobberReceiver)
                || IsVoidRuntimeResult(clobberReceiver, single)
                || IsNarrowIntegerReceiver(clobberReceiver, clobberDeclaring, single, narrowOnly)
                || IsMetadataPointerReceiver(clobberReceiver, clobberDeclaring, single, lookup)
                || IsInteriorPointerReceiver(clobberReceiver, clobberDeclaring, single, lookup, owner)
                || IsEliminatedReceiver(clobberReceiver)
                // 机器码已证被调方完全不读 this（ReceiverRead == false），且调用点留在 x0 里的静态类型无法赋值给声明类型
                // （含未定型 ManagedByRef / Unknown 的 φ 残留）：这是 Clang IPO 死实参消除，按标准恢复链找回合法接收者。
                || (clobbered.Dispatch == CallDispatch.Direct
                    && clobbered.ReceiverRead == false
                    && !IsSystemObject(clobberDeclaring)
                    && clobberReceiver is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.Unknown
                    && !(StaticType(clobberReceiver) is { } deadStaticType
                        && (TypeKey.SameDefinition(deadStaticType, clobberDeclaring)
                            || lookup.IsAssignableTo(deadStaticType, clobberDeclaring, owner) == true))))
            && !ReadsReceiver(clobbered, "clobber", owner))
        {
            if (self is not null && TypeKey.SameDefinition(owner, clobberDeclaring))
            {
                if (IsDirectVoidCall(clobberReceiver))
                {
                    (hoistedBefore ??= []).Add(new SemanticStatement.Expression(clobberReceiver, statementEvidence));
                }

                folded++;
                return Noted(clobbered, self, "clobber:self", owner);
            }

            // 当前类型只是继承了被调方法：照样是 this。当前类型根本当不了声明类型（显示类、迭代器里调外层对象的方法）：
            // this 用不上，接收者是 il2cpp 紧挨着调用留下的那次空检查查的值。
            // 空检查也找不到时（被调方不读 this，il2cpp 的那次检查也一并没了：g2 UniversesScreen 协程里的 MoveUniverseUI），
            // 状态机 / 显示类捕获的外层对象 `<>4__this` 能当声明类型用就是它——接收者是垃圾，被调方不读它，取源码里那个对象。
            if (clobbered.Dispatch == CallDispatch.Direct
                && (self is not null && lookup.IsAssignableTo(owner, clobberDeclaring, owner) == true
                    ? self
                    : CheckedReceiverBefore(block, statementIndex, clobberDeclaring, owner, lookup, blocks, predecessors, single)
                        ?? UnusedDowncastBefore(block, statementIndex, clobberDeclaring, owner, lookup, blocks, dominators, reads, single)
                        ?? OuterThis(self, owner, clobberDeclaring, lookup, clobbered.Evidence)
                        ?? StaticOfClassPointer(clobberReceiver, clobberDeclaring, owner, single, lookup, clobbered.Evidence)
                        ?? (IsEliminatedReceiver(clobberReceiver) || clobbered.ReceiverRead == false
                            ? AllocatedReceiverBefore(block.Id, statementIndex, clobberDeclaring, owner, lookup, single, dominators)
                                ?? DominatingTypedReceiverBefore(block.Id, statementIndex, clobberDeclaring, owner, lookup, blocks, predecessors, dominators, single)
                                ?? FindTypedValueBefore(block, statementIndex, clobberDeclaring, owner, lookup, blocks, predecessors)
                                ?? (IsEliminatedReceiver(clobberReceiver)
                                    ? TailMergedEliminatedReceiverBefore(block, statementIndex, clobberDeclaring, owner, lookup, blocks, predecessors, dominators, clobbered.Evidence, phiState)
                                    : null)
                            : null)) is { } revived)
            {
                if (IsDirectVoidCall(clobberReceiver))
                {
                    (hoistedBefore ??= []).Add(new SemanticStatement.Expression(clobberReceiver, statementEvidence));
                }

                folded++;
                return Noted(clobbered, revived, "clobber:revived", owner);
            }
        }

        // 空检查尚在（ImplicitCheckFolding 之前）且机器码已证被调方不读 this（ReceiverRead == false）：
        // 即使 x0 此时还留着未折叠的 φ / 间接调用返回值（尚未被 VoidCallResultFolding 标成未定义），
        // 只要接收者当前静态类型不能当声明类型用，且紧挨着调用、中间没有别的调用的一处 IL2CPP NullCheck(R)
        // 查的正是可赋值给声明类型的对象（含尚未折叠成 Field 的 load.unknown(owner, off)），R 就是源码接收者。
        if (definitions is not null
            && expression is SemanticExpression.Call
            {
                Dispatch: CallDispatch.Direct,
                Receiver: { } uncheckedDeadRecv,
                Method: { DeclaringType: { } uncheckedDeclaring },
                ReceiverRead: false
            } uncheckedDeadCall
            && !(StaticType(uncheckedDeadRecv) is { } existingType
                && (TypeKey.SameDefinition(existingType, uncheckedDeclaring)
                    || lookup.IsAssignableTo(existingType, uncheckedDeclaring, owner) == true))
            && CheckedReceiverBefore(block, statementIndex, uncheckedDeclaring, owner, lookup, blocks, predecessors, single) is { } checkedBefore)
        {
            folded++;
            return Noted(uncheckedDeadCall, checkedBefore, "nullcheck:dead-recv", owner);
        }

        if (definitions is not null
            && expression is SemanticExpression.Call
            {
                Dispatch: CallDispatch.Direct,
                Receiver: SemanticExpression.Local stale,
                Method: { DeclaringType: { } staleDeclaring }
            } staleCall
            && StaticType(stale) is null
            && StaleReceiver(stale, staleDeclaring, owner, self, lookup, definitions, block, statementIndex, blocks, predecessors) is { } revivedStale
            && !ReadsReceiver(staleCall, "stale", owner))
        {
            folded++;
            return Noted(staleCall, revivedStale, "stale", owner);
        }

        // 接收者 φ 网里能当对象用的只有 this（见 CopyWebs.OnlyThisOrJunk），方法里也没有查过别的可能是接收者的值：接收者是 this。
        // 晚期（空检查已剥离）仅在机器码已证被调方不读 this（ReceiverRead == false）时才沿 CopyWebs 归回 this。
        if (webs is not null
            && self is not null
            && expression is SemanticExpression.Call
            {
                Dispatch: CallDispatch.Direct,
                Receiver: SemanticExpression.Local web,
                Method: { DeclaringType: { } webDeclaring }
            } webCall
            && (definitions is not null || webCall.ReceiverRead == false)
            && (TypeKey.SameDefinition(owner, webDeclaring) || lookup.IsAssignableTo(owner, webDeclaring, owner) == true)
            && webs.OnlyThisOrJunk(web, undefined)
            && !ChecksAnotherReceiver(blocks, webDeclaring, owner, lookup)
            && !ReadsReceiver(webCall, "web", owner))
        {
            folded++;
            return Noted(webCall, self, "web", owner);
        }

        if (expression is not SemanticExpression.Call
            {
                Dispatch: CallDispatch.Direct,
                Receiver: { } receiver,
                Method: { DeclaringType: { } declaring }
            } call
            // 接收者本身是一次调用（单用之后代进来的 `GeneratePlaneTriangles(…).WriteTris(…)`）：换掉就把那次调用丢了。
            || receiver is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field)
            || StaticType(receiver) is not { } receiverType
            || TypeKey.SameDefinition(receiverType, declaring)
            || !IsArrayOutsideSystem(receiverType, declaring) && lookup.IsAssignableTo(receiverType, declaring, owner) != false
            // 接收者的静态类型是声明类型的（非 System.Object）基类：运行时对象完全可能就是声明类型，
            // 静态类型只是定得宽了，算不上垃圾。System.Object 不带信息（擦除的泛型、未定型的引用），照旧按垃圾判。
            || !IsSystemObject(receiverType) && lookup.IsAssignableTo(declaring, receiverType, owner) != false
            || ReadsReceiver(call, "type", owner))
        {
            return expression;
        }

        if (self is not null && lookup.IsAssignableTo(owner, declaring, owner) == true)
        {
            if (receiver is SemanticExpression.Parameter { Index: -1 })
            {
                return expression;
            }

            folded++;
            return Noted(call, self, "type:self", owner);
        }

        if (FindTypedValueBefore(block, statementIndex, declaring, owner, lookup, blocks, predecessors) is not { } replacement)
        {
            return expression;
        }

        folded++;
        return Noted(call, replacement, "type:nearest", owner);
    }

    /// <summary>
    /// 被调方不读 this、调用点也没给接收者赋值（<see cref="EliminatedReceiverReason"/>），il2cpp 的空检查也一并没了：clang 知道接收者非空
    /// （检查才折得掉），而本方法里 `new` 出来的对象正是它知道非空的值（il2cpp 的分配失败抛异常、不返回 null）。
    /// 支配这次调用、类型能当声明类型用、只赋值一次且就是那次分配的局部：换成它——被调方不读 this，换成哪一颗非空的同类型值行为都一样，
    /// 这里不是在猜身份，只是给 C# 的实例调用一个不会抛空引用的接收者（KwaiAds KwaiAdSDKInit.InitializeKwaiAdSDK：
    /// `var callback = new KwaiUnityCallback(); if (…) { callback.onFail(2, …); return; }`）。几颗都合用时取定义离调用最近的那颗。
    /// </summary>
    private static SemanticExpression? AllocatedReceiverBefore(
        int callBlock,
        int statementIndex,
        TypeKey declaring,
        TypeKey owner,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single,
        Lazy<SemanticDominators> dominators)
    {
        SemanticExpression.Local? best = null;
        (int Block, int Index) bestAt = default;
        foreach (var (id, (definitionBlock, definitionIndex, value)) in single)
        {
            if (value is not SemanticExpression.NewObject { Type: TypeConstraint.ManagedReference, ObjectType: var allocated }
                || !(TypeKey.SameDefinition(allocated, declaring) || lookup.IsAssignableTo(allocated, declaring, owner) == true)
                || !(definitionBlock == callBlock ? definitionIndex < statementIndex : dominators.Value.Dominates(definitionBlock, callBlock)))
            {
                continue;
            }

            // 离调用最近：被另一颗的定义块支配（更深），或同块里更靠后。
            if (best is null
                || definitionBlock == bestAt.Block && definitionIndex > bestAt.Index
                || definitionBlock != bestAt.Block && dominators.Value.Dominates(bestAt.Block, definitionBlock))
            {
                best = new SemanticExpression.Local(id, null, new TypeConstraint.ManagedReference(allocated, value.Evidence), value.Evidence);
                bestAt = (definitionBlock, definitionIndex);
            }
        }

        return best;
    }

    /// <summary>
    /// 被调方不读 this 且调用点没给接收者赋值（clang 证明了接收者非空，如刚调过同一对象的另一实例方法或通过空检查的局部）：
    /// 在支配调用点的块中取离调用最近的一处同类型/可赋值接收者（先前实例调用的接收者，或单定义局部/形参），还原合法的 C# 接收者。
    /// </summary>
    private static SemanticExpression? DominatingTypedReceiverBefore(
        int callBlock,
        int statementIndex,
        TypeKey declaring,
        TypeKey owner,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        Lazy<SemanticDominators> dominators,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single)
    {
        bool Matches(SemanticExpression candidate) =>
            StaticType(candidate) is { } type
            && !IsSystemObject(type)
            && (TypeKey.SameDefinition(type, declaring) || lookup.IsAssignableTo(type, declaring, owner) == true);

        SemanticExpression? best = null;
        (int Block, int Index) bestAt = default;
        var bestIsPriorReceiver = false;

        void Consider(SemanticExpression candidate, int blockId, int idx, bool isPriorReceiver)
        {
            if (!Matches(candidate))
            {
                return;
            }

            var needsWindowCheck = candidate switch
            {
                SemanticExpression.Local local => !single.ContainsKey(local.Id),
                SemanticExpression.Parameter => true,
                _ => true
            };
            if (needsWindowCheck
                && MayWriteExpressionBetween(blocks, predecessors, blockId, idx, callBlock, statementIndex, candidate))
            {
                return;
            }

            var dominatesBetter = best is null
                || (isPriorReceiver && !bestIsPriorReceiver)
                || (isPriorReceiver == bestIsPriorReceiver
                    && (blockId == bestAt.Block
                        ? idx > bestAt.Index
                        : dominators.Value.Dominates(bestAt.Block, blockId)));
            if (dominatesBetter)
            {
                best = candidate;
                bestAt = (blockId, idx);
                bestIsPriorReceiver = isPriorReceiver;
            }
        }

        static bool IsStableReceiver(
            SemanticExpression expr,
            IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> singleDefs) =>
            expr switch
            {
                SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Field { IsStatic: true } => true,
                SemanticExpression.Field { IsStatic: false, Receiver: { } inner } =>
                    inner switch
                    {
                        SemanticExpression.Local local => singleDefs.ContainsKey(local.Id),
                        SemanticExpression.Parameter => true,
                        SemanticExpression.Field nested => IsStableReceiver(nested, singleDefs),
                        _ => false
                    },
                _ => false
            };

        foreach (var candidateBlock in blocks.Values)
        {
            if (candidateBlock.Id != callBlock && !dominators.Value.Dominates(candidateBlock.Id, callBlock))
            {
                continue;
            }

            var limit = candidateBlock.Id == callBlock ? statementIndex : candidateBlock.Statements.Length;
            for (var index = 0; index < limit; index++)
            {
                var stmt = candidateBlock.Statements[index];
                // 优先取支配路径上已经作为实例调用接收者或实例字段宿主被硬件解引用证明非空的对象（含静态单例字段如 LoginManager.instance）。
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Call { Receiver: { } priorRecv }
                        && !IsEliminatedReceiver(priorRecv)
                        && IsStableReceiver(priorRecv, single))
                    {
                        Consider(priorRecv, candidateBlock.Id, index, isPriorReceiver: true);
                    }
                    else if (node is SemanticExpression.Field { IsStatic: false, Receiver: { } derefRecv }
                        && !IsEliminatedReceiver(derefRecv)
                        && IsStableReceiver(derefRecv, single))
                    {
                        Consider(derefRecv, candidateBlock.Id, index, isPriorReceiver: true);
                    }
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var assigned }
                    && single.ContainsKey(local.Id)
                    && !IsMetadataPointer(assigned))
                {
                    Consider(local, candidateBlock.Id, index, isPriorReceiver: false);
                }
            }
        }

        return best;
    }

    private static bool MayWriteExpressionBetween(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        int startBlockId,
        int startIndex,
        int endBlockId,
        int endIndex,
        SemanticExpression target)
    {
        static bool WritesExpr(SemanticExpression written, SemanticExpression candidate) =>
            (written, candidate) switch
            {
                (SemanticExpression.Local writtenLocal, SemanticExpression.Local candidateLocal) =>
                    writtenLocal.Id == candidateLocal.Id,
                (SemanticExpression.Parameter writtenParam, SemanticExpression.Parameter candidateParam) =>
                    writtenParam.Index == candidateParam.Index,
                (SemanticExpression.Field writtenField, SemanticExpression.Field candidateField) =>
                    FieldKey.TokenCompatibleEquals(writtenField.Key, candidateField.Key)
                    || (candidateField.Receiver is { } inner && WritesExpr(written, inner)),
                (_, SemanticExpression.Field { Receiver: { } inner }) =>
                    WritesExpr(written, inner),
                _ => false
            };

        bool WritesTarget(SemanticStatement statement) =>
            statement is SemanticStatement.Assign assign && WritesExpr(assign.Target, target);

        if (startBlockId == endBlockId)
        {
            if (!blocks.TryGetValue(endBlockId, out var sameBlock))
            {
                return true;
            }

            for (var index = startIndex + 1; index < endIndex; index++)
            {
                if (WritesTarget(sameBlock.Statements[index]))
                {
                    return true;
                }
            }

            return false;
        }

        if (!blocks.TryGetValue(endBlockId, out var endBlock))
        {
            return true;
        }

        for (var index = 0; index < endIndex; index++)
        {
            if (WritesTarget(endBlock.Statements[index]))
            {
                return true;
            }
        }

        var visited = new HashSet<int> { endBlockId };
        var stack = new Stack<int>();
        if (predecessors.TryGetValue(endBlockId, out var initialIncoming))
        {
            foreach (var pred in initialIncoming)
            {
                stack.Push(pred);
            }
        }

        while (stack.Count > 0)
        {
            var currentId = stack.Pop();
            if (!visited.Add(currentId) || !blocks.TryGetValue(currentId, out var currentBlock))
            {
                continue;
            }

            if (currentId == startBlockId)
            {
                for (var index = startIndex + 1; index < currentBlock.Statements.Length; index++)
                {
                    if (WritesTarget(currentBlock.Statements[index]))
                    {
                        return true;
                    }
                }

                continue;
            }

            for (var index = 0; index < currentBlock.Statements.Length; index++)
            {
                if (WritesTarget(currentBlock.Statements[index]))
                {
                    return true;
                }
            }

            if (predecessors.TryGetValue(currentId, out var incoming))
            {
                foreach (var pred in incoming)
                {
                    stack.Push(pred);
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 数组只能当 System.Array / object 及它们实现的接口的接收者；声明类型是 System 以外的类型时（SurfaceGenerator 的
    /// `array3.WriteTris(…)`，x0 里留的是上一次调用返回的 int[]）一定当不了。继承链查数组常常查不出，就按这条判。
    /// </summary>
    private static bool IsArrayOutsideSystem(TypeKey receiverType, TypeKey declaring) =>
        ManagedArrayType.RankOf(receiverType.Name) >= 1
        && !declaring.Namespace.StartsWith("System", StringComparison.Ordinal);

    /// <summary>
    /// 调用点之前最近一个静态类型能当 <paramref name="declaring"/> 用的局部：先看同块前面的语句，再沿唯一前驱往回走。
    /// 多条前驱就停——那时哪条路上的值都不能保证到得了这里。
    /// </summary>
    private static SemanticExpression? FindTypedValueBefore(
        SemanticBlock block,
        int statementIndex,
        TypeKey declaring,
        TypeKey owner,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var current = block;
        var upto = statementIndex;
        var writtenLocals = new HashSet<int>();
        var writtenParams = new HashSet<int>();
        var clobberedHeap = false;
        for (var hop = 0; hop <= PredecessorHops; hop++)
        {
            for (var index = upto - 1; index >= 0; index--)
            {
                var statement = current.Statements[index];
                // 局部定义，或编译器留下的空检查 `if (X == null) throw`——空检查在的时候局部往往已经被代进条件里了。
                var candidate = statement switch
                {
                    // 内联 castclass 读进寄存器的 klass（`x8 = metadata.type:Dictionary`）类型上挂着 T，但它是类指针，不是实例。
                    SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var pointer } when IsMetadataPointer(pointer) => null,
                    SemanticStatement.Assign { Target: SemanticExpression.Local local } => local,
                    SemanticStatement.ConditionalBranch { Condition: SemanticExpression.Binary { Operator: "==" or "!=" } test }
                        when IsNullOrZero(test.Right) => test.Left,
                    _ => null
                };
                if (candidate is not null
                    && !IsCandidateClobberedAfter(candidate, writtenLocals, writtenParams, clobberedHeap)
                    && StaticType(candidate) is { } type
                    && (TypeKey.SameDefinition(type, declaring) || lookup.IsAssignableTo(type, declaring, owner) == true))
                {
                    return candidate;
                }

                RecordInterveningEffect(statement, writtenLocals, writtenParams, ref clobberedHeap);
            }

            if (!predecessors.TryGetValue(current.Id, out var incoming)
                || incoming.Count != 1
                || !blocks.TryGetValue(incoming[0], out var previous))
            {
                return null;
            }

            current = previous;
            upto = current.Statements.Length;
        }

        return null;
    }

    private static bool IsCandidateClobberedAfter(
        SemanticExpression candidate,
        HashSet<int> writtenLocals,
        HashSet<int> writtenParams,
        bool clobberedHeap)
    {
        foreach (var node in SemanticExpressionWalk.All(candidate))
        {
            switch (node)
            {
                case SemanticExpression.Local local when writtenLocals.Contains(local.Id):
                    return true;
                case SemanticExpression.Parameter param when writtenParams.Contains(param.Index):
                    return true;
                case SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference when clobberedHeap:
                    return true;
            }
        }

        return false;
    }

    private static void RecordInterveningEffect(
        SemanticStatement statement,
        HashSet<int> writtenLocals,
        HashSet<int> writtenParams,
        ref bool clobberedHeap)
    {
        switch (statement)
        {
            case SemanticStatement.Assign { Target: SemanticExpression.Local local }:
                writtenLocals.Add(local.Id);
                break;
            case SemanticStatement.Assign { Target: SemanticExpression.Parameter param }:
                writtenParams.Add(param.Index);
                break;
            case SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference }:
            case SemanticStatement.StoreIntrinsic:
                clobberedHeap = true;
                break;
        }

        if (SemanticExpressionWalk.All(statement).Any(expr =>
                expr is SemanticExpression.Call
                    or SemanticExpression.NewObject
                    or SemanticExpression.NewArray
                    or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or "memset" or "memcpy" }))
        {
            clobberedHeap = true;
        }
    }

    /// <summary>
    /// il2cpp 的实例调用是 <c>NullCheck(L); M(L, …)</c>：实参先求值，接收者的空检查紧挨着调用。所以从调用往回
    /// （同块，再沿唯一前驱），跨过的语句里没有别的调用时，最近一处失败边走运行时空引用抛出的检查查的就是接收者。
    /// 那颗值的静态类型当不了 <paramref name="declaring"/> 就不认——最近那处是实参的检查，接收者的被编译器并掉了。
    /// </summary>
    private static SemanticExpression? CheckedReceiverBefore(
        SemanticBlock block,
        int statementIndex,
        TypeKey declaring,
        TypeKey owner,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)>? single = null)
    {
        var current = block;
        var upto = statementIndex;
        for (var hop = 0; hop <= PredecessorHops; hop++)
        {
            for (var index = upto - 1; index >= 0; index--)
            {
                var statement = current.Statements[index];
                if (statement is SemanticStatement.ConditionalBranch
                    {
                        Condition: SemanticExpression.Binary { Operator: "==" or "!=" } test
                    } check
                    && IsNullOrZero(test.Right))
                {
                    var failing = test.Operator == "==" ? check.TrueBlock : check.FalseBlock;
                    if (!ImplicitCheckFolding.FailsWithNullReference(failing, blocks))
                    {
                        continue;
                    }

                    if (StaticType(test.Left) is { } type
                        && (TypeKey.SameDefinition(type, declaring) || lookup.IsAssignableTo(type, declaring, owner) == true))
                    {
                        return test.Left;
                    }

                    // 早趟（UnknownLoadFolding 之前）空检查里的字段读仍是 `load.unknown(owner, off)`：
                    // 按宿主类型与字段偏移解析为对应的实例字段，避免紧随其后的 ImplicitCheckFolding 把空检查连同字段读一并删掉。
                    if (TryResolveCheckedField(test.Left, declaring, owner, lookup, single) is { } checkedField)
                    {
                        return checkedField;
                    }

                    return null;
                }

                if (SemanticExpressionWalk.All(statement).Any(item => item is SemanticExpression.Call or SemanticExpression.NewObject))
                {
                    return null;
                }
            }

            if (!predecessors.TryGetValue(current.Id, out var incoming)
                || incoming.Count != 1
                || !blocks.TryGetValue(incoming[0], out var previous))
            {
                return null;
            }

            current = previous;
            upto = current.Statements.Length;
        }

        return null;
    }

    private static SemanticExpression.Field? TryResolveCheckedField(
        SemanticExpression tested,
        TypeKey declaring,
        TypeKey owner,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)>? single)
    {
        var current = tested;
        for (var depth = 0; depth < 4 && single is not null && current is SemanticExpression.Local loc && single.TryGetValue(loc.Id, out var def); depth++)
        {
            current = def.Value;
        }

        SemanticExpression? target = null;
        long offset = 0;
        if (current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var directBase, var offExpr] }
            && SemanticConstants.TryInt64(offExpr, out offset))
        {
            target = directBase;
        }
        else if (current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var addr] })
        {
            if (addr is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var p1, var p2] })
            {
                if (SemanticConstants.TryInt64(p1, out offset))
                {
                    target = p2;
                }
                else if (SemanticConstants.TryInt64(p2, out offset))
                {
                    target = p1;
                }
            }
            else if (addr is SemanticExpression.Binary { Operator: "+", Left: var b1, Right: var b2 })
            {
                if (SemanticConstants.TryInt64(b1, out offset))
                {
                    target = b2;
                }
                else if (SemanticConstants.TryInt64(b2, out offset))
                {
                    target = b1;
                }
            }
        }

        if (target is null)
        {
            return null;
        }

        var unwrappedTarget = target;
        for (var depth = 0; depth < 4 && single is not null && unwrappedTarget is SemanticExpression.Local tLoc && single.TryGetValue(tLoc.Id, out var tDef); depth++)
        {
            unwrappedTarget = tDef.Value;
        }

        var targetType = StaticType(unwrappedTarget)
            ?? (unwrappedTarget is SemanticExpression.Parameter { Index: -1 } ? owner : (TypeKey?)null);
        if (targetType is not { } hostType
            || lookup.FindInstanceField(hostType, offset, owner) is not { Type: TypeConstraint.ManagedReference { Type: { } fieldType } } field
            || !(TypeKey.SameDefinition(fieldType, declaring) || lookup.IsAssignableTo(fieldType, declaring, owner) == true))
        {
            return null;
        }

        return new SemanticExpression.Field(field.Key, unwrappedTarget, false, field.Type, tested.Evidence);
    }

    /// <summary>
    /// 尾合并的消除接收者调用（多条前驱各自对实例做完空检查后汇合进同一块调用不读 this 的方法）：
    /// 若每条入边前驱均能通过空检查（或次选最近同类型值）定位到一个纯接收者表达式，
    /// 全部相同则直接复用，不同则分配新鲜 φ 局部并在各前驱终结语句前分别赋值。
    /// 不处理循环头（任一前驱被当前块支配）。
    /// </summary>
    private static SemanticExpression? TailMergedEliminatedReceiverBefore(
        SemanticBlock block,
        int statementIndex,
        TypeKey declaring,
        TypeKey owner,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        Lazy<SemanticDominators> dominators,
        Evidence.EvidenceSet evidence,
        ReceiverPhiState phiState)
    {
        if (!predecessors.TryGetValue(block.Id, out var rawIncoming))
        {
            return null;
        }

        var incoming = rawIncoming.Distinct().ToList();
        if (incoming.Count is < 2 or > 16
            || incoming.Contains(block.Id)
            || incoming.Any(pred => !blocks.ContainsKey(pred) || dominators.Value.Dominates(block.Id, pred)))
        {
            return null;
        }

        var hasCallBeforeInBlock = false;
        for (var i = 0; i < statementIndex; i++)
        {
            if (SemanticExpressionWalk.All(block.Statements[i]).Any(item => item is SemanticExpression.Call or SemanticExpression.NewObject))
            {
                hasCallBeforeInBlock = true;
                break;
            }
        }

        List<SemanticExpression>? matched = null;
        if (!hasCallBeforeInBlock)
        {
            matched = MatchAllPredecessors(incoming, pred =>
                CheckedReceiverBefore(blocks[pred], blocks[pred].Statements.Length, declaring, owner, lookup, blocks, predecessors));
        }

        matched ??= MatchAllPredecessors(incoming, pred =>
            FindTypedValueBefore(blocks[pred], blocks[pred].Statements.Length, declaring, owner, lookup, blocks, predecessors));

        if (matched is null)
        {
            return null;
        }

        if (matched.All(expr => SamePureReceiver(expr, matched[0])))
        {
            return matched[0];
        }

        var receiverType = lookup.IsValueType(declaring) == true
            ? (TypeConstraint)new TypeConstraint.ManagedValue(declaring, evidence)
            : new TypeConstraint.ManagedReference(declaring, evidence);
        var phi = new SemanticExpression.Local(phiState.NextLocal++, null, receiverType, evidence);
        for (var i = 0; i < incoming.Count; i++)
        {
            var predId = incoming[i];
            if (!phiState.Insertions.TryGetValue(predId, out var list))
            {
                phiState.Insertions[predId] = list = [];
            }

            list.Add(new SemanticStatement.Assign(phi, matched[i], evidence));
        }

        return phi;

        static List<SemanticExpression>? MatchAllPredecessors(List<int> preds, Func<int, SemanticExpression?> resolve)
        {
            var values = new List<SemanticExpression>(preds.Count);
            foreach (var pred in preds)
            {
                if (resolve(pred) is not { } found || !IsPureReceiver(found))
                {
                    return null;
                }

                values.Add(found);
            }

            return values;
        }

        static bool IsPureReceiver(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } recv } => IsPureReceiver(recv),
            SemanticExpression.Field { IsStatic: true } => true,
            _ => false
        };

        static bool SamePureReceiver(SemanticExpression a, SemanticExpression b) => (a, b) switch
        {
            (SemanticExpression.Local la, SemanticExpression.Local lb) => la.Id == lb.Id,
            (SemanticExpression.Parameter pa, SemanticExpression.Parameter pb) => pa.Index == pb.Index,
            (SemanticExpression.Field fa, SemanticExpression.Field fb)
                when FieldKey.TokenCompatibleEquals(fa.Key, fb.Key) && fa.IsStatic == fb.IsStatic =>
                fa.Receiver is null && fb.Receiver is null
                || fa.Receiver is not null && fb.Receiver is not null && SamePureReceiver(fa.Receiver, fb.Receiver),
            _ => false
        };
    }

    private static bool IsNullOrZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var zero) && zero == 0;

    /// <summary>
    /// 被调方不读 this 时，il2cpp 为接收者做的 castclass 还在（转型失败要抛异常），结果却没人用了——它唯一的用处就是这一格接收者，
    /// 被 LTO 的死实参消除删了（PedSync 的 <c>((PedSync)obj).UserCode_…(…)</c>）。C# 里 castclass 的结果不会凭空没人用，
    /// 所以：只赋值一次、没人读、转到能当 <paramref name="declaring"/> 用的类型的那次向下转型，赋值支配这次调用，就是接收者；
    /// 几个都支配时取离调用最近的（支配调用块的块排成一条链，总能比出远近）。转型和调用之间夹着别的调用不算反证：
    /// il2cpp 按 IL 顺序先求接收者再求实参，实参里的调用本来就在两者之间。
    /// </summary>
    private static SemanticExpression? UnusedDowncastBefore(
        SemanticBlock block,
        int statementIndex,
        TypeKey declaring,
        TypeKey owner,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        Lazy<SemanticDominators> dominators,
        IReadOnlyDictionary<int, int> reads,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single)
    {
        SemanticExpression.Local? found = null;
        var foundBlock = -1;
        foreach (var candidate in blocks.Values)
        {
            if (!dominators.Value.Dominates(candidate.Id, block.Id)
                || found is not null && candidate.Id != foundBlock && dominators.Value.Dominates(candidate.Id, foundBlock))
            {
                continue;
            }

            var limit = candidate.Id == block.Id ? statementIndex : candidate.Statements.Length;
            for (var index = limit - 1; index >= 0; index--)
            {
                if (candidate.Statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.ManagedReference { Type: { } castTo } } cast,
                        Value: SemanticExpression.Unary
                        {
                            Operator: "cast",
                            Operand.Type: TypeConstraint.ManagedReference { Type: { } castFrom }
                        }
                    }
                    && single.ContainsKey(cast.Id)
                    && reads.GetValueOrDefault(cast.Id) == 0
                    && !TypeKey.SameDefinition(castFrom, castTo)
                    && (TypeKey.SameDefinition(castTo, declaring) || lookup.IsAssignableTo(castTo, declaring, owner) == true)
                    && lookup.IsAssignableTo(castFrom, castTo, owner) == false
                    && lookup.IsAssignableTo(castTo, castFrom, owner) == true)
                {
                    found = cast;
                    foundBlock = candidate.Id;
                    break;
                }
            }
        }

        return found;
    }

    /// <summary>每个局部被读的次数（赋值目标本身不算读）。</summary>
    private static Dictionary<int, int> LocalReads(SemanticMethod method)
    {
        var reads = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var walked = statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                ? SemanticExpressionWalk.All(value)
                : SemanticExpressionWalk.All(statement);
            foreach (var local in walked.OfType<SemanticExpression.Local>())
            {
                reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
            }
        }

        return reads;
    }

    /// <summary>只有一处整值定义的局部：定义所在块、语句位置与赋的值。</summary>
    /// <summary>
    /// 几路汇合、每一路都是窄整数的局部（上一次调用留在 x0 里的 bool，两条路各留一个：LoginWindow.Refresh 的 <c>flag.RequestLogin()</c>）：它当不了对象。
    /// </summary>
    private static HashSet<int> NarrowOnlyLocals(SemanticMethod method)
    {
        var values = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToDictionary(group => group.Key, group => group.Select(assign => assign.Value).ToArray());
        var narrow = values.Keys.ToHashSet();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (id, assigned) in values)
            {
                if (narrow.Contains(id)
                    && !assigned.All(value =>
                        IsNarrow(value.Type)
                        || value is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL }
                        || value is SemanticExpression.Local { Id: var copied } && (narrow.Contains(copied) || !values.ContainsKey(copied))))
                {
                    narrow.Remove(id);
                    changed = true;
                }
            }
        }

        return narrow;
    }

    private static Dictionary<int, (int Block, int Index, SemanticExpression Value)> SingleDefinitions(SemanticMethod method)
    {
        var found = new Dictionary<int, (int Block, int Index, SemanticExpression Value)>();
        var repeated = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && !found.TryAdd(target.Id, (block.Id, index, assign.Value)))
                {
                    repeated.Add(target.Id);
                }
            }
        }

        foreach (var id in repeated)
        {
            found.Remove(id);
        }

        return found;
    }

    /// <summary>
    /// <paramref name="stale"/> 是上一次调用留在 x0 里的返回值时，这次调用真正的接收者（见类型注释）。
    /// 要求：它只有一处定义、定义是一次调用；从定义到这次调用的每条路上没有别的调用、没人读它；
    /// 紧挨着调用（沿唯一前驱往回）的运行时空检查查的是另一颗能当声明类型用的值时就是那颗值；
    /// 这一段里一次运行时空检查都没有、被调方法在当前类型或它的基类上时是 this。其余情况认不出，返回 null。
    /// </summary>
    private static SemanticExpression? StaleReceiver(
        SemanticExpression.Local stale,
        TypeKey declaring,
        TypeKey owner,
        SemanticExpression.Parameter? self,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> definitions,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        if (!definitions.TryGetValue(stale.Id, out var definition) || !IsCallResult(definition.Value))
        {
            return null;
        }

        // 从调用往回扫到那次定义：每条路都得在有限步内回到定义，扫过的语句里没有别的调用、不读它。
        var checks = 0;
        var visited = new HashSet<int>();
        var pending = new Stack<(int Block, int Upto)>();
        pending.Push((block.Id, statementIndex));
        while (pending.TryPop(out var item))
        {
            var current = blocks[item.Block];
            var start = current.Id == definition.Block && item.Upto > definition.Index ? definition.Index + 1 : 0;
            for (var index = item.Upto - 1; index >= start; index--)
            {
                var statement = current.Statements[index];
                if (SemanticExpressionWalk.All(statement).Any(node =>
                        node is SemanticExpression.Call or SemanticExpression.NewObject
                        || node is SemanticExpression.Local { Id: var id } && id == stale.Id))
                {
                    return null;
                }

                if (IsRuntimeNullCheck(statement, blocks) is not null)
                {
                    checks++;
                }
            }

            if (start > 0)
            {
                continue;
            }

            if (!predecessors.TryGetValue(current.Id, out var incoming) || incoming.Count == 0)
            {
                return null;
            }

            foreach (var previous in incoming)
            {
                if (previous == block.Id || !blocks.ContainsKey(previous))
                {
                    return null;
                }

                if (visited.Add(previous))
                {
                    if (visited.Count > StaleRegionBlocks)
                    {
                        return null;
                    }

                    pending.Push((previous, blocks[previous].Statements.Length));
                }
            }
        }

        if (checks == 0)
        {
            return self is not null
                && (TypeKey.SameDefinition(owner, declaring) || lookup.IsAssignableTo(owner, declaring, owner) == true)
                ? self
                : null;
        }

        // 查的就是它自己的那次检查也是一次读，上面已经放弃了。
        return NearestCheckBefore(block, statementIndex, blocks, predecessors) is { } tested
            && StaticType(tested) is { } type
            && (TypeKey.SameDefinition(type, declaring) || lookup.IsAssignableTo(type, declaring, owner) == true)
            ? tested
            : null;
    }

    /// <summary>
    /// 方法里有没有一处运行时空检查查的是 this 以外、可能就是 <paramref name="declaring"/> 实例的值：类型还没定、能当声明类型用、
    /// 或静态类型是声明类型的基类（运行时对象完全可能是声明类型）。源码的接收者若是那颗值，il2cpp 的 <c>NullCheck</c> 查的就是它
    /// （LLVM 可能把它提到循环外、并进更早的同值检查），接收者的 φ 网里没有它，也不能换成 this。数组、无关的类不算。
    /// </summary>
    private static bool ChecksAnotherReceiver(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        TypeKey declaring,
        TypeKey owner,
        IInstanceFieldLookup lookup) =>
        blocks.Values.Any(block =>
            !block.Statements.IsEmpty
            && IsRuntimeNullCheck(block.Statements[^1], blocks) is { } tested
            && tested is not SemanticExpression.Parameter { Index: -1 }
            && (StaticType(tested) is not { } type
                || TypeKey.SameDefinition(type, declaring)
                || lookup.IsAssignableTo(type, declaring, owner) == true
                || lookup.IsAssignableTo(declaring, type, owner) == true));

    /// <summary>各局部的全部定义值与取过地址的局部：给 <see cref="OnlyThisOrJunk"/> 顺着局部拷贝追接收者的 φ 网。</summary>
    private sealed class CopyWebs(Dictionary<int, List<SemanticExpression>> assigned, HashSet<int> escaped)
    {
        /// <summary>φ 网里最多追这么多个局部。</summary>
        private const int WebLocals = 16;

        public static CopyWebs Of(SemanticMethod method)
        {
            var assigned = new Dictionary<int, List<SemanticExpression>>();
            var escaped = new HashSet<int>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (!assigned.TryGetValue(target.Id, out var values))
                    {
                        values = [];
                        assigned[target.Id] = values;
                    }

                    values.Add(assign.Value);
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: SemanticExpression.Local taken })
                    {
                        escaped.Add(taken.Id);
                    }
                }
            }

            return new CopyWebs(assigned, escaped);
        }

        /// <summary>
        /// 接收者顺着局部拷贝往回追到的源值只有 this 与不可能是对象的值：窄于 64 位的整数 / 枚举（AArch64 的对象指针是 64 位）、
        /// 从来没有定义的局部（被调方法不读 this 时 LTO 不再设 x0，回边上拷进来的是上一次调用破坏掉的 x0）。
        /// CardsObject.ResetCards 的 <c>x0 = this; loop { OpenCard(x0, card); x0 = x0'; }</c>（x0' 无定义），
        /// AdsSystem.ShowBanner 里与 <c>op_Implicit</c> 的 int 结果合流的 x0。取过地址的局部不追。
        /// </summary>
        public bool OnlyThisOrJunk(SemanticExpression.Local receiver, IReadOnlySet<int> undefined)
        {
            var pending = new Stack<int>([receiver.Id]);
            var visited = new HashSet<int>();
            while (pending.TryPop(out var id))
            {
                if (!visited.Add(id))
                {
                    continue;
                }

                if (visited.Count > WebLocals || escaped.Contains(id) || !assigned.TryGetValue(id, out var values))
                {
                    return false;
                }

                foreach (var value in values)
                {
                    if (value is SemanticExpression.Parameter { Index: -1 }
                        || IsNarrow(value.Type)
                        || value is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL }
                        || value is SemanticExpression.Local { Id: var never } && undefined.Contains(never))
                    {
                        continue;
                    }

                    if (value is not SemanticExpression.Local copied)
                    {
                        return false;
                    }

                    pending.Push(copied.Id);
                }
            }

            return true;
        }
    }

    private static bool IsCallResult(SemanticExpression value) =>
        value is SemanticExpression.Call
        || value is SemanticExpression.RuntimeIntrinsic intrinsic && intrinsic.Name.StartsWith("call.", StringComparison.Ordinal);

    /// <summary>沿同块、再沿唯一前驱往回找到的第一处运行时空检查查的值。</summary>
    private static SemanticExpression? NearestCheckBefore(
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var current = block;
        var upto = statementIndex;
        for (var hop = 0; hop <= PredecessorHops; hop++)
        {
            for (var index = upto - 1; index >= 0; index--)
            {
                if (IsRuntimeNullCheck(current.Statements[index], blocks) is { } tested)
                {
                    return tested;
                }
            }

            if (!predecessors.TryGetValue(current.Id, out var incoming)
                || incoming.Count != 1
                || !blocks.TryGetValue(incoming[0], out var previous))
            {
                return null;
            }

            current = previous;
            upto = current.Statements.Length;
        }

        return null;
    }

    /// <summary>失败边走运行时空引用抛出的 <c>if (X == null)</c> / <c>if (X != null)</c>：返回 X。</summary>
    private static SemanticExpression? IsRuntimeNullCheck(SemanticStatement statement, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        statement is SemanticStatement.ConditionalBranch { Condition: SemanticExpression.Binary { Operator: "==" or "!=" } test } check
        && SemanticConstants.TryInt64(test.Right, out var zero)
        && zero == 0
        && ImplicitCheckFolding.FailsWithNullReference(test.Operator == "==" ? check.TrueBlock : check.FalseBlock, blocks)
            ? test.Left
            : null;

    private static bool IsSystemObject(TypeKey type) =>
        type.Namespace is "System" && type.Name is "Object";

    private static TypeKey? StaticType(SemanticExpression expression) =>
        expression.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } type } => type,
            TypeConstraint.ManagedValue { Type: { } type } => type,
            _ => null
        };

    /// <summary>
    /// 连续 <c>this.A(); this.B()</c>：第一次调用破坏 x0，下一次实例调用仍用死寄存器。
    /// 2020–6000 的 clang 都是这个形状。接收者是 caller-saved 残渣（或指向它的局部），
    /// 且被调方法就声明在当前类型上（不是 <c>Object</c> / 公共基类那种谁都能当的声明）
    /// 才换回 <c>this</c>——否则会把别人的 <c>ToString()</c> 收成 <c>this.ToString()</c>。
    /// 整个方法里从没定义过、也没有托管静态类型的局部同样是死的：上一次是 void 调用时降层不给 x0 留定义，
    /// 被调方法又不读 this，调用点就不再设 x0。带着类型的未定义局部是某一趟弄丢了定义的真值，不在此列。
    /// </summary>
    private static bool IsDeadCallerSavedReceiver(
        SemanticExpression receiver,
        IReadOnlySet<int> undefined,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        if (receiver is SemanticExpression.Unknown unknown && IsCallerSavedClobber(unknown)
            || receiver is SemanticExpression.Local never && undefined.Contains(never.Id) && StaticType(never) is null
            // 唯一的定义就是那次破坏：离调用隔着汇合点也一样，到得了这里的只有它。定型不算数——接收者定型就是从这次调用来的。
            || receiver is SemanticExpression.Local once
                && single.TryGetValue(once.Id, out var only)
                && only.Value is SemanticExpression.Unknown clobber
                && IsCallerSavedClobber(clobber))
        {
            return true;
        }

        if (receiver is not SemanticExpression.Local local)
        {
            return false;
        }

        var current = block;
        var upto = statementIndex;
        for (var hop = 0; hop <= PredecessorHops; hop++)
        {
            for (var index = upto - 1; index >= 0; index--)
            {
                if (current.Statements[index] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                    || target.Id != local.Id)
                {
                    continue;
                }

                return assign.Value is SemanticExpression.Unknown dead
                    && IsCallerSavedClobber(dead);
            }

            if (!predecessors.TryGetValue(current.Id, out var incoming)
                || incoming.Count != 1
                || !blocks.TryGetValue(incoming[0], out var previous))
            {
                return false;
            }

            current = previous;
            upto = current.Statements.Length;
        }

        return false;
    }

    /// <summary>
    /// 接收者定成了窄于 64 位的整数 / 枚举（上一次调用返回的 bool / int 留在 x0 里：ConsentWrapperAndroid 的
    /// <c>flag2 = ValidateSpCampaigns(ref …); if (flag2) { … flag2.ConstructMessageLanguage(language) … }</c>）：AArch64 的对象指针是 64 位，
    /// 这颗值不可能是接收者，测没测过它都一样。局部自己还没定型时看它唯一的那次定义（虚调用 <c>CanAccessFiles()</c> 解析出来返回 bool，
    /// 寄存器局部要到结构化才跟着定成 bool）。基元自己的方法（<c>int.ToString()</c>）与装箱后调 Object / ValueType / Enum 的方法除外：
    /// 接收者本来就是那个整数，而 this 也当得了 Object（枚举、基元上的方法换不出接收者，不必另查）。
    /// </summary>
    private static bool IsNarrowIntegerReceiver(
        SemanticExpression receiver,
        TypeKey declaring,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single,
        IReadOnlySet<int> narrowOnly) =>
        (IsNarrow(receiver.Type)
            || receiver is SemanticExpression.Local { Id: var merged } && narrowOnly.Contains(merged)
            || receiver is SemanticExpression.Local local && single.TryGetValue(local.Id, out var definition)
                // 上一次调用的返回值留在 x0 里：声明返回 long / double 的调用给的不会是对象（`time = TimeUtil.Now; time.Load(…)`）。
                && (IsNarrow(definition.Value.Type) || definition.Value is SemanticExpression.Call { Type: TypeConstraint.Integer { Signedness: Signedness.Signed } or TypeConstraint.Float }))
        && !(declaring is { Namespace: "System", GenericArguments.IsDefaultOrEmpty: true }
            && declaring.Name is "Object" or "ValueType" or "Enum" or "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16"
                or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr" or "Single" or "Double" or "Decimal");

    /// <summary>
    /// 接收者是一枚类 / 方法元数据指针（<c>metadata.type:…</c>：取静态字段时装进 x0 的 Il2CppClass*），不可能是托管实例：
    /// 被调方法不读 this 时 LTO 不再设 x0，留下的是上一次取元数据的值（EnergyDrinkHandler 的 <c>energyHandler.GetBaseEnergyValue()</c>
    /// 前面刚取过 <c>InitializableSingleton&lt;PlayerManager&gt;.Instance</c>）。声明在 System 里的方法不收（RuntimeTypeHandle 一类）。
    /// </summary>
    /// <summary>
    /// 接收者是对象内部的地址（写屏障留在 x0 里的 <c>&amp;this._root</c>，类型沿用了基址的类）：引用类型的 this 只能是对象本身，
    /// 被调方不读 this，这只是寄存器里剩下的东西。值类型方法的 this 才可能是内部地址。
    /// </summary>
    private static bool IsInteriorPointerReceiver(
        SemanticExpression receiver,
        TypeKey declaring,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single,
        IInstanceFieldLookup lookup,
        TypeKey owner)
    {
        var value = receiver is SemanticExpression.Local { Id: var id } && single.TryGetValue(id, out var defined) ? defined.Value : receiver;
        // 类的实例方法的 this 不可能是帧地址：并进来的 FinallyHelper 析构里 x0 从进门就没动过，被调方法不读它（`(sp + 24).ReleaseMeshEntries(…)`）。
        if (lookup.IsValueType(declaring) == false
            && JointSolver.UnifiedMemoryFacts.FrameOffset(value, single.ToDictionary(pair => pair.Key, pair => pair.Value.Value), 0) is not null)
        {
            return true;
        }

        var (left, right) = value switch
        {
            SemanticExpression.Binary { Operator: "+", Left: var first, Right: var second } => (first, second),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] } => (first, second),
            _ => (null, null)
        };
        return left is not null
            && lookup.IsValueType(declaring) == false
            && (left.Type is TypeConstraint.ManagedReference && SemanticConstants.TryInt64(right!, out var after) && after != 0
                || right!.Type is TypeConstraint.ManagedReference && SemanticConstants.TryInt64(left, out var before) && before != 0);
    }

    /// <summary>
    /// 上一次调用不经 x0 交值，x0 里是它留下的垃圾（AAPCS64：x0 是调用者保存的寄存器；浮点 / 同构浮点聚合的返回值在 v0 起，void 不交值）：
    /// <c>__cxa_end_catch</c>（catch 之后的 finally 体直接调不读 this 的方法），或返回 float 的托管调用
    /// （sa PedSync.InvokeUserCode_TargetDamagedEvent：`reader.ReadBlittable&lt;float&gt;()` 之后尾调用 UserCode_…，x0 没重新赋值）。
    /// </summary>
    private static bool IsDirectVoidCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
        };

    private static bool IsVoidRuntimeResult(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single) =>
        receiver is SemanticExpression.Local { Id: var id }
        && single.TryGetValue(id, out var defined)
        && (defined.Value is SemanticExpression.RuntimeIntrinsic { Name: "call.__cxa_end_catch" }
            || defined.Value is SemanticExpression.Call { Type: TypeConstraint.Float or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } } });

    /// <summary>
    /// x0 里是类指针 K：为了读 K 的静态字段（<c>K.Instance</c>）才装进去，读出来的值只判了空，判空也折掉了（被调方不读 this，<c>UIManager.Instance.Prepare(true)</c> 只剩 <c>bl Prepare</c>）。
    /// K 开头的静态字段能当声明类型用，接收者就是它。
    /// </summary>
    private static SemanticExpression? StaticOfClassPointer(
        SemanticExpression receiver,
        TypeKey declaring,
        TypeKey owner,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single,
        IInstanceFieldLookup lookup,
        Evidence.EvidenceSet evidence)
    {
        var value = receiver is SemanticExpression.Local local && single.TryGetValue(local.Id, out var definition) ? definition.Value : receiver;
        if (!IsMetadataPointer(value)
            || (value.Type is TypeConstraint.ManagedReference { Type: { } typed } ? typed : (receiver.Type as TypeConstraint.ManagedReference)?.Type) is not { } klass
            || lookup is not IStaticFieldLookup statics
            || statics.FindStaticField(klass, 0) is not { Type: TypeConstraint.ManagedReference { Type: { } declared } } field)
        {
            return null;
        }

        // 泛型单例的字段声明成 T：实参在类指针的类型上。
        var generic = klass.Arguments is [_] && SharedGenericUseFolding.IsTypeParameter(declared);
        var type = generic ? klass.Arguments[0] : declared;
        return TypeKey.SameDefinition(type, declaring) || lookup.IsAssignableTo(type, declaring, owner) == true
            ? new SemanticExpression.Field(generic ? field.Key with { DeclaringType = type } : field.Key, null, true, new TypeConstraint.ManagedReference(type, evidence), evidence)
            : null;
    }

    private static bool IsMetadataPointerReceiver(
        SemanticExpression receiver,
        TypeKey declaring,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single,
        IInstanceFieldLookup? lookup) =>
        IsMetadataPointer(ThroughCopies(receiver, single), single, lookup)
        && declaring.Namespace != "System";

    /// <summary>沿只赋值一次的局部往回走到真正的值：x0 里类初始化检查读出的 TypeInfo 常隔着一两次拷贝（走过懒初始化的那条路汇回来时）。</summary>
    private static SemanticExpression ThroughCopies(
        SemanticExpression value,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single)
    {
        for (var depth = 0; depth < 8 && value is SemanticExpression.Local local && single.TryGetValue(local.Id, out var definition); depth++)
        {
            value = definition.Value;
        }

        return value;
    }

    /// <summary>标量形参上传的是 metadata 指针（可能套着整数转换、先存进局部）的那几格换成 default；一格都没有时为 null。</summary>
    private static ImmutableArray<SemanticExpression>? DeadScalarArguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameterTypes,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)> single)
    {
        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            var value = arguments[index];
            while (value is SemanticExpression.Unary { Operator: "int_convert" or "uint_convert" or "truncate" or "cast" } conversion)
            {
                value = conversion.Operand;
            }

            if (value is SemanticExpression.Local local && single.TryGetValue(local.Id, out var definition))
            {
                value = definition.Value;
            }

            if (!IsMetadataPointer(value) || DefaultScalar(parameterTypes[index], arguments[index].Evidence) is not { } zero)
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[index] = zero;
        }

        return builder?.ToImmutable();
    }

    /// <summary>64 位整数不在内：句柄（IntPtr、按整数定型的 RuntimeTypeHandle）传 metadata 指针是正当的。</summary>
    private static SemanticExpression? DefaultScalar(TypeConstraint type, Evidence.EvidenceSet evidence) =>
        type switch
        {
            TypeConstraint.Integer { Width: 1 } => new SemanticExpression.Constant(false, type, evidence),
            TypeConstraint.Integer { Width: 8 or 16 or 32 } => new SemanticExpression.Constant(0, type, evidence),
            TypeConstraint.Float { Width: 32 } => new SemanticExpression.Constant(0f, type, evidence),
            TypeConstraint.Float { Width: 64 } => new SemanticExpression.Constant(0d, type, evidence),
            TypeConstraint.Enum => new SemanticExpression.Constant(0, type, evidence),
            _ => null
        };

    private static bool IsMetadataPointer(
        SemanticExpression value,
        IReadOnlyDictionary<int, (int Block, int Index, SemanticExpression Value)>? single = null,
        IInstanceFieldLookup? lookup = null)
    {
        if (value is SemanticExpression.RuntimeIntrinsic { Name: var name })
        {
            if (name.StartsWith("metadata.type:", StringComparison.Ordinal)
                || name.StartsWith("metadata.method:", StringComparison.Ordinal)
                || name is "runtime.methodinfo" or "rgctx.methodinfo")
            {
                return true;
            }

            // 共享泛型里调用不读 this 的实例方法前，il2cpp_codegen_runtime_class_init_inline(method->klass)
            // 把 MethodInfo.klass（Il2CppClass* 元数据指针）留在 x0 里，它绝不是托管接收者。
            if (name == "load.unknown"
                && value is SemanticExpression.RuntimeIntrinsic { Arguments: [var root, var offsetExpr] }
                && (lookup as IStaticFieldLookup)?.MethodInfoKlassDisplacement is { } klassOffset
                && SemanticConstants.TryInt64(offsetExpr, out var offset)
                && offset == klassOffset)
            {
                var unwrappedRoot = single is null ? root : ThroughCopies(root, single);
                return unwrappedRoot is SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" or "rgctx.methodinfo" };
            }
        }

        return false;
    }

    private static bool IsNarrow(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: < 64 } or TypeConstraint.Enum { Underlying.Width: < 64 };

    private static bool IsCallerSavedClobber(SemanticExpression.Unknown unknown) =>
        unknown.Reason.StartsWith("调用破坏了 caller-saved", StringComparison.Ordinal);
}
