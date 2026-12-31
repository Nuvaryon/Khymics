using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 逐分量写出的向量运算写回运算符：<c>new Vector3(p.x + f.x * 0.5f, p.y + f.y * 0.5f, p.z + f.z * 0.5f)</c> → <c>p + f * 0.5f</c>。
/// 运算符的方法体就是逐分量的（il2cpp / clang 把它们内联成三路浮点运算，原样拼回构造器就是上面那个样子），源码写的是运算符。
///
/// 收的类型：值类型，实例字段全是同宽的浮点，有一个平凡构造器按布局顺序逐个写这些字段（<see cref="ITrivialConstructorLookup"/>），
/// 并且 metadata 里它自己声明了用到的那个运算符（<c>op_Addition(T, T)</c>、<c>op_Subtraction(T, T)</c>、<c>op_Multiply(T, float)</c> /
/// <c>op_Multiply(float, T)</c>、<c>op_Division(T, float)</c>、<c>op_UnaryNegation(T)</c>，见 <see cref="IOperatorDeclarationLookup"/>）。
/// 这类「浮点分量 + 平凡构造器 + 运算符」的类型（Unity 的 Vector2/3/4、Color，Unity.Mathematics 的 float2/3/4）运算符都是逐分量的。
///
/// 每个分量必须是同一个模板：叶子是同一颗值的对应字段（<c>v.x</c> / <c>v.y</c> / <c>v.z</c>），或三处完全相同的标量；
/// 被并成一次的值与标量都不能有副作用（原来求值 n 次，收完只求值一次）。取负只认一元 <c>-</c>（<c>0f - x</c> 在 ±0 上与它不同）。
/// <para>
/// 构造之前先把分量局部拼回向量（<see cref="Regrouping"/>）：LLVM 的 SROA 把源码里的向量局部拆成每个分量一个标量，
/// 那些标量各自成了局部，构造里读的是它们而不是同一颗值的字段。
/// </para>
/// </summary>
public sealed partial class StructuredComponentwiseVectorPass : IStructuredResugaringPass
{
    /// <summary>一趟最多拼回的分量组数：每拼一组重新普查一次方法体，防的是病态大方法里反复普查的开销。</summary>
    private const int MaxRegroups = 64;

    /// <summary>收成属性要本游戏 metadata 里有那个取值器（裁剪过的游戏里没有的源码没调过）；查不了 metadata 时照旧。</summary>
    private static bool DeclaresGetter(IMethodDeclarationLookup? methods, TypeKey owner, string getter) =>
        methods is null || methods.DeclaresMethod(owner, getter, false, []);

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteCore(body, context);
    }

    private static readonly string[] ImplicitVectorComponents = ["x", "y", "z", "w"];

    private StructuredStatement.Block RewriteCore(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        var methodDeclarations = context.FieldLookup as IMethodDeclarationLookup;
        body = StructuredExpressionMap.Map(body, expression => ConvertVectorImplicit(expression, methodDeclarations));
        if (context.FieldLookup is not { } fields
            || fields is not ITrivialConstructorLookup constructors
            || fields is not IOperatorDeclarationLookup operators)
        {
            return body;
        }

        var declaring = context.Semantic.Method.DeclaringType;
        var functions = new Functions(context.Functions, context.Semantic.Method);
        var numbering = new StructuredLocalNumbering(body);
        for (var round = 0; round < MaxRegroups; round++)
        {
            var census = Count(body);
            var lifterOfRound = new Lifter(fields, constructors, operators, declaring, Aliases(census), Constructed(census), functions);
            if (ForwardShuffledLanes(body, census, lifterOfRound) is { } forwarded)
            {
                body = forwarded;
                continue;
            }

            if (new SplitVectorTemporary(lifterOfRound, body, census).Rewrite() is { } rejoined)
            {
                body = rejoined;
                continue;
            }

            var grouping = new Regrouping(lifterOfRound, body, census, numbering);
            if (grouping.MergeLaneScalars(body) is { } withoutScalar)
            {
                body = withoutScalar;
                continue;
            }

            if (grouping.RewriteFirst(body) is { } regrouped)
            {
                body = regrouped;
                continue;
            }

            if (new WebRegrouping(lifterOfRound, body, census, numbering).Rewrite() is not { } webbed)
            {
                break;
            }

            body = webbed;
        }

        var finalCensus = Count(body);
        var lifter = new Lifter(fields, constructors, operators, declaring, Aliases(finalCensus), Constructed(finalCensus), functions);
        var changed = false;
        var result = StructuredExpressionMap.Map(body, expression =>
        {
            if ((lifter.TryLift(expression) ?? lifter.TryScalar(expression)) is not { } lifted)
            {
                return expression;
            }

            changed = true;
            return lifted;
        });
        var foldedMath = ComponentMath.Fold(changed ? result : body, context.Semantic, Aliases(Count(changed ? result : body)), methodDeclarations);
        return StructuredExpressionMap.Map(foldedMath, expression => ConvertVectorImplicit(expression, methodDeclarations));
    }

    private static SemanticExpression ConvertVectorImplicit(SemanticExpression expression, IMethodDeclarationLookup? methods)
    {
        if (expression is not SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue target } created
            || !created.Members.IsDefaultOrEmpty
            || UnityVectorWidth(created.ObjectType) is not { } width
            || created.Arguments.Length != width
            || created.Arguments[0] is not SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue { Type: var sourceType } } source }
            || UnityVectorWidth(sourceType) is not { } sourceWidth
            || !StructuredRemainderPass.ReadsOnly(source))
        {
            return expression;
        }

        for (var index = 0; index < width; index++)
        {
            var matches = index < sourceWidth
                ? created.Arguments[index] is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } component
                    && component.Key.Name == ImplicitVectorComponents[index]
                    && TypeKey.SameDefinition(component.Key.DeclaringType, sourceType)
                    && StructuralEquality.Equal(receiver, source)
                : IsPositiveFloatZero(created.Arguments[index]);
            if (!matches)
            {
                return expression;
            }
        }

        if (width == sourceWidth)
        {
            return source;
        }

        var owner = width == 4 || sourceWidth == 4
            ? width == 4 ? created.ObjectType : sourceType
            : width == 2 ? created.ObjectType : sourceType;
        if (methods is not null && !methods.DeclaresMethod(owner, "op_Implicit", isStatic: true, [source.Type]))
        {
            return expression;
        }

        return new SemanticExpression.Call(
            new MethodKey(owner, "op_Implicit"),
            "op_Implicit",
            null,
            [source],
            CallDispatch.Direct,
            target,
            created.Evidence,
            [source.Type]);
    }

    private static int? UnityVectorWidth(TypeKey type) =>
        type.Namespace == "UnityEngine"
            ? type.Name switch
            {
                "Vector2" => 2,
                "Vector3" => 3,
                "Vector4" => 4,
                _ => null
            }
            : null;

    private static bool IsPositiveFloatZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Type: TypeConstraint.Float, Value: var value }
        && value switch
        {
            float single => BitConverter.SingleToInt32Bits(single) == 0,
            double wide => BitConverter.DoubleToInt64Bits(wide) == 0,
            not null => SemanticConstants.TryInt64(value, out var bits) && bits == 0,
            _ => false
        };

    /// <summary>
    /// 方法体里各局部被写的次数、只写一次时写的值，以及写过的形参。写包括整颗赋值；值类型局部 / 形参里的字段写（逐层，<c>p.z = 5</c> 改的就是 p）、
    /// for / foreach / using / catch 的定义、按地址交给调用（ref / out 实参，值类型接收者上可能改 this 的实例调用）都按两次算。
    /// </summary>
    internal sealed record Census(Dictionary<int, int> Writes, Dictionary<int, SemanticExpression> Values, HashSet<int> Parameters)
    {
        /// <summary>按语句先后，局部有读排在定义之前的（循环上一圈的值）。</summary>
        public HashSet<int> ReadBeforeDefinition { get; init; } = [];

        /// <summary>只赋值一次的局部定义的那一句，它读到的局部里哪些的写全都排在这句之前（汇合之后不再变的 <c>curPos2</c>）。</summary>
        public Dictionary<int, HashSet<int>> SettledAtDefinition { get; init; } = [];

        /// <summary>方法体内是否存在可能改写堆字段的调用、存储或间接写。</summary>
        public bool HasHeapMutation { get; init; }

        /// <summary>方法体内被直接赋值写过的字段名集合。</summary>
        public HashSet<string> WrittenFieldNames { get; init; } = new(StringComparer.Ordinal);

        public bool ReadsFollowDefinition(int id) => !ReadBeforeDefinition.Contains(id);
    }

    internal static Census Count(StructuredStatement.Block body)
    {
        var writes = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        var parameters = new HashSet<int>();
        var hasHeapMutation = false;
        var writtenFieldNames = new HashSet<string>(StringComparer.Ordinal);
        void Write(SemanticExpression target, SemanticExpression? value, int times = 1)
        {
            switch (target)
            {
                case SemanticExpression.Local local:
                    writes[local.Id] = writes.GetValueOrDefault(local.Id) + times;
                    if (value is not null)
                    {
                        values[local.Id] = value;
                    }

                    break;
                case SemanticExpression.Parameter parameter:
                    parameters.Add(parameter.Index);
                    break;
                case SemanticExpression.Field field:
                    writtenFieldNames.Add(field.Key.Name);
                    if (StructuredLocalWrites.AnyLocalRoot(target) is { } root)
                    {
                        Write(root, null, times: 2);
                        if (StructuredLocalWrites.StackRoot(target) is null)
                        {
                            hasHeapMutation = true;
                        }
                    }
                    else
                    {
                        hasHeapMutation = true;
                    }

                    break;
                case SemanticExpression.ArrayElement or SemanticExpression.Dereference:
                    hasHeapMutation = true;
                    break;
            }
        }

        // 值类型局部上调实例方法按引用拿 this，可能改它（`v.Normalize()`、`e.MoveNext()`）。读成员的取值不算；Unity 数学值类型上有返回值的
        // 实例方法（`m.MultiplyVector(v)`、`q.ToEulerAngles()`）按 API 契约只算不改——会改接收者的（Normalize、Set、Scale）都没有返回值。
        void ReceiversExpr(SemanticExpression root)
        {
            foreach (var node in SemanticExpressionWalk.All(root))
            {
                if (node is SemanticExpression.Call call)
                {
                    if (call.Receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } mutated
                        && call.InlinedAccessor == InlinedAccessorKind.None
                        && call.Method is { } method
                        && !method.Name.StartsWith("get_", StringComparison.Ordinal)
                        && !method.Name.StartsWith("op_", StringComparison.Ordinal)
                        && !(node.Type is not (TypeConstraint.Unknown or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } })
                            && method.DeclaringType is { Namespace: "UnityEngine", Name: "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Color" or "Matrix4x4" }))
                    {
                        Write(mutated, null, times: 2);
                    }

                    if (!KnownPureCalls.IsPure(call)
                        && !KnownPureCalls.IsReadOnly(call)
                        && call.InlinedAccessor != InlinedAccessorKind.Getter)
                    {
                        hasHeapMutation = true;
                    }

                    if (call.StructureReturn is { } sret)
                    {
                        Write(sret, null, times: 2);
                    }
                }
                else if (node is SemanticExpression.NewObject created)
                {
                    if (!KnownPureCalls.IsPure(created))
                    {
                        hasHeapMutation = true;
                    }
                }
                else if (node is SemanticExpression.Unary
                {
                    Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                        or "&" or "ref" or "out" or "byref" or "address_of" or "addressof",
                    Operand: var operand
                } unary)
                {
                    Write(operand, null, times: 2);
                    if (unary.Operator is "&" or "ref" or "out" or "byref" or "address_of" or "addressof")
                    {
                        hasHeapMutation = true;
                    }
                }
                else if (node is SemanticExpression.AddressOf addr)
                {
                    Write(addr.Target, null, times: 2);
                    hasHeapMutation = true;
                }
                else if (node is SemanticExpression.Await)
                {
                    hasHeapMutation = true;
                }
                else if (node is SemanticExpression.RuntimeIntrinsic intrinsic
                    && (intrinsic.Name.StartsWith("store.", StringComparison.Ordinal)
                        || intrinsic.Name.StartsWith("atomic.", StringComparison.Ordinal)
                        || intrinsic.Name == "address_of"))
                {
                    hasHeapMutation = true;
                    foreach (var arg in intrinsic.Arguments)
                    {
                        if (StructuredLocalWrites.AnyLocalRoot(arg) is { } localRoot)
                        {
                            Write(localRoot, null, times: 2);
                        }
                    }
                }
            }
        }

        void Receivers(SemanticStatement statement)
        {
            if (statement is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence)
            {
                hasHeapMutation = true;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                ReceiversExpr(root);
            }
        }

        void Visit(StructuredStatement statement)
        {
            if (statement is StructuredStatement.Semantic { Statement: var semanticStatement })
            {
                Receivers(semanticStatement);
            }

            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }:
                    Write(assign.Target, assign.Value);
                    break;
                case StructuredStatement.Block block:
                    block.Statements.ToList().ForEach(Visit);
                    break;
                case StructuredStatement.If conditional:
                    ReceiversExpr(conditional.Condition);
                    Visit(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Visit(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    ReceiversExpr(loop.Condition);
                    Visit(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Visit(loop.Body);
                    ReceiversExpr(loop.Condition);
                    break;
                case StructuredStatement.For loop:
                    Receivers(loop.Initializer);
                    Write(loop.Initializer.Target, loop.Initializer.Value);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            Receivers(extra);
                            if (extra is SemanticStatement.Assign extraAssign)
                            {
                                Write(extraAssign.Target, extraAssign.Value);
                            }
                        }
                    }

                    ReceiversExpr(loop.Condition);
                    Receivers(loop.Iterator);
                    Write(loop.Iterator.Target, null, times: 2);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            Receivers(extra);
                            if (extra is SemanticStatement.Assign extraAssign)
                            {
                                Write(extraAssign.Target, null, times: 2);
                            }
                        }
                    }

                    Visit(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    ReceiversExpr(loop.Collection);
                    if (loop.Item is { } item)
                    {
                        Write(item, null, times: 2);
                    }

                    Visit(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    ReceiversExpr(scope.Initializer);
                    Write(scope.Resource, scope.Initializer);
                    Visit(scope.Body);
                    break;
                case StructuredStatement.Switch selection:
                    ReceiversExpr(selection.Selector);
                    foreach (var caseItem in selection.Cases)
                    {
                        if (!caseItem.Matches.IsDefaultOrEmpty)
                        {
                            foreach (var match in caseItem.Matches)
                            {
                                ReceiversExpr(match);
                            }
                        }

                        Visit(caseItem.Body);
                    }

                    Visit(selection.Default);
                    break;
                case StructuredStatement.GotoCase gotoCase:
                    if (gotoCase.CaseValue is not null)
                    {
                        ReceiversExpr(gotoCase.CaseValue);
                    }

                    break;
                case StructuredStatement.Try guarded:
                    Visit(guarded.Body);
                    if (guarded.Exception is { } caught)
                    {
                        Write(caught, null, times: 2);
                    }

                    Visit(guarded.Handler);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            if (clause.Filter is not null)
                            {
                                ReceiversExpr(clause.Filter);
                            }

                            if (clause.Exception is { } clauseEx)
                            {
                                Write(clauseEx, null, times: 2);
                            }

                            Visit(clause.Body);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Visit(fin);
                    }

                    break;
            }
        }

        Visit(body);
        var defined = new HashSet<int>();
        var earlyReads = new HashSet<int>();
        var written = new Dictionary<int, int>();
        var settled = new Dictionary<int, HashSet<int>>();
        void Order(StructuredStatement statement)
        {
            if (statement is StructuredStatement.Semantic { Statement: var semantic })
            {
                var assigned = semantic is SemanticStatement.Assign { Target: SemanticExpression.Local target } ? target.Id : (int?)null;
                var readRoots = semantic is SemanticStatement.Assign { Target: SemanticExpression.Local } own
                    ? SemanticExpressionWalk.All(own.Value)
                    : SemanticExpressionWalk.All(semantic);
                var reads = readRoots.OfType<SemanticExpression.Local>().ToArray();
                foreach (var read in reads)
                {
                    if (!defined.Contains(read.Id))
                    {
                        earlyReads.Add(read.Id);
                    }
                }

                if (assigned is { } id)
                {
                    settled[id] = [.. reads.Where(read => written.GetValueOrDefault(read.Id) == writes.GetValueOrDefault(read.Id)).Select(read => read.Id)];
                    written[id] = written.GetValueOrDefault(id) + 1;
                    defined.Add(id);
                }

                return;
            }

            switch (statement)
            {
                case StructuredStatement.Block block:
                    block.Statements.ToList().ForEach(Order);
                    break;
                case StructuredStatement.Label:
                    defined.Clear();
                    break;
                case StructuredStatement.If conditional:
                {
                    foreach (var read in SemanticExpressionWalk.All(conditional.Condition).OfType<SemanticExpression.Local>().Where(read => !defined.Contains(read.Id)))
                    {
                        earlyReads.Add(read.Id);
                    }

                    var before = new HashSet<int>(defined);
                    Order(conditional.Then);
                    var afterThen = new HashSet<int>(defined);
                    defined.Clear();
                    defined.UnionWith(before);
                    if (conditional.Else is { } otherwise)
                    {
                        Order(otherwise);
                        defined.IntersectWith(afterThen);
                    }

                    if (StructuredLabels.ContainsLabel(conditional))
                    {
                        defined.Clear();
                    }

                    break;
                }
                default:
                    // 其余复合语句里的定义不算「排在前面」：里面的读一律算早读，保守；含标签的语句还会从外部跳入，清空 defined。
                    if (StructuredLabels.ContainsLabel(statement))
                    {
                        defined.Clear();
                    }

                    foreach (var read in StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Where(read => !defined.Contains(read.Id)))
                    {
                        earlyReads.Add(read.Id);
                    }

                    break;
            }
        }

        Order(body);
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (node is SemanticExpression.Call call)
            {
                var unresolved = call.Method is null && call.ParameterTypes.IsDefaultOrEmpty;
                for (var slot = 0; slot < call.Arguments.Length; slot++)
                {
                    if ((unresolved && call.Arguments[slot].Type is not (TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.ManagedReference or TypeConstraint.Enum))
                        || (!call.ParameterTypes.IsDefaultOrEmpty
                            && slot < call.ParameterTypes.Length
                            && call.ParameterTypes[slot] is TypeConstraint.ManagedByRef))
                    {
                        Write(call.Arguments[slot], null, times: 2);
                    }
                }

                if (call.Receiver is { } receiver
                    && StructuredLocalWrites.StackRoot(receiver) is { } root
                    && !ByRefFieldAddressFolding.IsReadOnlyInstanceMethod(call))
                {
                    Write(root, null, times: 2);
                }
            }
            else if (node is SemanticExpression.NewObject created && !created.ParameterTypes.IsDefaultOrEmpty)
            {
                for (var slot = 0; slot < created.Arguments.Length && slot < created.ParameterTypes.Length; slot++)
                {
                    if (created.ParameterTypes[slot] is TypeConstraint.ManagedByRef)
                    {
                        Write(created.Arguments[slot], null, times: 2);
                    }
                }
            }
            else if (node is SemanticExpression.Lambda lambda)
            {
                foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                {
                    Write(captured, null, times: 2);
                }
            }
        }

        return new Census(writes, values, parameters)
        {
            ReadBeforeDefinition = earlyReads,
            SettledAtDefinition = settled,
            HasHeapMutation = hasHeapMutation,
            WrittenFieldNames = writtenFieldNames
        };
    }

    /// <summary>
    /// 只赋值一次、值是一次字段读的局部（<c>float z = lerpBombPos.z;</c>）：字段的接收者也只赋值一次（或是从没被写过的形参）时，
    /// 局部在哪儿用都等于那次字段读（BombGen：<c>new Vector3(p.x + (q.x - p.x) * 0.5f, …, z + (q.z - z) * 0.5f)</c>）。
    /// 作为 byref 实参传出去过、字段被写过的局部不算（被调方可能写它）。
    /// 对堆字段（接收者非栈值类型），方法内若存在堆修改或同名字段写，绝不可跨语句当作别名重读。
    /// </summary>
    private static Dictionary<int, SemanticExpression> Aliases(Census census)
    {
        var (writes, values, parameters) = census;
        bool FieldSafe(SemanticExpression.Field field) =>
            StructuredLocalWrites.StackRoot(field) is not null
            || KnownPureCalls.IsConstantField(field)
            || (!census.HasHeapMutation && !census.WrittenFieldNames.Contains(field.Key.Name));

        bool Stable(SemanticExpression receiver) =>
            receiver switch
            {
                SemanticExpression.Local local => writes.GetValueOrDefault(local.Id) <= 1,
                SemanticExpression.Parameter parameter => !parameters.Contains(parameter.Index),
                // Vector3.up 背后的 static readonly：读到的值与在哪儿读无关。
                SemanticExpression.Field constant => KnownPureCalls.IsConstantField(constant),
                // 稳定的值上的纯取值访问器（`bounds.center`）。
                SemanticExpression.Call accessor when InlinedAccessorPurity.IsPureLoad(accessor) => Stable(accessor.Receiver!),
                _ => false
            };

        // 只读稳定的值、只做浮点四则：局部在哪儿用都等于这一式（`float dy = t.y - s.y;`）。局部要在定义之后才读：循环里读在定义之前的是上一圈的值，而式子读到的是这一圈的。
        bool Pure(SemanticExpression value, int self) =>
            value switch
            {
                SemanticExpression.Constant => true,
                SemanticExpression.Local local => local.Id != self
                    && (Stable(local) || census.SettledAtDefinition.TryGetValue(self, out var settled) && settled.Contains(local.Id))
                    && census.ReadsFollowDefinition(local.Id),
                SemanticExpression.Parameter => Stable(value),
                SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field => FieldSafe(field) && (Pure(receiver, self) || Stable(receiver)),
                SemanticExpression.Field constant => KnownPureCalls.IsConstantField(constant),
                SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } binary => Pure(binary.Left, self) && Pure(binary.Right, self),
                SemanticExpression.Unary { Operator: "-" } unary => Pure(unary.Operand, self),
                SemanticExpression.Call math when ValueFunctionTemplates.IsMath(math) => math.Arguments.All(argument => Pure(argument, self)),
                _ => false
            };

        return values
            .Where(pair => writes.GetValueOrDefault(pair.Key) == 1
                && (pair.Value is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field
                    && FieldSafe(field)
                    && (Stable(receiver) || receiver is SemanticExpression.Local && Pure(receiver, pair.Key))
                    || pair.Value is SemanticExpression.Binary or SemanticExpression.Unary
                        && census.ReadsFollowDefinition(pair.Key)
                        && Pure(pair.Value, pair.Key)))
            .ToDictionary(pair => pair.Key, pair => pair.Value);
    }

    /// <summary>
    /// 只赋值一次、实参全是稳定的读、到处只读成员的构造（lane 重排留下的 <c>Vector2 v = new Vector2(r.x, r.z)</c>：<c>rev64</c> 之后按 lane 乘）：
    /// 读成员就是读对应的实参，这颗值不存在。实参要算的（<c>new Vector2(Mathf.Repeat(…), …)</c>）是源码里的值，不动。
    /// </summary>
    private static StructuredStatement.Block? ForwardShuffledLanes(StructuredStatement.Block body, Census census, Lifter lifter)
    {
        bool Stable(SemanticExpression value) =>
            value switch
            {
                SemanticExpression.Constant => true,
                SemanticExpression.Local local => census.Writes.GetValueOrDefault(local.Id) <= 1 && census.ReadsFollowDefinition(local.Id),
                SemanticExpression.Parameter parameter => !census.Parameters.Contains(parameter.Index),
                // 只算值类型局部 / 形参里的字段：堆上的字段（`this.a.x`）过了几句可能就变了。
                SemanticExpression.Field field => StructuredLocalWrites.StackRoot(field) is { } root && Stable(root),
                _ => false
            };

        var shuffles = new Dictionary<int, (SemanticExpression.NewObject Created, string[] Names)>();
        foreach (var (id, created) in Constructed(census))
        {
            if (census.ReadsFollowDefinition(id)
                && created.Arguments.All(Stable)
                && lifter.Shape(created.ObjectType) is { Names: var names }
                && names.Length == created.Arguments.Length)
            {
                shuffles[id] = (created, names);
            }
        }

        var mentions = new Dictionary<int, int>();
        var members = new Dictionary<int, int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (node is SemanticExpression.Local local)
            {
                mentions[local.Id] = mentions.GetValueOrDefault(local.Id) + 1;
            }
            else if (node is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner, Key: var key }
                && shuffles.TryGetValue(owner.Id, out var shuffle)
                && shuffle.Names.Contains(key.Name))
            {
                members[owner.Id] = members.GetValueOrDefault(owner.Id) + 1;
            }
        }

        // 提及数比成员读多一次：多的那次是定义。
        var forwarded = shuffles.Where(pair => members.GetValueOrDefault(pair.Key) >= 1 && mentions.GetValueOrDefault(pair.Key) == members[pair.Key] + 1)
            .ToDictionary(pair => pair.Key, pair => pair.Value);
        if (forwarded.Count > 0)
        {
            return StructuredExpressionMap.Map(body, expression =>
                expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner, Key: var key }
                && forwarded.TryGetValue(owner.Id, out var shuffle)
                && Array.IndexOf(shuffle.Names, key.Name) is >= 0 and var slot
                    ? shuffle.Created.Arguments[slot]
                    : expression);
        }

        return ForwardAdjacentConstructedLanes(body, census, lifter, mentions, Stable);
    }

    /// <summary>
    /// 紧邻一句的单赋值合成向量构造（例如 8 字节宽读收成的 <c>Vector2 v = new Vector2(this.c.g, this.c.b)</c>）：
    /// 实参虽含堆字段读而不能跨方法任意前推，但若 <c>v</c> 全方法只在紧跟的下一句里按成员读（每个成员最多读一次），
    /// 且按 ECMA-334 左到右求值序在所有成员读之前不存在任何写内存 / 副作用求值，将各成员读换回对应实参并删去合成局部
    /// 与原执行完全等价。
    /// </summary>
    private static StructuredStatement.Block? ForwardAdjacentConstructedLanes(
        StructuredStatement.Block body,
        Census census,
        Lifter lifter,
        Dictionary<int, int> mentions,
        Func<SemanticExpression, bool> stable)
    {
        bool StableOrSafeField(SemanticExpression value)
        {
            if (stable(value))
            {
                return true;
            }

            if (value is not SemanticExpression.Field)
            {
                return false;
            }

            var current = value;
            while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }
                   && receiver.Type is TypeConstraint.ManagedValue)
            {
                current = receiver;
            }

            if (current is SemanticExpression.Field { IsStatic: false, Receiver: { } outer })
            {
                current = outer;
            }

            return current is SemanticExpression.Field { IsStatic: true }
                || current is SemanticExpression.Parameter { Index: -1 }
                || (current.Type is TypeConstraint.ManagedValue && stable(current));
        }

        var candidates = new Dictionary<int, (SemanticExpression.NewObject Created, string[] Names)>();
        foreach (var (id, created) in Constructed(census))
        {
            if (census.ReadsFollowDefinition(id)
                && created.Arguments.All(StableOrSafeField)
                && lifter.Shape(created.ObjectType) is { Names: var names }
                && names.Length == created.Arguments.Length)
            {
                candidates[id] = (created, names);
            }
        }

        if (candidates.Count == 0)
        {
            return null;
        }

        var changed = false;
        StructuredStatement.Block RewriteBlock(StructuredStatement.Block block)
        {
            var list = block.Statements.Select(RewriteStatement).ToList();
            for (var index = 0; index + 1 < list.Count; index++)
            {
                if (list[index] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local defLocal }
                    }
                    || !candidates.TryGetValue(defLocal.Id, out var candidate)
                    || list[index + 1] is not StructuredStatement.Semantic { Statement: var nextStmt } nextSem
                    || nextStmt is SemanticStatement.StoreIntrinsic)
                {
                    continue;
                }

                var nextMentions = 0;
                var memberReads = 0;
                var usedSlots = new HashSet<int>();
                var duplicateSlot = false;
                foreach (var node in SemanticExpressionWalk.All(nextStmt))
                {
                    if (node is SemanticExpression.Local loc && loc.Id == defLocal.Id)
                    {
                        nextMentions++;
                    }
                    else if (node is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner, Key.Name: var name }
                        && owner.Id == defLocal.Id
                        && Array.IndexOf(candidate.Names, name) is >= 0 and var slot)
                    {
                        memberReads++;
                        if (!usedSlots.Add(slot))
                        {
                            duplicateSlot = true;
                        }
                    }
                }

                if (duplicateSlot
                    || memberReads == 0
                    || nextMentions != memberReads
                    || mentions.GetValueOrDefault(defLocal.Id) != memberReads + 1
                    || !NoMutationBeforeLastUse(nextStmt, defLocal.Id, memberReads))
                {
                    continue;
                }

                var replaced = SemanticExpressionMap.Map(nextStmt, expression =>
                    expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner, Key.Name: var name }
                    && owner.Id == defLocal.Id
                    && Array.IndexOf(candidate.Names, name) is >= 0 and var slot
                        ? candidate.Created.Arguments[slot]
                        : expression);
                list[index + 1] = nextSem with { Statement = replaced };
                list.RemoveAt(index);
                changed = true;
                index--;
            }

            return block with { Statements = [.. list] };
        }

        StructuredStatement RewriteStatement(StructuredStatement statement) =>
            StructuredRewrite.MapBlocks(statement, RewriteBlock);

        var rewritten = RewriteBlock(body);
        return changed ? rewritten : null;
    }

    /// <summary>
    /// 按 ECMA-334 左到右求值序扫描 <paramref name="statement"/>：在访问完 <paramref name="localId"/> 的全部 <paramref name="totalUses"/> 次使用之前，
    /// 不得经过任何可能写内存的调用、构造或内建。
    /// </summary>
    private static bool NoMutationBeforeLastUse(SemanticStatement statement, int localId, int totalUses)
    {
        var seen = 0;
        var clean = true;

        void VisitExpr(SemanticExpression expression)
        {
            if (!clean || seen >= totalUses)
            {
                return;
            }

            switch (expression)
            {
                case SemanticExpression.Local loc:
                    if (loc.Id == localId)
                    {
                        seen++;
                    }

                    return;
                case SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Unknown:
                    return;
                case SemanticExpression.Field field:
                    if (field.Receiver is not null)
                    {
                        VisitExpr(field.Receiver);
                    }

                    return;
                case SemanticExpression.Unary unary:
                    VisitExpr(unary.Operand);
                    if (seen < totalUses
                        && unary.Operator is "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                            or "&" or "ref" or "out" or "byref" or "address_of" or "addressof"
                            or "*" or "deref" or "unbox" or "unbox_any" or "checked_cast" or "cast" or "box")
                    {
                        clean = false;
                    }

                    return;
                case SemanticExpression.Binary binary:
                    VisitExpr(binary.Left);
                    VisitExpr(binary.Right);
                    if (seen < totalUses
                        && binary.Type is not TypeConstraint.Float
                        && binary.Operator is "/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un")
                    {
                        clean = false;
                    }

                    return;
                case SemanticExpression.ArrayElement element:
                    VisitExpr(element.Array);
                    VisitExpr(element.Index);
                    if (element.Second is not null)
                    {
                        VisitExpr(element.Second);
                    }

                    if (!element.ExtraIndices.IsDefaultOrEmpty)
                    {
                        foreach (var extra in element.ExtraIndices)
                        {
                            VisitExpr(extra);
                        }
                    }

                    return;
                case SemanticExpression.Call call:
                    if (call.Receiver is not null)
                    {
                        VisitExpr(call.Receiver);
                    }

                    foreach (var arg in call.Arguments)
                    {
                        VisitExpr(arg);
                    }

                    if (call.StructureReturn is not null)
                    {
                        VisitExpr(call.StructureReturn);
                    }

                    if (seen < totalUses
                        && (!KnownPureCalls.IsPure(call)
                            && !KnownPureCalls.IsReadOnly(call)
                            && call.InlinedAccessor != InlinedAccessorKind.Getter
                            || (!call.ParameterTypes.IsDefault && call.ParameterTypes.Any(type => type is TypeConstraint.ManagedByRef))))
                    {
                        clean = false;
                    }

                    return;
                case SemanticExpression.NewObject created:
                    foreach (var arg in created.Arguments)
                    {
                        VisitExpr(arg);
                    }

                    if (seen < totalUses
                        && (!KnownPureCalls.IsPure(created)
                            || (!created.ParameterTypes.IsDefault && created.ParameterTypes.Any(type => type is TypeConstraint.ManagedByRef))))
                    {
                        clean = false;
                    }

                    return;
                case SemanticExpression.NewArray array:
                    if (array.Length is not null)
                    {
                        VisitExpr(array.Length);
                    }

                    if (!array.ExtraLengths.IsDefaultOrEmpty)
                    {
                        foreach (var extra in array.ExtraLengths)
                        {
                            VisitExpr(extra);
                        }
                    }

                    foreach (var elem in array.Elements)
                    {
                        VisitExpr(elem);
                    }

                    if (seen < totalUses)
                    {
                        clean = false;
                    }

                    return;
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    foreach (var arg in intrinsic.Arguments)
                    {
                        VisitExpr(arg);
                    }

                    if (seen < totalUses
                        && intrinsic.Name is not ("Default" or "Uninitialized" or "ssa.select" or "cselect" or "load.compound_part"))
                    {
                        clean = false;
                    }

                    return;
                default:
                    if (seen < totalUses)
                    {
                        clean = false;
                    }

                    return;
            }
        }

        switch (statement)
        {
            case SemanticStatement.Assign assign:
                // 赋值目标的接收者 / 下标在右侧之前求值
                if (assign.Target is SemanticExpression.Field { Receiver: { } targetReceiver })
                {
                    VisitExpr(targetReceiver);
                }
                else if (assign.Target is SemanticExpression.ArrayElement targetElem)
                {
                    VisitExpr(targetElem.Array);
                    VisitExpr(targetElem.Index);
                    if (targetElem.Second is not null)
                    {
                        VisitExpr(targetElem.Second);
                    }

                    if (!targetElem.ExtraIndices.IsDefaultOrEmpty)
                    {
                        foreach (var extra in targetElem.ExtraIndices)
                        {
                            VisitExpr(extra);
                        }
                    }
                }

                VisitExpr(assign.Value);
                break;
            case SemanticStatement.Expression exprStmt:
                VisitExpr(exprStmt.Value);
                break;
            case SemanticStatement.Return ret when ret.Value is not null:
                VisitExpr(ret.Value);
                break;
            case SemanticStatement.Throw thr:
                VisitExpr(thr.Value);
                break;
            case SemanticStatement.ConditionalBranch cond:
                VisitExpr(cond.Condition);
                break;
            default:
                return false;
        }

        return clean && seen == totalUses;
    }

    /// <summary>只赋值一次、值是一次构造的局部：它的分量就是构造的实参。</summary>
    private static Dictionary<int, SemanticExpression.NewObject> Constructed(Census census) =>
        census.Values
            .Where(pair => census.Writes.GetValueOrDefault(pair.Key) == 1
                && pair.Value is SemanticExpression.NewObject { Members.IsDefault: true })
            .ToDictionary(pair => pair.Key, pair => (SemanticExpression.NewObject)pair.Value);

    /// <summary>
    /// 分量局部拼回一颗向量。LLVM 的 SROA 把源码里的 <c>Vector3 r = point - com;</c> 拆成每个分量一路标量运算，各分量成了单独的局部，
    /// 后面按分量读（Car.ClampContactNormalSpeeds：<c>float num3 = point.y - com.y; float num4 = point.z - com.z; float num5 = point.x - com.x;</c>）。
    /// 同一块里几个只赋值一次的浮点局部，值按 <see cref="Lifter.Vector"/> 恰好是同一个向量运算（至少一次运算，不是整颗值的拷贝）的各个分量、
    /// 类型的布局字段一个不缺一个不重时，在最早那句写 <c>T g = 运算;</c>、删掉其余几句，读 <c>num5</c> 处换成 <c>g.x</c>；
    /// 构造的提升接着把 <c>new Vector3(s * num17 + v.x, …)</c> 收成 <c>s * g + v</c>，拼出来的 g 又可以是下一组的叶子。
    /// 整颗值在最早那句就算出来。各分量骨架相同（同样的接收者、同样的运算，没有调用），整颗值会不会抛与最早那个分量一样——
    /// 它本来就在那里求值，抛的话原程序也在那里抛；不抛，后面几个分量读的是同样的接收者，也不会抛（后面的分量原来可能因为中途 return /
    /// continue 根本没算，多算一次看不出来）。此外要求：
    /// <list type="bullet">
    /// <item>最早到最晚那句之间的其它语句不改运算读的局部（含字段写、按地址交出去，<see cref="StructuredLocalWrites.HandsOut"/>；
    /// 复合语句提到它们就不收），读的形参在方法里从没被写过；读堆上的字段（<c>this.f</c>）时中间只有给局部赋值、不调用不分配的语句；
    /// 最早那句到最后一次读之间的标签没有从外面跳进来的（跳进来就绕过了它）；</item>
    /// <item>每个分量局部只在自己定义之后的同块语句里读、不在 lambda 里出现：读在定义之前（循环上一圈的值）的，换成 g 读到的是这一圈的新值。</item>
    /// </list>
    /// </summary>
    private sealed class Regrouping(Lifter lifter, StructuredStatement.Block body, Census census, StructuredLocalNumbering numbering)
    {
        private readonly Dictionary<int, int> _mentions = StructuredExpressionWalk.CountLocals(body);

        private readonly Dictionary<string, int> _gotos = CountGotos(body);

        private readonly HashSet<int> _inLambdas =
        [
            .. StructuredExpressionWalk.All(body)
                .OfType<SemanticExpression.Lambda>()
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
        ];

        private static Dictionary<string, int> CountGotos(StructuredStatement.Block body)
        {
            var counts = new Dictionary<string, int>();
            StructuredLabels.CountGotos(body, counts);
            return counts;
        }

        private readonly record struct Member(int Index, SemanticExpression.Local Local, SemanticExpression Value);

        private sealed record Group(TypeKey Type, TypeConstraint VectorType, string[] Names, FieldKey[] Keys, TypeConstraint.Float Scalar)
        {
            public Member?[] Members { get; } = new Member?[Names.Length];
        }

        /// <summary>改写方法体里（按语句顺序、由外到内）第一组拼得回去的分量局部；没有时为 null。</summary>
        public StructuredStatement.Block? RewriteFirst(StructuredStatement.Block block)
        {
            // 先拼整组（`float x = p.x; float y = p.y; float z = p.z;` 是整颗读 p）；拼不成的分量才往字段上代。
            if ((TryBlock(block) ?? TryHeapReread(block) ?? TryHeapComponent(block)) is { } done)
            {
                return done;
            }

            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (Nested(block.Statements[index]) is { } changed)
                {
                    return block with { Statements = block.Statements.SetItem(index, changed) };
                }
            }

            return null;
        }

        private StructuredStatement? Nested(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Block block:
                    return RewriteFirst(block);
                case StructuredStatement.If conditional:
                    return RewriteFirst(conditional.Then) is { } then
                        ? conditional with { Then = then }
                        : conditional.Else is { } otherwise && RewriteFirst(otherwise) is { } other ? conditional with { Else = other } : null;
                case StructuredStatement.While loop:
                    return RewriteFirst(loop.Body) is { } whileBody ? loop with { Body = whileBody } : null;
                case StructuredStatement.DoWhile loop:
                    return RewriteFirst(loop.Body) is { } doBody ? loop with { Body = doBody } : null;
                case StructuredStatement.For loop:
                    return RewriteFirst(loop.Body) is { } forBody ? loop with { Body = forBody } : null;
                case StructuredStatement.ForEach loop:
                    return RewriteFirst(loop.Body) is { } eachBody ? loop with { Body = eachBody } : null;
                case StructuredStatement.Using scope:
                    return RewriteFirst(scope.Body) is { } usingBody ? scope with { Body = usingBody } : null;
                case StructuredStatement.Switch selection:
                    for (var index = 0; index < selection.Cases.Length; index++)
                    {
                        if (RewriteFirst(selection.Cases[index].Body) is { } arm)
                        {
                            return selection with { Cases = selection.Cases.SetItem(index, selection.Cases[index] with { Body = arm }) };
                        }
                    }

                    return RewriteFirst(selection.Default) is { } fallback ? selection with { Default = fallback } : null;
                case StructuredStatement.Try guarded:
                {
                    if (RewriteFirst(guarded.Body) is { } tryBody)
                    {
                        return guarded with { Body = tryBody };
                    }

                    if (RewriteFirst(guarded.Handler) is { } handler)
                    {
                        return guarded with { Handler = handler };
                    }

                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        for (var index = 0; index < guarded.Catches.Length; index++)
                        {
                            if (RewriteFirst(guarded.Catches[index].Body) is { } catchBody)
                            {
                                return guarded with { Catches = guarded.Catches.SetItem(index, guarded.Catches[index] with { Body = catchBody }) };
                            }
                        }
                    }

                    return guarded.Finally is { } fin && RewriteFirst(fin) is { } finallyBody ? guarded with { Finally = finallyBody } : null;
                }
                default:
                    return null;
            }
        }

        /// <summary>
        /// 读堆上一颗向量的一个分量存进局部，另几路直接读字段（SLP 把这一路单独提了出来：<c>float z = _target.z; … _target.x * t, _target.y * t, z * t</c>）：
        /// 局部的读都在这块里、下一次可能写内存之前时，读局部就是读字段。代回去，后面按分量才认得出同一颗值。
        /// </summary>
        private StructuredStatement.Block? TryHeapComponent(StructuredStatement.Block block)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (Candidate(statements[index]) is not var (local, value, _)
                    || value is not SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var owner } } receiver, Key.Name: var member }
                    || lifter.Shape(owner) is not { Names: var names }
                    || Array.IndexOf(names, member) < 0
                    || StructuredLocalWrites.StackRoot(value) is not null
                    || !Lifter.IsSideEffectFree(value))
                {
                    continue;
                }

                var roots = SemanticExpressionWalk.All(value).Where(node => node is SemanticExpression.Local or SemanticExpression.Parameter).ToArray();
                var remaining = _mentions.GetValueOrDefault(local.Id) - 1;
                var last = index;
                for (var at = index + 1; at < statements.Length && remaining > 0; at++)
                {
                    if (WritesMemory(statements[at])
                        || (statements[at] is StructuredStatement.Semantic { Statement: var semantic }
                            ? roots.Any(root => StructuredLocalWrites.Writes(semantic, node => Same(node, root)))
                            : StructuredExpressionWalk.All(statements[at]).Any(node => roots.Any(root => Same(node, root)))))
                    {
                        break;
                    }

                    remaining -= StructuredExpressionWalk.CountLocals(statements[at]).GetValueOrDefault(local.Id);
                    last = at;
                }

                if (remaining != 0 || !CompletesAGroup(statements, index + 1, last, local.Id, value))
                {
                    continue;
                }

                var output = new List<StructuredStatement>(statements.Length - 1);
                for (var at = 0; at < statements.Length; at++)
                {
                    if (at != index)
                    {
                        output.Add(at > index && at <= last
                            ? StructuredExpressionMap.Map(statements[at], expression => expression is SemanticExpression.Local read && read.Id == local.Id ? value : expression)
                            : statements[at]);
                    }
                }

                return block with { Statements = [.. output] };
            }

            return null;
        }

        /// <summary>代回字段之后，读它的那句和段里另一句是同一个向量运算的不同分量；或者读它的构造整颗提得起来。不然代回去只是把式子写长（<c>m.Movement.x * m.Movement.x</c>）。</summary>
        private bool CompletesAGroup(ImmutableArray<StructuredStatement> statements, int first, int last, int local, SemanticExpression value)
        {
            SemanticExpression Forwarded(SemanticExpression expression) =>
                SemanticExpressionRewrite.Expression(expression, node => node is SemanticExpression.Local read && read.Id == local ? value : node);

            bool Reads(SemanticExpression expression) =>
                SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local read && read.Id == local);

            for (var at = first; at <= last; at++)
            {
                if (Candidate(statements[at]) is var (_, own, _) && Reads(own) && lifter.Slot(Forwarded(own)) is { Skeleton: var skeleton, Slot: var slot })
                {
                    for (var other = first; other <= last; other++)
                    {
                        if (other != at
                            && Candidate(statements[other]) is var (_, theirs, _)
                            && !Reads(theirs)
                            && lifter.Slot(theirs) is { Skeleton: var same, Slot: var second }
                            && second != slot
                            && same == skeleton)
                        {
                            return true;
                        }
                    }
                }

                if (StructuredExpressionWalk.All(statements[at]).OfType<SemanticExpression.NewObject>().Any(created => Reads(created) && lifter.TryLift(Forwarded(created)) is not null))
                {
                    return true;
                }
            }

            return false;
        }

        /// <summary>
        /// 整颗读进局部之后又从堆上重读一个分量（SLP 只把两路并进 <c>ldr q</c>：<c>Vector3 p = points[i]; … p.x + d.x, p.y + d.y, points[i].z + d.z</c>）：
        /// 下一次可能写内存之前，重读的就是局部的那个分量。
        /// </summary>
        private StructuredStatement.Block? TryHeapReread(StructuredStatement.Block block)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var owner } } copy, Value: var whole }
                    }
                    || whole is not (SemanticExpression.ArrayElement or SemanticExpression.Field)
                    || StructuredLocalWrites.StackRoot(whole) is not null
                    || !Lifter.IsSideEffectFree(whole)
                    || lifter.Shape(owner) is null)
                {
                    continue;
                }

                var roots = SemanticExpressionWalk.All(whole).Where(node => node is SemanticExpression.Local or SemanticExpression.Parameter).ToArray();
                bool IsReread(SemanticExpression expression) =>
                    expression is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } && StructuralEquality.Equal(receiver, whole);

                var changed = false;
                var output = statements.ToBuilder();
                for (var at = index + 1; at < statements.Length; at++)
                {
                    if (!WritesMemory(statements[at]) && StructuredExpressionWalk.All(statements[at]).Any(IsReread))
                    {
                        output[at] = StructuredExpressionMap.Map(statements[at], expression => IsReread(expression) ? ((SemanticExpression.Field)expression) with { Receiver = copy } : expression);
                        changed = true;
                    }

                    // 写内存的这句，右边先于写求值（`a[i] = new Vector3(p.x + d, p.y, a[i].z)`）：只要右边只算值，这里的重读还是那一颗。
                    if (statements[at] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: not SemanticExpression.Local, Value: var written } assign } semanticStore
                        && OnlyComputes(written)
                        && SemanticExpressionWalk.All(written).Any(IsReread))
                    {
                        var rewritten = SemanticExpressionRewrite.Expression(written, expression => IsReread(expression) ? ((SemanticExpression.Field)expression) with { Receiver = copy } : expression);
                        output[at] = semanticStore with { Statement = assign with { Value = rewritten } };
                        changed = true;
                    }

                    if (WritesMemory(statements[at])
                        || StructuredExpressionWalk.All(statements[at]).Any(node => node is SemanticExpression.Local local && local.Id == copy.Id)
                            && (statements[at] is not StructuredStatement.Semantic { Statement: var read }
                                || StructuredLocalWrites.Writes(read, copy.Id))
                        || StructuredExpressionWalk.All(statements[at]).Any(node => roots.Any(root => Same(node, root)))
                            && (statements[at] is not StructuredStatement.Semantic { Statement: var semantic }
                                || roots.Any(root => StructuredLocalWrites.Writes(semantic, node => Same(node, root)))))
                    {
                        break;
                    }
                }

                if (changed)
                {
                    return block with { Statements = output.ToImmutable() };
                }
            }

            return null;
        }

        /// <summary>
        /// 向量的一个分量另有一份标量局部、总同向量一起赋值：SROA / SLP 把向量 φ 的一个分量单拆了出来
        /// （<c>if (a) { z = Vector3.right.z; v = Vector3.right; } else if (b) { … } else { … }</c>、<c>v = p; z = v.z;</c>、
        /// <c>z += z - q.z; v = new Vector2(v.x + (v.x - q.x), v.y + (v.y - q.y));</c>、<c>z = d.z / m; v = new Vector3(d.x / m, d.y / m, z);</c>）。
        /// 判据（标量 s、向量局部 v、分量 k）：
        /// <list type="bullet">
        /// <item>s、v 的写全是块里的普通赋值（声明的占位算在内），都不在 lambda 里出现；</item>
        /// <item>s 的每一处写都和 v 的一处写在同一张语句表里配成一对，反之亦然。一对之间只许有给别的局部赋纯值的语句，
        /// 它们不读 s、v，也不写这一对的值里读的局部；</item>
        /// <item>一对写完 v.k 已经是 s 的叫「一致」：<c>v = E</c> 之后 <c>s = E.k</c> / <c>s = v.k</c>，<c>s = F</c> 之后 v 的构造第 k 格读 s 或算同一个值。
        /// 不一致时 v 的写必须是构造（可以窄一号：<c>new Vector2(…)</c> 赋给 Vector3，第 k 格是 0），把 s 的值填进第 k 格；
        /// 这时别处不许读 v.k、不许整颗读 v——旧代码在那些地方读到的不是 s。</item>
        /// </list>
        /// 改写：一对并成 v 的一句赋值（s 先写的，s 的值挪进 v 那句，读旧 s 的地方换成旧的 v.k），s 的其余读换成 v.k，s 的占位删掉。
        /// 一对之外的任何时刻 v.k 都等于 s，换读不改值。以前只认两臂 if/else、臂里全是一次性赋值、s 只在这两臂里写：
        /// else-if 链（RFShard.GetSlicePlane）、臂里还有别的语句或嵌套的更新（Spline.GetCatPoints）都收不了。
        /// </summary>
        public StructuredStatement.Block? MergeLaneScalars(StructuredStatement.Block body)
        {
            var writes = new Dictionary<int, List<LaneWrite>>();
            void Collect(StructuredStatement.Block block)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (block.Statements[index] is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                        })
                    {
                        if (!writes.TryGetValue(local.Id, out var list))
                        {
                            writes[local.Id] = list = [];
                        }

                        list.Add(new LaneWrite(block, index, local, value));
                        continue;
                    }

                    foreach (var child in StructuredBlocks.Children(block.Statements[index]))
                    {
                        Collect(child);
                    }
                }
            }

            Collect(body);
            bool Plain(int id) =>
                !_inLambdas.Contains(id)
                && writes.TryGetValue(id, out var list)
                && census.Writes.GetValueOrDefault(id) == list.Count;

            foreach (var (id, list) in writes)
            {
                if (list[0].Local.Type is not TypeConstraint.Float { Width: var width }
                    || !Plain(id)
                    || list.FirstOrDefault(write => !IsPlaceholder(write.Value)) is not { Block: not null } seed)
                {
                    continue;
                }

                foreach (var vector in Partners(seed))
                {
                    if (!Plain(vector.Id)
                        || vector.Type is not TypeConstraint.ManagedValue { Type: var owner }
                        || lifter.Shape(owner) is not { Names: var names, Keys: var keys, Scalar: var scalar }
                        || scalar.Width != width)
                    {
                        continue;
                    }

                    // 先找每一对都一致的分量；没有时才把 s 填进构造的一格（那一格原来的值没人读，填哪格都对，先认一致的才不会填错格）。
                    foreach (var filling in new[] { false, true })
                    {
                        for (var slot = 0; slot < names.Length; slot++)
                        {
                            if (MergeLane(body, list, writes[vector.Id], vector, owner, names, keys, slot, filling) is { } merged)
                            {
                                return merged;
                            }
                        }
                    }
                }
            }

            return null;
        }

        private readonly record struct LaneWrite(StructuredStatement.Block Block, int Index, SemanticExpression.Local Local, SemanticExpression Value);

        private static bool IsPlaceholder(SemanticExpression value) => value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" };

        /// <summary>声明处的零初始化 <c>Default()</c>：纯的零值（不是占位——读它就是读零）。</summary>
        private static bool IsZeroDefault(SemanticExpression value) => value is SemanticExpression.RuntimeIntrinsic { Name: "Default" };

        private static bool Mentions(SemanticExpression expression, int id) =>
            SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local local && local.Id == id);

        /// <summary>同一张语句表里与这处写之间只隔着不读它的局部赋值的向量局部写（向两边找，碰到读它的语句为止）。</summary>
        private static IEnumerable<SemanticExpression.Local> Partners(LaneWrite seed)
        {
            var statements = seed.Block.Statements;
            foreach (var step in new[] { -1, 1 })
            {
                for (var at = seed.Index + step; at >= 0 && at < statements.Length; at += step)
                {
                    if (statements[at] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local } })
                    {
                        break;
                    }

                    if (local.Type is TypeConstraint.ManagedValue)
                    {
                        yield return local;
                    }

                    if (StructuredExpressionWalk.All(statements[at]).Any(node => node is SemanticExpression.Local read && read.Id == seed.Local.Id))
                    {
                        break;
                    }
                }
            }
        }

        private StructuredStatement.Block? MergeLane(
            StructuredStatement.Block body,
            List<LaneWrite> scalarWrites,
            List<LaneWrite> vectorWrites,
            SemanticExpression.Local vector,
            TypeKey owner,
            string[] names,
            FieldKey[] keys,
            int slot,
            bool filling)
        {
            var lane = scalarWrites[0].Local;
            var scalars = scalarWrites.Where(write => !IsPlaceholder(write.Value)).ToList();
            var vectors = vectorWrites.Where(write => !IsPlaceholder(write.Value)).ToList();
            if (scalars.Count != vectors.Count)
            {
                return null;
            }

            var laneRead = new SemanticExpression.Field(keys[slot], vector, false, lane.Type, lane.Evidence);
            var taken = new bool[vectors.Count];
            var pairs = new List<(LaneWrite Removed, LaneWrite Kept, SemanticExpression Value)>();
            var consistent = true;
            foreach (var write in scalars)
            {
                // 同一张语句表里最近的、中间只隔着中性语句的那处 v 的写。
                var partner = -1;
                for (var at = 0; at < vectors.Count; at++)
                {
                    if (!taken[at]
                        && ReferenceEquals(vectors[at].Block, write.Block)
                        && Window(write, vectors[at], lane.Id, vector.Id)
                        && (partner < 0 || Math.Abs(vectors[at].Index - write.Index) < Math.Abs(vectors[partner].Index - write.Index)))
                    {
                        partner = at;
                    }
                }

                if (partner < 0)
                {
                    return null;
                }

                taken[partner] = true;
                var pair = vectors[partner];
                var value = write.Value;
                var assigned = pair.Value;
                // 两边都是声明的零初始化（`float z = Default(); … Vector3 v = Default();`）：零向量的分量就是零，一致。
                if (IsZeroDefault(value) && IsZeroDefault(assigned))
                {
                    pairs.Add((write, pair, assigned));
                    continue;
                }

                if (pair.Index < write.Index)
                {
                    // v = G; …; s = F：F 读到的 v 已是新值，只认「F 就是新的 v.k」或「F 与 G 的第 k 格是同一颗值」。
                    var agrees = value is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Id: var receiver } } read
                            && receiver == vector.Id
                            && FieldKey.TokenCompatibleEquals(read.Key, keys[slot])
                        || OnlyComputes(value) && !Mentions(value, lane.Id) && !Mentions(value, vector.Id) && !Mentions(assigned, lane.Id)
                            && IsComponent(assigned, keys[slot], names[slot], value, lane.Id);
                    if (!agrees)
                    {
                        return null;
                    }

                    pairs.Add((write, pair, assigned));
                    continue;
                }

                // s = F; …; v = G：F 挪到 G 那句里算，读旧 s 的地方换成旧的 v.k（一对之前它们相等）。
                if (!OnlyComputes(value))
                {
                    return null;
                }

                var moved = SemanticExpressionRewrite.Expression(value, expression => expression is SemanticExpression.Local local && local.Id == lane.Id ? laneRead : expression);
                if (assigned is SemanticExpression.NewObject { Members.IsDefault: true } created
                    && lifter.Shape(created.ObjectType) is { Names: var given }
                    && given.Length == created.Arguments.Length)
                {
                    var parts = new SemanticExpression[names.Length];
                    for (var at = 0; at < names.Length; at++)
                    {
                        var index = Array.IndexOf(given, names[at]);
                        if (at == slot)
                        {
                            parts[at] = moved;
                        }
                        else if (index < 0)
                        {
                            return null;
                        }
                        else
                        {
                            parts[at] = SemanticExpressionRewrite.Expression(created.Arguments[index], expression => expression is SemanticExpression.Local local && local.Id == lane.Id ? moved : expression);
                        }
                    }

                    // 构造给了这一格却不是 s（不读它、也不是同一个值）：这颗标量不是 v 拆出来的分量（g2 CarWheel 的乘积项 `q.z * t.z`
                    // 曾被填进一颗 Vector2 没人读的 x 格，四元数乘积就拼不回去了）。只有窄一号的构造没给的那一格（Vector2 赋给 Vector3 的 z）才填。
                    var own = Array.IndexOf(given, names[slot]);
                    if (own >= 0
                        && !(created.Arguments[own] is SemanticExpression.Local { Id: var id } && id == lane.Id
                            || !Mentions(created.Arguments[own], lane.Id) && lifter.SameValue(created.Arguments[own], value)))
                    {
                        return null;
                    }

                    consistent &= own >= 0;
                    pairs.Add((write, pair, new SemanticExpression.NewObject(owner, [.. parts], vector.Type, assigned.Evidence)));
                    continue;
                }

                if (Mentions(assigned, lane.Id) || !IsComponent(assigned, keys[slot], names[slot], value, lane.Id))
                {
                    return null;
                }

                pairs.Add((write, pair, assigned));
            }

            var placeholders = scalarWrites.Where(write => IsPlaceholder(write.Value)).ToList();
            if (!consistent && !filling)
            {
                return null;
            }

            if (!consistent)
            {
                // 不一致的那几对改变了 v.k：除了这几对自己，v 只许按别的分量读。
                var skipped = pairs.SelectMany(item => new[] { item.Removed, item.Kept })
                    .Concat(placeholders)
                    .Concat(vectorWrites.Where(write => IsPlaceholder(write.Value)))
                    .Select(write => write.Block.Statements[write.Index])
                    .ToList();
                int Locals(IEnumerable<SemanticExpression> nodes) => nodes.Count(node => node is SemanticExpression.Local local && local.Id == vector.Id);
                int OtherLanes(IEnumerable<SemanticExpression> nodes) => nodes.Count(node =>
                    node is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Id: var receiver } } field
                    && receiver == vector.Id
                    && !FieldKey.TokenCompatibleEquals(field.Key, keys[slot]));
                var everywhere = StructuredExpressionWalk.All(body).ToList();
                var inPairs = skipped.SelectMany(StructuredExpressionWalk.All).ToList();
                if (Locals(everywhere) - Locals(inPairs) != OtherLanes(everywhere) - OtherLanes(inPairs))
                {
                    return null;
                }
            }

            var plan = new Dictionary<StructuredStatement.Block, Dictionary<int, StructuredStatement?>>(ReferenceEqualityComparer.Instance);
            void Plan(LaneWrite at, StructuredStatement? statement)
            {
                if (!plan.TryGetValue(at.Block, out var edits))
                {
                    plan[at.Block] = edits = [];
                }

                edits[at.Index] = statement;
            }

            foreach (var (removed, kept, value) in pairs)
            {
                Plan(removed, null);
                if (!ReferenceEquals(value, kept.Value)
                    && kept.Block.Statements[kept.Index] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } semantic)
                {
                    Plan(kept, semantic with { Statement = assign with { Value = value } });
                }
            }

            placeholders.ForEach(placeholder => Plan(placeholder, null));
            StructuredStatement.Block Rewrite(StructuredStatement.Block block)
            {
                var edits = plan.GetValueOrDefault(block);
                var output = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (edits is not null && edits.TryGetValue(index, out var edited))
                    {
                        if (edited is not null)
                        {
                            output.Add(edited);
                        }

                        continue;
                    }

                    output.Add(StructuredRewrite.MapChildren(block.Statements[index], JumpScope.Root(null), (child, _) => Rewrite(child)));
                }

                return block with { Statements = output.ToImmutable() };
            }

            return StructuredExpressionMap.Map(Rewrite(body), expression => expression is SemanticExpression.Local local && local.Id == lane.Id ? laneRead : expression);
        }

        /// <summary>
        /// 一对写之间的语句都只给别的局部赋纯值，不读 s、v，也不写要保持不变的值里读的局部：s 先写、v 是构造时 s 的值挪进构造，
        /// 只看 s 的值；别的情形两句的值要在各自的位置算出同一个分量，两边读的都不能变。
        /// </summary>
        private static bool Window(LaneWrite scalar, LaneWrite vector, int lane, int vectorId)
        {
            var (from, to) = scalar.Index < vector.Index ? (scalar, vector) : (vector, scalar);
            var guarded = scalar.Index < vector.Index && vector.Value is SemanticExpression.NewObject { Members.IsDefault: true }
                ? SemanticExpressionWalk.All(scalar.Value)
                : SemanticExpressionWalk.All(scalar.Value).Concat(SemanticExpressionWalk.All(vector.Value));
            var read = guarded
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();
            for (var at = from.Index + 1; at < to.Index; at++)
            {
                if (from.Block.Statements[at] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                    }
                    || local.Id == lane
                    || local.Id == vectorId
                    || read.Contains(local.Id)
                    || !OnlyComputes(value) && !IsZeroDefault(value)
                    || Mentions(value, lane)
                    || Mentions(value, vectorId))
                {
                    return false;
                }
            }

            return true;
        }

        /// <summary>向量值 <paramref name="vector"/> 的这个分量就是 <paramref name="scalar"/>：构造的那一格读这个局部或同一个值、常量向量的分量、运算结果的分量。</summary>
        private bool IsComponent(SemanticExpression vector, FieldKey key, string name, SemanticExpression scalar, int local)
        {
            switch (vector)
            {
                case SemanticExpression.NewObject { Members.IsDefault: true, ObjectType: var type, Arguments: var arguments }
                    when lifter.Shape(type) is { Names: var names } && Array.IndexOf(names, name) is >= 0 and var slot && slot < arguments.Length:
                    return arguments[slot] is SemanticExpression.Local read && read.Id == local || lifter.SameValue(arguments[slot], scalar);
                case SemanticExpression.Field constant when KnownPureCalls.IsConstantField(constant):
                    return scalar is SemanticExpression.Constant { Value: float or double } literal
                        && KnownVectorConstants.Component(constant.Key.DeclaringType.Name, constant.Key.Name, name) is { } known
                        && Convert.ToDouble(literal.Value, System.Globalization.CultureInfo.InvariantCulture) == known
                        || SplitVectorTemporary.Project(vector, new SemanticExpression.Field(key, vector, false, scalar.Type, scalar.Evidence)) is { } constantLane
                        && lifter.SameValue(constantLane, scalar);
                // 整颗读一个数组元素（`v = catPoints[2]`）：它的第 k 格就是 `catPoints[2].k`。
                case SemanticExpression.ArrayElement:
                    return lifter.SameValue(new SemanticExpression.Field(key, vector, false, scalar.Type, scalar.Evidence), scalar);
                default:
                    return SplitVectorTemporary.Project(vector, new SemanticExpression.Field(key, vector, false, scalar.Type, scalar.Evidence)) is { } projected
                        && lifter.SameValue(projected, scalar);
            }
        }

        /// <summary>候选的分量局部：只赋值一次、不在 lambda 里出现的浮点局部，连同它的值与宽度。</summary>
        private (SemanticExpression.Local Local, SemanticExpression Value, int Width)? Candidate(StructuredStatement statement) =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.Float { Width: var width } } local, Value: var value }
            }
            && census.Writes.GetValueOrDefault(local.Id) == 1
            && !_inLambdas.Contains(local.Id)
                ? (local, value, width)
                : null;

        private StructuredStatement.Block? TryBlock(StructuredStatement.Block block)
        {
            var open = new Dictionary<string, Group>(StringComparer.Ordinal);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (Candidate(block.Statements[index]) is not var (local, value, width)
                    || lifter.Slot(value) is not { } slot
                    || lifter.Shape(slot.Type) is not { } shape
                    || shape.Scalar.Width != width
                    || (uint)slot.Slot >= (uint)shape.Names.Length)
                {
                    continue;
                }

                // 同一模板的同一分量又出现一次时后到的顶替先到的（同一个运算算了两遍，GVN 之后少见）。
                if (!open.TryGetValue(slot.Skeleton, out var group)
                    || (uint)slot.Slot >= (uint)group.Members.Length)
                {
                    group = new Group(slot.Type, slot.VectorType, shape.Names, shape.Keys, shape.Scalar);
                    open[slot.Skeleton] = group;
                }

                group.Members[slot.Slot] = new Member(index, local, value);
                if (group.Members.All(member => member is not null))
                {
                    open.Remove(slot.Skeleton);
                    var parts = group.Members.Select(member => member!.Value.Value).ToArray();
                    if (s_traceTemplates)
                    {
                        var traced = lifter.Vector(parts, group.Type, group.Names, group.Scalar, group.VectorType, block.Statements[index].Evidence);
                        Console.Error.WriteLine($"[regroup] {slot.Skeleton} => {(traced is null ? "提不成" : SemanticDump.Expression(traced))}");
                    }

                    // 读堆上的整颗值（`float x = _pos.x; float y = _pos.y; …`）也拼：字段可能被写，分量局部当不了它的别名，后面的逐分量运算就都认不出来。
                    if (lifter.Vector(parts, group.Type, group.Names, group.Scalar, group.VectorType, block.Statements[index].Evidence) is { } lifted
                        && lifted is SemanticExpression.Call or SemanticExpression.ArrayElement or SemanticExpression.Field { IsStatic: false, Receiver: not null } or SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" }
                        && TryRewrite(block, group, lifted) is { } rewritten)
                    {
                        return rewritten;
                    }
                }
            }

            return TryTemplates(block);
        }

        /// <summary>
        /// 不是逐分量的运算（叉积、矩阵乘向量）：一个局部一个局部地认纯值函数模板的各分量，与一组已有的绑定相容就并进去，
        /// 分量齐全时拼出实参写回调用。一个分量可以同时在几个模板的组里：<c>m03 + (m00 * x + …)</c> 也对得上 <c>op_Addition</c> 的形状，只认头一个就轮不到 <c>MultiplyPoint3x4</c>。
        /// </summary>
        private StructuredStatement.Block? TryTemplates(StructuredStatement.Block block)
        {
            var open = new List<(ValueFunctionTemplate Template, Group Group, ImmutableDictionary<(int Parameter, string Path), SemanticExpression> Bindings)>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (Candidate(block.Statements[index]) is not var (local, value, width))
                {
                    continue;
                }

                foreach (var template in lifter.VectorTemplates(value))
                {
                    if (template.Returns is not TypeConstraint.ManagedValue { Type: var type } vector
                        || lifter.Shape(type) is not { } shape
                        || shape.Scalar.Width != width)
                    {
                        continue;
                    }

                    var joined = false;
                    for (var slot = 0; slot < shape.Names.Length && !joined; slot++)
                    {
                        for (var at = 0; at <= open.Count && !joined; at++)
                        {
                            // 先并进已有的组（那一格还空、绑定相容），都不行再另起一组。
                            var (group, bindings) = at < open.Count
                                ? (open[at].Template == template && (uint)slot < (uint)open[at].Group.Members.Length && open[at].Group.Members[slot] is null ? open[at].Group : null, open[at].Bindings)
                                : (new Group(type, vector, shape.Names, shape.Keys, shape.Scalar), ImmutableDictionary<(int Parameter, string Path), SemanticExpression>.Empty);
                            if (group is null || lifter.Extend(template, slot, value, bindings) is not { } extended)
                            {
                                continue;
                            }

                            group.Members[slot] = new Member(index, local, value);
                            joined = true;
                            if (at < open.Count)
                            {
                                open[at] = (template, group, extended);
                            }
                            else
                            {
                                open.Add((template, group, extended));
                                at = open.Count - 1;
                            }

                            if (group.Members.All(member => member is not null))
                            {
                                open.RemoveAt(at);
                                if (lifter.Bind(template, extended, block.Statements[index].Evidence) is { } arguments
                                    && TryRewrite(block, group, Lifter.Invoke(template, arguments, vector, block.Statements[index].Evidence)) is { } rewritten)
                                {
                                    return rewritten;
                                }
                            }
                        }
                    }
                }
            }

            return null;
        }

        private StructuredStatement.Block? TryRewrite(StructuredStatement.Block block, Group group, SemanticExpression lifted)
        {
            var members = group.Members.Select(member => member!.Value).ToArray();
            var parts = members.Select(member => member.Value).ToArray();
            var statements = block.Statements;
            var first = members.Min(member => member.Index);
            var last = members.Max(member => member.Index);
            var evidence = statements[first].Evidence;

            // 只有提升出来的这一式在最早那句求值：分量里读的别名局部（`float x = Vector3.up.x;` 夹在几个分量之间）已经代掉了。
            var reads = SemanticExpressionWalk.All(lifted).ToArray();
            var roots = reads.Where(node => node is SemanticExpression.Local or SemanticExpression.Parameter).ToArray();
            var heap = reads.Any(node => node is SemanticExpression.ArrayElement
                || node is SemanticExpression.Call call && InlinedAccessorPurity.IsPureLoad(call)
                || node is SemanticExpression.Field field && StructuredLocalWrites.StackRoot(field) is null);
            var indices = members.Select(member => member.Index).ToHashSet();
            for (var index = first + 1; index < last; index++)
            {
                if (indices.Contains(index))
                {
                    continue;
                }

                var statement = statements[index];
                if (heap && WritesMemory(statement) && !Lifter.WritesOnlyOtherFields(statement, reads)
                    || StructuredExpressionWalk.All(statement).Any(node => roots.Any(root => Same(node, root)))
                        && (statement is not StructuredStatement.Semantic { Statement: var semantic }
                            ? true
                            : roots.Any(root => StructuredLocalWrites.Writes(semantic, node => Same(node, root)) || StructuredLocalWrites.HandsOut(semantic, root))))
                {
                    if (s_traceTemplates)
                    {
                        Console.Error.WriteLine($"[regroup] 中间的语句挡住：{StructuredDump.Render(StructuredStatementFactory.Block([statement])).Split('\n')[0]}");
                    }

                    return null;
                }
            }

            // 只有最后一次读之前的标签才会绕过整颗值那一句去读它。
            var lastRead = Enumerable.Range(0, statements.Length)
                .Where(at => at > first && members.Any(member => StructuredExpressionWalk.CountLocals(statements[at]).ContainsKey(member.Local.Id)))
                .DefaultIfEmpty(first)
                .Max();
            if (EnteredFromOutside(statements.Skip(first + 1).Take(lastRead - first))
                || members.Any(member => _mentions.GetValueOrDefault(member.Local.Id)
                    != 1 + statements.Skip(member.Index + 1).Sum(statement =>
                        StructuredExpressionWalk.CountLocals(statement).GetValueOrDefault(member.Local.Id))))
            {
                if (s_traceTemplates)
                {
                    Console.Error.WriteLine($"[regroup] 后面有标签或别处还读：{string.Join(", ", members.Select(member => $"#{member.Local.Id} 提及 {_mentions.GetValueOrDefault(member.Local.Id)}，后面 {statements.Skip(member.Index + 1).Sum(statement => StructuredExpressionWalk.CountLocals(statement).GetValueOrDefault(member.Local.Id))}"))}");
                }

                return null;
            }

            if (numbering.Allocate(members[0].Local.Id) is not { } id)
            {
                return null;
            }

            var vector = new SemanticExpression.Local(id, null, group.VectorType, evidence);
            var components = members.Select((member, slot) => (member.Local.Id, Read: (SemanticExpression)new SemanticExpression.Field(
                    group.Keys[slot], vector, false, member.Local.Type, member.Local.Evidence)))
                .ToDictionary(item => item.Id, item => item.Read);
            SemanticExpression Component(SemanticExpression expression) =>
                expression is SemanticExpression.Local local && components.TryGetValue(local.Id, out var read) ? read : expression;

            var output = new List<StructuredStatement>(statements.Length);
            for (var index = 0; index < statements.Length; index++)
            {
                if (index == first)
                {
                    output.Add(new StructuredStatement.Semantic(new SemanticStatement.Assign(vector, lifted, evidence), evidence));
                }
                else if (!indices.Contains(index))
                {
                    output.Add(StructuredExpressionMap.Map(statements[index], Component));
                }
            }

            return block with { Statements = [.. output] };
        }

        /// <summary>这段语句里的标签有从段外跳进来的（绕过了整颗值那一句）。跳出去的 goto 读不到后面的分量，不算。</summary>
        private bool EnteredFromOutside(IEnumerable<StructuredStatement> range)
        {
            var labels = new List<string>();
            var inside = new Dictionary<string, int>();
            foreach (var statement in range)
            {
                StructuredLabels.CollectLabels(statement, labels);
                StructuredLabels.CountGotos(statement, inside);
            }

            return labels.Any(label => _gotos.GetValueOrDefault(label) != inside.GetValueOrDefault(label));
        }

        private static bool Same(SemanticExpression node, SemanticExpression root) =>
            node is SemanticExpression.Local local && root is SemanticExpression.Local other && local.Id == other.Id
            || node is SemanticExpression.Parameter parameter && root is SemanticExpression.Parameter which && parameter.Index == which.Index;

        /// <summary>语句可能写内存：不是「给局部赋一个只有读与算术的值」（没有调用、分配、内建）。</summary>
        private static bool WritesMemory(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Block block => block.Statements.Any(WritesMemory),
                StructuredStatement.If { Condition: var condition, Then: var then, Else: var otherwise } =>
                    !OnlyComputes(condition) || WritesMemory(then) || otherwise is not null && WritesMemory(otherwise),
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } } => !OnlyComputes(value),
                _ => true
            };

        internal static bool OnlyComputes(SemanticExpression value) =>
            SemanticExpressionWalk.All(value).All(node => node is SemanticExpression.Constant or SemanticExpression.Local
                or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement
                || node is SemanticExpression.Binary binary && (binary.Type is TypeConstraint.Float
                    || binary.Operator is not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un"))
                || node is SemanticExpression.Unary unary && unary.Operator is not (
                    "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                    or "&" or "ref" or "out" or "byref" or "address_of" or "addressof"
                    or "*" or "deref" or "unbox" or "unbox_any" or "checked_cast" or "box")
                // 声明的占位（`float z2;` 排在分支之前）。
                || node is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default" or "ssa.select" or "cselect" }
                || node is SemanticExpression.NewObject created && KnownPureCalls.IsPure(created)
                // 先拼好的一组（`delta = center - extents`，运算符）只算值：后面的组要能越过它。
                || node is SemanticExpression.Call call && (InlinedAccessorPurity.IsPureLoad(call) || ValueFunctionTemplates.IsMath(call) || KnownPureCalls.IsPure(call) || KnownPureCalls.IsPureValueGetter(call)));
    }

    /// <summary>
    /// 一趟里按类型缓存的模板候选：向量类型自己、式子里读到的值的类型、调用方的声明类型（只给返回向量的）上的静态纯值函数。
    /// 调用方自己不算（反编译 <c>Vector3.Cross</c> 时它的体就是它自己的模板）。
    /// </summary>
    private sealed class Functions(IValueFunctionTemplates? templates, MethodKey caller)
    {
        private readonly Dictionary<TypeKey, IReadOnlyList<ValueFunctionTemplate>> _byOwner = [];

        public IEnumerable<ValueFunctionTemplate> For(IEnumerable<SemanticExpression> expressions, TypeKey? returns, bool callerOwned = true)
        {
            if (templates is null)
            {
                yield break;
            }

            var owners = new List<TypeKey>();
            void Add(TypeKey type)
            {
                if (!owners.Any(owner => TypeKey.SameDefinition(owner, type)))
                {
                    owners.Add(type);
                }
            }

            if (returns is { } result)
            {
                Add(result);
            }

            foreach (var node in expressions.SelectMany(SemanticExpressionWalk.All))
            {
                if (node.Type is TypeConstraint.ManagedValue { Type: var type })
                {
                    Add(type);
                }
            }

            if (callerOwned)
            {
                Add(caller.DeclaringType);
            }

            foreach (var owner in owners)
            {
                if (!_byOwner.TryGetValue(owner, out var list))
                {
                    _byOwner[owner] = list = templates.Functions(caller, owner);
                }

                foreach (var template in list)
                {
                    if (!(TypeKey.SameDefinition(template.Method.DeclaringType, caller.DeclaringType)
                        && template.Method.Name == caller.Name
                        && (template.Method.Token is null || caller.Token is null || template.Method.Token == caller.Token)))
                    {
                        yield return template;
                    }
                }
            }
        }
    }

    private static readonly bool s_traceTemplates = Environment.GetEnvironmentVariable("IL2CPP_TRACE_TEMPLATES") == "1";

    private sealed class Lifter(
        IInstanceFieldLookup fields,
        ITrivialConstructorLookup constructors,
        IOperatorDeclarationLookup operators,
        TypeKey context,
        Dictionary<int, SemanticExpression> aliases,
        Dictionary<int, SemanticExpression.NewObject> constructed,
        Functions functions)
    {
        private readonly Dictionary<TypeKey, (string[] Names, FieldKey[] Keys, TypeConstraint.Float Scalar)?> _layouts = [];

        private const int MaximumTerms = 8;
        private const int MaximumTermSteps = 200_000;
        private int _termSteps;

        public SemanticExpression? TryLift(SemanticExpression expression)
        {
            // 整颗值的取负（`fneg v.2s` 两条 lane 一起取反，语义层写成值类型上的一元 -）：类型自己声明了 op_UnaryNegation 时就是它。
            if (expression is SemanticExpression.Unary { Operator: "-", Operand: { Type: TypeConstraint.ManagedValue { Type: var negatedType } } negatedOperand } negated
                && negated.Type is TypeConstraint.ManagedValue { Type: var resultType }
                && TypeKey.SameDefinition(negatedType, resultType)
                && Shape(negatedType) is not null)
            {
                return Operator(negatedType, "op_UnaryNegation", [negatedOperand], [null], negated.Type, negated.Evidence);
            }

            // 对象初始化器（没写的成员是 0）：`new Matrix4x4 { m00 = …, … }` 是 Matrix4x4.Rotate 内联之后的样子，这种类型没有逐字段的构造器。
            if (expression is SemanticExpression.NewObject { Members: { IsDefault: false } members, ObjectType: var initialized, Arguments: var values } initializer
                && ValueFunctionTemplates.FloatFields(initialized, fields) is var (fieldNames, fieldScalar))
            {
                SemanticExpression Member(string name)
                {
                    var at = members.IndexOf(members.FirstOrDefault(member => member.Name == name));
                    return at >= 0 && members[at].Name == name ? values[at] : new SemanticExpression.Constant(0f, fieldScalar, initializer.Evidence);
                }

                return Template([.. fieldNames.Select(Member)], initialized, [.. fieldNames], initializer.Type, initializer.Evidence);
            }

            if (expression is not SemanticExpression.NewObject { Members.IsDefault: true, ObjectType: var type, Arguments: { Length: >= 2 } arguments } created
                || Layout(type, arguments.Length) is not { } layout)
            {
                return null;
            }

            var lifted = Vector([.. arguments], type, layout.Names, layout.Scalar, created.Type, created.Evidence);
            // 本来就写成 new T(a, b, c) 的普通构造不算：至少要收成一次运算或一颗整值。
            return lifted is SemanticExpression.NewObject ? null : lifted;
        }

        private (string[] Names, FieldKey[] Keys, TypeConstraint.Float Scalar)? Layout(TypeKey type, int arity) =>
            Shape(type) is { } found && found.Names.Length == arity ? found : null;

        /// <summary>
        /// 收得了的向量类型的布局：值类型，实例字段全是同宽的浮点（按偏移排），有一个按布局顺序逐个写它们的平凡构造器。不是这样的类型为 null。
        /// </summary>
        public (string[] Names, FieldKey[] Keys, TypeConstraint.Float Scalar)? Shape(TypeKey type)
        {
            if (_layouts.TryGetValue(type, out var known))
            {
                return known;
            }

            (string[] Names, FieldKey[] Keys, TypeConstraint.Float Scalar)? result = null;
            if (fields.ValueTypeInstanceFields(type, context) is { Length: >= 2 } layout
                && layout.All(field => field.Type is TypeConstraint.Float)
                && layout.Select(field => ((TypeConstraint.Float)field.Type).Width).Distinct().Count() == 1
                && constructors.TrivialConstructorFields(type, layout.Length) is { } assigned
                && assigned.Select(field => field.Name).SequenceEqual(layout.OrderBy(field => field.Offset).Select(field => field.Key.Name)))
            {
                var ordered = layout.OrderBy(field => field.Offset).ToArray();
                result = ([.. ordered.Select(field => field.Key.Name)], [.. ordered.Select(field => field.Key)], (TypeConstraint.Float)layout[0].Type);
            }

            _layouts[type] = result;
            return result;
        }

        /// <summary>
        /// 值读到的向量分量（收得了的向量类型的布局字段，经别名局部也算）都是同一个分量时，给出第一处读的那颗值的类型、分量号，
        /// 以及把分量名抽掉之后的骨架——同一模板的各个分量骨架相同（<c>p.y - q.y</c> 与 <c>p.x - q.x</c> 都是 <c>(Lp.# -f Lq.#)</c>）。
        /// 骨架只用来把候选分到一组，各分量是不是真的逐分量对应由 <see cref="Vector"/> 核对。
        /// </summary>
        public (TypeKey Type, TypeConstraint VectorType, int Slot, string Skeleton)? Slot(SemanticExpression value)
        {
            (TypeKey Type, TypeConstraint VectorType, int Slot)? found = null;
            var mixed = false;
            string Render(SemanticExpression expression)
            {
                switch (expression)
                {
                    case SemanticExpression.Local local when aliases.TryGetValue(local.Id, out var aliased):
                        return Render(aliased);
                    case SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var owner } vector } receiver } field
                        when Shape(owner) is { } shape && Array.IndexOf(shape.Names, field.Key.Name) is var slot and >= 0:
                        if (found is { } seen && (seen.Slot != slot || !TypeKey.SameDefinition(seen.Type, owner)))
                        {
                            mixed = true;
                        }

                        found ??= (owner, vector, slot);
                        return Render(receiver) + ":" + owner.Name + ".#";
                    case SemanticExpression.Field { Receiver: { } receiver } field:
                        return Render(receiver) + "." + field.Key.Name;
                    case SemanticExpression.Field field:
                        // 不带 token：同一字段经成对加载来的键带 token、按偏移查到的不带（FieldKey 的相等也不看它）。
                        return field.Key.DeclaringType + "::" + field.Key.Name;
                    case SemanticExpression.Local local:
                        return "L" + local.Id;
                    case SemanticExpression.Parameter parameter:
                        return "P" + parameter.Index;
                    case SemanticExpression.Constant constant:
                        return "C" + constant.Value;
                    case SemanticExpression.ArrayElement { Second: null } element:
                    {
                        var suffix = element.ExtraIndices.IsDefaultOrEmpty
                            ? string.Empty
                            : "," + string.Join(",", element.ExtraIndices.Select(Render));
                        return Render(element.Array) + "[" + Render(element.Index) + suffix + "]";
                    }
                    // 浮点加、乘可交换（交换不改按位的值）：两边按文本排好再拼，`accel * dir.z` 与 `dir.x * accel` 是同一个骨架。
                    case SemanticExpression.Binary { Operator: "+f" or "*f" } commutative:
                    {
                        var (left, right) = (Render(commutative.Left), Render(commutative.Right));
                        return string.CompareOrdinal(left, right) <= 0
                            ? "(" + left + " " + commutative.Operator + " " + right + ")"
                            : "(" + right + " " + commutative.Operator + " " + left + ")";
                    }

                    case SemanticExpression.Binary binary:
                        return "(" + Render(binary.Left) + " " + binary.Operator + " " + Render(binary.Right) + ")";
                    case SemanticExpression.Unary unary:
                        return unary.Operator + "(" + Render(unary.Operand) + ")";
                    case SemanticExpression.Call math when ValueFunctionTemplates.IsMath(math):
                        return math.Method!.Value.Name + "(" + string.Join(", ", math.Arguments.Select(Render)) + ")";
                    // 同一条件上的逐路选择（`c ? v.x : -v.x`）：条件原样算进骨架，它不读哪一路。
                    case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var chosen, var whenTrue, var whenFalse] }:
                        return "select(" + SemanticDump.Expression(chosen) + ", " + Render(whenTrue) + ", " + Render(whenFalse) + ")";
                    // 纯取值的访问器（`bounds.center`）和字段读一样：三路读的是同一颗值。
                    case SemanticExpression.Call { Receiver: { } owner, Method: { } getter } accessor when InlinedAccessorPurity.IsPureLoad(accessor):
                        return Render(owner) + "." + getter.Name;
                    default:
                        // 别的求值（调用等）各分量之间不认作相同：Lifter 也不会把它们并成一次。
                        mixed = true;
                        return "";
                }
            }

            var skeleton = Render(value);
            return !mixed && found is { } result
                ? (result.Type, result.VectorType, result.Slot, $"{result.Type.Namespace}.{result.Type.Name}:{skeleton}")
                : null;
        }

        /// <summary>
        /// 各分量 <paramref name="parts"/> 是同一个向量表达式的分量时给出它（叶子是整颗值时就是那颗值）：逐分量的运算符，
        /// 对不上时按纯值函数的模板（<see cref="Template"/>）。
        /// </summary>
        public SemanticExpression? Vector(
            SemanticExpression[] parts,
            TypeKey type,
            string[] names,
            TypeConstraint.Float scalar,
            TypeConstraint vectorType,
            EvidenceSet evidence) =>
            Componentwise(parts, type, names, scalar, vectorType, evidence) ?? Template(parts, type, names, vectorType, evidence);

        /// <summary>运算结果的一个分量写回分量上的运算（<c>(v * s).x</c> → <c>v.x * s</c>）：同一颗值的几个分量有的已经拆开、有的还连着运算符时才对得上（<c>-(v * s).x, -(v.y * s), -(v.z * s)</c>）。</summary>
        private static SemanticExpression ComponentOfOperator(SemanticExpression part) =>
            part switch
            {
                SemanticExpression.Unary { Operator: "-", Operand: var operand } negated => negated with { Operand = ComponentOfOperator(operand) },
                SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Call { Method.Name: ['o', 'p', '_', ..] } or SemanticExpression.Binary } field =>
                    SplitVectorTemporary.Project(field.Receiver, field) ?? part,
                _ => part
            };

        private SemanticExpression? Componentwise(
            SemanticExpression[] parts,
            TypeKey type,
            string[] names,
            TypeConstraint.Float scalar,
            TypeConstraint vectorType,
            EvidenceSet evidence)
        {
            // 叶子：同一颗值的对应字段（或只赋值一次、值就是那次字段读的局部）。
            parts = [.. parts.Select(Resolve).Select(ComponentOfOperator)];
            var leaves = parts;
            if (leaves.OfType<SemanticExpression.Field>().FirstOrDefault(leaf => leaf is { IsStatic: false, Receiver: not null }) is { Receiver: { } first }
                && first.Type is TypeConstraint.ManagedValue { Type: var owner }
                && TypeKey.SameDefinition(owner, type)
                && IsPure(first)
                && leaves.Select((part, slot) => part is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field
                        && field.Key.Name == names[slot]
                        && StructuralEquality.Equal(receiver, first)
                    || ComponentOf(first, slot, part, names)).All(same => same))
            {
                return first;
            }

            if (parts.All(part => part is SemanticExpression.Unary { Operator: "-" } negated && negated.Operand.Type is TypeConstraint.Float)
                && Vector([.. parts.Select(part => ((SemanticExpression.Unary)part).Operand)], type, names, scalar, vectorType, evidence) is { } operand
                && Operator(type, "op_UnaryNegation", [operand], [null], vectorType, evidence) is { } negation)
            {
                return negation;
            }

            // 同一条件的逐路选择就是整颗值上的选择。
            if (parts[0] is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, _, _] } select
                && IsPureCondition(condition)
                && parts.All(part => part is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var other, _, _] } && StructuralEquality.Equal(other, condition))
                && Vector([.. parts.Select(part => ((SemanticExpression.RuntimeIntrinsic)part).Arguments[1])], type, names, scalar, vectorType, evidence) is { } chosen
                && Vector([.. parts.Select(part => ((SemanticExpression.RuntimeIntrinsic)part).Arguments[2])], type, names, scalar, vectorType, evidence) is { } otherwise)
            {
                return select with { Arguments = [condition, chosen, otherwise], Type = vectorType };
            }

            if (parts[0] is not SemanticExpression.Binary { Operator: var op } head
                || !parts.All(part => part is SemanticExpression.Binary binary && binary.Operator == op)
                || head.Type is not TypeConstraint.Float)
            {
                return null;
            }

            // 交换律：其余分量按第一个分量摆正左右（`dir.x * accel` 与 `accel * dir.y` 是 `dir * accel` 的两个分量；浮点加、乘交换不改按位的值）。
            if (op is "+f" or "*f")
            {
                parts = [.. parts.Select(part => Oriented((SemanticExpression.Binary)part, head))];
            }

            var lefts = parts.Select(part => ((SemanticExpression.Binary)part).Left).ToArray();
            var rights = parts.Select(part => ((SemanticExpression.Binary)part).Right).ToArray();
            var left = Vector(lefts, type, names, scalar, vectorType, evidence);
            var right = Vector(rights, type, names, scalar, vectorType, evidence);
            switch (op)
            {
                case "+f" or "-f" when left is not null && right is not null:
                    return Operator(type, op == "+f" ? "op_Addition" : "op_Subtraction", [left, right], [null, null], vectorType, evidence);
                case "*f" or "/f" when left is not null && Same(rights, scalar) is { } factor:
                    return Operator(type, op == "*f" ? "op_Multiply" : "op_Division", [left, factor], [null, scalar], vectorType, evidence);
                case "*f" when right is not null && Same(lefts, scalar) is { } factor:
                    return Operator(type, "op_Multiply", [factor, right], [scalar, null], vectorType, evidence);
                default:
                    return null;
            }
        }

        /// <summary>
        /// <paramref name="part"/> 本身就是 <paramref name="owner"/> 的第 <paramref name="slot"/> 个分量，只是没有写成字段读：owner 是只赋值一次、值是构造的局部，
        /// 那一格的实参就是它（SLP 把 z 另算：<c>float z = …; v = new Vector3(a, b, z); new Vector3(v.x, v.y, z)</c>）；或者 owner 是分量已知的常量（<c>Vector3.zero</c>），分量值就是这个字面量。
        /// </summary>
        private bool ComponentOf(SemanticExpression owner, int slot, SemanticExpression part, string[] names)
        {
            if (owner is SemanticExpression.Local local
                && constructed.TryGetValue(local.Id, out var created)
                && slot < created.Arguments.Length
                && StructuralEquality.Equal(created.Arguments[slot], part))
            {
                return true;
            }

            return owner is SemanticExpression.Field constant
                && KnownPureCalls.IsConstantField(constant)
                && part is SemanticExpression.Constant { Value: float or double } literal
                && KnownVectorConstants.Component(constant.Key.DeclaringType.Name, constant.Key.Name, names[slot]) is { } known
                && Convert.ToDouble(literal.Value, System.Globalization.CultureInfo.InvariantCulture) == known;
        }

        /// <summary>
        /// 把可交换的一次运算按 <paramref name="first"/> 摆正：左边与第一个分量的左边不是同一种（骨架不同、一边读向量分量一边不读），
        /// 而右边是时，交换两边。
        /// </summary>
        private SemanticExpression Oriented(SemanticExpression.Binary part, SemanticExpression.Binary first)
        {
            string Kind(SemanticExpression operand) => Slot(operand) is { } slot ? "V" + slot.Skeleton : "S";
            var expected = Kind(first.Left);
            return Kind(part.Left) != expected && Kind(part.Right) == expected
                ? part with { Left = part.Right, Right = part.Left }
                : part;
        }

        /// <summary>
        /// 各分量恰是某个返回 <paramref name="type"/> 的纯值函数模板的各分量：写回那次调用（<c>Vector3.Cross(r, n)</c>）。
        /// 模板与式子只按交换律（<c>+f</c>、<c>*f</c> 两种顺序）逐节点比，浮点的值因此按位不变。
        /// </summary>
        private SemanticExpression? Template(SemanticExpression[] parts, TypeKey type, string[] names, TypeConstraint vectorType, EvidenceSet evidence)
        {
            foreach (var template in functions.For(parts, type))
            {
                if (template.Returns is not TypeConstraint.ManagedValue { Type: var returns }
                    || !TypeKey.SameDefinition(returns, type)
                    || !template.Names.SequenceEqual(names)
                    || Bind(template, parts, evidence) is not { } arguments)
                {
                    continue;
                }

                return Invoke(template, arguments, vectorType, evidence);
            }

            return null;
        }

        /// <summary>分量式子 <paramref name="value"/> 可能出自的返回向量的模板。</summary>
        public IEnumerable<ValueFunctionTemplate> VectorTemplates(SemanticExpression value) =>
            functions.For([value], null).Where(template => !template.Names.IsDefaultOrEmpty);

        /// <summary>浮点式子恰是某个返回标量的纯值函数模板（<c>Vector3.SqrMagnitude</c> 一类）时写回那次调用。</summary>
        public SemanticExpression? TryScalar(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.Binary { Type: TypeConstraint.Float })
            {
                return null;
            }

            if (SquareSum(expression) is { } squares)
            {
                return squares;
            }

            // 标量模板只在式子读到的值类型上找：调用方自己类型上的小标量函数会套住随手写的同形式子。
            foreach (var template in functions.For([expression], null, callerOwned: false))
            {
                if (template.Names.IsDefaultOrEmpty
                    && template.Returns is TypeConstraint.Float
                    && Bind(template, [expression], expression.Evidence) is { } arguments)
                {
                    return Invoke(template, arguments, expression.Type, expression.Evidence);
                }
            }

            return null;
        }

        /// <summary>各分量的平方和（<c>(a.x - b.x)² + dz² + (a.y - b.y)²</c>，次序、括号都不算）：各分量能提成一颗值时就是它的 <c>sqrMagnitude</c>。</summary>
        private SemanticExpression? SquareSum(SemanticExpression expression)
        {
            var addends = new List<(bool Negated, SemanticExpression Term)>();
            Addends(expression, false, addends);
            if (addends.Count is < 2 or > 4 || addends.Any(addend => addend.Negated))
            {
                return null;
            }

            var roots = new List<SemanticExpression>();
            foreach (var (_, term) in addends)
            {
                if (term is not SemanticExpression.Binary { Operator: "*f", Left: var left, Right: var right } || !SameValue(left, right))
                {
                    return null;
                }

                roots.Add(Resolve(left));
            }

            // 写回的是 Unity 向量的属性：别的类型上同名字段的平方和（四元数、Color）没有它。
            if (Slot(roots[0]) is not { Type: { Namespace: "UnityEngine", Name: "Vector2" or "Vector3" or "Vector4" } type, VectorType: var vector }
                || Shape(type) is not { Names: var names, Scalar: var scalar }
                || names.Length != roots.Count)
            {
                return null;
            }

            var parts = new SemanticExpression[names.Length];
            foreach (var root in roots)
            {
                if (Slot(root) is not { Slot: var slot, Type: var owner } || !TypeKey.SameDefinition(owner, type) || parts[slot] is not null)
                {
                    return null;
                }

                parts[slot] = root;
            }

            return DeclaresGetter(fields as IMethodDeclarationLookup, type, "get_sqrMagnitude") && Vector(parts, type, names, scalar, vector, expression.Evidence) is { } lifted
                ? new SemanticExpression.Call(new MethodKey(type, "get_sqrMagnitude"), "get_sqrMagnitude", lifted, [], CallDispatch.Direct, expression.Type, expression.Evidence)
                : null;
        }

        /// <summary>
        /// 一个分量按模板的第 <paramref name="slot"/> 个分量绑定（向量函数分组时一个局部一个局部地认）；对不上为 null。
        /// </summary>
        public ImmutableDictionary<(int Parameter, string Path), SemanticExpression>? Extend(
            ValueFunctionTemplate template,
            int slot,
            SemanticExpression part,
            ImmutableDictionary<(int Parameter, string Path), SemanticExpression> bindings)
        {
            ImmutableDictionary<(int Parameter, string Path), SemanticExpression>? result = null;
            Match(template.Components[slot], part, bindings, bound =>
            {
                result = bound;
                return true;
            });
            return result;
        }

        /// <summary>各分量都对上模板之后，按形参顺序拼出实参；拼不出（形参没用到、分量不成一颗值）为 null。</summary>
        public ImmutableArray<SemanticExpression>? Bind(
            ValueFunctionTemplate template,
            ImmutableDictionary<(int Parameter, string Path), SemanticExpression> bindings,
            EvidenceSet evidence)
        {
            var arguments = new List<SemanticExpression>();
            foreach (var parameter in template.Parameters)
            {
                if (bindings.TryGetValue((parameter.Index, ""), out var whole))
                {
                    arguments.Add(whole);
                    continue;
                }

                // 向量形参的各分量各自是一式（调用方没存成一颗值）：分量齐全时按同样的提升拼成一颗值（逐分量的运算或又一个模板）。
                if (parameter.Type is not TypeConstraint.ManagedValue { Type: var type } vector
                    || Shape(type) is not { } shape
                    || !shape.Names.All(name => bindings.ContainsKey((parameter.Index, name))))
                {
                    return null;
                }

                SemanticExpression[] components = [.. shape.Names.Select(name => bindings[(parameter.Index, name)])];
                // 全是字面量的实参就是一次构造（`Vector3.Min(v, Vector3.zero)` 代进来的 0f）；算出来的式子要真能提成一颗值才算，不然什么乘积都能套成 Vector3.Scale。
                if ((Vector(components, type, shape.Names, shape.Scalar, vector, evidence)
                    ?? (components.All(component => component is SemanticExpression.Constant)
                        ? new SemanticExpression.NewObject(type, [.. components], vector, evidence)
                        : null)) is not { } lifted)
                {
                    return null;
                }

                arguments.Add(lifted);
            }

            return [.. arguments];
        }

        private ImmutableArray<SemanticExpression>? Bind(ValueFunctionTemplate template, SemanticExpression[] parts, EvidenceSet evidence)
        {
            ImmutableArray<SemanticExpression>? result = null;
            var deepest = -1;
            bool Next(int slot, ImmutableDictionary<(int Parameter, string Path), SemanticExpression> bindings)
            {
                deepest = Math.Max(deepest, slot);
                return slot == parts.Length
                    ? (result = Bind(template, bindings, evidence)) is not null
                    : Match(template.Components[slot], parts[slot], bindings, bound => Next(slot + 1, bound));
            }

            Next(0, ImmutableDictionary<(int Parameter, string Path), SemanticExpression>.Empty);
            if (s_traceTemplates && result is null && deepest >= 1)
            {
                Console.Error.WriteLine($"[template] {template.Method.Name}: 分量 {deepest}/{parts.Length} 对不上：{(deepest < parts.Length ? SemanticDump.Expression(parts[deepest]) : "实参拼不出")}");
            }

            return result;
        }

        public static SemanticExpression.Call Invoke(
            ValueFunctionTemplate template,
            ImmutableArray<SemanticExpression> arguments,
            TypeConstraint type,
            EvidenceSet evidence)
        {
            // 实例方法的接收者排在形参表最前（序号 -1）。
            var instance = template.Parameters is [{ Index: -1 }, ..];
            return new(
                template.Method,
                template.Method.Name,
                instance ? arguments[0] : null,
                instance ? arguments.RemoveAt(0) : arguments,
                CallDispatch.Direct,
                type,
                evidence,
                [.. template.Parameters.Where(parameter => parameter.Index >= 0).Select(parameter => parameter.Type)]);
        }

        /// <summary>
        /// 模板节点与式子按交换律比，成功时把绑定交给 <paramref name="then"/>（它失败就回溯换另一种顺序）。
        /// 形参的叶子：标量形参绑到一颗纯值；向量形参的字段 <c>p.y</c> 遇到同名字段的读 <c>R.y</c> 时整颗绑到 R（之后同一形参的别的字段
        /// 必须读同一颗 R），遇到算出来的式子时按分量各自绑一式，最后再拼（<see cref="Bind(ValueFunctionTemplate, ImmutableDictionary{ValueTuple{int, string}, SemanticExpression}, EvidenceSet)"/>）。
        /// </summary>
        private bool Match(
            SemanticExpression pattern,
            SemanticExpression value,
            ImmutableDictionary<(int Parameter, string Path), SemanticExpression> bindings,
            Func<ImmutableDictionary<(int Parameter, string Path), SemanticExpression>, bool> then)
        {
            value = Resolve(value);
            if (Leaf(pattern) is var (parameter, path))
            {
                return IsPure(value) && Assign(parameter, path, value, bindings) is { } bound && then(bound);
            }

            // 加减、乘按项比：顺序和括号是 SLP / 重结合留下的，不是值的一部分。项数对不上（叶子绑的是算出来的一段）再按结构比。
            if (pattern is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" } && MatchTerms(pattern, value, bindings, then))
            {
                return true;
            }

            switch (pattern)
            {
                case SemanticExpression.Binary binary when value is SemanticExpression.Binary other && other.Operator == binary.Operator:
                    return Match(binary.Left, other.Left, bindings, left => Match(binary.Right, other.Right, left, then))
                        || binary.Operator is "+f" or "*f"
                            && Match(binary.Left, other.Right, bindings, left => Match(binary.Right, other.Left, left, then));
                case SemanticExpression.Unary { Operator: "-" } unary when value is SemanticExpression.Unary { Operator: "-" } negated:
                    return Match(unary.Operand, negated.Operand, bindings, then);
                case SemanticExpression.Constant when value is SemanticExpression.Constant && StructuralEquality.Equal(pattern, value):
                    return then(bindings);
                case SemanticExpression.Call { Method: { } method, Arguments: var expected } when value is SemanticExpression.Call { Method: { } other, Arguments: var actual }
                    && ValueFunctionTemplates.IsMath((SemanticExpression.Call)pattern)
                    && ValueFunctionTemplates.IsMath((SemanticExpression.Call)value)
                    && method.Name == other.Name
                    && expected.Length == actual.Length:
                    // Min / Max 的两个操作数怎么摆只差在 NaN 和 ±0 上，选择折回调用时也没保住（`fcsel s1, s1, s4, mi` 折成 Min(s4, s1)）。
                    return MatchEach(expected, actual, 0, bindings, then)
                        || method.Name is "Min" or "Max" && expected.Length == 2 && MatchEach([expected[1], expected[0]], actual, 0, bindings, then);
                default:
                    return false;
            }
        }

        /// <summary>
        /// 两边摊平成带符号的加项（或乘项），项数相同时逐项配对，配不上换一项（回溯）。局部代它的值之后一起摊平（<c>num6 - num8</c>，<c>num6 = y * z + (x * w + w * x)</c>）。
        /// 配对的总次数有上限：一趟里失败的匹配不能把排列都试一遍。
        /// </summary>
        private bool MatchTerms(
            SemanticExpression pattern,
            SemanticExpression value,
            ImmutableDictionary<(int Parameter, string Path), SemanticExpression> bindings,
            Func<ImmutableDictionary<(int Parameter, string Path), SemanticExpression>, bool> then)
        {
            if (_termSteps > MaximumTermSteps)
            {
                return false;
            }

            if (pattern is SemanticExpression.Binary { Operator: "*f" })
            {
                var (wantedFactors, actualFactors) = (new List<SemanticExpression>(), new List<SemanticExpression>());
                var (wantedSign, actualSign) = (Factors(pattern, false, wantedFactors), Factors(value, false, actualFactors));
                return wantedFactors.Count > 2
                    && wantedSign == actualSign
                    && wantedFactors.Count == actualFactors.Count
                    && wantedFactors.Count <= MaximumTerms
                    && MatchEachTerm(wantedFactors, actualFactors, 0, 0, bindings, then);
            }

            var (wanted, actual) = (new List<(bool Negated, SemanticExpression Term)>(), new List<(bool Negated, SemanticExpression Term)>());
            Addends(pattern, false, wanted);
            Addends(value, false, actual);
            return wanted.Count == actual.Count
                && wanted.Count <= MaximumTerms
                && MatchEachAddend(wanted, actual, 0, 0, bindings, then);
        }

        private bool MatchEachAddend(
            List<(bool Negated, SemanticExpression Term)> wanted,
            List<(bool Negated, SemanticExpression Term)> actual,
            int at,
            int used,
            ImmutableDictionary<(int Parameter, string Path), SemanticExpression> bindings,
            Func<ImmutableDictionary<(int Parameter, string Path), SemanticExpression>, bool> then)
        {
            if (at == wanted.Count)
            {
                return then(bindings);
            }

            for (var index = 0; index < actual.Count; index++)
            {
                if ((used & (1 << index)) == 0
                    && actual[index].Negated == wanted[at].Negated
                    && ++_termSteps <= MaximumTermSteps
                    && Match(wanted[at].Term, actual[index].Term, bindings, bound => MatchEachAddend(wanted, actual, at + 1, used | (1 << index), bound, then)))
                {
                    return true;
                }
            }

            return false;
        }

        private bool MatchEachTerm(
            List<SemanticExpression> wanted,
            List<SemanticExpression> actual,
            int at,
            int used,
            ImmutableDictionary<(int Parameter, string Path), SemanticExpression> bindings,
            Func<ImmutableDictionary<(int Parameter, string Path), SemanticExpression>, bool> then)
        {
            if (at == wanted.Count)
            {
                return then(bindings);
            }

            for (var index = 0; index < actual.Count; index++)
            {
                if ((used & (1 << index)) == 0
                    && ++_termSteps <= MaximumTermSteps
                    && Match(wanted[at], actual[index], bindings, bound => MatchEachTerm(wanted, actual, at + 1, used | (1 << index), bound, then)))
                {
                    return true;
                }
            }

            return false;
        }

        private void Addends(SemanticExpression expression, bool negated, List<(bool Negated, SemanticExpression Term)> into)
        {
            var value = Resolve(expression);
            switch (value)
            {
                case SemanticExpression.Binary { Operator: "+f" } sum:
                    Addends(sum.Left, negated, into);
                    Addends(sum.Right, negated, into);
                    break;
                case SemanticExpression.Binary { Operator: "-f" } difference:
                    Addends(difference.Left, negated, into);
                    Addends(difference.Right, !negated, into);
                    break;
                case SemanticExpression.Unary { Operator: "-", Operand: var operand }:
                    Addends(operand, !negated, into);
                    break;
                case SemanticExpression.Binary { Operator: "*f" } product:
                {
                    // 积里的负号提到项上（`(-x) * y`、`x * -2f`）：模板里写在哪一处都一样。
                    var factors = new List<SemanticExpression>();
                    if (Factors(product, false, factors))
                    {
                        into.Add((!negated, factors.Skip(1).Aggregate(factors[0], (left, right) => new SemanticExpression.Binary("*f", left, right, left.Type, left.Evidence))));
                    }
                    else
                    {
                        into.Add((negated, product));
                    }

                    break;
                }

                default:
                    into.Add((negated, value));
                    break;
            }
        }

        /// <summary>摊平成乘项，返回总的负号。</summary>
        private bool Factors(SemanticExpression expression, bool negated, List<SemanticExpression> into)
        {
            var value = Resolve(expression);
            switch (value)
            {
                case SemanticExpression.Binary { Operator: "*f" } product:
                    return Factors(product.Right, Factors(product.Left, negated, into), into);
                case SemanticExpression.Unary { Operator: "-", Operand: var operand }:
                    return Factors(operand, !negated, into);
                case SemanticExpression.Constant { Value: float number } constant when number < 0:
                    into.Add(constant with { Value = -number });
                    return !negated;
                default:
                    into.Add(value);
                    return negated;
            }
        }

        private bool MatchEach(
            ImmutableArray<SemanticExpression> patterns,
            ImmutableArray<SemanticExpression> values,
            int at,
            ImmutableDictionary<(int Parameter, string Path), SemanticExpression> bindings,
            Func<ImmutableDictionary<(int Parameter, string Path), SemanticExpression>, bool> then) =>
            at == patterns.Length
                ? then(bindings)
                : Match(patterns[at], values[at], bindings, bound => MatchEach(patterns, values, at + 1, bound, then));

        /// <summary>形参的叶子：形参本身（路径为空）或它的逐层字段（<c>m.m00</c> → "m00"）。</summary>
        private static (int Parameter, string Path)? Leaf(SemanticExpression pattern)
        {
            var names = new List<string>();
            var current = pattern;
            while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
            {
                names.Insert(0, field.Key.Name);
                current = receiver;
            }

            return current is SemanticExpression.Parameter parameter ? (parameter.Index, string.Join(".", names)) : null;
        }

        private ImmutableDictionary<(int Parameter, string Path), SemanticExpression>? Assign(
            int parameter,
            string path,
            SemanticExpression value,
            ImmutableDictionary<(int Parameter, string Path), SemanticExpression> bindings)
        {
            if (path.Length == 0)
            {
                return !bindings.TryGetValue((parameter, ""), out var scalar) ? bindings.Add((parameter, ""), value)
                    : SameValue(scalar, value) ? bindings : null;
            }

            var components = bindings.Keys.Any(key => key.Parameter == parameter && key.Path.Length > 0);
            if (!components && Owner(value, path) is { } owner)
            {
                return !bindings.TryGetValue((parameter, ""), out var whole) ? bindings.Add((parameter, ""), owner)
                    : StructuralEquality.Equal(whole, owner) ? bindings : null;
            }

            // 别的向量的另一个分量（<c>p.y</c> 处读到 <c>n.z</c>）不当这一格的值：那多半是交换律的另一种顺序，回溯去试它。
            // 矩阵这种没有逐字段构造器的类型也一样（<c>m.m03</c> 处读到 <c>m.m13</c>：这是下一个分量，不是这个分量的实参）。
            if (bindings.ContainsKey((parameter, ""))
                || value is SemanticExpression.Field { IsStatic: false, Receiver.Type: TypeConstraint.ManagedValue { Type: var vector } } read
                    && (Shape(vector) is { } shape && shape.Names.Contains(read.Key.Name)
                        || fields.ValueTypeInstanceFields(vector, context)?.Any(field => field.Key.Name == path[(path.LastIndexOf('.') + 1)..]) == true))
            {
                return null;
            }

            return !bindings.TryGetValue((parameter, path), out var bound) ? bindings.Add((parameter, path), value)
                : SameValue(bound, value) ? bindings : null;
        }

        /// <summary>同一颗算出来的值：SLP 换着操作数顺序算两遍（<c>w * z + z * w</c>、<c>z * w + w * z</c>）也算。</summary>
        public bool SameValue(SemanticExpression left, SemanticExpression right) =>
            StructuralEquality.Equal(left, right) || FloatPolynomial.Same(left, right, Resolve);

        /// <summary><paramref name="value"/> 是某颗值沿 <paramref name="path"/> 的字段读时给出那颗值。</summary>
        private static SemanticExpression? Owner(SemanticExpression value, string path)
        {
            var current = value;
            foreach (var name in path.Split('.').Reverse())
            {
                if (current is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field || field.Key.Name != name)
                {
                    return null;
                }

                current = receiver;
            }

            return current.Type is TypeConstraint.ManagedValue && IsPure(current) ? current : null;
        }

        private SemanticExpression Resolve(SemanticExpression part) =>
            part is SemanticExpression.Local local && aliases.TryGetValue(local.Id, out var aliased) ? aliased : part;

        private SemanticExpression.Call? Operator(
            TypeKey type,
            string name,
            SemanticExpression[] arguments,
            TypeConstraint.Float?[] operands,
            TypeConstraint vectorType,
            EvidenceSet evidence) =>
            operators.DeclaresOperator(type, name, operands)
                ? new SemanticExpression.Call(
                    new MethodKey(type, name),
                    name,
                    null,
                    [.. arguments],
                    CallDispatch.Direct,
                    vectorType,
                    evidence,
                    [.. operands.Select(operand => (TypeConstraint?)operand ?? vectorType)])
                : null;

        /// <summary>各分量上完全相同、没有副作用的标量。</summary>
        private static SemanticExpression? Same(SemanticExpression[] parts, TypeConstraint.Float scalar) =>
            parts[0].Type is TypeConstraint.Float { Width: var width }
            && width == scalar.Width
            && IsPure(parts[0])
            && parts.Skip(1).All(part => StructuralEquality.Equal(part, parts[0]))
                ? parts[0]
                : null;

        /// <summary>
        /// 夹在窗口里的一句字段写（<c>_moveStep = d;</c> 排在 <c>_curPos.x + …</c> 与 <c>_curPos.y + …</c> 之间）：写的字段不是窗口的值读的，值本身也没有调用，就挡不住它们挪过去。
        /// 不同的字段不是同一块存储（显式布局的联合不在此列，这些值读的都是向量类型的分量与标量字段）。
        /// </summary>
        internal static bool WritesOnlyOtherFields(StructuredStatement statement, SemanticExpression[] reads) =>
            statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Field written, Value: var value } }
            && !reads.Any(node => node is SemanticExpression.ArrayElement or SemanticExpression.Call { Receiver: not null })
            && !reads.OfType<SemanticExpression.Field>().Any(read => read.Key.Name == written.Key.Name)
            && IsSideEffectFree(value)
            && (written.Receiver is null || IsSideEffectFree(written.Receiver));

        internal static bool IsSideEffectFree(SemanticExpression expression) => IsPure(expression);

        private static bool IsPureCondition(SemanticExpression condition) =>
            condition switch
            {
                SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" or "==" or "!=" } compared =>
                    IsPure(compared.Left) && IsPure(compared.Right),
                SemanticExpression.Binary { Operator: "&&" or "||" } both => IsPureCondition(both.Left) && IsPureCondition(both.Right),
                SemanticExpression.Unary { Operator: "!" } negated => IsPureCondition(negated.Operand),
                _ => IsPure(condition)
            };

        /// <summary>没有副作用、多求值一次少求值一次都一样的值：字面量、局部、形参、字段读、纯取值访问器、下标简单的数组元素，以及它们的运算。</summary>
        private static bool IsPure(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Field field => field.Receiver is null || IsPure(field.Receiver),
                SemanticExpression.Call math when ValueFunctionTemplates.IsMath(math) => math.Arguments.All(IsPure),
                SemanticExpression.Call call => InlinedAccessorPurity.IsPureLoad(call) && IsPure(call.Receiver!),
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] } =>
                    IsPureCondition(condition) && IsPure(whenTrue) && IsPure(whenFalse),
                SemanticExpression.ArrayElement { Second: null } element => IsPure(element.Array)
                    && element.Index is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                    && (element.ExtraIndices.IsDefaultOrEmpty
                        || element.ExtraIndices.All(idx => idx is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant)),
                SemanticExpression.Unary unary => unary.Operator is "-" && IsPure(unary.Operand),
                SemanticExpression.Binary binary => binary.Operator is "+f" or "-f" or "*f" or "/f" && IsPure(binary.Left) && IsPure(binary.Right),
                _ => false
            };
    }
}
