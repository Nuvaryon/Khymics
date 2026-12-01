using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RegisterLaneReturnFieldFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 被调方按 AAPCS64 用 <c>x0</c>/<c>x1</c> 返回 9–16 字节的值类型时，clang 把各字段拼进
/// 两个寄存器：<c>mov w0, wS; bfi x0, xI, #32, #32; mov w1, wC</c>。降层出来是
/// <c>return insert.register_lane(insert.register_lane(Default(T), 0, arm64.bfi(S, I, 32, 32)), 1, C)</c>。
/// 源码里那是按字段构造一个 T。
///
/// 这里按 metadata 的字段偏移把每个 lane 拆回字段：lane k 的字节 [8k, 8k+8) 里，
/// <c>bfi</c> 插进去的那段是偏移 <c>8k + lsb/8</c> 的字段，剩下的低字节是被插之前的值；
/// 没有 <c>bfi</c> 的 lane 整颗就是偏移 8k 的字段（32 位值写进 <c>wN</c> 时高半是零，
/// 对应偏移 8k+4 的字段保持 default）。拆成
/// <c>T tmp = default; tmp.a = S; tmp.b = I; tmp.c = C; return tmp;</c>。
/// 任一字节段对不上字段（偏移没有字段、宽度不符、字段布局算不出）就整个不动，
/// 保留 lane 链而不是猜一个字段。
///
/// 另外：<c>t = new T(...); return insert.register_lane(Default(T), …)</c>
/// 是把刚构造好的 T 再按两寄存器 ABI 打包。源码就是 <c>t</c>。外层方法返回
/// <c>List&lt;T&gt;</c> 时，这种打包常在 lambda 体里，不能只看方法返回类型。
///
/// 同一形状不只出现在 <c>new T</c>：<c>T t = default; TryParse(out t)</c>、字段写入、
/// 以及 insert 链里唯一出现的 T 局部（<c>guid.GetHashCode()</c> / <c>guid._b</c>）
/// 都是「已经有一颗 T，再按 x0/x1 打包」。源码仍是那颗局部。
/// 1–8 字节的非 HFA 走同一个通用寄存器：<c>bfi</c>/<c>bfxil</c>/<c>&lt;&lt; 8k</c>
/// 按字节拼进 <c>w0</c>。源码是按字段写一颗 T（Color32 的 r/g/b/a）。
/// 与 Unity / metadata 版本无关：这是 ARM64 后端对值类型返回的常规降低。
/// </summary>
public static class RegisterLaneReturnFieldFolding
{
    private const string BitfieldInsert = "arm64.bfi";
    private const string BitfieldExtractInsert = "arm64.bfxil";

    public static RegisterLaneReturnFieldFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IAbiLayoutClassifier? abi)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;
        var next = lookup is null || abi is null ? method : FoldConstructedLanes(method, new PackProof(lookup, abi, method.Method.DeclaringType), ref folded);
        if (lookup is not null
            && abi is not null
            && TryValueReturnOwner(next.ReturnType, out var owner, out var returnType))
        {
            var layout = abi.TryClassifyValueTypeReturn(returnType);
            if (ValueTypeAbiLayout.IsTwoRegisterAggregate(layout))
            {
                next = FoldReturnLanes(next, owner, returnType, lookup, abi, ref folded);
            }
            else if (ValueTypeAbiLayout.IsSingleRegisterInteger(layout))
            {
                next = FoldByteFieldExtracts(next, lookup, abi, ref folded);
                next = FoldSingleRegisterBitfields(
                    next,
                    owner,
                    returnType,
                    lookup,
                    abi,
                    ref folded);
            }
        }

        if (lookup is not null && abi is not null)
        {
            next = FoldEmbeddedLanes(next, lookup, abi, ref folded);
        }

        return folded == 0
            ? new RegisterLaneReturnFieldFoldingResult(method, 0)
            : new RegisterLaneReturnFieldFoldingResult(next, folded);
    }

    /// <summary>
    /// 两寄存器值（9–16 字节的非 HFA 值类型）的 lane 链不只出现在 return：交给调用的实参（UniTask.Never 把 <c>UniTask&lt;AsyncUnit&gt;</c> 拼进 x0 / x1
    /// 交给 <c>op_Implicit</c>）、赋给局部时一样是按字段构造一颗 T。种子 <c>Default(T)</c> 说出 T；各格的值没有副作用（局部 / 形参 / 常量）时
    /// 提到这句之前构造成临时量（<see cref="ConstructFromLanes"/>，和 return 那条同一套拆法），原处换成它。拆不出字段就不动。
    /// 字段里存着内部引用的 ref struct（<c>Span&lt;T&gt;</c> / <c>ReadOnlySpan&lt;T&gt;</c> 的 <c>ByReference&lt;T&gt; _pointer</c>）不拆：源码只能经它自己的
    /// 构造 / 转换得到，逐字段写（<c>span._pointer._value = …</c>）不是合法 C#；链留给后面认 lane 链的趟——反内联按被调方的体比对，
    /// 两边都得是链（g2 PopShaderEffectManager.LateUpdate 的 <c>GeometryUtility.TestPlanesAABB(frustumPlanes, bounds)</c>，拆了就收不回去）。
    /// </summary>
    private static SemanticMethod FoldEmbeddedLanes(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        SemanticValueStability? stability = null;
        var nextLocal = NextLocalId(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var output = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 4);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var current = statement;
                foreach (var chain in SemanticExpressionWalk.All(statement)
                             .OfType<SemanticExpression.RuntimeIntrinsic>()
                             .Where(item => item.Name == RegisterLanes.Insert)
                             .ToList())
                {
                    // 只收最外层那一节（里面的几节是它的种子）；return 的整颗由 FoldReturnLanes 收。
                    if (!SemanticExpressionWalk.All(current).Any(item => ReferenceEquals(item, chain))
                        || current is SemanticStatement.Return { Value: var returned } && ReferenceEquals(returned, chain)
                        || SemanticExpressionWalk.All(current).OfType<SemanticExpression.RuntimeIntrinsic>()
                            .Any(outer => outer.Name == RegisterLanes.Insert && !ReferenceEquals(outer, chain) && outer.Arguments.Length > 0 && ReferenceEquals(outer.Arguments[0], chain))
                        || LaneSeedType(chain) is not { } type
                        || !ValueTypeAbiLayout.IsTwoRegisterAggregate(abi.TryClassifyValueTypeReturn(type))
                        || !TryLanes(chain, type, out var lanes))
                    {
                        continue;
                    }

                    // 两格正是同一颗 T 的第 0、1 个寄存器字（`ldp x8, x1, [拆箱出来的地址]` 原样交给按值收 T 的调用）：实参就是那颗值，
                    // 不是「按字段再造一颗」。按字段拆会写出源码写不了的私有字段赋值（`t._dateTime = v._dateTime; t._offsetMinutes = …`，
                    // Json.NET 里 DateTimeOffset 十几处）。经局部看穿时只用在这一句上重算仍是同一颗值、又不带调用的定义。
                    var here = (stability ??= new SemanticValueStability(method)).CopyableDefinitionsAt(definitions, block.Id, index);
                    if (s_traceLanePair)
                    {
                        string Show(SemanticExpression? lane) =>
                            lane is null
                                ? "null"
                                : SemanticDump.Expression(lane) + (lane is SemanticExpression.Local local
                                    ? " := " + (here.TryGetValue(local.Id, out var defined) ? SemanticDump.Expression(defined) : definitions.ContainsKey(local.Id) ? "(这一句上不稳)" : "(多处赋值)")
                                    : "");
                        Console.Error.WriteLine($"[lane-pair] {method.Method} B{block.Id}[{index}] T={type.Type.Name} low={Show(lanes[0])} high={Show(lanes[1])}");
                    }

                    if (lanes[0] is { } low
                        && lanes[1] is { } high
                        && RegisterValueConstructionFolding.WholeOfLanePair(low, high, type.Type, lookup, method.Method.DeclaringType, here) is { } whole
                        && AsWhole(whole, type, here) is { } value)
                    {
                        current = SemanticExpressionRewrite.Statement(current, node => ReferenceEquals(node, chain) ? value : node);
                        changed = true;
                        folded++;
                        continue;
                    }

                    if (HoldsInteriorReference(type.Type, lookup, method.Method.DeclaringType)
                        || lanes.Any(lane => lane is not null and not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant))
                        // 一格定成整颗值类型（约定 x0 = V 记整颗 V）时，那一格只是 V 的头 8 字节，而这颗 V 可以是汇合出来的：
                        // 一路是查到的整颗 CurrencyNode、另一路只是头字段 currency（AnyRPG AddCurrency）。按字面拆成 `t.currency = x.currency`
                        // 就把另一路的引用当成了整颗（`(CurrencyNode)(object)currency`，静默错码）。这种格留给按来路拆的
                        // JoinedRegisterLaneFolding 与认整颗的 RegisterValueConstructionFolding。
                        || lanes.Any(lane => lane?.Type is TypeConstraint.ManagedValue))
                    {
                        continue;
                    }

                    var temporary = new SemanticExpression.Local(nextLocal++, null, type, chain.Evidence);
                    var zero = new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Unknown, chain.Evidence), chain.Evidence);
                    if (ConstructFromLanes(lanes[0] ?? zero, lanes[1] ?? zero, temporary, type, method.Method.DeclaringType, definitions, lookup, abi, chain.Evidence) is not { } construction)
                    {
                        continue;
                    }

                    output.AddRange(construction);
                    current = SemanticExpressionRewrite.Statement(current, node => ReferenceEquals(node, chain) ? temporary : node);
                    changed = true;
                    folded++;
                }

                output.Add(current);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, output.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static readonly bool s_traceLanePair = Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANEPAIR") == "1";

    /// <summary>
    /// 两格都是它的那颗值，写成 <paramref name="type"/> 的一个式子：本来就定成 T 的原样。局部的这一处出现还带着降层给 <c>ldp</c> 令牌的占位类型时，
    /// 看它在这一句上的定义：定义是一颗 T（拆箱、T 的字段 / 元素读）才按 T 写。两格只是凑巧挨着的两个 8 字节（一条 <c>ldp</c> 读出对象上相邻的两个引用字段，
    /// 拿去当 <c>new Pair(o.a, o.b)</c> 的两格）时那 16 个字节在源码里不是一颗 T 的位置，留给按字段拆的那条路。
    /// </summary>
    private static SemanticExpression? AsWhole(SemanticExpression whole, TypeConstraint.ManagedValue type, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        whole.Type is TypeConstraint.ManagedValue { Type: var held }
            ? TypeKey.SameDefinition(held, type.Type) ? whole : null
            : whole is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined)
                && defined.Type is TypeConstraint.ManagedValue { Type: var definedAs }
                && TypeKey.SameDefinition(definedAs, type.Type)
                    ? local with { Type = type }
                    : null;

    /// <summary>值类型的字段里有内部引用：<c>ByReference&lt;T&gt;</c>、托管 / 原生指针。</summary>
    private static bool HoldsInteriorReference(TypeKey type, IInstanceFieldLookup lookup, TypeKey context) =>
        lookup.ValueTypeInstanceFields(type, context) is { } fields
        && fields.Any(field => field.Type is TypeConstraint.NativePointer or TypeConstraint.ManagedByRef
            || field.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "ByReference`1" } });

    /// <summary>lane 链最里面的种子（<c>Default(T)</c> / <c>Uninitialized(T)</c>）的值类型。</summary>
    private static TypeConstraint.ManagedValue? LaneSeedType(SemanticExpression chain)
    {
        var current = chain;
        while (current is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Insert, Arguments: [var aggregate, ..] })
        {
            current = aggregate;
        }

        return current is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.Length: 0, Type: TypeConstraint.ManagedValue managed }
            ? managed
            : null;
    }

    /// <summary>
    /// 同一语句列表里刚写过一颗 T（<c>new</c> / default / 字段 / out），
    /// 或 insert 链里只提到这一颗 T，随后的
    /// <c>insert.register_lane(Default(T), …)</c> 可能就是那颗 t 的 ABI 打包——「刚写过」「只提到」只给出候选，
    /// 要两格的字节确实是它的才换（<see cref="PackProof"/>）：候选自己的第 0、1 格，逐字段拆出来全是它的同名字段，
    /// 或候选是刚 <c>new T(实参)</c> 出来的、两格按字段拆出来正是那几个实参。对不上的链留给后面按字段拆 / 按来路拼的趟。
    /// </summary>
    private static SemanticMethod FoldConstructedLanes(SemanticMethod method, PackProof proof, ref int folded)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        var laneLocals = LaneReadLocals(method.Blocks.SelectMany(block => block.Statements));
        proof = proof with { Definitions = SemanticDefinitions.Collect(method) };
        foreach (var block in method.Blocks)
        {
            var statements = RewriteStatementList(block.Statements, laneLocals, proof, ref folded);
            if (!statements.Equals(block.Statements))
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements,
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 赋值过一格读（<c>load.compound_part</c> / <c>load.register_lane</c>）的局部：哪怕类型定成了 T，那条来路上它只装着一格，
    /// 不是一颗 T（g2 Extensions.ToBigInteger 汇合到 return 的 x0，一条来路是 <c>ldp</c> 读出的第 0 格）。
    /// 赋值过别的类的引用的也一样：两寄存器返回的 x0 在一条来路上是调用交回的整颗 T、另一条来路上只是 T 的第 0 格里那个对象
    /// （bd UniTask.FromException：<c>x0 = new ExceptionResultSource(ex)</c> 对 <c>x0 = FromCanceled(…)</c>），并成一个局部、类型跟着定成 T，
    /// 那条来路上它仍然只是一格。
    /// </summary>
    private static HashSet<int> LaneReadLocals(IEnumerable<SemanticStatement> statements) =>
        [.. statements
            .OfType<SemanticStatement.Assign>()
            .Where(assign => IsLaneRead(assign.Value) || IsReferenceOfAnotherType(assign))
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)];

    /// <summary>值类型局部被赋成一个别的类型的引用：那是它的一格（8 字节的对象指针），不是整颗值。</summary>
    private static bool IsReferenceOfAnotherType(SemanticStatement.Assign assign) =>
        assign.Target is SemanticExpression.Local target
        && TryManagedValue(target.Type, out var own)
        && assign.Value.Type is TypeConstraint.ManagedReference { Type: { } assigned }
        && !TypeKey.SameDefinition(assigned, own);

    private static bool IsLaneRead(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or RegisterLanes.Load };

    private static ImmutableArray<SemanticStatement> RewriteStatementList(
        ImmutableArray<SemanticStatement> statements,
        IReadOnlySet<int> laneLocals,
        PackProof proof,
        ref int folded)
    {
        SemanticExpression? constructed = null;
        TypeKey? constructedType = null;
        SemanticExpression.NewObject? constructedBy = null;
        var changed = false;
        var output = ImmutableArray.CreateBuilder<SemanticStatement>(statements.Length);
        foreach (var statement in statements)
        {
            var current = RewriteNestedLambdas(statement, proof, ref folded);
            changed |= !ReferenceEquals(current, statement);

            if (TryReplacePackedReturn(current, constructed, constructedType, constructedBy, laneLocals, proof) is { } replaced)
            {
                output.Add(replaced);
                constructed = null;
                constructedType = null;
                constructedBy = null;
                changed = true;
                folded++;
                continue;
            }

            if (TryRememberWrittenValue(current, out var written, out var writtenType))
            {
                constructed = written;
                constructedType = writtenType;
                constructedBy = current is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.NewObject created } ? created : null;
            }

            output.Add(current);
        }

        return changed ? output.ToImmutable() : statements;
    }

    private static SemanticStatement RewriteNestedLambdas(
        SemanticStatement statement,
        PackProof proof,
        ref int folded)
    {
        var count = folded;
        var next = SemanticExpressionRewrite.Statement(
            statement,
            expression =>
            {
                if (expression is not SemanticExpression.Lambda lambda)
                {
                    return expression;
                }

                return RewriteLambda(lambda, proof, ref count);
            });
        folded = count;
        return next;
    }

    private static SemanticExpression.Lambda RewriteLambda(
        SemanticExpression.Lambda lambda,
        PackProof proof,
        ref int folded)
    {
        var changed = false;
        var body = lambda.Body;
        if (!body.IsDefaultOrEmpty)
        {
            // 直线体里的局部各自只在体里定义：按体自己的单赋值看。
            var rewritten = RewriteStatementList(body, LaneReadLocals(body), proof with { Definitions = StraightLineDefinitions(body) }, ref folded);
            if (!rewritten.Equals(body))
            {
                body = rewritten;
                changed = true;
            }
        }

        var graph = lambda.Graph;
        if (graph is not null)
        {
            var next = FoldConstructedLanes(graph, proof, ref folded);
            if (!ReferenceEquals(next, graph))
            {
                graph = next;
                changed = true;
            }
        }

        return changed ? lambda with { Body = body, Graph = graph } : lambda;
    }

    /// <summary>一段直线语句里只赋值一次的局部和它的定义。</summary>
    private static Dictionary<int, SemanticExpression> StraightLineDefinitions(ImmutableArray<SemanticStatement> statements) =>
        statements
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.Single().Value);

    /// <summary>判一条 lane 链是不是某颗值的两寄存器打包要用到的事实：布局、ABI、所在方法、单赋值定义表。</summary>
    private sealed record PackProof(IInstanceFieldLookup Lookup, IAbiLayoutClassifier Abi, TypeKey Context)
    {
        public IReadOnlyDictionary<int, SemanticExpression> Definitions { get; init; } = new Dictionary<int, SemanticExpression>();

        /// <summary>
        /// <paramref name="chain"/> 的两格就是 <paramref name="candidate"/> 的字节：
        /// 两格按字面是它的第 0、1 格；或逐字段拆出来每一段都是它的同名字段；
        /// 或它是 <paramref name="constructedBy"/> 刚构造出来的、两格按字段拆出来正是那几个实参（同一组值再拼一遍，就是那颗值）。
        /// </summary>
        public bool Holds(SemanticExpression chain, SemanticExpression candidate, TypeKey type, SemanticExpression.NewObject? constructedBy)
        {
            if (!TryLanes(chain, new TypeConstraint.ManagedValue(type, chain.Evidence), out var lanes))
            {
                return false;
            }

            if (lanes[0] is { } low
                && lanes[1] is { } high
                && RegisterValueConstructionFolding.WholeOfLanePair(low, high, type, Lookup, Context) is { } whole
                && SameReceiver(whole, candidate))
            {
                return true;
            }

            if (!TryFieldAssignments(lanes, type, Context, Definitions, Lookup, Abi, out var pieces))
            {
                return false;
            }

            if (TryCopyThrough(pieces, Definitions, type) is { } source && SameReceiver(source, candidate))
            {
                return true;
            }

            if (constructedBy is not { Members.IsDefaultOrEmpty: true, CollectionItems.IsDefaultOrEmpty: true } created
                || created.Arguments.Length != pieces.Count)
            {
                return false;
            }

            var ordered = pieces.OrderBy(piece => piece.Offset).ToList();
            for (var index = 0; index < ordered.Count; index++)
            {
                if (!SemanticDefinitions.StructurallyEqual(ordered[index].Value, created.Arguments[index]))
                {
                    return false;
                }
            }

            return true;
        }
    }

    private static SemanticStatement? TryReplacePackedReturn(
        SemanticStatement statement,
        SemanticExpression? constructed,
        TypeKey? constructedType,
        SemanticExpression.NewObject? constructedBy,
        IReadOnlySet<int> laneLocals,
        PackProof proof)
    {
        if (!TryInsertExpression(statement, out var insert))
        {
            return null;
        }

        if (constructed is not null
            && constructedType is { } writtenType
            && TryDefaultInsertNest(insert, out var nestType)
            && TypeKey.SameDefinition(nestType, writtenType)
            && proof.Holds(insert, constructed, writtenType, constructedBy)
            && TryReplaceInsertWithConstructed(statement, constructed, constructedType) is { } viaWritten)
        {
            return viaWritten;
        }

        return TryUniquePackedLocal(insert, out var packed, out var packedType)
            && !laneLocals.Contains(packed.Id)
            && proof.Holds(insert, packed, packedType, null)
                ? TryReplaceInsertWithConstructed(statement, packed, packedType)
                : null;
    }

    private static bool TryInsertExpression(
        SemanticStatement statement,
        out SemanticExpression expression)
    {
        expression = statement switch
        {
            SemanticStatement.Return { Value: { } returned } => returned,
            SemanticStatement.Assign { Value: { } value } => value,
            SemanticStatement.Expression { Value: { } value } => value,
            _ => null!
        };
        return expression is not null;
    }

    private static SemanticStatement? TryReplaceInsertWithConstructed(
        SemanticStatement statement,
        SemanticExpression? constructed,
        TypeKey? constructedType)
    {
        if (constructed is null || constructedType is null)
        {
            return null;
        }

        return statement switch
        {
            SemanticStatement.Return { Value: { } returned } ret
                when TryDefaultInsertNest(returned, out var type)
                    && TypeKey.SameDefinition(type, constructedType.Value) =>
                ret with { Value = constructed },
            SemanticStatement.Assign { Value: { } value } assign
                when TryDefaultInsertNest(value, out var type)
                    && TypeKey.SameDefinition(type, constructedType.Value) =>
                assign with { Value = constructed },
            SemanticStatement.Expression { Value: { } value } expression
                when TryDefaultInsertNest(value, out var type)
                    && TypeKey.SameDefinition(type, constructedType.Value) =>
                expression with { Value = constructed },
            _ => null
        };
    }

    /// <summary>
    /// 语句里写过一颗值类型局部：<c>new T</c>、<c>default(T)</c>、字段写入、
    /// 或 <c>out</c>/<c>ref</c> 实参。后续 insert 链就是这颗值的两寄存器打包。
    /// </summary>
    private static bool TryRememberWrittenValue(
        SemanticStatement statement,
        out SemanticExpression.Local local,
        out TypeKey type)
    {
        local = null!;
        type = default;
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var value } written
            && !IsLaneRead(value)
            && !IsReferenceOfAnotherType(written))
        {
            if (value is SemanticExpression.NewObject { ObjectType: { } created })
            {
                local = assigned;
                type = created;
                return true;
            }

            if (TryManagedValue(assigned.Type, out type) || TryManagedValue(value.Type, out type))
            {
                local = assigned;
                return true;
            }
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Receiver: SemanticExpression.Local fieldOwner }
            }
            && TryManagedValue(fieldOwner.Type, out type))
        {
            local = fieldOwner;
            return true;
        }

        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Call call
                && TryByRefValueLocal(call, out local, out type))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryByRefValueLocal(
        SemanticExpression.Call call,
        out SemanticExpression.Local local,
        out TypeKey type)
    {
        local = null!;
        type = default;
        var parameters = call.ParameterTypes.IsDefault
            ? ImmutableArray<TypeConstraint>.Empty
            : call.ParameterTypes;
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (call.Arguments[index] is not SemanticExpression.Local candidate)
            {
                continue;
            }

            var declared = index < parameters.Length ? parameters[index] : null;
            if (declared is TypeConstraint.ManagedByRef { Type: { } declaredType })
            {
                local = candidate;
                type = declaredType;
                return true;
            }

            if (candidate.Type is TypeConstraint.ManagedByRef { Type: { } byRefType })
            {
                local = candidate;
                type = byRefType;
                return true;
            }

            if (declared is TypeConstraint.ManagedByRef
                && TryManagedValue(candidate.Type, out type))
            {
                local = candidate;
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// insert 链的 lane 只提到一颗 T 局部（它自己、它的字段、或以它为 receiver 的调用）。
    /// 那就是被打包的值，寄存器拼法本身不必再拆。
    /// </summary>
    private static bool TryUniquePackedLocal(
        SemanticExpression expression,
        out SemanticExpression.Local local,
        out TypeKey type)
    {
        local = null!;
        type = default;
        if (!TryDefaultInsertNest(expression, out var packedType))
        {
            return false;
        }

        SemanticExpression.Local? found = null;
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            var candidate = node switch
            {
                SemanticExpression.Local named
                    when TryManagedValue(named.Type, out var namedType)
                        && TypeKey.SameDefinition(namedType, packedType) => named,
                SemanticExpression.Field { Receiver: SemanticExpression.Local receiver }
                    when TryManagedValue(receiver.Type, out var receiverType)
                        && TypeKey.SameDefinition(receiverType, packedType) => receiver,
                SemanticExpression.Call { Receiver: SemanticExpression.Local receiver }
                    when TryManagedValue(receiver.Type, out var receiverType)
                        && TypeKey.SameDefinition(receiverType, packedType) => receiver,
                _ => null
            };
            if (candidate is null)
            {
                continue;
            }

            if (found is null)
            {
                found = candidate;
                continue;
            }

            if (found.Id != candidate.Id)
            {
                return false;
            }
        }

        if (found is null)
        {
            return false;
        }

        local = found;
        type = packedType;
        return true;
    }

    private static bool TryManagedValue(TypeConstraint type, out TypeKey key) =>
        TryValueTypeKey(type, out key);

    /// <summary>
    /// 值类型身份：普通 <c>ManagedValue</c>，或 script 把单寄存器 struct 收成的
    /// <c>Enum</c>（C++ 签名写成 <c>int32_t</c> 的 Color32 一类）。
    /// </summary>
    private static bool TryValueTypeKey(TypeConstraint type, out TypeKey key)
    {
        switch (type)
        {
            case TypeConstraint.ManagedValue { Type: { } managed }:
                key = managed;
                return true;
            case TypeConstraint.Enum { Type: { } enumeration }:
                key = enumeration;
                return true;
            default:
                key = default;
                return false;
        }
    }

    private static bool TryValueReturnOwner(
        TypeConstraint type,
        out TypeKey owner,
        out TypeConstraint.ManagedValue returnType)
    {
        switch (type)
        {
            case TypeConstraint.ManagedValue managed:
                owner = managed.Type;
                returnType = managed;
                return true;
            case TypeConstraint.Enum { Type: { } key } enumeration:
                owner = key;
                returnType = new TypeConstraint.ManagedValue(key, enumeration.Evidence);
                return true;
            default:
                owner = default;
                returnType = null!;
                return false;
        }
    }

    /// <summary>
    /// <c>insert.register_lane(insert.register_lane(Default(T), …), …)</c>。
    /// 种子必须是 T 的 Default / Uninitialized。
    /// </summary>
    private static bool TryDefaultInsertNest(SemanticExpression expression, out TypeKey type)
    {
        type = default;
        var current = expression;
        var inserted = 0;
        while (current is SemanticExpression.RuntimeIntrinsic
               {
                   Name: RegisterLanes.Insert,
                   Arguments: [var aggregate, var index, _]
               }
               && SemanticConstants.TryInt64(index, out var lane)
               && lane is >= 0 and <= 1)
        {
            inserted++;
            current = aggregate;
        }

        if (inserted == 0
            || current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized",
                Arguments.Length: 0
            } seed
            || seed.Type is not TypeConstraint.ManagedValue { Type: { } owner })
        {
            return false;
        }

        type = owner;
        return true;
    }

    /// <summary>
    /// <c>(byte)(color &gt;&gt; 8k)</c> 是从打包进一个寄存器的 T 里抽第 k 个字节字段。
    /// </summary>
    private static SemanticMethod FoldByteFieldExtracts(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        ref int folded)
    {
        var context = method.Method.DeclaringType;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var extracted = 0;
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression =>
                    {
                        if (!TryByteFieldShift(expression, out var packed, out var offset)
                            || !TryValueTypeKey(packed.Type, out var owner)
                            || lookup.FindInstanceField(owner, offset, context) is not { } field
                            || FieldBytes(field.Type, abi) is not { } fieldBytes
                            || fieldBytes < 1)
                        {
                            return expression;
                        }

                        extracted++;
                        return new SemanticExpression.Field(
                            field.Key,
                            packed,
                            false,
                            field.Type,
                            expression.Evidence);
                    });
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        folded += extracted;
        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// <c>return bfxil(bfi(a&lt;&lt;24, b, 16, 8), r, 0, 8)</c> 是 1–8 字节 T 在
    /// <c>w0</c> 里的字段拼接。按偏移拆回 <c>tmp.f = v; return tmp</c>。
    /// </summary>
    private static SemanticMethod FoldSingleRegisterBitfields(
        SemanticMethod method,
        TypeKey owner,
        TypeConstraint.ManagedValue returnType,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var allWrites = CollectAllLocalWrites(method);
        var nextLocal = NextLocalId(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var registerBytes = abi.TryClassifyValueTypeReturn(returnType)?.Size ?? 0;
        if (registerBytes is < 1 or > 8)
        {
            return method;
        }

        foreach (var block in method.Blocks)
        {
            var changed = false;
            var output = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 4);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Return { Value: { } returned } ret
                    && TryBitfieldPieces(
                        PeelReturnCast(SemanticDefinitions.Deref(PeelReturnCast(returned), definitions)),
                        registerBytes,
                        definitions,
                        allWrites,
                        out var pieces)
                    && TryMapBitfieldFields(
                        pieces,
                        owner,
                        method.Method.DeclaringType,
                        lookup,
                        abi,
                        out var assignments))
                {
                    if (TryCopyThrough(assignments, definitions, owner) is { } source)
                    {
                        output.Add(ret with { Value = source });
                        changed = true;
                        folded++;
                        continue;
                    }

                    var temporary = new SemanticExpression.Local(
                        nextLocal++,
                        null,
                        returnType,
                        ret.Evidence);
                    output.Add(new SemanticStatement.Assign(
                        temporary,
                        new SemanticExpression.RuntimeIntrinsic(
                            "Default",
                            [],
                            returnType,
                            ret.Evidence),
                        ret.Evidence));
                    foreach (var piece in assignments.OrderBy(item => item.Offset))
                    {
                        output.Add(new SemanticStatement.Assign(
                            new SemanticExpression.Field(
                                piece.Field.Key,
                                temporary,
                                false,
                                piece.Field.Type,
                                ret.Evidence),
                            CoerceBitfieldPieceValue(piece.Value, piece.Field.Type, ret.Evidence),
                            ret.Evidence));
                    }

                    output.Add(ret with { Value = temporary });
                    changed = true;
                    folded++;
                    continue;
                }

                output.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    output.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static Dictionary<int, List<SemanticExpression>> CollectAllLocalWrites(SemanticMethod method)
    {
        var writes = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                if (!writes.TryGetValue(target.Id, out var list))
                {
                    list = [];
                    writes[target.Id] = list;
                }

                list.Add(assign.Value);
            }
        }

        return writes;
    }

    private static SemanticExpression PeelReturnCast(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] }
            ? inner
            : expression;

    private static SemanticExpression CoerceBitfieldPieceValue(
        SemanticExpression value,
        TypeConstraint fieldType,
        EvidenceSet evidence)
    {
        if (fieldType is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type.Name: "Boolean" })
        {
            if (value is SemanticExpression.Binary { Operator: ">>u" or ">>", Left: var shifted, Right: var amount }
                && SemanticConstants.TryInt64(amount, out var bits)
                && bits > 0)
            {
                return new SemanticExpression.Binary(
                    "!=",
                    shifted,
                    new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                    evidence);
            }

            if (value.Type is not (TypeConstraint.Integer { Width: 1 } or TypeConstraint.ManagedValue { Type.Name: "Boolean" })
                && value is not SemanticExpression.Constant { Value: bool })
            {
                return new SemanticExpression.Binary(
                    "!=",
                    value,
                    new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                    evidence);
            }
        }

        return value;
    }

    private static bool TryBitfieldPieces(
        SemanticExpression expression,
        int registerBytes,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> allWrites,
        out List<Piece> pieces)
    {
        var collected = new List<Piece>();
        var covered = new bool[registerBytes];
        var sawBitfield = false;
        if (!Walk(expression) || !sawBitfield || collected.Count == 0)
        {
            pieces = [];
            return false;
        }

        pieces = collected;
        return true;

        bool Walk(SemanticExpression current)
        {
            var written = current;
            current = SemanticDefinitions.Deref(current, definitions);
            if (TryBitfieldInsert(current, definitions, out var destOffset, out var destWidth, out var source, out var old))
            {
                if (destOffset < 0 || destWidth < 1)
                {
                    return Walk(old);
                }

                if (destOffset >= registerBytes)
                {
                    return Walk(old);
                }

                destWidth = Math.Min(destWidth, registerBytes - destOffset);

                var claimed = 0;
                for (var index = destOffset; index < destOffset + destWidth; index++)
                {
                    if (covered[index])
                    {
                        continue;
                    }

                    covered[index] = true;
                    claimed++;
                }

                if (claimed > 0)
                {
                    collected.Add(new Piece(destOffset, destWidth, source));
                }

                sawBitfield = true;
                return Walk(old);
            }

            if (current is SemanticExpression.Binary { Operator: "|", Left: var orLeft, Right: var orRight }
                && TryKnownBitMask(orLeft, definitions, allWrites, [], out var leftMask)
                && TryKnownBitMask(orRight, definitions, allWrites, [], out var rightMask)
                && (leftMask & rightMask) == 0
                && (leftMask != 0 || rightMask != 0))
            {
                // 两个不交位域的按位或（如 `flag0 | flag1ShiftedBy8` 拼 2B+ 小结构返回）：
                // 若至少一侧位于高位字节，递归按各自字节槽拆分。
                if ((leftMask >> 8) != 0 || (rightMask >> 8) != 0)
                {
                    sawBitfield = true;
                    return WalkDisjointOrOperand(orLeft, leftMask) && WalkDisjointOrOperand(orRight, rightMask);
                }
            }

            if (TryLeftShiftBytes(current, out var shiftOffset, out var shifted)
                && shiftOffset >= 0
                && shiftOffset < registerBytes)
            {
                var valueBytes = shifted.Type is TypeConstraint.Integer { Width: > 0 } integer
                    ? Math.Max(1, integer.Width / 8)
                    : 1;
                var width = Math.Min(valueBytes, registerBytes - shiftOffset);
                var claimed = 0;
                for (var index = shiftOffset; index < shiftOffset + width; index++)
                {
                    if (covered[index])
                    {
                        continue;
                    }

                    covered[index] = true;
                    claimed++;
                }

                if (claimed > 0)
                {
                    collected.Add(new Piece(shiftOffset, claimed, shifted));
                    if (shiftOffset > 0)
                    {
                        sawBitfield = true;
                    }
                }

                return true;
            }

            // 最里面那颗被插之前的值：低字节没被 bfi 盖掉的部分还是它（Color32 的 r，`and x0, x20, #0xff` 之后插 g、b、a）。
            var low = 0;
            while (low < registerBytes && !covered[low])
            {
                low++;
            }

            // 局部按寄存器定型、定义是调用时类型是元数据的 System.Byte：哪边说得出宽度都算；结构体（`Default(T)`）不算。
            if (sawBitfield
                && low > 0
                && low < registerBytes
                && !(SemanticConstants.TryInt64(current, out var constant) && constant == 0)
                && (StorageBytes(current.Type) ?? StorageBytes(written.Type)) is { } baseBytes)
            {
                collected.Add(new Piece(0, Math.Max(low, Math.Min(baseBytes, registerBytes)), Settled(written, definitions)));
            }

            return true;
        }

        bool WalkDisjointOrOperand(SemanticExpression operand, ulong mask)
        {
            if (mask == 0)
            {
                return true;
            }

            var resolved = SemanticDefinitions.Deref(operand, definitions);
            if (resolved is SemanticExpression.Binary { Operator: "|" }
                || TryBitfieldInsert(resolved, definitions, out _, out _, out _, out _)
                || TryLeftShiftBytes(resolved, out _, out _))
            {
                return Walk(operand);
            }

            var startByte = 0;
            while (startByte < registerBytes && ((mask >> (startByte * 8)) & 0xFFUL) == 0)
            {
                startByte++;
            }

            var endByte = registerBytes - 1;
            while (endByte > startByte && ((mask >> (endByte * 8)) & 0xFFUL) == 0)
            {
                endByte--;
            }

            if (startByte >= registerBytes || endByte < startByte)
            {
                return false;
            }

            var byteWidth = endByte - startByte + 1;
            var claimed = 0;
            for (var index = startByte; index < startByte + byteWidth; index++)
            {
                if (covered[index])
                {
                    continue;
                }

                covered[index] = true;
                claimed++;
            }

            if (claimed == 0)
            {
                return true;
            }

            var pieceValue = startByte == 0
                ? Settled(operand, definitions)
                : new SemanticExpression.Binary(
                    ">>u",
                    Settled(operand, definitions),
                    new SemanticExpression.Constant((long)(startByte * 8), new TypeConstraint.Integer(32, Signedness.Signed, operand.Evidence), operand.Evidence),
                    new TypeConstraint.Integer(byteWidth * 8, Signedness.Unsigned, operand.Evidence),
                    operand.Evidence);
            collected.Add(new Piece(startByte, byteWidth, pieceValue));
            return true;
        }
    }

    private static bool TryKnownBitMask(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> allWrites,
        HashSet<int> visiting,
        out ulong mask,
        Dictionary<int, (bool Known, ulong Mask)>? memo = null,
        int depth = 0)
    {
        mask = 0;
        if (depth >= 32)
        {
            return false;
        }

        switch (expression)
        {
            case SemanticExpression.Constant c when SemanticConstants.TryInt64(c, out var v):
                mask = unchecked((ulong)v);
                return true;
            case SemanticExpression.Constant { Value: bool b }:
                mask = b ? 1UL : 0UL;
                return true;
            case SemanticExpression.Binary { Operator: "&", Left: var l, Right: var r }:
            {
                var hasL = TryKnownBitMask(l, definitions, allWrites, visiting, out var lm, memo, depth + 1);
                var hasR = TryKnownBitMask(r, definitions, allWrites, visiting, out var rm, memo, depth + 1);
                if (hasL && hasR)
                {
                    mask = lm & rm;
                    return true;
                }

                if (hasL)
                {
                    mask = lm;
                    return true;
                }

                if (hasR)
                {
                    mask = rm;
                    return true;
                }

                return false;
            }
            case SemanticExpression.Binary { Operator: "|", Left: var l, Right: var r }:
                if (TryKnownBitMask(l, definitions, allWrites, visiting, out var ol, memo, depth + 1)
                    && TryKnownBitMask(r, definitions, allWrites, visiting, out var orr, memo, depth + 1))
                {
                    mask = ol | orr;
                    return true;
                }

                return false;
            case SemanticExpression.Binary { Operator: "<<", Left: var l, Right: var r }
                when SemanticConstants.TryInt64(r, out var shift) && shift is >= 0 and < 64:
                if (TryKnownBitMask(l, definitions, allWrites, visiting, out var baseMask, memo, depth + 1))
                {
                    mask = baseMask << (int)shift;
                    return true;
                }

                if (StorageBytes(l.Type) is int sb and >= 1 and <= 4)
                {
                    var widthMask = sb == 4 ? 0xFFFF_FFFFUL : (1UL << (sb * 8)) - 1UL;
                    mask = widthMask << (int)shift;
                    return true;
                }

                return false;
            case SemanticExpression.Binary { Operator: ">>u", Left: var l, Right: var r }
                when SemanticConstants.TryInt64(r, out var shift) && shift is >= 0 and < 64:
                if (TryKnownBitMask(l, definitions, allWrites, visiting, out var shiftedMask, memo, depth + 1))
                {
                    mask = shiftedMask >> (int)shift;
                    return true;
                }

                return false;
            case SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" }:
                mask = 1UL;
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var t, var f] }:
                if (TryKnownBitMask(t, definitions, allWrites, visiting, out var tm, memo, depth + 1)
                    && TryKnownBitMask(f, definitions, allWrites, visiting, out var fm, memo, depth + 1))
                {
                    mask = tm | fm;
                    return true;
                }

                return false;
            case SemanticExpression.Unary { Operator: "zext" or "zero_extend" or "truncate" or "cast", Operand: var inner }:
                if (TryKnownBitMask(inner, definitions, allWrites, visiting, out var um, memo, depth + 1))
                {
                    mask = expression.Type is TypeConstraint.Integer { Width: > 0 and < 64 and var w }
                        ? um & ((1UL << w) - 1UL)
                        : um;
                    return true;
                }

                break;
            case SemanticExpression.Local local:
                if (memo is not null && memo.TryGetValue(local.Id, out var cached))
                {
                    mask = cached.Mask;
                    return cached.Known;
                }

                if (!visiting.Add(local.Id))
                {
                    // 成环未知：绝不能返回 true + mask=0（会把环值误判为恒零）。
                    return false;
                }

                memo ??= [];
                try
                {
                    if (definitions.TryGetValue(local.Id, out var single))
                    {
                        if (TryKnownBitMask(single, definitions, allWrites, visiting, out mask, memo, depth + 1))
                        {
                            memo[local.Id] = (true, mask);
                            return true;
                        }
                    }
                    else if (allWrites.TryGetValue(local.Id, out var multi) && multi.Count > 0)
                    {
                        ulong union = 0;
                        var allKnown = true;
                        foreach (var write in multi)
                        {
                            if (write is SemanticExpression.Local same && same.Id == local.Id)
                            {
                                continue;
                            }

                            if (!TryKnownBitMask(write, definitions, allWrites, visiting, out var armMask, memo, depth + 1))
                            {
                                allKnown = false;
                                break;
                            }

                            union |= armMask;
                        }

                        if (allKnown)
                        {
                            mask = union;
                            memo[local.Id] = (true, union);
                            return true;
                        }
                    }
                }
                finally
                {
                    visiting.Remove(local.Id);
                }

                break;
        }

        if (expression.Type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type.Name: "Boolean" })
        {
            mask = 1UL;
            return true;
        }

        if (expression.Type is TypeConstraint.Integer { Width: var bits and > 0 and <= 32, Signedness: Signedness.Unsigned })
        {
            mask = bits == 32 ? 0xFFFF_FFFFUL : (1UL << bits) - 1UL;
            return true;
        }

        if (expression is SemanticExpression.Local unknownLocal && visiting.Count == 0)
        {
            (memo ??= [])[unknownLocal.Id] = (false, 0UL);
        }

        return false;
    }

    private static bool TryBitfieldInsert(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int destOffset,
        out int destWidth,
        out SemanticExpression source,
        out SemanticExpression old)
    {
        destOffset = 0;
        destWidth = 0;
        source = null!;
        old = null!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: BitfieldInsert or BitfieldExtractInsert,
                Arguments: [var destination, var inserted, var lsbExpression, var widthExpression]
            }
            || !SemanticConstants.TryInt64(lsbExpression, out var lsb)
            || !SemanticConstants.TryInt64(widthExpression, out var width)
            || lsb < 0
            || width < 8
            || lsb % 8 != 0
            || width % 8 != 0)
        {
            return false;
        }

        old = destination;
        destWidth = (int)(width / 8);
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: BitfieldExtractInsert })
        {
            destOffset = 0;
            source = lsb == 0
                ? inserted
                : new SemanticExpression.Binary(
                    ">>u",
                    inserted,
                    new SemanticExpression.Constant(
                        lsb,
                        lsbExpression.Type,
                        expression.Evidence),
                    inserted.Type,
                    expression.Evidence);
            return true;
        }

        destOffset = (int)(lsb / 8);
        source = Settled(inserted, definitions);
        return true;
    }

    /// <summary>值的定义，只在代过来不多求值一次时才代：调用留在局部里（<c>x = Parse(s); … bfi(…, x, 8, 8)</c> 代进去就调了两次）。</summary>
    private static SemanticExpression Settled(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var defined = SemanticDefinitions.Deref(value, definitions);
        return SemanticExpressionWalk.All(defined).Any(node => node is SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await
                || node is SemanticExpression.Call call && !InlinedAccessorPurity.IsPureLoad(call))
            ? value
            : defined;
    }

    private static bool TryLeftShiftBytes(
        SemanticExpression expression,
        out int offset,
        out SemanticExpression source)
    {
        offset = 0;
        source = null!;
        if (expression is SemanticExpression.Binary
            {
                Operator: "<<",
                Left: var left,
                Right: var amount
            }
            && SemanticConstants.TryInt64(amount, out var bits)
            && bits >= 0
            && bits % 8 == 0)
        {
            offset = (int)(bits / 8);
            source = left;
            return true;
        }

        return false;
    }

    private static bool TryByteFieldShift(
        SemanticExpression expression,
        out SemanticExpression packed,
        out int offset)
    {
        packed = null!;
        offset = 0;
        if (expression is not SemanticExpression.Binary
            {
                Operator: ">>u" or ">>",
                Left: var left,
                Right: var amount
            }
            || !SemanticConstants.TryInt64(amount, out var bits)
            || bits < 8
            || bits % 8 != 0)
        {
            return false;
        }

        packed = left;
        offset = (int)(bits / 8);
        return true;
    }

    private static bool TryMapBitfieldFields(
        List<Piece> pieces,
        TypeKey owner,
        TypeKey context,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        out List<FieldPiece> assignments)
    {
        assignments = [];
        foreach (var piece in pieces)
        {
            // 显式布局的联合（Color32 的 rgba 和 r 都在偏移 0）按这一段的宽度挑成员；挑不出来就不拆，当填充跳过就把值丢了。
            var members = lookup.InstanceFieldsAt(owner, piece.Offset, context);
            if ((lookup.FindInstanceField(owner, piece.Offset, context)
                ?? (members.Where(member => StorageBytes(member.Type) == piece.Width).ToList() is [var ofWidth] ? ofWidth : null)) is not { } binding)
            {
                if (members.Count > 0)
                {
                    return false;
                }

                continue;
            }

            // 偏移对上就是这个字段。寄存器里的 byte/short 常被提升成 32 位，
            // 不能拿返回 ABI 的 4 字节去否掉 1 字节 piece。
            if (StorageBytes(binding.Type) is { } storage
                && piece.Width is { } width
                && width < storage)
            {
                return false;
            }

            // 这一段还盖着别的字段，别的段又没写它（`mov w0, w20` 里同时有 a、c，只插了 b）：那个字段的值只在这一段里，按字段写不下，不能当 default 丢掉。
            if (StorageBytes(binding.Type) is { } own
                && piece.Width is { } span
                && Enumerable.Range(piece.Offset + own, Math.Max(0, span - own)).Any(inner =>
                    pieces.All(other => other.Offset != inner)
                    && (lookup.FindInstanceField(owner, inner, context) is not null || lookup.InstanceFieldsAt(owner, inner, context).Count > 0)))
            {
                return false;
            }

            assignments.Add(new FieldPiece(piece.Offset, binding, piece.Value));
        }

        return assignments.Count > 0
            && assignments.Select(item => item.Offset).Distinct().Count() == assignments.Count;
    }

    private static SemanticMethod FoldReturnLanes(
        SemanticMethod method,
        TypeKey owner,
        TypeConstraint.ManagedValue returnType,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        SemanticValueStability? stability = null;
        var nextLocal = NextLocalId(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            var changed = false;
            var output = ImmutableArray.CreateBuilder<SemanticStatement>(statements.Length + 4);
            for (var position = 0; position < statements.Length; position++)
            {
                var statement = statements[position];
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANEFOLD") == "1"
                    && statement is SemanticStatement.Return { Value: { } tracedReturn })
                {
                    var lanesOk = TryLanes(tracedReturn, returnType, out var tracedLanes);
                    Console.Error.WriteLine(
                        $"[lanefold] {method.Method} owner={owner} lanes={lanesOk}"
                        + $" value={tracedReturn.GetType().Name}"
                        + (lanesOk
                            ? $" lane0={DescribeLane(tracedLanes[0])} lane1={DescribeLane(tracedLanes[1])}"
                            : ""));
                }

                // 两格的字节正是同一颗 T 的第 0、1 个寄存器字（低格可以是整颗 T，不足 16 字节的 T 高格只看算数的那几个字节）：
                // 返回的就是那颗 T。和实参、存储上认整颗是同一个判定；经局部时按 return 这一点上仍成立的定义看穿。
                // 放在按字段拆之前：拆不认掩过的第二格（`and x1, x1, #0xffffffff`，12 字节的 Vector3Int），会拆成
                // `t.z = 第二格 & 0xffffffff` 这种既不是字段读、类型也对不上的赋值。
                if (statement is SemanticStatement.Return { Value: { } packedPair } pairReturn
                    && TryLanes(packedPair, returnType, out var pairLanes)
                    && pairLanes is [{ } pairLow, { } pairHigh]
                    && RegisterValueConstructionFolding.WholeOfLanePair(
                        pairLow,
                        pairHigh,
                        owner,
                        lookup,
                        method.Method.DeclaringType,
                        (stability ??= new SemanticValueStability(method)).CopyableDefinitionsAt(definitions, block.Id, position)) is { } wholePair)
                {
                    output.Add(pairReturn with { Value = wholePair });
                    changed = true;
                    folded++;
                    continue;
                }

                // `ldp x0, x1, [&X]` 把一颗 T 的两个寄存器字原样搬进返回寄存器：两路是同一颗 T 的第 0、1 个字，源码就是 return X
                //（`DateTime? r = …; return r;`——Nullable<T>.value 在定义上是 T，按字段拆说不出宽度，也不能写私有字段）。
                if (statement is SemanticStatement.Return { Value: { } copied } copiedReturn
                    && TryLanes(copied, returnType, out var copiedLanes)
                    && WordCopySource(copiedLanes, definitions, owner) is { } wordSource)
                {
                    output.Add(copiedReturn with { Value = wordSource });
                    changed = true;
                    folded++;
                    continue;
                }

                // 两个寄存器字都是 0（`mov x0, xzr; mov x1, xzr`，sanandreas WeaponAttackParams.Default 的两个引用字段都是 null）：
                // 返回的是全零的 T。拆字段时全零 lane 不落任何字段，下面那条路会因为一个字段都没有而整个放弃。
                if (statement is SemanticStatement.Return { Value: { } zeroed } zeroReturn
                    && TryLanes(zeroed, returnType, out var zeroLanes)
                    && zeroLanes.All(lane => lane is not null && SemanticConstants.TryInt64(lane, out var bits) && bits == 0))
                {
                    output.Add(zeroReturn with { Value = new SemanticExpression.RuntimeIntrinsic("Default", [], returnType, zeroReturn.Evidence) });
                    changed = true;
                    folded++;
                    continue;
                }

                if (statement is SemanticStatement.Return { Value: { } returned } ret
                    && TryLanes(returned, returnType, out var lanes)
                    && TryFieldAssignments(
                        lanes,
                        owner,
                        method.Method.DeclaringType,
                        definitions,
                        lookup,
                        abi,
                        out var pieces))
                {
                    // 两个 lane 都是同一颗 T 的字段：源码就是 return 那颗值。
                    if (TryCopyThrough(pieces, definitions, owner) is { } source)
                    {
                        output.Add(ret with { Value = source });
                        changed = true;
                        folded++;
                        continue;
                    }

                    var temporary = new SemanticExpression.Local(nextLocal++, null, returnType, ret.Evidence);
                    output.Add(new SemanticStatement.Assign(
                        temporary,
                        new SemanticExpression.RuntimeIntrinsic("Default", [], returnType, ret.Evidence),
                        ret.Evidence));
                    foreach (var piece in pieces.OrderBy(item => item.Offset))
                    {
                        output.Add(new SemanticStatement.Assign(
                            new SemanticExpression.Field(
                                piece.Field.Key,
                                temporary,
                                false,
                                piece.Field.Type,
                                ret.Evidence),
                            piece.Value,
                            ret.Evidence));
                    }

                    output.Add(ret with { Value = temporary });
                    changed = true;
                    folded++;
                    continue;
                }

                output.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    output.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 两格各自的值按字段偏移拆成对 <paramref name="target"/> 的构造（<c>t = default; t.a = …; t.b = …</c>），和两寄存器 return 的拆法
    /// 是同一套（<see cref="FoldReturnLanes"/>）——给汇合点上按来路拼值用（<see cref="JoinedRegisterLaneFolding"/>）。
    /// 两格都是 0 就是 <c>default(T)</c>；有一段字节对不上字段就给不出（null）。
    /// </summary>
    internal static ImmutableArray<SemanticStatement>? ConstructFromLanes(
        SemanticExpression low,
        SemanticExpression high,
        SemanticExpression.Local target,
        TypeConstraint.ManagedValue type,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        EvidenceSet evidence)
    {
        var cleared = new SemanticStatement.Assign(target, new SemanticExpression.RuntimeIntrinsic("Default", [], type, evidence), evidence);
        if (SemanticConstants.TryInt64(low, out var lowBits) && lowBits == 0 && SemanticConstants.TryInt64(high, out var highBits) && highBits == 0)
        {
            return [cleared];
        }

        if (!TryFieldAssignments([low, high], type.Type, context, definitions, lookup, abi, out var pieces))
        {
            return null;
        }

        return
        [
            cleared,
            .. pieces
                .OrderBy(piece => piece.Offset)
                .Select(piece => (SemanticStatement)new SemanticStatement.Assign(
                    new SemanticExpression.Field(piece.Field.Key, target, false, piece.Field.Type, evidence),
                    piece.Value,
                    evidence))
        ];
    }

    /// <summary>
    /// <c>insert.register_lane(insert.register_lane(Default(T), 0, a), 1, b)</c> 链，
    /// 种子必须是 T 的 Default / Uninitialized；后插的 lane 覆盖先插的。
    /// </summary>
    private static bool TryLanes(
        SemanticExpression expression,
        TypeConstraint.ManagedValue returnType,
        out SemanticExpression?[] lanes)
    {
        lanes = new SemanticExpression?[2];
        var current = expression;
        var inserted = 0;
        var seen = new bool[2];
        while (current is SemanticExpression.RuntimeIntrinsic
               {
                   Name: RegisterLanes.Insert,
                   Arguments: [var aggregate, var index, var value]
               }
               && SemanticConstants.TryInt64(index, out var lane)
               && lane is >= 0 and <= 1)
        {
            if (!seen[lane])
            {
                lanes[lane] = value;
                seen[lane] = true;
            }

            inserted++;
            current = aggregate;
        }

        return inserted > 0
            && current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized",
                Arguments.Length: 0
            } seed
            && seed.Type is TypeConstraint.ManagedValue { Type: { } seedType }
            && TypeKey.SameDefinition(seedType, returnType.Type);
    }

    private static string DescribeLane(SemanticExpression? lane) =>
        lane is null
            ? "-"
            : lane switch
            {
                SemanticExpression.Constant constant => $"const({constant.Value})",
                SemanticExpression.Local local => $"local#{local.Id}",
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Name,
                _ => lane.GetType().Name
            };

    private readonly record struct Piece(int Offset, int? Width, SemanticExpression Value);

    private readonly record struct FieldPiece(int Offset, InstanceFieldBinding Field, SemanticExpression Value);

    private static bool TryFieldAssignments(
        SemanticExpression?[] lanes,
        TypeKey owner,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        out List<FieldPiece> assignments)
    {
        assignments = [];
        var pieces = new List<Piece>();
        for (var lane = 0; lane < lanes.Length; lane++)
        {
            if (lanes[lane] is not { } value)
            {
                continue;
            }

            if (value is SemanticExpression.Unknown
                || !TryPieces(
                    value,
                    lane * RegisterLanes.LaneBytes,
                    0,
                    RegisterLanes.LaneBytes,
                    owner,
                    context,
                    definitions,
                    lookup,
                    abi,
                    pieces))
            {
                return false;
            }
        }

        if (pieces.Count == 0)
        {
            return false;
        }

        foreach (var piece in pieces)
        {
            if (lookup.FindInstanceField(owner, piece.Offset, context) is not { } binding)
            {
                // 这段字节没有字段：只有写进去的是零（高半清零的 32 位 mov）才是 padding。
                if (SemanticConstants.TryInt64(piece.Value, out var zero) && zero == 0)
                {
                    continue;
                }

                return false;
            }

            if (FieldBytes(binding.Type, abi) is not { } fieldBytes)
            {
                return false;
            }

            // 整格的寄存器值落在比它窄的整数字段上、字段后面到格尾都是填充：字段就是这颗值的低几个字节（高位落在填充里，是什么都不算数）。
            // 寄存器值还没定型（从帧上读回来的一格）也一样。
            var narrowed = piece.Width is { } width && width > fieldBytes;
            if (narrowed
                && !(piece.Value.Type is TypeConstraint.Integer { Width: 64 } or TypeConstraint.Unknown
                    && binding.Type is TypeConstraint.Integer or TypeConstraint.Enum
                    && SpareBytes(owner, piece.Offset + fieldBytes, piece.Offset + piece.Width!.Value, context, lookup)))
            {
                return false;
            }

            // 取低几个字节写成到字段类型的转换：整格的 64 位式子原样赋给 int 字段在 C# 里类型对不上。
            assignments.Add(new FieldPiece(
                piece.Offset,
                binding,
                narrowed ? new SemanticExpression.Unary("cast", piece.Value, binding.Type, piece.Value.Evidence) : piece.Value));
        }

        return assignments.Count > 0
            && assignments.Select(item => item.Offset).Distinct().Count() == assignments.Count;
    }

    /// <summary>
    /// 把一个 lane 的值按 <c>bfi</c> 链拆成字节段。<paramref name="start"/>/<paramref name="length"/>
    /// 是这个值在 lane 里还拥有的字节区间（外层 bfi 插掉的那段已经不归它）。
    /// </summary>
    private static bool TryPieces(
        SemanticExpression value,
        int laneOffset,
        int start,
        int length,
        TypeKey owner,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        List<Piece> pieces)
    {
        var current = value is SemanticExpression.Local
            ? SemanticDefinitions.Deref(value, definitions)
            : value;
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: BitfieldInsert,
                Arguments: [var old, var source, var lsbExpression, var widthExpression]
            }
            && SemanticConstants.TryInt64(lsbExpression, out var lsb)
            && SemanticConstants.TryInt64(widthExpression, out var width)
            && lsb % 8 == 0
            && width % 8 == 0
            && width > 0
            && lsb + width <= RegisterLanes.LaneBytes * 8)
        {
            var insertStart = (int)(lsb / 8);
            var insertLength = (int)(width / 8);
            // 只认「插在拥有区间尾部」的形状：低字节仍归旧值，高字节是插进来的字段。
            // 插在中间会把旧值切成两段，那不是字段拼接的产物。
            if (insertStart < start || insertStart + insertLength != start + length)
            {
                return false;
            }

            pieces.Add(new Piece(laneOffset + insertStart, insertLength, source));
            return insertStart == start
                || TryPieces(
                    old,
                    laneOffset,
                    start,
                    insertStart - start,
                    owner,
                    context,
                    definitions,
                    lookup,
                    abi,
                    pieces);
        }

        if (start != 0)
        {
            return false;
        }

        // clang 把相邻字段的常量先折成一颗 64 位立即数，IR 里不再有 bfi。
        // 按字段起点把这颗立即数切开；对不上字段的字节必须是 0（对齐填充）。
        if (current is SemanticExpression.Constant
            && TryLaneBits(current, out var packed)
            && TrySplitPackedConstant(
                packed,
                length,
                laneOffset,
                owner,
                context,
                current,
                lookup,
                abi,
                pieces))
        {
            return true;
        }

        var bytes = ValueBytes(current.Type, abi);
        // 整颗 T 被 mov 进一个 8 字节 lane：IR 把寄存器类型写成了 T，
        // 实际只有 [8k, 8k+8) 那半，对应 T 落在这一格里的那几个字段——每一个都要读出来。
        // 只取落在格起点上的那个的话，同一格里后面的字段就悄悄丢了（{ Style m_Style; float m_Time; } 的 m_Time）。
        if (bytes is { } whole
            && whole > length
            && current.Type is TypeConstraint.ManagedValue { Type: { } valueType }
            && TypeKey.SameDefinition(valueType, owner))
        {
            // 从前一格伸进来的字段：这一格开头的几个字节是它的，说不清。
            for (var probe = laneOffset - 1; probe >= 0 && probe > laneOffset - RegisterLanes.LaneBytes; probe--)
            {
                if (lookup.FindInstanceField(owner, probe, context) is { } before)
                {
                    if (FieldBytes(before.Type, abi) is not { } beforeBytes || probe + beforeBytes > laneOffset)
                    {
                        return false;
                    }

                    break;
                }
            }

            var end = laneOffset + length;
            var found = new List<Piece>();
            for (var cursor = laneOffset; cursor < end;)
            {
                if (lookup.FindInstanceField(owner, cursor, context) is not { } member)
                {
                    cursor++;
                    continue;
                }

                // 字段跨出这一格就说不清这 8 个字节各是谁的。
                if (FieldBytes(member.Type, abi) is not { } size || size <= 0 || cursor + size > end)
                {
                    return false;
                }

                found.Add(new Piece(
                    cursor,
                    size,
                    new SemanticExpression.Field(
                        member.Key,
                        value,
                        false,
                        member.Type,
                        value.Evidence)));
                cursor += size;
            }

            if (found.Count == 0)
            {
                return false;
            }

            pieces.AddRange(found);
            return true;
        }

        if (bytes is { } known && known > length)
        {
            return false;
        }

        pieces.Add(new Piece(laneOffset, bytes ?? length, value));
        return true;
    }

    /// <summary>
    /// 一颗整数立即数盖住 lane 的 <paramref name="length"/> 个字节。字段从各自的
    /// 布局偏移取对应的小端片段；零字段留给 <c>default(T)</c>。
    /// </summary>
    private static bool TrySplitPackedConstant(
        long bits,
        int length,
        int laneOffset,
        TypeKey owner,
        TypeKey context,
        SemanticExpression seed,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        List<Piece> pieces)
    {
        if (length is not (4 or 8))
        {
            return false;
        }

        var cursor = 0;
        var produced = 0;
        while (cursor < length)
        {
            var binding = lookup.FindInstanceField(owner, laneOffset + cursor, context);
            if (binding is null || FieldBytes(binding.Type, abi) is not int size || size <= 0)
            {
                if (((bits >> (cursor * 8)) & 0xFF) != 0)
                {
                    return false;
                }

                cursor++;
                continue;
            }

            if (cursor + size > length)
            {
                return false;
            }

            var slice = size >= 8
                ? bits
                : (bits >> (cursor * 8)) & ((1L << (size * 8)) - 1);
            if (slice != 0)
            {
                if (!TryPackedFieldConstant(binding.Type, slice, seed.Evidence, out var constant))
                {
                    return false;
                }

                pieces.Add(new Piece(laneOffset + cursor, size, constant));
                produced++;
            }

            cursor += size;
        }

        if (produced > 0)
        {
            return true;
        }

        // 一个字段都没落，这颗立即数只能是全零（非零字节若没有字段，上面早就 false 了）。
        // 种子本来就是 Default(T)，全零 lane 没有要写的字段，剩下的是对齐填充；这里不能算
        // 「拆不出来」——12 字节结构体的第二条 lane 就是全零，若顺着往下走会落到「整条
        // lane 当一个字段」的分支，`frameBlending` 这类 1 字节字段宽度对不上，整组折叠白退。
        return bits == 0;
    }

    /// <summary>
    /// lane 里一颗常量的位。浮点常量取位模式：存进帧的 <c>mov w8, #0x40400000</c> 按字段认成了 3f，再转发进寄存器 lane 时还是这颗 3f。
    /// <see cref="SemanticConstants.TryInt64(SemanticExpression, out long)"/> 对数值是整数的浮点数按数值取（3f 成了 3），
    /// 拿去当位切字段就成了 <c>intensity = 4E-45f</c>。
    /// </summary>
    private static bool TryLaneBits(SemanticExpression constant, out long bits)
    {
        switch (constant)
        {
            case SemanticExpression.Constant { Value: float single }:
                bits = BitConverter.SingleToUInt32Bits(single);
                return true;
            case SemanticExpression.Constant { Value: double real }:
                bits = BitConverter.DoubleToInt64Bits(real);
                return true;
            default:
                return SemanticConstants.TryInt64(constant, out bits);
        }
    }

    private static bool TryPackedFieldConstant(
        TypeConstraint type,
        long bits,
        EvidenceSet evidence,
        out SemanticExpression constant)
    {
        constant = null!;
        if (type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type.Name: "Boolean" })
        {
            if (bits is not (0 or 1))
            {
                return false;
            }

            constant = new SemanticExpression.Constant(bits != 0, type, evidence);
            return true;
        }

        if (type is TypeConstraint.Float { Width: 32 }
            or TypeConstraint.ManagedValue { Type.Name: "Single" })
        {
            constant = new SemanticExpression.Constant(
                BitConverter.Int32BitsToSingle(unchecked((int)bits)),
                type,
                evidence);
            return true;
        }

        if (type is TypeConstraint.Float { Width: 64 }
            or TypeConstraint.ManagedValue { Type.Name: "Double" })
        {
            constant = new SemanticExpression.Constant(
                BitConverter.Int64BitsToDouble(bits),
                type,
                evidence);
            return true;
        }

        if (type is TypeConstraint.Integer or TypeConstraint.Enum)
        {
            constant = new SemanticExpression.Constant(bits, type, evidence);
            return true;
        }

        return false;
    }

    /// <summary>
    /// <c>insert(default(T), 0, src.a); insert(..., 1, src.b)</c> 就是 <c>src</c>。
    /// </summary>
    /// <summary>两路依次是同一颗 T 值的第 0、1 个寄存器字（<c>load.compound_part</c> / <c>load.register_lane</c>，可以先存进局部）时的那颗值。</summary>
    private static SemanticExpression? WordCopySource(
        SemanticExpression?[] lanes,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey owner)
    {
        SemanticExpression? source = null;
        for (var lane = 0; lane < lanes.Length; lane++)
        {
            if (lanes[lane] is not { } value
                || SemanticDefinitions.Deref(value, definitions) is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or RegisterLanes.Load,
                    Arguments: [var aggregate, var index]
                }
                || !SemanticConstants.TryInt64(index, out var word)
                || word != lane
                || aggregate.Type is not TypeConstraint.ManagedValue { Type: { } carried }
                || !TypeKey.SameDefinition(carried, owner)
                || source is not null && !SemanticDefinitions.StructurallyEqual(source, aggregate))
            {
                return null;
            }

            source = aggregate;
        }

        return source;
    }

    private static SemanticExpression? TryCopyThrough(
        List<FieldPiece> pieces,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey _)
    {
        SemanticExpression? receiver = null;
        var offsets = new HashSet<int>();
        foreach (var piece in pieces)
        {
            if (!TrySourceMember(
                    piece.Value,
                    piece.Field.Key.Name,
                    definitions,
                    out var fieldReceiver))
            {
                return null;
            }

            if (receiver is null)
            {
                receiver = fieldReceiver;
            }
            else if (!SameReceiver(receiver, fieldReceiver))
            {
                return null;
            }

            offsets.Add(piece.Offset);
        }

        return receiver is not null && offsets.Count == pieces.Count ? receiver : null;
    }

    /// <summary>
    /// 字段或 <c>get_X</c> 都算同一成员。BCL 的 Key/Value 在 metadata 里是
    /// <c>key</c>，内联 getter 之后经常已经是属性调用。
    /// </summary>
    private static bool TrySourceMember(
        SemanticExpression value,
        string fieldName,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression receiver)
    {
        receiver = null!;
        var current = SemanticDefinitions.Deref(value, definitions);
        if (current is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: { } fieldReceiver,
                Key.Name: { } name
            }
            && ValueTypeReconstructFolding.SameMemberName(name, fieldName))
        {
            receiver = fieldReceiver;
            return true;
        }

        if (current is SemanticExpression.Call
            {
                Receiver: { } callReceiver,
                Arguments.Length: 0
            } call
            && ValueTypeReconstructFolding.SameMemberName(
                call.Method?.Name ?? call.DisplayName,
                fieldName))
        {
            receiver = callReceiver;
            return true;
        }

        return false;
    }

    private static bool SameReceiver(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.Local leftLocal
            && right is SemanticExpression.Local rightLocal
            && leftLocal.Id == rightLocal.Id
        || left is SemanticExpression.Field leftField
            && right is SemanticExpression.Field rightField
            && leftField.Key == rightField.Key
            && leftField.IsStatic == rightField.IsStatic
            && (leftField.Receiver is { } leftReceiver
                && rightField.Receiver is { } rightReceiver
                    ? SameReceiver(leftReceiver, rightReceiver)
                    : leftField.Receiver is null && rightField.Receiver is null)
        || left is SemanticExpression.Parameter leftParam
            && right is SemanticExpression.Parameter rightParam
            && leftParam.Index == rightParam.Index;

    private static int? ValueBytes(TypeConstraint type, IAbiLayoutClassifier abi) => type switch
    {
        TypeConstraint.Integer { Width: > 0 } integer => Math.Max(1, integer.Width / 8),
        TypeConstraint.Float { Width: > 0 } floating => Math.Max(1, floating.Width / 8),
        TypeConstraint.ManagedReference => RegisterLanes.LaneBytes,
        TypeConstraint.ManagedValue managed => abi.TryClassifyValueTypeReturn(managed)?.Size,
        _ => null
    };

    /// <summary>
    /// 字段在结构体里的存储宽度。AAPCS64 会把 <c>byte</c>/<c>short</c> 提升到
    /// <c>w0</c>（返回分类是 Int32），那是寄存器宽度，不是 rgba 这种按字节排的布局。
    /// </summary>
    private static int? StorageBytes(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 0 } integer => Math.Max(1, integer.Width / 8),
        TypeConstraint.Float { Width: > 0 } floating => Math.Max(1, floating.Width / 8),
        TypeConstraint.Enum { Underlying: { } underlying } => StorageBytes(underlying),
        TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: var name
        } => name switch
        {
            "Boolean" or "Byte" or "SByte" => 1,
            "Int16" or "UInt16" or "Char" => 2,
            "Int32" or "UInt32" or "Single" => 4,
            "Int64" or "UInt64" or "Double" or "IntPtr" or "UIntPtr" => 8,
            _ => null
        },
        _ => null
    };

    /// <summary>
    /// 寄存器宽的整数写进窄整数字段（`mov w1, wC` 的 C 按 64 位定型；TournamentRankInfo 三个 int、第二个寄存器字只有 info_index）：
    /// 多出来的 [start, end) 落在 T 之外、或没有任何字段从那里开始时，写的就是这个字段（低位那段）。值类型等别的宽值不在此列。
    /// </summary>
    private static bool SpareBytes(TypeKey owner, int start, int end, TypeKey context, IInstanceFieldLookup lookup)
    {
        var size = lookup.UnboxedInstanceSize(owner, context);
        for (var offset = start; offset < end; offset++)
        {
            if (size is { } total && offset >= total)
            {
                return true;
            }

            if (lookup.FindInstanceField(owner, offset, context) is not null)
            {
                return false;
            }
        }

        return true;
    }

    private static int? FieldBytes(TypeConstraint type, IAbiLayoutClassifier abi) =>
        StorageBytes(type)
        ?? ValueBytes(type, abi)
        ?? (type is TypeConstraint.NativePointer ? RegisterLanes.LaneBytes : null);

    private static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        return max + 1;
    }
}
