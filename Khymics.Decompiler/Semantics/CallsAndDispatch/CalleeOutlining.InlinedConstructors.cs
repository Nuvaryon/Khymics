using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 内联的无参构造体（字段初始化器）。C# 的 <c>new T()</c> 一定跑 T 的无参构造，派生类的构造一定先跑基类的无参构造
/// （隐式的 <c>: base()</c>）；clang 把它们内联之后，构造体对 this 的那几句写留在了调用方：
/// <list type="bullet">
/// <item>分配处：<c>x = new T(); x._enableUserMessageingPlatform = NOT_SET; x._enableATTAuthorization = true;</c>
/// ——这几句就是 <c>new T()</c> 自己做的事，留着既重复，写的又是 T 的私有字段（trench Yodo1AdBuildConfig 的对象初始化器，CS0122）；</item>
/// <item>派生类构造：sanandreas 十几个武器类的构造体全是 Weapon 的字段初始化（<c>m_lastRaycastWeaponAttackParams.… = null</c>，私有）。</item>
/// </list>
/// 拿那个构造自己的函数体当模板（同一会话提升）：模板只能是直线的若干句「this 上的值类型字段链 = 值」（值里读到 this 的，调用方那句也读到对象，对不上）；
/// 在调用方从分配之后（派生类构造：从入口起）往下找同一条字段链（按 metadata 字段身份比，IR 的字段键常写成接收者的静态类型）、
/// 同一个值的第一次写，在第一次以别的方式碰到这个对象之前全找到才删——那就是内联进来的构造体。派生类构造沿基类链逐层做。
/// 判据只来自元数据（构造函数、基类关系、字段身份）与构造函数自己的代码。
/// </summary>
public static partial class CalleeOutliningFolding
{
    private const int MaxConstructorChain = 8;

    /// <summary>模板里的一句字段写：从 this 往下的字段链（metadata 字段身份）与写进去的值。</summary>
    private sealed record ConstructorStore(ImmutableArray<string> Path, SemanticExpression Value);

    /// <summary>
    /// 访问器折回之前也做一次：构造体对 this 的写若配得上 setter（链式的也算），那一步会先把它们写成 setter 调用，到反内联时就对不上模板了。
    /// </summary>
    internal static SemanticMethod DropInlinedConstructors(SemanticMethod method, ICalleeOutliningFacts? facts) =>
        facts is null || method.Blocks.Count == 0 ? method : DropInlinedParameterlessConstructors(method, facts, out _);

    private static SemanticMethod DropInlinedParameterlessConstructors(
        SemanticMethod method,
        ICalleeOutliningFacts facts,
        out int dropped)
    {
        dropped = 0;
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method);
        var changed = false;
        var templates = new Dictionary<TypeKey, List<ConstructorStore>?>();

        // 分配处的 new T()。
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < blocks[block.Id].Statements.Length; index++)
            {
                if (blocks[block.Id].Statements[index] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local created,
                        Value: SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: true, Type: TypeConstraint.ManagedReference, ObjectType: var type }
                    })
                {
                    continue;
                }

                var id = created.Id;
                Func<SemanticExpression, bool> isCreated = expression => expression is SemanticExpression.Local local && local.Id == id;
                if (!HasAnyFollowingFieldStore(blocks, predecessors, block.Id, index + 1, isCreated))
                {
                    continue;
                }

                foreach (var owner in ConstructorChain(type, facts))
                {
                    if (Template(method.Method, owner, facts, templates) is not { } template)
                    {
                        Trace(2, method, $"new {type.Name}：{owner} 的无参构造不是字段初始化的形状");
                        break;
                    }

                    if (template.Count == 0)
                    {
                        continue;
                    }

                    if (!DropStores(blocks, predecessors, block.Id, index + 1, isCreated, template, facts))
                    {
                        Trace(2, method, $"new {type.Name}：{owner} 的无参构造（{template.Count} 句）在分配之后对不上");
                        break;
                    }

                    Trace(1, method, $"删掉 new {type.Name} 之后内联的构造 {owner}（{template.Count} 句）");
                    changed = true;
                    dropped++;
                }
            }
        }

        // 派生类的实例构造：入口块里内联进来的基类无参构造。
        if (!method.IsStatic
            && string.Equals(method.Method.Name, ".ctor", StringComparison.Ordinal)
            && blocks.ContainsKey(method.EntryBlockId)
            && !CallsBaseConstructor(method)
            && facts.BaseType(method.Method.DeclaringType) is { } baseType
            && HasAnyFollowingFieldStore(blocks, predecessors, method.EntryBlockId, 0, static expression => expression is SemanticExpression.Parameter { Index: < 0 }))
        {
            foreach (var owner in ConstructorChain(baseType, facts))
            {
                if (Template(method.Method, owner, facts, templates) is not { } template)
                {
                    Trace(2, method, $"基类 {owner} 的无参构造不是字段初始化的形状");
                    break;
                }

                if (template.Count == 0)
                {
                    continue;
                }

                if (!DropStores(blocks, predecessors, method.EntryBlockId, 0, expression => expression is SemanticExpression.Parameter { Index: < 0 }, template, facts))
                {
                    Trace(2, method, $"基类 {owner} 的无参构造（{template.Count} 句）在入口对不上");
                    break;
                }

                Trace(1, method, $"删掉内联的基类构造 {owner}（{template.Count} 句）");
                changed = true;
                dropped++;
            }
        }

        return changed ? SemanticReachability.KeepReachable(method, blocks) : method;
    }

    /// <summary>类型自己，再沿基类链往上（构造体可能没有把基类构造内联进去，调用方却内联了）。</summary>
    private static IEnumerable<TypeKey> ConstructorChain(TypeKey type, ICalleeOutliningFacts facts)
    {
        TypeKey? current = type;
        for (var depth = 0; depth < MaxConstructorChain && current is { } next; depth++)
        {
            yield return next;
            current = facts.BaseType(next);
        }
    }

    /// <summary>体里还留着对 this 的构造调用：基类构造没被内联（或带了实参），不是这里的形状。</summary>
    private static bool CallsBaseConstructor(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.Roots)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(node => node is SemanticExpression.Call { Method.Name: ".ctor", Receiver: SemanticExpression.Parameter { Index: < 0 } });

    /// <summary>
    /// 类型的无参实例构造当模板：直线体里只有 this 上值类型字段链的写（与 return）。拿不到、或不是这个形状时为 null；
    /// 空构造（什么都不写）是空表——它内联之后不留痕迹，继续看它的基类。
    /// </summary>
    private static List<ConstructorStore>? Template(
        MethodKey caller,
        TypeKey type,
        ICalleeOutliningFacts facts,
        Dictionary<TypeKey, List<ConstructorStore>?> cache)
    {
        if (cache.TryGetValue(type, out var known))
        {
            return known;
        }

        if (string.Equals(type.Namespace, "System", StringComparison.Ordinal)
            && type.Name is "Object" or "ValueType")
        {
            var empty = new List<ConstructorStore>();
            cache[type] = empty;
            return empty;
        }

        List<ConstructorStore>? stores = null;
        // 先按元数据形参数量过滤出无参构造再提升函数体，避免对带参重载（如 Protobuf 复制构造）白做整套 600 趟反编译。
        var body = facts.Constructors(caller, type)
            .Where(candidate => candidate.ParameterTypes.IsDefaultOrEmpty)
            .Select(facts.Body)
            .FirstOrDefault(candidate => candidate is not null && candidate.Parameters.All(parameter => parameter.Index < 0));
        if (body is not null && StraightLine(body) is { } statements)
        {
            stores = [];
            var pureConstants = new Dictionary<int, SemanticExpression.Constant>();
            foreach (var statement in statements)
            {
                if (statement is SemanticStatement.Return { Value: null })
                {
                    continue;
                }

                // 基类的无参构造调用：内联到分配处之后那次调用已经和分配合成了 new T()（`InitStage() : base(StageType.InitStage)` 里基类带参的构造又被内联进来）。
                if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method.Name: ".ctor", Receiver: SemanticExpression.Parameter { Index: < 0 }, Arguments.IsDefaultOrEmpty: true } })
                {
                    continue;
                }

                // 直线体里只存纯常量的临时局部（如 PackedLaneScalarization + ConstantPoolFolding 留下的标量常量局部）：记录并代进后续字段写。
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local tempLocal, Value: var assignedValue })
                {
                    if (assignedValue is SemanticExpression.Constant constVal)
                    {
                        pureConstants[tempLocal.Id] = constVal;
                        continue;
                    }

                    pureConstants.Remove(tempLocal.Id);
                }

                if (ConstructorWrite(statement) is var (target, value)
                    && StorePath(target, expression => expression is SemanticExpression.Parameter { Index: < 0 }, facts) is { } path)
                {
                    var resolvedValue = pureConstants.Count == 0
                        ? value
                        : SemanticExpressionMap.Map(value, node =>
                            node is SemanticExpression.Local loc && pureConstants.TryGetValue(loc.Id, out var c) ? c : node);
                    stores.Add(new ConstructorStore(path, resolvedValue));
                    continue;
                }

                if (TraceLevel >= 2)
                {
                    Console.Error.WriteLine($"[outline] {type} 的无参构造里不是 this 上字段链的写：{SemanticDump.Statement(statement)}{(statement is SemanticStatement.Assign { Target: var written } ? " 键：" + string.Join(" / ", SemanticExpressionWalk.All(written).OfType<SemanticExpression.Field>().Select(field => $"{field.Key.DeclaringType}::{field.Key.Name}#{field.Key.Token:X}→{(facts.ResolveField(field.Key) is null ? "?" : "ok")}")) : "")}");
                }

                stores = null;
                break;
            }
        }
        else if (TraceLevel >= 2)
        {
            Console.Error.WriteLine($"[outline] {type} 的无参构造{(body is null ? "拿不到体" : "不是直线体")}");
        }

        cache[type] = stores;
        return stores;
    }

    /// <summary>入口起一直无条件跳到底、走遍所有块的体（调用是块终结符，基类构造调用之后就是新的一块）：这几块的语句，不含跳转。</summary>
    private static List<SemanticStatement>? StraightLine(SemanticMethod body)
    {
        var blocks = body.Blocks.ToDictionary(block => block.Id);
        var statements = new List<SemanticStatement>();
        var visited = new HashSet<int>();
        for (var current = body.EntryBlockId; blocks.TryGetValue(current, out var block) && visited.Add(current);)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.Branch { TargetBlock: var next })
            {
                statements.AddRange(block.Statements[..^1]);
                current = next;
                continue;
            }

            statements.AddRange(block.Statements);
            return visited.Count == blocks.Count ? statements : null;
        }

        return null;
    }

    // 构造模板和调用方可能在访问器折叠的不同阶段。只有已证实为内联写入的 setter 才具有字段写语义。
    private static (SemanticExpression.Field Field, SemanticExpression Value)? ConstructorWrite(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Field field, Value: var value } => (field, value),
            SemanticStatement.Expression { Value: SemanticExpression.Call
                {
                    InlinedAccessor: InlinedAccessorKind.Setter, InlinedField: { } key, Receiver: { } receiver,
                    Arguments: [var value], StructureReturn: null, HiddenMethodInfo: null
                } call } => (new SemanticExpression.Field(key, receiver, false, value.Type, call.Evidence), value),
            _ => null
        };

    /// <summary>
    /// 廉价前置预检：与 <see cref="DropStores"/> 按完全相同的直线控制流与停止条件扫描，
    /// 确认在对象首次被别处引用或遇到分支之前至少存在一条经该对象的字段写；
    /// 若一条也没有，则不可能匹配任何非空构造模板，直接跳过昂贵的被调构造函数体提升。
    /// </summary>
    private static bool HasAnyFollowingFieldStore(
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, HashSet<int>> predecessors,
        int blockId,
        int start,
        Func<SemanticExpression, bool> isRoot)
    {
        var visited = new HashSet<int>();
        for (var current = blockId; visited.Add(current) && blocks.TryGetValue(current, out var block);)
        {
            for (var index = current == blockId ? start : 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (ConstructorWrite(statement) is var (targetField, value)
                    && !Mentions(value, isRoot)
                    && FieldChainStartsAt(targetField, isRoot))
                {
                    return true;
                }

                if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method.Name: ".ctor", Receiver: { } constructed, Arguments.IsDefaultOrEmpty: true } }
                    && isRoot(constructed))
                {
                    continue;
                }

                if (SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).Any(isRoot))
                {
                    return false;
                }
            }

            if (block.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next }
                || !predecessors.TryGetValue(next, out var incoming)
                || incoming.Count != 1)
            {
                break;
            }

            current = next;
        }

        return false;

        static bool FieldChainStartsAt(SemanticExpression.Field field, Func<SemanticExpression, bool> rootPredicate)
        {
            SemanticExpression? cursor = field;
            while (cursor is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
            {
                if (rootPredicate(receiver))
                {
                    return true;
                }

                cursor = receiver;
            }

            return false;
        }
    }

    /// <summary>
    /// 从 <paramref name="blockId"/> 的 <paramref name="start"/> 起往下（块尾无条件跳到只有它一个前驱的块就接着往下，那还是同一段直线代码），
    /// 记每条字段链第一次被写的那句；碰到以别的方式提到这个对象的语句、或分支，就停（之后的写可能是用户代码）。
    /// 模板的每一句都找到同链、同值的写，就把它们删掉；有一句找不到就整组不动。
    /// </summary>
    private static bool DropStores(
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, HashSet<int>> predecessors,
        int blockId,
        int start,
        Func<SemanticExpression, bool> isRoot,
        List<ConstructorStore> template,
        ICalleeOutliningFacts facts)
    {
        var first = new Dictionary<string, (int Block, int Index, SemanticExpression Value)>(StringComparer.Ordinal);
        var visited = new HashSet<int>();
        var sawMemoryWrite = false;
        for (var current = blockId; visited.Add(current) && blocks.TryGetValue(current, out var block);)
        {
            var stopped = false;
            for (var index = current == blockId ? start : 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (ConstructorWrite(statement) is var (target, value)
                    && StorePath(target, isRoot, facts) is { } path
                    && !Mentions(value, isRoot))
                {
                    var pathKey = string.Join("/", path);
                    if (HasPrefixConflict(first.Keys, pathKey) || (sawMemoryWrite && ReadsMemory(value)))
                    {
                        stopped = true;
                        break;
                    }

                    first.TryAdd(pathKey, (current, index, value));
                    continue;
                }

                // 分配之后紧跟的无参构造调用（基类的，还没和分配合成 new T()）：内联进来的那几句写就在它后面。
                if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method.Name: ".ctor", Receiver: { } constructed, Arguments.IsDefaultOrEmpty: true } }
                    && isRoot(constructed))
                {
                    continue;
                }

                if (SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).Any(isRoot))
                {
                    stopped = true;
                    break;
                }

                if (WritesMemory(statement))
                {
                    sawMemoryWrite = true;
                }
            }

            if (stopped
                || block.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next }
                || !predecessors.TryGetValue(next, out var incoming)
                || incoming.Count != 1)
            {
                break;
            }

            current = next;
        }

        static bool HasPrefixConflict(IEnumerable<string> existingKeys, string pathKey)
        {
            foreach (var existing in existingKeys)
            {
                if (existing.Length != pathKey.Length
                    && (pathKey.StartsWith(existing + "/", StringComparison.Ordinal)
                        || existing.StartsWith(pathKey + "/", StringComparison.Ordinal)))
                {
                    return true;
                }
            }

            return false;
        }

        static bool ReadsMemory(SemanticExpression expr) =>
            SemanticExpressionWalk.All(expr).Any(node =>
                node is SemanticExpression.Field
                    or SemanticExpression.ArrayElement
                    or SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] });

        static bool WritesMemory(SemanticStatement stmt) =>
            stmt is SemanticStatement.StoreIntrinsic
                || stmt is SemanticStatement.Assign { Target: not SemanticExpression.Local }
                || SemanticExpressionWalk.All(stmt).Any(node =>
                    node is SemanticExpression.Call
                        or SemanticExpression.NewObject
                        or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or ['s', 't', 'o', 'r', 'e', '.', ..] });

        var removed = new HashSet<(int Block, int Index)>();
        foreach (var store in template)
        {
            if (!first.TryGetValue(string.Join("/", store.Path), out var site)
                || !SameStoredValue(site.Value, store.Value)
                || !removed.Add((site.Block, site.Index)))
            {
                return false;
            }
        }

        foreach (var touched in removed.Select(item => item.Block).Distinct().ToList())
        {
            var block = blocks[touched];
            blocks[touched] = block with { Statements = [.. block.Statements.Where((_, index) => !removed.Contains((touched, index)))] };
        }

        return true;
    }

    /// <summary>
    /// 同一个存进去的值。常量按位型比：调用方的立即数常还停在寄存器的整数位型上（<c>double.NegativeInfinity</c> 是
    /// <c>0xFFF0000000000000</c>），模板里已经定成了浮点；布尔与 0 / 1 同理。
    /// </summary>
    private static bool SameStoredValue(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.Constant { Value: { } first }
        && right is SemanticExpression.Constant { Value: { } second }
        && Bits(first) is { } a
        && Bits(second) is { } b
            ? a == b
            : StructuralEquality.Equal(left, right);

    private static long? Bits(object value) => value switch
    {
        double number => BitConverter.DoubleToInt64Bits(number),
        float number => BitConverter.SingleToInt32Bits(number) & 0xFFFFFFFFL,
        bool flag => flag ? 1 : 0,
        _ => SemanticConstants.TryInt64(value, out var integer) ? integer : null
    };

    private static bool Mentions(SemanticExpression expression, Func<SemanticExpression, bool> isRoot) =>
        SemanticExpressionWalk.All(expression).Any(isRoot);

    /// <summary>字段链 <c>root.f.g</c>（中间各层是值类型）每层的 metadata 字段身份；根不对、或有一层查不到时为 null。</summary>
    private static ImmutableArray<string>? StorePath(
        SemanticExpression target,
        Func<SemanticExpression, bool> isRoot,
        ICalleeOutliningFacts facts)
    {
        var path = new List<string>();
        var current = target;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
        {
            if (facts.ResolveField(field.Key) is not { } member)
            {
                return null;
            }

            path.Add(member.Identity);
            if (isRoot(receiver))
            {
                path.Reverse();
                return [.. path];
            }

            if (receiver.Type is not TypeConstraint.ManagedValue)
            {
                return null;
            }

            current = receiver;
        }

        return null;
    }

}
