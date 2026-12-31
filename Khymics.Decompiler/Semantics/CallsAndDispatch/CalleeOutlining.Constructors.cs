using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 内联的构造函数。IL 的 <c>newobj</c> 一定调用 T 的某个实例构造函数（ECMA-335 III.4.21）；二进制里
/// <c>Object::New(klass)</c> 之后看不到这次调用，就是构造被 clang 内联了——构造体对新对象的写留在调用方里，
/// 空的默认构造则整个被消掉。
///
/// 分配之后对新对象的字段写当触发点，候选是 T 的实例构造函数，按它们自己的函数体逐路径比对（与反内联同一套
/// <see cref="OutlineMatcher"/>）；对上了就把那段写换成 <c>x = new T(args)</c>（反内联在所有分配折叠之后，直接写成 new）。
/// 几处分配汇合到同一段构造尾巴时，到达汇合点的那几次分配随之没人读，收尾的死代码删除拿掉它们。都对不上、而 T 有体里
/// 没有任何效果的无参构造时，就是 <c>new T()</c>：分配本身换成它，之后的字段写照旧是对象上的赋值。
/// 判据只来自元数据（构造函数、访问性）与被调方自己的代码，不按类型名 / 字段名。
/// </summary>
public static partial class CalleeOutliningFolding
{
    /// <summary>
    /// 分配之后没有构造调用的对象：局部 → 分配的类型。局部的每次赋值都是同一 T 的分配、或拷贝同组的局部
    /// （clang 把几处分配的同一段构造尾巴合并时，φ 汇合的那颗值）。方法里出现 T 的 <c>.ctor</c> 调用，或这组局部
    /// 被交给没解析出目标的调用（可能就是那次构造），这个类型整组都不算。
    /// </summary>
    private static Dictionary<int, TypeKey> CtorlessAllocations(SemanticMethod method)
    {
        var assignments = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                if (!assignments.TryGetValue(local.Id, out var values))
                {
                    assignments[local.Id] = values = [];
                }

                values.Add(value);
            }
        }

        var definitions = SemanticDefinitions.Collect(method);
        var types = new Dictionary<int, TypeKey>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (id, values) in assignments)
            {
                if (types.ContainsKey(id))
                {
                    continue;
                }

                TypeKey? common = null;
                foreach (var value in values)
                {
                    TypeKey? type = value switch
                    {
                        SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.ObjectNew,
                            Type: TypeConstraint.ManagedReference { Type: { } allocated }
                        } => allocated,
                        // 类型在 klass 那一颗实参上（共享泛型里嵌套类型的分配，g4 BigoBaseAd<T>.GetBid：结果局部的类型这时还是整数）。
                        SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ObjectNew, Arguments: [var klass, ..] } =>
                            AllocationCtorFolding.TypeOfUnknownNew(value, definitions, followLocals: false),
                        SemanticExpression.Local { Id: var source } when types.TryGetValue(source, out var copied) => copied,
                        _ => null
                    };
                    if (type is not { } known || common is { } seen && !TypeKey.SameDefinition(seen, known))
                    {
                        common = null;
                        break;
                    }

                    common = known;
                }

                if (common is { } found)
                {
                    types[id] = found;
                    changed = true;
                }
            }
        }

        if (types.Count == 0)
        {
            return types;
        }

        var constructed = new List<TypeKey>();
        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            switch (node)
            {
                case SemanticExpression.Call { Method: { Name: ".ctor" } constructor }:
                    constructed.Add(constructor.DeclaringType);
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var arguments } intrinsic
                    when name.StartsWith("call.", StringComparison.Ordinal)
                        && intrinsic.Operation is not (RuntimeOperation.ObjectNew or RuntimeOperation.WriteBarrier
                            or RuntimeOperation.MemoryBarrier or RuntimeOperation.ClassInit or RuntimeOperation.MetadataInit):
                    foreach (var argument in arguments)
                    {
                        if (argument is SemanticExpression.Local { Id: var id } && types.TryGetValue(id, out var passed))
                        {
                            constructed.Add(passed);
                        }
                    }

                    break;
            }
        }

        foreach (var id in types.Keys.ToArray())
        {
            if (constructed.Any(type => TypeKey.SameDefinition(type, types[id])))
            {
                types.Remove(id);
            }
        }

        return types;
    }

    /// <summary>
    /// 分配之后对新对象的字段写：内联构造的触发点，候选取分配类型的实例构造函数。构造体的第一步也可以是对新对象的一次直接调用
    /// （MaxMediationAdapter 的 <c>new MaxAdInfo(adInfo)</c>，构造体就是 <c>Update(maxNativeInfo)</c>），那次调用同样是触发点。
    /// </summary>
    private static IEnumerable<Trigger> ConstructionTriggers(
        SemanticBlock block,
        int index,
        Dictionary<int, TypeKey> constructions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ICalleeOutliningFacts facts)
    {
        static SemanticExpression.Local? UnwrapReceiverLocal(SemanticExpression? expr) =>
            expr is SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Local castLocal }
                ? castLocal
                : expr as SemanticExpression.Local;

        var statement = block.Statements[index];
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Receiver: var rawFieldReceiver, Key: var key }
            }
            && UnwrapReceiverLocal(rawFieldReceiver) is { Id: var id } receiver
            && (constructions.TryGetValue(id, out var type)
                || TryLocalBlockAllocation(block, index, id, definitions, out type))
            && facts.ResolveField(key) is { } member)
        {
            yield return new Trigger(member, receiver, type);
        }

        var called = statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.Call call } => call,
            SemanticStatement.Assign { Value: SemanticExpression.Call call } => call,
            _ => null
        };
        // 构造体里调虚方法（`AsInt = aData`）或直接基类构造（`GameAction..ctor`）也是这样：新对象的类型是确定的。
        if (called is { Method: { } target, Receiver: var rawCallReceiver }
            && UnwrapReceiverLocal(rawCallReceiver) is { Id: var calleeId } callee
            && (constructions.TryGetValue(calleeId, out var calleeType)
                || TryLocalBlockAllocation(block, index, calleeId, definitions, out calleeType))
            && facts.ResolveMethod(target) is { } method)
        {
            yield return new Trigger(method, callee, calleeType);
        }
    }

    /// <summary>
    /// 同一局部在不同分支里分配不同派生类（如工厂方法多分支均写入 <c>x21 = object_new(SubClass_k); x21..ctor(baseArgs)</c>）：
    /// 全方法口径的 <see cref="CtorlessAllocations"/> 因多类型合并为空，但本块内紧邻分配处的对象类型完全确定。
    /// </summary>
    private static bool TryLocalBlockAllocation(
        SemanticBlock block,
        int beforeIndex,
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out TypeKey allocatedType)
    {
        allocatedType = default;
        for (var j = beforeIndex - 1; j >= 0; j--)
        {
            var prev = block.Statements[j];
            if (prev is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var value }
                && assigned == localId)
            {
                TypeKey? type = value switch
                {
                    SemanticExpression.RuntimeIntrinsic
                    {
                        Operation: RuntimeOperation.ObjectNew,
                        Type: TypeConstraint.ManagedReference { Type: { } known }
                    } => known,
                    SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ObjectNew } =>
                        AllocationCtorFolding.TypeOfUnknownNew(value, definitions, followLocals: false),
                    _ => null
                };
                if (type is not { Name.Length: > 0 } found)
                {
                    return false;
                }

                // 若本块分配与当前触发点之间已经调过该类型自己的构造函数或把该局部传给可能初始化它的未知调用，则不算未构造分配。
                for (var k = j + 1; k < beforeIndex; k++)
                {
                    if (SemanticExpressionWalk.All(block.Statements[k]).Any(node =>
                        (node is SemanticExpression.Call { Method: { Name: ".ctor", DeclaringType: var dt } }
                            && TypeKey.SameDefinition(dt, found))
                        || (node is SemanticExpression.RuntimeIntrinsic { Name: var callName, Arguments: var callArgs } intr
                            && callName.StartsWith("call.", StringComparison.Ordinal)
                            && intr.Operation is not (RuntimeOperation.ObjectNew or RuntimeOperation.WriteBarrier or RuntimeOperation.MemoryBarrier or RuntimeOperation.ClassInit or RuntimeOperation.MetadataInit)
                            && !callArgs.IsDefaultOrEmpty
                            && callArgs.Any(a => a is SemanticExpression.Local { Id: var aid } && aid == localId))))
                    {
                        return false;
                    }
                }

                allocatedType = found;
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 已经写成 <c>x = new T()</c> 的分配（基类构造还是一次调用，分配和它已经折在一起）：之后写 x 上从这里访问不到的成员，
    /// 源码写不出这句，只能是 T 的带参构造被内联了（<c>new SkillAction(data)</c> 里 <c>SkillData = data</c>）。局部 → T，局部只赋值这一次。
    /// </summary>
    private static Dictionary<int, TypeKey> ArgumentlessNewObjects(SemanticMethod method)
    {
        var result = new Dictionary<int, TypeKey>();
        var writes = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                writes[local.Id] = writes.GetValueOrDefault(local.Id) + 1;
                if (value is SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: true, Members.IsDefaultOrEmpty: true, Type: TypeConstraint.ManagedReference, ObjectType: var type })
                {
                    result[local.Id] = type;
                }
            }
        }

        foreach (var (id, count) in writes)
        {
            if (count != 1)
            {
                result.Remove(id);
            }
        }

        return result;
    }

    private static IEnumerable<Trigger> InaccessibleWritesToNewObject(
        SemanticStatement statement,
        Dictionary<int, TypeKey> allocated,
        MethodKey caller,
        ICalleeOutliningFacts facts)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Receiver: SemanticExpression.Local { Id: var id } receiver, Key: var key }
            })
        {
            yield break;
        }

        TypeKey? constructed = null;
        if (allocated.TryGetValue(id, out var allocatedType))
        {
            constructed = allocatedType;
        }
        else if (receiver.Type is TypeConstraint.ManagedValue { Type: var valueType }
            && !FactDbSemanticAdapters.IsPrimitiveValueType(valueType))
        {
            // 只读/私有字段落在值类型局部上（如 readonly struct UniTask.Awaiter 的 `awaiter.task = task`）：
            // C# 源码里写不出对只读/私有结构体字段的直接赋值（CS0191 / CS0122），它来自内联的值类型构造函数。
            constructed = valueType;
        }

        if (constructed is { } type
            && facts.ResolveField(key) is { } member
            && facts.IsWritable(caller, member) == false)
        {
            yield return new Trigger(member, receiver, type);
        }
    }

    /// <summary>
    /// 派生类构造里被内联的直接基类构造。C# 的构造一定先调直接基类的某个构造（ECMA-334 §15.11），体里却看不到时就是内联了：
    /// <list type="bullet">
    /// <item>this 上的构造调用落在更上面的类型（<c>BulletNormal() : base(UnitType.Bullet)</c>，UnitType 其实是 BulletBase() 传给 UnitBase 的）；</item>
    /// <item>直接基类没有可访问的无参构造（隐式的 <c>: base()</c> 编不过）、体里在写 this 的字段（<c>HpRecoverSkillAction(SkillData data) : base(data)</c>）。</item>
    /// </list>
    /// 候选取直接基类的实例构造函数，写回之后发射成 <c>: base(args)</c>。
    /// </summary>
    private static IEnumerable<Trigger> BaseConstructorTriggers(
        SemanticStatement statement,
        SemanticMethod method,
        ICalleeOutliningFacts facts)
    {
        if (method.IsStatic
            || !string.Equals(method.Method.Name, ".ctor", StringComparison.Ordinal)
            || facts.BaseType(method.Method.DeclaringType) is not { } direct
            || CallsConstructorOf(method, direct))
        {
            yield break;
        }

        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.Call { Method: { Name: ".ctor" } constructor, Receiver: SemanticExpression.Parameter { Index: < 0 } receiver }
            }
            && !TypeKey.SameDefinition(constructor.DeclaringType, method.Method.DeclaringType)
            && facts.ResolveMethod(constructor) is { } called)
        {
            yield return new Trigger(called, receiver, null, direct);
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Index: < 0 } written, Key: var key }
            }
            && facts.ResolveField(key) is { } field
            && facts.Constructors(method.Method, direct).Any(candidate =>
                !candidate.ParameterTypes.IsDefault
                    ? candidate.ParameterTypes.Length > 0
                    : facts.Body(candidate) is { } body && body.Parameters.Any(parameter => parameter.Index >= 0)))
        {
            yield return new Trigger(field, written, null, direct);
        }
    }

    private static bool CallsConstructorOf(SemanticMethod method, TypeKey type) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.Roots)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(node => node is SemanticExpression.Call { Method: { Name: ".ctor" } constructor, Receiver: SemanticExpression.Parameter { Index: < 0 } }
                && TypeKey.SameDefinition(constructor.DeclaringType, type));

    /// <summary>
    /// 构造效果没有对上任何带参构造的分配：T 有可访问、体里没有任何效果（只调了空的基类构造）的无参构造时，
    /// 就是 <c>new T()</c>——分配语句换成 <c>x = new T()</c>。
    /// </summary>
    private static SemanticMethod? TryEmptyConstructors(
        SemanticMethod method,
        Dictionary<int, TypeKey> constructions,
        ICalleeOutliningFacts facts)
    {
        if (constructions.Count == 0)
        {
            return null;
        }

        var empty = new Dictionary<TypeKey, (OutliningCandidate Candidate, SemanticMethod Template)?>();
        var inserted = 0;
        var blocks = new List<SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                statements?.Add(statement);
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ObjectNew }
                    }
                    || !constructions.TryGetValue(target.Id, out var type))
                {
                    continue;
                }

                if (!empty.TryGetValue(type, out var constructor))
                {
                    empty[type] = constructor = EmptyParameterlessConstructor(method.Method, type, facts);
                }

                if (constructor is not { } found)
                {
                    continue;
                }

                if (statements is null)
                {
                    statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                    statements.AddRange(block.Statements.Take(index + 1));
                }

                // 写回在所有分配折叠之后：分配本身直接换成 `x = new T()`。
                statements[^1] = new SemanticStatement.Assign(
                    target,
                    new SemanticExpression.NewObject(
                        type,
                        [],
                        new TypeConstraint.ManagedReference(type, statement.Evidence),
                        statement.Evidence),
                    statement.Evidence);
                inserted++;
                Trace(1, method, $"空构造 {found.Candidate.Method}（分配到 {target.Id}）");
            }

            blocks.Add(statements is null ? block : block with { Statements = statements.ToImmutable() });
        }

        return inserted == 0 ? null : SemanticReachability.WithBlocks(method, blocks);
    }

    private static (OutliningCandidate Candidate, SemanticMethod Template)? EmptyParameterlessConstructor(
        MethodKey caller,
        TypeKey type,
        ICalleeOutliningFacts facts)
    {
        foreach (var candidate in facts.Constructors(caller, type))
        {
            if (facts.Body(candidate) is { } template
                && template.Parameters.All(parameter => parameter.Index < 0)
                && IsEffectFree(template, facts))
            {
                return (candidate, template);
            }
        }

        return null;
    }

    /// <summary>体里没有任何效果：只有返回、跳转，和纯读取器的调用（空的基类构造）。</summary>
    private static bool IsEffectFree(SemanticMethod template, ICalleeOutliningFacts facts) =>
        template.Blocks.SelectMany(block => block.Statements).All(statement => statement switch
        {
            SemanticStatement.Return { Value: null } or SemanticStatement.Branch => true,
            SemanticStatement.Expression { Value: SemanticExpression.Call call } => facts.PureReads(call) is { IsEmpty: true },
            _ => false
        });
}
