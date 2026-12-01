using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 分配之后构造被内联、又没能按构造体比回去的对象：<c>Object::New(klass)</c> 后面只剩字段写。T 没有无参构造时写不成 <c>new T()</c>
/// （<see cref="AllocationCtorFolding"/> 因此留着它，反内联也没对上）。这段代码的语义就是「一个未初始化的 T，再写这几个字段」，C# 里正好有这个 API。
/// 判据只看运行时操作是 ObjectNew，类实参照原样发（可以是几个类之间的选择）。
/// </summary>
public static class LeftoverAllocationFolding
{
    internal const string UninitializedName = "GetUninitializedObject";

    private static readonly MethodKey Uninitialized = new(
        new TypeKey("mscorlib.dll", "System.Runtime.CompilerServices", "RuntimeHelpers"),
        UninitializedName);

    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = SinkClassChoices(method, lookup);
        var definitions = SemanticDefinitions.Collect(method);
        var changed = false;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            for (var index = 0; index < statements.Count; index++)
            {
                var next = SemanticExpressionRewrite.Statement(statements[index], expression => Rewrite(expression, definitions, lookup as IConstructorSignatureLookup));
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            blocks.Add(block with { Statements = statements.ToImmutable() });
        }

        return changed ? AccessPathFolding.WithBlocks(method, blocks) : method;
    }

    /// <summary>
    /// 几个类共用一段构造尾巴：各条路只装 klass（<c>x8 = BulletNormal</c> / <c>x8 = BulletSky</c>），汇合处 <c>x0 = object_new(x8); x0..ctor(args)</c>。
    /// 每条路就是一次 <c>new T(args)</c>。构造常是基类的那一个（派生类的构造体里只有 <c>base(args)</c>，内联了）：T 能赋给它的声明类型就行。
    /// </summary>
    private static SemanticMethod SinkClassChoices(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                list.Add(block.Id);
            }
        }

        var reads = new Dictionary<int, int>();
        foreach (var local in method.Blocks.SelectMany(block => block.Statements).SelectMany(ReadLocals))
        {
            reads[local] = reads.GetValueOrDefault(local) + 1;
        }

        var changed = false;
        foreach (var join in method.Blocks.ToList())
        {
            if (Allocation(blocks[join.Id]) is not var (result, chooser, constructor, arguments, at, constructed)
                || reads.GetValueOrDefault(chooser.Id) != 1
                || !predecessors.TryGetValue(join.Id, out var arms)
                || arms.Count < 2)
            {
                continue;
            }

            // 实参得在各条路上就算好了，不能用到汇合块里新算的值。
            var localInJoin = blocks[join.Id].Statements.Take(at)
                .OfType<SemanticStatement.Assign>()
                .Select(assign => assign.Target)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();
            if (arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Any(local => localInJoin.Contains(local.Id)))
            {
                continue;
            }

            var plans = new List<(int Arm, int Index, TypeKey Type)>();
            foreach (var arm in arms)
            {
                var statements = blocks[arm].Statements;
                var index = statements.Length - 1;
                while (index >= 0
                    && !(statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == chooser.Id))
                {
                    index--;
                }

                if (index < 0
                    || SemanticReachability.StatementSuccessors(blocks[arm]).Distinct().Count() != 1
                    || statements[index] is not SemanticStatement.Assign { Value: var klass }
                    || AllocationCtorFolding.TypeOfUnknownNew(
                        new SemanticExpression.RuntimeIntrinsic("object_new", [klass], klass.Type, klass.Evidence),
                        new Dictionary<int, SemanticExpression>(),
                        followLocals: false) is not { } type
                    || constructor.Method is { DeclaringType: var owner } && lookup?.IsAssignableTo(type, owner, method.Method.DeclaringType) == false)
                {
                    plans.Clear();
                    break;
                }

                plans.Add((arm, index, type));
            }

            if (plans.Count != arms.Count)
            {
                continue;
            }

            foreach (var (arm, index, type) in plans)
            {
                var statements = blocks[arm].Statements;
                var own = AllocationCtorFolding.InlinedParameterlessConstructor(type, constructor.Method?.DeclaringType, arguments.Length, lookup as IConstructorSignatureLookup);
                var created = new SemanticExpression.NewObject(
                    type,
                    own ? [] : arguments,
                    new TypeConstraint.ManagedReference(type, constructor.Evidence),
                    constructor.Evidence,
                    own ? default : constructor.ParameterTypes);
                var kept = statements.RemoveAt(index);
                blocks[arm] = blocks[arm] with
                {
                    Statements = kept.Insert(kept.Length - 1, new SemanticStatement.Assign(result, created, constructor.Evidence))
                };
            }

            blocks[join.Id] = blocks[join.Id] with { Statements = blocks[join.Id].Statements.RemoveAt(at) };
            var constructedAt = constructed == join.Id ? at : 0;
            blocks[constructed] = blocks[constructed] with { Statements = blocks[constructed].Statements.RemoveAt(constructedAt) };
            changed = true;
        }

        return changed ? AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => blocks[block.Id])) : method;

        static IEnumerable<int> ReadLocals(SemanticStatement statement)
        {
            var target = (statement as SemanticStatement.Assign)?.Target as SemanticExpression.Local;
            return SemanticExpressionWalk.All(statement)
                .OfType<SemanticExpression.Local>()
                .Where(local => !ReferenceEquals(local, target))
                .Select(local => local.Id);
        }

        // 分配和紧跟着的构造：调用切块时构造可能在唯一后继的开头。
        (SemanticExpression.Local Result, SemanticExpression.Local Chooser, SemanticExpression.Call Constructor, ImmutableArray<SemanticExpression> Arguments, int At, int Constructed)? Allocation(
            SemanticBlock block)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local result,
                        Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ObjectNew, Arguments: [SemanticExpression.Local chooser, ..] }
                    })
                {
                    continue;
                }

                var (next, owner) = index + 1 < statements.Length && statements[index + 1] is not SemanticStatement.Branch
                    ? (statements[index + 1], block.Id)
                    : index + 1 < statements.Length
                        && statements[index + 1] is SemanticStatement.Branch { TargetBlock: var target }
                        && predecessors.TryGetValue(target, out var from)
                        && from.Count == 1
                        && blocks[target].Statements.Length > 0
                            ? (blocks[target].Statements[0], target)
                            : (null, -1);
                if (next is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call { Method.Name: ".ctor", Receiver: SemanticExpression.Local receiver } constructor
                    }
                    && receiver.Id == result.Id)
                {
                    return (result, chooser, constructor, constructor.Arguments, index, owner);
                }
            }

            return null;
        }
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IConstructorSignatureLookup? constructors)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ObjectNew, Arguments: [var klass, ..] } allocation)
        {
            return expression;
        }

        var evidence = allocation.Evidence;
        // 尾巴合并把两次 new 收成一次，klass 是选择（`object_new(c ? A : B)`），两边都没有别的构造逻辑：每边一个 new。
        if (SemanticDefinitions.Deref(klass, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] } choice
            && NewOfClass(whenTrue, definitions, constructors) is { } yes
            && NewOfClass(whenFalse, definitions, constructors) is { } no)
        {
            // 两边是不同的类：没有共同的自然类型，交给目标类型。
            return choice with { Arguments = [condition, yes, no], Type = new TypeConstraint.Unknown(evidence) };
        }

        var objectType = new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Object"), evidence);
        var typeArgument = new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Type"), evidence);
        SemanticExpression created = new SemanticExpression.Call(
            Uninitialized,
            Uninitialized.Name,
            null,
            [SemanticDefinitions.Deref(klass, definitions)],
            CallDispatch.Direct,
            objectType,
            evidence,
            [typeArgument]);
        // 转成分配的那个类。类字面量这个表达式自己的类型是 System.Type（它写出来是 `typeof(X)`）：以前拿它当目标，
        // 成了 `(Type)RuntimeHelpers.GetUninitializedObject(typeof(BsonBinaryWriter))`，运行时一转就抛 InvalidCastException。
        return AllocationCtorFolding.TypeOfUnknownNew(
                new SemanticExpression.RuntimeIntrinsic("object_new", [SemanticDefinitions.Deref(klass, definitions)], klass.Type, klass.Evidence),
                new Dictionary<int, SemanticExpression>(),
                followLocals: false) is { } allocated
            ? new SemanticExpression.Unary("cast", created, new TypeConstraint.ManagedReference(allocated, evidence), evidence)
            : allocation.Type is TypeConstraint.ManagedReference { Type: not { Namespace: "System", Name: "Type" } }
                ? new SemanticExpression.Unary("cast", created, allocation.Type, evidence)
                : created;
    }

    private static SemanticExpression.NewObject? NewOfClass(
        SemanticExpression klass,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IConstructorSignatureLookup? constructors) =>
        AllocationCtorFolding.TypeOfUnknownNew(
            new SemanticExpression.RuntimeIntrinsic("object_new", [SemanticDefinitions.Deref(klass, definitions)], klass.Type, klass.Evidence),
            new Dictionary<int, SemanticExpression>(),
            followLocals: false) is { } type
        && constructors?.HasInstanceConstructor(type, 0) == true
            ? new SemanticExpression.NewObject(type, [], new TypeConstraint.ManagedReference(type, klass.Evidence), klass.Evidence)
            : null;
}
