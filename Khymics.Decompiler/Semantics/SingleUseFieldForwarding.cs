using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record SingleUseFieldForwardingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「值类型局部上只读一次的字段 / 纯 getter 投影」代回使用点。
///
/// il2cpp 把 HFA 分量打进标量寄存器，语义层就留下 <c>float y = up.y</c>，真正的除法
/// 却在好几个块之后。前向代入要求紧邻，这条链收不掉。值类型局部是 SSA 单赋值时，
/// 投影不依赖堆上的别名，整方法替换一次和使用一次等价。
/// 引用类型当根的属性读可能隔着一次 setter，不收。
/// </summary>
public static class SingleUseFieldForwarding
{
    public static SingleUseFieldForwardingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var forwards = Collect(method);
        if (forwards.Count == 0)
        {
            return new SingleUseFieldForwardingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } && forwards.ContainsKey(local.Id))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                var next = Rewrite(statement, forwards);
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

        return folded == 0 && rewritten.Count == 0
            ? new SingleUseFieldForwardingResult(method, 0)
            : new SingleUseFieldForwardingResult(
                rewritten.Count == 0
                    ? method
                    : SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static Dictionary<int, SemanticExpression> Collect(SemanticMethod method)
    {
        var defs = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        var definedAt = new Dictionary<int, (int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign)
                {
                    continue;
                }

                defs[local.Id] = defs.GetValueOrDefault(local.Id) + 1;
                values[local.Id] = assign.Value;
                definedAt[local.Id] = (block.Id, index);
            }
        }

        var uses = new Dictionary<int, int>();
        var byRefArguments = new HashSet<int>();
        var mutatedLocals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            SemanticSubstitution.CountUses(statement, uses);
            CollectInPlaceMutatedLocals(statement, mutatedLocals);
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                byRefArguments.UnionWith(ByRefPassedLocals(root, includeUnknownSignatureValueTypes: false));
            }
        }

        var mutations = new Mutations(method);
        var forwards = new Dictionary<int, SemanticExpression>();
        foreach (var (id, value) in values)
        {
            if (defs[id] != 1
                || uses.GetValueOrDefault(id) != 1
                || byRefArguments.Contains(id)
                || mutatedLocals.Contains(id)
                || !IsStableProjection(value, defs)
                || mutations.Between(id, value, definedAt[id]))
            {
                continue;
            }

            forwards[id] = value;
        }

        DropCycles(forwards);
        return forwards;
    }

    /// <summary>
    /// 收集一切被原地改写或取址的局部（如值类型字段写 <c>v.x = 42</c>、值类型接收者调可变方法 <c>v.Mutate()</c>、
    /// <c>&amp;v</c>、<c>StoreIntrinsic</c> 指针目标、以及 lambda 体内的改写）：若把它前递成源投影 <c>s.inner</c>，
    /// 会静默把副本修改变成对源结构体的原地修改。
    /// </summary>
    private static void CollectInPlaceMutatedLocals(SemanticStatement statement, HashSet<int> mutated)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field fieldTarget })
        {
            if (RootKey(fieldTarget) is (false, var localId))
            {
                mutated.Add(localId);
            }
        }
        else if (statement is SemanticStatement.StoreIntrinsic store)
        {
            foreach (var arg in store.Arguments)
            {
                foreach (var node in SemanticExpressionWalk.All(arg))
                {
                    if (node is SemanticExpression.Local local)
                    {
                        mutated.Add(local.Id);
                    }
                }
            }
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            foreach (var node in SemanticExpressionWalk.All(root))
            {
                switch (node)
                {
                    case SemanticExpression.AddressOf addr when RootKey(addr.Target) is (false, var addrLocal):
                        mutated.Add(addrLocal);
                        break;
                    case SemanticExpression.Call { Receiver: { } receiver } call
                        when receiver.Type is TypeConstraint.ManagedValue && !IsPureGetter(call)
                            && RootKey(receiver) is (false, var recvLocal):
                        mutated.Add(recvLocal);
                        break;
                    case SemanticExpression.Call { StructureReturn: { } sret }
                        when RootKey(sret) is (false, var sretLocal):
                        mutated.Add(sretLocal);
                        break;
                    case SemanticExpression.Lambda lambda:
                        foreach (var inner in lambda.BodyStatements)
                        {
                            CollectInPlaceMutatedLocals(inner, mutated);
                        }

                        break;
                }
            }
        }
    }

    /// <summary>
    /// 转发值里提到别的被转发局部时要接着展开；成环（读到未初始化寄存器的退化 IR：<c>a = b.x; b = a.y</c>）就展开不完，
    /// 环上的局部都不转发。
    /// </summary>
    private static void DropCycles(Dictionary<int, SemanticExpression> forwards)
    {
        var state = new Dictionary<int, bool>();
        var cyclic = new HashSet<int>();
        foreach (var id in forwards.Keys.ToArray())
        {
            Visit(id, []);
        }

        foreach (var id in cyclic)
        {
            forwards.Remove(id);
        }

        void Visit(int id, List<int> path)
        {
            if (state.TryGetValue(id, out var done))
            {
                if (!done)
                {
                    cyclic.UnionWith(path.SkipWhile(item => item != id));
                }

                return;
            }

            state[id] = false;
            path.Add(id);
            foreach (var mentioned in SemanticExpressionWalk.All(forwards[id]).OfType<SemanticExpression.Local>())
            {
                if (forwards.ContainsKey(mentioned.Id))
                {
                    Visit(mentioned.Id, path);
                }
            }

            path.RemoveAt(path.Count - 1);
            state[id] = true;
        }
    }

    private static bool IsStableProjection(
        SemanticExpression expression,
        IReadOnlyDictionary<int, int> defs)
    {
        if (!TryRoot(expression, out var root) || !IsStableValue(root.Type))
        {
            return false;
        }

        return root is not SemanticExpression.Local local
            || defs.GetValueOrDefault(local.Id) <= 1;
    }

    /// <summary>
    /// 原地改值类型根的地方。单赋值只说明没有整颗重赋：值类型的实例方法按引用拿 this（<c>en.MoveNext()</c> 推进枚举器、<c>v.Normalize()</c>），
    /// 字段写（<c>v.x = 0</c>）、按引用交出、给形参重新赋值也改它（取值器 <c>get_</c> 只读）。投影只有在定义到使用之间的路上（不再经过定义）
    /// 没有这些改动时才能挪到使用点：<c>Physics.Raycast(ray, out hit); d = hit.distance; … use(d)</c> 照转发，
    /// <c>x = en.Current; en.MoveNext(); use(x)</c> 不转发。读在 lambda 体里（何时执行不知道：sa ChatManager.FilterWithPreprocessors 的
    /// <c>item = en.Current</c> 转发进 lambda 体，成了执行时的 <c>en.Current</c>）、改动在 lambda 体里、或跳转表的后继看不见时，有改动就不转发。
    /// </summary>
    private sealed class Mutations
    {
        private readonly SemanticMethod _method;
        private readonly Dictionary<(bool Parameter, int Id), List<(int Block, int Index)>> _sites = [];
        private readonly HashSet<(bool Parameter, int Id)> _anytime = [];
        private readonly bool _opaque;
        private Dictionary<(int Block, int Index), List<(int Block, int Index)>>? _previous;

        public Mutations(SemanticMethod method)
        {
            _method = method;
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    _opaque |= statement is SemanticStatement.IndirectBranch;
                    if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } store && RootKey(store.Target) is { } stored)
                    {
                        Add(stored, (block.Id, index));
                    }
                    else if (statement is SemanticStatement.StoreIntrinsic storeIntrinsic)
                    {
                        foreach (var arg in storeIntrinsic.Arguments)
                        {
                            foreach (var node in SemanticExpressionWalk.All(arg))
                            {
                                if (RootKey(node) is { } storedKey)
                                {
                                    Add(storedKey, (block.Id, index));
                                }
                            }
                        }
                    }

                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        foreach (var node in SemanticExpressionWalk.All(root))
                        {
                            switch (node)
                            {
                                case SemanticExpression.AddressOf addr when RootKey(addr.Target) is { } addrKey:
                                    Add(addrKey, (block.Id, index));
                                    break;
                                case SemanticExpression.Call { Receiver: { } receiver } call when !IsPureGetter(call) && RootKey(receiver) is { } called:
                                    Add(called, (block.Id, index));
                                    break;
                                case SemanticExpression.Lambda lambda:
                                    foreach (var inner in lambda.BodyStatements)
                                    {
                                        if (inner is SemanticStatement.Assign assign && RootKey(assign.Target) is { } written)
                                        {
                                            _anytime.Add(written);
                                        }
                                        else if (inner is SemanticStatement.StoreIntrinsic lambdaStore)
                                        {
                                            foreach (var arg in lambdaStore.Arguments)
                                            {
                                                foreach (var innerNode in SemanticExpressionWalk.All(arg))
                                                {
                                                    if (RootKey(innerNode) is { } writtenStore)
                                                    {
                                                        _anytime.Add(writtenStore);
                                                    }
                                                }
                                            }
                                        }

                                        foreach (var innerRoot in SemanticExpressionWalk.Roots(inner))
                                        {
                                            foreach (var innerNode in SemanticExpressionWalk.All(innerRoot))
                                            {
                                                if (innerNode is SemanticExpression.AddressOf innerAddr && RootKey(innerAddr.Target) is { } addrWritten)
                                                {
                                                    _anytime.Add(addrWritten);
                                                }
                                                else if (innerNode is SemanticExpression.Call { Receiver: { } innerRecv } innerCall
                                                    && !IsPureGetter(innerCall)
                                                    && RootKey(innerRecv) is { } calledWritten)
                                                {
                                                    _anytime.Add(calledWritten);
                                                }
                                            }

                                            foreach (var byRefId in ByRefPassedLocals(innerRoot, includeUnknownSignatureValueTypes: true))
                                            {
                                                _anytime.Add((false, byRefId));
                                            }
                                        }
                                    }

                                    break;
                            }
                        }

                        foreach (var id in ByRefPassedLocals(root, includeUnknownSignatureValueTypes: true))
                        {
                            Add((false, id), (block.Id, index));
                        }
                    }
                }
            }
        }

        /// <summary>把 <paramref name="id"/> 的定义 <paramref name="value"/> 挪到唯一的使用点，路上会不会改到它的根。</summary>
        public bool Between(int id, SemanticExpression value, (int Block, int Index) definition)
        {
            TryRoot(value, out var root);
            if (RootKey(root) is not { } key)
            {
                return false;
            }

            if (_anytime.Contains(key))
            {
                return true;
            }

            if (!_sites.TryGetValue(key, out var sites))
            {
                return false;
            }

            if (_opaque || UseOf(id) is not { InLambda: false, Point: var use })
            {
                return true;
            }

            if (sites.Contains(use))
            {
                return true;
            }

            // 唯一的定义支配唯一的使用：从使用往回走、走到定义就停，走过的正是定义到使用之间的路。
            var previous = Previous();
            var seen = new HashSet<(int Block, int Index)>();
            var pending = new Stack<(int Block, int Index)>(previous.GetValueOrDefault(use) ?? []);
            while (pending.TryPop(out var point))
            {
                if (point == definition || !seen.Add(point))
                {
                    continue;
                }

                if (sites.Contains(point))
                {
                    return true;
                }

                foreach (var earlier in previous.GetValueOrDefault(point) ?? [])
                {
                    pending.Push(earlier);
                }
            }

            return false;
        }

        private void Add((bool Parameter, int Id) key, (int Block, int Index) site)
        {
            if (!_sites.TryGetValue(key, out var sites))
            {
                _sites[key] = sites = [];
            }

            sites.Add(site);
        }

        private ((int Block, int Index) Point, bool InLambda)? UseOf(int id)
        {
            foreach (var block in _method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } && target == id
                        || !SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local local && local.Id == id))
                    {
                        continue;
                    }

                    var inLambda = SemanticExpressionWalk.All(statement)
                        .OfType<SemanticExpression.Lambda>()
                        .Any(lambda => SemanticExpressionWalk.Children(lambda)
                            .SelectMany(SemanticExpressionWalk.All)
                            .Any(node => node is SemanticExpression.Local local && local.Id == id));
                    return ((block.Id, index), inLambda);
                }
            }

            return null;
        }

        /// <summary>每一句的前驱句。语句为点：块内顺次，块尾接各后继块的第一句；有异常后继的块里每一句都接处理块的第一句。</summary>
        private Dictionary<(int Block, int Index), List<(int Block, int Index)>> Previous()
        {
            if (_previous is { } known)
            {
                return known;
            }

            var previous = new Dictionary<(int Block, int Index), List<(int Block, int Index)>>();
            foreach (var block in _method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var next = index + 1 < block.Statements.Length
                        ? [(block.Id, index + 1)]
                        : SemanticReachability.StatementSuccessors(block).Select(target => (target, 0));
                    foreach (var point in next.Concat(block.ExceptionSuccessors.Select(handler => (handler, 0))))
                    {
                        if (!previous.TryGetValue(point, out var list))
                        {
                            previous[point] = list = [];
                        }

                        list.Add((block.Id, index));
                    }
                }
            }

            return _previous = previous;
        }
    }

    /// <summary>字段链的根局部 / 形参。</summary>
    private static (bool Parameter, int Id)? RootKey(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Field { Receiver: { } receiver } => RootKey(receiver),
            SemanticExpression.Local local => (false, local.Id),
            SemanticExpression.Parameter parameter => (true, parameter.Index),
            _ => null
        };

    private static bool TryRoot(SemanticExpression expression, out SemanticExpression root)
    {
        var current = expression;
        while (true)
        {
            switch (current)
            {
                case SemanticExpression.Field { Receiver: { } receiver }:
                    current = receiver;
                    continue;
                case SemanticExpression.Call call
                    when IsPureGetter(call) && call.Receiver is { } receiver:
                    current = receiver;
                    continue;
                // 静态属性读的是全局状态（Gizmos.matrix、Physics.queriesHitBackfaces、Time.time）：隔着一次 setter / 别的调用就不是同一个值，
                // 不能整方法挪到使用点（`Matrix4x4 m = Gizmos.matrix; Gizmos.matrix = TRS(…); … Gizmos.matrix = m;` 曾成了
                // `Gizmos.matrix = Gizmos.matrix;`）。值类型给自己起名的常量（Vector3.zero、Quaternion.identity：返回的就是声明它的类型）不变，照收。
                case SemanticExpression.Call call when IsPureGetter(call) && call.Receiver is null:
                    root = call;
                    return IsNamedConstantOfItsType(call);
                case SemanticExpression.Local:
                case SemanticExpression.Parameter:
                    root = current;
                    return true;
                default:
                    root = current;
                    return false;
            }
        }
    }

    /// <summary>
    /// 静态 getter 返回的正是声明它的值类型：<c>Vector3.zero</c>、<c>Quaternion.identity</c>、<c>Color.white</c> 这类具名常量。
    /// <c>DateTime.Now</c> / <c>UtcNow</c> / <c>Today</c> 形状一样但随时间变，不算。
    /// </summary>
    private static bool IsNamedConstantOfItsType(SemanticExpression.Call call) =>
        call.Method?.DeclaringType is { } owner
        && call.Type is TypeConstraint.ManagedValue { Type: { } returned }
        && TypeKey.SameDefinition(owner, returned)
        && !(owner.Namespace == "System" && owner.Name is "DateTime" or "DateTimeOffset");

    private static bool IsPureGetter(SemanticExpression.Call call)
    {
        if (call.InlinedAccessor == InlinedAccessorKind.Getter)
        {
            return true;
        }

        if (!(call.Arguments.IsDefaultOrEmpty || call.Arguments.Length == 0))
        {
            return false;
        }

        if (!StartsWithGet(call.DisplayName) && !StartsWithGet(call.Method?.Name))
        {
            return false;
        }

        // 值类型接收者上的 0 参 get_*（如 Enumerator.get_Current / struct.get_Count / Vector3.get_magnitude）
        // 以及已知无副作用的 System/Unity 只读属性访问器按纯读处理；任意引用类型上的自定义 get_* 不假设无副作用。
        if (call.Receiver?.Type is TypeConstraint.ManagedValue)
        {
            return true;
        }

        var owner = call.Method?.DeclaringType;
        if (owner is not { } type)
        {
            return false;
        }

        return type.Namespace is "UnityEngine" or "UnityEngine.UI" or "System" or "System.Numerics" or "System.Collections.Generic"
            && (type.Name is "Vector2" or "Vector3" or "Vector4" or "Vector2Int" or "Vector3Int"
                or "Quaternion" or "Color" or "Color32" or "Rect" or "RectInt" or "Bounds" or "BoundsInt"
                or "Matrix4x4" or "Ray" or "Ray2D" or "Plane" or "Transform" or "RectTransform"
                or "Component" or "GameObject" or "String" or "Array" or "TimeSpan" or "DateTime"
                || type.Name.StartsWith("List`", StringComparison.Ordinal)
                || type.Name.StartsWith("Nullable`", StringComparison.Ordinal)
                || type.Name.StartsWith("KeyValuePair`", StringComparison.Ordinal)
                || type.Name.StartsWith("ValueTuple`", StringComparison.Ordinal));
    }

    private static bool StartsWithGet(string? name) =>
        !string.IsNullOrEmpty(name)
        && name.StartsWith("get_", StringComparison.Ordinal);

    private static IEnumerable<int> ByRefPassedLocals(
        SemanticExpression expression,
        bool includeUnknownSignatureValueTypes)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            switch (item)
            {
                case SemanticExpression.Call call:
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (call.Arguments[index] is not SemanticExpression.Local local)
                        {
                            continue;
                        }

                        var hasParam = !call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length;
                        if (hasParam)
                        {
                            if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In })
                            {
                                yield return local.Id;
                            }
                        }
                        else if (local.Type is TypeConstraint.ManagedByRef
                            || includeUnknownSignatureValueTypes
                                && local.Type is TypeConstraint.ManagedValue or TypeConstraint.Unknown or TypeConstraint.NativePointer)
                        {
                            yield return local.Id;
                        }
                    }

                    break;
                case SemanticExpression.NewObject creation:
                    for (var index = 0; index < creation.Arguments.Length; index++)
                    {
                        if (creation.Arguments[index] is not SemanticExpression.Local local)
                        {
                            continue;
                        }

                        var hasParam = !creation.ParameterTypes.IsDefaultOrEmpty && index < creation.ParameterTypes.Length;
                        if (hasParam)
                        {
                            if (creation.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In })
                            {
                                yield return local.Id;
                            }
                        }
                        else if (local.Type is TypeConstraint.ManagedByRef
                            || includeUnknownSignatureValueTypes
                                && local.Type is TypeConstraint.ManagedValue or TypeConstraint.Unknown or TypeConstraint.NativePointer)
                        {
                            yield return local.Id;
                        }
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } intrinsic:
                    foreach (var argument in intrinsic.Arguments)
                    {
                        if (argument is SemanticExpression.Local local)
                        {
                            yield return local.Id;
                        }
                    }

                    break;
            }
        }
    }

    private static bool IsStableValue(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue
            or TypeConstraint.Float
            or TypeConstraint.Integer
            or TypeConstraint.Enum;

    /// <summary>
    /// 被转发的局部换成它的投影。lambda 的直线体与块图体都要换（计数时两种体里的读都算了），
    /// 子表达式种类交给通用只读改写，绝不改写赋值目标。链上的单用投影同一趟一起转发（<c>a = s.x; b = a.y; use(b)</c>）：
    /// 代进来的值里还有别的被转发的局部，要接着代换——成环的转发在 Collect 里已剔掉。
    /// </summary>
    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> forwards) =>
        SemanticExpressionWalk.All(statement).Any(expression =>
            expression is SemanticExpression.Local local && forwards.ContainsKey(local.Id))
            ? SemanticExpressionMap.MapReads(statement, expression => Replace(expression, forwards))
            : statement;

    private static SemanticExpression Replace(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> forwards) =>
        expression is SemanticExpression.Local local && forwards.TryGetValue(local.Id, out var replacement)
            ? SemanticExpressionMap.Map(replacement, inner => Replace(inner, forwards))
            : expression;
}
