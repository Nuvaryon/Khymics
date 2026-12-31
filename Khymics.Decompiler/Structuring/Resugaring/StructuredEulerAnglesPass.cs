using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 晚到的 <c>Quaternion.Euler</c>。语义层（<see cref="QuaternionEulerFolding"/>）看见实参时，分量常常还是一次 64 位打包存储
/// （0 与 π 合在一个立即数里）或一串栈上写；到这里分量才拼回 <c>new Vector3(…)</c>、逐分量的向量运算才整颗还原成运算符，
/// 留下的 <c>Quaternion.Internal_FromEulerRad(…)</c>（私有，CS0117 / Unity 6000 <c>ref Vector3</c> CS1620）才看得出是度数乘 Deg2Rad：
/// <list type="bullet">
/// <item>逐分量：<c>new Vector3(pitch * -Deg2Rad, 0f, roll * Deg2Rad)</c> → <c>Euler(-pitch, 0f, roll)</c>，<c>new Vector3(0f, π, 0f)</c> → <c>Euler(0f, 180f, 0f)</c>；</item>
/// <item>整颗：<c>eulerAngles * Deg2Rad</c> → <c>Euler(eulerAngles)</c>；</item>
/// <item>同块紧邻构造的单用/无别名向量局部：<c>Vector3 v = new Vector3(…); … Internal_FromEulerRad(v)</c> → <c>Euler(…)</c> 并消去死局部赋值；</item>
/// <item>几次内联共用的弧度局部：<c>float z = y * Deg2Rad; …(0, 0, z) …(0, 0, z)</c> → 两处都是 <c>Euler(0f, 0f, y)</c>（之后 z 没人读，由后面的未读赋值趟删掉）。</item>
/// <item>几条路各赋一次弧度、汇合后共用一次调用的局部：整个局部改存度数（见 <see cref="DegreeLocals"/>）。</item>
/// </list>
/// 度数怎么还原、什么时候不还原见 <see cref="EulerDegrees"/>；弧度局部什么时候能换成度数见 <see cref="RadianLocals"/>。
/// </summary>
public sealed class StructuredEulerAnglesPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var aliasedLocals = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams);
        var radians = RadianLocals(body, aliasedLocals, aliasedParams);
        var constructors = context.FieldLookup as ITrivialConstructorLookup;
        var vectorLocals = VectorLocals(body, aliasedLocals, aliasedParams);
        var degreeLocals = DegreeLocals(body, radians, vectorLocals, constructors, aliasedLocals);
        var methods = context.FieldLookup as IMethodDeclarationLookup;
        var changed = false;
        var consumedVectorAssigns = new HashSet<SemanticStatement.Assign>(ReferenceEqualityComparer.Instance);
        var result = StructuredExpressionMap.Map(body, expression =>
        {
            if (expression is not SemanticExpression.Call { Arguments: [var argument] } call
                || !QuaternionEulerFolding.IsFromEulerRad(call)
                || Degrees(argument, radians, degreeLocals, vectorLocals, constructors, out var usedVectorAssign) is not { } degrees
                || QuaternionEulerFolding.Euler(degrees, call, methods) is not { } rewritten)
            {
                return expression;
            }

            if (usedVectorAssign is not null)
            {
                consumedVectorAssigns.Add(usedVectorAssign);
            }

            changed = true;
            return rewritten;
        });
        if (!changed)
        {
            return body;
        }

        if (consumedVectorAssigns.Count > 0)
        {
            var remainingCounts = StructuredExpressionWalk.CountLocals(result);
            result = StripConsumedVectorAssigns(result, consumedVectorAssigns, remainingCounts);
        }

        // 换成度数的局部：每次定义去掉乘的 Deg2Rad（读它的调用上面都已换成 Euler）。
        return degreeLocals.Count == 0
            ? result
            : StructuredExpressionMap.Map(result, expression => expression, statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
                && degreeLocals.Contains(target.Id)
                && EulerDegrees.Component(value) is { } degrees
                    ? assign with { Value = degrees }
                    : statement);
    }

    private static StructuredStatement.Block StripConsumedVectorAssigns(
        StructuredStatement.Block block,
        HashSet<SemanticStatement.Assign> consumed,
        IReadOnlyDictionary<int, int> counts)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                }
                && consumed.Contains(assign)
                && counts.GetValueOrDefault(target.Id) <= 1)
            {
                changed = true;
                continue;
            }

            var mapped = StructuredRewrite.MapBlocks(statement, child => StripConsumedVectorAssigns(child, consumed, counts));
            changed |= !ReferenceEquals(mapped, statement);
            output.Add(mapped);
        }

        return changed ? block with { Statements = [.. output] } : block;
    }

    /// <summary>
    /// 识别同块内 <c>v = new Vector3(…)</c> 后仅在 <c>Internal_FromEulerRad(v)</c> 中读取、期间无标签、无对 <c>v</c> 及其操作数改写或副作用调用的向量局部。
    /// Unity 6000 中 <c>Quaternion.Internal_FromEulerRad(ref Vector3)</c> 按栈槽引用传参，帧槽提升后形成单用局部 <c>vector3 = new Vector3 { … }; Internal_FromEulerRad(vector3)</c>。
    /// </summary>
    private static Dictionary<int, (SemanticExpression.NewObject Created, SemanticStatement.Assign SourceAssign)> VectorLocals(
        StructuredStatement.Block body,
        IReadOnlySet<int> aliasedLocals,
        IReadOnlySet<int> aliasedParams)
    {
        var capturedLocals = new HashSet<int>();
        var capturedParams = new HashSet<int>();
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            foreach (var expr in SemanticExpressionWalk.All(lambda))
            {
                switch (expr)
                {
                    case SemanticExpression.Local local:
                        capturedLocals.Add(local.Id);
                        break;
                    case SemanticExpression.Parameter param:
                        capturedParams.Add(param.Index);
                        break;
                }
            }
        }

        var fromEulerUses = new Dictionary<int, int>();
        foreach (var call in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Call>())
        {
            if (QuaternionEulerFolding.IsFromEulerRad(call)
                && call.Arguments is [var arg]
                && UnwrapVectorLocal(arg) is { } vecLoc)
            {
                fromEulerUses[vecLoc.Id] = fromEulerUses.GetValueOrDefault(vecLoc.Id) + 1;
            }
        }

        var occurrences = StructuredExpressionWalk.CountLocals(body);
        var vectors = new Dictionary<int, (SemanticExpression.NewObject, SemanticStatement.Assign)>();
        foreach (var block in Blocks(body))
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local local,
                            Value: SemanticExpression.NewObject created
                        } assign
                    }
                    || created.ObjectType is not { Namespace: "UnityEngine", Name: "Vector3" }
                    || capturedLocals.Contains(local.Id)
                    || aliasedLocals.Contains(local.Id)
                    || vectors.ContainsKey(local.Id))
                {
                    continue;
                }

                var dependentLocals = SemanticExpressionWalk.All(created)
                    .OfType<SemanticExpression.Local>()
                    .Select(l => l.Id)
                    .ToHashSet();
                var dependentParams = SemanticExpressionWalk.All(created)
                    .OfType<SemanticExpression.Parameter>()
                    .Select(p => p.Index)
                    .ToHashSet();
                if (dependentLocals.Overlaps(capturedLocals)
                    || dependentLocals.Overlaps(aliasedLocals)
                    || dependentParams.Overlaps(capturedParams)
                    || dependentParams.Overlaps(aliasedParams))
                {
                    continue;
                }

                var reads = block.Statements
                    .Skip(index + 1)
                    .Select(item => StructuredExpressionWalk.CountLocals(item).GetValueOrDefault(local.Id))
                    .ToList();
                var totalReads = reads.Sum();
                if (totalReads <= 0
                    || fromEulerUses.GetValueOrDefault(local.Id) != totalReads)
                {
                    continue;
                }

                // 允许方法头存在 1 处 Default/Uninitialized 声明占位。
                var totalOcc = occurrences.GetValueOrDefault(local.Id);
                if (totalOcc != 1 + totalReads && totalOcc != 2 + totalReads)
                {
                    continue;
                }

                if (totalOcc == 2 + totalReads && !HasOnlySingleNeutralInitElsewhere(body, assign, local.Id))
                {
                    continue;
                }

                var lastReadOffset = reads.FindLastIndex(count => count > 0);
                var span = block.Statements.Skip(index + 1).Take(lastReadOffset + 1).ToList();
                var dependsOnMutableField = SemanticExpressionWalk.All(created)
                    .Any(n => (n is SemanticExpression.Field f && !KnownPureCalls.IsConstantField(f))
                        || (n is SemanticExpression.Call c && !KnownPureCalls.IsPure(c) && !KnownPureCalls.IsPureValueQuery(c)));
                var spanInterferes = false;
                for (var sIdx = 0; sIdx < span.Count; sIdx++)
                {
                    var item = span[sIdx];
                    if (Labelled(item)
                        || StructuredLocalWrites.Writes(item, local.Id)
                        || dependentLocals.Any(dep => StructuredLocalWrites.Writes(item, dep))
                        || dependentParams.Any(p => StructuredLocalWrites.Writes(item, expr => expr is SemanticExpression.Parameter par && par.Index == p)))
                    {
                        spanInterferes = true;
                        break;
                    }

                    // 在最后一次读取之前的跨度语句若含非纯调用/字段写，且构造式读取了可变字段/属性（如 transform.eulerAngles），禁止跨越重排！
                    if (dependsOnMutableField && sIdx < span.Count - 1 && MayMutateState(item))
                    {
                        spanInterferes = true;
                        break;
                    }
                }

                if (!spanInterferes)
                {
                    vectors[local.Id] = (created, assign);
                }
            }
        }

        return vectors;
    }

    private static bool HasOnlySingleNeutralInitElsewhere(
        StructuredStatement.Block body,
        SemanticStatement.Assign mainAssign,
        int localId)
    {
        var otherDefs = 0;
        foreach (var sem in StructuredExpressionWalk.Semantics(body))
        {
            if (ReferenceEquals(sem, mainAssign))
            {
                continue;
            }

            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v } && t.Id == localId)
            {
                if (v is not SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.IsEmpty: true })
                {
                    return false;
                }

                otherDefs++;
            }
        }

        return otherDefs == 1;
    }

    private static bool MayMutateState(StructuredStatement statement)
    {
        foreach (var sem in StructuredExpressionWalk.Semantics(statement))
        {
            if (sem is SemanticStatement.StoreIntrinsic or SemanticStatement.Throw)
            {
                return true;
            }

            if (sem is SemanticStatement.Assign { Target: not SemanticExpression.Local })
            {
                return true;
            }

            foreach (var expr in SemanticExpressionWalk.All(sem))
            {
                if (expr is SemanticExpression.Call call
                    && !KnownPureCalls.IsPure(call)
                    && !KnownPureCalls.IsPureValueQuery(call)
                    && !KnownPureCalls.IsReadOnly(call))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static SemanticExpression.Local? UnwrapVectorLocal(SemanticExpression argument)
    {
        while (argument is SemanticExpression.AddressOf addr)
        {
            argument = addr.Target;
        }

        return argument as SemanticExpression.Local;
    }

    /// <summary>
    /// 几条路各算一次弧度、汇合后共用一次 <c>Internal_FromEulerRad</c> 的局部（clang 把各臂的 <c>Quaternion.Euler(…)</c> 尾部合并：
    /// g3 SplineMesh.NextPlaceRotation 两臂各给 x、y、z 赋 <c>度数 * Deg2Rad</c>）：每次定义都是度数乘 Deg2Rad，别处只作为
    /// <c>Internal_FromEulerRad(new Vector3(…))</c> 的分量出现，lambda 里没有它。整个局部改存度数、读它的调用写成 <c>Euler</c>——
    /// 两边每个分量都是同一次 <c>度数 * Deg2Rad</c>。读它的调用有一处换不成 Euler（别的分量认不出）时，这个局部不换，
    /// 反复剔除直到剩下的都换得成。
    /// </summary>
    private static HashSet<int> DegreeLocals(
        StructuredStatement.Block body,
        IReadOnlyDictionary<int, SemanticExpression> radians,
        IReadOnlyDictionary<int, (SemanticExpression.NewObject Created, SemanticStatement.Assign SourceAssign)> vectorLocals,
        ITrivialConstructorLookup? constructors,
        IReadOnlySet<int> aliasedLocals)
    {
        var occurrences = StructuredExpressionWalk.CountLocals(body);
        var captured = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        // 声明占位（未赋值 / 默认零）算中性的一次出现：零换不换算都是零。
        var definitions = new Dictionary<int, int>();
        var placeholders = new Dictionary<int, int>();
        foreach (var statement in StructuredExpressionWalk.Semantics(body))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (EulerDegrees.Component(value) is not null)
                {
                    definitions[target.Id] = definitions.GetValueOrDefault(target.Id) + 1;
                }
                else if (value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.IsEmpty: true })
                {
                    placeholders[target.Id] = placeholders.GetValueOrDefault(target.Id) + 1;
                }
            }
        }

        var calls = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Call>()
            .Where(call => QuaternionEulerFolding.IsFromEulerRad(call)
                && call.Arguments is [var arg]
                && (arg is SemanticExpression.NewObject
                    || (UnwrapVectorLocal(arg) is { } vLoc && vectorLocals.ContainsKey(vLoc.Id))))
            .ToList();
        var lanes = new Dictionary<int, int>();
        foreach (var call in calls)
        {
            var vecObj = call.Arguments[0] as SemanticExpression.NewObject
                ?? vectorLocals[UnwrapVectorLocal(call.Arguments[0])!.Id].Created;
            foreach (var lane in Lanes(vecObj, constructors).OfType<SemanticExpression.Local>())
            {
                lanes[lane.Id] = lanes.GetValueOrDefault(lane.Id) + 1;
            }
        }

        var candidates = definitions.Keys
            .Where(id => !radians.ContainsKey(id)
                && !captured.Contains(id)
                && !aliasedLocals.Contains(id)
                && lanes.GetValueOrDefault(id) > 0
                && definitions[id] + placeholders.GetValueOrDefault(id) + lanes[id] == occurrences.GetValueOrDefault(id))
            .ToHashSet();
        while (candidates.Count > 0)
        {
            var failed = calls
                .Where(call => Degrees(call.Arguments[0], radians, candidates, vectorLocals, constructors, out _) is null)
                .SelectMany(call =>
                {
                    var vecExpr = call.Arguments[0] is SemanticExpression.NewObject
                        ? call.Arguments[0]
                        : vectorLocals[UnwrapVectorLocal(call.Arguments[0])!.Id].Created;
                    return SemanticExpressionWalk.All(vecExpr).OfType<SemanticExpression.Local>();
                })
                .Select(local => local.Id)
                .Where(candidates.Contains)
                .ToHashSet();
            if (failed.Count == 0)
            {
                break;
            }

            candidates.ExceptWith(failed);
        }

        return candidates;
    }

    private static ImmutableArray<SemanticExpression>? Degrees(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> radians,
        IReadOnlySet<int> degreeLocals,
        IReadOnlyDictionary<int, (SemanticExpression.NewObject Created, SemanticStatement.Assign SourceAssign)> vectorLocals,
        ITrivialConstructorLookup? constructors,
        out SemanticStatement.Assign? consumedVectorAssign)
    {
        consumedVectorAssign = null;
        if (EulerDegrees.Whole(argument) is { } whole)
        {
            return [whole];
        }

        var targetExpr = argument;
        if (UnwrapVectorLocal(argument) is { } vecLoc
            && vectorLocals.TryGetValue(vecLoc.Id, out var vecEntry))
        {
            targetExpr = vecEntry.Created;
            consumedVectorAssign = vecEntry.SourceAssign;
        }

        SemanticExpression? Radian(SemanticExpression.Local local) =>
            radians.GetValueOrDefault(local.Id) ?? (degreeLocals.Contains(local.Id) ? local : null);
        if (targetExpr is SemanticExpression.NewObject created
            && Lanes(created, constructors) is [var x, var y, var z]
            && EulerDegrees.Component(x, Radian) is { } pitch
            && EulerDegrees.Component(y, Radian) is { } yaw
            && EulerDegrees.Component(z, Radian) is { } roll)
        {
            return [pitch, yaw, roll];
        }

        consumedVectorAssign = null;
        return null;
    }

    /// <summary>
    /// 三个分量按 x、y、z 排。对象初始化器的实参按写的先后排（<c>new Vector3 { z = a, x = b, y = c }</c>），没写的是 0（从零开始）。
    /// 实参不足三个的构造（<c>new Vector3(x, y)</c>）：平凡构造把形参依次写进哪几个字段由它的方法体定
    /// （<see cref="ITrivialConstructorLookup"/>），它没写的字段是 0。
    /// </summary>
    private static ImmutableArray<SemanticExpression> Lanes(SemanticExpression.NewObject created, ITrivialConstructorLookup? constructors)
    {
        var members = created.Members;
        if (members.IsDefaultOrEmpty)
        {
            if (created.Arguments.Length is not (1 or 2)
                || constructors?.TrivialConstructorFields(created.ObjectType, created.Arguments.Length) is not { } assigned
                || assigned.Length != created.Arguments.Length)
            {
                return created.Arguments;
            }

            members = assigned;
        }

        SemanticExpression Lane(string name)
        {
            var at = members.ToList().FindLastIndex(member => member.Name == name);
            return at >= 0 ? created.Arguments[at] : new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, created.Evidence), created.Evidence);
        }

        return members.All(member => member.Name is "x" or "y" or "z") ? [Lane("x"), Lane("y"), Lane("z")] : [];
    }

    /// <summary>
    /// 能换成度数的弧度局部：块里的 <c>z = y * Deg2Rad</c>（y 是局部或形参），z 别的出现全是同一块里它之后的读，
    /// 从定义到最后一次读之间的语句既不改写 y、z，也没有标签。顺序执行进不了这一段而不先经过定义（外面跳不进来，
    /// 循环每一遍都重新定义），段里 y 又没变，所以每次读 z 都等于此刻的 y 乘 Deg2Rad。
    /// 光看「y 只赋一次」不够：循环里那一句每遍都执行，定义 z 之后 y 照样会变。lambda 里出现的局部不算——lambda 什么时候跑不知道。
    /// </summary>
    private static Dictionary<int, SemanticExpression> RadianLocals(
        StructuredStatement.Block body,
        IReadOnlySet<int> aliasedLocals,
        IReadOnlySet<int> aliasedParams)
    {
        var capturedLocals = new HashSet<int>();
        var capturedParams = new HashSet<int>();
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            foreach (var expr in SemanticExpressionWalk.All(lambda))
            {
                switch (expr)
                {
                    case SemanticExpression.Local local:
                        capturedLocals.Add(local.Id);
                        break;
                    case SemanticExpression.Parameter param:
                        capturedParams.Add(param.Index);
                        break;
                }
            }
        }

        var occurrences = StructuredExpressionWalk.CountLocals(body);
        var radians = new Dictionary<int, SemanticExpression>();
        foreach (var block in Blocks(body))
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: SemanticExpression.Binary value }
                    }
                    || capturedLocals.Contains(local.Id)
                    || aliasedLocals.Contains(local.Id)
                    || EulerDegrees.Component(value) is not { } degrees
                    || !(degrees switch
                    {
                        SemanticExpression.Local { Id: var held } => !capturedLocals.Contains(held) && !aliasedLocals.Contains(held),
                        SemanticExpression.Parameter { Index: var pIdx } => !capturedParams.Contains(pIdx) && !aliasedParams.Contains(pIdx),
                        _ => false
                    }))
                {
                    continue;
                }

                var reads = block.Statements.Skip(index + 1).Select(item => StructuredExpressionWalk.CountLocals(item).GetValueOrDefault(local.Id)).ToList();
                var span = block.Statements.Skip(index + 1).Take(reads.FindLastIndex(count => count > 0) + 1);
                if (1 + reads.Sum() == occurrences[local.Id]
                    && !span.Any(item => StructuredLocalWrites.Writes(item, Same(local)) || StructuredLocalWrites.Writes(item, Same(degrees)) || Labelled(item)))
                {
                    radians[local.Id] = degrees;
                }
            }
        }

        return radians;
    }

    private static Func<SemanticExpression, bool> Same(SemanticExpression variable) => expression => (variable, expression) switch
    {
        (SemanticExpression.Local local, SemanticExpression.Local other) => other.Id == local.Id,
        (SemanticExpression.Parameter parameter, SemanticExpression.Parameter other) => other.Index == parameter.Index,
        _ => false
    };

    private static bool Labelled(StructuredStatement statement) => StructuredLabels.ContainsLabel(statement);

    private static IEnumerable<StructuredStatement.Block> Blocks(StructuredStatement statement)
    {
        if (statement is StructuredStatement.Block block)
        {
            yield return block;
            foreach (var item in block.Statements)
            {
                foreach (var nested in Blocks(item))
                {
                    yield return nested;
                }
            }

            yield break;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            foreach (var nested in Blocks(child))
            {
                yield return nested;
            }
        }
    }
}
