using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 晚到的 <c>Quaternion.Euler</c>。语义层（<see cref="QuaternionEulerFolding"/>）看见实参时，分量常常还是一次 64 位打包存储
/// （0 与 π 合在一个立即数里）或一串栈上写；到这里分量才拼回 <c>new Vector3(…)</c>、逐分量的向量运算才整颗还原成运算符，
/// 留下的 <c>Quaternion.Internal_FromEulerRad(…)</c>（私有，CS0117）才看得出是度数乘 Deg2Rad：
/// <list type="bullet">
/// <item>逐分量：<c>new Vector3(pitch * -Deg2Rad, 0f, roll * Deg2Rad)</c> → <c>Euler(-pitch, 0f, roll)</c>，<c>new Vector3(0f, π, 0f)</c> → <c>Euler(0f, 180f, 0f)</c>；</item>
/// <item>整颗：<c>eulerAngles * Deg2Rad</c> → <c>Euler(eulerAngles)</c>；</item>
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
        Dictionary<int, SemanticExpression>? radians = null;
        var constructors = context.FieldLookup as ITrivialConstructorLookup;
        var degreeLocals = DegreeLocals(body, radians ??= RadianLocals(body), constructors);
        var methods = context.FieldLookup as IMethodDeclarationLookup;
        var changed = false;
        var result = StructuredExpressionMap.Map(body, expression =>
        {
            if (expression is not SemanticExpression.Call { Arguments: [var argument] } call
                || !QuaternionEulerFolding.IsFromEulerRad(call)
                || Degrees(argument, radians, degreeLocals, constructors) is not { } degrees
                || QuaternionEulerFolding.Euler(degrees, call, methods) is not { } rewritten)
            {
                return expression;
            }

            changed = true;
            return rewritten;
        });
        if (!changed)
        {
            return body;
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
        ITrivialConstructorLookup? constructors)
    {
        var occurrences = StructuredExpressionWalk.CountLocals(body);
        var captured = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => lambda.BodyStatements.SelectMany(SemanticExpressionWalk.Roots).SelectMany(SemanticExpressionWalk.All))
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
            .Where(call => QuaternionEulerFolding.IsFromEulerRad(call) && call.Arguments is [SemanticExpression.NewObject])
            .ToList();
        var lanes = new Dictionary<int, int>();
        foreach (var call in calls)
        {
            foreach (var lane in Lanes((SemanticExpression.NewObject)call.Arguments[0], constructors).OfType<SemanticExpression.Local>())
            {
                lanes[lane.Id] = lanes.GetValueOrDefault(lane.Id) + 1;
            }
        }

        var candidates = definitions.Keys
            .Where(id => !radians.ContainsKey(id)
                && !captured.Contains(id)
                && lanes.GetValueOrDefault(id) > 0
                && definitions[id] + placeholders.GetValueOrDefault(id) + lanes[id] == occurrences.GetValueOrDefault(id))
            .ToHashSet();
        while (candidates.Count > 0)
        {
            var failed = calls
                .Where(call => Degrees(call.Arguments[0], radians, candidates, constructors) is null)
                .SelectMany(call => SemanticExpressionWalk.All(call.Arguments[0]).OfType<SemanticExpression.Local>())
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
        ITrivialConstructorLookup? constructors)
    {
        if (EulerDegrees.Whole(argument) is { } whole)
        {
            return [whole];
        }

        SemanticExpression? Radian(SemanticExpression.Local local) =>
            radians.GetValueOrDefault(local.Id) ?? (degreeLocals.Contains(local.Id) ? local : null);
        return argument is SemanticExpression.NewObject created
            && Lanes(created, constructors) is [var x, var y, var z]
            && EulerDegrees.Component(x, Radian) is { } pitch
            && EulerDegrees.Component(y, Radian) is { } yaw
            && EulerDegrees.Component(z, Radian) is { } roll
                ? [pitch, yaw, roll]
                : null;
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
            var at = members.ToList().FindIndex(member => member.Name == name);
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
    private static Dictionary<int, SemanticExpression> RadianLocals(StructuredStatement.Block body)
    {
        var captured = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => lambda.BodyStatements.SelectMany(SemanticExpressionWalk.Roots).SelectMany(SemanticExpressionWalk.All))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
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
                    || captured.Contains(local.Id)
                    || EulerDegrees.Component(value) is not { } degrees
                    || !(degrees is SemanticExpression.Local { Id: var held } ? !captured.Contains(held) : degrees is SemanticExpression.Parameter))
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

    private static bool Labelled(StructuredStatement statement) => statement is StructuredStatement.Label || Children(statement).Any(Labelled);

    private static IEnumerable<StructuredStatement.Block> Blocks(StructuredStatement statement) =>
        (statement is StructuredStatement.Block block ? [block] : Enumerable.Empty<StructuredStatement.Block>())
            .Concat(Children(statement).SelectMany(Blocks));

    private static IEnumerable<StructuredStatement> Children(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements,
            StructuredStatement.If conditional => conditional.Else is { } otherwise ? [conditional.Then, otherwise] : [conditional.Then],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Using scope => [scope.Body],
            StructuredStatement.Switch selection => [.. selection.Cases.Select(item => (StructuredStatement)item.Body), selection.Default],
            StructuredStatement.Try guarded => [guarded.Body, guarded.Handler],
            _ => []
        };
}
