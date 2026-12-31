using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Semantics;

public sealed record LateHfaReturnElementFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 目标在降层时还没解出的调用（共享泛型经 <c>MethodInfo*</c> 的 <c>bl</c>、接口 / 虚分派的 <c>blr</c>）返回类型说不清，提升又只把
/// x0、v0 记成调用的结果寄存器：调用之后读到的 v1..v3 降成了「未绑定的 SSA live-in vK」。分派解出之后，那次调用若返回 HFA
/// （AAPCS64：第 k 个元素在 v<sub>k</sub>），vK 就是返回值的第 k 个元素。降层在原因后面记下杀掉它的那次调用的结果局部（v0 那颗）
/// 和第几个元素（前缀不变，ABI 占位的剪枝照旧认它），这里按记号接——按身份，不按位置：从「之后某次返回 HFA 的调用」往下扫
/// 会把别的调用的 v1 接过来（sa TransformSyncer.OnDeserialize：第一次 <c>reader.Read&lt;Vector3&gt;()</c> 的 y、z 被接成了随后
/// <c>Quaternion.Euler</c> 里 <c>Internal_FromEulerRad</c> 返回值的 y、z）。
/// 结果局部得只赋值一次、就是那次调用，返回类型是元素够多的 HFA；否则原样留着。
/// </summary>
public static class LateHfaReturnElementFolding
{
    private const string Tag = " · 可能是调用 #";

    private const string Infix = " 的第 ";

    private const string Suffix = " 个元素";

    /// <summary>降层附在「未绑定的 SSA live-in vK」原因后面的记号：vK 被哪次调用的结果局部杀掉、是第几个元素。</summary>
    public static string Marker(int resultLocal, int element) =>
        Tag + resultLocal.ToString(CultureInfo.InvariantCulture)
        + Infix + element.ToString(CultureInfo.InvariantCulture) + Suffix;

    /// <summary>记号里那次调用的结果局部；没有记号为 null。</summary>
    public static int? Producer(string reason) => Parse(reason)?.Id;

    /// <summary>记号里那次调用的结果局部与元素号；没有记号为 null。</summary>
    public static (int Producer, int Element)? ProducerElement(string reason) => Parse(reason);

    public static LateHfaReturnElementFoldingResult Apply(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (abi is null)
        {
            return new LateHfaReturnElementFoldingResult(method, 0);
        }

        var assigned = new Dictionary<int, List<(SemanticExpression.Local Target, SemanticExpression Value)>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!assigned.TryGetValue(target.Id, out var values))
                {
                    assigned[target.Id] = values = [];
                }

                values.Add((target, value));
            }
        }

        var nextLocalId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;

        var context = method.Method.DeclaringType;
        var hoisted = new Dictionary<int, (SemanticExpression.Local Whole, SemanticExpression.Call Producer)>();
        var folded = 0;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.Unknown unknown
                || Parse(unknown.Reason) is not var (id, element)
                || !assigned.TryGetValue(id, out var values)
                || values is not [(var target, var rhs)])
            {
                return expression;
            }

            SemanticExpression.Call? producer = null;
            TypeConstraint.ManagedValue? managed = null;
            var projectedFromFirstField = false;
            if (rhs is SemanticExpression.Call { Type: TypeConstraint.ManagedValue directManaged } directCall
                && target.Type is TypeConstraint.Unknown or TypeConstraint.ManagedValue
                && (target.Type is not TypeConstraint.ManagedValue { Type: var held } || held == directManaged.Type))
            {
                producer = directCall;
                managed = directManaged;
            }
            else if (rhs is SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: SemanticExpression.Call { Type: TypeConstraint.ManagedValue fieldManaged } fieldCall,
                    Key: var firstFieldKey
                }
                && lookup is not null
                && InstanceOffsetFields.Resolve(fieldManaged.Type, 0, fieldCall, lookup, context, unknown.Evidence) is { Key: var zeroKey }
                && string.Equals(zeroKey.Name, firstFieldKey.Name, StringComparison.Ordinal))
            {
                producer = fieldCall;
                managed = fieldManaged;
                projectedFromFirstField = true;
            }

            if (producer is null
                || managed is null
                || !CallResultRegisterBinding.SameCall(unknown, producer)
                || abi.TryClassifyValueTypeReturn(managed) is not
                {
                    IsHomogeneousFloatingAggregate: true,
                    HomogeneousElementCount: var count,
                    HomogeneousElementKind: var kind
                }
                || element >= count)
            {
                return expression;
            }

            var owner = managed.Type;
            folded++;
            var width = kind == Aapcs64TypeKind.Float64 ? 64 : 32;
            SemanticExpression.Local whole;
            if (projectedFromFirstField)
            {
                if (!hoisted.TryGetValue(id, out var entry))
                {
                    var wholeLocal = new SemanticExpression.Local(nextLocalId++, null, managed, producer.Evidence);
                    entry = (wholeLocal, producer);
                    hoisted[id] = entry;
                }

                whole = entry.Whole;
            }
            else
            {
                whole = target with { Type = managed };
            }

            if (lookup is not null
                && InstanceOffsetFields.Resolve(owner, element * (width / 8), whole, lookup, context, unknown.Evidence)
                    is { Type: TypeConstraint.Float { Width: var found } } field
                && found == width)
            {
                return field;
            }

            return new SemanticExpression.RuntimeIntrinsic(
                "load.compound_part",
                [whole, new SemanticExpression.Constant((long)element, new TypeConstraint.Integer(32, Signedness.Signed, unknown.Evidence), unknown.Evidence)],
                new TypeConstraint.Float(width, unknown.Evidence),
                unknown.Evidence);
        });

        if (hoisted.Count > 0)
        {
            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in result.Blocks)
            {
                var builder = System.Collections.Immutable.ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + hoisted.Count);
                var blockChanged = false;
                foreach (var stmt in block.Statements)
                {
                    if (stmt is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local target,
                            Value: SemanticExpression.Field { IsStatic: false } firstField
                        } assign
                        && hoisted.TryGetValue(target.Id, out var entry))
                    {
                        builder.Add(new SemanticStatement.Assign(entry.Whole, entry.Producer, assign.Evidence));
                        builder.Add(assign with { Value = firstField with { Receiver = entry.Whole } });
                        blockChanged = true;
                        continue;
                    }

                    builder.Add(stmt);
                }

                if (blockChanged)
                {
                    rewritten[block.Id] = block with { Statements = builder.ToImmutable() };
                }
            }

            if (rewritten.Count > 0)
            {
                result = SemanticReachability.KeepReachable(result, rewritten);
            }
        }
        if (folded > 0 && Environment.GetEnvironmentVariable("IL2CPP_TRACE_ACCESS") == "1")
        {
            Console.Error.WriteLine($"[late-hfa] {method.Method} folded={folded}");
        }

        return new LateHfaReturnElementFoldingResult(folded > 0 ? result : method, folded);
    }

    private static (int Id, int Element)? Parse(string reason)
    {
        var start = reason.IndexOf(Tag, StringComparison.Ordinal);
        if (start < 0 || !reason.EndsWith(Suffix, StringComparison.Ordinal))
        {
            return null;
        }

        var rest = reason[(start + Tag.Length)..^Suffix.Length];
        var infix = rest.IndexOf(Infix, StringComparison.Ordinal);
        return infix > 0
            && int.TryParse(rest[..infix], NumberStyles.None, CultureInfo.InvariantCulture, out var id)
            && int.TryParse(rest[(infix + Infix.Length)..], NumberStyles.None, CultureInfo.InvariantCulture, out var element)
                ? (id, element)
                : null;
    }
}
