using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record LateSecondReturnLaneFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 目标在降层时还没解出的调用（接口 / 虚分派的 <c>blr</c>）返回类型说不清，提升又只把 x0、v0 记成调用的结果寄存器：
/// 调用之后被读到的 x1 降成了「未绑定的 SSA live-in x1」。分派解出之后，那次调用若返回 9–16 字节的非 HFA 值类型
/// （AAPCS64 用 x0:x1 返回），x1 就是返回值的 [8,16)，换成 <c>load.register_lane(结果, 1)</c>，交给寄存器 lane 的整颗构造
/// 把两格收回整颗值。降层记录调用的结果局部，旧 IR 从诊断记号恢复这一事实。
/// g3 ConversionEventsManager.Initialize：<c>Initialize(settings, firstAppLaunchDate)</c>（<c>DateTime?</c>），以前第二格是
/// <c>default(object)</c>，整颗写成 <c>insert.register_lane</c> 链。
/// 每个读点必须能证实唯一到达的调用赋值。最后一趟把没用上的记号去掉。
/// </summary>
public static class LateSecondReturnLaneFolding
{
    private const string Tag = " · 可能是调用 #";

    private const string Suffix = " 的第二格";

    /// <summary>旧 IR 的次返回寄存器标记。</summary>
    public static string Marker(int resultLocal) =>
        Tag + resultLocal.ToString(CultureInfo.InvariantCulture) + Suffix;

    internal static int? Producer(SemanticExpression.Unknown value) =>
        value.PendingReturnWordOf ?? ResultOf(value.Reason)?.Id;

    public static LateSecondReturnLaneFoldingResult Apply(SemanticMethod method, IAbiLayoutClassifier? abi, bool final = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var descriptor = abi?.AbiDescriptor ?? TargetAbiDescriptor.For(method.Abi);
        var second = descriptor.SecondIntReturnRegister;
        var bind = abi is not null && !string.IsNullOrEmpty(second);
        if (!bind && !final)
        {
            return new(method, 0);
        }

        // 同一 SSA 占位可被多条语句共享，各自的到达定义可能不同。
        // 只读取现有结果局部，不移动或复制产生它的调用。
        ReachingDefinitions? reaching = null;
        var typed = new Dictionary<int, TypeConstraint.ManagedValue>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? changed = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var next = SemanticExpressionMap.MapEvaluated(statement, expression =>
                {
                    if (expression is not SemanticExpression.Unknown unknown
                        || Producer(unknown) is not int id)
                    {
                        return expression;
                    }

                    if (bind && (reaching ??= new ReachingDefinitions(method)).AssignmentAt(id, (block.Id, index))
                        is { Target: SemanticExpression.Local target,
                            Value: SemanticExpression.Call { Type: TypeConstraint.ManagedValue managed } producer }
                        && CallResultRegisterBinding.SameCall(unknown, producer)
                        && CallResultRoles.Of(managed, second!, abi, descriptor) is { Kind: ResultRoleKind.Word, Index: 1 })
                    {
                        typed[id] = managed;
                        folded++;
                        return RegisterLanes.LoadLane(target with { Type = managed }, 1, unknown.Evidence);
                    }

                    return final ? unknown with
                    {
                        PendingReturnWordOf = null,
                        Reason = ResultOf(unknown.Reason) is var (_, start) ? unknown.Reason[..start] : unknown.Reason
                    } : expression;
                });
                if (!ReferenceEquals(next, statement))
                {
                    changed ??= block.Statements.ToBuilder();
                    changed[index] = next;
                }
            }

            if (changed is not null)
            {
                rewritten[block.Id] = block with { Statements = changed.ToImmutable() };
            }
        }

        if (rewritten.Count == 0)
        {
            return new(method, 0);
        }

        var result = JointSolver.IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewritten);
        if (typed.Count != 0)
        {
            // 合并局部的其他来路可能具有不同类型，仅对单定义局部传播类型。
            var singles = SemanticDefinitions.Collect(method);
            result = SemanticExpressionMap.Map(result, expression =>
                expression is SemanticExpression.Local { Type: not TypeConstraint.ManagedValue } local
                && typed.TryGetValue(local.Id, out var managed) && singles.ContainsKey(local.Id)
                    ? local with { Type = managed }
                    : expression);
        }
        return new(result, folded);
    }

    private static (int Id, int Start)? ResultOf(string reason)
    {
        var start = reason.IndexOf(Tag, StringComparison.Ordinal);
        if (start < 0 || !reason.EndsWith(Suffix, StringComparison.Ordinal))
        {
            return null;
        }

        var digits = reason[(start + Tag.Length)..^Suffix.Length];
        return int.TryParse(digits, NumberStyles.None, CultureInfo.InvariantCulture, out var id) ? (id, start) : null;
    }
}
