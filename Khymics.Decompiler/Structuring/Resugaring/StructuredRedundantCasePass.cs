using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 去掉 switch 里 jump table 的空号标签——表里没用到的值与越界值跳到同一块，结构化把它们写成一组独立的 case，
/// 体是 default 那块的又一份翻译。匹配它们与落到 default 执行同一段代码：
/// <list type="bullet">
/// <item>和 default 同一节的标签（<c>case (FadeType)4: default: return;</c>，g3 RFReset.ResetFade）；</item>
/// <item>体与 default 体逐句相同的 case（sa Vehicle.GetLight 的 <c>case (VehicleLight)5: case (VehicleLight)6: … return null; … default: return null;</c>）；</item>
/// <item>没有 default（未匹配就落到 switch 后面）时体只有 <c>break</c> 的 case。</item>
/// </list>
/// 只去掉没有成员名的值：枚举选择子上有名字的成员是源码写出来的 case（g3 IAPSystem 的 <c>case IAPTypes.rewarddouble:</c> 与 default 同体也留着）；
/// 不是枚举的选择子没有名字可依，同体的 case 都按空号处理。跟 Unity / metadata 版本无关。
/// 只搬动标签、不靠值推理，改写之后由结构化的控制流核对把关（default 与别的标签同节时曾误删只 break 的 case）。
/// </summary>
public sealed class StructuredRedundantCasePass : IControlFlowRewrite
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return new Rewriter(context.Enums).Block(body);
    }

    private sealed class Rewriter(IEnumMemberNamer? enums)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block) =>
            block with { Statements = [.. block.Statements.Select(Statement)] };

        private StructuredStatement Statement(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Block block => Block(block),
                StructuredStatement.If conditional => conditional with
                {
                    Then = Block(conditional.Then),
                    Else = conditional.Else is { } otherwise ? Block(otherwise) : null
                },
                StructuredStatement.While loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.For loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body) },
                StructuredStatement.Using scope => scope with { Body = Block(scope.Body) },
                StructuredStatement.Try guarded => guarded.MapBlocks(Block),
                StructuredStatement.Switch selection => Switch(selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body) })],
                    Default = Block(selection.Default)
                }),
                _ => statement
            };

        private StructuredStatement.Switch Switch(StructuredStatement.Switch selection)
        {
            var enumType = EnumType(selection);
            var targetedCases = CollectTargetedCases(selection, out var hasNonConstantGotoCase);
            if (hasNonConstantGotoCase)
            {
                return selection;
            }

            bool Protected(SemanticExpression match) =>
                (enumType is { } type
                    && SemanticConstants.TryInt64(match, out var value)
                    && enums!.TryName(type, unchecked((ulong)value), out _))
                || (SemanticConstants.TryInt64(match, out var target) && targetedCases.Contains(target));

            var fallback = selection.Default;
            var merged = selection.Cases.Where(item => item.IncludesDefault).ToList();
            if (merged.Count > 1 || merged.Count == 1 && Visible(fallback).Count > 0)
            {
                return selection;
            }

            // default 和别的标签同节时 Default 块是空的，default 的体是那一节的体：不能当成「没有 default、未匹配就落出 switch」
            // （随机图 seed=12：`case 0: break;` 被当成与空 default 同而删掉，0 就落进了与 default 同节的 `t = true`）。
            var effective = merged.Count == 1 ? merged[0].Body : fallback;
            var cases = new List<StructuredStatement.SwitchCase>(selection.Cases.Length);
            var changed = false;
            foreach (var item in selection.Cases)
            {
                // 和 default 同一节、或体与 default 同：空号标签多余。体里有标签或有 goto case 目标的不动。
                var redundant = item.IncludesDefault || SameAsDefault(item.Body, effective, hasDefault: merged.Count == 1) && !HasLabel(item.Body);
                if (!redundant || item.Matches.All(Protected))
                {
                    cases.Add(item);
                    continue;
                }

                changed = true;
                var kept = item.Matches.Where(Protected).ToArray();
                if (kept.Length > 0)
                {
                    cases.Add(item with { Matches = [.. kept] });
                }
                else if (item.IncludesDefault)
                {
                    // 整节只剩 default：体挪进 default。
                    fallback = item.Body;
                }
            }

            // 一个 case 都不剩时保留原样：只剩 default 的 switch 读起来不像源码。
            var result = !changed || cases.Count == 0
                ? selection
                : selection with { Cases = [.. cases], Default = fallback };
            return MergeIdenticalCases(result);
        }

        /// <summary>
        /// 体逐句相同、以转移收尾（break / return / throw / continue / goto）、体里没有标签的几个 case 合成一节多标签：
        /// 常量 case 之间没有贯穿、先后与语义无关，合并只搬标签。几个标签落到同一段收尾时，尾巴复制按前驱各抄一份，
        /// 归约之后就是几节相同的体（g2 LocaleFontSwitcher.GetFallbacksForLocale 的 "zh-TW" / "zh-Hant" / "zh-HK"、"zh-Hans" / "zh-CN"）。
        /// </summary>
        private static StructuredStatement.Switch MergeIdenticalCases(StructuredStatement.Switch selection)
        {
            var merged = new List<StructuredStatement.SwitchCase>(selection.Cases.Length);
            var changed = false;
            foreach (var item in selection.Cases)
            {
                var index = item.IncludesDefault || HasLabel(item.Body) || !StructuredContinuation.EndsWithTransfer(item.Body)
                    ? -1
                    : merged.FindIndex(existing => !existing.IncludesDefault
                        && !HasLabel(existing.Body)
                        && SameBody(existing.Body, item.Body));
                if (index < 0)
                {
                    merged.Add(item);
                    continue;
                }

                merged[index] = merged[index] with { Matches = [.. merged[index].Matches, .. item.Matches] };
                changed = true;
            }

            return changed ? selection with { Cases = [.. merged] } : selection;
        }


        private static HashSet<long> CollectTargetedCases(StructuredStatement.Switch selection, out bool hasNonConstant)
        {
            var targets = new HashSet<long>();
            var nonConstant = false;
            void Visit(StructuredStatement statement)
            {
                if (statement is StructuredStatement.GotoCase gotoCase)
                {
                    if (gotoCase.CaseValue is { } value)
                    {
                        if (SemanticConstants.TryInt64(value, out var constant))
                        {
                            targets.Add(constant);
                        }
                        else
                        {
                            nonConstant = true;
                        }
                    }

                    return;
                }

                if (statement is StructuredStatement.Switch)
                {
                    return;
                }

                foreach (var child in StructuredBlocks.Children(statement))
                {
                    foreach (var item in child.Statements)
                    {
                        Visit(item);
                    }
                }
            }

            foreach (var child in StructuredBlocks.Children(selection))
            {
                foreach (var item in child.Statements)
                {
                    Visit(item);
                }
            }

            hasNonConstant = nonConstant;
            return targets;
        }

        private TypeKey? EnumType(StructuredStatement.Switch selection) =>
            enums is null
                ? null
                : selection.Cases
                    .SelectMany(item => item.Matches)
                    .Prepend(selection.Selector)
                    .Select(expression => EnumKey(expression.Type))
                    .FirstOrDefault(key => key is not null);

        private TypeKey? EnumKey(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.Enum enumeration => enumeration.Type,
                TypeConstraint.ManagedValue { Type: var key } when enums!.IsEnum(key) => key,
                TypeConstraint.ManagedReference { Type: { } key } when enums!.IsEnum(key) => key,
                _ => null
            };
    }

    /// <summary>case 体执行起来与 default 相同：逐句相同；或没有 default（空的 Default 块、也没有与 default 同节的标签）、体只有 break（或什么都没有）。</summary>
    private static bool SameAsDefault(StructuredStatement.Block body, StructuredStatement.Block fallback, bool hasDefault)
    {
        var statements = Visible(body);
        var otherwise = Visible(fallback);
        if (otherwise.Count == 0 && !hasDefault)
        {
            return statements is [] or [StructuredStatement.Break];
        }

        return statements.Count == otherwise.Count
            && statements.Zip(otherwise, StructuredEquality.SameStatement).All(same => same);
    }

    private static bool SameBody(StructuredStatement.Block left, StructuredStatement.Block right)
    {
        var first = Visible(left);
        var second = Visible(right);
        return first.Count == second.Count && first.Zip(second, StructuredEquality.SameStatement).All(same => same);
    }

    private static bool HasLabel(StructuredStatement.Block block)
    {
        var labels = new List<string>();
        StructuredLabels.CollectLabels(block, labels);
        return labels.Count > 0;
    }

    private static List<StructuredStatement> Visible(StructuredStatement.Block block) =>
        [.. block.Statements.Where(statement => statement is not StructuredStatement.Label && !StructuredContinuation.IsInvisible(statement))];
}
