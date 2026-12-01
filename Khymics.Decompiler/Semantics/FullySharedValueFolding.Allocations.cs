using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

public static partial class FullySharedValueFolding
{
    private const int MaximumNamingRounds = 64;

    /// <summary>
    /// alloca 出来的每一块都要有一个只赋值一次的局部拿着它的地址：<see cref="Shape"/> 按这个局部认栈槽、查泄漏。机器码不总是这样留着：
    /// <list type="bullet">
    /// <item>地址溢出到帧上又前递回来之后只剩代进各处的算式（<c>memset(上一块 - 对齐(size), 0, size)</c>、构造的接收者），没有局部；</item>
    /// <item>出 SSA 时地址和往 T 形参传值的那个局部并成了一个（<c>x27 = P; if (值类型) memcpy(x27, V) else x27 = *V</c>），
    /// 下一块 alloca 又是从它减出来的；</item>
    /// <item>同一个算式算了两遍，各进一个局部。</item>
    /// </list>
    /// 一块的地址由它在 alloca 链上的位置定：<c>上一块 - 对齐(sizeof(T) + 多出的字节)</c>，一路写到帧基址。链上每个局部都只赋值一次，
    /// 所以这个算式在哪儿求值都是同一个地址。按它给每一块定名：只有一个单赋值局部拿着它、别处再没有这个算式的不用动；
    /// 否则在算式各项都有了定义之后补一个名字，各处出现（代进语句里的算式、局部的定义、多次赋值的局部的那一次赋值）都换成它，
    /// 多次赋值的局部里只被那一次赋值到达的读也跟着换。一轮只认基址已经有名字的块，链要走几轮。
    /// </summary>
    private static SemanticMethod NameAllocations(SemanticMethod method, IStaticFieldLookup layout, long sizeOffset)
    {
        for (var round = 0; round < MaximumNamingRounds; round++)
        {
            if (new Shape(method, layout, sizeOffset).NameAllocations() is not { } named)
            {
                break;
            }

            method = named;
        }

        return method;
    }

    private sealed partial class Shape
    {
        private readonly Dictionary<int, string> _canonicalLocals = [];

        private bool IsSlotAllocation(SemanticExpression expression) =>
            TryAllocation(expression, out _, out var boxBuffer) && !boxBuffer;

        /// <summary>
        /// 地址的规范写法：单赋值局部换成它的定义，alloca 写成（上一块，类型令牌，多出的字节），帧上的固定地址写成相对入口 sp 的位移。
        /// 别名局部、代进用处的算式、定义这块的那个局部得到同一把键。
        /// </summary>
        private string Canonical(SemanticExpression expression, int depth = 0)
        {
            if (expression is SemanticExpression.Local local && _definitions.TryGetValue(local.Id, out var definition))
            {
                if (_canonicalLocals.TryGetValue(local.Id, out var known))
                {
                    return known;
                }

                // 定义链回到自己时按局部本身写。
                _canonicalLocals[local.Id] = SemanticDump.Expression(local);
                return _canonicalLocals[local.Id] = depth < 96 ? Canonical(definition, depth + 1) : SemanticDump.Expression(local);
            }

            if (depth < 96
                && expression is SemanticExpression.Binary { Operator: "-" or "sub" } subtract
                && AlignedAmount(subtract.Right) is var (sized, extra))
            {
                return $"alloca({Canonical(subtract.Left, depth + 1)}, {SemanticDump.Expression(sized)}, {extra})";
            }

            return AddressForm.Of(expression, _definitions) is { IsFrame: true } frame
                ? $"frame{frame.Constant}"
                : SemanticDump.Expression(expression);
        }

        /// <summary>一轮定名；没有要改的返回空。</summary>
        public SemanticMethod? NameAllocations()
        {
            // 每把键的出现处：整颗值就是它的单赋值局部（现成的名字）、多次赋值的局部装它的那一次赋值、代进语句里的算式。
            var holders = new Dictionary<string, List<(SemanticExpression.Local Local, int Block, int Index)>>(StringComparer.Ordinal);
            var merged = new List<(string Key, int Local, SemanticExpression Written)>();
            var sites = new Dictionary<string, List<(int Block, int Index)>>(StringComparer.Ordinal);
            var samples = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
            foreach (var block in _method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    SemanticExpression? whole = null;
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                        && IsSlotAllocation(value))
                    {
                        whole = value;
                        var key = Canonical(value);
                        Occurs(key, value, block.Id, index);
                        var writes = _writes[target.Id];
                        if (writes.Count == 1)
                        {
                            if (!holders.TryGetValue(key, out var owned))
                            {
                                holders[key] = owned = [];
                            }

                            owned.Add((target, block.Id, index));
                        }
                        else
                        {
                            merged.Add((key, target.Id, value));
                        }
                    }

                    foreach (var node in SemanticExpressionWalk.All(statement))
                    {
                        if (!ReferenceEquals(node, whole) && node is SemanticExpression.Binary && IsSlotAllocation(node))
                        {
                            Occurs(Canonical(node), node, block.Id, index);
                        }
                    }
                }
            }

            var names = new Dictionary<string, SemanticExpression.Local>(StringComparer.Ordinal);
            var hoisted = new List<(int Block, int After, SemanticStatement Statement)>();
            var nextLocal = _firstLocal;
            SemanticDominators? dominators = null;
            foreach (var (key, occurrences) in sites)
            {
                var owned = holders.GetValueOrDefault(key) ?? [];
                if (owned.Count == 1 && occurrences.Count == 1)
                {
                    continue;
                }

                dominators ??= SemanticDominators.Compute(_method);
                var sample = samples[key];
                if (HoistPoint(sample, dominators) is not var (hoistBlock, after))
                {
                    continue;
                }

                var name = new SemanticExpression.Local(nextLocal++, null, sample.Type, sample.Evidence);
                names[key] = name;
                hoisted.Add((hoistBlock, after, new SemanticStatement.Assign(name, sample, sample.Evidence)));
            }

            if (names.Count == 0)
            {
                return null;
            }

            // 多次赋值的局部装这块地址的那一次赋值（按写进去的那棵算式认）→ 这块的名字。
            var renames = new Dictionary<SemanticExpression, SemanticExpression.Local>(ReferenceEqualityComparer.Instance);
            var shared = new HashSet<int>();
            foreach (var (key, local, written) in merged)
            {
                if (names.TryGetValue(key, out var name))
                {
                    renames[written] = name;
                    shared.Add(local);
                }
            }

            var reaching = renames.Count == 0 ? null : new ReachingDefinitions(_method);

            var changed = hoisted.Count > 0;
            var rebuilt = new List<SemanticBlock>(_method.Blocks.Count);
            foreach (var block in _method.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                statements.AddRange(hoisted.Where(item => item.Block == block.Id && item.After < 0).Select(item => item.Statement));
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var next = renames.Count == 0 ? statement : RenameReads(statement, block.Id, index);
                    next = ReplaceOccurrences(next);
                    changed |= !ReferenceEquals(next, statement);
                    statements.Add(next);
                    statements.AddRange(hoisted.Where(item => item.Block == block.Id && item.After == index).Select(item => item.Statement));
                }

                rebuilt.Add(new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors));
            }

            return changed ? AccessPathFolding.WithBlocks(_method, rebuilt) : null;

            void Occurs(string key, SemanticExpression expression, int block, int index)
            {
                samples.TryAdd(key, expression);
                if (!sites.TryGetValue(key, out var list))
                {
                    sites[key] = list = [];
                }

                if (!list.Contains((block, index)))
                {
                    list.Add((block, index));
                }
            }

            SemanticExpression Replace(SemanticExpression node) =>
                node is SemanticExpression.Binary && IsSlotAllocation(node) && names.TryGetValue(Canonical(node), out var name)
                    ? name
                    : node;

            SemanticStatement ReplaceOccurrences(SemanticStatement statement)
            {
                // 名字自己的定义：整颗值留着，只换里面的（上一块的算式）。
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Binary value } assign
                    && IsSlotAllocation(value)
                    && names.TryGetValue(Canonical(value), out var own)
                    && own.Id == target.Id)
                {
                    var left = SemanticExpressionRewrite.Expression(value.Left, Replace);
                    var right = SemanticExpressionRewrite.Expression(value.Right, Replace);
                    return ReferenceEquals(left, value.Left) && ReferenceEquals(right, value.Right)
                        ? statement
                        : assign with { Value = value with { Left = left, Right = right } };
                }

                return SemanticExpressionRewrite.Statement(statement, Replace);
            }

            // 多次赋值的局部：只被装地址的那一次赋值到达的读（<see cref="ReachingDefinitions"/>：每条路上最后写它的都是那一句），读到的就是那块的地址。
            SemanticStatement RenameReads(SemanticStatement statement, int block, int index)
            {
                SemanticExpression Rename(SemanticExpression node) =>
                    node is SemanticExpression.Local read
                    && shared.Contains(read.Id)
                    && reaching!.TryResolve(read.Id, (block, index), out var written)
                    && renames.TryGetValue(written, out var name)
                        ? name
                        : node;

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign)
                {
                    var value = SemanticExpressionRewrite.Expression(assign.Value, Rename);
                    return ReferenceEquals(value, assign.Value) ? statement : assign with { Value = value };
                }

                return SemanticExpressionRewrite.Statement(statement, Rename);
            }
        }

        private static bool Before((int Block, int Index) first, (int Block, int Index) second, SemanticDominators dominators) =>
            first.Block == second.Block ? first.Index < second.Index : dominators.Dominates(first.Block, second.Block);

        /// <summary>
        /// 算式里各局部的定义都在它前面的最早位置：最靠后的那个定义之后（块，语句下标；下标 -1 是入口块块首）。
        /// 有局部不止一次赋值、或几个定义谁也不支配谁时为空。
        /// </summary>
        private (int Block, int After)? HoistPoint(SemanticExpression expression, SemanticDominators dominators)
        {
            (int Block, int Index)? deepest = null;
            foreach (var leaf in SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>())
            {
                if (!_writes.TryGetValue(leaf.Id, out var writes))
                {
                    continue;
                }

                if (writes.Count != 1)
                {
                    return null;
                }

                var site = (writes[0].Block, writes[0].Index);
                if (deepest is not { } current || Before(current, site, dominators))
                {
                    deepest = site;
                }
                else if (current != site && !Before(site, current, dominators))
                {
                    return null;
                }
            }

            return deepest is { } found ? (found.Block, found.Index) : (_method.EntryBlockId, -1);
        }
    }
}
