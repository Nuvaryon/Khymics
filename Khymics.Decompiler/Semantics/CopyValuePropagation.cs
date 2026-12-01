using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record CopyValuePropagationResult(SemanticMethod Method, int Replaced);

/// <summary>
/// 按值的来历做的全局抄写传播：互抄成网的局部在使用点换回此刻还装着同一个值的那颗根。
///
/// 出 SSA 的合并把同一个寄存器的几个版本并成一颗局部，帧变量恢复又把溢出槽的读回写成「抄帧变量」，
/// 于是同一个值算一次之后在几颗局部之间来回抄（TextCore GenerateTextMesh 把 <c>&amp;textInfo.textElementInfo</c>
/// 溢出到栈上、读回五十次：<c>a = textInfo + 48; t = a; a = t; b = t; a = b</c>）。网里每颗局部都被写了好几次，
/// 各趟「只写一次才看穿」的判据全部落空，经它们的读写都留成 load.unknown。<see cref="IdentityCopyFolding"/> 只认
/// 「每次都抄同一个源」的局部，互抄成环时每颗的源都不止一个。
///
/// 做法是前向数据流：参与抄写的每颗局部（和形参）此刻装的是哪一次「真定义」的值——非抄写的赋值语句，或入口时的形参。
/// 抄写只传递来历；真定义产生新来历，并让仍装着这条语句上一次执行结果的同类局部失效（循环里再执行一次就是新值）。
/// 定义只由常量与整个方法里不被改写的形参算出时每次结果相同，不失效。汇合时两边一样才保留；一边从没赋过值的不算——
/// 那条路上读它读到的是 LLVM 的 undef，编译器保证那个值没人在乎。
/// 使用点上局部装的来历若此刻也还装在那条真定义的目标（或形参）里，就换成它；抄写随后成了自抄或死写，由死局部清理收掉。
///
/// 值类型局部不参与（拷贝是另一块存储，可以被就地改写）；按引用交出、作 sret 缓冲、被 lambda 捕获或在 lambda 里写的局部也不参与
/// （值会在别处变）。只跟踪有成员被写过多次的抄写类：只写一次的抄写链归 IdentityCopyFolding。
/// </summary>
public static class CopyValuePropagation
{
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_COPYWEBS") == "1";

    private const int Absent = 0;
    private const int Unknown = -1;

    public static CopyValuePropagationResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var analysis = Analysis.Build(method);
        if (analysis is null)
        {
            return new CopyValuePropagationResult(method, 0);
        }

        var replaced = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (!analysis.In.TryGetValue(block.Id, out var entry))
            {
                continue;
            }

            var state = (int[])entry.Clone();
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var next = analysis.RewriteReads(statement, state, ref replaced);
                analysis.Transfer(statement, state, block.Id, index);
                if (!ReferenceEquals(next, statement))
                {
                    changed = true;
                    if (next is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local source }
                        && target.Id == source.Id)
                    {
                        continue;
                    }
                }

                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        if (Trace)
        {
            Console.Error.WriteLine($"[copywebs] {method.Method} replaced={replaced}");
        }

        if (replaced == 0)
        {
            return new CopyValuePropagationResult(method, 0);
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters);
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id, block));
        }

        result.EntryBlockId = method.EntryBlockId;
        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return new CopyValuePropagationResult(DeadLocalElimination.Apply(result).Method, replaced);
    }

    /// <summary>
    /// <c>target = source</c> 是原样抄写：两边同型，或者同一个域（整数 / 指针 / 引用一域，浮点一域）、同宽。这一阶段类型标签还没统一，
    /// 同一颗溢出再读回的地址各处可能标成 <c>ref T</c>、<c>i64</c> 或未知；未知的寄存器局部按寄存器视图定宽（x / d 是 64 位，w / s 是 32 位）。
    /// 窄抄（<c>mov w8, w9</c> 只要低 32 位）和跨域（<c>fmov</c>）不是同一个值；两种不同的托管类之间也不是（那是转换）。
    /// </summary>
    internal static bool IsIdentityCopy(SemanticExpression target, SemanticExpression source)
    {
        if (TypeConstraintShape.Same(target.Type, source.Type))
        {
            return true;
        }

        if (target.Type is TypeConstraint.ManagedReference { Type: not null }
            && source.Type is TypeConstraint.ManagedReference { Type: not null })
        {
            return false;
        }

        return View(target) is { } left && View(source) is { } right && left == right;
    }

    /// <summary>值落在哪一域、多宽。ManagedByRef 指向外部可变存储，不能当作 64 位整数值视图做跨写抄写传播。</summary>
    private static (bool Float, int Width)? View(SemanticExpression expression) => expression.Type switch
    {
        TypeConstraint.Integer integer => (false, integer.Width),
        TypeConstraint.Enum enumeration => (false, enumeration.Underlying.Width),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => (false, 64),
        TypeConstraint.Float floating => (true, floating.Width),
        TypeConstraint.Unknown => RegisterView(expression switch
        {
            SemanticExpression.Local local => local.PreferredName,
            _ => null
        }),
        _ => null
    };

    private static (bool Float, int Width)? RegisterView(string? name) =>
        name is { Length: >= 2 } && name.Skip(1).All(char.IsDigit)
            ? name[0] switch
            {
                'x' => (false, 64),
                'w' => (false, 32),
                'd' => (true, 64),
                's' => (true, 32),
                _ => null
            }
            : null;

    /// <summary>局部与形参共用的槽：局部按编号，形参按 <c>-(下标 + 2)</c>（this 的下标是 -1）。</summary>
    private static long Key(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local local => local.Id,
        SemanticExpression.Parameter parameter => -(parameter.Index + 2L),
        _ => long.MinValue
    };

    private sealed class Analysis
    {
        private readonly SemanticMethod _method;
        private readonly Dictionary<long, int> _slots;
        private readonly SemanticExpression[] _representatives;
        private readonly int[][] _classes;
        private readonly int[] _classOf;
        private readonly Dictionary<(int Block, int Index), int> _definitions;
        private readonly List<int> _origins = [Unknown];
        private readonly List<bool> _invariant = [false];
        private readonly int[] _entryValues;

        public Dictionary<int, int[]> In { get; } = [];

        private Analysis(
            SemanticMethod method,
            Dictionary<long, int> slots,
            SemanticExpression[] representatives,
            int[][] classes,
            int[] classOf,
            HashSet<int> assignedParameters)
        {
            _method = method;
            _slots = slots;
            _representatives = representatives;
            _classes = classes;
            _classOf = classOf;
            _definitions = [];
            _entryValues = new int[slots.Count];
            foreach (var (key, slot) in slots)
            {
                if (key < 0)
                {
                    _entryValues[slot] = NewValue(slot, invariant: true);
                }
            }

            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (block.Statements[index] is SemanticStatement.Assign assign
                        && Slot(assign.Target) is { } slot
                        && CopySource(assign) is null)
                    {
                        _definitions[(block.Id, index)] = NewValue(slot, IsInvariant(assign.Value, assignedParameters, 0));
                    }
                }
            }
        }

        private int NewValue(int slot, bool invariant)
        {
            _origins.Add(slot);
            _invariant.Add(invariant);
            return _origins.Count - 1;
        }

        public static Analysis? Build(SemanticMethod method)
        {
            var excluded = new HashSet<long>();
            var assignedParameters = new HashSet<int>();
            var assignCounts = new Dictionary<long, int>();
            var representatives = new Dictionary<long, SemanticExpression>();
            var copies = new List<(long Target, long Source)>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    switch (expression)
                    {
                        case SemanticExpression.Local or SemanticExpression.Parameter:
                            var key = Key(expression);
                            representatives.TryAdd(key, expression);
                            // 值类型是一块存储：拷贝之后各自可以被就地改写。按引用的形参与局部在语义层是那处存储的值视图，随时可能被别处改。
                            if (expression.Type is TypeConstraint.ManagedValue or TypeConstraint.Conflict or TypeConstraint.ManagedByRef
                                || expression is SemanticExpression.Local { Id: < 0 })
                            {
                                excluded.Add(key);
                            }

                            break;
                        case SemanticExpression.AddressOf addressOf:
                            if (addressOf.Target is SemanticExpression.Local or SemanticExpression.Parameter)
                            {
                                excluded.Add(Key(addressOf.Target));
                            }

                            break;
                        case SemanticExpression.Unary { Operator: "&" or "ref" or "out" or "addr", Operand: SemanticExpression.Local or SemanticExpression.Parameter } taken:
                            excluded.Add(Key(taken.Operand));
                            break;
                        case SemanticExpression.NewObject newObj:
                            for (var index = 0; !newObj.ParameterTypes.IsDefault && index < newObj.Arguments.Length && index < newObj.ParameterTypes.Length; index++)
                            {
                                if (newObj.Arguments[index] is SemanticExpression.Local or SemanticExpression.Parameter
                                    && newObj.ParameterTypes[index] is TypeConstraint.ManagedByRef)
                                {
                                    excluded.Add(Key(newObj.Arguments[index]));
                                }
                            }

                            break;
                        case SemanticExpression.Lambda lambda:
                            foreach (var inner in lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All))
                            {
                                if (inner is SemanticExpression.Local or SemanticExpression.Parameter)
                                {
                                    excluded.Add(Key(inner));
                                }
                            }

                            foreach (var inner in lambda.BodyStatements)
                            {
                                if (inner is SemanticStatement.Assign { Target: SemanticExpression.Parameter written })
                                {
                                    assignedParameters.Add(written.Index);
                                }
                            }

                            break;
                        case SemanticExpression.Call call:
                            if (call.StructureReturn is SemanticExpression.Local or SemanticExpression.Parameter)
                            {
                                excluded.Add(Key(call.StructureReturn));
                            }

                            // 按引用交出去的局部由被调方就地改写。只认签名写明按引用的那一格（同 IdentityCopyFolding：签名还没解出来时
                            // 直接作实参的局部多半是按值放在寄存器里的）。
                            for (var index = 0; index < call.Arguments.Length; index++)
                            {
                                if (call.Arguments[index] is SemanticExpression.Local or SemanticExpression.Parameter
                                    && !call.ParameterTypes.IsDefault
                                    && index < call.ParameterTypes.Length
                                    && call.ParameterTypes[index] is TypeConstraint.ManagedByRef)
                                {
                                    excluded.Add(Key(call.Arguments[index]));
                                }
                            }

                            break;
                        case SemanticExpression.RuntimeIntrinsic { StructureReturn: SemanticExpression.Local or SemanticExpression.Parameter } intrinsic:
                            excluded.Add(Key(intrinsic.StructureReturn!));
                            break;
                    }
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local or SemanticExpression.Parameter } assign)
                {
                    var target = Key(assign.Target);
                    assignCounts[target] = assignCounts.GetValueOrDefault(target) + 1;
                    if (assign.Target is SemanticExpression.Parameter parameter)
                    {
                        assignedParameters.Add(parameter.Index);
                    }

                    if (assign.Value is SemanticExpression.Local or SemanticExpression.Parameter
                        && IsIdentityCopy(assign.Target, assign.Value))
                    {
                        copies.Add((target, Key(assign.Value)));
                    }
                }
            }

            // 抄写类：抄写边连起来的局部 / 形参。只看有成员被写过多次的类。
            var parent = new Dictionary<long, long>();
            long Find(long key)
            {
                while (parent.TryGetValue(key, out var up) && up != key)
                {
                    var grand = parent.GetValueOrDefault(up, up);
                    parent[key] = grand;
                    key = grand;
                }

                return key;
            }

            foreach (var (target, source) in copies)
            {
                if (excluded.Contains(target) || excluded.Contains(source) || target == source)
                {
                    continue;
                }

                parent.TryAdd(target, target);
                parent.TryAdd(source, source);
                var left = Find(target);
                var right = Find(source);
                if (left != right)
                {
                    parent[left] = right;
                }
            }

            var members = parent.Keys
                .GroupBy(Find)
                .Where(group => group.Any(key => assignCounts.GetValueOrDefault(key) >= 2))
                .Select(group => group.OrderBy(key => key).ToArray())
                .ToList();
            if (members.Count == 0)
            {
                return null;
            }

            var slots = new Dictionary<long, int>();
            var classes = new int[members.Count][];
            var classOf = new List<int>();
            for (var group = 0; group < members.Count; group++)
            {
                classes[group] = new int[members[group].Length];
                for (var index = 0; index < members[group].Length; index++)
                {
                    var slot = slots.Count;
                    slots[members[group][index]] = slot;
                    classes[group][index] = slot;
                    classOf.Add(group);
                }
            }

            var representativeArray = new SemanticExpression[slots.Count];
            foreach (var (key, slot) in slots)
            {
                representativeArray[slot] = representatives[key];
            }

            var analysis = new Analysis(method, slots, representativeArray, classes, [.. classOf], assignedParameters);
            var solved = analysis.Solve();
            if (Trace)
            {
                Console.Error.WriteLine($"[copywebs] {method.Method} classes={classes.Length} slots={slots.Count} solved={solved}");
            }

            return solved ? analysis : null;
        }

        private int? Slot(SemanticExpression expression) =>
            expression is SemanticExpression.Local or SemanticExpression.Parameter
            && _slots.TryGetValue(Key(expression), out var slot)
                ? slot
                : null;

        /// <summary>这一句是跟踪中的两颗之间的原样抄写时给出源槽。</summary>
        private int? CopySource(SemanticStatement.Assign assign) =>
            assign.Value is SemanticExpression.Local or SemanticExpression.Parameter
            && Slot(assign.Target) is not null
            && IsIdentityCopy(assign.Target, assign.Value)
                ? Slot(assign.Value)
                : null;

        /// <summary>
        /// 每次执行都得出同一个值：只由常量、整个方法里不被改写的形参与纯算术 / 地址算术组成。
        /// 局部即使只写一次也可能在循环里每轮一个值，不算。
        /// </summary>
        private static bool IsInvariant(SemanticExpression value, HashSet<int> assignedParameters, int depth) => depth <= 16 && value switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Parameter parameter => !assignedParameters.Contains(parameter.Index)
                && parameter.Type is not (TypeConstraint.ManagedByRef or TypeConstraint.ManagedValue),
            SemanticExpression.Binary { Operator: "+" or "-" or "*" or "<<" or ">>" or ">>u" or "&" or "|" or "^" } binary =>
                IsInvariant(binary.Left, assignedParameters, depth + 1) && IsInvariant(binary.Right, assignedParameters, depth + 1),
            SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "truncate" } unary =>
                IsInvariant(unary.Operand, assignedParameters, depth + 1),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub"
                    or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                Arguments.Length: 2,
                StructureReturn: null
            } pointer => pointer.Arguments.All(argument => IsInvariant(argument, assignedParameters, depth + 1)),
            _ => false
        };

        public void Transfer(SemanticStatement statement, int[] state, int block, int index)
        {
            if (statement is not SemanticStatement.Assign assign || Slot(assign.Target) is not { } target)
            {
                return;
            }

            if (CopySource(assign) is { } source)
            {
                state[target] = state[source];
                return;
            }

            var value = _definitions[(block, index)];
            if (!_invariant[value])
            {
                // 这条语句再执行一次：同类里还装着上一次结果的那几颗不再是此刻的值。
                foreach (var member in _classes[_classOf[target]])
                {
                    if (state[member] == value)
                    {
                        state[member] = Unknown;
                    }
                }
            }

            state[target] = value;
        }

        public SemanticStatement RewriteReads(SemanticStatement statement, int[] state, ref int replaced)
        {
            var any = false;
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (Slot(expression) is { } slot && Replacement(slot, state) is not null)
                {
                    any = true;
                    break;
                }
            }

            if (!any)
            {
                return statement;
            }

            var count = 0;
            var next = SemanticExpressionMap.MapReads(statement, expression =>
            {
                if (Slot(expression) is not { } slot || Replacement(slot, state) is not { } root)
                {
                    return expression;
                }

                count++;
                // 局部保留这一处的类型（同一颗值在这个位置按什么读没有变，局部声明成什么型后面统一定）；形参按它声明的类型——
                // 带上被换掉那颗抄本的弱类型（object），发射时每处都要补一次多余的转换。
                return root switch
                {
                    SemanticExpression.Local local => local with { Type = expression.Type, Evidence = expression.Evidence },
                    SemanticExpression.Parameter parameter => _method.Parameters.FirstOrDefault(declared => declared.Index == parameter.Index) ?? parameter,
                    _ => expression
                };
            });
            if (count == 0)
            {
                return statement;
            }

            replaced += count;
            return next;
        }

        /// <summary>槽此刻装的值若是一次真定义（或入口形参）的、而那次定义的目标此刻仍装着它，给出目标。</summary>
        private SemanticExpression? Replacement(int slot, int[] state)
        {
            var value = state[slot];
            if (value <= 0)
            {
                return null;
            }

            var origin = _origins[value];
            return origin != slot && state[origin] == value ? _representatives[origin] : null;
        }

        /// <summary>块级前向数据流（逆后序工作表）。不收敛时放弃整个方法。</summary>
        private bool Solve()
        {
            var blocks = _method.Blocks.ToDictionary(block => block.Id);
            var indirect = SemanticReachability.IndirectTargets(_method);
            var successors = new Dictionary<int, (int[] Normal, int[] Exceptional)>();
            foreach (var block in _method.Blocks)
            {
                var normal = SemanticReachability.StatementSuccessors(block)
                    .Concat(block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch) ? indirect : [])
                    .Where(blocks.ContainsKey)
                    .Distinct()
                    .ToArray();
                var exceptional = block.ExceptionSuccessors.IsDefaultOrEmpty
                    ? []
                    : block.ExceptionSuccessors.Where(blocks.ContainsKey).Distinct().ToArray();
                successors[block.Id] = (normal, exceptional);
            }

            var order = ReversePostorder(_method.EntryBlockId, successors);
            var rank = new Dictionary<int, int>();
            for (var index = 0; index < order.Count; index++)
            {
                rank[order[index]] = index;
            }

            var entry = new int[_slots.Count];
            Array.Copy(_entryValues, entry, entry.Length);
            In[_method.EntryBlockId] = entry;
            var pending = new SortedSet<int> { 0 };
            var budget = 64 * Math.Max(1, order.Count);
            while (pending.Count > 0)
            {
                if (budget-- <= 0)
                {
                    return false;
                }

                var id = order[pending.Min];
                pending.Remove(pending.Min);
                var state = (int[])In[id].Clone();
                var block = blocks[id];
                var (normal, exceptional) = successors[id];
                int[]? thrown = exceptional.Length > 0 ? (int[])state.Clone() : null;
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    Transfer(block.Statements[index], state, id, index);
                    if (thrown is not null)
                    {
                        Join(thrown, state);
                    }
                }

                foreach (var target in normal)
                {
                    if (Merge(target, state) && rank.TryGetValue(target, out var position))
                    {
                        pending.Add(position);
                    }
                }

                foreach (var target in exceptional)
                {
                    if (Merge(target, thrown!) && rank.TryGetValue(target, out var position))
                    {
                        pending.Add(position);
                    }
                }
            }

            return true;
        }

        private bool Merge(int target, int[] flow)
        {
            if (!In.TryGetValue(target, out var existing))
            {
                In[target] = (int[])flow.Clone();
                return true;
            }

            return Join(existing, flow);
        }

        /// <summary>逐槽合流进 <paramref name="into"/>：没赋过值的一边不算，两边不同就不知道。</summary>
        private static bool Join(int[] into, int[] flow)
        {
            var changed = false;
            for (var index = 0; index < into.Length; index++)
            {
                var current = into[index];
                var incoming = flow[index];
                var merged = current == incoming || incoming == Absent
                    ? current
                    : current == Absent ? incoming : Unknown;
                if (merged != current)
                {
                    into[index] = merged;
                    changed = true;
                }
            }

            return changed;
        }

        private static List<int> ReversePostorder(int entry, Dictionary<int, (int[] Normal, int[] Exceptional)> successors)
        {
            var visited = new HashSet<int>();
            var postorder = new List<int>();
            var stack = new Stack<(int Block, int Next)>();
            if (successors.ContainsKey(entry))
            {
                stack.Push((entry, 0));
                visited.Add(entry);
            }

            while (stack.Count > 0)
            {
                var (block, next) = stack.Pop();
                var (normal, exceptional) = successors[block];
                if (next < normal.Length + exceptional.Length)
                {
                    stack.Push((block, next + 1));
                    var successor = next < normal.Length ? normal[next] : exceptional[next - normal.Length];
                    if (successors.ContainsKey(successor) && visited.Add(successor))
                    {
                        stack.Push((successor, 0));
                    }

                    continue;
                }

                postorder.Add(block);
            }

            postorder.Reverse();
            return postorder;
        }
    }
}
