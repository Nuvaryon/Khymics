using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 显示类的标量替换（SROA）。
///
/// 编译器把被 lambda 捕获的局部变量提升成显示类的字段：<c>d = new DC(); d.x = e; new Action(d, b__0)</c>。
/// 显示类字段就是源码里被捕获的那个变量本身——lambda 与外层方法共享同一份存储。所以只要显示类实例
/// 只流向「自己方法的委托构造 / 调用」和「自己的字段读写」，就可以把每个字段换成一个局部变量 V：
/// 外层的 <c>d.x</c> 读写变成 <c>V</c>，lambda 体里的 <c>this.x</c> 换成同一个 <c>V</c>（C# 的 lambda 捕获按引用共享，
/// 与显示类字段同构）。显示类实例在哪个块分配决定捕获变量的作用域（循环里每轮新建一份），这里不动分配的位置，
/// 局部的声明由作用域归一化落在对应的最内层块。
///
/// 只出现一次写入、且写入值不会变的字段（形参、<c>this</c>、常量、别的显示类）不另开局部，直接用那个值。
/// 判据全部来自 IR 结构：显示类局部的每次出现必须落在上述几种位置之一，闭包方法体里的 <c>this</c> 只许当字段接收者；
/// 不满足的显示类原样留给后面的路径，不改动。
/// </summary>
public static partial class DisplayClassLambdaFolding
{
    private sealed class DisplayFieldFacts(string name)
    {
        public string Name { get; } = name;

        public TypeConstraint? Type { get; set; }

        public EvidenceSet? Evidence { get; set; }

        /// <summary>外层语句 <c>d.f = v</c> 的次数。</summary>
        public int HostWrites { get; set; }

        public SemanticExpression? SoleValue { get; set; }

        /// <summary>被写进子字段 / 被闭包体写 / 按引用传出：值会变，不能当常量转发。</summary>
        public bool Mutated { get; set; }

        public bool HostReads { get; set; }

        public bool ClosureReads { get; set; }
    }

    private sealed class DisplayUse(int id, TypeKey type)
    {
        public int Id { get; } = id;

        public TypeKey Type { get; } = type;

        public int Allocations { get; set; }

        public string? RejectedBecause { get; set; }

        public Dictionary<string, DisplayFieldFacts> Fields { get; } = new(StringComparer.Ordinal);

        public List<SemanticExpression.NewObject> DelegateSites { get; } = [];

        public List<SemanticExpression.Call> MethodCalls { get; } = [];

        /// <summary>本显示类实例被存进了哪个显示类的哪个字段（<c>&lt;&gt;8__locals1</c>）。</summary>
        public List<(int Owner, string Field)> AliasStores { get; } = [];

        public DisplayFieldFacts Field(string name)
        {
            if (!Fields.TryGetValue(name, out var facts))
            {
                facts = new DisplayFieldFacts(name);
                Fields[name] = facts;
            }

            return facts;
        }
    }

    internal sealed record ScalarizationResult(
        SemanticMethod Method,
        Dictionary<int, Dictionary<string, SemanticExpression>> Captures,
        HashSet<int> Locals);

    /// <summary>
    /// 在扫描显示类之前，对包含显示类分配且存在多次整值定义的局部运行标准 CFG（含异常边）到达定义 def-use web 拆分：
    /// 若同一寄存器局部承载了多段互不相交的生命周期（例如 Clang 复用 x22 先后分配 DisplayClass14_1 与 DisplayClass14_2），
    /// 将各不交 web 拆成独立局部 ID，使后续 SROA / FieldWrites / StripDisplayClass 都能精确独立处理。
    /// </summary>
    private static SemanticMethod SplitDisplayClassWebs(SemanticMethod method)
    {
        var defCounts = new Dictionary<int, int>();
        var displayAllocated = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    defCounts[target.Id] = defCounts.GetValueOrDefault(target.Id) + 1;
                    if (IsDisplayClassAllocation(value))
                    {
                        displayAllocated.Add(target.Id);
                    }
                }
            }
        }

        var candidates = displayAllocated.Where(id => defCounts.GetValueOrDefault(id) >= 2).ToHashSet();
        if (candidates.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        // 每个定义点用 (BlockId, StmtIndex) 唯一标识，编号 0..defs.Count-1。
        var defs = new List<(int BlockId, int StmtIndex, int LocalId, TypeConstraint Type)>();
        var defIndexAt = new Dictionary<(int BlockId, int StmtIndex), int>();
        var defsByLocal = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val }
                    && candidates.Contains(target.Id))
                {
                    var idx = defs.Count;
                    var defType = val.Type is not TypeConstraint.Unknown ? val.Type : target.Type;
                    defs.Add((block.Id, i, target.Id, defType));
                    defIndexAt[(block.Id, i)] = idx;
                    (defsByLocal.TryGetValue(target.Id, out var list) ? list : defsByLocal[target.Id] = []).Add(idx);
                }
            }
        }

        // 前向到达定义数据流（包含正常后继、异常后继与 jump-table IndirectBranch 目标）。
        const int UndefinedDef = -1;
        var inDefs = method.Blocks.ToDictionary(b => b.Id, _ => new Dictionary<int, HashSet<int>>());
        var outDefs = method.Blocks.ToDictionary(b => b.Id, _ => new Dictionary<int, HashSet<int>>());
        if (inDefs.TryGetValue(method.EntryBlockId, out var entryIn))
        {
            foreach (var locId in candidates)
            {
                entryIn[locId] = [UndefinedDef];
            }
        }
        var indirectTargets = SemanticReachability.IndirectTargets(method);
        var preds = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            var succs = SemanticReachability.Successors(block);
            if (indirectTargets.Count > 0 && block.Statements.Any(s => s is SemanticStatement.IndirectBranch))
            {
                succs = succs.Concat(indirectTargets);
            }

            foreach (var succ in succs.Distinct())
            {
                if (blocks.ContainsKey(succ))
                {
                    (preds.TryGetValue(succ, out var list) ? list : preds[succ] = []).Add(block.Id);
                }
            }
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in method.Blocks)
            {
                var incoming = inDefs[block.Id];
                var inChanged = false;
                if (preds.TryGetValue(block.Id, out var predList))
                {
                    foreach (var predId in predList)
                    {
                        foreach (var (locId, defSet) in outDefs[predId])
                        {
                            if (!incoming.TryGetValue(locId, out var targetSet))
                            {
                                incoming[locId] = [.. defSet];
                                inChanged = true;
                            }
                            else
                            {
                                var before = targetSet.Count;
                                targetSet.UnionWith(defSet);
                                inChanged |= targetSet.Count != before;
                            }
                        }
                    }
                }

                var current = new Dictionary<int, HashSet<int>>(incoming.Count);
                foreach (var (locId, defSet) in incoming)
                {
                    current[locId] = [.. defSet];
                }

                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (defIndexAt.TryGetValue((block.Id, i), out var defIdx))
                    {
                        var locId = defs[defIdx].LocalId;
                        current[locId] = [defIdx];
                    }
                }

                var outgoing = outDefs[block.Id];
                var outChanged = outgoing.Count != current.Count;
                if (!outChanged)
                {
                    foreach (var (locId, defSet) in current)
                    {
                        if (!outgoing.TryGetValue(locId, out var prev) || !prev.SetEquals(defSet))
                        {
                            outChanged = true;
                            break;
                        }
                    }
                }

                if (outChanged || inChanged)
                {
                    outDefs[block.Id] = current;
                    changed |= outChanged;
                }
            }
        }

        // 并查集合并到达同一使用点的定义（包括未定义入口合并到第一个 def）。
        var parent = Enumerable.Range(0, defs.Count).ToArray();
        int Find(int x)
        {
            while (parent[x] != x)
            {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }

            return x;
        }

        void Union(int a, int b)
        {
            var ra = Find(a);
            var rb = Find(b);
            if (ra != rb)
            {
                parent[rb] = ra;
            }
        }

        // 记录每个语句读某个 candidate 局部时到达该处的唯一 web（若为空则记 -1 表示入口 live-in）。
        var stmtUseReaching = new Dictionary<(int BlockId, int StmtIndex, int LocalId), int>();
        var hasLiveInUse = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            var current = new Dictionary<int, HashSet<int>>();
            foreach (var (locId, defSet) in inDefs[block.Id])
            {
                current[locId] = [.. defSet];
            }

            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                var isDefHere = defIndexAt.TryGetValue((block.Id, i), out var defIdxHere);
                var defLocalHere = isDefHere ? defs[defIdxHere].LocalId : -1;

                // 收集本语句中所有对 candidate 局部的读取（整值赋值的左值目标本身不算读，只看其右值）。
                IEnumerable<SemanticExpression> roots = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v }
                    && t.Id == defLocalHere
                        ? [v]
                        : SemanticExpressionWalk.Roots(stmt);
                var usedHere = new HashSet<int>();
                foreach (var root in roots)
                {
                    foreach (var node in SemanticExpressionWalk.All(root))
                    {
                        if (node is SemanticExpression.Local loc && candidates.Contains(loc.Id))
                        {
                            usedHere.Add(loc.Id);
                        }
                    }
                }

                foreach (var locId in usedHere)
                {
                    if (current.TryGetValue(locId, out var reaching) && reaching.Count > 0)
                    {
                        var hasUndefined = reaching.Contains(UndefinedDef);
                        var first = -1;
                        foreach (var d in reaching)
                        {
                            if (d < 0)
                            {
                                continue;
                            }

                            if (first < 0)
                            {
                                first = d;
                            }
                            else
                            {
                                Union(first, d);
                            }
                        }

                        if (hasUndefined || first < 0)
                        {
                            hasLiveInUse.Add(locId);
                        }
                        else
                        {
                            stmtUseReaching[(block.Id, i, locId)] = first;
                        }
                    }
                    else
                    {
                        hasLiveInUse.Add(locId);
                    }
                }

                if (isDefHere)
                {
                    current[defLocalHere] = [defIdxHere];
                }
            }
        }

        // 若同一 candidate 局部上存在相同显示类定义的多个 web（例如迭代器跨 yield 把 `d = new DC()` 存进 `this.<>8__1`
        // 后再经 `d = this.<>8__1` 读回同一个局部），它们可能指向同一个堆实例，绝不可拆成两份独立捕获变量！
        // 因此按显示类定义合并同类型 web：仅拆分不同显示类类型（如 DisplayClass14_1 vs DisplayClass14_2）
        // 或显示类与非显示类之间的真正不交寄存器复用！
        static TypeKey? DisplayTypeOf(TypeConstraint t) => t switch
        {
            TypeConstraint.ManagedReference { Type: { } rt } when IsDisplayClassName(rt.Name) => rt,
            TypeConstraint.ManagedValue { Type: { } vt } when IsDisplayClassName(vt.Name) => vt,
            _ => null
        };

        foreach (var (_, localDefs) in defsByLocal)
        {
            var repByDisplayType = new List<(TypeKey Type, int DefIdx)>();
            foreach (var d in localDefs)
            {
                if (DisplayTypeOf(defs[d].Type) is not { } dcType)
                {
                    continue;
                }

                var matched = false;
                for (var k = 0; k < repByDisplayType.Count; k++)
                {
                    if (TypeKey.SameDefinition(repByDisplayType[k].Type, dcType))
                    {
                        Union(repByDisplayType[k].DefIdx, d);
                        matched = true;
                        break;
                    }
                }

                if (!matched)
                {
                    repByDisplayType.Add((dcType, d));
                }
            }
        }

        // 若某 candidate 局部在已结构化/块图 lambda 内部被引用，保守不拆该局部。
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var lambda in SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Lambda>())
            {
                if (lambda.Graph is { } graph)
                {
                    foreach (var loc in graph.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                    {
                        if (candidates.Contains(loc.Id))
                        {
                            hasLiveInUse.Add(loc.Id);
                        }
                    }
                }
            }
        }

        // 为拆成 2 个及以上互异类型 web 的 candidate 局部（且无入口未定义读冲突）分配新局部 ID。
        var nextId = NextScalarLocalId(method);
        var webLocalId = new Dictionary<int, (int NewId, TypeConstraint Type)>();
        var splitLocals = new HashSet<int>();
        foreach (var (locId, localDefs) in defsByLocal)
        {
            if (hasLiveInUse.Contains(locId))
            {
                continue;
            }

            var groups = localDefs.GroupBy(Find).ToList();
            if (groups.Count < 2)
            {
                continue;
            }

            splitLocals.Add(locId);
            // 第一组保留原 ID，其余各组分配新 ID。
            for (var g = 0; g < groups.Count; g++)
            {
                var rep = groups[g].Key;
                var assignedId = g == 0 ? locId : nextId++;
                var assignedType = defs[groups[g].First()].Type;
                webLocalId[rep] = (assignedId, assignedType);
            }
        }

        if (splitLocals.Count == 0)
        {
            return method;
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                var nextStmt = stmt;

                // 先重写语句中读取的 candidate 局部。
                var isWholeDef = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local wholeTarget }
                    && defIndexAt.TryGetValue((block.Id, i), out var wholeDefIdx)
                    && splitLocals.Contains(wholeTarget.Id);

                SemanticExpression RewriteUse(SemanticExpression expr)
                {
                    if (expr is SemanticExpression.Local loc
                        && splitLocals.Contains(loc.Id)
                        && stmtUseReaching.TryGetValue((block.Id, i, loc.Id), out var defIdx)
                        && webLocalId.TryGetValue(Find(defIdx), out var mapped))
                    {
                        return mapped.NewId == loc.Id
                            ? loc
                            : loc with { Id = mapped.NewId, Type = mapped.Type };
                    }

                    return expr;
                }

                if (isWholeDef && stmt is SemanticStatement.Assign assignStmt)
                {
                    var mappedVal = SemanticExpressionMap.Map(assignStmt.Value, RewriteUse);
                    var defIdx = defIndexAt[(block.Id, i)];
                    var mapped = webLocalId[Find(defIdx)];
                    var targetLocal = (SemanticExpression.Local)assignStmt.Target;
                    var mappedTarget = mapped.NewId == targetLocal.Id
                        ? targetLocal
                        : targetLocal with { Id = mapped.NewId, Type = mapped.Type };
                    if (!ReferenceEquals(mappedVal, assignStmt.Value) || !ReferenceEquals(mappedTarget, targetLocal))
                    {
                        nextStmt = assignStmt with { Target = mappedTarget, Value = mappedVal };
                    }
                }
                else
                {
                    nextStmt = SemanticExpressionMap.Map(stmt, RewriteUse);
                }

                blockChanged |= !ReferenceEquals(nextStmt, stmt);
                builder.Add(nextStmt);
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.ToImmutable() };
            }
        }

        return rewrittenBlocks.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewrittenBlocks);
    }

    /// <summary>
    /// 对满足条件的显示类局部做标量替换。返回改写后的方法、这些显示类局部的捕获表（字段名 → 局部或转发值），
    /// 后续的 lambda 折叠把它当捕获表用。<paramref name="excluded"/> 里的显示类不碰。
    /// </summary>
    internal static ScalarizationResult Scalarize(
        SemanticMethod method,
        IClosureMethodResolver closures,
        IReadOnlySet<int> excluded)
    {
        var none = new ScalarizationResult(method, [], []);
        var assignments = SingleAssignments(method);
        var uses = ScanDisplayUses(method, excluded, assignments);
        if (uses.Count == 0)
        {
            return none;
        }

        var enclosing = method.Method.DeclaringType;
        foreach (var use in uses.Values.Where(item => item.RejectedBecause is null))
        {
            AnalyzeClosures(use, uses, closures, enclosing, assignments);
        }

        // 别名存储的接收方必须也是被接受的显示类，否则这个显示类被存进了一个我们不展开的对象里。
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var use in uses.Values.Where(item => item.RejectedBecause is null))
            {
                foreach (var (owner, field) in use.AliasStores)
                {
                    if (uses.TryGetValue(owner, out var ownerUse) && ownerUse.RejectedBecause is null)
                    {
                        continue;
                    }

                    use.RejectedBecause = $"被存进了没有展开的显示类字段 {field}";
                    changed = true;
                    break;
                }
            }
        }

        var accepted = uses.Values.Where(item => item.RejectedBecause is null && item.Allocations > 0).ToList();
        foreach (var rejected in uses.Values.Where(item => item.RejectedBecause is not null))
        {
            TraceClosure($"显示类 #{rejected.Id} {rejected.Type.Name} 不做标量替换：{rejected.RejectedBecause}");
        }

        if (accepted.Count == 0)
        {
            return none;
        }

        var nextId = NextScalarLocalId(method);
        var parameterNames = method.Parameters
            .Where(parameter => parameter.Index >= 0 && !string.IsNullOrEmpty(parameter.Name))
            .GroupBy(parameter => parameter.Name, StringComparer.Ordinal)
            .ToDictionary(group => group.Key, group => group.First(), StringComparer.Ordinal);
        var assignedParameters = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign assign
                && RootParameter(assign.Target) is { } mutatedParam)
            {
                assignedParameters.Add(mutatedParam);
            }

            foreach (var byRefArg in ByRefArguments(statement))
            {
                if (RootParameter(byRefArg) is { } byRefParam)
                {
                    assignedParameters.Add(byRefParam);
                }
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.AddressOf { Target: var addrTarget }
                    && RootParameter(addrTarget) is { } addrParam)
                {
                    assignedParameters.Add(addrParam);
                }
                else if (expr is SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedValue } recv }
                    && RootParameter(recv) is { } structParam)
                {
                    assignedParameters.Add(structParam);
                }
            }
        }

        // ECMA-334 §12.21.5.1 (CS1628)：ref / out / in 形参不能被 lambda / 局部函数直接捕获，必须保留局部快照。
        foreach (var parameter in method.Parameters)
        {
            if (parameter.Type is TypeConstraint.ManagedByRef)
            {
                assignedParameters.Add(parameter.Index);
            }
        }
        var definedLocals = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        // 除直接赋值外，由 sret 缓冲、out/ref 按址传递、AddressOf 或内存存储写入的局部同样在方法体内被定义/可变，
        // 不可在 TryForwardedValue 中误当成入口不变活入值直接跨闭包转发。
        definedLocals.UnionWith(SemanticDefinitions.ByRefArguments(method));
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store
                && store.Arguments[1] is SemanticExpression.Local storeTarget)
            {
                definedLocals.Add(storeTarget.Id);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Call { StructureReturn: SemanticExpression.Local sretLocal }:
                        definedLocals.Add(sretLocal.Id);
                        break;
                    case SemanticExpression.RuntimeIntrinsic { StructureReturn: SemanticExpression.Local intrinsicSret }:
                        definedLocals.Add(intrinsicSret.Id);
                        break;
                    case SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLocal }:
                        definedLocals.Add(addrLocal.Id);
                        break;
                }
            }
        }

        var captures = new Dictionary<int, Dictionary<string, SemanticExpression>>();
        var locals = new List<(DisplayUse Use, string Field, SemanticExpression.Local Local)>();
        foreach (var use in accepted)
        {
            var map = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
            foreach (var facts in use.Fields.Values)
            {
                SemanticExpression value;
                if (facts.HostWrites == 1
                    && !facts.Mutated
                    && facts.SoleValue is SemanticExpression.Local aliased
                    && uses.TryGetValue(aliased.Id, out var target)
                    && target.AliasStores.Contains((use.Id, facts.Name)))
                {
                    value = aliased;
                }
                else if (TryForwardedValue(facts, assignedParameters, definedLocals, out var forwarded)
                    && !HasReadBeforeSoleWrite(method, use, facts.Name, uses))
                {
                    value = forwarded;
                }
                else if (facts.HostWrites == 0 && !facts.Mutated
                    && parameterNames.TryGetValue(facts.Name, out var named)
                    && !assignedParameters.Contains(named.Index))
                {
                    // 捕获形参的显示类字段与形参同名；外层的那句 `d.x = x` 丢了也不会读到别的值。
                    value = named;
                }
                else
                {
                    var type = facts.Type ?? new TypeConstraint.Unknown(facts.Evidence ?? default);
                    var local = new SemanticExpression.Local(
                        nextId++,
                        CompilerGeneratedNames.UserCaptureName(facts.Name) ?? facts.Name,
                        type,
                        facts.Evidence ?? default);
                    locals.Add((use, facts.Name, local));
                    value = local;
                }

                map[facts.Name] = value;
                var normalized = CompilerGeneratedNames.Normalize(facts.Name);
                if (!string.Equals(normalized, facts.Name, StringComparison.Ordinal))
                {
                    map[normalized] = value;
                }
            }

            captures[use.Id] = map;
            if (s_traceClosure)
            {
                TraceClosure($"显示类 #{use.Id} {use.Type.Name} 标量替换（{method.Method.Name}）："
                    + string.Join("; ", use.Fields.Values.Select(facts => $"{facts.Name} => {SemanticDump.Expression(map[facts.Name])} [写{facts.HostWrites}{(facts.Mutated ? " 会变" : "")}]")));
            }
        }

        var rewritten = RewriteHost(method, accepted.ToDictionary(use => use.Id), captures, locals.Select(item => item.Local.Id).ToHashSet());
        rewritten = InitializeUnassignedCaptures(rewritten, accepted, captures, locals, uses);
        foreach (var (_, _, local) in locals)
        {
            rewritten.Locals.Declare(new SemanticLocalSymbol(
                local.Id,
                local.PreferredName,
                local.Type is TypeConstraint.Conflict ? new TypeConstraint.Unknown(local.Evidence) : local.Type,
                SemanticLocalRenumbering.Bucket(local.Id),
                IsRefLocal: false,
                IsCaptured: true));
        }

        return new ScalarizationResult(rewritten, captures, accepted.Select(use => use.Id).ToHashSet());
    }

    private static int NextScalarLocalId(SemanticMethod method)
    {
        var next = 0;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local { Id: < SemanticLocalRenumbering.NestedBase } local)
                {
                    next = Math.Max(next, local.Id + 1);
                }
            }
        }

        return next;
    }

    /// <summary>
    /// 字段只在外层写过一次、没人再改它、值又是不会变的东西（形参、常量、<c>default</c>、从未赋值的局部），
    /// 就直接转发那个值，不另开局部。单赋值的局部不在此列：它在循环里可能每轮换一次值，而显示类实例是每轮新建、
    /// 捕获的是那一刻的值，直接转发会改变语义；这种情形开一个局部拷贝，保持写入的时机。
    /// </summary>
    private static bool TryForwardedValue(
        DisplayFieldFacts facts,
        IReadOnlySet<int> assignedParameters,
        IReadOnlySet<int> definedLocals,
        out SemanticExpression value)
    {
        value = default!;
        if (facts.HostWrites != 1 || facts.Mutated || facts.SoleValue is not { } sole)
        {
            return false;
        }

        switch (sole)
        {
            case SemanticExpression.Parameter parameter when !assignedParameters.Contains(parameter.Index):
            case SemanticExpression.Constant:
            case SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.Length: 0 }:
                value = sole;
                return true;
            // 从未赋值的局部是进入方法时就有的值（被折叠成 this 的那个寄存器），和形参一样不会变。
            case SemanticExpression.Local local when !definedLocals.Contains(local.Id):
                value = sole;
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 检验外层唯一写入 <c>d.f = sole</c> 是否支配（在所有控制流与异常边路径上先于）所有读点与闭包创建/调用点：
    /// 若存在任何路径在写入前已创建读取该字段的 lambda 或直接读取 <c>d.f</c>（此时运行期观察到的是分配初值 <c>default(T)</c>），
    /// 则绝不可直接将 <c>sole</c> 常量转发到早读点，必须保留为标量化局部并在分配处补 <c>V = Default()</c>。
    /// </summary>
    private static bool HasReadBeforeSoleWrite(
        SemanticMethod method,
        DisplayUse use,
        string fieldName,
        IReadOnlyDictionary<int, DisplayUse> allUses)
    {
        var normalizedTarget = CompilerGeneratedNames.Normalize(fieldName);
        bool SameFieldName(string candidate) =>
            string.Equals(candidate, fieldName, StringComparison.Ordinal)
            || string.Equals(CompilerGeneratedNames.Normalize(candidate), normalizedTarget, StringComparison.Ordinal);

        var closureOwners = new HashSet<int> { use.Id };
        var ownerQueue = new Queue<int>();
        ownerQueue.Enqueue(use.Id);
        while (ownerQueue.TryDequeue(out var curId))
        {
            if (!allUses.TryGetValue(curId, out var curUse))
            {
                continue;
            }

            foreach (var (aliasOwnerId, _) in curUse.AliasStores)
            {
                if (closureOwners.Add(aliasOwnerId))
                {
                    ownerQueue.Enqueue(aliasOwnerId);
                }
            }
        }

        var closureReads = use.Fields.TryGetValue(fieldName, out var fFacts) && (fFacts.ClosureReads || fFacts.Mutated);

        bool ExpressionReadsField(SemanticExpression expr)
        {
            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                switch (node)
                {
                    case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner, Key.Name: var fn }
                        when owner.Id == use.Id && SameFieldName(fn):
                        return true;
                    case SemanticExpression.NewObject { Arguments: [SemanticExpression.Local delTarget, ..] }
                        when closureReads && closureOwners.Contains(delTarget.Id):
                        return true;
                    case SemanticExpression.Call { Receiver: SemanticExpression.Local callTarget }
                        when closureReads && closureOwners.Contains(callTarget.Id):
                        return true;
                    case SemanticExpression.Lambda lambda:
                        foreach (var bodyStmt in lambda.BodyStatements)
                        {
                            foreach (var bodyExpr in SemanticExpressionWalk.All(bodyStmt))
                            {
                                if (bodyExpr is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local lOwner, Key.Name: var lfn }
                                    && lOwner.Id == use.Id
                                    && SameFieldName(lfn))
                                {
                                    return true;
                                }
                            }
                        }

                        break;
                }
            }

            return false;
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var successors = SemanticFlow.SuccessorsMap(method);
        var order = SemanticFlow.ReversePostOrder(method);
        var entry = new Dictionary<int, bool>(order.Count);
        var exit = new Dictionary<int, bool>(order.Count);
        var work = new Queue<int>(order.Count);
        var queued = new HashSet<int>(order.Count);
        foreach (var id in order)
        {
            work.Enqueue(id);
            queued.Add(id);
        }

        while (work.TryDequeue(out var id))
        {
            queued.Remove(id);
            bool? merged = null;
            if (id == method.EntryBlockId)
            {
                merged = false;
            }
            else
            {
                foreach (var pred in predecessors[id])
                {
                    var viaException = !SemanticReachability.StatementSuccessors(blocks[pred]).Contains(id);
                    var source = viaException ? entry : exit;
                    if (!source.TryGetValue(pred, out var predWritten))
                    {
                        continue;
                    }

                    merged = merged is null ? predWritten : (merged.Value && predWritten);
                }
            }

            if (merged is null)
            {
                continue;
            }

            var entryChanged = !entry.TryGetValue(id, out var oldEntry) || oldEntry != merged.Value;
            entry[id] = merged.Value;
            var written = merged.Value;
            foreach (var stmt in blocks[id].Statements)
            {
                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local wOwner, Key.Name: var wn }
                    } && wOwner.Id == use.Id && SameFieldName(wn))
                {
                    written = true;
                }
            }

            var exitChanged = !exit.TryGetValue(id, out var oldExit) || oldExit != written;
            if (exitChanged)
            {
                exit[id] = written;
            }

            if (entryChanged || exitChanged)
            {
                foreach (var succ in successors[id])
                {
                    if (queued.Add(succ))
                    {
                        work.Enqueue(succ);
                    }
                }
            }
        }

        foreach (var id in order)
        {
            if (!entry.TryGetValue(id, out var written))
            {
                continue;
            }

            foreach (var stmt in blocks[id].Statements)
            {
                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local wOwner, Key.Name: var wn },
                        Value: var rhs
                    } && wOwner.Id == use.Id && SameFieldName(wn))
                {
                    if (!written && ExpressionReadsField(rhs))
                    {
                        return true;
                    }

                    written = true;
                    continue;
                }

                if (!written && SemanticExpressionWalk.Roots(stmt).Any(ExpressionReadsField))
                {
                    return true;
                }
            }
        }

        return false;
    }

    // ---- 扫描：显示类局部的每次出现落在哪 ----------------------------------------------------------

    /// <summary>
    /// 显示类的构造是编译器生成的空构造，clang 内联之后只剩它体里那次 <c>object..ctor()</c>（或按相同代码折叠到别的类型上的空构造）：
    /// 分配折叠按声明类型对不上，留在分配之后。它什么也不做，不算这个实例的用处。
    /// </summary>
    private static SemanticMethod DropBaseConstructorCalls(SemanticMethod method)
    {
        var allocated = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local && assign.Value is SemanticExpression.NewObject created && IsDisplayClassAllocation(created))
            .Select(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToHashSet();
        if (allocated.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements.Where(statement => statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call { Method.Name: ".ctor", Receiver: SemanticExpression.Local receiver, Arguments.Length: 0 }
            } || !allocated.Contains(((SemanticExpression.Call)((SemanticStatement.Expression)statement).Value).Receiver is SemanticExpression.Local local ? local.Id : -1)).ToImmutableArray();
            if (kept.Length != block.Statements.Length)
            {
                rewritten[block.Id] = block with { Statements = kept };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static Dictionary<int, DisplayUse> ScanDisplayUses(
        SemanticMethod method,
        IReadOnlySet<int> excluded,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var uses = new Dictionary<int, DisplayUse>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.NewObject allocation
                }
                && IsDisplayClassAllocation(allocation)
                && !IsLambdaContainerAllocation(allocation))
            {
                if (!uses.TryGetValue(target.Id, out var use))
                {
                    use = new DisplayUse(target.Id, allocation.ObjectType);
                    uses[target.Id] = use;
                }
                else if (!TypeKey.SameDefinition(use.Type, allocation.ObjectType))
                {
                    use.RejectedBecause = "同一局部分配了不同的显示类";
                }

                use.Allocations++;
                if (excluded.Contains(target.Id))
                {
                    use.RejectedBecause ??= "已排除";
                }
            }
        }

        if (uses.Count == 0)
        {
            return uses;
        }

        var plumbing = BarrierPlumbing(method);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (plumbing.ContainsKey(statement))
            {
                continue;
            }

            ScanStatement(statement, uses, assignments);
        }

        return uses;
    }

    /// <summary>
    /// GC 写屏障的簿记：预索引写回 <c>t = arm64.store_writeback(obj, off)</c> 或折回后的字段偏移计算 <c>t = obj + off</c> / <c>ptr.add(obj, off)</c>
    /// 只为给后面的 <c>il2cpp.write_barrier(t, value)</c> 提供字段地址。<c>t</c> 只被写屏障读时，这些语句整组是运行期簿记，
    /// 源码里没有（字段写本身已经在别处）。显示类的字段写常带着这一对，不能因此认为显示类逃逸了。
    /// </summary>
    private static Dictionary<SemanticStatement, int> BarrierPlumbing(SemanticMethod method)
    {
        var plumbing = new Dictionary<SemanticStatement, int>(ReferenceEqualityComparer.Instance);
        var writebacks = new Dictionary<int, (SemanticStatement Statement, int Owner)>();
        var assignCounts = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assignedTarget })
            {
                assignCounts[assignedTarget.Id] = assignCounts.GetValueOrDefault(assignedTarget.Id) + 1;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var rhs
                }
                && TryExtractBarrierBaseOwner(rhs, out var ownerId)
                && target.Id != ownerId)
            {
                writebacks[target.Id] = (statement, ownerId);
            }
            else if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "il2cpp.write_barrier",
                        Arguments: [var directAddr, ..]
                    }
                }
                && TryExtractBarrierBaseOwner(directAddr, out var directOwner)
                && directAddr is not SemanticExpression.Local)
            {
                plumbing[statement] = directOwner;
            }
        }

        foreach (var id in writebacks.Keys.ToList())
        {
            if (assignCounts.GetValueOrDefault(id) != 1)
            {
                writebacks.Remove(id);
            }
        }

        if (writebacks.Count == 0)
        {
            return plumbing;
        }

        var writebackStmts = writebacks.Values.Select(v => v.Statement).ToHashSet(ReferenceEqualityComparer.Instance);
        var otherReaders = new HashSet<int>();
        var barriers = new List<(SemanticStatement Statement, int Local)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (writebackStmts.Contains(statement))
            {
                continue;
            }

            var isBarrier = statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier", Arguments: [SemanticExpression.Local address, ..] }
            } && writebacks.ContainsKey(address.Id);
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                foreach (var expression in SemanticExpressionWalk.All(root))
                {
                    if (expression is SemanticExpression.Local local && writebacks.ContainsKey(local.Id))
                    {
                        if (isBarrier && ((SemanticStatement.Expression)statement).Value is SemanticExpression.RuntimeIntrinsic { Arguments: [SemanticExpression.Local first, ..] } && first.Id == local.Id)
                        {
                            barriers.Add((statement, local.Id));
                        }
                        else
                        {
                            otherReaders.Add(local.Id);
                        }
                    }
                }
            }
        }

        foreach (var (id, (statement, owner)) in writebacks)
        {
            if (otherReaders.Contains(id) || !barriers.Any(b => b.Local == id))
            {
                continue;
            }

            plumbing[statement] = owner;
            foreach (var (barrier, local) in barriers)
            {
                if (local == id)
                {
                    plumbing[barrier] = owner;
                }
            }
        }

        return plumbing;

        static bool TryExtractBarrierBaseOwner(SemanticExpression expr, out int ownerLocalId)
        {
            ownerLocalId = -1;
            var peeled = expr is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var inner } ? inner : expr;
            switch (peeled)
            {
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.store_writeback" or "ptr.add" or "arm64.add",
                    Arguments: [SemanticExpression.Local loc1, SemanticExpression.Constant, ..]
                }:
                    ownerLocalId = loc1.Id;
                    return true;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments: [SemanticExpression.Constant, SemanticExpression.Local loc2, ..]
                }:
                    ownerLocalId = loc2.Id;
                    return true;
                case SemanticExpression.Binary
                {
                    Operator: "+" or "add",
                    Left: SemanticExpression.Local bLoc1,
                    Right: SemanticExpression.Constant
                }:
                    ownerLocalId = bLoc1.Id;
                    return true;
                case SemanticExpression.Binary
                {
                    Operator: "+" or "add",
                    Left: SemanticExpression.Constant,
                    Right: SemanticExpression.Local bLoc2
                }:
                    ownerLocalId = bLoc2.Id;
                    return true;
                case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local fLoc }:
                    ownerLocalId = fLoc.Id;
                    return true;
                default:
                    return false;
            }
        }
    }

    private static bool IsLambdaContainerAllocation(SemanticExpression.NewObject allocation) =>
        LambdaContainerNames.IsContainerType(allocation.ObjectType.Name);

    private static void Reject(DisplayUse use, string reason) => use.RejectedBecause ??= reason;

    private static void NoteLambdaFieldAccesses(SemanticStatement statement, Dictionary<int, DisplayUse> uses)
    {
        foreach (var handedOut in ByRefArguments(statement))
        {
            if (RootDisplayField(handedOut, uses) is var (writtenUse, writtenName))
            {
                writtenUse.Field(writtenName).Mutated = true;
            }
        }

        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            if (expr is SemanticExpression.AddressOf { Target: var addrTarget }
                && RootDisplayField(addrTarget, uses) is var (addrUse, addrName))
            {
                addrUse.Field(addrName).Mutated = true;
            }
            else if (expr is SemanticExpression.Unary { Operator: "&" or "addr" or "ref" or "out", Operand: var unaryTarget }
                && RootDisplayField(unaryTarget, uses) is var (unaryUse, unaryName))
            {
                unaryUse.Field(unaryName).Mutated = true;
            }
            else if (expr is SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedValue } recv } call
                && !InlinedAccessorPurity.IsPureLoad(call)
                && RootDisplayField(recv, uses) is var (recvUse, recvName))
            {
                recvUse.Field(recvName).Mutated = true;
            }
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } written,
                Value: var value
            }
            && uses.TryGetValue(owner.Id, out var use))
        {
            var facts = use.Field(written.Key.Name);
            facts.Mutated = true;
            NoteType(facts, written);
            NoteLambdaFieldReads(value, uses);
            return;
        }

        if (statement is SemanticStatement.Assign { Target: var targetExpr, Value: var rhsVal })
        {
            var cur = targetExpr;
            while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } r } subField)
            {
                if (r is SemanticExpression.Local subOwner && uses.TryGetValue(subOwner.Id, out var subUse))
                {
                    var subFacts = subUse.Field(subField.Key.Name);
                    NoteType(subFacts, subField);
                    if (IsReferenceTyped(subField))
                    {
                        subFacts.ClosureReads = true;
                    }
                    else
                    {
                        subFacts.Mutated = true;
                    }

                    NoteLambdaFieldReads(rhsVal, uses);
                    return;
                }

                cur = r;
            }
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            NoteLambdaFieldReads(root, uses);
        }
    }

    private static void NoteLambdaFieldReads(SemanticExpression expression, Dictionary<int, DisplayUse> uses)
    {
        switch (expression)
        {
            case SemanticExpression.Local local when uses.TryGetValue(local.Id, out var escapedInLambda):
                Reject(escapedInLambda, "显示类实例在已内联 lambda 体里被当成值使用");
                return;
            case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field
                when uses.TryGetValue(owner.Id, out var use):
            {
                // 建条目并记下闭包读取与字段类型：只在已折好的 lambda 里出现的字段同样要有类型化捕获局部。
                var facts = use.Field(field.Key.Name);
                facts.ClosureReads = true;
                NoteType(facts, field);
                return;
            }
            case SemanticExpression.Lambda nested:
                foreach (var statement in nested.BodyStatements)
                {
                    NoteLambdaFieldAccesses(statement, uses);
                }

                return;
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            NoteLambdaFieldReads(child, uses);
        }
    }

    /// <summary>这条语句（含 lambda 体）里按引用交给调用的实参（形参是 <c>ref</c> / <c>out</c>）：被调方可以经它改写。</summary>
    internal static IEnumerable<SemanticExpression> ByRefArguments(SemanticStatement statement) =>
        SemanticExpressionWalk.All(statement)
            .OfType<SemanticExpression.Call>()
            .Where(call => !call.ParameterTypes.IsDefaultOrEmpty)
            .SelectMany(call => call.Arguments.Zip(call.ParameterTypes).Where(pair => pair.Second is TypeConstraint.ManagedByRef).Select(pair => pair.First));

    private static void ScanStatement(
        SemanticStatement statement,
        Dictionary<int, DisplayUse> uses,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        foreach (var handedOut in ByRefArguments(statement))
        {
            if (RootDisplayField(handedOut, uses) is var (writtenUse, writtenName))
            {
                writtenUse.Field(writtenName).Mutated = true;
            }
        }

        // 取址（&d.field / Unary &）或值类型成员上的实例调用（d.structField.Mutate()）同样可能原地改写该捕获字段。
        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            if (expr is SemanticExpression.AddressOf { Target: var addrTarget }
                && RootDisplayField(addrTarget, uses) is var (addrUse, addrName))
            {
                addrUse.Field(addrName).Mutated = true;
            }
            else if (expr is SemanticExpression.Unary { Operator: "&" or "addr" or "ref" or "out", Operand: var unaryTarget }
                && RootDisplayField(unaryTarget, uses) is var (unaryUse, unaryName))
            {
                unaryUse.Field(unaryName).Mutated = true;
            }
            else if (expr is SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedValue } recv } call
                && !InlinedAccessorPurity.IsPureLoad(call)
                && RootDisplayField(recv, uses) is var (recvUse, recvName))
            {
                recvUse.Field(recvName).Mutated = true;
            }
        }

        switch (statement)
        {
            case SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: SemanticExpression.NewObject allocation
            } when uses.ContainsKey(target.Id) && IsDisplayClassAllocation(allocation):
                // 分配本身。分配实参是 ABI 残留（object_new 只有一个参数），照常扫，里面若有显示类局部就算逃逸。
                foreach (var argument in allocation.Arguments)
                {
                    ScanExpression(argument, uses, assignments, scanning: statement);
                }

                return;
            case SemanticStatement.Assign { Target: SemanticExpression.Local target } when uses.TryGetValue(target.Id, out var use):
                Reject(use, "局部还被赋了分配以外的值");
                ScanExpression(((SemanticStatement.Assign)statement).Value, uses, assignments, scanning: statement);
                return;
            case SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field,
                Value: var value
            } when uses.TryGetValue(owner.Id, out var ownerUse):
            {
                var facts = ownerUse.Field(field.Key.Name);
                facts.HostWrites++;
                facts.SoleValue = value;
                NoteType(facts, field);
                if (value is SemanticExpression.Local stored && uses.TryGetValue(stored.Id, out var storedUse))
                {
                    storedUse.AliasStores.Add((owner.Id, field.Key.Name));
                    return;
                }

                ScanExpression(value, uses, assignments, scanning: statement);
                return;
            }

            case SemanticStatement.Assign assign:
                ScanTarget(assign.Target, uses, assignments, statement);
                ScanExpression(assign.Value, uses, assignments, assign.Target, statement);
                return;
            default:
                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    ScanExpression(root, uses, assignments, new SemanticExpression.Unknown(SemanticDump.Statement(statement), null, root.Type, root.Evidence), statement);
                }

                return;
        }
    }

    private static int? RootParameter(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
        {
            current = receiver;
        }

        return current is SemanticExpression.Parameter param ? param.Index : null;
    }

    private static (DisplayUse Use, string Name)? RootDisplayField(
        SemanticExpression expression,
        Dictionary<int, DisplayUse> uses)
    {
        var current = expression;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
        {
            if (receiver is SemanticExpression.Local owner && uses.TryGetValue(owner.Id, out var use))
            {
                return (use, field.Key.Name);
            }

            current = receiver;
        }

        return null;
    }

    private static void NoteType(DisplayFieldFacts facts, SemanticExpression.Field field)
    {
        if (facts.Type is null or TypeConstraint.Unknown && field.Type is not TypeConstraint.Unknown)
        {
            facts.Type = field.Type;
            facts.Evidence = field.Evidence;
        }
    }

    /// <summary>赋值目标：根在显示类字段上的子字段写（<c>d.ray.m_Direction.y = v</c>）让该字段变成「会变」。</summary>
    private static void ScanTarget(
        SemanticExpression target,
        Dictionary<int, DisplayUse> uses,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        SemanticStatement scanning)
    {
        var current = target;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
        {
            if (receiver is SemanticExpression.Local local && uses.TryGetValue(local.Id, out var use))
            {
                var facts = use.Field(field.Key.Name);
                NoteType(facts, field);
                // 写进引用类型字段所指对象的成员，字段本身（那个引用）没变；值类型字段才是被改写。
                if (IsReferenceTyped(field))
                {
                    facts.HostReads = true;
                }
                else
                {
                    facts.Mutated = true;
                }

                return;
            }

            current = receiver;
        }

        ScanExpression(target, uses, assignments, scanning: scanning);
    }

    private static void ScanExpression(
        SemanticExpression expression,
        Dictionary<int, DisplayUse> uses,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        SemanticExpression? parent = null,
        SemanticStatement? scanning = null)
    {
        switch (expression)
        {
            case SemanticExpression.Local local when uses.TryGetValue(local.Id, out var use):
                Reject(use, "显示类实例被当成值使用（传参、比较、返回或存进别处）：" + (scanning is null ? "" : SemanticDump.Statement(scanning)));
                return;
            case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field
                when uses.TryGetValue(owner.Id, out var ownerUse):
            {
                var facts = ownerUse.Field(field.Key.Name);
                facts.HostReads = true;
                NoteType(facts, field);
                return;
            }

            case SemanticExpression.NewObject { Arguments.Length: >= 2 } creation
                when creation.Arguments[0] is SemanticExpression.Local target
                    && uses.TryGetValue(target.Id, out var targetUse)
                    && TryUsageName(creation.Arguments[1], assignments, out var usage)
                    && TryParseMethodUsageType(usage) is { } usageType
                    && TypeKey.SameDefinition(usageType, targetUse.Type):
                targetUse.DelegateSites.Add(creation);
                for (var index = 1; index < creation.Arguments.Length; index++)
                {
                    ScanExpression(creation.Arguments[index], uses, assignments, scanning: scanning);
                }

                return;
            case SemanticExpression.Call { Receiver: SemanticExpression.Local receiver, Method: { } key } call
                when uses.TryGetValue(receiver.Id, out var receiverUse)
                    && TypeKey.SameDefinition(key.DeclaringType, receiverUse.Type):
                receiverUse.MethodCalls.Add(call);
                foreach (var argument in call.Arguments)
                {
                    ScanExpression(argument, uses, assignments, scanning: scanning);
                }

                return;
            case SemanticExpression.Lambda lambda:
                // 已经折好的 lambda 体经字段读写这个显示类（内层显示类先展开、它指向外层的 CS$<>8__locals 链并回外层局部之后，
                // colordots GameUI.OnNextClickRoutine 的 `d0.reachedIndex++; d0.reached = true`）：与闭包方法体里的 this.f 同账，
                // 标量替换时一并换成同一个局部（C# 的 lambda 按引用共享捕获变量）。别的出现（当成值传出去）不展开。
                foreach (var statement in lambda.BodyStatements)
                {
                    NoteLambdaFieldAccesses(statement, uses);
                }

                return;
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            ScanExpression(child, uses, assignments, expression, scanning);
        }
    }

    // ---- 闭包体：this 只许当字段接收者 --------------------------------------------------------------

    private static void AnalyzeClosures(
        DisplayUse use,
        Dictionary<int, DisplayUse> uses,
        IClosureMethodResolver closures,
        TypeKey enclosing,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var usages = new List<string>();
        foreach (var site in use.DelegateSites)
        {
            if (!TryUsageName(site.Arguments[1], assignments, out var usage))
            {
                Reject(use, "委托构造没有方法 usage");
                return;
            }

            usages.Add(usage);
        }

        foreach (var call in use.MethodCalls)
        {
            usages.Add(MethodUsage(call.Method!.Value));
        }

        var aliasFieldsByOwner = uses.Values
            .SelectMany(other => other.AliasStores.Select(store => (store.Owner, store.Field, Target: other)))
            .GroupBy(item => item.Owner)
            .ToDictionary(
                ownerGroup => ownerGroup.Key,
                ownerGroup => ownerGroup
                    .GroupBy(pair => pair.Field, StringComparer.Ordinal)
                    .Where(fieldGroup => fieldGroup.Select(pair => pair.Target.Id).Distinct().Count() == 1)
                    .ToDictionary(fieldGroup => fieldGroup.Key, fieldGroup => fieldGroup.First().Target, StringComparer.Ordinal));
        foreach (var usage in usages.Distinct(StringComparer.Ordinal))
        {
            if (closures.ResolveClosure(usage, enclosing) is not { } closure)
            {
                Reject(use, $"闭包体解析不出来：{usage}");
                return;
            }

            if (!VisitClosureStatements(use, closure.Blocks.SelectMany(block => block.Statements), aliasFieldsByOwner, out var reason))
            {
                Reject(use, $"闭包体 {closure.Method.Name} 不满足：{reason}");
                return;
            }
        }
    }

    /// <summary>
    /// 闭包体里的显示类 <c>this</c>（含已折进体里的嵌套 lambda 的体）只许当字段接收者；
    /// 顺便记下闭包体读 / 写了哪些字段（含 2+ 层嵌套 <c>CS$&lt;&gt;8__locals</c>、取址 <c>AddressOf</c> 与结构体接收者变异调用）。
    /// </summary>
    private static bool VisitClosureStatements(
        DisplayUse use,
        IEnumerable<SemanticStatement> statements,
        IReadOnlyDictionary<int, Dictionary<string, DisplayUse>> aliasFieldsByOwner,
        out string reason)
    {
        reason = "";
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign { Target: var target })
            {
                MarkClosureWrite(use, target, aliasFieldsByOwner);
            }

            foreach (var handedOut in ByRefArguments(statement))
            {
                MarkClosureWrite(use, handedOut, aliasFieldsByOwner);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.AddressOf { Target: var addrTarget })
                {
                    MarkClosureWrite(use, addrTarget, aliasFieldsByOwner);
                }
                else if (expr is SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedValue } structRecv })
                {
                    MarkClosureWrite(use, structRecv, aliasFieldsByOwner);
                }
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                if (!VisitClosureExpression(use, root, aliasFieldsByOwner, out reason))
                {
                    reason += s_traceClosure ? "，于 " + SemanticDump.Statement(statement) : "";
                    return false;
                }
            }
        }

        return true;
    }

    private static void MarkClosureWrite(
        DisplayUse use,
        SemanticExpression target,
        IReadOnlyDictionary<int, Dictionary<string, DisplayUse>> aliasFieldsByOwner)
    {
        var current = target;
        var owner = use;
        var chain = new List<SemanticExpression.Field>();
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
        {
            chain.Add(field);
            current = receiver;
        }

        if (current is not SemanticExpression.Parameter { Index: -1 } || chain.Count == 0)
        {
            return;
        }

        // 用 while 逐层剥离任意深度的 CS$<>8__locals 别名链（2 层、3 层及更深嵌套显示类），
        // 同时递减剩余链深度 top，确保 `this.CS$<>8__locals1.refObj = newObj`（剥离后 top == 0）准确置 Mutated = true！
        var top = chain.Count - 1;
        while (top >= 1
            && aliasFieldsByOwner.TryGetValue(owner.Id, out var ownerAliases)
            && ownerAliases.TryGetValue(chain[top].Key.Name, out var aliased))
        {
            owner.Field(chain[top].Key.Name).ClosureReads = true;
            owner = aliased;
            top--;
        }

        var first = chain[top];
        var facts = owner.Field(first.Key.Name);
        NoteType(facts, first);
        // 剥离完所有显示类别名后，若还有更内层成员（top >= 1）且 first 是引用类型字段，则写的是所指对象的成员而非字段本身。
        if (top >= 1 && IsReferenceTyped(first))
        {
            facts.ClosureReads = true;
        }
        else
        {
            facts.Mutated = true;
        }
    }

    private static bool IsReferenceTyped(SemanticExpression.Field field) =>
        field.Type is TypeConstraint.ManagedReference;

    private static bool VisitClosureExpression(
        DisplayUse use,
        SemanticExpression expression,
        IReadOnlyDictionary<int, Dictionary<string, DisplayUse>> aliasFieldsByOwner,
        out string reason)
    {
        reason = "";
        switch (expression)
        {
            case SemanticExpression.Parameter { Index: -1 }:
                reason = "this 被当成值使用";
                return false;
            case SemanticExpression.Field { IsStatic: false } field
                when TryVisitDisplayFieldChain(use, field, aliasFieldsByOwner):
                return true;
            case SemanticExpression.Call { Receiver: SemanticExpression.Parameter { Index: -1 } } call:
                // 对自己方法的调用（递归的局部函数）：仅当声明类型与当前显示类匹配时，this 作接收者可以；参数照常查。
                if (call.Method is { } called && !TypeKey.SameDefinition(called.DeclaringType, use.Type))
                {
                    reason = $"对不同类型 {called.DeclaringType} 的 this 调用";
                    return false;
                }

                foreach (var argument in call.Arguments)
                {
                    if (!VisitClosureExpression(use, argument, aliasFieldsByOwner, out reason))
                    {
                        return false;
                    }
                }

                return true;
            case SemanticExpression.Lambda lambda:
                return VisitClosureStatements(use, lambda.BodyStatements, aliasFieldsByOwner, out reason);
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            if (!VisitClosureExpression(use, child, aliasFieldsByOwner, out reason))
            {
                return false;
            }
        }

        return true;

        static bool TryVisitDisplayFieldChain(
            DisplayUse startOwner,
            SemanticExpression.Field outermost,
            IReadOnlyDictionary<int, Dictionary<string, DisplayUse>> aliasMap)
        {
            var chain = new List<SemanticExpression.Field>();
            SemanticExpression current = outermost;
            while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } f)
            {
                chain.Add(f);
                current = receiver;
            }

            if (current is not SemanticExpression.Parameter { Index: -1 } || chain.Count == 0)
            {
                return false;
            }

            var owner = startOwner;
            var top = chain.Count - 1;
            while (top >= 1
                && aliasMap.TryGetValue(owner.Id, out var ownerAliases)
                && ownerAliases.TryGetValue(chain[top].Key.Name, out var aliased))
            {
                owner.Field(chain[top].Key.Name).ClosureReads = true;
                owner = aliased;
                top--;
            }

            var leafField = chain[top];
            var facts = owner.Field(leafField.Key.Name);
            facts.ClosureReads = true;
            NoteType(facts, leafField);
            return true;
        }
    }

    // ---- 改写外层方法 --------------------------------------------------------------------------------

    private static SemanticMethod RewriteHost(
        SemanticMethod method,
        IReadOnlyDictionary<int, DisplayUse> accepted,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IReadOnlySet<int> freshLocals)
    {
        SemanticExpression ReplaceReads(SemanticExpression expression) =>
            expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field
            && accepted.ContainsKey(owner.Id)
            && captures[owner.Id].TryGetValue(field.Key.Name, out var value)
                ? value
                : expression;

        var plumbing = BarrierPlumbing(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (plumbing.TryGetValue(statement, out var barrierOwner) && accepted.ContainsKey(barrierOwner))
                {
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field,
                        Value: var written
                    }
                    && accepted.ContainsKey(owner.Id))
                {
                    changed = true;
                    // 新开的局部：这句写入变成对它的赋值。别名存储 / 转发的字段：信息已经在捕获表里，语句删掉。
                    if (captures.TryGetValue(owner.Id, out var ownerCaptures)
                        && (ownerCaptures.TryGetValue(field.Key.Name, out var captured)
                            || ownerCaptures.TryGetValue(CompilerGeneratedNames.Normalize(field.Key.Name), out captured))
                        && captured is SemanticExpression.Local target
                        && freshLocals.Contains(target.Id))
                    {
                        statements.Add(new SemanticStatement.Assign(
                            target,
                            SemanticExpressionMap.Map(written, ReplaceReads),
                            statement.Evidence));
                    }

                    continue;
                }

                var next = SemanticExpressionMap.Map(statement, ReplaceReads);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 显示类分配时字段都是零值。被读（外层或 lambda）之前不是每条路径都写过的捕获变量，
    /// 在分配处补一句 <c>V = default</c>，保持「新建实例字段为零」的语义，也免得 C# 报使用未赋值的局部。
    /// </summary>
    private static SemanticMethod InitializeUnassignedCaptures(
        SemanticMethod method,
        IReadOnlyList<DisplayUse> accepted,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IReadOnlyList<(DisplayUse Use, string Field, SemanticExpression.Local Local)> locals,
        IReadOnlyDictionary<int, DisplayUse> uses)
    {
        if (locals.Count == 0)
        {
            return method;
        }

        var tracked = locals.Select(item => item.Local.Id).ToHashSet();
        var byUse = locals.GroupBy(item => item.Use.Id).ToDictionary(group => group.Key, group => group.ToList());
        // 委托构造点等于读它的闭包体用到的所有捕获变量。
        IReadOnlyList<int> SiteReads(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.NewObject { Arguments.Length: >= 1 } creation
                || creation.Arguments[0] is not SemanticExpression.Local target
                || !byUse.TryGetValue(target.Id, out var owned))
            {
                return [];
            }

            return [.. owned.Where(item => uses[target.Id].Fields[item.Field].ClosureReads
                || uses[target.Id].Fields[item.Field].Mutated).Select(item => item.Local.Id)];
        }

        // 局部函数 / b__ 的直接调用同理。
        IReadOnlyList<int> CallReads(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.Call { Receiver: SemanticExpression.Local target }
                || !byUse.TryGetValue(target.Id, out var owned))
            {
                return [];
            }

            return [.. owned.Where(item => uses[target.Id].Fields[item.Field].ClosureReads
                || uses[target.Id].Fields[item.Field].Mutated).Select(item => item.Local.Id)];
        }

        // 已内联进外层的 Lambda 体（Body / Graph）里对捕获局部的读取与写入同理视作该站点的使用。
        IReadOnlyList<int> LambdaReads(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.Lambda lambda)
            {
                return [];
            }

            var readIds = new List<int>();
            foreach (var innerStmt in lambda.BodyStatements)
            {
                foreach (var innerExpr in SemanticExpressionWalk.All(innerStmt))
                {
                    if (innerExpr is SemanticExpression.Local loc && tracked.Contains(loc.Id))
                    {
                        readIds.Add(loc.Id);
                    }
                }
            }

            return readIds;
        }

        var unassigned = DefiniteAssignment.UnassignedReads(
            method,
            tracked,
            expression => [.. SiteReads(expression), .. CallReads(expression), .. LambdaReads(expression)]);

        // 若显示类分配在循环外、而其闭包站点（委托创建 / 直接调用）位于不包含该分配块的循环内
        // （如 `int x; for (int i = 0; i < 3; i++) { x = i; list.Add(() => x); }`），
        // 必须在分配处插入 `V = Uninitialized()` 作用域锚点，防止后续 LocalScopeNormalizer 将外层共享捕获下沉进循环体
        // 变成 C# 5+ 每轮独立捕获语义（0, 1, 2 代替 2, 2, 2）！
        var loopOuterAnchors = FindLoopOuterCapturedLocals(method, byUse, uses);

        if (unassigned.Count == 0 && loopOuterAnchors.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                statements.Add(statement);
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.NewObject allocation
                    }
                    || !byUse.TryGetValue(target.Id, out var owned)
                    || !IsDisplayClassAllocation(allocation))
                {
                    continue;
                }

                foreach (var item in owned)
                {
                    if (unassigned.Contains(item.Local.Id))
                    {
                        statements.Add(new SemanticStatement.Assign(
                            item.Local,
                            new SemanticExpression.RuntimeIntrinsic("Default", [], item.Local.Type, statement.Evidence),
                            statement.Evidence));
                        changed = true;
                    }
                    else if (loopOuterAnchors.Contains(item.Local.Id))
                    {
                        statements.Add(new SemanticStatement.Assign(
                            item.Local,
                            new SemanticExpression.RuntimeIntrinsic("Uninitialized", [], item.Local.Type, statement.Evidence),
                            statement.Evidence));
                        changed = true;
                    }
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 找出分配点在循环外、但捕获该局部的闭包站点位于不包含分配点的循环中的标量化局部 ID。
    /// </summary>
    private static HashSet<int> FindLoopOuterCapturedLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, List<(DisplayUse Use, string Field, SemanticExpression.Local Local)>> byUse,
        IReadOnlyDictionary<int, DisplayUse> uses)
    {
        var result = new HashSet<int>();
        if (byUse.Count == 0)
        {
            return result;
        }

        var allocBlocks = new Dictionary<int, HashSet<int>>();
        var siteBlocks = new Dictionary<int, HashSet<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: SemanticExpression.NewObject alloc }
                    && byUse.ContainsKey(t.Id)
                    && IsDisplayClassAllocation(alloc))
                {
                    (allocBlocks.TryGetValue(t.Id, out var aSet) ? aSet : allocBlocks[t.Id] = []).Add(block.Id);
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.NewObject { Arguments.Length: >= 1 } creation
                        && creation.Arguments[0] is SemanticExpression.Local delTarget
                        && byUse.ContainsKey(delTarget.Id))
                    {
                        (siteBlocks.TryGetValue(delTarget.Id, out var sSet) ? sSet : siteBlocks[delTarget.Id] = []).Add(block.Id);
                    }
                    else if (expr is SemanticExpression.Call { Receiver: SemanticExpression.Local callTarget }
                        && byUse.ContainsKey(callTarget.Id))
                    {
                        (siteBlocks.TryGetValue(callTarget.Id, out var sSet) ? sSet : siteBlocks[callTarget.Id] = []).Add(block.Id);
                    }
                    else if (expr is SemanticExpression.Lambda inlinedLambda)
                    {
                        foreach (var innerStmt in inlinedLambda.BodyStatements)
                        {
                            foreach (var innerExpr in SemanticExpressionWalk.All(innerStmt))
                            {
                                if (innerExpr is SemanticExpression.Local innerLoc)
                                {
                                    foreach (var (uId, uOwned) in byUse)
                                    {
                                        if (uOwned.Any(o => o.Local.Id == innerLoc.Id))
                                        {
                                            (siteBlocks.TryGetValue(uId, out var sSet) ? sSet : siteBlocks[uId] = []).Add(block.Id);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        foreach (var (useId, owned) in byUse)
        {
            if (!allocBlocks.TryGetValue(useId, out var allocs)
                || !siteBlocks.TryGetValue(useId, out var sites))
            {
                continue;
            }

            var hasLoopNestedSite = false;
            foreach (var siteBlock in sites)
            {
                if (allocs.Contains(siteBlock))
                {
                    continue;
                }

                // 检查 siteBlock 能否不经 allocs 里的任何块沿 >= 1 条边回到自身（说明 siteBlock 在外层分配点之外的某个循环里）。
                if (CanReachSelfAvoiding(siteBlock, allocs, blocks))
                {
                    hasLoopNestedSite = true;
                    break;
                }
            }

            if (!hasLoopNestedSite)
            {
                continue;
            }

            foreach (var item in owned)
            {
                var facts = uses[useId].Fields[item.Field];
                if (facts.ClosureReads || facts.Mutated)
                {
                    result.Add(item.Local.Id);
                }
            }
        }

        return result;

        static bool CanReachSelfAvoiding(int start, HashSet<int> avoid, IReadOnlyDictionary<int, SemanticBlock> blockMap)
        {
            if (!blockMap.TryGetValue(start, out var startBlock))
            {
                return false;
            }

            var seen = new HashSet<int>();
            var pending = new Stack<int>();
            foreach (var succ in SemanticReachability.Successors(startBlock))
            {
                if (!avoid.Contains(succ))
                {
                    pending.Push(succ);
                }
            }

            while (pending.TryPop(out var id))
            {
                if (id == start)
                {
                    return true;
                }

                if (!seen.Add(id) || !blockMap.TryGetValue(id, out var blk))
                {
                    continue;
                }

                foreach (var succ in SemanticReachability.Successors(blk))
                {
                    if (!avoid.Contains(succ))
                    {
                        pending.Push(succ);
                    }
                }
            }

            return false;
        }
    }
}
