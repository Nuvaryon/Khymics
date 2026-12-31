using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using System.Collections.Immutable;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class FrameAndByteIntervalLattice
{
    public static SemanticMethod LandOriginMaterializations(
        SemanticMethod method,
        IInstanceFieldLookup? lookup) =>
        OriginStaticMaterializer.Apply(method, lookup);

    public static (SemanticMethod Method, int Landed) LandRegisterPieces(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IConstantMemoryReader? constants = null) =>
        OriginRegisterPieceLander.Apply(method, lookup, constants);

    public static (SemanticMethod Method, int Promoted) PromoteOriginResultBuffers(
        SemanticMethod method,
        IInstanceFieldLookup? lookup) =>
        OriginResultBufferPromoter.Apply(method, lookup);

    /// <summary>
    /// 由来源引擎驱动的落地（docs/ORIGIN_ENGINE.md ③ 的起步）：降层刚出来、语句与指令还一一对应时，把引擎说得清地址的内存写按**字节区间**落到存储上。
    /// 目前接管的是静态存储块上的清零：<c>klass-&gt;static_fields + 位移</c> 落在值类型静态字段里的零写 / <c>memset</c>，按字段内的字节区间累积——
    /// 盖满整颗就是 <c>T.f = default</c>，只盖住几个叶子就是那几个叶子清零，切进标量中间的原样留下。
    ///
    /// 为什么不留给后面的趟：旧链里一条 32 字节的写按「起点上的那个字段」落成一次字段赋值，其余字节的清零就丢了（静默错码）；
    /// 16 字节的认不出留成残留；<c>memset</c> 没有人管。三处各切一截，合不回整颗赋值（game_10 BattleData.InitLeveldata）。
    /// 这里只用三样事实：地址的线性形、根的定性（静态存储块属于哪个类）、metadata 的字段布局。
    /// </summary>
    private static class OriginStaticMaterializer
    {
        private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

        public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
        {
            ArgumentNullException.ThrowIfNull(method);
            if (lookup is null || OriginScope.Current is not { } facts || OriginScope.CurrentTypes is not { } types)
            {
                return method;
            }

            // 帧上的整块拷贝快照先转发：从快照里再拷出去的直接取自源，下面才认得出源是哪颗值。
            method = OriginSnapshotForwarder.Apply(method, facts, types, Trace);
            var resolver = new AccessPathResolver(lookup, method.Method.DeclaringType);
            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                var output = new List<SemanticStatement>(block.Statements.Length);
                var pending = new List<Zeroing>();
                var changed = false;
                foreach (var statement in block.Statements)
                {
                    if (ZeroedStatic(statement, facts, types) is var (field, start, width))
                    {
                        var zeroing = pending.Find(item => FieldKey.SameDefinition(item.Field.Key, field.Key));
                        if (zeroing is null)
                        {
                            pending.Add(zeroing = new Zeroing(field));
                        }

                        zeroing.Ranges.Add((start, start + width));
                        zeroing.Originals.Add(statement);
                        continue;
                    }

                    if (pending.Count > 0 && Interferes(statement))
                    {
                        changed |= Flush(pending, output, resolver, lookup, method);
                    }

                    if (CopiedStatic(statement, facts, types, resolver, lookup, method) is { } copied)
                    {
                        output.Add(copied);
                        changed = true;
                        continue;
                    }

                    output.Add(statement);
                }

                changed |= Flush(pending, output, resolver, lookup, method);
                if (changed)
                {
                    rewritten[block.Id] = block with { Statements = [.. output] };
                }
            }

            return rewritten.Count == 0
                ? method
                : SemanticReachability.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
        }

        /// <summary>对一个值类型静态字段的清零：字段、已经写成零的字节区间、原来的语句（落不成时原样放回）。</summary>
        private sealed class Zeroing(InstanceFieldBinding field)
        {
            public InstanceFieldBinding Field { get; } = field;

            public List<(long Start, long End)> Ranges { get; } = [];

            public List<SemanticStatement> Originals { get; } = [];
        }

        /// <summary>
        /// 这条语句是不是往某个值类型静态字段里写零：全零的 <c>store.*</c>（按访存点问引擎地址）或 <c>memset(地址, 0, n)</c>。
        /// 给出字段、字段内的起点和字节数。
        /// </summary>
        private static (InstanceFieldBinding Field, long Start, long Width)? ZeroedStatic(SemanticStatement statement, OriginFacts facts, OriginTypes types)
        {
            LinearForm? address;
            long width;
            switch (statement)
            {
                case SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store:
                {
                    var values = store.ValueCount > 0 && store.ValueCount < store.Arguments.Length
                        ? store.ValueCount
                        : FrameByteIntervals.ValueOperandCount(store);
                    if (values <= 0 || !store.Arguments.Take(values).All(IsZero) || SiteOf(store.Evidence, facts) is not { } site || site.Size <= 0)
                    {
                        return null;
                    }

                    address = site.Address;
                    width = site.Size;
                    break;
                }

                case SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memset", Arguments: [var target, var filled, var length] }
                } when IsZero(filled) && SemanticConstants.TryInt64(length, out var bytes) && bytes > 0:
                    address = OriginScope.FormOf(target);
                    width = bytes;
                    break;
                default:
                    return null;
            }

            if (address is null
                || facts.Classify(address) is not { Kind: AddressKind.Rooted } rooted
                || types.TypeOf(rooted.Base) is not { Runtime: RuntimeKind.StaticStorage, Subject: { } holder }
                || types.StaticFieldCovering(holder, rooted.Offset) is not var (field, inner)
                || field.Type is not TypeConstraint.ManagedValue)
            {
                return null;
            }

            return (field, inner, width);
        }

        /// <summary>
        /// <c>memcpy(目的, 源, n)</c> 的一头或两头是静态存储块里一颗正好 n 字节的值（整个值类型静态字段，或它里面的一个值类型字段）：
        /// 那一头换成这颗值的存储本身（值类型左值出现在地址位置上就是它的存储，和帧上的值类型局部同一约定）；两头都是就是一次赋值。
        /// 另一头在帧上的，等帧变量恢复出局部之后由整块拷贝的折叠收成赋值——这里先把静态这一头钉成字段，不让它再被当成「0 号静态字段 + 位移」。
        /// </summary>
        private static SemanticStatement? CopiedStatic(
            SemanticStatement statement,
            OriginFacts facts,
            OriginTypes types,
            AccessPathResolver resolver,
            IInstanceFieldLookup lookup,
            SemanticMethod method)
        {
            if (statement is not SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove", Arguments: [var target, var source, var length] } copy
                } expression
                || !SemanticConstants.TryInt64(length, out var size)
                || size is <= 0 or > int.MaxValue)
            {
                return null;
            }

            var to = StaticValue(target, (int)size, facts, types, resolver, lookup, method, copy.Evidence);
            var from = StaticValue(source, (int)size, facts, types, resolver, lookup, method, copy.Evidence);
            if (Trace)
            {
                // 只读：每次整块拷贝两头的地址按来源是什么（落不成的看这里缺哪个事实）。
                string Side(SemanticExpression operand) =>
                    OriginScope.FormOf(operand) is { } form
                        ? $"{facts.Describe(form)} [{(facts.Classify(form) is { Kind: AddressKind.Rooted } rooted ? types.TypeOf(rooted.Base).ToString() : facts.Classify(form).Kind.ToString())}]"
                        : "?";
                Console.Error.WriteLine($"[origin-copy] {method.Method.Name} {size} 字节：目的 {Side(target)} ← 源 {Side(source)}");
            }

            if (to is null && from is null)
            {
                return null;
            }

            if (to is { Type: TypeConstraint.ManagedValue { Type: var targetType } }
                && from is { Type: TypeConstraint.ManagedValue { Type: var sourceType } }
                && TypeKey.SameDefinition(targetType, sourceType)
                && targetType.Equals(sourceType))
            {
                if (Trace)
                {
                    Console.Error.WriteLine($"[origin-land] {method.Method} 两颗值的存储之间整块拷贝 {size} 字节 → 赋值");
                }

                return new SemanticStatement.Assign(to, from, copy.Evidence);
            }

            if (Trace)
            {
                Console.Error.WriteLine($"[origin-land] {method.Method} memcpy 的{(to is not null ? "目的" : "源")}是一颗 {size} 字节的值的存储（静态字段 / 按地址传入的形参）");
            }

            return expression with { Value = copy with { Arguments = [to ?? target, from ?? source, length] } };
        }

        /// <summary>地址表达式指着静态存储块里一颗正好 <paramref name="size"/> 字节的值类型的值：给出它的存储（静态字段，或往里的字段链）。</summary>
        private static SemanticExpression? StaticValue(
            SemanticExpression address,
            int size,
            OriginFacts facts,
            OriginTypes types,
            AccessPathResolver resolver,
            IInstanceFieldLookup lookup,
            SemanticMethod method,
            EvidenceSet evidence)
        {
            if (OriginScope.FormOf(address) is not { } form || facts.Classify(form) is not { Kind: AddressKind.Rooted } rooted)
            {
                return null;
            }

            // 按地址传入的值类型形参（AAPCS64 B.4 的调用方拷贝）：整颗就是形参本身，里面正好 size 字节的值类型字段按布局取。
            if (types.TypeOf(rooted.Base) is { Runtime: RuntimeKind.ValuePointer, Subject: { } pointee }
                && types.ParameterOf(rooted.Base) is { Type: TypeConstraint.ManagedValue declared } parameter)
            {
                if (rooted.Offset == 0 && lookup.UnboxedInstanceSize(pointee, method.Method.DeclaringType) == size)
                {
                    return new SemanticExpression.Parameter(parameter.Index, parameter.Name, declared, evidence);
                }

                var pointer = new SemanticExpression.Parameter(parameter.Index, parameter.Name, new TypeConstraint.ManagedByRef(pointee, evidence), evidence);
                resolver.AccessBytes = size;
                try
                {
                    return resolver.Resolve(new Khymics.Decompiler.Semantics.LinearAddress(pointer, [], rooted.Offset), new TypeConstraint.Unknown(evidence), evidence, out _)
                        is { Type: TypeConstraint.ManagedValue { Type: var member } } inValue
                        && lookup.UnboxedInstanceSize(member, method.Method.DeclaringType) == size
                            ? inValue
                            : null;
                }
                finally
                {
                    resolver.AccessBytes = 0;
                }
            }

            if (types.TypeOf(rooted.Base) is not { Runtime: RuntimeKind.StaticStorage, Subject: { } holder }
                || types.StaticFieldCovering(holder, rooted.Offset) is not var (field, inner)
                || field.Type is not TypeConstraint.ManagedValue { Type: var owner })
            {
                return null;
            }

            var storage = new SemanticExpression.Field(field.Key, null, true, field.Type, evidence);
            if (inner == 0 && lookup.UnboxedInstanceSize(owner, method.Method.DeclaringType) == size)
            {
                return storage;
            }

            // 往里：字段内位移上正好一颗 size 字节的值类型字段。
            resolver.AccessBytes = size;
            try
            {
                return resolver.Resolve(new Khymics.Decompiler.Semantics.LinearAddress(storage, [], inner), new TypeConstraint.Unknown(evidence), evidence, out _)
                    is { Type: TypeConstraint.ManagedValue { Type: var nested } } inside
                    && lookup.UnboxedInstanceSize(nested, method.Method.DeclaringType) == size
                        ? inside
                        : null;
            }
            finally
            {
                resolver.AccessBytes = 0;
            }
        }

        /// <summary>语句的证据里的指令地址上正好一个写访存点。</summary>
        private static MemorySite? SiteOf(EvidenceSet evidence, OriginFacts facts)
        {
            MemorySite? found = null;
            foreach (var item in evidence.Items)
            {
                if (item.SourceKind != EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
                {
                    continue;
                }

                foreach (var site in facts.SitesAt(address))
                {
                    if (!site.IsStore)
                    {
                        continue;
                    }

                    if (found is not null && !ReferenceEquals(found, site))
                    {
                        return null;
                    }

                    found = site;
                }
            }

            return found;
        }

        /// <summary>
        /// 累积着的清零遇到这条语句要不要先落地：只有给局部赋纯算术值、或读运行时结构（klass / 静态存储块的指针）的赋值不碍事；
        /// 别的语句（读内存、调用、写、分支）都可能看到写了一半的字段，先把已经写的落下去。
        /// </summary>
        private static bool Interferes(SemanticStatement statement)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value })
            {
                return true;
            }

            foreach (var node in SemanticExpressionWalk.All(value))
            {
                switch (node)
                {
                    case SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                        or SemanticExpression.Binary or SemanticExpression.Unary:
                        continue;
                    case SemanticExpression.RuntimeIntrinsic { Name: var name } when name.StartsWith("metadata.", StringComparison.Ordinal):
                        continue;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                        when OriginScope.KindOf(load) is { Runtime: not null }:
                        continue;
                    default:
                        return true;
                }
            }

            return false;
        }

        private static bool Flush(
            List<Zeroing> pending,
            List<SemanticStatement> output,
            AccessPathResolver resolver,
            IInstanceFieldLookup lookup,
            SemanticMethod method)
        {
            var changed = false;
            foreach (var zeroing in pending)
            {
                if (Landed(zeroing, resolver, lookup, method) is { } landed)
                {
                    output.AddRange(landed);
                    changed = true;
                }
                else
                {
                    output.AddRange(zeroing.Originals);
                }
            }

            pending.Clear();
            return changed;
        }

        /// <summary>
        /// 把累积的零字节区间落成赋值：盖满整颗值（空档只能是填充）→ <c>T.f = default</c>；否则每段区间里的叶子字段各清零。
        /// 区间切进标量中间、布局量不出时为 null（原样放回）。
        /// </summary>
        private static List<SemanticStatement>? Landed(Zeroing zeroing, AccessPathResolver resolver, IInstanceFieldLookup lookup, SemanticMethod method)
        {
            if (zeroing.Field.Type is not TypeConstraint.ManagedValue { Type: var owner }
                || lookup.UnboxedInstanceSize(owner, method.Method.DeclaringType) is not (> 0 and var size))
            {
                return null;
            }

            var evidence = zeroing.Originals[^1].Evidence;
            var storage = new SemanticExpression.Field(zeroing.Field.Key, null, true, zeroing.Field.Type, evidence);
            var merged = Merged(zeroing.Ranges);
            if (merged.Any(range => range.Start < 0 || range.End > size))
            {
                return null;
            }

            if (Covers(merged, owner, size, resolver))
            {
                if (Trace)
                {
                    Console.Error.WriteLine($"[origin-land] {method.Method} 静态字段 {zeroing.Field.Key.Name} 整颗清零（{zeroing.Originals.Count} 条写，{size} 字节）");
                }

                return [new SemanticStatement.Assign(storage, new SemanticExpression.RuntimeIntrinsic("Default", [], zeroing.Field.Type, evidence), evidence)];
            }

            var statements = new List<SemanticStatement>();
            foreach (var (start, end) in merged)
            {
                if (end - start > int.MaxValue || resolver.LeavesInSpan(owner, start, (int)(end - start)) is not { Count: > 0 } leaves)
                {
                    return null;
                }

                foreach (var chain in leaves)
                {
                    SemanticExpression target = storage;
                    foreach (var step in chain)
                    {
                        target = new SemanticExpression.Field(step.Key, target, false, step.Type, evidence);
                    }

                    statements.Add(new SemanticStatement.Assign(target, ZeroOf(target.Type, evidence), evidence));
                }
            }

            if (Trace)
            {
                Console.Error.WriteLine($"[origin-land] {method.Method} 静态字段 {zeroing.Field.Key.Name} 清零 {statements.Count} 个叶子（{zeroing.Originals.Count} 条写）");
            }

            return statements;
        }

        private static List<(long Start, long End)> Merged(List<(long Start, long End)> ranges)
        {
            var merged = new List<(long Start, long End)>();
            foreach (var range in ranges.OrderBy(range => range.Start))
            {
                if (merged.Count > 0 && range.Start <= merged[^1].End)
                {
                    merged[^1] = (merged[^1].Start, Math.Max(merged[^1].End, range.End));
                }
                else
                {
                    merged.Add(range);
                }
            }

            return merged;
        }

        /// <summary>零区间合起来盖住了整颗值：没盖到的字节都是布局里的填充。</summary>
        private static bool Covers(List<(long Start, long End)> merged, TypeKey owner, int size, AccessPathResolver resolver)
        {
            long at = 0;
            foreach (var (start, end) in merged)
            {
                if (start > at && !resolver.IsPadding(owner, at, start))
                {
                    return false;
                }

                at = Math.Max(at, end);
            }

            return at >= size || resolver.IsPadding(owner, at, size);
        }

        private static SemanticExpression ZeroOf(TypeConstraint type, EvidenceSet evidence) => type switch
        {
            TypeConstraint.Float => HfaValuePacking.Zero(type, evidence),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => new SemanticExpression.Constant(null, type, evidence),
            TypeConstraint.ManagedValue => new SemanticExpression.RuntimeIntrinsic("Default", [], type, evidence),
            _ => new SemanticExpression.Constant(0L, type, evidence)
        };

        private static bool IsZero(SemanticExpression expression) =>
            expression is SemanticExpression.Constant constant
            && (constant.Value is null
                || SemanticConstants.TryInt64(constant, out var bits) && bits == 0
                || constant.Value is System.Numerics.BigInteger { IsZero: true }
                || constant.Value is UInt128 wide && wide == UInt128.Zero
                || constant.Value is Int128 signed && signed == Int128.Zero);
    }

    /// <summary>
    /// 帧模型的第一块（docs/ORIGIN_ENGINE.md M4）：帧上整块拷贝出来的快照。
    /// <c>memcpy(帧[K, K+n), 源, n)</c> 之后，从这段帧区间里再拷 / 再读的那几个字节就是源的对应字节——前提是到读的那一点为止，
    /// 每条路上这段区间最后一次被写就是这次拷贝，而且源在其间没被改过。满足时把读的地址换成「源 + 区间内位移」。
    /// 按值传的大结构体形参进了被调方先整颗拷到帧上（clang 的防御性拷贝）再从拷贝里取字段就是这样：
    /// game_10 BattleData.ApplyLevelLoadRequest 的 <c>memcpy(帧, request, 280); memcpy(局部, 帧 + 24, 200)</c>。
    ///
    /// 判据全是事实：地址由来源引擎的线性形给出（帧位移精确）；「最后一次写」是沿控制流的必经分析；
    /// 源是按地址传入的值（形参）或静态存储块——前者被经它的写、把它交出去的调用改，后者还可能被任何调用改。
    /// 只认整段区间除快照拷贝外没有别的写、地址也没交出去的帧区间（别的情形留给完整的帧模型）。
    /// </summary>
    private static class OriginSnapshotForwarder
    {
        private sealed record Snapshot(
            int Id,
            long Start,
            long Size,
            SemanticExpression Source,
            LinearForm SourceForm,
            OriginRoot SourceRoot,
            bool StaticSource,
            HashSet<int> SourceLocals,
            HashSet<int> SourceParams);

        private enum Effect { None, Copy, Fill, Store, Call }

        public static SemanticMethod Apply(SemanticMethod method, OriginFacts facts, OriginTypes types, bool trace)
        {
            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method);
            // 第一遍：每条语句对内存做了什么（地址按线性形）。
            var copies = new List<(int Block, int Index, LinearForm? Target, LinearForm? Source, long Size, SemanticExpression SourceExpression)>();
            var frameReadCopyCount = 0;
            var frameWrites = new List<(long Start, long End)>();
            var escaped = new List<long>();
            var exposedRoots = new HashSet<OriginRoot>();
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    switch (Classify(statement, out var call))
                    {
                        case Effect.Copy when call!.Arguments is [var target, var source, var length] && SemanticConstants.TryInt64(length, out var size) && size > 0:
                        {
                            var targetForm = OriginScope.FormOf(target);
                            var sourceForm = OriginScope.FormOf(source);
                            if (sourceForm is not null && facts.Classify(sourceForm) is { Kind: AddressKind.Frame })
                            {
                                frameReadCopyCount++;
                            }

                            copies.Add((block.Id, index, targetForm, sourceForm, size, source));
                            break;
                        }
                        case Effect.Copy or Effect.Fill:
                            // 长度不是常数的拷贝 / 填充：写到哪儿说不清，目的在帧上的话整段往后都算写过。
                            if (OriginScope.FormOf(call!.Arguments[0]) is { } unsized && facts.Classify(unsized) is { Kind: AddressKind.Frame } open)
                            {
                                frameWrites.Add((open.Offset, long.MaxValue));
                            }

                            if (call.Name == "call.memset"
                                && call.Arguments is [var filled, _, var fillLength]
                                && SemanticConstants.TryInt64(fillLength, out var fillSize)
                                && OriginScope.FormOf(filled) is { } fillForm
                                && facts.Classify(fillForm) is { Kind: AddressKind.Frame } fillAddress)
                            {
                                frameWrites.Add((fillAddress.Offset, fillAddress.Offset + fillSize));
                            }

                            break;
                        case Effect.Store when statement is SemanticStatement.StoreIntrinsic store:
                            if (StoreSite(store, facts) is { } site && facts.Classify(site.Address) is { Kind: AddressKind.Frame } stored)
                            {
                                frameWrites.Add((stored.Offset, stored.Offset + Math.Max(site.Size, 1)));
                            }

                            // 写下去的值里有帧地址 / 某个根上的地址：那块存储的地址存进了内存，之后谁都可能经它写。
                            foreach (var value in store.Arguments.Take(Math.Max(1, store.ValueCount)))
                            {
                                Expose(value, facts, escaped, exposedRoots);
                            }

                            break;
                        case Effect.Call:
                            foreach (var argument in CallArguments(statement))
                            {
                                Expose(argument, facts, escaped, exposedRoots);
                            }

                            break;
                    }

                    if (statement is SemanticStatement.Return { Value: { } returned })
                    {
                        Expose(returned, facts, escaped, exposedRoots);
                    }
                }
            }

            if (frameReadCopyCount == 0 || copies.Count == 0)
            {
                return method;
            }

            escaped.Sort();
            var mergedWrites = SortAndMergeIntervals(frameWrites);
            var frameCopyTargets = new List<(long Start, long End)>();
            foreach (var c in copies)
            {
                if (c.Target is not null && facts.Classify(c.Target) is { Kind: AddressKind.Frame } targetFrame)
                {
                    frameCopyTargets.Add((targetFrame.Offset, targetFrame.Offset + c.Size));
                }
            }

            frameCopyTargets.Sort(static (a, b) => a.Start != b.Start ? a.Start.CompareTo(b.Start) : a.End.CompareTo(b.End));

            // 候选快照：目的是帧区间、源是按地址传入的值或静态存储块里的地址；这段帧区间除了正好整段的快照拷贝之外没被写过，地址也没交出去。
            var snapshots = new List<Snapshot>();
            var writers = new Dictionary<(int Block, int Index), Snapshot>();
            foreach (var (blockId, index, target, source, size, sourceExpression) in copies)
            {
                if (target is null || source is null
                    || facts.Classify(target) is not { Kind: AddressKind.Frame } region
                    || facts.Classify(source) is not { Kind: AddressKind.Rooted } from
                    || types.TypeOf(from.Base) is not { Runtime: RuntimeKind.ValuePointer or RuntimeKind.StaticStorage } kind)
                {
                    continue;
                }

                var start = region.Offset;
                var end = start + size;
                if (HasPointInRange(escaped, start, end)
                    || HasOverlappingInterval(mergedWrites, start, end)
                    || HasNonIdenticalOverlappingCopy(frameCopyTargets, start, end))
                {
                    continue;
                }

                var sourceLocals = new HashSet<int>();
                var sourceParams = new HashSet<int>();
                foreach (var expr in SemanticExpressionWalk.All(sourceExpression))
                {
                    switch (expr)
                    {
                        case SemanticExpression.Local local:
                            sourceLocals.Add(local.Id);
                            break;
                        case SemanticExpression.Parameter param:
                            sourceParams.Add(param.Index);
                            break;
                    }
                }

                var snapshot = new Snapshot(snapshots.Count, start, size, sourceExpression, source, from.Base, kind.Runtime == RuntimeKind.StaticStorage, sourceLocals, sourceParams);
                snapshots.Add(snapshot);
                writers[(blockId, index)] = snapshot;
            }

            if (snapshots.Count == 0)
            {
                return method;
            }

            // 第二遍：沿控制流的必经分析——使用紧凑 ulong[] 位向量与预计算语句效应/失效掩码，避免 O(64 * |V| * |Snapshots|) 扫描。
            var wordCount = (snapshots.Count + 63) >> 6;
            var killSameStart = new Dictionary<long, ulong[]>();
            var killByLocal = new Dictionary<int, ulong[]>();
            var killByParam = new Dictionary<int, ulong[]>();
            var killByRoot = new Dictionary<OriginRoot, ulong[]>();
            var killStatic = new ulong[wordCount];
            var killExposed = new ulong[wordCount];

            static void SetBit(ulong[] bits, int id) => bits[id >> 6] |= 1UL << (id & 63);
            static bool TestBit(ulong[] bits, int id) => (bits[id >> 6] & (1UL << (id & 63))) != 0;
            static void ClearMask(ulong[] bits, ulong[] mask)
            {
                for (var w = 0; w < bits.Length; w++)
                {
                    bits[w] &= ~mask[w];
                }
            }

            static bool IsAllZero(ulong[] bits)
            {
                for (var w = 0; w < bits.Length; w++)
                {
                    if (bits[w] != 0)
                    {
                        return false;
                    }
                }

                return true;
            }

            static bool SameBits(ulong[] a, ulong[] b)
            {
                for (var w = 0; w < a.Length; w++)
                {
                    if (a[w] != b[w])
                    {
                        return false;
                    }
                }

                return true;
            }

            ulong[] GetOrCreateMask<TKey>(Dictionary<TKey, ulong[]> dict, TKey key) where TKey : notnull =>
                dict.TryGetValue(key, out var existing) ? existing : dict[key] = new ulong[wordCount];

            for (var id = 0; id < snapshots.Count; id++)
            {
                var snap = snapshots[id];
                SetBit(GetOrCreateMask(killSameStart, snap.Start), id);
                foreach (var locId in snap.SourceLocals)
                {
                    SetBit(GetOrCreateMask(killByLocal, locId), id);
                }

                foreach (var paramIdx in snap.SourceParams)
                {
                    SetBit(GetOrCreateMask(killByParam, paramIdx), id);
                }

                SetBit(GetOrCreateMask(killByRoot, snap.SourceRoot), id);
                if (snap.StaticSource)
                {
                    SetBit(killStatic, id);
                }

                if (exposedRoots.Contains(snap.SourceRoot))
                {
                    SetBit(killExposed, id);
                }
            }

            var blocks = method.Blocks.ToDictionary(block => block.Id);
            var order = SemanticFlow.ReversePostOrder(method);
            var predecessors = SemanticFlow.Predecessors(method, includeExceptionEdges: true);
            var stmtEffects = new Dictionary<int, (Effect Kind, SemanticExpression.RuntimeIntrinsic? Call, HashSet<OriginRoot>? PassedRoots, LinearForm? ClobberAddr)[]>(blocks.Count);
            foreach (var blockId in order)
            {
                var stmts = blocks[blockId].Statements;
                var info = new (Effect Kind, SemanticExpression.RuntimeIntrinsic? Call, HashSet<OriginRoot>? PassedRoots, LinearForm? ClobberAddr)[stmts.Length];
                for (var i = 0; i < stmts.Length; i++)
                {
                    var eff = Classify(stmts[i], out var intrCall);
                    HashSet<OriginRoot>? passedRoots = null;
                    LinearForm? clobberAddr = null;
                    switch (eff)
                    {
                        case Effect.Copy or Effect.Fill:
                            clobberAddr = OriginScope.FormOf(intrCall!.Arguments[0]);
                            break;
                        case Effect.Store when stmts[i] is SemanticStatement.StoreIntrinsic stStore:
                            clobberAddr = StoreSite(stStore, facts)?.Address;
                            break;
                        case Effect.Call:
                            foreach (var arg in CallArguments(stmts[i]))
                            {
                                if (OriginScope.FormOf(arg) is { } f && facts.Classify(f) is { Kind: AddressKind.Rooted } r)
                                {
                                    (passedRoots ??= []).Add(r.Base);
                                }
                            }

                            break;
                    }

                    info[i] = (eff, intrCall, passedRoots, clobberAddr);
                }

                stmtEffects[blockId] = info;
            }

            var exit = new Dictionary<int, ulong[]>(blocks.Count);
            ulong[] Entry(int blockId)
            {
                if (blockId == method.EntryBlockId)
                {
                    return new ulong[wordCount];
                }

                ulong[]? joined = null;
                foreach (var predecessor in predecessors.GetValueOrDefault(blockId) ?? [])
                {
                    if (!exit.TryGetValue(predecessor, out var state))
                    {
                        continue;
                    }

                    if (joined is null)
                    {
                        joined = (ulong[])state.Clone();
                    }
                    else
                    {
                        for (var w = 0; w < wordCount; w++)
                        {
                            joined[w] &= state[w];
                        }
                    }
                }

                return joined ?? new ulong[wordCount];
            }

            void Transfer(
                SemanticStatement statement,
                (Effect Kind, SemanticExpression.RuntimeIntrinsic? Call, HashSet<OriginRoot>? PassedRoots, LinearForm? ClobberAddr) pre,
                (int Block, int Index) at,
                ulong[] valid)
            {
                if (writers.TryGetValue(at, out var written))
                {
                    if (killSameStart.TryGetValue(written.Start, out var sameStartMask))
                    {
                        ClearMask(valid, sameStartMask);
                    }

                    SetBit(valid, written.Id);
                    return;
                }

                if (IsAllZero(valid))
                {
                    return;
                }

                if (statement is SemanticStatement.Assign { Target: var assignedTarget, Value: var assignedValue })
                {
                    switch (assignedTarget)
                    {
                        case SemanticExpression.Local assignedLocal
                            when !(assignedValue is SemanticExpression.Local same && same.Id == assignedLocal.Id):
                            if (killByLocal.TryGetValue(assignedLocal.Id, out var locMask))
                            {
                                ClearMask(valid, locMask);
                            }

                            break;
                        case SemanticExpression.Parameter assignedParam
                            when !(assignedValue is SemanticExpression.Parameter sameParam && sameParam.Index == assignedParam.Index):
                            if (killByParam.TryGetValue(assignedParam.Index, out var paramMask))
                            {
                                ClearMask(valid, paramMask);
                            }

                            break;
                        case SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference:
                            Array.Clear(valid);
                            break;
                    }
                }

                switch (pre.Kind)
                {
                    case Effect.Copy or Effect.Fill or Effect.Store:
                        Clobber(pre.ClobberAddr);
                        break;
                    case Effect.Call:
                        ClearMask(valid, killStatic);
                        ClearMask(valid, killExposed);
                        if (pre.PassedRoots is not null)
                        {
                            foreach (var root in pre.PassedRoots)
                            {
                                if (killByRoot.TryGetValue(root, out var rootMask))
                                {
                                    ClearMask(valid, rootMask);
                                }
                            }
                        }

                        break;
                }

                void Clobber(LinearForm? address)
                {
                    if (address is null)
                    {
                        Array.Clear(valid);
                        return;
                    }

                    var written = facts.Classify(address);
                    if (written.Kind == AddressKind.Rooted)
                    {
                        var owner = types.TypeOf(written.Base);
                        if (killByRoot.TryGetValue(written.Base, out var baseMask))
                        {
                            ClearMask(valid, baseMask);
                        }

                        if (owner.Runtime == RuntimeKind.StaticStorage)
                        {
                            ClearMask(valid, killStatic);
                        }

                        if (!owner.IsKnown)
                        {
                            ClearMask(valid, killExposed);
                        }
                    }
                    else if (written.Kind is not (AddressKind.Frame or AddressKind.StackRegion))
                    {
                        Array.Clear(valid);
                    }
                }
            }

            for (var round = 0; round < 64; round++)
            {
                var changed = false;
                foreach (var blockId in order)
                {
                    var valid = Entry(blockId);
                    var statements = blocks[blockId].Statements;
                    var preInfo = stmtEffects[blockId];
                    for (var index = 0; index < statements.Length; index++)
                    {
                        Transfer(statements[index], preInfo[index], (blockId, index), valid);
                    }

                    if (!exit.TryGetValue(blockId, out var before) || !SameBits(before, valid))
                    {
                        exit[blockId] = valid;
                        changed = true;
                    }
                }

                if (!changed)
                {
                    break;
                }
            }

            // 第三遍：从快照区间里再拷出去的，源换成「快照的源 + 区间内位移」；一处都没剩的快照拷贝本身删掉。
            var remaining = new Dictionary<int, int>();
            var forwarded = new Dictionary<(int Block, int Index), SemanticStatement>();
            foreach (var blockId in order)
            {
                var valid = Entry(blockId);
                var statements = blocks[blockId].Statements;
                var preInfo = stmtEffects[blockId];
                for (var index = 0; index < statements.Length; index++)
                {
                    var statement = statements[index];
                    var pre = preInfo[index];
                    if (!writers.ContainsKey((blockId, index))
                        && pre.Kind == Effect.Copy
                        && pre.Call!.Arguments is [var target, var source, var length]
                        && SemanticConstants.TryInt64(length, out var size)
                        && OriginScope.FormOf(source) is { } from
                        && facts.Classify(from) is { Kind: AddressKind.Frame } read
                        && snapshots.FirstOrDefault(item => read.Offset >= item.Start && read.Offset + size <= item.Start + item.Size) is { } snapshot)
                    {
                        if (TestBit(valid, snapshot.Id) && statement is SemanticStatement.Expression expression)
                        {
                            var inner = read.Offset - snapshot.Start;
                            var replaced = inner == 0
                                ? snapshot.Source
                                : new SemanticExpression.Binary(
                                    "+",
                                    snapshot.Source,
                                    SemanticLayoutHelper.IntPtrConstant(inner, pointerSize, source.Evidence),
                                    source.Type,
                                    source.Evidence);
                            forwarded[(blockId, index)] = expression with { Value = pre.Call with { Arguments = [target, replaced, length] } };
                            if (trace)
                            {
                                Console.Error.WriteLine($"[origin-land] {method.Method} 从帧上的快照（{snapshot.Size} 字节）里拷 {size} 字节 → 直接取自源 + {inner}");
                            }
                        }
                        else
                        {
                            remaining[snapshot.Id] = remaining.GetValueOrDefault(snapshot.Id) + 1;
                        }
                    }

                    Transfer(statement, pre, (blockId, index), valid);
                }
            }

            if (forwarded.Count == 0)
            {
                return method;
            }

            // 还有没解析的读（load 访存点落在区间里）时快照留着。
            foreach (var site in facts.Sites)
            {
                if (!site.IsStore && facts.Classify(site.Address) is { Kind: AddressKind.Frame } loaded)
                {
                    foreach (var snapshot in snapshots.Where(item => loaded.Offset < item.Start + item.Size && item.Start < loaded.Offset + Math.Max(site.Size, 1)))
                    {
                        remaining[snapshot.Id] = remaining.GetValueOrDefault(snapshot.Id) + 1;
                    }
                }
            }

            return SemanticReachability.WithBlocks(method, method.Blocks.Select(block => block with
            {
                Statements =
                [
                    .. block.Statements.SelectMany((statement, index) =>
                        writers.TryGetValue((block.Id, index), out var writer) && !remaining.ContainsKey(writer.Id)
                            ? []
                            : new[] { forwarded.GetValueOrDefault((block.Id, index), statement) })
                ]
            }));
        }

        private static Effect Classify(SemanticStatement statement, out SemanticExpression.RuntimeIntrinsic? call)
        {
            call = null;
            switch (statement)
            {
                case SemanticStatement.StoreIntrinsic:
                    return Effect.Store;
                case SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove" } copy }:
                    call = copy;
                    return Effect.Copy;
                case SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memset" } fill }:
                    call = fill;
                    return Effect.Fill;
            }

            return SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).Any(IsCall) ? Effect.Call : Effect.None;
        }

        private static bool IsCall(SemanticExpression expression) =>
            expression is SemanticExpression.Call or SemanticExpression.NewObject
            || expression is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("call.", StringComparison.Ordinal);

        private static List<(long Start, long End)> SortAndMergeIntervals(List<(long Start, long End)> raw)
        {
            if (raw.Count == 0)
            {
                return [];
            }

            raw.Sort(static (a, b) => a.Start != b.Start ? a.Start.CompareTo(b.Start) : a.End.CompareTo(b.End));
            var merged = new List<(long Start, long End)>(raw.Count) { raw[0] };
            for (var i = 1; i < raw.Count; i++)
            {
                var cur = raw[i];
                var prev = merged[^1];
                if (cur.Start <= prev.End)
                {
                    merged[^1] = (prev.Start, Math.Max(prev.End, cur.End));
                }
                else
                {
                    merged.Add(cur);
                }
            }

            return merged;
        }

        private static bool HasPointInRange(List<long> sortedPoints, long start, long end)
        {
            if (sortedPoints.Count == 0)
            {
                return false;
            }

            var idx = sortedPoints.BinarySearch(start);
            if (idx < 0)
            {
                idx = ~idx;
            }

            return idx < sortedPoints.Count && sortedPoints[idx] < end;
        }

        private static bool HasOverlappingInterval(List<(long Start, long End)> mergedDisjoint, long start, long end)
        {
            var lo = 0;
            var hi = mergedDisjoint.Count - 1;
            while (lo <= hi)
            {
                var mid = lo + ((hi - lo) >> 1);
                var iv = mergedDisjoint[mid];
                if (iv.End <= start)
                {
                    lo = mid + 1;
                }
                else if (iv.Start >= end)
                {
                    hi = mid - 1;
                }
                else
                {
                    return true;
                }
            }

            return false;
        }

        private static bool HasNonIdenticalOverlappingCopy(List<(long Start, long End)> sortedCopies, long start, long end)
        {
            var lo = 0;
            var hi = sortedCopies.Count;
            while (lo < hi)
            {
                var mid = lo + ((hi - lo) >> 1);
                if (sortedCopies[mid].Start < end)
                {
                    lo = mid + 1;
                }
                else
                {
                    hi = mid;
                }
            }

            for (var i = lo - 1; i >= 0; i--)
            {
                var c = sortedCopies[i];
                if (c.Start == start && c.End == end)
                {
                    continue;
                }

                if (c.End > start)
                {
                    return true;
                }
            }

            return false;
        }

        private static IEnumerable<SemanticExpression> CallArguments(SemanticStatement statement) =>
            SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).SelectMany(node => node switch
            {
                SemanticExpression.Call call => call.Arguments.Concat(call.Receiver is { } receiver ? [receiver] : []),
                SemanticExpression.NewObject created => created.Arguments,
                SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic when name.StartsWith("call.", StringComparison.Ordinal) => intrinsic.Arguments,
                _ => []
            });

        /// <summary>一颗交出去的值（调用实参、写进内存的值、返回值）若是地址：帧上的记下位移，某个根上的记下那个根。</summary>
        private static void Expose(SemanticExpression value, OriginFacts facts, List<long> escaped, HashSet<OriginRoot> roots)
        {
            if (OriginScope.FormOf(value) is not { } form)
            {
                return;
            }

            var address = facts.Classify(form);
            if (address.Kind == AddressKind.Frame)
            {
                escaped.Add(address.Offset);
            }
            else if (address.Kind == AddressKind.Rooted)
            {
                roots.Add(address.Base);
            }
        }

        private static MemorySite? StoreSite(SemanticStatement.StoreIntrinsic store, OriginFacts facts)
        {
            MemorySite? found = null;
            foreach (var item in store.Evidence.Items)
            {
                if (item.SourceKind != Evidence.EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
                {
                    continue;
                }

                foreach (var site in facts.SitesAt(address).Where(site => site.IsStore))
                {
                    if (found is not null && !ReferenceEquals(found, site))
                    {
                        return null;
                    }

                    found = site;
                }
            }

            return found;
        }
    }

    /// <summary>
    /// 拼在一颗寄存器里的几颗标量（docs/ORIGIN_ENGINE.md §8.3，寄存器字节模型的第一块）。
    ///
    /// 相邻的几个小字段，编译器常用一条宽指令一起搬：<c>ldr d0, [常量池]; str d0, [obj, #0x10]</c> 一次写下两个 int 字段
    /// （迭代器的 <c>&lt;&gt;1__state = n; &lt;&gt;2__current = k;</c>），各条路只把自己的那 8 个字节装进同一颗寄存器再汇到同一条 <c>str</c>。
    /// 那颗寄存器里不是「一个 64 位的值」，是几颗标量并排放着；每颗标量是什么、多宽，由**写它的那条存储**落在哪几个字段上定（消费者切片）。
    ///
    /// 事实只有三样：存储地址的线性形与根的定性（是哪个对象的哪段字节）、metadata 的字段布局（这段字节正好是哪几个标量字段）、
    /// 各处定义的字节内容（只读段上的读——那里的字节运行时不会变，读到的就是编译期常量；按排列广播的立即数）。
    /// 做法：这颗局部的每一次使用都是这样一条整颗存储（切法相同）、每一次赋值都说得出每一片是什么时，把它按片拆成几颗局部——
    /// 赋值各拆成几句，存储换成逐字段赋值。常量按字段的类型读（int 是整数、float 是 IEEE 位型、枚举是成员），不看位型「像不像」。
    /// 有一处说不出就整颗不动。放在降层刚出来的地方：语句与指令还一一对应，汇合的各路都还是对同一颗局部的赋值。
    /// </summary>
    private static class OriginRegisterPieceLander
    {
        private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

        /// <summary>一片：在那颗值里的位移、字节数、落在哪个字段上。</summary>
        private sealed record Piece(int Offset, int Width, InstanceFieldBinding Field);

        /// <summary>一条整颗存储：在哪一块第几句、写到哪个对象上、切成哪几片。</summary>
        private sealed record Store(int Block, int Index, SemanticExpression Receiver, ImmutableArray<Piece> Pieces);

        public static (SemanticMethod Method, int Landed) Apply(SemanticMethod method, IInstanceFieldLookup? lookup, IConstantMemoryReader? memory)
        {
            ArgumentNullException.ThrowIfNull(method);
            if (lookup is null
                || OriginScope.Current is not { } facts
                || OriginScope.CurrentTypes is not { } types
                || !method.Blocks.SelectMany(block => block.Statements).Any(IsWholeStore))
            {
                return (method, 0);
            }

            var context = method.Method.DeclaringType;
            var stores = new Dictionary<int, List<Store>>();
            var assignments = new Dictionary<int, List<(int Block, int Index)>>();
            var reads = new Dictionary<int, int>();
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    IEnumerable<SemanticExpression> read;
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var assigned })
                    {
                        Add(assignments, target.Id, (block.Id, index));
                        read = SemanticExpressionWalk.All(assigned);
                    }
                    else
                    {
                        read = SemanticExpressionWalk.All(statement);
                    }

                    foreach (var node in read)
                    {
                        if (node is SemanticExpression.Local used)
                        {
                            reads[used.Id] = reads.GetValueOrDefault(used.Id) + 1;
                        }
                    }

                    if (IsWholeStore(statement)
                        && statement is SemanticStatement.StoreIntrinsic { Arguments: [SemanticExpression.Local carrier, ..] } store
                        && Layout(store, facts, types, lookup, context) is var (receiver, pieces))
                    {
                        Add(stores, carrier.Id, new Store(block.Id, index, receiver, pieces));
                    }
                }
            }

            var blocks = method.Blocks.ToDictionary(block => block.Id);
            var replaced = new Dictionary<(int Block, int Index), ImmutableArray<SemanticStatement>>();
            var next = HfaReturnUseFolding.NextLocalId(method);
            var landed = 0;
            foreach (var (id, uses) in stores.OrderBy(pair => pair.Key))
            {
                // 每一次使用都是一条整颗存储（存储那一句里它只出现一次：当值），切法都一样；至少有一次赋值。
                if (reads.GetValueOrDefault(id) != uses.Count
                    || !assignments.TryGetValue(id, out var defined)
                    || uses.Any(use => !SameCut(use.Pieces, uses[0].Pieces)))
                {
                    continue;
                }

                var cut = uses[0].Pieces;
                var total = cut[^1].Offset + cut[^1].Width;
                var carrier = (SemanticExpression.Local)((SemanticStatement.StoreIntrinsic)blocks[uses[0].Block].Statements[uses[0].Index]).Arguments[0];
                var locals = cut
                    .Select((piece, order) => new SemanticExpression.Local(next + order, piece.Field.Key.Name, piece.Field.Type, carrier.Evidence))
                    .ToImmutableArray();
                var rewritten = new Dictionary<(int Block, int Index), ImmutableArray<SemanticStatement>>();
                var complete = true;
                foreach (var (block, index) in defined)
                {
                    var assign = (SemanticStatement.Assign)blocks[block].Statements[index];
                    if (Slices(Undefined(assign.Value), cut, total, facts, lookup, memory, context) is not { } values)
                    {
                        complete = false;
                        break;
                    }

                    rewritten[(block, index)] = [.. values.Select((value, order) => (SemanticStatement)new SemanticStatement.Assign(locals[order], value, assign.Evidence))];
                }

                if (!complete)
                {
                    if (s_trace)
                    {
                        Console.Error.WriteLine($"[origin-pieces?] {method.Method.Name} {carrier.PreferredName}#{id}：{uses.Count} 条整颗存储（{string.Join("+", cut.Select(piece => piece.Field.Key.Name))}），有一处赋值说不出各片是什么");
                    }

                    continue;
                }

                foreach (var use in uses)
                {
                    var store = blocks[use.Block].Statements[use.Index];
                    rewritten[(use.Block, use.Index)] =
                    [
                        .. use.Pieces.Select((piece, order) => (SemanticStatement)new SemanticStatement.Assign(
                            new SemanticExpression.Field(piece.Field.Key, use.Receiver, false, piece.Field.Type, store.Evidence),
                            locals[order],
                            store.Evidence))
                    ];
                }

                foreach (var (at, statements) in rewritten)
                {
                    replaced[at] = statements;
                }

                next += cut.Length;
                landed++;
                if (s_trace)
                {
                    Console.Error.WriteLine($"[origin-pieces] {method.Method.Name} {carrier.PreferredName}#{id} 按 {string.Join(" + ", cut.Select(piece => $"{piece.Field.Key.Name}:{piece.Width}"))} 拆开：{defined.Count} 处赋值、{uses.Count} 条存储");
                }
            }

            if (landed == 0)
            {
                return (method, 0);
            }

            // 赋进来的是另一颗局部、而那颗局部每一次赋的都是「没有定义」的占位（被调用破坏的寄存器经汇合抄过来）：它也没有定义。
            SemanticExpression Undefined(SemanticExpression value) =>
                value is SemanticExpression.Local copied
                && assignments.TryGetValue(copied.Id, out var sources)
                && sources.Select(at => ((SemanticStatement.Assign)blocks[at.Block].Statements[at.Index]).Value).ToList() is { Count: > 0 } origins
                && origins.All(origin => origin is SemanticExpression.Unknown)
                    ? origins[0]
                    : value;

            var result = new List<SemanticBlock>(method.Blocks.Count);
            foreach (var block in method.Blocks)
            {
                if (!Enumerable.Range(0, block.Statements.Length).Any(index => replaced.ContainsKey((block.Id, index))))
                {
                    result.Add(block);
                    continue;
                }

                var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (replaced.TryGetValue((block.Id, index), out var instead))
                    {
                        statements.AddRange(instead);
                    }
                    else
                    {
                        statements.Add(block.Statements[index]);
                    }
                }

                result.Add(block with { Statements = statements.ToImmutable() });
            }

            return (SemanticReachability.WithBlocks(method, result), landed);

            static void Add<T>(Dictionary<int, List<T>> map, int key, T item)
            {
                if (!map.TryGetValue(key, out var list))
                {
                    map[key] = list = [];
                }

                list.Add(item);
            }
        }

        /// <summary>一条指令把一颗局部整颗写进内存（降层记了值的个数是 1、宽度至少 2 字节）。</summary>
        private static bool IsWholeStore(SemanticStatement statement) =>
            statement is SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                ValueCount: 1,
                AccessWidth: >= 2,
                Arguments: [SemanticExpression.Local, _, ..]
            };

        private static bool SameCut(ImmutableArray<Piece> left, ImmutableArray<Piece> right) =>
            left.Length == right.Length
            && left.Zip(right).All(pair => pair.First.Offset == pair.Second.Offset
                && pair.First.Width == pair.Second.Width
                && TypeConstraintShape.Same(pair.First.Field.Type, pair.Second.Field.Type));

        /// <summary>
        /// 这条存储写的那段字节正好是某个对象上连着的几个标量字段（至少两个，中间没有空档，首尾对齐）：对象的写法与切法。
        /// 对象是入口时就有名字的（this / 形参），或者存储的基址实参本身就是它。
        /// </summary>
        private static (SemanticExpression Receiver, ImmutableArray<Piece> Pieces)? Layout(
            SemanticStatement.StoreIntrinsic store,
            OriginFacts facts,
            OriginTypes types,
            IInstanceFieldLookup lookup,
            TypeKey context)
        {
            if (UnifiedMemoryFacts.OriginSemanticFrame.StoreOperation(facts, store) is not { } operation
                || facts.SiteOfOperation(operation) is not { Values.Length: 1 } site
                || site.Size != store.AccessWidth
                || facts.Classify(types.Through(site.Address)) is not { Kind: AddressKind.Rooted, Base: var root, Offset: var start }
                || types.TypeOf(root).Object is not { } owner
                || lookup.IsValueType(owner, context) is not false)
            {
                return null;
            }

            var addressIndex = store.KnownAddressStart is { } known && known > 0 && known < store.Arguments.Length
                ? known
                : 1;
            var pointerSize = (lookup as IAbiLayoutClassifier)?.PointerSize is > 0 and var abiPtr
                ? abiPtr
                : TargetAbiDescriptor.For(facts.Method.Abi).PointerSize;
            var receiver = root.Kind == OriginRootKind.Entry
                ? OriginScope.EntryExpression(root.Value)
                : store.Arguments[addressIndex] is var named
                  && OriginScope.FormOf(named) is { } form
                  && form.TrySingleRoot(out var held, out var moved)
                  && moved == 0
                  && held == root
                    ? named
                    : null;
            if (receiver is null)
            {
                return null;
            }

            var pieces = ImmutableArray.CreateBuilder<Piece>();
            var cursor = start;
            var end = start + site.Size;
            while (cursor < end)
            {
                if (lookup.FindInstanceField(owner, cursor, context) is not { } field
                    || ScalarWidth(field.Type, lookup, context, pointerSize) is not (> 0 and var width)
                    || cursor + width > end)
                {
                    return null;
                }

                pieces.Add(new Piece((int)(cursor - start), width, field));
                cursor += width;
            }

            return pieces.Count >= 2 ? (receiver, pieces.ToImmutable()) : null;
        }

        /// <summary>
        /// 标量字段占几个字节：整数 / 浮点 / 枚举 / 引用按类型；写成值类型键的基元与枚举（布局只有一个 <c>value__</c>）按体积——
        /// 认法是「这几个字节按它的类型解得成一颗字面量」（<see cref="ValueImageDecoding.Literal"/>）。结构体不是标量。
        /// </summary>
        private static int? ScalarWidth(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context, int pointerSize = 8) =>
            UnifiedMemoryFacts.Width(type, pointerSize)
            ?? (type is TypeConstraint.ManagedValue { Type: { } key }
                && lookup.UnboxedInstanceSize(key, context) is > 0 and <= 8 and var size
                && ValueImageDecoding.Literal(type, new byte[size], lookup, context, EvidenceSet.Empty) is not null
                    ? size
                    : null);

        /// <summary>赋进来的这颗值按 <paramref name="cut"/> 切出来的各片；有一片说不出为空。</summary>
        private static ImmutableArray<SemanticExpression>? Slices(
            SemanticExpression value,
            ImmutableArray<Piece> cut,
            int total,
            OriginFacts facts,
            IInstanceFieldLookup lookup,
            IConstantMemoryReader? memory,
            TypeKey context)
        {
            // 没有定义的值（入口时寄存器里的残值、被调用破坏的）：各片也没有定义。这种赋值只在到不了那条存储的路上。
            if (value is SemanticExpression.Unknown undefined)
            {
                return [.. cut.Select(piece => (SemanticExpression)(undefined with { Type = piece.Field.Type }))];
            }

            if (Image(value, total, facts, memory) is not { } image)
            {
                return null;
            }

            var slices = ImmutableArray.CreateBuilder<SemanticExpression>(cut.Length);
            foreach (var piece in cut)
            {
                if (ValueImageDecoding.Literal(piece.Field.Type, image.AsSpan(piece.Offset, piece.Width), lookup, context, value.Evidence) is not { } literal)
                {
                    return null;
                }

                slices.Add(literal);
            }

            return slices.MoveToImmutable();
        }

        /// <summary>
        /// 这颗值的前 <paramref name="total"/> 个字节是编译期就定下的：只读段上的读（地址按来源是镜像里的常数地址，那一段不可写），
        /// 或立即数 / 按排列广播的立即数。
        /// </summary>
        private static byte[]? Image(SemanticExpression value, int total, OriginFacts facts, IConstantMemoryReader? memory)
        {
            if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" }
                && memory is not null
                && OriginScope.FormOf(value) is { } form
                && form.TrySingleRoot(out var root, out var offset)
                && offset == 0
                && root.Kind == OriginRootKind.Memory
                && facts.LoadOf(root.Value) is { Values.Length: 1 } site
                && site.Size >= total
                && facts.Classify(site.Address) is { Kind: AddressKind.Image, Offset: var address }
                && memory.IsReadOnly(unchecked((ulong)address), total)
                && memory.TryRead(unchecked((ulong)address), total, out var data)
                && data.Length >= total)
            {
                return data;
            }

            return ValueImageDecoding.TryImage(value, out var image, out var defined) && defined >= total && image.Length >= total ? image : null;
        }
    }

    /// <summary>
    /// 经内存返回的结果缓冲提升成一颗有类型的局部（docs/ORIGIN_ENGINE.md §8，帧对象的第一类）。
    ///
    /// 事实全来自帧模型：一段帧 <c>[入口 sp + o, + n)</c> 上的每一次定义都是「x8 指着它、返回类型经内存返回、大小正好 n」的调用写的结果
    /// （几次调用——几条臂各调一次——只要返回类型相同就是同一颗变量）；没有别的写；它的地址除了给这些调用当 x8 之外没有交给任何人；
    /// 落在这段里的每一次读，读之前到达的定义全是这些调用的结果。那么这段帧就是一颗类型为返回类型的变量 V：
    /// 调用写成 <c>V = f(…)</c>，读写成 V 上那个位移的字段（对不上字段的留成 <c>load(V, 位移)</c>，交给后面的字段折叠按布局解）。
    ///
    /// 与旧的帧变量恢复（UnifiedMemoryFacts）用同一种产物写法（<c>slot = f(…)</c>、<c>load(slot, o − start)</c>、带栈格变量记号的局部），
    /// 差别在依据：那边从语义层的写法收集证据（调用上记着的 sret 地址、整颗读写），一条成对读同时读了缓冲的末 8 字节和紧挨着的保存寄存器
    /// （<c>ldp x8, x30, [sp, #0x18]</c>）就认不成整颗的读；调用的目标在它跑的时候还没解出也不行。这里按字节、按路径问，哪条指令几个字节各算各的，
    /// 调用的返回类型取当前语义层已经解出来的（接口 / 虚分派在机器层解不出目标）。排在帧变量恢复之前：它只见剩下的。
    /// </summary>
    private static class OriginResultBufferPromoter
    {
        private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

        public static (SemanticMethod Method, int Promoted) Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
        {
            ArgumentNullException.ThrowIfNull(method);
            if (lookup is null || OriginScope.Current is not { } facts || OriginScope.CurrentTypes is not { } types)
            {
                return (method, 0);
            }

            // 语义层的调用语句（`f(…);`、`t = f(…);`）按调用指令索引；返回类型取语义层现在知道的（闭合实例优先）。
            var sites = new Dictionary<SsaOperation, List<(int Block, int Index, SemanticExpression.Call Call)>>(ReferenceEqualityComparer.Instance);
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var call = block.Statements[index] switch
                    {
                        SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Call value } => value,
                        SemanticStatement.Expression { Value: SemanticExpression.Call value } => value,
                        _ => null
                    };
                    if (call is not null)
                    {
                        // 接口派发 / 快慢路径合并后的单条语义调用在证据中携带多条互斥的机器调用指令（快路径 blr + 慢路径 blr），
                        // 它们共享同一个 x8 结果缓冲与同一个返回类型，必须全部登记到 sites 中。
                        foreach (var operation in facts.CallsIn(call.Evidence))
                        {
                            (sites.TryGetValue(operation, out var list) ? list : sites[operation] = []).Add((block.Id, index, call));
                        }
                    }
                }
            }

            var returns = new Dictionary<SsaOperation, TypeConstraint.ManagedValue>(ReferenceEqualityComparer.Instance);
            foreach (var (operation, list) in sites)
            {
                var type = Returned(list[0].Call);
                if (type is null)
                {
                    continue;
                }

                var agreed = type;
                var ok = true;
                for (var index = 1; index < list.Count; index++)
                {
                    if (Returned(list[index].Call) is not { } other || !TryMergeReturnType(agreed, other, out agreed))
                    {
                        ok = false;
                        break;
                    }
                }

                if (ok)
                {
                    returns[operation] = agreed;
                }
            }

            // 拆尾拷贝（TailUnmerging）把同一个物理 blr 抄成原指令 + (序号 << 48 | 原地址) 多份；
            // 接口 / 虚派发折叠把快慢路径合并成一条语义调用后，被折叠掉的那份拷贝仍在机器 SSA（facts）里对着同一 x8 缓冲写结果，
            // 若不并入 returns，IsOnlyAResultBuffer 会把那份已折叠的同源拷贝当成组外写入而整段放弃。
            var byOriginalAddress = new Dictionary<ulong, TypeConstraint.ManagedValue?>();
            foreach (var (operation, type) in returns)
            {
                if (OriginFacts.CallAddress(operation) is not { } address)
                {
                    continue;
                }

                var physical = Disassembly.TailUnmerging.OriginalAddress(address);
                if (!byOriginalAddress.TryGetValue(physical, out var seen))
                {
                    byOriginalAddress[physical] = type;
                }
                else if (seen is not null && TryMergeReturnType(seen, type, out var merged))
                {
                    byOriginalAddress[physical] = merged;
                }
                else
                {
                    byOriginalAddress[physical] = null;
                }
            }

            foreach (var block in facts.Method.Blocks.Values)
            {
                foreach (var operation in block.Operations)
                {
                    if (operation.Opcode is not MachineOpcode.Call
                        || returns.ContainsKey(operation)
                        || sites.ContainsKey(operation)
                        || OriginFacts.CallAddress(operation) is not { } address)
                    {
                        continue;
                    }

                    var physical = Disassembly.TailUnmerging.OriginalAddress(address);
                    if (byOriginalAddress.TryGetValue(physical, out var agreed) && agreed is not null)
                    {
                        returns[operation] = agreed;
                    }
                }
            }

            // 候选对象：x8 里正好是帧地址、返回类型经内存返回的调用，按（位移, 大小）归组；同一段上类型不一的不要。
            var objects = new Dictionary<(long Start, int Size), (TypeConstraint.ManagedValue Type, List<SsaOperation> Calls)?>();
            foreach (var (operation, type) in returns)
            {
                if (types.IndirectReturnSize(type) is not { } size
                    || CallSlots.Registers(operation) is not { } slots
                    || Array.IndexOf(slots, "x8") is not (>= 0 and var result)
                    || result >= operation.Inputs.Length
                    || FrameOffset(facts, operation.Inputs[result]) is not { } start)
                {
                    continue;
                }

                if (!objects.TryGetValue((start, size), out var known))
                {
                    objects[(start, size)] = (type, [operation]);
                }
                else if (known is var (seen, calls) && TryMergeReturnType(seen, type, out var merged))
                {
                    calls.Add(operation);
                    if (!ReferenceEquals(merged, seen))
                    {
                        objects[(start, size)] = (merged, calls);
                    }
                }
                else
                {
                    objects[(start, size)] = null;
                }
            }

            var candidates = objects
                .Where(pair => pair.Value is not null)
                .Select(pair => (pair.Key.Start, End: pair.Key.Start + pair.Key.Size, pair.Value!.Value.Type, pair.Value.Value.Calls))
                .Where(candidate => !objects.Keys.Any(other => (other.Start, other.Start + other.Size) != (candidate.Start, candidate.End)
                    && other.Start < candidate.End
                    && candidate.Start < other.Start + other.Size))
                .ToList();
            if (candidates.Count == 0)
            {
                return (method, 0);
            }

            var frame = UnifiedMemoryFacts.OriginSemanticFrame.For(facts, types, method);
            if (!frame.IsUsable)
            {
                return (method, 0);
            }

            var nodes = new OriginFrameNodes(facts, method, frame);
            var promoted = 0;
            var rewritten = 0;
            var result0 = method;
            var next = HfaReturnUseFolding.NextLocalId(method);
            foreach (var candidate in candidates.OrderBy(candidate => candidate.Start))
            {
                var group = candidate.Calls.ToHashSet<SsaOperation>(ReferenceEqualityComparer.Instance);
                if (!IsOnlyAResultBuffer(facts, types, frame, candidate.Start, candidate.End, group))
                {
                    continue;
                }

                // 分网：一次读看得到其中几次调用的结果，那几次调用写的就是同一颗变量；彼此没有读连着的各是各的变量
                //（同一段缓冲先后装过几颗不相干的值——每次 `list[i]` 各调一次、各用各的）。
                var webs = new Webs(candidate.Calls);
                foreach (var site in facts.Sites)
                {
                    if (site.IsStore || frame.AccessOf(site.Operation) is not { } lanes)
                    {
                        continue;
                    }

                    foreach (var (start, end) in lanes)
                    {
                        if (start < candidate.End && end > candidate.Start)
                        {
                            webs.Join(Writers(frame, site.Operation, Math.Max(start, candidate.Start), Math.Min(end, candidate.End), group));
                        }
                    }
                }

                // 先看一遍：每次调用的语句有没有接结果的局部、局部各被赋值几次、每处读归得到哪张网。
                // 有一处读对不回读指令（旧趟挪过位置、证据只剩写指令的），它看到的是哪一次调用就说不出：这一段就不分网，整段一颗变量。
                var assigned = new Dictionary<int, int>();
                var carriers = new Dictionary<SsaOperation, SemanticExpression.Local?>(ReferenceEqualityComparer.Instance);
                foreach (var statement in result0.Blocks.SelectMany(block => block.Statements))
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                    {
                        assigned[target.Id] = assigned.GetValueOrDefault(target.Id) + 1;
                    }

                    if (Defining(statement) is { } call)
                    {
                        var matchingWriters = facts.CallsIn(call.Evidence).Where(group.Contains).ToList();
                        if (matchingWriters.Count > 0)
                        {
                            webs.Join(matchingWriters);
                            var carrier = statement is SemanticStatement.Assign { Target: SemanticExpression.Local localCarrier } ? localCarrier : null;
                            foreach (var writer in matchingWriters)
                            {
                                carriers[writer] = carriers.ContainsKey(writer) ? null : carrier;
                            }
                        }
                    }

                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" } load
                            && Locate(facts, nodes, load) is var (start, end, position)
                            && start >= candidate.Start
                            && end <= candidate.End
                            && (position is null || webs.Of(Writers(frame, position, start, end, group)) is null))
                        {
                            webs.JoinAll();
                        }
                    }
                }

                var variables = new Dictionary<int, SemanticExpression.Local>();
                var reused = new HashSet<int>();
                SemanticExpression.Local VariableOf(int web)
                {
                    if (variables.TryGetValue(web, out var known))
                    {
                        return known;
                    }

                    // 网里的调用（跳过已被派发折叠消掉的拆尾同源拷贝）全部对应同一条「局部 = 调用」语义语句、
                    // 那颗局部只在这里赋值、类型就是返回类型：那颗局部就是这颗变量，语句不用动。
                    var semanticMembers = webs.Members(web).Where(carriers.ContainsKey).ToList();
                    if (semanticMembers.Count > 0
                        && carriers.GetValueOrDefault(semanticMembers[0]) is { Type: TypeConstraint.ManagedValue held } carrier
                        && semanticMembers.All(member => carriers.GetValueOrDefault(member) is { } other && other.Id == carrier.Id)
                        && assigned.GetValueOrDefault(carrier.Id) == 1
                        && TryMergeReturnType(held, candidate.Type, out _))
                    {
                        reused.Add(web);
                        return variables[web] = carrier;
                    }

                    return variables[web] = new SemanticExpression.Local(
                        next++,
                        null,
                        candidate.Type,
                        candidate.Type.Evidence.Add(new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, UnifiedMemoryFacts.FrameVariableRule, "栈格变量")));
                }

                SemanticExpression.Local? VariableAt(SsaOperation? position, long start, long end) =>
                    webs.Single is { } whole
                        ? VariableOf(whole)
                        : position is not null && webs.Of(Writers(frame, position, start, end, group)) is { } web ? VariableOf(web) : null;

                AccessPathResolver? resolver = null;
                var blocks = new List<SemanticBlock>(result0.Blocks.Count);
                var reads = 0;
                // 交给按值形参的那份拷贝（调用指令 → 拷贝所在的帧段）：实参换成变量之后，只为它写的那几条存储就没人读了。
                var copies = new List<(SsaOperation Consumer, long Start, long End)>();
                foreach (var block in result0.Blocks)
                {
                    var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                    for (var index = 0; index < block.Statements.Length; index++)
                    {
                        var statement = block.Statements[index];
                        // 这一句是写这段缓冲的那次调用：结果交给变量（原来接结果的局部照旧拿到值）。
                        if (Defining(statement) is { } defining
                            && facts.CallsIn(defining.Evidence).Where(group.Contains).ToList() is { Count: > 0 } definingWriters)
                        {
                            var web = webs.Of(definingWriters)!.Value;
                            var variable = VariableOf(web);
                            if (reused.Contains(web))
                            {
                                statements.Add(statement);
                                continue;
                            }

                            statements.Add(new SemanticStatement.Assign(variable, defining with { StructureReturn = null }, statement.Evidence));
                            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local carrier })
                            {
                                statements.Add(new SemanticStatement.Assign(carrier, variable, statement.Evidence));
                            }

                            continue;
                        }

                        // 落在这段里的读：换成变量上那个位移的访问。读看到的是哪张网的结果，就是哪颗变量（结点对回的读指令那一刻到达的定义）；
                        // 那张网的每一次写都已经是对变量的赋值，变量与那段帧在这次读的时候同值——只看结点自己读的是哪几个字节
                        //（地址线性形 + 宽度；成对读的一路按那条指令的第几个输出）。按写法记替换（改写自底向上重建结点）。
                        Dictionary<string, SemanticExpression>? replacements = null;
                        HashSet<SemanticExpression>? covered = null;
                        foreach (var expression in SemanticExpressionWalk.All(statement))
                        {
                            if (covered?.Contains(expression) == true
                                || expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" } load
                                || Locate(facts, nodes, load) is not var (start, end, position)
                                || start < candidate.Start
                                || end > candidate.End
                                || VariableAt(position, start, end) is not { } variable)
                            {
                                continue;
                            }

                            resolver ??= new AccessPathResolver(lookup, method.Method.DeclaringType);
                            (replacements ??= new Dictionary<string, SemanticExpression>(StringComparer.Ordinal))[SemanticDump.Expression(load)] =
                                Access(variable, candidate.Type, start - candidate.Start, (int)(end - start), candidate.End - candidate.Start, load, resolver, method);
                            (covered ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance)).UnionWith(SemanticExpressionWalk.All(load));
                            reads++;
                        }

                        if (replacements is not null)
                        {
                            var table = replacements;
                            statement = SemanticExpressionMap.Map(statement, expression =>
                                expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" }
                                && table.TryGetValue(SemanticDump.Expression(expression), out var replacement)
                                    ? replacement
                                    : expression);
                        }

                        // `x8 = 令牌`：成对读的第 0 路。
                        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local source } copy
                            && nodes.FirstLane(target, source) is var (laneAt, low, high)
                            && low >= candidate.Start
                            && high <= candidate.End
                            && VariableAt(laneAt, low, high) is { } laneOf)
                        {
                            resolver ??= new AccessPathResolver(lookup, method.Method.DeclaringType);
                            statement = copy with
                            {
                                Value = Access(laneOf, candidate.Type, low - candidate.Start, (int)(high - low), candidate.End - candidate.Start, null, resolver, method)
                            };
                            reads++;
                        }

                        // 把这颗值的一份帧上拷贝的地址交给按指针取值的调用（字段写 helper：`this.f = *src`，语义层写成「值类型目标 = 帧地址」）：
                        // 调用那一刻那段帧是变量的逐字节拷贝（每一路唯一到达的存储存的正是从结果缓冲同一位移读出来的值，读之后到调用之前
                        // 结果缓冲没被再写过）→ 取到的就是变量。
                        if (statement is SemanticStatement.Assign { Target: { Type: TypeConstraint.ManagedValue copied } destination, Value: var pointer } taken
                            && destination is not SemanticExpression.Local
                            && TryMergeReturnType(copied, candidate.Type, out _)
                            && OriginScope.FormOf(pointer) is { } pointed
                            && facts.Classify(pointed) is { Kind: AddressKind.Frame, Offset: var copyAt }
                            && facts.CallsIn(statement.Evidence.Union(pointer.Evidence)) is [var consumer]
                            && consumer.Inputs.Any(input => FrameOffset(facts, input) == copyAt)
                            && CopyOf(facts, frame, consumer, copyAt, candidate.Start, candidate.End - candidate.Start, candidate.Start, candidate.End, group) is { } origin
                            && VariableAt(origin, candidate.Start, candidate.End) is { } whole)
                        {
                            statement = taken with { Value = whole };
                            reads++;
                        }
                        else if (s_trace
                            && statement is SemanticStatement.Assign { Target: { Type: TypeConstraint.ManagedValue } missedTarget, Value: var missed }
                            && missedTarget is not SemanticExpression.Local
                            && OriginScope.FormOf(missed) is { } missedForm
                            && facts.Classify(missedForm) is { Kind: AddressKind.Frame, Offset: var missedAt })
                        {
                            var consumers = facts.CallsIn(statement.Evidence.Union(missed.Evidence));
                            foreach (var machine in facts.Method.Blocks.Values.SelectMany(item => item.Operations))
                            {
                                if (machine.Opcode is MachineOpcode.Call && frame.Explain(machine) is { } why && (why.Contains("流出") || why.Contains("整段")))
                                {
                                    Console.Error.WriteLine($"[origin-result-buffer?]   调用@0x{OriginFacts.CallAddress(machine) ?? 0:X}{(frame.IsRetainedBefore(machine) ? " 已流出" : string.Empty)} {why}");
                                }
                            }

                            Console.Error.WriteLine(
                                $"[origin-result-buffer?] 按指针取值没认成变量：{SemanticDump.Statement(statement)} 地址=帧{missedAt:+#;-#;+0} 调用指令={consumers.Count}"
                                + (consumers is [var only]
                                    ? $" 传了这个地址={only.Inputs.Any(input => FrameOffset(facts, input) == missedAt)} 逐跳={Hops(facts, frame, only, missedAt)}"
                                    : string.Empty));
                        }

                        // 按值传的大结构体（AAPCS64：调用方在帧上放一份拷贝、把拷贝的地址交给被调方，被调方只读）：调用那一刻那份拷贝是变量
                        //（或它里面一颗同样大小的值类型字段）的逐字节拷贝，形参的类型就是那颗值的类型 → 实参就是那颗值。
                        statement = SemanticExpressionMap.Map(statement, expression =>
                        {
                            if (expression is not SemanticExpression.Call { Arguments.IsDefaultOrEmpty: false } call
                                || call.ParameterTypes.IsDefault
                                || call.ParameterTypes.Length != call.Arguments.Length
                                || facts.CallsIn(call.Evidence) is not [var consumer])
                            {
                                return expression;
                            }

                            var arguments = call.Arguments;
                            for (var position = 0; position < arguments.Length; position++)
                            {
                                if (OriginScope.FormOf(arguments[position]) is not { } form
                                    || facts.Classify(form) is not { Kind: AddressKind.Frame, Offset: var copyAt }
                                    || copyAt < candidate.End && copyAt >= candidate.Start)
                                {
                                    continue;
                                }

                                if (call.ParameterTypes[position] is not TypeConstraint.ManagedValue parameter
                                    || frame.EffectAt(consumer, copyAt) is not (FrameCallEffect.Reads, var bytes)
                                    || Origin(facts, frame, consumer, copyAt, candidate.Start, candidate.End, group, 0) is not var (_, from, _)
                                    || CopyOf(facts, frame, consumer, copyAt, from, bytes, candidate.Start, candidate.End, group) is not { } origin
                                    || VariableAt(origin, from, from + bytes) is not { } variable)
                                {
                                    if (s_trace && call.ParameterTypes[position] is TypeConstraint.ManagedValue)
                                    {
                                        Console.Error.WriteLine(
                                            $"[origin-result-buffer?] 按值实参没认成变量：{call.DisplayName} 第 {position} 个实参=帧{copyAt:+#;-#;+0} 形参={SemanticDump.Type(call.ParameterTypes[position])}"
                                            + $" 效果={(frame.EffectAt(consumer, copyAt) is { } effect ? $"{effect.Effect}/{effect.Size}" : frame.Explain(consumer) ?? "?")} 逐跳={Hops(facts, frame, consumer, copyAt)}");
                                    }

                                    continue;
                                }

                                resolver ??= new AccessPathResolver(lookup, method.Method.DeclaringType);
                                if (ValueAt(variable, candidate.Type, from - candidate.Start, bytes, candidate.End - candidate.Start, parameter, arguments[position].Evidence, resolver, lookup, method.Method.DeclaringType) is not { } value)
                                {
                                    continue;
                                }

                                arguments = arguments.SetItem(position, value);
                                copies.Add((consumer, copyAt, copyAt + bytes));
                                reads++;
                            }

                            return arguments == call.Arguments ? expression : call with { Arguments = arguments };
                        });

                        statements.Add(statement);
                    }

                    blocks.Add(block with { Statements = statements.ToImmutable() });
                }

                if (copies.Count > 0)
                {
                    // 只为那份拷贝写的存储：它写的字节全落在拷贝里，能读到它的只有已经改成拿变量的那几次调用。
                    blocks = [.. blocks.Select(block => block with
                    {
                        Statements = [.. block.Statements.Where(statement =>
                            !(UnifiedMemoryFacts.OriginSemanticFrame.StoreOperation(facts, statement) is { } store
                                && frame.AccessOf(store) is { Count: > 0 } lanes
                                && frame.ReadersOf(store) is { Count: > 0 } readers
                                && readers.All(reader => copies.Any(copy => ReferenceEquals(copy.Consumer, reader)
                                    && lanes.All(lane => lane.Start >= copy.Start && lane.End <= copy.End)))))]
                    })];
                }

                result0 = SemanticReachability.WithBlocks(result0, blocks);
                promoted++;
                rewritten += reads;
            }

            if (promoted > 0 && s_trace)
            {
                Console.Error.WriteLine($"[origin-result-buffer] {method.Method} objects={promoted} reads={rewritten}");
            }

            return (promoted > 0 ? result0 : method, promoted);
        }

        /// <summary>语句级的调用：<c>f(…);</c>、<c>t = f(…);</c>。</summary>
        private static SemanticExpression.Call? Defining(SemanticStatement statement) =>
            statement switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Call value } => value,
                SemanticStatement.Expression { Value: SemanticExpression.Call value } => value,
                _ => null
            };

        /// <summary><paramref name="position"/> 执行之前，这段字节上到达的结果是这组调用里的哪几次写的（别的定义不算）。</summary>
        private static List<SsaOperation> Writers(FrameContents frame, SsaOperation position, long start, long end, HashSet<SsaOperation> group) =>
            [.. frame.ReachingAt(position, start, end)
                .Where(definition => definition.Kind == FrameDefinitionKind.CallResult && definition.Operation is { } writer && group.Contains(writer))
                .Select(definition => definition.Operation!)];

        /// <summary>这组调用按「有读同时看得到」并成的网（并查集）。</summary>
        private sealed class Webs
        {
            private readonly List<SsaOperation> _calls;
            private readonly int[] _parent;

            public Webs(List<SsaOperation> calls)
            {
                _calls = calls;
                _parent = [.. Enumerable.Range(0, calls.Count)];
            }

            /// <summary>只有一张网时它的编号。</summary>
            public int? Single
            {
                get
                {
                    var root = Find(0);
                    for (var index = 1; index < _parent.Length; index++)
                    {
                        if (Find(index) != root)
                        {
                            return null;
                        }
                    }

                    return root;
                }
            }

            public void Join(List<SsaOperation> calls)
            {
                for (var index = 1; index < calls.Count; index++)
                {
                    _parent[Find(Index(calls[index]))] = Find(Index(calls[0]));
                }
            }

            public void JoinAll()
            {
                for (var index = 1; index < _parent.Length; index++)
                {
                    _parent[Find(index)] = Find(0);
                }
            }

            /// <summary>这几次调用所在的网（都在同一张里）；空、或分在几张里为空。</summary>
            public int? Of(List<SsaOperation> calls)
            {
                int? web = null;
                foreach (var call in calls)
                {
                    var root = Find(Index(call));
                    if (web is { } other && other != root)
                    {
                        return null;
                    }

                    web = root;
                }

                return web;
            }

            public List<SsaOperation> Members(int web) => [.. _calls.Where((_, index) => Find(index) == web)];

            private int Index(SsaOperation call) => _calls.FindIndex(item => ReferenceEquals(item, call));

            private int Find(int index)
            {
                while (_parent[index] != index)
                {
                    index = _parent[index] = _parent[_parent[index]];
                }

                return index;
            }
        }

        /// <summary>
        /// 读结点读的帧字节，和它对回的那条读指令（位置）：成对读的一路按那条指令的第几个输出；别的按结点自己的地址线性形与宽度
        ///（没记宽度的退回按证据对读指令）。对不回读指令的位置为空。
        /// </summary>
        private static (long Start, long End, SsaOperation? Position)? Locate(OriginFacts facts, OriginFrameNodes nodes, SemanticExpression.RuntimeIntrinsic load)
        {
            var read = nodes.Read(load);
            if (load.Name != "load.compound_part"
                && load.AccessWidth > 0
                && nodes.Address(load) is { } address
                && facts.Classify(address) is { Kind: AddressKind.Frame, Offset: var start })
            {
                return (start, start + load.AccessWidth, read?.Position);
            }

            return read is var (position, low, high) ? (low, high, position) : null;
        }

        /// <summary>
        /// 变量上 <c>[offset, offset + bytes)</c> 这颗类型为 <paramref name="wanted"/> 的值：整颗就是变量本身（类型相同）；
        /// 否则得正好是一颗同样大小、同样类型的值类型字段。对不上为空。
        /// </summary>
        private static SemanticExpression? ValueAt(
            SemanticExpression.Local variable,
            TypeConstraint.ManagedValue type,
            long offset,
            int bytes,
            long size,
            TypeConstraint.ManagedValue wanted,
            EvidenceSet evidence,
            AccessPathResolver resolver,
            IInstanceFieldLookup lookup,
            Model.TypeKey context)
        {
            if (offset == 0 && bytes == size)
            {
                return TryMergeReturnType(wanted, type, out _) ? variable : null;
            }

            var storage = variable with { Type = new TypeConstraint.ManagedByRef(type.Type, evidence) };
            resolver.AccessBytes = bytes;
            try
            {
                return resolver.Resolve(new Khymics.Decompiler.Semantics.LinearAddress(storage, [], offset), wanted, evidence, out _) is SemanticExpression.Field { Type: TypeConstraint.ManagedValue held } field
                    && TryMergeReturnType(held, wanted, out _)
                    && lookup.UnboxedInstanceSize(held.Type, context) == bytes
                        ? field with { Receiver = Rebase(field.Receiver, storage, variable) }
                        : null;
            }
            finally
            {
                resolver.AccessBytes = 0;
            }
        }

        /// <summary>
        /// 同一段 sret 缓冲上的两条返回臂在引用共享泛型代码里，可能一边已按宿主泛型视图写成 <c>UniTask&lt;T&gt;</c>
        /// （如 <c>runnerPromise.Task</c>），另一边在 <see cref="SharedGenericUseFolding"/> 之前仍是闭合占位
        /// <c>UniTask&lt;object&gt;</c>（如 <c>UniTask.FromResult&lt;object&gt;</c>）。
        /// 二者在 IL2CPP 引用共享 ABI 下布局与语义完全一致：按定义逐参数统一，并保留未擦除的类型形参 <c>T</c>。
        /// </summary>
        private static bool TryMergeReturnType(
            TypeConstraint.ManagedValue left,
            TypeConstraint.ManagedValue right,
            out TypeConstraint.ManagedValue merged)
        {
            if (TypeConstraintShape.Same(left, right))
            {
                merged = left;
                return true;
            }

            if (TryMergeSharedGenericKey(left.Type, right.Type, out var unified))
            {
                merged = new TypeConstraint.ManagedValue(unified, left.Evidence.Union(right.Evidence));
                return true;
            }

            merged = left;
            return false;
        }

        private static bool TryMergeSharedGenericKey(Model.TypeKey left, Model.TypeKey right, out Model.TypeKey merged)
        {
            if (Equals(left, right))
            {
                merged = left;
                return true;
            }

            if (IsSystemObject(left) && IsReferenceSharedTypeParameter(right))
            {
                merged = right;
                return true;
            }

            if (IsSystemObject(right) && IsReferenceSharedTypeParameter(left))
            {
                merged = left;
                return true;
            }

            if (!left.Arguments.IsDefaultOrEmpty
                && !right.Arguments.IsDefaultOrEmpty
                && left.Arguments.Length == right.Arguments.Length
                && Model.TypeKey.SameDefinition(left, right))
            {
                var builder = ImmutableArray.CreateBuilder<Model.TypeKey>(left.Arguments.Length);
                for (var index = 0; index < left.Arguments.Length; index++)
                {
                    if (!TryMergeSharedGenericKey(left.Arguments[index], right.Arguments[index], out var arg))
                    {
                        merged = left;
                        return false;
                    }

                    builder.Add(arg);
                }

                merged = left with { GenericArguments = builder.MoveToImmutable() };
                return true;
            }

            merged = left;
            return false;
        }

        private static bool IsSystemObject(Model.TypeKey type) =>
            type is { Namespace: "System", Name: "Object", Arguments.IsDefaultOrEmpty: true };

        private static bool IsReferenceSharedTypeParameter(Model.TypeKey type) =>
            FactDbSemanticAdapters.IsBareTypeParameter(type)
            && !FullySharedGenericAbi.IsFullySharedGenericType(type);

        /// <summary>调用返回的值类型（闭合实例优先）；不是值类型为空。</summary>
        private static TypeConstraint.ManagedValue? Returned(SemanticExpression.Call call) =>
            call.InstanceValueReturn is { } instance
                ? new TypeConstraint.ManagedValue(instance, call.Evidence)
                : call.Type as TypeConstraint.ManagedValue;

        private static long? FrameOffset(OriginFacts facts, SsaValueId value) =>
            facts.Method.Values.TryGetValue(value, out var described)
            && described.Width == 64
            && described.Constant is null
            && facts.Classify(facts.FormOf(value)) is { Kind: AddressKind.Frame, Offset: var offset }
                ? offset
                : null;

        /// <summary>这段字节在这个位置上到达的定义全是这组调用写的整颗结果。</summary>
        private static bool IsResultOf(FrameContents frame, SsaOperation position, long start, long end, long low, long high, HashSet<SsaOperation> group)
        {
            var reaching = frame.ReachingAt(position, start, end);
            return reaching.Count > 0
                && reaching.All(definition => definition.Kind == FrameDefinitionKind.CallResult
                    && definition.Operation is { } writer
                    && group.Contains(writer)
                    && definition.Start == low
                    && definition.End == high);
        }

        /// <summary>
        /// <paramref name="position"/> 执行之前，帧上从 <paramref name="source"/> 起的一段是结果缓冲 <c>[low, high)</c> 此刻内容的逐字节拷贝：
        /// 每一段唯一到达的定义是一条存储，存的值是从帧上读出来的——直接从结果缓冲同一位移、同样宽度读的，或从另一段同样成立的拷贝读的（一路抄过来，几跳都行）；
        /// 最源头那次读看到的全是这组调用的结果，并且从它到 <paramref name="position"/> 的任何路径上都没有再执行这组调用（结果缓冲没被再写，变量也没被再赋值）。
        /// 每一跳的存储支配下一跳的读、读支配下一条存储，所以源头的读之后各跳必然依次重做，拷贝里是它最后一次读到的内容。
        /// </summary>
        /// <remarks>
        /// 拷贝的可以是整颗结果，也可以是它里面的一段（<paramref name="from"/> 起 <paramref name="length"/> 字节——一颗值类型字段）。
        /// 成立时返回最源头的那次读（它看到的结果是哪几次调用写的，决定这是哪颗变量）；不成立为空。
        /// </remarks>
        private static SsaOperation? CopyOf(
            OriginFacts facts,
            FrameContents frame,
            SsaOperation position,
            long source,
            long from,
            long length,
            long low,
            long high,
            HashSet<SsaOperation> group)
        {
            SsaOperation? first = null;
            for (var at = 0L; at < length;)
            {
                if (Origin(facts, frame, position, source + at, low, high, group, 0) is not var (load, read, width)
                    || read != from + at
                    || at + width > length
                    || !NothingRewritesBetween(facts, load, position, group))
                {
                    return null;
                }

                first ??= load;
                at += width;
            }

            return first;
        }

        /// <summary>诊断：从这一段起沿拷贝一跳一跳往回追，每一跳看到什么。</summary>
        private static string Hops(OriginFacts facts, FrameContents frame, SsaOperation position, long start)
        {
            var parts = new List<string>();
            for (var depth = 0; depth < 6; depth++)
            {
                var reaching = frame.ReachingAt(position, start, start + 1);
                parts.Add($"[{start}]@0x{OriginFacts.CallAddress(position) ?? 0:X}←{string.Join("|", reaching.Select(definition => $"{definition.Kind}@0x{(definition.Operation is { } writer ? OriginFacts.CallAddress(writer) ?? 0 : 0):X}[{definition.Start},{definition.End})" + (definition.Value is { } stored ? "=" + facts.Describe(facts.FormOf(stored)) : string.Empty)))}");
                if (reaching is not [{ Kind: FrameDefinitionKind.Store, Value: { } value }]
                    || !facts.FormOf(value).TrySingleRoot(out var root, out _)
                    || root.Kind != OriginRootKind.Memory
                    || facts.LoadOf(root.Value) is not { } site
                    || facts.Classify(site.Address) is not { Kind: AddressKind.Frame, Offset: var loaded })
                {
                    break;
                }

                position = site.Operation;
                start = loaded + site.Values.IndexOf(root.Value) * (site.Size / site.Values.Length);
            }

            return string.Join(" ", parts);
        }

        /// <summary>
        /// 帧上从 <paramref name="start"/> 起的一段在 <paramref name="position"/> 处的内容沿拷贝追到结果缓冲：最源头那次读、它读的位移、这一段的宽度。
        /// 中间任何一跳不是「唯一到达的、范围正好的存储，存的是一次等宽的帧上的读」就追不到。
        /// </summary>
        private static (SsaOperation Load, long From, long Width)? Origin(
            OriginFacts facts,
            FrameContents frame,
            SsaOperation position,
            long start,
            long low,
            long high,
            HashSet<SsaOperation> group,
            int depth)
        {
            if (depth > 8
                || frame.ReachingAt(position, start, start + 1) is not [{ Kind: FrameDefinitionKind.Store, Value: { } value } stored]
                || stored.Start != start
                // 存进去的值就是一次读读出来的那颗（经寄存器抄来抄去、被提升成变量的溢出格转手都一样：线性形正好是那颗读出来的值）。
                || !facts.FormOf(value).TrySingleRoot(out var root, out var displacement)
                || displacement != 0
                || root.Kind != OriginRootKind.Memory
                || facts.LoadOf(root.Value) is not { IsStore: false, Size: > 0, Values.Length: > 0 } site
                || site.Size % site.Values.Length != 0
                || facts.Classify(site.Address) is not { Kind: AddressKind.Frame, Offset: var loaded }
                || site.Values.IndexOf(root.Value) is not (>= 0 and var lane))
            {
                return null;
            }

            var load = site.Operation;
            var width = site.Size / site.Values.Length;
            var from = loaded + (long)lane * width;
            if (width != stored.End - stored.Start)
            {
                return null;
            }

            if (from >= low && from + width <= high)
            {
                return IsResultOf(frame, load, from, from + width, low, high, group) ? (load, from, width) : null;
            }

            // 读的是另一段帧：它得是同样成立的拷贝（同宽）。
            return Origin(facts, frame, load, from, low, high, group, depth + 1) is var (origin, at, same) && same == width ? (origin, at, width) : null;
        }

        /// <summary>
        /// 从 <paramref name="from"/>（不含）走到 <paramref name="to"/> 的任何路径上都不经过 <paramref name="writers"/> 里的指令
        /// （再次走到 <paramref name="from"/> 的路径到此为止：拷贝会重做）。
        /// </summary>
        private static bool NothingRewritesBetween(OriginFacts facts, SsaOperation from, SsaOperation to, HashSet<SsaOperation> writers)
        {
            if (!facts.BlockOf(from, out var start))
            {
                return false;
            }

            var method = facts.Method;
            var pending = new Queue<(BlockId Block, int Index)>();
            var visited = new HashSet<BlockId>();
            var first = method.Blocks[start].Operations;
            pending.Enqueue((start, first.IndexOf(from) + 1));
            while (pending.TryDequeue(out var item))
            {
                var operations = method.Blocks[item.Block].Operations;
                var open = true;
                for (var index = item.Index; index < operations.Length; index++)
                {
                    var operation = operations[index];
                    if (ReferenceEquals(operation, to) || ReferenceEquals(operation, from))
                    {
                        open = false;
                        break;
                    }

                    if (writers.Contains(operation))
                    {
                        return false;
                    }
                }

                if (!open)
                {
                    continue;
                }

                var block = method.Blocks[item.Block];
                foreach (var successor in block.Successors.Concat(block.Edges.Where(edge => edge.Target is not null).Select(edge => edge.Target!.Value)))
                {
                    if (method.Blocks.ContainsKey(successor) && visited.Add(successor))
                    {
                        pending.Enqueue((successor, 0));
                    }
                }
            }

            return true;
        }

        /// <summary>
        /// 这段帧只当过结果缓冲：没有落在它上面的存储指令；机器码里每一次读，落在它里面的那几路到达的全是这组调用的结果（横跨边界的一路不行）；
        /// 指着它里面的地址只有两种用处——帧上读的地址、这组调用的 x8（被调方不读的寄存器里留着的不算交出去）。
        /// </summary>
        private static bool IsOnlyAResultBuffer(OriginFacts facts, OriginTypes types, FrameContents frame, long low, long high, HashSet<SsaOperation> group)
        {
            foreach (var site in facts.Sites)
            {
                if (facts.Classify(site.Address) is not { Kind: AddressKind.Frame, Offset: var offset })
                {
                    continue;
                }

                if (site.Size <= 0 || site.Values.Length == 0 || site.Size % site.Values.Length != 0)
                {
                    // 宽度说不清的帧访问：从它的地址往上都可能碰到。
                    if (offset < high)
                    {
                        return false;
                    }

                    continue;
                }

                var width = site.Size / site.Values.Length;
                for (var lane = 0; lane < site.Values.Length; lane++)
                {
                    var start = offset + (long)lane * width;
                    var end = start + width;
                    if (end <= low || start >= high)
                    {
                        continue;
                    }

                    if (site.IsStore || start < low || end > high || !IsResultOf(frame, site.Operation, start, end, low, high, group))
                    {
                        return false;
                    }
                }
            }

            var abi = TargetAbiDescriptor.For(facts.Method.Abi);
            var pointerSize = abi.PointerSize;
            foreach (var block in facts.Method.Blocks.Values)
            {
                foreach (var operation in block.Operations)
                {
                    var slots = operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall ? CallSlots.Registers(operation) : null;
                    for (var index = 0; index < operation.Inputs.Length; index++)
                    {
                        if (FrameOffset(facts, operation.Inputs[index]) is not { } address || address < low || address >= high)
                        {
                            continue;
                        }

                        switch (operation.Opcode)
                        {
                            case MachineOpcode.Call or MachineOpcode.TailCall:
                                if (types.IsNotPassed(operation, index)
                                    || (group.Contains(operation)
                                        && slots is not null
                                        && index < slots.Length
                                        && abi.DedicatedIndirectReturnRegister is { } indirectReg
                                        && string.Equals(slots[index], indirectReg, StringComparison.Ordinal)
                                        && address == low))
                                {
                                    continue;
                                }

                                return false;
                            case MachineOpcode.Load when facts.SiteOfOperation(operation) is { } read && facts.Classify(read.Address).Kind == AddressKind.Frame:
                                continue;
                            case MachineOpcode.Store when facts.SiteOfOperation(operation) is { } written
                                && index >= written.Values.Length
                                && facts.Classify(written.Address).Kind == AddressKind.Frame:
                                continue;
                            case MachineOpcode.Load or MachineOpcode.Store:
                                return false;
                            default:
                                // 加减常数、拷贝出来的还是帧地址（看它自己被怎么用）；别的运算把地址变成了说不清的值。
                                if (operation.Outputs.Length == 0 || operation.Outputs.Any(output => FrameOffset(facts, output) is null))
                                {
                                    return false;
                                }

                                continue;
                        }
                    }

                    if (operation.PhiInputs.Any(input => FrameOffset(facts, input.Value) is { } joined && joined >= low && joined < high))
                    {
                        return false;
                    }
                }
            }

            return true;
        }

        /// <summary>
        /// 变量上 <c>[offset, offset + width)</c> 的读：整颗就是变量本身；正好是一个同宽的字段就是那个字段（往里走到叶子）；
        /// 否则留成 <c>load(变量, 位移)</c>（值类型局部在地址位置上指它自己的存储），由后面的字段折叠按布局与使用处的宽度解。
        /// </summary>
        private static SemanticExpression Access(
            SemanticExpression.Local variable,
            TypeConstraint.ManagedValue type,
            long offset,
            int width,
            long size,
            SemanticExpression.RuntimeIntrinsic? original,
            AccessPathResolver resolver,
            SemanticMethod method)
        {
            var evidence = original?.Evidence ?? variable.Evidence;
            if (offset == 0 && width == size)
            {
                return variable;
            }

            var storage = variable with { Type = new TypeConstraint.ManagedByRef(type.Type, evidence) };
            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, resolver.Lookup);
            resolver.AccessBytes = width;
            try
            {
                if (resolver.Resolve(new Khymics.Decompiler.Semantics.LinearAddress(storage, [], offset), new TypeConstraint.Unknown(evidence), evidence, out _) is SemanticExpression.Field field
                    && Bytes(field.Type, pointerSize) == width)
                {
                    return field with { Receiver = Rebase(field.Receiver, storage, variable) };
                }
            }
            finally
            {
                resolver.AccessBytes = 0;
            }

            return new SemanticExpression.RuntimeIntrinsic(
                width > pointerSize ? "load.compound" : "load.unknown",
                [variable, SemanticLayoutHelper.IntPtrConstant(offset, pointerSize, evidence)],
                original?.Type ?? new TypeConstraint.Unknown(evidence),
                evidence)
            {
                AccessWidth = width
            };
        }

        /// <summary>解析时借来当地址用的那颗（按引用定型的）变量换回值类型的变量本身：字段的接收者是值，不是它的地址。</summary>
        private static SemanticExpression? Rebase(SemanticExpression? receiver, SemanticExpression.Local storage, SemanticExpression.Local variable) =>
            receiver switch
            {
                SemanticExpression.Local local when local.Id == storage.Id => variable,
                SemanticExpression.Field field => field with { Receiver = Rebase(field.Receiver, storage, variable) },
                _ => receiver
            };

        private static int Bytes(TypeConstraint type, int pointerSize = 8) =>
            type switch
            {
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerSize,
                TypeConstraint.Integer { Width: >= 8 and var bits } => bits / 8,
                TypeConstraint.Integer { Width: 1 } => 1,
                TypeConstraint.Float { Width: var bits } => bits / 8,
                TypeConstraint.Enum { Underlying.Width: >= 8 and var bits } => bits / 8,
                _ => 0
            };
    }
}
