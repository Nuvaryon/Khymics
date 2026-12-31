using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using System.Collections.Immutable;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointBitSliceAndHfaSolver
{
    public static (SemanticMethod Method, int Split) ScalarizePackedLaneWebs(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null) =>
        PackedLaneWebScalarizer.Apply(method, fields);

    internal static (SemanticMethod Method, int Split) RevisitRegisterValues(IncrementalJointWorklist worklist) =>
        PackedLaneWebScalarizer.RevisitRegisterValues(worklist);



    /// <summary>
    /// NEON 把相邻的几个 float（Vector3 的 x、y，Bounds 的 center.xy）并进一条 d / q 寄存器按 lane 算：
    /// <c>ldr d0, [sp, #8]; fsub v6.2s, v0.2s, v2.2s; fcmgt + bsl; str d0, [x19]</c>。降层已经逐 lane 写明了每条 lane 的值
    /// （<c>insert.compound_part(…, k, a_k - b_k)</c>、<c>load.compound_part(v, k)</c>），整颗寄存器却仍是一个局部、类型是 f64 / f128：
    /// 后面的趟把它当成 double（<c>double num25 = (double)normals[i]; num25.x</c>）、打包成和 z 那一路对不上的 Vector2，
    /// 或者按 8 字节一段前递时把 x、y 两路整个丢掉（Extensions.GetCombinedBounds 只剩 z）。
    ///
    /// 这一趟把「每一处定义和使用都是逐 lane 的」那种局部拆成每条 lane 一个 32 位局部：insert 链按 lane 赋值，
    /// <c>load.compound_part(v, k)</c> 换成第 k 个 lane 局部，<c>ldr d / q</c> 拆成相邻的 4 字节读，<c>str d / q</c> 拆成 4 字节写。
    /// 之后都是标量：fcmgt + bsl 按 lane 收成 Min / Max，4 字节的写收成字段，HFA 的分量打包看见的是各路标量。
    ///
    /// 只拆整网（拷贝 / insert 底座连起来的一组局部）都满足条件、且至少有一条算出来的 lane 的那种：
    /// 纯搬运（<c>ldr q; str q</c> 抄一段结构体）不动；整颗用到别处（实参、比较、ldp 的令牌、跨 lane 的置换）也不动。
    /// lane 宽一律 32 位（降层的 <c>load.compound_part</c> 就是按 4 字节 lane 定的）；元素是 64 位的写法不在此列。
    /// </summary>
    private static class PackedLaneWebScalarizer
    {
        private const string LaneRead = "load.compound_part";
        private const string LaneWrite = "insert.compound_part";

        private static readonly bool TraceRejections = Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANESPLIT") == "1";


        private sealed class Info(SemanticExpression.Local template)
        {
            public SemanticExpression.Local Template { get; } = template;

            public bool Bad { get; private set; }

            /// <summary>第一次被判不能拆的原因（诊断用）。</summary>
            public string? Reason { get; private set; }

            public void MarkBad(string reason)
            {
                Reason ??= reason;
                Bad = true;
            }

            public bool PackedDef { get; set; }

            /// <summary>某处定义直接读了一颗完整的 2/4-float HFA 字段（如 <c>Vector2.zero</c>）。</summary>
            public bool HfaFieldDef { get; set; }

            /// <summary>有非纯 HFA 字段的打包定义（8/16 字节访存、insert 链、常量、广播、单精度标量）。</summary>
            public bool NonHfaDef { get; set; }

            public bool Computed { get; set; }

            /// <summary>有地方按 lane 读它（<c>load.compound_part(v, k)</c>）。</summary>
            public bool LaneRead { get; set; }

            /// <summary>读到的最大 lane 下标（没读过为 -1）。</summary>
            public int MaxLaneRead { get; set; } = -1;

            /// <summary>有 <c>.2s</c> / <c>.4s</c> 的运算按 4 字节 lane 读它。</summary>
            public bool WordLaneRead { get; set; }

            /// <summary>有 <c>.2d</c> 的运算按 8 字节 lane 读它。</summary>
            public bool WideLaneRead { get; set; }

            /// <summary>每条 lane 的字节宽（4 为 .2s/.4s，8 为 .2d，0 表示尚未定出）。</summary>
            public int LaneBytes { get; private set; }

            public void NoteLaneBytes(int bytes)
            {
                if (bytes is not (4 or 8))
                {
                    return;
                }

                if (LaneBytes == 0)
                {
                    LaneBytes = bytes;
                }
                else if (LaneBytes != bytes)
                {
                    MarkBad($"mixed lane width {LaneBytes}/{bytes}");
                }
            }

            /// <summary>它的 lane 被插进了另一颗向量（<c>mov v0.s[1], v1.s[0]</c>）：是在拼值，不是把它当标量读。</summary>
            public bool LaneInserted { get; set; }

            /// <summary>定义里逐 lane 写到第几条（<c>mov v0.s[3], …</c>）：写过第 1 条以上的本身就是一颗向量。</summary>
            public int BuiltLanes { get; set; }

            /// <summary>整颗（8 / 16 字节）写进过内存。</summary>
            public bool WideStored { get; set; }

            public bool Stored { get; set; }

            /// <summary>写进内存时的最大单路宽度（字节，没有为 0）。</summary>
            public int StoreWidth { get; set; }

            /// <summary>定义里整颗读的最大宽度（字节，没有为 0）。</summary>
            public int LoadWidth { get; set; }

            public bool IntegerLanes { get; set; } = true;

            /// <summary>insert 进来的 lane 值里有整数（<c>fcvtzs v0.2s</c> 的结果）。</summary>
            public bool DefInteger { get; set; }

            /// <summary>insert 进来的 lane 值里有浮点（含写 sN 的单精度标量）。</summary>
            public bool DefFloat { get; set; }

            /// <summary>有 lane 原样写进 metadata 定型为整数（含枚举）的字段 / 元素（<c>this.count = v[0]</c>）。</summary>
            public bool UseInteger { get; set; }

            /// <summary>有 lane 原样写进 float 字段 / 元素，或当标量浮点运算的操作数读。</summary>
            public bool UseFloat { get; set; }

            public int Lanes { get; set; }

            public HashSet<int> Peers { get; } = [];

            /// <summary>写这颗局部的那几次写里，落在底座位置上的局部。</summary>
            public HashSet<int> AddressPeers { get; } = [];

            /// <summary>定义里在位选择 / 比较（bsl / bit / bif / fcm*）里按 lane 读到的局部：同一条选择链。</summary>
            public HashSet<int> SelectSources { get; } = [];

            /// <summary>定义里在位选择 / 条件选择（bsl / bit / bif / ssa.select）的值分支里读到的局部（不含比较掩码）：共享同一目标数据类型（int vs float）。</summary>
            public HashSet<int> ValueSelectSources { get; } = [];

        }

        public static (SemanticMethod Method, int Split) Apply(SemanticMethod method, IInstanceFieldLookup? fields = null) =>
            ApplyCore(method, fields, null);

        internal static (SemanticMethod Method, int Split) RevisitRegisterValues(IncrementalJointWorklist worklist)
        {
            // A frame join can become a register join only after the frame domain commits.
            foreach (var block in worklist.BlockSummaries)
            {
                if ((block.MemoryMask & BlockMemoryMask.HasCompoundOrLane) == 0)
                    continue;
                foreach (var definition in block.Definitions)
                    if (definition.Value is SemanticExpression.RuntimeIntrinsic { Name: LaneWrite }
                        && worklist.GetExternalReadCount(definition.LocalId) > 0)
                        return ApplyCore(worklist.Current, null, worklist);
            }
            return (worklist.Current, 0);
        }

        private static (SemanticMethod Method, int Split) ApplyCore(SemanticMethod method, IInstanceFieldLookup? fields,
            IncrementalJointWorklist? registers)
        {
            ArgumentNullException.ThrowIfNull(method);
            var infos = new Dictionary<int, Info>();
            var context = method.Method.DeclaringType;
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                Census(statement, infos, fields, context);
            }

            PropagateLaneValueKinds(infos);
            var frameWrites = registers is null ? FrameWrites(method, fields) : [];
            var links = registers is null ? SpillReloadLinks(infos, method, frameWrites) : [];
            var forced = new Dictionary<int, int>();
            var forcedConflicts = new HashSet<int>();
            Dictionary<int, (int Count, int LaneBytes)> split;
            List<List<int>> components;
            while (true)
            {
                split = Components(infos, forced, forcedConflicts, out components);
                var grew = false;
                foreach (var (written, read) in links)
                {
                    if (split.TryGetValue(written, out var writtenSplit))
                    {
                        grew |= TryForceWidth(forced, forcedConflicts, read, writtenSplit.LaneBytes);
                    }

                    if (split.TryGetValue(read, out var readSplit))
                    {
                        grew |= TryForceWidth(forced, forcedConflicts, written, readSplit.LaneBytes);
                    }
                }

                if (!grew)
                {
                    break;
                }
            }

            if (registers is not null && split.Count != 0)
                KeepRegisterValues(registers, split, components, infos);

            // 溅出/重读配对退回与选择链整网退回互相牵连：选择链退回后被读的溅出不再匹配重读，必须迭代到不动点，
            // 避免溅出被拆成 4 字节浮点写而重读仍留成整颗 load.compound（g9 PlayerPlane.InitCustomMissionUpgradesAndPilots）。
            while (true)
            {
                var before = split.Count;
                if (registers is null) DropUnsplitSpillReloads(split, components, method, frameWrites);
                KeepSelectChainsWhole(split, components, infos);
                if (split.Count == before)
                {
                    break;
                }
            }
            if (split.Count == 0)
            {
                return (method, 0);
            }

            var nextId = method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .Concat(method.Locals.Symbols.Keys)
                .DefaultIfEmpty(0)
                .Max() + 1;
            var lanes = new Dictionary<int, SemanticExpression.Local[]>();
            var laneWidths = new Dictionary<int, int>();
            foreach (var (id, (count, laneBytes)) in split)
            {
                var info = infos[id];
                var evidence = info.Template.Evidence;
                var bits = laneBytes * 8;
                TypeConstraint element = info.IntegerLanes
                    ? new TypeConstraint.Integer(bits, Signedness.Unknown, evidence)
                    : new TypeConstraint.Float(bits, evidence);
                lanes[id] = [.. Enumerable.Range(0, count).Select(_ => new SemanticExpression.Local(nextId++, null, element, evidence))];
                laneWidths[id] = laneBytes;
            }

            var rewriter = new Rewriter(lanes, laneWidths, () => nextId++, fields, context);
            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var changed = false;
                foreach (var statement in block.Statements)
                {
                    var replaced = rewriter.Rewrite(statement);
                    if (replaced.Count == 1 && ReferenceEquals(replaced[0], statement))
                    {
                        statements.Add(statement);
                        continue;
                    }

                    statements.AddRange(replaced);
                    changed = true;
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANESPLIT") == "1")
            {
                Console.Error.WriteLine(
                    $"[lanesplit] {method.Method} "
                    + string.Join(", ", split.Select(pair => $"#{pair.Key}×{pair.Value}")));
            }

            if (rewritten.Count == 0)
                return new(method, 0);
            var updated = SemanticReachability.KeepReachable(method, rewritten);
            if (registers is not null)
                updated = SemanticDefUse.Guard(method, updated, nameof(RevisitRegisterValues));
            return new(updated, ReferenceEquals(updated, method) ? 0 : split.Count);
        }

        private static void KeepRegisterValues(
            IncrementalJointWorklist worklist,
            Dictionary<int, (int Count, int LaneBytes)> split,
            List<List<int>> components,
            Dictionary<int, Info> infos)
        {
            var method = worklist.Current;
            var rejected = new HashSet<int>();
            foreach (var block in worklist.BlockSummaries)
            {
                foreach (var (id, _) in block.AddressOrByRefCaptures)
                    rejected.Add(id);
                foreach (var (id, value, _, _, _) in block.Definitions)
                    if (split.TryGetValue(id, out var width) && !RegisterValue(value, width))
                        rejected.Add(id);
            }
            foreach (var component in components)
            {
                if (!component.Any(id => infos[id].MaxLaneRead > 0)
                    || !component.Any(id => infos[id].BuiltLanes > 0)
                    || component.Any(id => rejected.Contains(id) || infos[id].Stored || infos[id].LoadWidth != 0
                        || method.Locals.TryGet(id, out var symbol) && (symbol.IsCaptured || symbol.IsRefLocal)))
                {
                    foreach (var id in component) split.Remove(id);
                }
            }
            if (split.Count == 0)
                return;
            var missing = SemanticDefUse.ReadBeforeDefinition(method, split.Keys.ToHashSet());
            foreach (var component in components)
                if (component.Any(missing.Contains))
                    foreach (var id in component) split.Remove(id);
        }

        private static bool RegisterValue(SemanticExpression value, (int Count, int LaneBytes) width)
        {
            var upper = width.Count;
            while (value is SemanticExpression.RuntimeIntrinsic { Name: LaneWrite, Arguments: [var basis, var index, var lane] } insert)
            {
                // Define evaluates lanes in order. Never discard or reorder an inserted expression.
                if (!PlainLane(insert, lane.Type) || !SemanticConstants.TryInt64(index, out var at)
                    || at < 0 || at >= upper || EvaluationEffects.AnyObservable(lane))
                    return false;
                upper = (int)at;
                value = basis;
            }
            return value switch
            {
                SemanticExpression.Local local => FitsRegister(local.Type, width.Count * width.LaneBytes),
                SemanticExpression.Constant bits => IsZero(bits) || TryBits(bits, out _),
                _ => false
            };
        }

        private static bool FitsRegister(TypeConstraint type, int bytes) => type switch
        {
            TypeConstraint.Unknown => true,
            TypeConstraint.Float floating => floating.Width >= bytes * 8,
            TypeConstraint.Integer integer => integer.Width >= bytes * 8,
            _ => false
        };

        private static bool PlainLane(SemanticExpression.RuntimeIntrinsic intrinsic, TypeConstraint element) =>
            intrinsic.Operation is null && intrinsic.StructureReturn is null && intrinsic.Access is null
            && intrinsic.FloatRegisters.IsDefaultOrEmpty && intrinsic.ArgumentRegisters.IsDefaultOrEmpty
            && !intrinsic.IsSlotAddress && !intrinsic.MarksReference && !intrinsic.CallsResolvedMethod
            && !intrinsic.IsTailCall && intrinsic.DirectCallSite is null && intrinsic.UsageMethod is null && intrinsic.UsageField is null
            && intrinsic.AccessWidth is 0 or 4 or 8
            && (intrinsic.AccessWidth == 0 || element is TypeConstraint.Unknown
                || element is TypeConstraint.Float f && f.Width == intrinsic.AccessWidth * 8
                || element is TypeConstraint.Integer i && (i.Width == intrinsic.AccessWidth * 8 || i.Width == 1 && intrinsic.AccessWidth == 4));

        // ------------------------------------------------------------------ 普查

        private static Info InfoOf(Dictionary<int, Info> infos, SemanticExpression.Local local)
        {
            if (!infos.TryGetValue(local.Id, out var info))
            {
                info = new Info(local);
                infos[local.Id] = info;
            }

            return info;
        }

        /// <summary>
        /// 方法里整颗向量写到帧上的那几段（8 / 16 字节的 <c>str d / str q / stp</c>，常数位移）：重读这几段的是溅出去再读回的向量，
        /// 交给栈槽转发按 lane 接回去（它只认「局部 = 帧读」那一句）。拆开之后它看不见，溅出去的 splat 会成残留。
        /// sret 调用写进来的帧缓冲（GetCombinedBounds 读 Renderer.bounds 的 x、y）不在此列。
        /// </summary>
        /// <summary>帧上的一次写：写到哪一段、写的是哪颗局部、在哪条语句。</summary>
        private readonly record struct FrameWrite(long Start, long End, SemanticExpression Value, int Block, int Index)
        {
            public int? Local => (Value as SemanticExpression.Local)?.Id;
        }

        /// <summary>帧上的一次整颗读：<c>Target</c> 是直接赋成这次读的局部，<c>Owner</c> 是把它当底的打包定义的局部。</summary>
        private readonly record struct FrameRead(long Start, int Width, int? Target, int? Owner, int Block, int Index);

        /// <summary>
        /// 帧上的写有两种：本方法自己的 <c>str / stp</c>，和结果经 x8 交回来的调用——被调方把整颗返回值写进 <c>[x8, x8 + sizeof(T))</c>
        /// （AAPCS64 的间接结果；体积按 metadata，量不出来的不记）。后一种不是溅出，但它把那一段里原来的值盖掉了：
        /// 不记它的话，调用之前溅在那一段的值会被当成还走得到调用之后的读（Cinemachine GetScreenSpaceGroupBoundingBox：
        /// 第一颗矩阵的 (m00, m10) 写回 <c>[sp, #0xb0]</c> 当按值实参，第二次 <c>Matrix4x4.TRS</c> 的结果又落在这一格上）。
        /// </summary>
        private static List<FrameWrite> FrameWrites(SemanticMethod method, IInstanceFieldLookup? fields)
        {
            var writes = new List<FrameWrite>();
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (block.Statements[index] is not SemanticStatement.StoreIntrinsic store
                        || StoreValues(store) is not { } values)
                    {
                        foreach (var call in SemanticExpressionWalk.All(block.Statements[index]).OfType<SemanticExpression.Call>())
                        {
                            if (call is { StructureReturn: { } buffer, Type: TypeConstraint.ManagedValue { Type: var returned } }
                                && IsFrameAddress(buffer)
                                && FrameOffset(buffer) is { } start
                                && fields?.UnboxedInstanceSize(returned, method.Method.DeclaringType) is { } size and > 0)
                            {
                                writes.Add(new FrameWrite(start, start + size, call, block.Id, index));
                            }
                        }

                        continue;
                    }

                    var address = StoreAddress(store).ToArray();
                    if (address.Length == 0
                        || !IsFrameAddress(address[0])
                        || FrameOffset(address[0]) is not { } baseOffset)
                    {
                        continue;
                    }

                    var offset = baseOffset + (address.Length > 1 && SemanticConstants.TryInt64(address[1], out var at) ? at : 0L);
                    foreach (var (value, displacement) in values)
                    {
                        writes.Add(new FrameWrite(offset + displacement, offset + displacement + LaneStoreWidth(store, values), value, block.Id, index));
                    }
                }
            }

            return writes;
        }

        /// <summary>
        /// 整颗写到帧上的向量（成对写的 <c>stp q1, q0, [sp]</c> 每一路都是一颗）。定了型的结构体整颗存到帧上（`str q0, [sp, #0x40]` 存 Vector3.zero）
        /// 或不带宽读证据的纯 32 位标量浮点字段经 <c>str dN, [sp, #off]</c> 跨调用溅出不算未拆向量写：
        /// 那一格按字段定型，重读拆成 4 字节 lane 后栈槽转发可直接还原标量字段。
        /// </summary>
        private static bool IsVectorSpill(FrameWrite write) =>
            write.End - write.Start is 8 or 16
            && write.Value is not SemanticExpression.Call
            && write.Value.Type is not TypeConstraint.ManagedValue
            && !(write.Value is SemanticExpression.Field { Type: TypeConstraint.Float { Width: 32 } } scalarFloatField
                && WideAccessEvidence.Read(scalarFloatField.Evidence) is null
                && PartialReadEvidence.Read(scalarFloatField.Evidence) is null);

        /// <summary>帧地址相对帧指针的常数位移（<c>sp</c> 本身是 0，<c>c + sp</c> 是 c）；说不清为 null。</summary>
        private static long? FrameOffset(SemanticExpression address) =>
            address switch
            {
                SemanticExpression.Local => 0,
                SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Constant left } binary
                    when SemanticConstants.TryInt64(left, out var leftOffset) && FrameOffset(binary.Right) is { } inner => leftOffset + inner,
                SemanticExpression.Binary { Operator: "+", Right: SemanticExpression.Constant right } binary
                    when SemanticConstants.TryInt64(right, out var rightOffset) && FrameOffset(binary.Left) is { } inner => inner + rightOffset,
                _ => null
            };

        /// <summary>方法里每一次 8 / 16 字节的帧读：读到哪一格、读进哪颗局部（不是直接赋给局部的为 null）。</summary>
        private static List<FrameRead> FrameVectorLoads(SemanticMethod method)
        {
            var loads = new List<FrameRead>();
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var assigned = statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                        ? (Target: (int?)target.Id, Value: value)
                        : (Target: null, Value: null);
                    var packedBase = assigned.Value;
                    while (packedBase is SemanticExpression.RuntimeIntrinsic { Name: LaneWrite, Arguments: [var inner, _, _] })
                    {
                        packedBase = inner;
                    }

                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", AccessWidth: 8 or 16 } load
                            && FrameLoadStart(load) is { } start)
                        {
                            loads.Add(new FrameRead(
                                start,
                                load.AccessWidth,
                                ReferenceEquals(load, assigned.Value) ? assigned.Target : null,
                                ReferenceEquals(load, packedBase) ? assigned.Target : null,
                                block.Id,
                                index));
                        }
                    }
                }
            }

            return loads;
        }

        private static long? FrameLoadStart(SemanticExpression.RuntimeIntrinsic load) =>
            load.Arguments.Length > 0 && IsFrameAddress(load.Arguments[0]) && FrameOffset(load.Arguments[0]) is { } baseOffset
                ? baseOffset + (load.Arguments.Length > 1 && SemanticConstants.TryInt64(load.Arguments[1], out var at) ? at : 0L)
                : null;

        /// <summary>
        /// 跨调用的溅出与重读（<c>stp q1, q5, [sp]; bl …; ldp q1, q5, [sp]</c>）：写进去的值走得到这次读时，两边要拆一起拆。
        /// 读回来的局部只当标量读时自己不够格单独拆（看不出是向量），以前因此把写的那一网也判成不能拆，一路留着 q 宽的定型（g3 PathGenerator 的 <c>double x = baseSize * size</c>）。
        /// 只连「拆不拆」的决定，不并成一网：同一个寄存器被别的值复用过的话（φ 连着的死值），并成一个局部就把循环里要读的值盖掉了。
        /// </summary>
        private static List<(int Written, int Read)> SpillReloadLinks(Dictionary<int, Info> infos, SemanticMethod method, List<FrameWrite> writes)
        {
            var links = new List<(int, int)>();
            var spills = writes.Where(IsVectorSpill).ToList();
            if (spills.Count == 0)
            {
                return links;
            }

            var flow = new FrameSlotFlow(method, writes);
            var reloads = FrameVectorLoads(method);
            foreach (var spill in spills)
            {
                if (spill.Local is not { } value || !infos.ContainsKey(value))
                {
                    continue;
                }

                foreach (var reload in reloads)
                {
                    if (reload.Target is { } target
                        && target != value
                        && reload.Start == spill.Start
                        && reload.Start + reload.Width == spill.End
                        && infos.ContainsKey(target)
                        && flow.Reaches(spill, reload))
                    {
                        links.Add((value, target));
                    }
                }
            }

            return links;
        }

        /// <summary>
        /// 帧上重读的那一段若被一次整颗向量写盖过、而那次写的值这一趟不拆（溅出去的 splat 记成一个标量、整颗另有用处的向量），
        /// 读回的各 lane 只有栈槽转发按原写法接得上：读它的这一网不拆。值也拆了的那种（GetCombinedBounds 跨调用溅出去的
        /// center.xy）照拆，写拆成 4 字节写之后转发按 lane 对上。拆不拆互相牵连，反复到不再变。
        /// </summary>
        private static void DropUnsplitSpillReloads(
            Dictionary<int, (int Count, int LaneBytes)> split,
            List<List<int>> components,
            SemanticMethod method,
            List<FrameWrite> writes)
        {
            var spills = writes.Where(IsVectorSpill).ToList();
            if (spills.Count == 0)
            {
                return;
            }

            var reloads = FrameVectorLoads(method);
            var flow = new FrameSlotFlow(method, writes);
            for (var changed = true; changed;)
            {
                changed = false;
                foreach (var component in components)
                {
                    if (!split.ContainsKey(component[0]))
                    {
                        continue;
                    }

                    // 反过来也一样：这一网溅出去的向量若被一次不拆的整颗读读回（读回去当 HFA 实参用、读进别的网），
                    // 或被按不同 lane 宽度拆开的重读读回，拆成不同宽度的写之后那次读就接不上了。
                    // 64 位 `.2d` 向量绝不是 32 位四元数/HFA，序言零清零（`stp qzr, qzr, [sp, #off]`）的每个 8 字节子段都是 0，不阻断 `.2d` 标量化。
                    var myLaneBytes = split[component[0]].LaneBytes;
                    var isWideLane = myLaneBytes == 8;
                    var reloadsUnsplit = reloads.Any(reload =>
                        reload.Owner is { } owner
                        && component.Contains(owner)
                        && spills.Any(spill =>
                            !(isWideLane && spill.Value is SemanticExpression.Constant zero && IsZero(zero))
                            && (spill.Local is not { } value || !split.TryGetValue(value, out var sp) || sp.LaneBytes != myLaneBytes)
                            && flow.Reaches(spill, reload)));
                    var spilledToUnsplit = !reloadsUnsplit && spills.Any(spill =>
                        spill.Local is { } value
                        && component.Contains(value)
                        && reloads.Any(reload =>
                            (reload.Target is not { } target || !split.TryGetValue(target, out var rp) || rp.LaneBytes != myLaneBytes)
                            && flow.Reaches(spill, reload)));
                    if (!reloadsUnsplit && !spilledToUnsplit)
                    {
                        continue;
                    }

                    foreach (var member in component)
                    {
                        split.Remove(member);
                    }

                    if (TraceRejections)
                    {
                        Console.Error.WriteLine(
                            $"[lanesplit-reject] {string.Join(",", component.Select(member => $"#{member}"))} ← reloads an unsplit vector spill"
                            + $" (spills {string.Join(" ", spills.Select(spill => $"[{spill.Start},{spill.End}]#{spill.Local}{(spill.Local is { } kept && split.ContainsKey(kept) ? "" : "!")}"))}"
                            + $"; reloads {string.Join(" ", reloads.Select(reload => $"[{reload.Start},+{reload.Width}]#{reload.Target}{(reload.Target is { } kept && split.ContainsKey(kept) ? "" : "!")}"))})");
                    }

                    changed = true;
                }
            }
        }

        /// <summary>
        /// 帧上那一格里某次写的值能不能走到某次读：两段有重叠，且控制流上有一条路从写走到读、中间没有别的写把重叠的那段整段盖掉。
        /// 编译器会把同一格栈槽复用给互不相干的溅出（RopeVisual.UpdateRope 前半 <c>str q3, [sp, #0x10]</c> 过调用，后半同一格又存 <c>d</c>），
        /// 不看路径的话，后半的那颗值会牵连前半的整网向量不能拆。
        /// </summary>
        private sealed class FrameSlotFlow(SemanticMethod method, List<FrameWrite> writes)
        {
            private readonly Dictionary<int, int[]> _successors = SemanticReachability.LivenessSuccessors(method.Blocks);
            private readonly ILookup<int, FrameWrite> _byBlock = writes.ToLookup(write => write.Block);
            private readonly Dictionary<(FrameWrite Write, FrameRead Read), bool> _known = [];

            public bool Reaches(FrameWrite write, FrameRead read)
            {
                var start = Math.Max(write.Start, read.Start);
                var end = Math.Min(write.End, read.Start + read.Width);
                if (start >= end)
                {
                    return false;
                }

                if (_known.TryGetValue((write, read), out var known))
                {
                    return known;
                }

                return _known[(write, read)] = Walk(write, read, start, end);
            }

            private bool Walk(FrameWrite write, FrameRead read, long start, long end)
            {
                if (write.Block == read.Block && write.Index < read.Index)
                {
                    return !Covered(write.Block, write.Index + 1, read.Index, start, end);
                }

                if (Covered(write.Block, write.Index + 1, int.MaxValue, start, end))
                {
                    return false;
                }

                var seen = new HashSet<int>();
                var pending = new Stack<int>(_successors.GetValueOrDefault(write.Block) ?? []);
                while (pending.TryPop(out var block))
                {
                    if (!seen.Add(block))
                    {
                        continue;
                    }

                    if (block == read.Block)
                    {
                        if (!Covered(block, 0, read.Index, start, end))
                        {
                            return true;
                        }

                        continue;
                    }

                    if (Covered(block, 0, int.MaxValue, start, end))
                    {
                        continue;
                    }

                    foreach (var successor in _successors.GetValueOrDefault(block) ?? [])
                    {
                        pending.Push(successor);
                    }
                }

                return false;
            }

            private bool Covered(int block, int from, int to, long start, long end) =>
                _byBlock[block].Any(write => write.Index >= from && write.Index < to && write.Start <= start && end <= write.End);
        }

        /// <summary>
        /// 一条选择链（fcmgt 出掩码、bsl / bif 按掩码选，GetOffsetValue 的两路 Clamp）的下游留成向量时，上游也得留：拆了上游，
        /// 留着的那颗向量在选择里按 lane 读拆开的标量，按向量形状认的趟和按 lane 认 Min/Max 的趟都认不出（残留 `arm64.fcmgt` / `arm64.bsl`）。
        /// 不拆的网在选择里读了某个要拆的网，那个网也不拆，反复到不变。反方向不管：拆开的选择按 lane 读一颗不拆的输入向量
        /// （ShopScreen 的 Bounds.Encapsulate 读整颗字段读进来的 center / extents）照样逐 lane 收成 Min/Max。
        /// </summary>
        private static void KeepSelectChainsWhole(
            Dictionary<int, (int Count, int LaneBytes)> split,
            List<List<int>> components,
            Dictionary<int, Info> infos)
        {
            for (var changed = true; changed;)
            {
                changed = false;
                foreach (var component in components)
                {
                    if (!split.ContainsKey(component[0]))
                    {
                        continue;
                    }

                    if (!infos.Values.Any(other => !split.ContainsKey(other.Template.Id) && other.SelectSources.Overlaps(component)))
                    {
                        continue;
                    }

                    foreach (var member in component)
                    {
                        split.Remove(member);
                    }

                    if (TraceRejections)
                    {
                        Console.Error.WriteLine(
                            $"[lanesplit-reject] {string.Join(",", component.Select(member => $"#{member}"))} ← half of a select chain");
                    }

                    changed = true;
                }
            }
        }

        private static void Census(SemanticStatement statement, Dictionary<int, Info> infos, IInstanceFieldLookup? fields, TypeKey context)
        {
            // lane 原样写进字段 / 元素：metadata 给的目标类型就是这条 lane 的位按什么读（BoxOutline 构造里
            // `movi v0.2s, #1; stur d0, [x0, #68]` 写两个 int 字段）。局部的类型多半是从这次读本身推出来的，不算。
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field or SemanticExpression.ArrayElement,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local read, _] }
                } sink)
            {
                var reader = InfoOf(infos, read);
                reader.UseInteger |= sink.Target.Type is TypeConstraint.Integer or TypeConstraint.Enum;
                reader.UseFloat |= sink.Target.Type is TypeConstraint.Float;
            }

            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                    var info = InfoOf(infos, target);
                    if (!IsPackedForm(value, fields, context))
                    {
                        // 别的定义（标量、调用结果…）：这颗局部不是一网 lane。
                        info.MarkBad($"def {Describe(value)}");
                        Visit(value, infos, fields, context);
                        return;
                    }

                    info.PackedDef = true;
                    CensusPacked(info, value, infos, fields, context);
                    return;
                case SemanticStatement.StoreIntrinsic store when StoreValues(store) is { } values:
                    var storeAddr = StoreAddress(store).ToArray();
                    foreach (var (value, displacement) in values)
                    {
                        if (value is SemanticExpression.Local local)
                        {
                            var stored = InfoOf(infos, local);
                            stored.Stored = true;
                            var width = LaneStoreWidth(store, values);
                            stored.StoreWidth = Math.Max(stored.StoreWidth, width);
                            stored.WideStored |= width > 4;
                            // `str s0` 写的是第 0 条 lane；`str d0` / `str q0` 写前 2 / 4 条（或 2 条 64 位 lane）。
                            if (width is not (0 or 4 or 8 or 16))
                            {
                                stored.MarkBad($"store width {width}");
                            }
                            else if (width is 4 or 8 or 16 && fields is not null)
                            {
                                NoteStoreFieldValueKind(stored, storeAddr, displacement, width, fields, context);
                            }

                            continue;
                        }

                        Visit(value, infos, fields, context);
                    }

                    foreach (var other in storeAddr)
                    {
                        Visit(other, infos, fields, context);
                    }

                    // 底座位置上的局部（3 实参的 store.compound 两种读法之一）若其实是向量，这次写的形状就认错了。
                    foreach (var address in StoreAddress(store).OfType<SemanticExpression.Local>())
                    {
                        foreach (var (value, _) in values)
                        {
                            if (value is SemanticExpression.Local local)
                            {
                                InfoOf(infos, local).AddressPeers.Add(address.Id);
                            }
                        }
                    }

                    return;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Visit(root, infos, fields, context);
                    }

                    return;
            }
        }

        /// <summary>
        /// 标量浮点运算的操作数是 sN（32 位，对应 4 字节 lane 的第 0 条）或 dN（64 位，对应 8 字节 lane 的第 0 条）。
        /// </summary>
        private static int ScalarFloatLaneBytes(SemanticExpression.Binary binary) =>
            binary.Operator is "+f" or "-f" or "*f" or "/f"
                ? binary.Type switch
                {
                    TypeConstraint.Float { Width: 32 } => 4,
                    TypeConstraint.Float { Width: 64 } => 8,
                    _ => 0
                }
                : binary.Operator == "compare.f"
                    && binary.Left.Type is not TypeConstraint.Float { Width: > 32 }
                    && binary.Right.Type is not TypeConstraint.Float { Width: > 32 }
                    ? 4
                    : 0;

        /// <summary>
        /// 运行时 helper（类初始化、metadata 初始化）只收 x0：降层把调用点 v0、v1… 里的值也挂在实参表上，那几颗不是它读的。
        /// </summary>
        private static bool IsRegisterBlindHelper(SemanticExpression.RuntimeIntrinsic intrinsic) =>
            intrinsic.Operation is RuntimeOperation.ClassInit or RuntimeOperation.TypeInit or RuntimeOperation.MetadataInit;

        /// <summary>
        /// 还没定签名的调用（委托、未解析的目标）：降层把调用点的 x0…、v0… 都挂在实参表上，多半根本不是实参。托管方法的 v 寄存器实参只有 float、double 和
        /// HFA 的一个成员，都是标量；按 32 位 lane 算的向量不会当 double 交出去。所以这里的向量局部最多读到第 0 条 lane（sN 视图），不算整颗使用。
        /// </summary>
        private static bool IsUnresolvedCall(SemanticExpression.RuntimeIntrinsic intrinsic) =>
            intrinsic.Name is "call.indirect" or "call.unknown";

        /// <summary>标量位置上的一颗局部：是向量的话读的是第 0 条 lane。</summary>
        private static void VisitScalar(SemanticExpression expression, Dictionary<int, Info> infos, IInstanceFieldLookup? fields, TypeKey context, int laneBytes = 0)
        {
            if (expression is SemanticExpression.Local local)
            {
                var info = InfoOf(infos, local);
                info.Lanes = Math.Max(info.Lanes, 1);
                info.MaxLaneRead = Math.Max(info.MaxLaneRead, 0);
                info.NoteLaneBytes(laneBytes);
                if (local.Type is not TypeConstraint.Integer)
                {
                    info.IntegerLanes = false;
                }

                return;
            }

            Visit(expression, infos, fields, context);
        }

        /// <summary>一般位置上只许出现逐 lane 的读；整颗出现就不拆。</summary>
        private static void Visit(SemanticExpression expression, Dictionary<int, Info> infos, IInstanceFieldLookup? fields, TypeKey context)
        {
            switch (expression)
            {
                case SemanticExpression.Binary binary when ScalarFloatLaneBytes(binary) is > 0 and var binaryLaneBytes:
                    foreach (var operand in new[] { binary.Left, binary.Right })
                    {
                        MarkFloatUse(operand, infos);
                        VisitScalar(operand, infos, fields, context, binaryLaneBytes);
                    }

                    return;
                // ARM64 标量选择（fcsel sD, sN, sM / fcsel dD, dN, dM / csel wD, wN, wM）：操作数是向量局部时读的是第 0 条 lane。
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var condition, var whenTrue, var whenFalse],
                    Type: TypeConstraint.Float { Width: 32 or 64 } or TypeConstraint.Integer { Width: <= 32 }
                } selected:
                    Visit(condition, infos, fields, context);
                    var selectLaneBytes = selected.Type is TypeConstraint.Float { Width: 64 } ? 8 : 4;
                    if (selected.Type is TypeConstraint.Float)
                    {
                        MarkFloatUse(whenTrue, infos);
                        MarkFloatUse(whenFalse, infos);
                    }

                    VisitScalar(whenTrue, infos, fields, context, selectLaneBytes);
                    VisitScalar(whenFalse, infos, fields, context, selectLaneBytes);
                    return;
                // 标量浮点一元运算（fneg/fabs/fsqrt sD, sN 或 dD, dN）：同样读第 0 条 lane。
                case SemanticExpression.Unary
                {
                    Operator: "-" or "neg" or "-f" or "abs" or "sqrt",
                    Operand: var scalarOperand,
                    Type: TypeConstraint.Float { Width: 32 or 64 } unaryFloat
                }:
                    MarkFloatUse(scalarOperand, infos);
                    VisitScalar(scalarOperand, infos, fields, context, unaryFloat.Width / 8);
                    return;
                // 标量浮点转换（scvtf/ucvtf/fcvtzs/fcvtzu/fcvt 结果是标量 32/64 位浮点或整数）：操作数是向量局部时只读第 0 条 lane（如 fmov x9, d0; scvtf d0, x9）。
                case SemanticExpression.Unary
                {
                    Operator: "float_convert",
                    Operand: var convertOperand,
                    Type: TypeConstraint.Float { Width: 32 or 64 } or TypeConstraint.Integer { Width: 32 or 64 }
                } convertUnary:
                    if (convertUnary.Type is TypeConstraint.Integer)
                    {
                        MarkFloatUse(convertOperand, infos);
                    }

                    VisitScalar(convertOperand, infos, fields, context, 0);
                    return;
                // fmov wD, sN / fmov xD, dN：从向量寄存器读第 0 条 lane 的位模式（32/64 位）。
                case SemanticExpression.Unary
                {
                    Operator: "bit_cast",
                    Operand: var bitCastOperand,
                    Type: TypeConstraint.Integer { Width: (32 or 64) and var bitCastWidth }
                }:
                    VisitScalar(bitCastOperand, infos, fields, context, bitCastWidth / 8);
                    return;
                // 形参已标明是 32 位标量（含按分量拆开的 HFA 构造 `new Rect(v0, v1, v17, v3)`）：传入向量局部读第 0 条 lane。
                case SemanticExpression.Call { Arguments: var callArgs, ParameterTypes: { IsDefaultOrEmpty: false } callParams, Receiver: var receiver }:
                    if (receiver is not null)
                    {
                        Visit(receiver, infos, fields, context);
                    }

                    VisitCallArguments(callArgs, callParams, infos, fields, context);
                    return;
                case SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, Arguments: var newArgs, ParameterTypes: { IsDefaultOrEmpty: false } newParams }:
                    VisitCallArguments(newArgs, newParams, infos, fields, context);
                    return;
                // 降层按分量拼出的 HFA 构造（`new Rect(v0, v1, v17, v3)` / `new Vector3(v12, v6, v2)` 等没有填 ParameterTypes）：每一路都是 32 位 float（第 0 条 lane）。
                case SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, ParameterTypes.IsDefaultOrEmpty: true, Arguments: var hfaArgs } created
                    when HfaFloatFields(created.Type, fields, context, allowTriple: true) is { } hfa && hfa.Length == hfaArgs.Length:
                    foreach (var argument in hfaArgs)
                    {
                        MarkFloatUse(argument, infos);
                        VisitScalar(argument, infos, fields, context, 4);
                    }

                    return;
                // 返回 float / double / int 的方法把向量寄存器交出去：调用方读 s0 / d0 / w0，是第 0 条 lane（标量视图），不是整颗。
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "abi.return_cast",
                    Arguments: [SemanticExpression.Local returned],
                    Type: TypeConstraint.Float { Width: 32 or 64 } or TypeConstraint.Integer { Width: <= 32 }
                } returnCast:
                    VisitScalar(returned, infos, fields, context, returnCast.Type is TypeConstraint.Float { Width: 64 } ? 8 : 4);
                    return;
                case SemanticExpression.RuntimeIntrinsic helper when IsRegisterBlindHelper(helper):
                    if (helper.Arguments.Length > 0)
                    {
                        Visit(helper.Arguments[0], infos, fields, context);
                    }

                    return;
                case SemanticExpression.RuntimeIntrinsic call when IsUnresolvedCall(call):
                    foreach (var argument in call.Arguments)
                    {
                        Visit(argument, infos, fields, context);
                    }

                    return;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.faddp",
                    Arguments: [SemanticExpression.Local faddpLocal],
                    Type: TypeConstraint.Float { Width: (32 or 64) and var faddpBits }
                }:
                    var faddpInfo = InfoOf(infos, faddpLocal);
                    var faddpBytes = faddpBits / 8;
                    faddpInfo.NoteLaneBytes(faddpBytes);
                    faddpInfo.Lanes = Math.Max(faddpInfo.Lanes, 2);
                    faddpInfo.LaneRead = true;
                    faddpInfo.MaxLaneRead = Math.Max(faddpInfo.MaxLaneRead, 1);
                    faddpInfo.WordLaneRead |= faddpBytes == 4;
                    faddpInfo.WideLaneRead |= faddpBytes == 8;
                    faddpInfo.IntegerLanes = false;
                    faddpInfo.UseFloat = true;
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local local, var index] } read:
                    var info = InfoOf(infos, local);
                    var readBytes = read.AccessWidth is 4 or 8
                        ? read.AccessWidth
                        : read.Type is TypeConstraint.Float { Width: 64 } or TypeConstraint.Integer { Width: 64 }
                            ? 8
                            : read.Type is TypeConstraint.Float { Width: 32 } or TypeConstraint.Integer { Width: 32 or 1 }
                                ? 4
                                : 0;
                    var maxReadLane = readBytes == 8 ? 1 : 3;
                    if (!PlainLane(read, read.Type) || !SemanticConstants.TryInt64(index, out var lane)
                        || lane < 0 || lane > maxReadLane || !IsLaneScalar(read.Type))
                    {
                        info.MarkBad($"lane read {read.Type}");
                        return;
                    }

                    info.NoteLaneBytes(readBytes);
                    info.Lanes = Math.Max(info.Lanes, (int)lane + 1);
                    info.LaneRead = true;
                    info.MaxLaneRead = Math.Max(info.MaxLaneRead, (int)lane);
                    info.WordLaneRead |= read.AccessWidth == 4;
                    info.WideLaneRead |= read.AccessWidth == 8;
                    if (read.Type is not TypeConstraint.Integer)
                    {
                        info.IntegerLanes = false;
                    }

                    return;
                case SemanticExpression.Local local:
                    InfoOf(infos, local).MarkBad("whole use");
                    return;
                default:
                    RecordOperandUse(expression, infos);
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        Visit(child, infos, fields, context);
                    }

                    return;
            }
        }

        private static void MarkFloatUse(SemanticExpression operand, Dictionary<int, Info> infos)
        {
            if (operand is SemanticExpression.Local or SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local, _] })
            {
                var used = operand is SemanticExpression.Local direct ? direct : (SemanticExpression.Local)((SemanticExpression.RuntimeIntrinsic)operand).Arguments[0];
                InfoOf(infos, used).UseFloat = true;
            }
        }

        private static bool IsScalarLaneParameter(TypeConstraint parameter) =>
            parameter is TypeConstraint.Float { Width: 32 } or TypeConstraint.Integer { Width: <= 32 };

        private static void VisitCallArguments(
            ImmutableArray<SemanticExpression> arguments,
            ImmutableArray<TypeConstraint> parameters,
            Dictionary<int, Info> infos,
            IInstanceFieldLookup? fields,
            TypeKey context)
        {
            for (var index = 0; index < arguments.Length; index++)
            {
                var argument = arguments[index];
                if (index < parameters.Length && IsScalarLaneParameter(parameters[index]))
                {
                    if (parameters[index] is TypeConstraint.Float { Width: 32 })
                    {
                        MarkFloatUse(argument, infos);
                    }

                    VisitScalar(argument, infos, fields, context, 4);
                }
                else
                {
                    Visit(argument, infos, fields, context);
                }
            }
        }

        private static void CensusPacked(Info info, SemanticExpression value, Dictionary<int, Info> infos, IInstanceFieldLookup? fields, TypeKey context)
        {
            var current = value;
            var hasInserts = current is SemanticExpression.RuntimeIntrinsic { Name: LaneWrite };
            if (hasInserts)
            {
                info.NonHfaDef = true;
            }
            while (current is SemanticExpression.RuntimeIntrinsic { Name: LaneWrite, Arguments: [var inner, var index, var lane] } insert)
            {
                // lane 上做位运算（`x & ~fcmlt(x)`：bic 把小于 0 的清成 0，Clamp01 的一半）：这是整颗向量的掩码写法，
                // 认它的是按向量形状写的那几趟；拆成标量之后没有人认得 `(int)x & ~mask`。
                // 掩码的来源（fcmlt / bit 那几网）也得留成向量：那几趟按整颗向量认整个掩码式子。
                if (SemanticExpressionWalk.All(lane).Any(item => item
                        is SemanticExpression.Binary { Operator: "&" or "|" or "^" }
                        or SemanticExpression.Unary { Operator: "~" }))
                {
                    info.MarkBad("bitwise lane");
                    foreach (var source in SemanticExpressionWalk.All(lane))
                    {
                        if (source is SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local masked, _] })
                        {
                            InfoOf(infos, masked).MarkBad("feeds a bitwise lane");
                        }
                    }

                    Visit(current, infos, fields, context);
                    return;
                }

                var writeBytes = insert.AccessWidth is 4 or 8
                    ? insert.AccessWidth
                    : lane.Type is TypeConstraint.Float { Width: 64 } or TypeConstraint.Integer { Width: 64 }
                        ? 8
                        : lane.Type is TypeConstraint.Float { Width: 32 } or TypeConstraint.Integer { Width: 32 or 1 }
                            ? 4
                            : 0;
                var maxWriteLane = writeBytes == 8 ? 1 : 3;
                if (!SemanticConstants.TryInt64(index, out var at) || at < 0 || at > maxWriteLane || !IsLaneScalar(lane.Type))
                {
                    // 这条语句不拆：它里面整颗读的局部也拆不得，拆了就成了读一颗没有定义的值。
                    info.MarkBad($"insert lane {lane.Type}");
                    Visit(current, infos, fields, context);
                    return;
                }

                info.NoteLaneBytes(writeBytes);
                info.Lanes = Math.Max(info.Lanes, (int)at + 1);
                info.BuiltLanes = Math.Max(info.BuiltLanes, (int)at + 1);
                if (lane is SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local inserted, _] })
                {
                    InfoOf(infos, inserted).LaneInserted = true;
                }

                if (lane.Type is not TypeConstraint.Integer)
                {
                    info.IntegerLanes = false;
                }

                // 位选择（bsl / bit / bif）只搬位，选的是什么就是什么：不算整数 lane 的证据。
                if (lane is not (SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "arm64.bsl" or "arm64.bit" or "arm64.bif" }))
                {
                    info.DefInteger |= lane.Type is TypeConstraint.Integer;
                    info.DefFloat |= lane.Type is TypeConstraint.Float;
                }

                if (!IsPassThroughLane(lane))
                {
                    info.Computed = true;
                }

                if (SemanticExpressionWalk.All(lane).Any(item => item is SemanticExpression.RuntimeIntrinsic { Name: var name } && IsSelectOrCompare(name)))
                {
                    foreach (var source in SemanticExpressionWalk.All(lane))
                    {
                        if (source is SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local selected, _] })
                        {
                            info.SelectSources.Add(selected.Id);
                        }
                    }

                    CollectValueSelectSources(lane, info.ValueSelectSources);
                }

                VisitScalar(lane, infos, fields, context, writeBytes);
                current = inner;
            }

            switch (current)
            {
                case SemanticExpression.Local peer:
                    var other = InfoOf(infos, peer);
                    info.Peers.Add(peer.Id);
                    other.Peers.Add(info.Template.Id);
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup", Arguments: [var splat] } splatIntrinsic:
                    info.NonHfaDef = true;
                    info.NoteLaneBytes(splatIntrinsic.AccessWidth);
                    if (!IsLaneScalar(splat.Type) && splat is not SemanticExpression.Constant)
                    {
                        info.MarkBad($"splat {splat.Type}");
                    }

                    Visit(splat, infos, fields, context);
                    return;
                case SemanticExpression.RuntimeIntrinsic load when VectorLoadWidth(load) is { } width:
                    info.NonHfaDef = true;
                    info.LoadWidth = Math.Max(info.LoadWidth, width);
                    // 读整颗留着、各 lane 从它取，地址怎么写（寄存器位移 `[x10, x11, lsl #4]` 也一样）都不用改。
                    foreach (var argument in load.Arguments)
                    {
                        Visit(argument, infos, fields, context);
                    }

                    return;
                case SemanticExpression.Constant or SemanticExpression.Unknown:
                    info.NonHfaDef = true;
                    return;
                case SemanticExpression.Field narrowRead when PartialReadEvidence.Read(narrowRead.Evidence) is { } partialWidth:
                    info.NonHfaDef = true;
                    var partialLaneBytes = PartialReadLaneBytes(narrowRead.Type, partialWidth, fields, context);
                    info.NoteLaneBytes(partialLaneBytes);
                    info.Lanes = Math.Max(info.Lanes, partialWidth / partialLaneBytes);
                    info.LoadWidth = Math.Max(info.LoadWidth, partialWidth);
                    if (narrowRead.Receiver is { } owner)
                    {
                        Visit(owner, infos, fields, context);
                    }

                    return;
                case SemanticExpression.Field hfaRead when HfaFloatFields(hfaRead.Type, fields, context) is { } hfaFields:
                    info.HfaFieldDef = true;
                    info.NoteLaneBytes(4);
                    info.Lanes = Math.Max(info.Lanes, hfaFields.Length);
                    info.DefFloat = true;
                    if (hfaRead.Receiver is { } hfaOwner)
                    {
                        Visit(hfaOwner, infos, fields, context);
                    }

                    return;
                // 底是按值传进来的 HFA 形参（`mov v5.16b, v0.16b; mov v5.s[1], v1.s[0]`）：各 lane 就是它的各路。
                case SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue }:
                    info.NonHfaDef = true;
                    info.NoteLaneBytes(4);
                    info.Lanes = Math.Max(info.Lanes, 2);
                    return;
                case var scalar when IsSingleScalar(scalar):
                    info.NonHfaDef = true;
                    info.NoteLaneBytes(4);
                    info.DefFloat = true;
                    VisitScalar(scalar, infos, fields, context);
                    return;
                default:
                    info.MarkBad($"base {Describe(current)}");
                    Visit(current, infos, fields, context);
                    return;
            }
        }

        /// <summary>
        /// lane 当一次运算的操作数读：运算的类型就是这条 lane 的位按什么读（`smax v0.2s, v1.2s, v0.2s` 里 `movi v0.2s, #1` 那颗
        /// 广播常量是整数 1，不是位模式 1 的 float）。转换反过来：结果是 32 位 float 的 float_convert 是 scvtf / ucvtf（操作数是整数），
        /// 结果是整数的是 fcvtzs / fcvtzu（操作数是 float）；fcm* 比的是 float；bsl / bit / bif 只搬位，不算。
        /// </summary>
        private static void RecordOperandUse(SemanticExpression parent, Dictionary<int, Info> infos)
        {
            bool? integer = parent switch
            {
                SemanticExpression.Unary { Operator: "float_convert", Type: TypeConstraint.Float { Width: 32 } } => true,
                SemanticExpression.Unary { Operator: "float_convert", Type: TypeConstraint.Integer } => false,
                SemanticExpression.RuntimeIntrinsic { Name: "arm64.bsl" or "arm64.bit" or "arm64.bif" } => null,
                SemanticExpression.RuntimeIntrinsic { Name: var name } when name.StartsWith("arm64.fcm", StringComparison.Ordinal) => false,
                SemanticExpression.RuntimeIntrinsic { Name: var name } when name.StartsWith("arm64.cm", StringComparison.Ordinal) => true,
                SemanticExpression.RuntimeIntrinsic { Name: LaneRead or LaneWrite or "arm64.lane_splat" or "arm64.dup" } => null,
                SemanticExpression.RuntimeIntrinsic or SemanticExpression.Binary or SemanticExpression.Unary =>
                    parent.Type switch
                    {
                        TypeConstraint.Integer or TypeConstraint.Enum => true,
                        TypeConstraint.Float { Width: 32 } => false,
                        _ => null
                    },
                _ => null
            };
            if (integer is not { } isInteger)
            {
                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(parent))
            {
                if (child is SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local read, _] })
                {
                    var info = InfoOf(infos, read);
                    info.UseInteger |= isInteger;
                    info.UseFloat |= !isInteger;
                }
            }
        }

        private static bool IsSelectOrCompare(string name) =>
            name is "arm64.bsl" or "arm64.bit" or "arm64.bif"
            || name.StartsWith("arm64.fcm", StringComparison.Ordinal)
            || name.StartsWith("arm64.cm", StringComparison.Ordinal);

        /// <summary>
        /// 写进 sN 的单精度标量：类型是 32 位 float，又不是宽向量写法（insert / 拷贝 / 8或16字节读）。
        /// 明确的 4 字节标量读（<c>ldr sN</c>，<c>AccessWidth == 4</c>）由 ARM64 ISA 保证仅写入 lane 0 并将高位清零，
        /// 属于合法单精度标量定义；未确定宽度的 <c>load.unknown</c>（<c>AccessWidth != 4</c>）或落在宽访存证据上的读仍不放行。
        /// </summary>
        private static bool IsSingleScalar(SemanticExpression expression) =>
            expression.Type is TypeConstraint.Float { Width: 32 }
            && expression is not (SemanticExpression.Local
                or SemanticExpression.RuntimeIntrinsic { Name: LaneWrite or "load.compound" or "arm64.lane_splat" or "arm64.dup" })
            && expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", AccessWidth: not 4 }
            && WideAccessEvidence.Read(expression.Evidence) is not { Width: > 4 };



        private static string Describe(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Name,
                SemanticExpression.Call call => $"call {call.DisplayName}",
                _ => expression.GetType().Name
            };

        /// <summary>
        /// 整颗向量的写法：insert 链、拷贝、零、广播、一条 8 / 16 字节的读；以及写 sN 的单精度标量
        /// （ARM 标量浮点写入把高 96 位清零：第 0 条 lane 是它，其余是 0）。整颗读一个值类型字段 / 元素（`v9 = this.C`）不算：
        /// 那种网 HFA 打包本来就收得成 `new Color(a.r * b.r, …)`，拆开只剩逐字段写。
        /// </summary>
        private static bool IsPackedForm(SemanticExpression value, IInstanceFieldLookup? fields, TypeKey context) =>
            value switch
            {
                _ when IsSingleScalar(value) => true,
                // 只读了结构体字段的前两条 lane（`ldr d11, [x0, #gravity]`）：这次读就是这两条 lane，不是整颗值。
                SemanticExpression.Field field when PartialReadEvidence.Read(field.Evidence) is not null => true,
                // 2/4-float HFA 字段（如 `Vector2.zero`）：若经 φ 与非 HFA 打包读汇入同一网，按字段分量拆开；纯 HFA 字段网由 Components 保持不拆。
                SemanticExpression.Field field when HfaFloatFields(field.Type, fields, context) is not null => true,
                SemanticExpression.RuntimeIntrinsic { Name: LaneWrite } => true,
                SemanticExpression.Local => true,
                // φ 上没定义的那一路（调用破坏的 v 寄存器）：哪条 lane 都没定义，不妨碍别的路按 lane 拆。
                SemanticExpression.Unknown => true,
                SemanticExpression.Constant constant => IsZero(constant) || TryBits(constant, out _),
                SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup", Arguments: [_] } => true,
                SemanticExpression.RuntimeIntrinsic load => VectorLoadWidth(load) is not null,
                _ => false
            };

        /// <summary>局部读取大结构体前 8/16 字节时推断 lane 宽度：前 16 字节恰由两个 64 位字段（double/long）铺满时为 8，否则为 4。</summary>
        private static int PartialReadLaneBytes(TypeConstraint type, int partialWidth, IInstanceFieldLookup? fields, TypeKey context)
        {
            if (partialWidth == 16
                && fields is not null
                && type is TypeConstraint.ManagedValue { Type: { } key }
                && fields.FindInstanceField(key, 0, context) is { Type: TypeConstraint.Float { Width: 64 } or TypeConstraint.Integer { Width: 64 } }
                && fields.FindInstanceField(key, 8, context) is { Type: TypeConstraint.Float { Width: 64 } or TypeConstraint.Integer { Width: 64 } })
            {
                return 8;
            }

            return 4;
        }

        /// <summary>正好由 2 / 4（或开启 <paramref name="allowTriple"/> 时 3）个紧挨着的 32 位 float 字段铺满的 HFA 值类型（8 / 12 / 16 字节）：按偏移返回字段键。</summary>
        private static FieldKey[]? HfaFloatFields(TypeConstraint type, IInstanceFieldLookup? fields, TypeKey context, bool allowTriple = false)
        {
            if (fields is null
                || type is not TypeConstraint.ManagedValue { Type: { } key }
                || fields.IsValueType(key, context) != true
                || fields.UnboxedInstanceSize(key, context) is not int size
                || !(size is 8 or 16 || (allowTriple && size == 12))
                || fields.ValueTypeInstanceFields(key, context) is not { } layout
                || layout.Length * 4 != size)
            {
                return null;
            }

            var ordered = layout.OrderBy(item => item.Offset).ToArray();
            var keys = new FieldKey[ordered.Length];
            for (var index = 0; index < ordered.Length; index++)
            {
                if (ordered[index].Offset != index * 4 || ordered[index].Type is not TypeConstraint.Float { Width: 32 })
                {
                    return null;
                }

                keys[index] = ordered[index].Key;
            }

            return keys;
        }

        /// <summary>
        /// 一次读进整颗 d / q 寄存器：<c>ldr d</c> / <c>ldr q</c>（降层写成 <c>load.unknown</c>，16 字节的也可能是 <c>load.compound</c>）。
        /// <c>ldp xA, xB</c> 的多输出令牌也是 <c>load.compound</c>（16 字节），但降层给令牌定的类型是 <c>ManagedReference(null)</c>（<c>load_result</c>）：
        /// 它是两条通用寄存器的成对读，不是装进一颗 NEON 向量寄存器的 2×64 位向量，不能当作向量拆成两个 <c>long</c>。
        /// </summary>
        private static int? VectorLoadWidth(SemanticExpression.RuntimeIntrinsic load) =>
            load.Name switch
            {
                "load.unknown" when load.AccessWidth is 8 or 16 => load.AccessWidth,
                "load.unknown" when load.AccessWidth == 0 && load.Type is TypeConstraint.Float { Width: 64 or 128 } floating => floating.Width / 8,
                "load.compound" when load.AccessWidth == 16 && load.Type is not TypeConstraint.ManagedReference => 16,
                "load.compound" when load.AccessWidth == 0 && load.Type is TypeConstraint.Float { Width: 128 } => 16,
                _ => null
            };

        private static bool IsZero(SemanticExpression.Constant constant) =>
            constant.Value switch
            {
                null => false,
                float single => single == 0f && !float.IsNegative(single),
                double wide => wide == 0d && !double.IsNegative(wide),
                ulong bits => bits == 0,
                long bits => bits == 0,
                int bits => bits == 0,
                uint bits => bits == 0,
                _ => false
            };

        /// <summary>寄存器里的一串位（整数装着的立即数）；浮点值的常量不是位模式。</summary>
        private static bool TryBits(SemanticExpression.Constant constant, out ulong bits)
        {
            switch (constant.Value)
            {
                case ulong unsigned:
                    bits = unsigned;
                    return true;
                case long signed:
                    bits = unchecked((ulong)signed);
                    return true;
                case uint unsigned:
                    bits = unsigned;
                    return true;
                case int signed:
                    bits = unchecked((uint)signed);
                    return true;
                default:
                    bits = 0;
                    return false;
            }
        }

        private static bool IsLaneScalar(TypeConstraint type) =>
            type is TypeConstraint.Float { Width: 32 or 64 } or TypeConstraint.Integer { Width: 64 or 32 or 1 } or TypeConstraint.Unknown;

        /// <summary>lane 上只是搬过来的值（另一颗向量的同一条 lane、常量、一次读）：不算这一网有运算。</summary>
        private static bool IsPassThroughLane(SemanticExpression lane) =>
            lane is SemanticExpression.Constant
                or SemanticExpression.RuntimeIntrinsic { Name: LaneRead or "load.unknown" };

        /// <summary>
        /// 拷贝 / insert 底座连起来的一网要么整网拆、要么都不动。网里每颗都要只有向量写法的定义、只被逐 lane 用，
        /// 至少一条 lane 是算出来的；lane 宽在网内一致（4 字节 .2s/.4s 或 8 字节 .2d），lane 数取网里见过的最大值（2 或 4）。
        /// </summary>
        private static bool TryForceWidth(Dictionary<int, int> forced, HashSet<int> conflicts, int id, int laneBytes)
        {
            if (conflicts.Contains(id))
            {
                return false;
            }

            if (!forced.TryGetValue(id, out var existing))
            {
                forced[id] = laneBytes;
                return true;
            }

            if (existing != laneBytes)
            {
                forced.Remove(id);
                conflicts.Add(id);
                return true;
            }

            return false;
        }

        private static Dictionary<int, (int Count, int LaneBytes)> Components(
            Dictionary<int, Info> infos,
            IReadOnlyDictionary<int, int> forced,
            IReadOnlySet<int> forcedConflicts,
            out List<List<int>> accepted)
        {
            var result = new Dictionary<int, (int Count, int LaneBytes)>();
            accepted = [];
            var seen = new HashSet<int>();
            foreach (var start in infos.Keys)
            {
                // 没有向量写法定义的局部不当起点，但仍要能被别的起点连进网里（它会让整网作废）。
                if (!infos[start].PackedDef || !seen.Add(start))
                {
                    continue;
                }

                var component = new List<int> { start };
                for (var index = 0; index < component.Count; index++)
                {
                    foreach (var peer in infos[component[index]].Peers)
                    {
                        if (seen.Add(peer))
                        {
                            component.Add(peer);
                        }
                    }
                }

                var members = component.Select(id => infos[id]).ToList();
                if (component.Any(forcedConflicts.Contains))
                {
                    continue;
                }

                var distinctWidths = members.Select(member => member.LaneBytes)
                    .Concat(component.Where(id => forced.TryGetValue(id, out var fw) && fw > 0).Select(id => forced[id]))
                    .Where(bytes => bytes > 0)
                    .Distinct()
                    .ToList();
                if (distinctWidths.Count > 1)
                {
                    if (TraceRejections)
                    {
                        Console.Error.WriteLine(
                            $"[lanesplit-reject] {string.Join(",", members.Select(member => $"#{member.Template.Id}"))} ← mixed lane widths");
                    }

                    continue;
                }

                var laneBytes = distinctWidths.Count == 1 ? distinctWidths[0] : 4;
                var acceptedByLaneWidth = laneBytes == 8
                    ? members.Any(member => member.Computed
                        || forced.ContainsKey(member.Template.Id)
                        || member.WideLaneRead && (members.Max(peer => peer.MaxLaneRead) >= 1 || members.Any(peer => peer.LaneInserted)))
                        && (members.Max(peer => peer.BuiltLanes) >= 2
                            || members.Max(peer => peer.MaxLaneRead) >= 1
                            || members.Max(peer => peer.LoadWidth) == 16
                            || members.Max(peer => peer.StoreWidth) == 16)
                    : members.Any(member => member.Computed
                        || forced.ContainsKey(member.Template.Id)
                        // 整网都只读第 0 条 lane、也没插进别的向量的就是一个标量（`str q0` 只是搬整个寄存器，`fmul v.4s, v.4s, v1.s[0]` 读的也是它）：拆了只是多三个 0，这段栈也从此看着像四个 float。
                        || member.WordLaneRead && (members.Max(peer => peer.MaxLaneRead) >= 1 || members.Any(peer => peer.LaneInserted))
                        // 写 sN 的标量按 q 溅出去（`stp q5, q4, [sp]`）：寄存器里其余 lane 是 0，溅出去的是一颗向量。
                        || member.WideStored && member.DefFloat && (members.Max(peer => peer.MaxLaneRead) >= 1 || members.Any(peer => peer.LaneInserted || peer.BuiltLanes >= 2))
                        || member.LaneRead && member.MaxLaneRead >= Math.Max(1, members.Max(peer => peer.LoadWidth) / 8));
                // 纯搬运（ldr q; str q 抄一段结构体，没有一处按 lane 读、也没有算出来的 lane）不拆。
                if (members.Any(member => member.Bad || !member.PackedDef)
                    || (members.Any(member => member.HfaFieldDef) && !members.Any(member => member.NonHfaDef))
                    || !acceptedByLaneWidth
                    || members.Any(member => member.AddressPeers.Any(address => infos.TryGetValue(address, out var peer) && peer.PackedDef)))
                {
                    if (TraceRejections && members.Any(member => member.Computed || member.LaneRead))
                    {
                        var culprit = members.FirstOrDefault(member => member.Bad || !member.PackedDef);
                        Console.Error.WriteLine(
                            $"[lanesplit-reject] {string.Join(",", members.Select(member => $"#{member.Template.Id}"))}"
                            + $" ← #{culprit?.Template.Id}: {(culprit is null ? "address" : culprit.Reason ?? "no packed def")}");
                    }

                    continue;
                }

                var lanes = Math.Max(
                    members.Max(member => member.Lanes),
                    Math.Max(
                        members.Max(member => member.LoadWidth) / laneBytes,
                        members.Max(member => member.StoreWidth) / laneBytes));
                var count = laneBytes == 8
                    ? (lanes <= 2 ? 2 : 0)
                    : (lanes <= 2 ? 2 : lanes <= 4 ? 4 : 0);
                if (count == 0)
                {
                    continue;
                }

                // lane 的类型按定义里写进去的值定：读侧 compound_part 一律标成 float，说明不了什么。
                // 同一网里既有整数 lane（fcvtzs 的结果）又有浮点 lane 时，拆开的局部只能定一种，截断 / 转换会被吞掉：不拆。
                var integerDefs = members.Any(member => member.DefInteger);
                var floatDefs = members.Any(member => member.DefFloat);
                var integerUses = members.Any(member => member.UseInteger);
                var floatUses = members.Any(member => member.UseFloat);
                // 定义只给了位（常量广播、整颗读、拷贝）时 lane 按什么读由写到哪里定：都写进整数字段就是整数 lane；
                // 既写进整数又当 float 用的说不清，不拆（拆成 float 会把 1 写成 `(int)1E-45f`）。
                if (!integerDefs && !floatDefs && integerUses && floatUses)
                {
                    if (TraceRejections)
                    {
                        Console.Error.WriteLine(
                            $"[lanesplit-reject] {string.Join(",", members.Select(member => $"#{member.Template.Id}"))} ← bit lanes used as both integer and float");
                    }

                    continue;
                }

                var integerLanes = integerDefs || !floatDefs && integerUses;
                if (integerDefs && floatDefs)
                {
                    if (TraceRejections)
                    {
                        Console.Error.WriteLine(
                            $"[lanesplit-reject] {string.Join(",", members.Select(member => $"#{member.Template.Id}"))} ← mixed integer / float lanes");
                    }

                    continue;
                }

                foreach (var member in members)
                {
                    member.IntegerLanes = integerLanes;
                    result[member.Template.Id] = (count, laneBytes);
                }

                accepted.Add(component);
            }

            return result;
        }

        // ------------------------------------------------------------------ 写的形状

        /// <summary>写进内存的值（实参在底座之前）与各自在写里的字节位移；不是这几种写时为 null。</summary>
        private static List<(SemanticExpression Value, long Displacement)>? StoreValues(SemanticStatement.StoreIntrinsic store)
        {
            var width = Math.Max(store.AccessWidth, 0);
            return (store.Name, store.Arguments) switch
            {
                ("store.unknown", [var value, _]) => [(value, 0)],
                ("store.unknown", [var value, _, SemanticExpression.Constant]) => [(value, 0)],
                ("store.compound", [var value, _]) => [(value, 0)],
                ("store.compound", [var value, _, SemanticExpression.Constant]) => [(value, 0)],
                ("store.compound", [var first, var second, _]) when width > 0 => [(first, 0), (second, width / 2)],
                ("store.compound", [var first, var second, _, SemanticExpression.Constant]) when width > 0 => [(first, 0), (second, width / 2)],
                _ => null
            };
        }

        /// <summary>每一路写的宽度：成对写的 <c>AccessWidth</c> 是两路的总宽（<c>stp d3, d4</c> 是 16，第二路在 +8）。</summary>
        private static int LaneStoreWidth(SemanticStatement.StoreIntrinsic store, List<(SemanticExpression Value, long Displacement)> values) =>
            store.AccessWidth / Math.Max(values.Count, 1);

        private static IEnumerable<SemanticExpression> StoreAddress(SemanticStatement.StoreIntrinsic store) =>
            store.Arguments.Skip(StoreValues(store)?.Count ?? 0);

        // ------------------------------------------------------------------ 改写

        private sealed class Rewriter(
            Dictionary<int, SemanticExpression.Local[]> lanes,
            Dictionary<int, int> laneWidths,
            Func<int> nextId,
            IInstanceFieldLookup? fields,
            TypeKey context)
        {
            public List<SemanticStatement> Rewrite(SemanticStatement statement)
            {
                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
                        when lanes.TryGetValue(target.Id, out var targetLanes):
                        return Define(targetLanes, laneWidths[target.Id], value, assign.Evidence);
                    case SemanticStatement.StoreIntrinsic store when StoreValues(store) is { } values
                        && values.Any(pair => pair.Value is SemanticExpression.Local local && lanes.ContainsKey(local.Id)):
                        return SplitStore(store, values);
                    default:
                        var rewritten = SemanticExpressionRewrite.Statement(statement, Lane);
                        return [rewritten];
                }
            }

            private SemanticExpression Lane(SemanticExpression node)
            {
                switch (node)
                {
                    case SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "arm64.faddp",
                        Arguments: [SemanticExpression.Local faddpLocal],
                        Type: TypeConstraint.Float { Width: (32 or 64) and var faddpBits }
                    } pairwise
                        when lanes.TryGetValue(faddpLocal.Id, out var faddpSplit)
                            && faddpSplit.Length >= 2
                            && laneWidths[faddpLocal.Id] == faddpBits / 8:
                        return new SemanticExpression.Binary("+f", faddpSplit[0], faddpSplit[1], pairwise.Type, pairwise.Evidence);
                    case SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local local, var index] } read
                        when lanes.TryGetValue(local.Id, out var split) && SemanticConstants.TryInt64(index, out var lane):
                        return lane < split.Length ? split[lane] : Zero(split[0].Type, read.Evidence);
                    // 不拆的那一网里留下来的 insert（目标那一网作废了，这句原样留着）：插进去的值位置上直接写着的向量局部是它的第 0 条 lane
                    // （`mov v20.s[1], v29.s[0]`）。普查按这个给它记了一次 lane 读（CensusPacked 里的 VisitScalar），它照样会被拆——
                    // 这里不跟着换的话，拆完之后这一处读的就是一颗没有定义的局部。
                    case SemanticExpression.RuntimeIntrinsic { Name: LaneWrite, Arguments: [var basis, var at, SemanticExpression.Local inserted] } write
                        when lanes.ContainsKey(inserted.Id):
                        return write with { Arguments = [basis, at, ScalarView(inserted)] };
                    case SemanticExpression.Binary binary when ScalarFloatLaneBytes(binary) is > 0 and var binaryLaneBytes:
                        var left = ScalarView(binary.Left, binaryLaneBytes);
                        var right = ScalarView(binary.Right, binaryLaneBytes);
                        return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                            ? node
                            : binary with { Left = left, Right = right };
                    case SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ssa.select" or "cselect",
                        Arguments: [var condition, var whenTrue, var whenFalse],
                        Type: TypeConstraint.Float { Width: 32 or 64 } or TypeConstraint.Integer { Width: <= 32 }
                    } selected:
                    {
                        var selectLaneBytes = selected.Type is TypeConstraint.Float { Width: 64 } ? 8 : 4;
                        var yes = ScalarView(whenTrue, selectLaneBytes);
                        var no = ScalarView(whenFalse, selectLaneBytes);
                        return ReferenceEquals(yes, whenTrue) && ReferenceEquals(no, whenFalse)
                            ? node
                            : selected with { Arguments = [condition, yes, no] };
                    }

                    case SemanticExpression.Unary
                    {
                        Operator: "-" or "neg" or "-f" or "abs" or "sqrt",
                        Operand: var scalarOperand,
                        Type: TypeConstraint.Float { Width: 32 or 64 } unaryFloat
                    } scalarUnary:
                    {
                        var narrowed = ScalarView(scalarOperand, unaryFloat.Width / 8);
                        return ReferenceEquals(narrowed, scalarOperand)
                            ? node
                            : scalarUnary with { Operand = narrowed };
                    }

                    case SemanticExpression.Unary
                    {
                        Operator: "float_convert",
                        Operand: var convertOperand,
                        Type: TypeConstraint.Float { Width: 32 or 64 } or TypeConstraint.Integer { Width: 32 or 64 }
                    } convertUnary:
                    {
                        var narrowed = ScalarView(convertOperand);
                        return ReferenceEquals(narrowed, convertOperand)
                            ? node
                            : convertUnary with { Operand = narrowed };
                    }

                    case SemanticExpression.Unary
                    {
                        Operator: "bit_cast",
                        Operand: var bitCastOperand,
                        Type: TypeConstraint.Integer { Width: (32 or 64) and var bitCastWidth }
                    } bitCastUnary:
                    {
                        var narrowed = ScalarView(bitCastOperand, bitCastWidth / 8);
                        if (ReferenceEquals(narrowed, bitCastOperand))
                        {
                            return node;
                        }

                        // 源向量本就是整数通道时，第 0 条 lane 本身已是整数值，直接剥去 bit_cast；浮点通道则保留 bit_cast（即 SingleToInt32Bits）。
                        return narrowed.Type is TypeConstraint.Integer
                            ? narrowed
                            : bitCastUnary with { Operand = narrowed };
                    }

                    case SemanticExpression.Call { Arguments: var callArgs, ParameterTypes: { IsDefaultOrEmpty: false } callParams } call:
                    {
                        var rewrittenArgs = RewriteCallArguments(callArgs, callParams);
                        return rewrittenArgs.IsDefault ? node : call with { Arguments = rewrittenArgs };
                    }

                    case SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, Arguments: var newArgs, ParameterTypes: { IsDefaultOrEmpty: false } newParams } created:
                    {
                        var rewrittenArgs = RewriteCallArguments(newArgs, newParams);
                        return rewrittenArgs.IsDefault ? node : created with { Arguments = rewrittenArgs };
                    }

                    case SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, ParameterTypes.IsDefaultOrEmpty: true, Arguments: var hfaArgs } created
                        when HfaFloatFields(created.Type, fields, context, allowTriple: true) is { } hfa && hfa.Length == hfaArgs.Length:
                    {
                        ImmutableArray<SemanticExpression>.Builder? builder = null;
                        for (var index = 0; index < hfaArgs.Length; index++)
                        {
                            var updated = ScalarView(hfaArgs[index]);
                            if (!ReferenceEquals(updated, hfaArgs[index]))
                            {
                                (builder ??= hfaArgs.ToBuilder())[index] = updated;
                            }
                        }

                        return builder is null ? node : created with { Arguments = builder.ToImmutable() };
                    }
                    case SemanticExpression.RuntimeIntrinsic helper when IsRegisterBlindHelper(helper) && helper.Arguments.Length > 0:
                        var arguments = helper.Arguments.Select(arg => ScalarView(arg)).ToImmutableArray();
                        return arguments.SequenceEqual(helper.Arguments) ? node : helper with { Arguments = arguments };
                    case SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "abi.return_cast",
                        Arguments: [SemanticExpression.Local returned],
                        Type: TypeConstraint.Float { Width: 32 or 64 } or TypeConstraint.Integer { Width: <= 32 }
                    } cast when lanes.ContainsKey(returned.Id):
                        return cast with { Arguments = [ScalarView(returned, cast.Type is TypeConstraint.Float { Width: 64 } ? 8 : 4)] };
                    default:
                        return node;
                }
            }

            /// <summary>标量位置上直接用的向量局部：第 0 条 lane（sN / dN 视图）。</summary>
            private SemanticExpression ScalarView(SemanticExpression expression, int expectedLaneBytes = 0) =>
                expression is SemanticExpression.Local local
                && lanes.TryGetValue(local.Id, out var split)
                && (expectedLaneBytes == 0 || laneWidths[local.Id] == expectedLaneBytes)
                    ? split[0]
                    : expression;

            private ImmutableArray<SemanticExpression> RewriteCallArguments(
                ImmutableArray<SemanticExpression> arguments,
                ImmutableArray<TypeConstraint> parameters)
            {
                ImmutableArray<SemanticExpression>.Builder? builder = null;
                for (var index = 0; index < arguments.Length && index < parameters.Length; index++)
                {
                    if (!IsScalarLaneParameter(parameters[index]))
                    {
                        continue;
                    }

                    var updated = ScalarView(arguments[index]);
                    if (!ReferenceEquals(updated, arguments[index]))
                    {
                        (builder ??= arguments.ToBuilder())[index] = updated;
                    }
                }

                return builder is null ? default : builder.ToImmutable();
            }

            private SemanticExpression RewriteLane(SemanticExpression expression) =>
                SemanticExpressionRewrite.Expression(expression, Lane);

            private List<SemanticStatement> Define(SemanticExpression.Local[] target, int laneBytes, SemanticExpression value, EvidenceSet evidence)
            {
                var result = new List<SemanticStatement>();
                var values = LanesOf(value, target.Length, laneBytes, target[0].Type, result);
                // 后面的 lane 读到前面已经改写过的同一颗向量的 lane 时，先全算进临时量（insert 链读的都是旧值）。
                var needsTemporaries = Enumerable.Range(1, target.Length - 1)
                    .Any(later => Enumerable.Range(0, later)
                        .Any(earlier => !ReferenceEquals(values[earlier], target[earlier])
                            && Mentions(values[later], target[earlier].Id)));
                if (needsTemporaries)
                {
                    var temporaries = new SemanticExpression.Local[target.Length];
                    for (var lane = 0; lane < target.Length; lane++)
                    {
                        if (ReferenceEquals(values[lane], target[lane]))
                        {
                            continue;
                        }

                        temporaries[lane] = new SemanticExpression.Local(nextId(), null, target[lane].Type, evidence);
                        result.Add(new SemanticStatement.Assign(temporaries[lane], values[lane], evidence));
                    }

                    for (var lane = 0; lane < target.Length; lane++)
                    {
                        if (temporaries[lane] is { } temporary)
                        {
                            result.Add(new SemanticStatement.Assign(target[lane], temporary, evidence));
                        }
                    }

                    return result;
                }

                for (var lane = 0; lane < target.Length; lane++)
                {
                    if (!ReferenceEquals(values[lane], target[lane]))
                    {
                        result.Add(new SemanticStatement.Assign(target[lane], values[lane], evidence));
                    }
                }

                return result;
            }

            private SemanticExpression[] LanesOf(SemanticExpression value, int count, int laneBytes, TypeConstraint element, List<SemanticStatement> prelude)
            {
                var inserts = new List<(int Lane, SemanticExpression Value)>();
                var current = value;
                while (current is SemanticExpression.RuntimeIntrinsic { Name: LaneWrite, Arguments: [var inner, var index, var lane] }
                    && SemanticConstants.TryInt64(index, out var at))
                {
                    inserts.Add(((int)at, lane));
                    current = inner;
                }

                var result = new SemanticExpression[count];
                switch (current)
                {
                    case SemanticExpression.Local local when lanes.TryGetValue(local.Id, out var source):
                        for (var lane = 0; lane < count; lane++)
                        {
                            result[lane] = lane < source.Length ? source[lane] : Zero(element, local.Evidence);
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup", Arguments: [var splat] }:
                        var scalar = splat is SemanticExpression.Constant broadcast ? LaneConstant(broadcast, element) : RewriteLane(splat);
                        Array.Fill(result, scalar);
                        break;
                    case SemanticExpression.RuntimeIntrinsic load when VectorLoadWidth(load) is { } width:
                        // 读本身留成整颗读、各 lane 从它取（同一点上的纯读，抄进每条 lane 也一样）：值类型元素 / 字段起点上
                        // 4 字节的 float 读会被当成整颗 HFA（由使用处投影），整颗读的 lane 才认得回 `colors[i].r`。
                        // 不另立一颗局部装它：那颗局部只能定成 f128，发出来是 `double`。
                        // 帧上的重读例外：栈槽转发只认「局部 = 读」这一句，按 lane 拼回溅进去的那几段（读内位移记给令牌），
                        // 抄进 lane 里的读它看不见，溅出去的 splat 就成了 `load.compound(...)` 残留。
                        var whole = RewriteLane(load);
                        if (IsFrameAddress(load.Arguments[0]))
                        {
                            var token = new SemanticExpression.Local(nextId(), null, load.Type, load.Evidence);
                            prelude.Add(new SemanticStatement.Assign(token, whole, load.Evidence));
                            whole = token;
                        }

                        for (var lane = 0; lane < count; lane++)
                        {
                            result[lane] = lane * laneBytes < width
                                ? new SemanticExpression.RuntimeIntrinsic(
                                    LaneRead,
                                    [whole, new SemanticExpression.Constant((long)lane, new TypeConstraint.Integer(32, Signedness.Signed, load.Evidence), load.Evidence)],
                                    element,
                                    load.Evidence)
                                {
                                    AccessWidth = laneBytes == 8 ? 8 : 0
                                }
                                : Zero(element, load.Evidence);
                        }

                        break;
                    case SemanticExpression.Constant immediate when TryBits(immediate, out var bits):
                        // `movi d, #imm` / `fmov d, x`：32 位 lane 拆成低/高 32 位；64 位 lane 低 64 位是第 0 条、其余是 0。
                        for (var lane = 0; lane < count; lane++)
                        {
                            if (laneBytes == 8)
                            {
                                result[lane] = lane == 0
                                    ? LaneConstant(immediate with { Value = unchecked((long)bits) }, element)
                                    : Zero(element, immediate.Evidence);
                            }
                            else
                            {
                                var piece = lane < 2 ? unchecked((uint)(bits >> (32 * lane))) : 0u;
                                result[lane] = LaneConstant(immediate with { Value = (long)piece }, element);
                            }
                        }

                        break;
                    case SemanticExpression.Constant zero:
                        Array.Fill(result, IsZero(zero) ? Zero(element, zero.Evidence) : LaneConstant(zero, element));
                        break;
                    case SemanticExpression.Unknown undefined:
                        Array.Fill(result, undefined with { Type = element });
                        break;
                    case SemanticExpression.Field narrowRead when PartialReadEvidence.Read(narrowRead.Evidence) is { } partialWidth:
                        var field = RewriteLane(narrowRead);
                        for (var lane = 0; lane < count; lane++)
                        {
                            result[lane] = lane * laneBytes < partialWidth
                                ? new SemanticExpression.RuntimeIntrinsic(
                                    LaneRead,
                                    [field, new SemanticExpression.Constant((long)lane, new TypeConstraint.Integer(32, Signedness.Signed, narrowRead.Evidence), narrowRead.Evidence)],
                                    element,
                                    narrowRead.Evidence)
                                {
                                    AccessWidth = laneBytes == 8 ? 8 : 0
                                }
                                : Zero(element, narrowRead.Evidence);
                        }

                        break;
                    case SemanticExpression.Field hfaRead when HfaFloatFields(hfaRead.Type, fields, context) is { } hfaKeys:
                        var hfaField = RewriteLane(hfaRead);
                        for (var lane = 0; lane < count; lane++)
                        {
                            result[lane] = lane < hfaKeys.Length
                                ? new SemanticExpression.Field(hfaKeys[lane], hfaField, false, new TypeConstraint.Float(32, hfaRead.Evidence), hfaRead.Evidence)
                                : Zero(element, hfaRead.Evidence);
                        }

                        break;
                    case var single when IsSingleScalar(single):
                        result[0] = RewriteLane(single);
                        for (var lane = 1; lane < count; lane++)
                        {
                            result[lane] = Zero(element, single.Evidence);
                        }

                        break;

                    default:
                        for (var lane = 0; lane < count; lane++)
                        {
                            result[lane] = new SemanticExpression.RuntimeIntrinsic(
                                LaneRead,
                                [current, new SemanticExpression.Constant((long)lane, new TypeConstraint.Integer(32, Signedness.Signed, current.Evidence), current.Evidence)],
                                element,
                                current.Evidence)
                            {
                                AccessWidth = laneBytes == 8 ? 8 : 0
                            };
                        }

                        break;
                }

                // 链从外往里收的：最里面那次 insert 先生效。
                for (var index = inserts.Count - 1; index >= 0; index--)
                {
                    var (lane, inserted) = inserts[index];
                    if (lane < count)
                    {
                        result[lane] = ScalarView(RewriteLane(inserted));
                    }
                }

                return result;
            }

            private List<SemanticStatement> SplitStore(
                SemanticStatement.StoreIntrinsic store,
                List<(SemanticExpression Value, long Displacement)> values)
            {
                var address = StoreAddress(store).ToArray();
                var baseExpression = RewriteLane(address[0]);
                var offset = address.Length > 1 && SemanticConstants.TryInt64(address[1], out var at) ? at : 0L;
                var offsetType = address.Length > 1 ? address[1].Type : new TypeConstraint.Integer(64, Signedness.Unknown, store.Evidence);
                var result = new List<SemanticStatement>();
                foreach (var (value, displacement) in values)
                {
                    if (value is SemanticExpression.Local local && lanes.TryGetValue(local.Id, out var split))
                    {
                        var laneBytes = laneWidths[local.Id];
                        var written = store.AccessWidth > 0 ? LaneStoreWidth(store, values) / laneBytes : split.Length;
                        for (var lane = 0; lane < written && lane < split.Length; lane++)
                        {
                            result.Add(new SemanticStatement.StoreIntrinsic(
                                "store.unknown",
                                [split[lane], baseExpression, new SemanticExpression.Constant(offset + displacement + (long)laneBytes * lane, offsetType, store.Evidence)],
                                store.Evidence)
                            {
                                AccessWidth = laneBytes
                            });
                        }

                        continue;
                    }

                    result.Add(new SemanticStatement.StoreIntrinsic(
                        "store.unknown",
                        [RewriteLane(value), baseExpression, new SemanticExpression.Constant(offset + displacement, offsetType, store.Evidence)],
                        store.Evidence)
                    {
                        AccessWidth = LaneStoreWidth(store, values)
                    });
                }

                return result;
            }

            private static SemanticExpression LaneConstant(SemanticExpression.Constant constant, TypeConstraint element)
            {
                if (element is not TypeConstraint.Float floating)
                {
                    return constant with { Type = element };
                }

                if (floating.Width == 64)
                {
                    return constant.Value switch
                    {
                        double => constant with { Type = element },
                        float narrow => constant with { Value = (double)narrow, Type = element },
                        _ when SemanticConstants.TryInt64(constant, out var bits) =>
                            constant with { Value = BitConverter.Int64BitsToDouble(bits), Type = element },
                        _ => constant with { Type = element }
                    };
                }

                return constant.Value switch
                {
                    float => constant with { Type = element },
                    double wide => constant with { Value = (float)wide, Type = element },
                    _ when SemanticConstants.TryInt64(constant, out var bits) =>
                        constant with { Value = BitConverter.Int32BitsToSingle(unchecked((int)bits)), Type = element },
                    _ => constant with { Type = element }
                };
            }

            private static bool Mentions(SemanticExpression expression, int id) =>
                SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Local { Id: var other } && other == id);
        }

        /// <summary>栈帧上的地址：帧指针局部（降层命名 <c>sp</c>）或它加减常数。</summary>
        private static bool IsFrameAddress(SemanticExpression address) =>
            address switch
            {
                SemanticExpression.Local { PreferredName: "sp" or "x29" or "fp" } => true,
                SemanticExpression.Binary { Operator: "+" or "-" } binary =>
                    binary.Left is SemanticExpression.Constant && IsFrameAddress(binary.Right)
                    || binary.Right is SemanticExpression.Constant && IsFrameAddress(binary.Left),
                _ => false
            };

        private static SemanticExpression Zero(TypeConstraint element, EvidenceSet evidence) =>
            element switch
            {
                TypeConstraint.Float { Width: 64 } => new SemanticExpression.Constant(0.0, element, evidence),
                TypeConstraint.Float => new SemanticExpression.Constant(0f, element, evidence),
                _ => new SemanticExpression.Constant(0L, element, evidence)
            };

        private static void NoteStoreFieldValueKind(
            Info stored,
            SemanticExpression[] storeAddr,
            long valueDisplacement,
            int width,
            IInstanceFieldLookup fields,
            TypeKey context)
        {
            if (storeAddr.Length == 0 || width % 4 != 0)
            {
                return;
            }

            var baseExpr = storeAddr[0];
            var baseOffset = storeAddr.Length > 1 && SemanticConstants.TryInt64(storeAddr[1], out var extra) ? extra : 0L;
            if (baseExpr is SemanticExpression.Binary { Operator: "+" or "-", Left: var lhs, Right: var rhs }
                && SemanticConstants.TryInt64(rhs, out var binDelta))
            {
                baseExpr = lhs;
                baseOffset += ((SemanticExpression.Binary)storeAddr[0]).Operator == "-" ? -binDelta : binDelta;
            }

            // 排除 TypeInfo* 静态字段区基址，只按托管实例/值指针查询实例字段元数据
            if (baseExpr is SemanticExpression.RuntimeIntrinsic { Name: var intrName }
                && (intrName.StartsWith("metadata.type:", StringComparison.Ordinal) || intrName.StartsWith("typeof:", StringComparison.Ordinal)))
            {
                return;
            }

            var owner = baseExpr.Type switch
            {
                TypeConstraint.ManagedReference { Type: var r } => r,
                TypeConstraint.ManagedByRef { Type: var b } => b,
                TypeConstraint.ManagedValue { Type: var v } => v,
                _ => (TypeKey?)null
            };
            if (owner is not { } ownerType || string.IsNullOrEmpty(ownerType.Name))
            {
                return;
            }

            var slots = width / 4;
            var allInt = true;
            var allFloat = true;
            for (var k = 0; k < slots; k++)
            {
                var fieldOffset = baseOffset + valueDisplacement + k * 4L;
                if (fields.FindInstanceField(ownerType, fieldOffset, context) is not { } binding)
                {
                    return;
                }

                allInt &= binding.Type is TypeConstraint.Integer { Width: 32 } or TypeConstraint.Enum;
                allFloat &= binding.Type is TypeConstraint.Float { Width: 32 };
            }

            if (allInt)
            {
                stored.UseInteger = true;
            }
            else if (allFloat)
            {
                stored.UseFloat = true;
            }
        }

        private static void CollectValueSelectSources(SemanticExpression expr, HashSet<int> targets)
        {
            switch (expr)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bsl", Arguments: [_, var bslTrue, var bslFalse] }:
                    AddLaneReadLocals(bslTrue, targets);
                    AddLaneReadLocals(bslFalse, targets);
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bit" or "arm64.bif", Arguments: [var bitDest, var bitSrc, _] }:
                    AddLaneReadLocals(bitDest, targets);
                    AddLaneReadLocals(bitSrc, targets);
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var selTrue, var selFalse] }:
                    AddLaneReadLocals(selTrue, targets);
                    AddLaneReadLocals(selFalse, targets);
                    break;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                CollectValueSelectSources(child, targets);
            }

            static void AddLaneReadLocals(SemanticExpression branch, HashSet<int> set)
            {
                if (branch is SemanticExpression.RuntimeIntrinsic { Name: LaneRead, Arguments: [SemanticExpression.Local loc, _] })
                {
                    set.Add(loc.Id);
                }
                else if (branch is SemanticExpression.Local direct)
                {
                    set.Add(direct.Id);
                }
            }
        }

        private static void PropagateLaneValueKinds(Dictionary<int, Info> infos)
        {
            bool changed;
            do
            {
                changed = false;
                foreach (var info in infos.Values)
                {
                    var intEvidence = info.UseInteger && !info.UseFloat && !info.DefFloat;
                    var floatEvidence = info.UseFloat && !info.UseInteger && !info.DefInteger;
                    if (!intEvidence && !floatEvidence)
                    {
                        continue;
                    }

                    foreach (var neighborId in info.Peers.Concat(info.ValueSelectSources))
                    {
                        if (!infos.TryGetValue(neighborId, out var neighbor))
                        {
                            continue;
                        }

                        if (intEvidence && !neighbor.UseInteger && !neighbor.UseFloat && !neighbor.DefFloat)
                        {
                            neighbor.UseInteger = true;
                            changed = true;
                        }
                        else if (floatEvidence && !neighbor.UseFloat && !neighbor.UseInteger && !neighbor.DefInteger)
                        {
                            neighbor.UseFloat = true;
                            changed = true;
                        }
                    }
                }
            }
            while (changed);
        }
    }
}
