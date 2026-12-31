using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.Simd;

public readonly record struct UnifiedSimdScalarizerResult(SemanticMethod Method, int Folded);

/// <summary>
/// 统一 SIMD / 向量通道标量化与低层位重解释折叠引擎（Dimension 8A）：
/// 以架构无关的位/通道代数规则，将遗留的标量化向量比较掩码、冗余引用位强转、
/// 结构体通道投影与死向量打包/浮点拆分调用收口为标准托管 IR：
/// <list type="number">
/// <item><b>SIMD 标量比较掩码代数</b>：<c>arm64.cmeq / cmgt / cmge / cmhi / cmhs / fcmeq / fcmgt / fcmge / fcmlt / fcmle</c>
/// 产出的全 1 (<c>-1</c>) / 全 0 (<c>0</c>) 掩码配合 <c>~mask &amp; 1</c>、<c>mask &amp; 1</c>、<c>mask != 0</c>、<c>mask == 0</c>，
/// 直接降为条件选择 <c>ssa.select(cond, 1, 0)</c> 或标准布尔比较 <c>a op b</c>。</item>
/// <item><b>托管引用冗余 <c>bit_cast</c> 消解</b>：编译器经浮点/NEON 寄存器中转指针产生的
/// <c>bit_cast(refExpr)</c>（外层仍按托管引用消费）直接穿透回 <c>refExpr</c>，消除 <c>FromPointer(bit_cast(str))</c>。</item>
/// <item><b>值类型结构体通道投影</b>：<c>load.compound_part(structVal, lane)</c> 在目标字段于 <c>lane * elemBytes</c>
/// 唯一匹配且类型宽度兼容时直接投影为 <c>structVal.field</c>；双 32 位打包结构体（如 <c>Vector2Int</c>）上
/// <c>(v - (k &amp; maskLoZero)) &gt;&gt;u 32</c>（低 32 位全零无借位）精确降为 <c>v.y - (int)((ulong)(k &amp; maskLoZero) &gt;&gt; 32)</c>。</item>
/// <item><b>死 <c>insert.compound_part</c> 与纯标量死 <c>call.modf</c> 清理</b>：无读者的纯向量通道打包与已折叠后的死
/// <c>call.modf(x, scalarDouble)</c> 赋值直接清掉。</item>
/// </list>
/// </summary>
public static class UnifiedSimdScalarizer
{
    public static UnifiedSimdScalarizerResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fields = null,
        bool projectCompoundParts = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var initiallyReadLocals = new HashSet<int>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            CollectReads(stmt, initiallyReadLocals);
        }

        var folded = 0;
        var (afterMixedSplit, splitFolded) = SplitMixedWidthLaneInserts(method);
        if (splitFolded > 0)
        {
            method = afterMixedSplit;
            folded += splitFolded;
        }

        var declaring = method.Method.DeclaringType;
        var assignments = SemanticDefinitions.Collect(method);
        var boolMaskOnlyLocals = CollectBooleanMaskOnlyLocals(method, assignments);
        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var blockChanged = false;
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var stmt in block.Statements)
            {
                var curStmt = stmt;
                if (curStmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local maskTarget,
                        Value: SemanticExpression.Binary { Operator: "|" or "&" } maskRhs
                    } maskAssign
                    && boolMaskOnlyLocals.Contains(maskTarget.Id)
                    && TryExtractSimdCompareCondition(maskRhs, assignments, out var maskCond))
                {
                    curStmt = maskAssign with
                    {
                        Target = maskTarget with { Type = maskCond.Type },
                        Value = maskCond
                    };
                    folded++;
                }

                var next = SemanticExpressionRewrite.Statement(curStmt, expr => RewriteExpression(expr, fields, declaring, assignments, boolMaskOnlyLocals, projectCompoundParts, ref folded));
                blockChanged |= !ReferenceEquals(next, stmt);
                builder.Add(next);
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        var current = rewrittenBlocks.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewrittenBlocks);

        // 清理本次重写中失去读者的纯 `insert.compound_part` 链与已失去指针语义的纯标量死 `call.modf(x, double)` 赋值。
        if (!method.SuppressDeadCodePruning)
        {
            var (afterDead, deadDropped) = DropDeadSimdAndModfAssigns(current, initiallyReadLocals);
            if (deadDropped > 0)
            {
                current = afterDead;
                folded += deadDropped;
            }
        }

        if (folded == 0)
        {
            return new UnifiedSimdScalarizerResult(method, 0);
        }

        var guarded = SemanticDefUse.Guard(method, current, nameof(UnifiedSimdScalarizer));
        return ReferenceEquals(guarded, method) && !ReferenceEquals(current, method)
            ? new UnifiedSimdScalarizerResult(method, 0)
            : new UnifiedSimdScalarizerResult(guarded, folded);
    }

    private static SemanticExpression RewriteExpression(
        SemanticExpression expr,
        IInstanceFieldLookup? fields,
        TypeKey declaring,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        HashSet<int> boolMaskOnlyLocals,
        bool projectCompoundParts,
        ref int folded)
    {
        if (expr is SemanticExpression.Local maskLoc && boolMaskOnlyLocals.Contains(maskLoc.Id))
        {
            var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, maskLoc.Evidence);
            return maskLoc.Type is TypeConstraint.Integer { Width: 1 } ? maskLoc : maskLoc with { Type = boolType };
        }

        // 1. SIMD 比较掩码 `& 1` / `~mask & 1` → `ssa.select(cond, 1, 0)`
        if (expr is SemanticExpression.Binary { Operator: "&" } bitAnd)
        {
            SemanticExpression? maskExpr = null;
            if (SemanticConstants.TryInt64(bitAnd.Right, out var r1) && r1 == 1)
            {
                maskExpr = bitAnd.Left;
            }
            else if (SemanticConstants.TryInt64(bitAnd.Left, out var l1) && l1 == 1)
            {
                maskExpr = bitAnd.Right;
            }

            if (maskExpr is SemanticExpression.Local bLoc && boolMaskOnlyLocals.Contains(bLoc.Id))
            {
                folded++;
                return bLoc with { Type = new TypeConstraint.Integer(1, Signedness.Unsigned, bLoc.Evidence) };
            }

            if (maskExpr is not null && TryExtractSimdCompareCondition(maskExpr, assignments, out var condition))
            {
                folded++;
                var one = new SemanticExpression.Constant(1L, bitAnd.Type, bitAnd.Evidence);
                var zero = new SemanticExpression.Constant(0L, bitAnd.Type, bitAnd.Evidence);
                return new SemanticExpression.RuntimeIntrinsic("ssa.select", [condition, one, zero], bitAnd.Type, bitAnd.Evidence);
            }
        }

        // 2. SIMD 比较掩码与 0 判等/判不等：`mask != 0` / `mask == 0` → `cond` / `!cond`
        if (expr is SemanticExpression.Binary { Operator: "==" or "!=" } cmpZero)
        {
            SemanticExpression? maskExpr = null;
            if (SemanticConstants.TryInt64(cmpZero.Right, out var rz) && rz == 0)
            {
                maskExpr = cmpZero.Left;
            }
            else if (SemanticConstants.TryInt64(cmpZero.Left, out var lz) && lz == 0)
            {
                maskExpr = cmpZero.Right;
            }

            if (maskExpr is SemanticExpression.Local bLoc && boolMaskOnlyLocals.Contains(bLoc.Id))
            {
                folded++;
                var typedBoolLoc = bLoc with { Type = new TypeConstraint.Integer(1, Signedness.Unsigned, bLoc.Evidence) };
                return cmpZero.Operator == "!=" ? typedBoolLoc : NegateCondition(typedBoolLoc, cmpZero.Evidence);
            }

            if (maskExpr is not null && TryExtractSimdCompareCondition(maskExpr, assignments, out var condition))
            {
                folded++;
                return cmpZero.Operator == "!="
                    ? condition
                    : NegateCondition(condition, cmpZero.Evidence);
            }
        }

        // 3. 冗余 `bit_cast`：托管引用经浮点/NEON 寄存器搬运产生的 `bit_cast(refExpr)` 或双重 `bit_cast(bit_cast(x))`
        if (expr is SemanticExpression.Unary { Operator: "bit_cast" } bitCast)
        {
            if (bitCast.Operand is SemanticExpression.Unary { Operator: "bit_cast" } innerBitCast
                && TypesCompatibleForIdentity(innerBitCast.Operand.Type, bitCast.Type))
            {
                folded++;
                return innerBitCast.Operand;
            }

            if (bitCast.Operand.Type is TypeConstraint.ManagedReference { Type: { } srcRef }
                && bitCast.Type is TypeConstraint.ManagedReference { Type: { } dstRef }
                && TypeKey.SameDefinition(srcRef, dstRef))
            {
                folded++;
                return bitCast.Operand;
            }
        }

        if (expr is SemanticExpression.Unary { Operator: "cast" } outerCast
            && outerCast.Type is TypeConstraint.ManagedReference { Type: { } targetRef }
            && PeelBitCastFromManagedRef(outerCast.Operand, targetRef) is { } recoveredRef)
        {
            folded++;
            return recoveredRef;
        }

        // 3b. 托管调用实参或判空比较中经 NEON/浮点寄存器搬运留下的 `bit_cast(refExpr)`：
        // 若形参明确要求托管引用（如 `string.IsNullOrEmpty(bit_cast(str))`），直接还原为源引用表达式，消除 `FromPointer(bit_cast(str))`。
        if (expr is SemanticExpression.Call call
            && !call.ParameterTypes.IsDefaultOrEmpty
            && !call.Arguments.IsDefaultOrEmpty)
        {
            var argCount = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
            ImmutableArray<SemanticExpression>.Builder? argBuilder = null;
            for (var i = 0; i < argCount; i++)
            {
                if (call.ParameterTypes[i] is TypeConstraint.ManagedReference { Type: { } paramRef }
                    && PeelBitCastFromManagedRef(call.Arguments[i], paramRef) is { } peeledArg)
                {
                    argBuilder ??= call.Arguments.ToBuilder();
                    argBuilder[i] = peeledArg;
                    folded++;
                }
            }

            if (argBuilder is not null)
            {
                return call with { Arguments = argBuilder.ToImmutable() };
            }
        }

        // 4. `load.compound_part(structVal, constLane)` → 精确字段投影（仅在晚趟通道重装完成后执行，避免打断双寄存器结构体整体合并）
        if (projectCompoundParts
            && expr is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.IsDefault: false,
                Arguments.Length: 2
            } partLoad
            && SemanticConstants.TryInt64(partLoad.Arguments[1], out var laneIndex)
            && laneIndex >= 0)
        {
            if (laneIndex == 0 && partLoad.Type is TypeConstraint.Float { Width: 32 })
            {
                var derefArg0 = partLoad.Arguments[0] is SemanticExpression.Local argLoc
                    && assignments.TryGetValue(argLoc.Id, out var argDef)
                        ? argDef
                        : partLoad.Arguments[0];
                if (derefArg0 is SemanticExpression.Unary
                    {
                        Operator: "float_convert" or "cast",
                        Type: TypeConstraint.Float { Width: 64 },
                        Operand: { Type: TypeConstraint.Float { Width: 32 } } innerF32
                    })
                {
                    folded++;
                    return innerF32;
                }

                if (partLoad.Arguments[0].Type is TypeConstraint.Float { Width: 32 })
                {
                    folded++;
                    return partLoad.Arguments[0];
                }
            }

            if (fields is not null
                && TryProjectCompoundPartToField(partLoad.Arguments[0], (int)laneIndex, partLoad.Type, fields, declaring, partLoad.Evidence) is { } projectedField)
            {
                folded++;
                return projectedField;
            }
        }

        // 5. 双 32 位打包结构体（如 `Vector2Int`）高位 32 位提取：`(v >>u 32)` 或 `((v +/- k) >>u 32)`（其中低 32 位全 0 无进借位）
        if (expr is SemanticExpression.Binary { Operator: ">>u" } ushr
            && fields is not null
            && SemanticConstants.TryInt64(ushr.Right, out var shift)
            && shift == 32
            && TryProjectPackedHigh32(ushr.Left, fields, declaring, assignments, ushr.Evidence, depth: 0) is { } high32)
        {
            folded++;
            return high32;
        }

        return expr;
    }

    private static SemanticExpression? PeelBitCastFromManagedRef(SemanticExpression expr, TypeKey expectedRef)
    {
        var current = expr;
        var sawBitCast = false;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Unary { Operator: "bit_cast" } bc)
            {
                sawBitCast = true;
                current = bc.Operand;
                continue;
            }

            if (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" } c)
            {
                current = c.Operand;
                continue;
            }

            break;
        }

        if (sawBitCast
            && current.Type is TypeConstraint.ManagedReference { Type: { } actualRef }
            && (TypeKey.SameDefinition(actualRef, expectedRef)
                || (expectedRef.Namespace == "System" && expectedRef.Name == "Object")))
        {
            return current;
        }

        return null;
    }

    private static bool TypesCompatibleForIdentity(TypeConstraint a, TypeConstraint b) => (a, b) switch
    {
        (TypeConstraint.ManagedReference { Type: { } ak }, TypeConstraint.ManagedReference { Type: { } bk }) => TypeKey.SameDefinition(ak, bk),
        (TypeConstraint.ManagedValue { Type: { } ak }, TypeConstraint.ManagedValue { Type: { } bk }) => TypeKey.SameDefinition(ak, bk),
        (TypeConstraint.Integer { Width: var aw, Signedness: var asg }, TypeConstraint.Integer { Width: var bw, Signedness: var bsg }) => aw == bw && asg == bsg,
        (TypeConstraint.Float { Width: var aw }, TypeConstraint.Float { Width: var bw }) => aw == bw,
        _ => false
    };

    private static HashSet<int> CollectBooleanMaskOnlyLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var candidates = new HashSet<int>();
        foreach (var (id, rhs) in assignments)
        {
            if (rhs is SemanticExpression.Binary { Operator: "|" or "&" }
                && TryExtractSimdCompareCondition(rhs, assignments, out _))
            {
                candidates.Add(id);
            }
        }

        if (candidates.Count == 0)
        {
            return candidates;
        }

        var validReads = new Dictionary<int, int>();
        var totalReads = new Dictionary<int, int>();

        void Scan(SemanticExpression e, bool inMaskBitTest)
        {
            if (e is SemanticExpression.Local loc && candidates.Contains(loc.Id))
            {
                totalReads[loc.Id] = totalReads.GetValueOrDefault(loc.Id) + 1;
                if (inMaskBitTest)
                {
                    validReads[loc.Id] = validReads.GetValueOrDefault(loc.Id) + 1;
                }

                return;
            }

            if (e is SemanticExpression.Binary { Operator: "==" or "!=", Left: var cl, Right: var cr })
            {
                var rightZero = SemanticConstants.TryInt64(cr, out var rz) && rz == 0;
                var leftZero = SemanticConstants.TryInt64(cl, out var lz) && lz == 0;
                if (rightZero || leftZero)
                {
                    var tested = rightZero ? cl : cr;
                    if (tested is SemanticExpression.Local dl && candidates.Contains(dl.Id))
                    {
                        totalReads[dl.Id] = totalReads.GetValueOrDefault(dl.Id) + 1;
                        validReads[dl.Id] = validReads.GetValueOrDefault(dl.Id) + 1;
                        return;
                    }

                    if (tested is SemanticExpression.Binary { Operator: "&", Left: var al, Right: var ar }
                        && ((al is SemanticExpression.Local l1 && candidates.Contains(l1.Id) && SemanticConstants.TryInt64(ar, out var m1) && m1 == 1)
                            || (ar is SemanticExpression.Local l2 && candidates.Contains(l2.Id) && SemanticConstants.TryInt64(al, out var m2) && m2 == 1)))
                    {
                        var hitId = al is SemanticExpression.Local ll && candidates.Contains(ll.Id) ? ll.Id : ((SemanticExpression.Local)ar).Id;
                        totalReads[hitId] = totalReads.GetValueOrDefault(hitId) + 1;
                        validReads[hitId] = validReads.GetValueOrDefault(hitId) + 1;
                        return;
                    }
                }
            }

            foreach (var ch in SemanticExpressionWalk.Children(e))
            {
                Scan(ch, false);
            }
        }

        foreach (var blk in method.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs })
                {
                    Scan(rhs, false);
                }
                else
                {
                    foreach (var root in SemanticExpressionWalk.Roots(st))
                    {
                        Scan(root, false);
                    }
                }
            }
        }

        candidates.RemoveWhere(id => totalReads.GetValueOrDefault(id) == 0 || validReads.GetValueOrDefault(id) != totalReads.GetValueOrDefault(id));
        return candidates;
    }

    private static (SemanticMethod Method, int Folded) SplitMixedWidthLaneInserts(SemanticMethod method)
    {
        var singleDefs = SemanticDefinitions.Collect(method);
        var localsReadBy4ByteLane = new HashSet<int>();
        foreach (var expr in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local vecLoc, ..]
                } loadPart
                && (loadPart.AccessWidth == 4
                    || (loadPart.AccessWidth == 0 && loadPart.Type is TypeConstraint.Float { Width: 32 } or TypeConstraint.Integer { Width: 32 })))
            {
                localsReadBy4ByteLane.Add(vecLoc.Id);
            }
        }

        static int InferInsertLaneWidth(SemanticExpression.RuntimeIntrinsic ins)
        {
            if (ins.AccessWidth > 0)
            {
                return ins.AccessWidth;
            }

            var val = ins.Arguments[2];
            if (val is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", AccessWidth: var cpW })
            {
                return cpW;
            }

            return TypeByteWidth(val.Type);
        }

        bool ChainHasFourByteLane(SemanticExpression expr, int depth = 0)
        {
            if (depth > 8)
            {
                return false;
            }

            var cur = expr is SemanticExpression.Local loc && singleDefs.TryGetValue(loc.Id, out var def) ? def : expr;
            if (cur is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part",
                    Arguments: [var host, _, _]
                } ins)
            {
                if (InferInsertLaneWidth(ins) == 4)
                {
                    return true;
                }

                return ChainHasFourByteLane(host, depth + 1);
            }

            return TypeByteWidth(cur.Type) == 4 || TypeByteWidth(expr.Type) == 4;
        }

        var splitCount = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var blk in method.Blocks)
        {
            var blkChanged = false;
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            foreach (var stmt in blk.Statements)
            {
                var targetRead4B = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc }
                    && localsReadBy4ByteLane.Contains(tLoc.Id);
                var before = splitCount;
                var nextStmt = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is not SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "insert.compound_part",
                            Arguments: [var host, var laneArg, var insVal]
                        } ins
                        || !SemanticConstants.TryInt64(laneArg, out var wideLane)
                        || wideLane < 0
                        || InferInsertLaneWidth(ins) != 8
                        || (!targetRead4B && !ChainHasFourByteLane(host)))
                    {
                        return expr;
                    }

                    var ev = ins.Evidence;
                    var i32 = new TypeConstraint.Integer(32, Signedness.Signed, ev);
                    var f32 = new TypeConstraint.Float(32, ev);
                    SemanticExpression lowPart;
                    SemanticExpression highPart;

                    if (insVal is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound_part",
                            AccessWidth: 8,
                            Arguments: [var origSrc, var origLaneArg, ..]
                        }
                        && SemanticConstants.TryInt64(origLaneArg, out var origWideLane)
                        && origWideLane >= 0)
                    {
                        lowPart = new SemanticExpression.RuntimeIntrinsic(
                            "load.compound_part",
                            [origSrc, new SemanticExpression.Constant(origWideLane * 2, i32, ev)],
                            f32,
                            ev) { AccessWidth = 4 };
                        highPart = new SemanticExpression.RuntimeIntrinsic(
                            "load.compound_part",
                            [origSrc, new SemanticExpression.Constant(origWideLane * 2 + 1, i32, ev)],
                            f32,
                            ev) { AccessWidth = 4 };
                    }
                    else
                    {
                        lowPart = new SemanticExpression.RuntimeIntrinsic(
                            "load.compound_part",
                            [insVal, new SemanticExpression.Constant(0L, i32, ev)],
                            f32,
                            ev) { AccessWidth = 4 };
                        highPart = new SemanticExpression.RuntimeIntrinsic(
                            "load.compound_part",
                            [insVal, new SemanticExpression.Constant(1L, i32, ev)],
                            f32,
                            ev) { AccessWidth = 4 };
                    }

                    var firstInsert = new SemanticExpression.RuntimeIntrinsic(
                        "insert.compound_part",
                        [host, new SemanticExpression.Constant(wideLane * 2, i32, ev), lowPart],
                        ins.Type,
                        ev) { AccessWidth = 4 };
                    var secondInsert = new SemanticExpression.RuntimeIntrinsic(
                        "insert.compound_part",
                        [firstInsert, new SemanticExpression.Constant(wideLane * 2 + 1, i32, ev), highPart],
                        ins.Type,
                        ev) { AccessWidth = 4 };

                    splitCount++;
                    return secondInsert;
                });

                if (splitCount != before || !ReferenceEquals(nextStmt, stmt))
                {
                    blkChanged = true;
                }

                builder.Add(nextStmt);
            }

            if (blkChanged)
            {
                rewritten[blk.Id] = blk with { Statements = builder.ToImmutable() };
            }
        }

        return splitCount == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), splitCount);
    }

    /// <summary>
    /// 提取 ARM64 NEON 标量比较掩码（全 1 / 全 0）对应的布尔条件表达式；支持外层按位取反 <c>~</c>、冗余 <c>bit_cast</c> 穿透、单定义局部追链以及 <c>|</c>/<c>&amp;</c> 组合。
    /// </summary>
    private static bool TryExtractSimdCompareCondition(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression condition,
        int depth = 0)
    {
        condition = null!;
        if (depth > 8)
        {
            return false;
        }

        var negated = false;
        var current = expr;
        for (var peel = 0; peel < 6; peel++)
        {
            if (current is SemanticExpression.Unary { Operator: "~" } bitNot)
            {
                negated = !negated;
                current = bitNot.Operand;
                continue;
            }

            if (current is SemanticExpression.Unary { Operator: "cast" or "bit_cast" or "zero_extend" or "sign_extend" or "truncate" } cast)
            {
                current = cast.Operand;
                continue;
            }

            if (current is SemanticExpression.Local loc && assignments.TryGetValue(loc.Id, out var def))
            {
                current = def;
                continue;
            }

            break;
        }

        if (current is SemanticExpression.Binary { Operator: ("|" or "&" or "||" or "&&") and var combOp, Left: var mLeft, Right: var mRight } combBin)
        {
            if (!TryExtractSimdCompareCondition(mLeft, assignments, out var leftCond, depth + 1)
                || !TryExtractSimdCompareCondition(mRight, assignments, out var rightCond, depth + 1))
            {
                return false;
            }

            var boolCombType = new TypeConstraint.Integer(1, Signedness.Unsigned, combBin.Evidence);
            if (negated)
            {
                var deMorganOp = combOp is "|" or "||" ? "&&" : "||";
                condition = new SemanticExpression.Binary(
                    deMorganOp,
                    NegateCondition(leftCond, combBin.Evidence),
                    NegateCondition(rightCond, combBin.Evidence),
                    boolCombType,
                    combBin.Evidence);
            }
            else
            {
                var logicOp = combOp is "|" or "||" ? "||" : "&&";
                condition = new SemanticExpression.Binary(logicOp, leftCond, rightCond, boolCombType, combBin.Evidence);
            }

            return true;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic { Arguments.IsDefault: false, Arguments.Length: 2 } intrinsic
            || !TrySimdCompareOperator(intrinsic.Name, out var op))
        {
            return false;
        }

        var left = UnwrapScalarBitCast(intrinsic.Arguments[0]);
        var right = UnwrapScalarBitCast(intrinsic.Arguments[1]);
        if (intrinsic.Name is "arm64.cmhi" or "arm64.cmhs")
        {
            left = CoerceUnsignedSimdOperand(left, intrinsic.Evidence);
            right = CoerceUnsignedSimdOperand(right, intrinsic.Evidence);
        }

        var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, intrinsic.Evidence);

        // 对 `bool` 与 0 的相等/不等比较直接收敛为 `bool` 本身或 `!bool`，避免生成 `(_xAxis != 0)`。
        if (op is "==" or "!="
            && left.Type is TypeConstraint.Integer { Width: 1 }
            && SemanticConstants.TryInt64(right, out var zeroVal) && zeroVal == 0)
        {
            var isTrueWhenNonZero = (op == "!=") ^ negated;
            condition = isTrueWhenNonZero
                ? left
                : new SemanticExpression.Unary("!", left, boolType, intrinsic.Evidence);
            return true;
        }

        var finalOp = negated ? NegateOperator(op) : op;
        condition = new SemanticExpression.Binary(finalOp, left, right, boolType, intrinsic.Evidence);
        return true;

        static SemanticExpression CoerceUnsignedSimdOperand(SemanticExpression operand, Evidence.EvidenceSet ev)
        {
            if (operand.Type is not TypeConstraint.Integer { Width: var w, Signedness: not Signedness.Unsigned })
            {
                return operand;
            }

            var uType = new TypeConstraint.Integer(w, Signedness.Unsigned, ev);
            if (operand is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var bits))
            {
                object uBoxed = w switch
                {
                    8 => (byte)bits,
                    16 => (ushort)bits,
                    32 => unchecked((uint)bits),
                    _ => unchecked((ulong)bits)
                };
                return new SemanticExpression.Constant(uBoxed, uType, c.Evidence);
            }

            return new SemanticExpression.Unary("uint_convert", operand, uType, ev);
        }
    }

    private static SemanticExpression UnwrapScalarBitCast(SemanticExpression expr)
    {
        var current = expr;
        while (current is SemanticExpression.Unary { Operator: "bit_cast" } bc
               && bc.Operand.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
        {
            current = bc.Operand;
        }

        return current;
    }

    private static bool TrySimdCompareOperator(string name, out string op)
    {
        op = name switch
        {
            "arm64.cmeq" or "arm64.fcmeq" => "==",
            "arm64.cmgt" or "arm64.fcmgt" or "arm64.cmhi" => ">",
            "arm64.cmge" or "arm64.fcmge" or "arm64.cmhs" => ">=",
            "arm64.fcmlt" => "<",
            "arm64.fcmle" => "<=",
            _ => string.Empty
        };
        return op.Length > 0;
    }

    private static string NegateOperator(string op) => op switch
    {
        "==" => "!=",
        "!=" => "==",
        "<" => ">=",
        "<=" => ">",
        ">" => "<=",
        ">=" => "<",
        _ => op
    };

    private static SemanticExpression NegateCondition(SemanticExpression cond, EvidenceSet evidence)
    {
        if (cond is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" } cmp)
        {
            return cmp with { Operator = NegateOperator(cmp.Operator) };
        }

        if (cond is SemanticExpression.Unary { Operator: "!" } not)
        {
            return not.Operand;
        }

        return new SemanticExpression.Unary("!", cond, new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence);
    }

    private static SemanticExpression? TryProjectCompoundPartToField(
        SemanticExpression container,
        int lane,
        TypeConstraint partType,
        IInstanceFieldLookup fields,
        TypeKey declaring,
        EvidenceSet evidence)
    {
        if (container.Type is not TypeConstraint.ManagedValue { Type: var structType })
        {
            return null;
        }

        var layout = fields.ValueTypeInstanceFields(structType, declaring);
        if (layout is null || layout.Value.IsDefaultOrEmpty)
        {
            return null;
        }

        var partBytes = TypeByteWidth(partType);
        if (partBytes is not (4 or 8))
        {
            return null;
        }

        // 严格要求通道偏移 `lane * partBytes` 精确落在一个实例字段起点上，且该字段宽度与通道宽度一致，
        // 避免把打包两枚 float 的 64 位 double 槽误投射为单一 32 位 float 字段。
        var targetOffset = (long)lane * partBytes;
        ValueTypeField? matched = null;
        foreach (var field in layout.Value)
        {
            if (field.Offset == targetOffset)
            {
                if (matched is not null)
                {
                    return null;
                }

                matched = field;
            }
        }

        if (matched is null)
        {
            return null;
        }

        var fieldBytes = TypeByteWidth(matched.Type);
        if (fieldBytes != partBytes)
        {
            return null;
        }

        return new SemanticExpression.Field(matched.Key, container, IsStatic: false, matched.Type, evidence);
    }

    private static SemanticExpression? TryProjectPackedHigh32(
        SemanticExpression shiftedValue,
        IInstanceFieldLookup fields,
        TypeKey declaring,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        EvidenceSet evidence,
        int depth)
    {
        if (depth > 4)
        {
            return null;
        }

        var current = PeelZeroCostIntCasts(shiftedValue);
        var int32Type = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        if (TryGetHigh32Field(current, fields, declaring, evidence) is { } directHigh)
        {
            return directHigh;
        }

        // 穿透单赋值局部（例如 `num2 = vector2Int + ((long)num << 32); ... (num2 - num5) >>u 32`）
        if (current is SemanticExpression.Local loc
            && assignments.TryGetValue(loc.Id, out var def)
            && TryProjectPackedHigh32(def, fields, declaring, assignments, evidence, depth + 1) is { } fromLocal)
        {
            return fromLocal;
        }

        // `((A +/- B) >>u 32)`：当 B 的低 32 位恒为 0（无低位向高位进/借位）且 A 可精确投影高 32 位时，
        // 严格等价于 `High32(A) +/- High32(B)`。
        if (current is SemanticExpression.Binary { Operator: "+" or "-" } arith
            && TryProjectPackedHigh32(arith.Left, fields, declaring, assignments, evidence, depth + 1) is { } leftHigh
            && TryExtractHigh32OfZeroLowOperand(arith.Right, assignments, evidence, int32Type) is { } rightHigh)
        {
            return new SemanticExpression.Binary(arith.Operator, leftHigh, rightHigh, int32Type, evidence);
        }

        return null;
    }

    private static SemanticExpression PeelZeroCostIntCasts(SemanticExpression expr)
    {
        var current = expr;
        for (var i = 0; i < 4; i++)
        {
            if (current is SemanticExpression.Unary { Operator: "cast" or "bit_cast" } u
                && u.Operand.Type is TypeConstraint.ManagedValue or TypeConstraint.Integer { Width: 64 })
            {
                current = u.Operand;
                continue;
            }

            break;
        }

        return current;
    }

    private static SemanticExpression? TryExtractHigh32OfZeroLowOperand(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        EvidenceSet evidence,
        TypeConstraint int32Type)
    {
        var resolved = expr;
        if (resolved is SemanticExpression.Local loc && assignments.TryGetValue(loc.Id, out var def))
        {
            resolved = def;
        }

        resolved = PeelZeroCostIntCasts(resolved);
        if (resolved is SemanticExpression.Binary { Operator: "<<" } shl
            && SemanticConstants.TryInt64(shl.Right, out var shiftBits)
            && shiftBits == 32)
        {
            return shl.Left.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed }
                ? shl.Left
                : new SemanticExpression.Unary("cast", shl.Left, int32Type, evidence);
        }

        if (!HasZeroLow32Bits(resolved, assignments, 0))
        {
            return null;
        }

        return new SemanticExpression.Unary(
            "cast",
            new SemanticExpression.Binary(
                ">>u",
                expr,
                new SemanticExpression.Constant(32L, int32Type, evidence),
                new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
                evidence),
            int32Type,
            evidence);
    }

    private static SemanticExpression.Field? TryGetHigh32Field(
        SemanticExpression expr,
        IInstanceFieldLookup fields,
        TypeKey declaring,
        EvidenceSet evidence)
    {
        var current = PeelZeroCostIntCasts(expr);
        if (current.Type is not TypeConstraint.ManagedValue { Type: var structType })
        {
            return null;
        }

        var layout = fields.ValueTypeInstanceFields(structType, declaring);
        if (layout is null || layout.Value.IsDefaultOrEmpty)
        {
            return null;
        }

        ValueTypeField? offset0 = null;
        ValueTypeField? offset4 = null;
        foreach (var f in layout.Value)
        {
            if (f.Offset == 0 && TypeByteWidth(f.Type) == 4)
            {
                offset0 = f;
            }
            else if (f.Offset == 4 && TypeByteWidth(f.Type) == 4)
            {
                offset4 = f;
            }
            else
            {
                return null;
            }
        }

        if (offset0 is null || offset4 is null)
        {
            return null;
        }

        return new SemanticExpression.Field(offset4.Key, current, IsStatic: false, offset4.Type, evidence);
    }

    private static bool HasZeroLow32Bits(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        int depth)
    {
        if (depth > 4)
        {
            return false;
        }

        if (expr is SemanticExpression.Local loc && assignments.TryGetValue(loc.Id, out var def))
        {
            return HasZeroLow32Bits(def, assignments, depth + 1);
        }

        expr = PeelZeroCostIntCasts(expr);
        if (SemanticConstants.TryInt64(expr, out var c))
        {
            return (c & 0xFFFF_FFFFL) == 0;
        }

        if (expr is SemanticExpression.Binary { Operator: "&" } mask)
        {
            return (SemanticConstants.TryInt64(mask.Right, out var rm) && (rm & 0xFFFF_FFFFL) == 0)
                || (SemanticConstants.TryInt64(mask.Left, out var lm) && (lm & 0xFFFF_FFFFL) == 0);
        }

        if (expr is SemanticExpression.Binary { Operator: "<<" } shl
            && SemanticConstants.TryInt64(shl.Right, out var s)
            && s >= 32)
        {
            return true;
        }

        return false;
    }

    private static int TypeByteWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: var w } => Math.Max(1, w / 8),
        TypeConstraint.Float { Width: var w } => w / 8,
        TypeConstraint.Enum { Underlying: { } u } => Math.Max(1, u.Width / 8),
        TypeConstraint.Enum => 4,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
        _ => 0
    };

    private static (SemanticMethod Method, int Dropped) DropDeadSimdAndModfAssigns(
        SemanticMethod method,
        HashSet<int> initiallyReadLocals)
    {
        if (JointSolver.IncrementalJointWorklist.IsDeadCodeSuppressed(method))
        {
            return (method, 0);
        }

        var readLocals = new HashSet<int>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            CollectReads(stmt, readLocals);
        }

        var dropped = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val }
                    && !readLocals.Contains(target.Id)
                    && (val is SemanticExpression.RuntimeIntrinsic { Name: "call.modf" } || initiallyReadLocals.Contains(target.Id))
                    && IsPureDroppableSimdOrModf(val))
                {
                    dropped++;
                    changed = true;
                    continue;
                }

                builder.Add(stmt);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return dropped == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), dropped);
    }

    private static bool IsPureDroppableSimdOrModf(SemanticExpression expr)
    {
        // `insert.compound_part` 链本身完全无副作用；只要其全部子表达式不含写内存/有副作用的调用即可安全删除死赋值。
        if (expr is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" })
        {
            return SemanticExpressionWalk.All(expr).All(node => node is not (SemanticExpression.NewObject or SemanticExpression.NewArray)
                && (node is not SemanticExpression.Call call || IsPureMathCall(call))
                && (node is not SemanticExpression.RuntimeIntrinsic ri || ri.Name is "insert.compound_part" or "load.compound_part" or "ssa.select"));
        }

        // `call.modf(x, scalarDouble)`：第二个实参已被恢复成非指针纯双精度标量（不再写任何指针内存）且返回值无读者。
        if (expr is SemanticExpression.RuntimeIntrinsic { Name: "call.modf", Arguments.IsDefault: false, Arguments.Length: 2 } modf
            && modf.Arguments[1].Type is TypeConstraint.Float)
        {
            return true;
        }

        return false;
    }

    private static bool IsPureMathCall(SemanticExpression.Call call) =>
        call.Method is { DeclaringType: { Namespace: "UnityEngine" or "System", Name: "Mathf" or "Math" or "MathF" } };

    private static void CollectReads(SemanticStatement stmt, HashSet<int> read)
    {
        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign)
        {
            CollectExprReads(assign.Value, read);
            return;
        }

        foreach (var expr in SemanticExpressionWalk.All(stmt))
        {
            CollectExprReads(expr, read);
        }
    }

    private static void CollectExprReads(SemanticExpression expr, HashSet<int> read)
    {
        foreach (var item in SemanticExpressionWalk.All(expr))
        {
            if (item is SemanticExpression.Local l)
            {
                read.Add(l.Id);
            }
            else if (item is SemanticExpression.Lambda lambda)
            {
                foreach (var bodyStmt in lambda.BodyStatements)
                {
                    CollectReads(bodyStmt, read);
                }
            }
        }
    }
}
