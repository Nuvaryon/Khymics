using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record FirstRegisterWordFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 9–16 字节的非 HFA 值类型按 AAPCS64 放在相邻两个通用寄存器 x(n):x(n+1)，HFA 放在 v(n)..v(n+k)，IR 用第一个寄存器代表整颗值；
/// 第二个寄存器在降层已按 [8,16) 落成字段（<c>item.Value</c>）。第一个寄存器单独出现在只收一个寄存器的位置上——
/// 形参、方法 / lambda 的返回、字段 / 数组元素、局部的类型是引用、指针、标量——那里读到的只是值的开头：
/// 偏移 0 上类型对得上的那个字段（<c>kvp.Key</c>、<c>v.x</c>），不是整颗值（发射层只能写成 <c>(string)(object)kvp</c>、<c>(float)v</c>）。
/// 值类型形参 / 返回本身（两格都传）不动；对不上字段时保持原样。
/// 期望 object / 接口时，<see cref="ValueBoxFolding"/> 标明的 <c>Unary("box")</c> 代表整个值。保留到发射阶段，重复求解时仍能与首字区分。
/// </summary>
public static class FirstRegisterWordFolding
{
    private static readonly TypeKey SystemObject = new("mscorlib.dll", "System", "Object");

    public static FirstRegisterWordFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new FirstRegisterWordFoldingResult(method, 0);
        }

        var scalarized = ScalarizeFirstFieldOnlyPhiLocals(method, lookup, method.Method.DeclaringType, out var scalarizedCount);
        var targetAbi = TargetAbiDescriptor.For(method.Abi);
        var abi = lookup as IAbiLayoutClassifier ?? new FallbackAbiClassifier(lookup, targetAbi.Abi, method.Method.DeclaringType);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
        var systemObject = new TypeKey(SemanticLayoutHelper.CoreLibAssembly(method, lookup), "System", "Object");
        var folding = new Folding(lookup, abi, targetAbi, pointerSize, systemObject, method.Method.DeclaringType);
        scalarized = RetypeSoleHeadRefAliasLocals(scalarized, lookup, method.Method.DeclaringType, ref scalarizedCount);
        var rewritten = folding.Rewrite(scalarized, scalarized.ReturnType, mapExpressions: true);
        if (folding.Folded > 0)
        {
            rewritten = ScalarizeFirstFieldOnlyPhiLocals(rewritten, lookup, method.Method.DeclaringType, out var postScalarized);
            scalarizedCount += postScalarized;
        }

        var totalFolded = folding.Folded + scalarizedCount;
        return totalFolded == 0
            ? new FirstRegisterWordFoldingResult(method, 0)
            : new FirstRegisterWordFoldingResult(rewritten, totalFolded);
    }

    private sealed class FallbackAbiClassifier(IInstanceFieldLookup lookup, TargetAbi abiSpec, TypeKey context) : IAbiLayoutClassifier
    {
        public Disassembly.Aapcs64Type Classify(TypeConstraint type) =>
            TryClassifyValueTypeReturn(type) ?? Disassembly.Aapcs64Type.Pointer;

        public Disassembly.Aapcs64Type? TryClassifyValueTypeReturn(TypeConstraint type)
        {
            if (type is not TypeConstraint.ManagedValue { Type: var vt }
                || lookup.IsValueType(vt, context) == false
                || lookup.UnboxedInstanceSize(vt, context) is not (> 0 and var size))
            {
                return null;
            }

            if (size is 4 or 8 or 12 or 16
                && lookup.ValueTypeInstanceFields(vt, context) is { Length: >= 1 and <= 4 } members)
            {
                if (members.All(m => m.Type is TypeConstraint.Float { Width: 32 }) && members.Length * 4 == size)
                {
                    return Disassembly.Aapcs64Type.Hfa(Disassembly.Aapcs64TypeKind.Float32, members.Length);
                }

                if (members.All(m => m.Type is TypeConstraint.Float { Width: 64 }) && members.Length * 8 == size)
                {
                    return Disassembly.Aapcs64Type.Hfa(Disassembly.Aapcs64TypeKind.Float64, members.Length);
                }
            }

            return ValueTypeAbiLayout.For(abiSpec).FromUnboxedSize(size);
        }
    }

    /// <summary>
    /// 标量替换单引用字段值类型（例如值类型显示类 <c>&lt;&gt;c__DisplayClass</c> 展开后，残留
    /// <c>x21:val S = builder:ref AndroidJavaObject</c>）：若值类型局部 <c>L : val S</c> 的全部赋值右值都已经是
    /// 其 0 号引用字段 <c>f0 : ref R</c> 的同型引用，从未被赋以整颗 <c>val S</c> 或写入字段，则 <c>L</c> 本身承载的就是
    /// <c>ref R</c>；直接将其重定型为 <c>ref R</c>，避免后续 <c>ReceiverMember</c> 错误补出一层 <c>builder.builder</c>。
    /// </summary>
    private static SemanticMethod RetypeSoleHeadRefAliasLocals(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context,
        ref int folded)
    {
        var retyped = new Dictionary<int, TypeConstraint.ManagedReference>();
        var disqualified = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
            {
                if (target.Type is TypeConstraint.ManagedValue { Type: var owner }
                    && !disqualified.Contains(target.Id)
                    && rhs.Type is TypeConstraint.ManagedReference { Type: { } rhsRef } rhsConstraint
                    && lookup.FindInstanceField(owner, 0, context) is { Type: TypeConstraint.ManagedReference { Type: { } headRef } }
                    && (TypeKey.SameDefinition(rhsRef, headRef) || lookup.IsAssignableTo(rhsRef, headRef, context) == true))
                {
                    if (!retyped.TryGetValue(target.Id, out var existing))
                    {
                        retyped[target.Id] = rhsConstraint;
                    }
                    else if (existing.Type is { } existingKey && !TypeKey.SameDefinition(existingKey, rhsRef))
                    {
                        disqualified.Add(target.Id);
                    }
                }
                else
                {
                    disqualified.Add(target.Id);
                }
            }
            else if (statement is SemanticStatement.Assign { Target: var otherTarget })
            {
                foreach (var loc in SemanticExpressionWalk.All(otherTarget).OfType<SemanticExpression.Local>())
                {
                    disqualified.Add(loc.Id);
                }
            }
            else if (statement is SemanticStatement.StoreIntrinsic store)
            {
                foreach (var loc in store.Arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    disqualified.Add(loc.Id);
                }
            }
        }

        foreach (var id in disqualified)
        {
            retyped.Remove(id);
        }

        if (retyped.Count == 0)
        {
            return method;
        }

        // 若局部作为字段访问接收者访问了 S 自身的字段（如 L.builder），说明调用点已显式解过字段，不改动。
        foreach (var field in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Field>())
        {
            if (!field.IsStatic && field.Receiver is SemanticExpression.Local { Id: var id } && retyped.ContainsKey(id))
            {
                retyped.Remove(id);
            }
        }

        if (retyped.Count == 0)
        {
            return method;
        }

        folded += retyped.Count;
        return SemanticExpressionMap.Map(method, expr =>
            expr is SemanticExpression.Local local && retyped.TryGetValue(local.Id, out var refType)
                ? local with { Type = refType }
                : expr);
    }

    /// <summary>
    /// 混合结构体/标量汇合局部的首字段标量化（AAPCS64 HFA 通道 0 标量汇合）：
    /// 当某个值类型局部 <c>L : S</c>（如 <c>Vector3</c>）在一条路径上接 <c>transform.forward</c>、另一条路径上接标量浮点（<c>f32</c>/<c>f64</c>），
    /// 且全方法内从未被取址、按 ref/out 传参、部分写字段或按整颗使用，唯一读法是读其 0 号标量字段 <c>L.f0</c>（如 <c>L.x</c>）时，
    /// 寄存器真正承载的是标量 <c>f0</c> 而非整颗 <c>S</c>。将其重定型为 <c>f0</c> 的类型，结构体赋值改写为 <c>L = rhs.f0</c>，所有 <c>L.f0</c> 读改写为 <c>L</c>。
    /// </summary>
    private static SemanticMethod ScalarizeFirstFieldOnlyPhiLocals(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out int folded)
    {
        folded = 0;
        var structLocals = new Dictionary<int, (TypeKey Owner, InstanceFieldBinding FirstField)>();
        var hasStructDef = new HashSet<int>();
        var hasScalarDef = new HashSet<int>();
        var disqualified = new HashSet<int>();
        var hasFirstFieldRead = new HashSet<int>();
        var localAssignCounts = new Dictionary<int, int>();
        var singleAssignRhs = new Dictionary<int, SemanticExpression>();

        static int? ScalarBitWidth(TypeConstraint t) => t switch
        {
            TypeConstraint.Integer { Width: > 0 and var w } => w,
            TypeConstraint.Enum { Underlying.Width: > 0 and var ew } => ew,
            TypeConstraint.Float { Width: > 0 and var fw } => fw,
            _ => null
        };

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local anyLoc, Value: var anyRhs })
            {
                var c = localAssignCounts.GetValueOrDefault(anyLoc.Id) + 1;
                localAssignCounts[anyLoc.Id] = c;
                if (c == 1)
                {
                    singleAssignRhs[anyLoc.Id] = anyRhs;
                }
                else
                {
                    singleAssignRhs.Remove(anyLoc.Id);
                }
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
            {
                if (target.Type is TypeConstraint.ManagedValue { Type: var owner }
                    && !disqualified.Contains(target.Id))
                {
                    if (!structLocals.TryGetValue(target.Id, out var info))
                    {
                        if (lookup.UnboxedInstanceSize(owner, context) is > 0 and var ownerBytes
                            && lookup.FindInstanceField(owner, 0, context) is { Type: TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference } firstField
                            && firstField.Key.Name != "value__"
                            && (ownerBytes > 4 || (ScalarBitWidth(firstField.Type) is { } fb && ownerBytes * 8 > fb)))
                        {
                            info = (owner, firstField);
                            structLocals[target.Id] = info;
                        }
                        else
                        {
                            disqualified.Add(target.Id);
                        }
                    }
                    else if (!TypeKey.SameDefinition(info.Owner, owner))
                    {
                        disqualified.Add(target.Id);
                    }

                    if (!disqualified.Contains(target.Id))
                    {
                        if (rhs.Type is TypeConstraint.ManagedValue { Type: var rhsOwner }
                            && TypeKey.SameDefinition(rhsOwner, info.Owner))
                        {
                            hasStructDef.Add(target.Id);
                        }
                        else if (IsCompatibleScalarForFirstField(rhs, rhs.Type, info.FirstField.Type, lookup, context))
                        {
                            hasScalarDef.Add(target.Id);
                        }
                        else
                        {
                            disqualified.Add(target.Id);
                        }
                    }
                }
                else
                {
                    disqualified.Add(target.Id);
                }
            }
            else if (statement is SemanticStatement.Assign { Target: var otherTarget })
            {
                foreach (var loc in SemanticExpressionWalk.All(otherTarget).OfType<SemanticExpression.Local>())
                {
                    disqualified.Add(loc.Id);
                }
            }
            else if (statement is SemanticStatement.StoreIntrinsic store)
            {
                foreach (var loc in store.Arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    disqualified.Add(loc.Id);
                }
            }
        }

        if (structLocals.Count == 0)
        {
            return method;
        }

        // 收集仅用于低位整数回写（如 `sum = span - 1; span = zero_extend(sum); truncate(sum, i16)`）的单定义辅助局部
        var lowBitHelperOwners = new Dictionary<int, (int StructLocalId, int LowBits)>();
        foreach (var (sId, sInfo) in structLocals)
        {
            if (disqualified.Contains(sId)
                || sInfo.FirstField.Type is not TypeConstraint.Integer { Width: (8 or 16 or 32) and var lowBits })
            {
                continue;
            }

            foreach (var (hId, hRhs) in singleAssignRhs)
            {
                if (hId == sId || structLocals.ContainsKey(hId))
                {
                    continue;
                }

                if (IsLowBitPreservingIntegerExpr(hRhs, sId, lowBits))
                {
                    lowBitHelperOwners[hId] = (sId, lowBits);
                }
            }
        }

        static bool IsLowBitPreservingIntegerExpr(SemanticExpression expr, int structLocalId, int lowBits)
        {
            if (expr is SemanticExpression.Local loc)
            {
                return loc.Id == structLocalId;
            }

            if (expr.Type is not TypeConstraint.Integer { Width: var w } || w < lowBits)
            {
                return false;
            }

            return expr switch
            {
                SemanticExpression.Constant => true,
                SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "-" or "~", Operand: var op } =>
                    IsLowBitPreservingIntegerExpr(op, structLocalId, lowBits),
                SemanticExpression.Binary { Operator: "+" or "-" or "*" or "&" or "|" or "^", Left: var l, Right: var r } =>
                    IsLowBitPreservingIntegerExpr(l, structLocalId, lowBits)
                    && (IsLowBitPreservingIntegerExpr(r, structLocalId, lowBits) || !SemanticExpressionWalk.All(r).Any(n => n is SemanticExpression.Local rl && rl.Id == structLocalId))
                    && (SemanticExpressionWalk.All(expr).Any(n => n is SemanticExpression.Local sl && sl.Id == structLocalId)),
                SemanticExpression.Binary { Operator: "<<", Left: var sl2, Right: var sr2 } =>
                    SemanticConstants.TryInt64(sr2, out var sh) && sh >= 0
                    && IsLowBitPreservingIntegerExpr(sl2, structLocalId, lowBits),
                _ => false
            };
        }

        // 检查全部读点：候选局部只允许作为 `Field(f0, L)` 的接收者（非取址）或低位封闭回写运算的操作数出现。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assignTgt, Value: var assignRhs })
            {
                if (structLocals.TryGetValue(assignTgt.Id, out var tgtInfo)
                    && tgtInfo.FirstField.Type is TypeConstraint.Integer { Width: (8 or 16 or 32) and var lowW })
                {
                    if (IsLowBitPreservingIntegerExpr(assignRhs, assignTgt.Id, lowW))
                    {
                        CheckNonCandidateReads(assignRhs, assignTgt.Id);
                        continue;
                    }

                    var peeledWb = assignRhs is SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "cast" or "truncate", Type: TypeConstraint.Integer { Width: var wbw }, Operand: var wbOp } && wbw >= lowW
                        ? wbOp
                        : assignRhs;
                    if (peeledWb is SemanticExpression.Local wbHelper
                        && lowBitHelperOwners.TryGetValue(wbHelper.Id, out var hOwner)
                        && hOwner.StructLocalId == assignTgt.Id)
                    {
                        continue;
                    }
                }

                if (lowBitHelperOwners.TryGetValue(assignTgt.Id, out var defHelperOwner))
                {
                    CheckNonCandidateReads(assignRhs, defHelperOwner.StructLocalId);
                    continue;
                }

                CheckReads(assignRhs, null, null);
                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                CheckReads(root, null, null);
            }
        }

        void CheckNonCandidateReads(SemanticExpression expr, int allowedStructId)
        {
            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                if (node is SemanticExpression.Local l && l.Id != allowedStructId && structLocals.ContainsKey(l.Id))
                {
                    disqualified.Add(l.Id);
                }
                else if (node is SemanticExpression.Local hl && lowBitHelperOwners.TryGetValue(hl.Id, out var ho))
                {
                    disqualified.Add(ho.StructLocalId);
                }
            }
        }

        void CheckReads(SemanticExpression expr, SemanticExpression? parent, SemanticExpression? grandParent)
        {
            if (expr is SemanticExpression.Local hLoc && lowBitHelperOwners.TryGetValue(hLoc.Id, out var hInfo))
            {
                if (parent is not SemanticExpression.Unary { Operator: "truncate" or "cast", Type: TypeConstraint.Integer { Width: var tw } }
                    || tw > hInfo.LowBits)
                {
                    disqualified.Add(hInfo.StructLocalId);
                }

                return;
            }

            if (expr is SemanticExpression.Local loc && structLocals.TryGetValue(loc.Id, out var info))
            {
                if (parent is SemanticExpression.Field { IsStatic: false, Receiver: var recv, Key: var key }
                    && grandParent is not SemanticExpression.AddressOf
                    && ReferenceEquals(recv, expr)
                    && key.Name == info.FirstField.Key.Name
                    && TypeKey.SameDefinition(key.DeclaringType, info.FirstField.Key.DeclaringType))
                {
                    hasFirstFieldRead.Add(loc.Id);
                }
                else
                {
                    disqualified.Add(loc.Id);
                }

                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                CheckReads(child, expr, parent);
            }
        }

        var winners = new Dictionary<int, (TypeKey Owner, InstanceFieldBinding FirstField)>();
        foreach (var (id, info) in structLocals)
        {
            if (!disqualified.Contains(id)
                && hasStructDef.Contains(id)
                && hasScalarDef.Contains(id)
                && hasFirstFieldRead.Contains(id))
            {
                winners[id] = info;
            }
        }

        if (winners.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var stmt = statements[index];
                SemanticStatement next;
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs } assign
                    && winners.TryGetValue(target.Id, out var info))
                {
                    var mappedRhs = RewriteFirstFieldReads(rhs, winners);
                    if (mappedRhs.Type is TypeConstraint.ManagedValue { Type: var rhsOwner }
                        && TypeKey.SameDefinition(rhsOwner, info.Owner))
                    {
                        mappedRhs = new SemanticExpression.Field(
                            info.FirstField.Key,
                            mappedRhs,
                            false,
                            info.FirstField.Type,
                            mappedRhs.Evidence);
                    }
                    else if (info.FirstField.Type is TypeConstraint.Float { Width: 32 } f32
                        && mappedRhs.Type is TypeConstraint.Float { Width: 64 })
                    {
                        mappedRhs = new SemanticExpression.Unary("cast", mappedRhs, f32, mappedRhs.Evidence);
                    }
                    else if (info.FirstField.Type is TypeConstraint.Integer { Width: var targetIntW } targetIntType
                        && mappedRhs is SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "cast" or "truncate", Operand: var uInner }
                        && mappedRhs.Type is TypeConstraint.Integer { Width: var rhsIntW }
                        && rhsIntW > targetIntW)
                    {
                        mappedRhs = new SemanticExpression.Unary("truncate", uInner, targetIntType, mappedRhs.Evidence);
                    }

                    next = assign with
                    {
                        Target = target with { Type = info.FirstField.Type },
                        Value = mappedRhs
                    };
                    folded++;
                }
                else
                {
                    next = SemanticExpressionRewrite.Statement(stmt, expr => RewriteFirstFieldReads(expr, winners));
                }

                if (!ReferenceEquals(next, stmt))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression RewriteFirstFieldReads(
        SemanticExpression expression,
        IReadOnlyDictionary<int, (TypeKey Owner, InstanceFieldBinding FirstField)> winners) =>
        SemanticExpressionRewrite.Expression(expression, expr =>
        {
            if (expr is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local loc, Key: var key }
                && winners.TryGetValue(loc.Id, out var info)
                && key.Name == info.FirstField.Key.Name
                && TypeKey.SameDefinition(key.DeclaringType, info.FirstField.Key.DeclaringType))
            {
                return loc with { Type = info.FirstField.Type };
            }

            if (expr is SemanticExpression.Local bareLoc && winners.TryGetValue(bareLoc.Id, out var bareInfo))
            {
                return bareLoc with { Type = bareInfo.FirstField.Type };
            }

            return expr;
        });

    private static bool IsCompatibleScalarForFirstField(
        SemanticExpression rhs,
        TypeConstraint valueType,
        TypeConstraint fieldType,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        (valueType, fieldType) switch
        {
            (TypeConstraint.Float, TypeConstraint.Float) => true,
            (TypeConstraint.Integer { Width: var vw }, TypeConstraint.Integer { Width: var fw }) =>
                vw >= fw
                && !(rhs is SemanticExpression.Unary { Operator: "truncate", Type: TypeConstraint.Integer { Width: var trw } } && trw < fw),
            (TypeConstraint.Integer or TypeConstraint.Enum, TypeConstraint.Integer or TypeConstraint.Enum) => true,
            (TypeConstraint.ManagedReference { Type: var valRef }, TypeConstraint.ManagedReference { Type: var fieldRef }) =>
                valRef is not { } v
                || fieldRef is not { } f
                || TypeKey.SameDefinition(v, f)
                || lookup.IsAssignableTo(v, f, context) == true,
            (_, TypeConstraint.ManagedReference) when rhs is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL } => true,
            _ => false
        };

    private sealed class Folding(
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        TargetAbiDescriptor targetAbi,
        int pointerSize,
        TypeKey systemObject,
        TypeKey context)
    {
        public int Folded { get; private set; }

        /// <summary>声明成结构体值的局部（赋值目标的类型）：比较里那次出现常被定成寄存器宽的整数，读的仍是这颗结构体。</summary>
        private readonly Dictionary<int, TypeKey> _structLocals = [];

        /// <summary>当前方法体（或当前多语句 lambda 图）的单定义局部映射，供表达式内联前的跨语句识别（合并判空、高位乘法移位、子字覆盖）使用。</summary>
        private IReadOnlyDictionary<int, SemanticExpression> _definitions = ImmutableDictionary<int, SemanticExpression>.Empty;

        /// <summary>经全方法逃逸/读点核验、高 (64 - size*8) 位死填充不可观测的小值类型局部（id -> 值类型）。</summary>
        private Dictionary<int, TypeKey> _deadHighBitLocals = [];

        public SemanticMethod Rewrite(SemanticMethod method, TypeConstraint returnType, bool mapExpressions)
        {
            var previousDefinitions = _definitions;
            var previousDeadHighBitLocals = _deadHighBitLocals;
            _definitions = SemanticDefinitions.Collect(method);
            var assignments = new Dictionary<int, int>();
            var vectorStructLocals = new Dictionary<int, TypeConstraint.ManagedValue>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                {
                    assignments[local.Id] = assignments.GetValueOrDefault(local.Id) + 1;
                    if (local.Type is TypeConstraint.ManagedValue && StructOf(local) is { } declared)
                    {
                        _structLocals.TryAdd(local.Id, declared);
                    }
                }
            }

            _deadHighBitLocals = CollectDeadHighBitLocals(method, returnType);
            foreach (var (deadId, deadType) in _deadHighBitLocals)
            {
                _structLocals.TryAdd(deadId, deadType);
            }

            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.Integer { Width: 128 } } local,
                        Value: SemanticExpression.Binary { Operator: "+" or "-" or "&" or "|" or "^", Type: TypeConstraint.Integer { Width: 128 } } vecBinary
                    }
                    && assignments.GetValueOrDefault(local.Id) == 1
                    && TryVectorStructOwner(vecBinary) is { } vecOwner)
                {
                    vectorStructLocals[local.Id] = new TypeConstraint.ManagedValue(vecOwner, local.Evidence);
                    _structLocals.TryAdd(local.Id, vecOwner);
                }
            }

            var bitCastLocals = CollectBitCastFirstFieldLocals(method, assignments, returnType);

            var rebuilt = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
            {
                EntryBlockId = method.EntryBlockId
            };
            foreach (var block in method.Blocks)
            {
                rebuilt.AddBlock(new SemanticBlock(
                    block.Id,
                    [.. block.Statements.Select(statement =>
                    {
                        var prepared = vectorStructLocals.Count == 0
                            ? statement
                            : SemanticExpressionMap.Map(statement, expr =>
                                expr is SemanticExpression.Local { Type: TypeConstraint.Integer { Width: 128 } } loc
                                && vectorStructLocals.TryGetValue(loc.Id, out var resolved)
                                    ? loc with { Type = resolved }
                                    : expr);
                        if (_deadHighBitLocals.Count > 0)
                        {
                            prepared = RetypeDeadHighBitStatement(prepared);
                        }

                        if (bitCastLocals.Count > 0)
                        {
                            prepared = RewriteBitCastLocalStatement(prepared, bitCastLocals);
                        }

                        return Statement(
                            mapExpressions ? SemanticExpressionMap.Map(prepared, Expression) : prepared,
                            returnType);
                    })],
                    block.ExceptionSuccessors));
            }

            rebuilt.CopyMetadataFrom(method, copyDiagnostics: true);

            _definitions = previousDefinitions;
            _deadHighBitLocals = previousDeadHighBitLocals;
            return rebuilt;
        }

        private SemanticStatement Statement(SemanticStatement statement, TypeConstraint returnType) =>
            statement switch
            {
                // 单字段结构体的构造（`ValueEnumerator(Enumerator e) { m_Enumerator = e; }`，机器码是 memcpy 到 this）：写的是那个字段，不是把别的类型赋给 this。
                SemanticStatement.Assign { Target: SemanticExpression.Parameter { Index: < 0 } or SemanticExpression.Field or SemanticExpression.ArrayElement, Value: var value } assign
                    when WrapperField(assign.Target, value) is { } member =>
                    assign with { Target = member },
                SemanticStatement.Assign { Target: (SemanticExpression.Field or SemanticExpression.ArrayElement) and var refStorage, Value: { Type: TypeConstraint.ManagedReference } refValue } assign
                    when ReferenceHeadField(refStorage, refValue) is { } refMember =>
                    assign with { Target = refMember },
                SemanticStatement.Return { Value: { } value and not SemanticExpression.NewObject and not SemanticExpression.Binary { Type: TypeConstraint.ManagedValue } } returned
                    when Word(value, returnType) is var word && !ReferenceEquals(word, value) =>
                    returned with { Value = word },
                SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement } assign
                    when Word(assign.Value, assign.Target.Type) is var word && !ReferenceEquals(word, assign.Value) =>
                    assign with { Value = word },
                SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    when ConstantMember(target, assign.Value) is var (member, literal) =>
                    assign with { Target = member, Value = literal },
                SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } arithmetic } assign
                    when ScalarArithmeticInto(target, arithmetic) is var (member, computed) =>
                    assign with { Target = member, Value = computed },
                // object 局部是装箱载体，赋进去的值类型另有来路，不算读第一个字。
                SemanticStatement.Assign { Target: SemanticExpression.Local { Type: var localType } } assign
                    when !IsObject(localType)
                         && Word(assign.Value, localType) is var word
                         && !ReferenceEquals(word, assign.Value) =>
                    assign with { Value = word },
                _ => statement
            };

        private SemanticExpression Expression(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Call { Receiver: { } receiver, Method.DeclaringType: var declaring } member when ReceiverMember(receiver, declaring) is { } first =>
                    member with
                    {
                        Receiver = first,
                        // 接收者是 this、方法声明在别的类型上，前面的趟当成了 base 调用：值类型没有基类方法可调。
                        Dispatch = member.Dispatch == CallDispatch.Base ? CallDispatch.Direct : member.Dispatch,
                        Arguments = member.ParameterTypes.IsDefaultOrEmpty ? member.Arguments : Arguments(member.Arguments, member.ParameterTypes, first, declaring)
                    },
                SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call =>
                    call with { Arguments = Arguments(call.Arguments, call.ParameterTypes, call.Receiver, call.Method?.DeclaringType) },
                SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created =>
                    created with { Arguments = Arguments(created.Arguments, created.ParameterTypes) },
                SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, ParameterTypes.IsDefaultOrEmpty: true, Type: TypeConstraint.ManagedValue { Type: var createdType } } created
                    when ValueFieldTypes(createdType, created.Arguments.Length) is { IsDefaultOrEmpty: false } fieldTypes
                         && Arguments(created.Arguments, fieldTypes) is var rewrittenArgs
                         && !rewrittenArgs.SequenceEqual(created.Arguments) =>
                    created with { Arguments = rewrittenArgs },
                SemanticExpression.NewObject { Members.IsDefaultOrEmpty: false, ParameterTypes.IsDefaultOrEmpty: true, Type: TypeConstraint.ManagedValue { Type: var initType } } initialized
                    when MemberFieldTypes(initType, initialized.Members) is { IsDefaultOrEmpty: false } memberTypes
                         && initialized.Arguments.Length == memberTypes.Length
                         && Arguments(initialized.Arguments, memberTypes) is var rewrittenMembers
                         && !rewrittenMembers.SequenceEqual(initialized.Arguments) =>
                    initialized with { Arguments = rewrittenMembers },
                // 只收标量的位置（下标、算术、比较、数值转换）上的结构体：读的是它开头的那个成员（`presets[(int)settings]`、`(int)x & 1`、`(int)a <= (int)b`）。
                SemanticExpression.ArrayElement { Index: var index, Second: var trailing } element
                    when (Scalar(index, 32, expectFloat: false), trailing is null ? null : Scalar(trailing, 32, expectFloat: false)) is var (member, other) && (member ?? other) is not null =>
                    element with { Index = member ?? index, Second = other ?? trailing },
                SemanticExpression.Unary { Operator: "as" or "is", Operand: var checkedOperand } typeCheck
                    when Word(checkedOperand, new TypeConstraint.ManagedReference(systemObject, typeCheck.Evidence)) is var checkedWord
                         && !ReferenceEquals(checkedWord, checkedOperand) =>
                    typeCheck with { Operand = checkedWord },
                // 标量浮点→整数转换（`fcvtzs x8, s0` / `fcvtzu w8, s0` / `fcvtzs s3, s0`）落在多 lane HFA 结构体（如 Vector3）上时，
                // 机器指令只读 v 寄存器第 0 槽的标量浮点成员（如 `position.x`），与目的寄存器是 GPR（Integer/Unknown/Object）还是 FPR（Float）无关。
                SemanticExpression.Unary { Operator: "int_convert" or "uint_convert", Operand: var intConvOperand } intConversion
                    when FirstScalar(intConvOperand) is { Type: TypeConstraint.Float } floatSourceMember =>
                    intConversion with { Operand = floatSourceMember },
                SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "truncate" or "sign_extend" or "zero_extend", Operand: var operand, Type: TypeConstraint.Integer { Width: var width } } conversion
                    when Scalar(operand, width, expectFloat: false) is { } member =>
                    conversion with { Operand = member },
                // 标量浮点转换（`fmov x9, d0; scvtf d0, x9` 或 `fcvtzs x10, s0`）读的是多 lane HFA 结构体第 0 槽的标量字段。
                SemanticExpression.Unary { Operator: "float_convert", Operand: var operand } floatConversion
                    when FirstScalar(operand) is { } floatMember =>
                    floatConversion with { Operand = floatMember },
                SemanticExpression.Unary { Operator: "bit_cast", Operand: var bitCastOperand, Type: not TypeConstraint.Unknown } bitCast
                    when TryBitCastFirstMember(bitCastOperand, bitCast.Type, out var bitCastMember) =>
                    Fold(bitCastMember),
                SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f", Type: TypeConstraint.Float { Width: var scalarBits } } scalar
                    when LaneZero(scalar.Left, scalarBits) is var left && LaneZero(scalar.Right, scalarBits) is var right
                         && !(ReferenceEquals(left, scalar.Left) && ReferenceEquals(right, scalar.Right)) =>
                    scalar with { Left = left, Right = right },
                // 选出来的标量（`y = c ? v : t`，v 是整颗 q 寄存器里的 Vector2）：结构体的那一臂读第一条 lane。
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse], Type: TypeConstraint.Float { Width: var selectedBits } } selected
                    when LaneZero(whenTrue, selectedBits) is var trueLane && LaneZero(whenFalse, selectedBits) is var falseLane
                         && !(ReferenceEquals(trueLane, whenTrue) && ReferenceEquals(falseLane, whenFalse)) =>
                    selected with { Arguments = [condition, trueLane, falseLane] },
                // 128 位 SIMD 整数逐 lane 运算（如 `sub v0.2d, v0.2d, v1.2d` 对两颗 IntPoint/Vector4Int）：按各 lane 字段重建，绝不能当单寄存器标量截成首字段。
                SemanticExpression.Binary { Operator: "+" or "-" or "&" or "|" or "^", Type: TypeConstraint.Integer { Width: 128 } } vectorBinary
                    when VectorStructBinary(vectorBinary) is { } constructed =>
                    constructed,
                SemanticExpression.Binary { Type: not TypeConstraint.ManagedValue and not TypeConstraint.Integer { Width: > 64 } } binary when HighMemberTest(binary) is { } highMember =>
                    highMember,
                // ARM64 `bfxil` / `ubfx` 从紧凑 <=8B 结构体寄存器中提取成员位段（如 `bfxil(2L << 32, count:Nullable<int>, 32, 32)`），
                // 趁结构体类型仍在先按 Arm64BitfieldSemantics 展开并抽取字段，避免发射层才落成 `Binary(">>u", count, 32)`。
                SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfxil" or "arm64.ubfx" } bitfield
                    when BitfieldStructMember(bitfield) is { } bitfieldRewritten =>
                    bitfieldRewritten,
                // ARM64 `orr x8, x0, x1; cbz x8` 合并两个托管引用的判空：`(a | b) == 0` 即 `a == null && b == null`，`!= 0` 即 `a != null || b != null`。
                SemanticExpression.Binary { Operator: "==" or "!=" } nullOr
                    when TryCombinedReferenceNullCheck(nullOr) is { } combinedNull =>
                    combinedNull,
                // 小于 8 字节的值类型（如 2 字节 bool?）通过 `bfi` / `(old & -65536L) | newVal` 写入低 8*size 位、保留死高位填充：等价于 `newVal`。
                SemanticExpression.Binary { Operator: "|" } subWordOr
                    when TrySubWordOverwrite(subWordOr) is { } overwritten =>
                    overwritten,
                // AAPCS64 子寄存器字段移位抽取（`s >>u (offset * 8)`、`(s >>u (offset * 8)) & mask`、以及 `((s & -4294967296L) * k) >>u 32`）。
                SemanticExpression.Binary { Operator: "&" or ">>u" or ">>", Type: not TypeConstraint.ManagedValue and not TypeConstraint.Integer { Width: > 64 } } shifted when ShiftedMember(shifted) is { } shiftedMember =>
                    shiftedMember,
                SemanticExpression.Binary { Type: not TypeConstraint.ManagedValue and not TypeConstraint.Integer { Width: > 64 } } binary when ScalarOperands(binary) is var (left, right) =>
                    binary with { Left = left, Right = right },
                SemanticExpression.Field { Type: TypeConstraint.Integer or TypeConstraint.Float } field when NarrowedRead(field) is { } narrowed =>
                    narrowed,
                SemanticExpression.Field { IsStatic: false, Receiver: { } owner, Key.DeclaringType: var declaring } read when ReceiverMember(owner, declaring) is { } member =>
                    read with { Receiver = member },
                SemanticExpression.Lambda lambda => RewriteLambda(lambda),
                _ => expression
            };

        /// <summary>
        /// 结构体的方法调开头那个结构体成员的方法（<c>x.EqualsToOther(other.x)</c>，x 在偏移 0）：地址就是 this，机器码里看不出成员，接收者还是 this。
        /// 方法声明在成员的类型上，顺着偏移 0 的成员找得到它就是这个成员。
        /// </summary>
        private SemanticExpression? ReceiverMember(SemanticExpression receiver, TypeKey declaring)
        {
            var current = receiver.Type switch
            {
                TypeConstraint.ManagedValue { Type: var value } => value,
                TypeConstraint.ManagedReference { Type: { } reference } => reference,
                _ => (TypeKey?)null
            };
            if (current is not { } owner
                || TypeKey.SameDefinition(owner, declaring)
                || lookup.IsValueType(owner, context) != true)
            {
                return null;
            }

            var path = receiver;
            for (var depth = 0; depth < 4; depth++)
            {
                if (lookup.FindInstanceField(owner, 0, context) is not { } field)
                {
                    return null;
                }

                path = new SemanticExpression.Field(field.Key, path, false, field.Type, receiver.Evidence);
                switch (field.Type)
                {
                    case TypeConstraint.ManagedValue { Type: var inner } when TypeKey.SameDefinition(inner, declaring):
                        Folded++;
                        return path;
                    case TypeConstraint.ManagedValue { Type: var inner }:
                        owner = inner;
                        continue;
                    // 开头是基元：基元的方法调在它身上（`a.CompareTo(b.AreaID)`，a 的第一个字段是 int）。
                    case TypeConstraint.Integer { Width: var bits, Signedness: var signedness } when declaring is { Namespace: "System" } && IsPrimitiveOf(declaring.Name, bits, signedness):
                    case TypeConstraint.Float { Width: var floatBits } when declaring is { Namespace: "System", Name: "Single" or "Double" } && declaring.Name == (floatBits == 64 ? "Double" : "Single"):
                        Folded++;
                        return path;
                    // 开头是引用：两寄存器的值（`ValueTuple<PedAI, Area>` 在 x0:x1）当接收者用的是 x0（`t.Item1.MyPed`）。
                    case TypeConstraint.ManagedReference { Type: { } held } when TypeKey.SameDefinition(held, declaring) || lookup.IsAssignableTo(held, declaring, context) == true:
                        Folded++;
                        return path;
                    default:
                        return null;
                }
            }

            return null;
        }

        /// <summary>
        /// 声明成结构体的字段按标量读（<c>ldrb w8, [x, #Min]</c> 读 <c>Nullable&lt;Vector3&gt;</c> 开头的 hasValue）：字段定位时只认了偏移，读的是开头那个成员。
        /// </summary>
        private SemanticExpression? NarrowedRead(SemanticExpression.Field field)
        {
            if (field.IsStatic
                || lookup.FindInstanceFieldByName(field.Key.DeclaringType, field.Key.Name, context) is not { Type: TypeConstraint.ManagedValue { Type: var owner } declared }
                || IsPrimitive(owner)
                || NarrowBits(declared) is not null
                || lookup.IsValueType(owner, context) != true
                || FirstMember(field with { Type = declared }, owner) is not { } first
                || (ScalarBits(first.Type) ?? NarrowBits(first.Type)) != ScalarBits(field.Type))
            {
                return null;
            }

            Folded++;
            return first;
        }

        /// <summary>
        /// 标量浮点运算读一颗按 d 寄存器读出来的结构体字段（<c>ldr d0, [x, #RotationEuler]; fmul s1, s0, s2</c>）：只读第 0 条 lane，就是它的首成员
        /// （这个字段被定成了 f64，曾输出 <c>Quaternion.Euler((float)t.RotationEuler, t.RotationEuler.y, t.RotationEuler.z)</c>）。
        /// </summary>
        private SemanticExpression LaneZero(SemanticExpression operand, int bits)
        {
            if (operand is not SemanticExpression.Field { IsStatic: false, Type: TypeConstraint.Float { Width: var width } } field
                || width <= bits
                || lookup.FindInstanceFieldByName(field.Key.DeclaringType, field.Key.Name, context) is not { Type: TypeConstraint.ManagedValue { Type: var owner } declared }
                || IsPrimitive(owner)
                || FirstMember(field with { Type = declared }, owner) is not { Type: TypeConstraint.Float { Width: var memberBits } } first
                || memberBits != bits)
            {
                return operand;
            }

            Folded++;
            return first;
        }

        private static bool IsPlainRead(SemanticExpression value) =>
            value is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement;

        private TypeKey? StructOf(SemanticExpression value) =>
            IsPlainRead(value)
            && value.Type is TypeConstraint.ManagedValue { Type: var owner }
            && !IsPrimitive(owner)
            && NarrowBits(value.Type) is null
            && lookup.DirectBaseType(owner) is not { Namespace: "System", Name: "Enum" }
            && lookup.FindInstanceField(owner, 0, context) is not { Key.Name: "value__" }
            && lookup.IsValueType(owner, context) == true
                ? owner
                : null;

        private static int? ScalarBits(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.Integer { Width: var width } => width,
                TypeConstraint.Float { Width: var width } => width,
                TypeConstraint.Enum { Underlying.Width: var width } => width,
                _ => null
            };

        /// <summary>结构体开头那个标量成员，宽度要和这个位置一样。</summary>
        /// <summary>
        /// 没有四则运算符的结构体局部接一个浮点算式（g1 TaaComponent：<c>float y = s.jitterSpread * v.y</c>，s0 那个局部读的都是首字段，被定成了 s 的类型，<c>(float)s * v.y</c> 编不过）：
        /// 算的是首成员，写的也是首成员。
        /// </summary>
        private (SemanticExpression Target, SemanticExpression Value)? ScalarArithmeticInto(SemanticExpression target, SemanticExpression.Binary arithmetic)
        {
            if (StructOf(target) is not { } owner
                || lookup is not IOperatorDeclarationLookup operators
                || FirstMember(target, owner) is not { Type: TypeConstraint.Float { Width: var width } scalar } first
                || operators.DeclaresOperator(owner, "op_Addition", [null, null])
                || operators.DeclaresOperator(owner, "op_Multiply", [null, scalar])
                || operators.DeclaresOperator(owner, "op_Multiply", [scalar, null]))
            {
                return null;
            }

            SemanticExpression Operand(SemanticExpression operand) => Scalar(operand, width, expectFloat: true) ?? operand;
            Folded++;
            return (first, arithmetic with { Left = Operand(arithmetic.Left), Right = Operand(arithmetic.Right), Type = first.Type });
        }

        private SemanticExpression? Scalar(SemanticExpression value, int bits, bool? expectFloat = null)
        {
            if (value is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var cond, var whenTrue, var whenFalse]
                } sel
                && Scalar(whenTrue, bits, expectFloat) is { } trueScalar
                && Scalar(whenFalse, bits, expectFloat) is { } falseScalar)
            {
                return sel with { Arguments = [cond, trueScalar, falseScalar], Type = trueScalar.Type };
            }

            if (value is SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver.Type: TypeConstraint.ManagedValue { Type: var recvOwner },
                    Key: var selfKey,
                    Type: TypeConstraint.ManagedValue { Type: var selfValOwner }
                } selfTypedField
                && (TypeKey.SameDefinition(recvOwner, selfValOwner) || Short(recvOwner) == Short(selfValOwner)))
            {
                if (lookup.FindInstanceField(recvOwner, 0, context) is { Key: var leadKey, Type: var leadType }
                    && (string.Equals(leadKey.Name, selfKey.Name, StringComparison.Ordinal) || (selfKey.Token is > 0 and var tok && leadKey.Token == tok))
                    && (ScalarBits(leadType) ?? NarrowBits(leadType)) == bits
                    && (expectFloat is null || (leadType is TypeConstraint.Float) == expectFloat.Value))
                {
                    Folded++;
                    return selfTypedField with { Type = leadType };
                }

                return null;
            }

            if (StructOf(value) is not { } owner
                || FirstMember(value, owner) is not { } first
                || (ScalarBits(first.Type) ?? NarrowBits(first.Type)) != bits
                || (expectFloat is not null && (first.Type is TypeConstraint.Float) != expectFloat.Value))
            {
                return null;
            }

            Folded++;
            return first;
        }

        private SemanticExpression? FirstScalar(SemanticExpression value)
        {
            if (value is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var cond, var whenTrue, var whenFalse]
                } sel
                && FirstScalar(whenTrue) is { } trueFirst
                && FirstScalar(whenFalse) is { } falseFirst
                && trueFirst.Type == falseFirst.Type)
            {
                return sel with { Arguments = [cond, trueFirst, falseFirst], Type = trueFirst.Type };
            }

            if (value is SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver.Type: TypeConstraint.ManagedValue { Type: var recvOwner },
                    Key: var selfKey,
                    Type: TypeConstraint.ManagedValue { Type: var selfValOwner }
                } selfTypedField
                && (TypeKey.SameDefinition(recvOwner, selfValOwner) || Short(recvOwner) == Short(selfValOwner)))
            {
                if (lookup.FindInstanceField(recvOwner, 0, context) is { Key: var leadKey, Type: (TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum) and var leadType }
                    && (string.Equals(leadKey.Name, selfKey.Name, StringComparison.Ordinal) || (selfKey.Token is > 0 and var tok2 && leadKey.Token == tok2)))
                {
                    Folded++;
                    return selfTypedField with { Type = leadType };
                }

                return null;
            }

            if (StructOf(value) is not { } owner
                || FirstMember(value, owner) is not { Type: TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum } first)
            {
                return null;
            }

            Folded++;
            return first;
        }

        private TypeKey? TryVectorStructOwner(SemanticExpression.Binary binary) =>
            VectorStructFields(binary, out var owner, out _) ? owner : null;

        private ImmutableArray<TypeConstraint> ValueFieldTypes(TypeKey owner, int arity)
        {
            if (arity <= 1)
            {
                return default;
            }

            if (lookup.ValueTypeInstanceFields(owner, context) is { } fields)
            {
                return fields.Length == arity
                    ? [.. fields.OrderBy(field => field.Offset).Select(field => field.Type)]
                    : default;
            }

            if (lookup is IValueTypePartLookup parts
                && parts.FindInstanceFieldByLayoutIndex(owner, arity, context) is null)
            {
                var builder = ImmutableArray.CreateBuilder<TypeConstraint>(arity);
                for (var i = 0; i < arity; i++)
                {
                    if (parts.FindInstanceFieldByLayoutIndex(owner, i, context) is not { Type: var partType })
                    {
                        return default;
                    }

                    builder.Add(partType);
                }

                return builder.MoveToImmutable();
            }

            return default;
        }

        private ImmutableArray<TypeConstraint> MemberFieldTypes(TypeKey owner, ImmutableArray<FieldKey> members)
        {
            if (members.IsDefaultOrEmpty)
            {
                return default;
            }

            var builder = ImmutableArray.CreateBuilder<TypeConstraint>(members.Length);
            foreach (var member in members)
            {
                if (lookup.FindInstanceFieldByName(owner, member.Name, context) is not { Type: var fieldType })
                {
                    return default;
                }

                builder.Add(fieldType);
            }

            return builder.MoveToImmutable();
        }

        private bool VectorStructFields(
            SemanticExpression.Binary binary,
            out TypeKey owner,
            out ImmutableArray<ValueTypeField> fields)
        {
            owner = default;
            fields = default;
            if (StructOf(binary.Left) is not { } leftOwner
                || StructOf(binary.Right) is not { } rightOwner
                || !TypeKey.SameDefinition(leftOwner, rightOwner)
                || lookup.UnboxedInstanceSize(leftOwner, context) != 16
                || lookup.ValueTypeInstanceFields(leftOwner, context) is not { Length: 2 or 4 } raw)
            {
                return false;
            }

            var ordered = raw.OrderBy(field => field.Offset).ToImmutableArray();
            var laneBytes = 16 / ordered.Length;
            var laneBits = laneBytes * 8;
            for (var index = 0; index < ordered.Length; index++)
            {
                if (ordered[index].Offset != index * laneBytes
                    || ordered[index].Type is not TypeConstraint.Integer { Width: var bits }
                    || bits != laneBits)
                {
                    return false;
                }
            }

            owner = leftOwner;
            fields = ordered;
            return true;
        }

        private SemanticExpression? VectorStructBinary(SemanticExpression.Binary binary)
        {
            if (!VectorStructFields(binary, out var owner, out var fields))
            {
                return null;
            }

            var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(fields.Length);
            var paramTypes = ImmutableArray.CreateBuilder<TypeConstraint>(fields.Length);
            foreach (var field in fields)
            {
                var leftField = new SemanticExpression.Field(field.Key, binary.Left, false, field.Type, binary.Left.Evidence);
                var rightField = new SemanticExpression.Field(field.Key, binary.Right, false, field.Type, binary.Right.Evidence);
                arguments.Add(new SemanticExpression.Binary(binary.Operator, leftField, rightField, field.Type, binary.Evidence));
                paramTypes.Add(field.Type);
            }

            Folded++;
            return new SemanticExpression.NewObject(
                owner,
                arguments.ToImmutable(),
                new TypeConstraint.ManagedValue(owner, binary.Evidence),
                binary.Evidence,
                paramTypes.ToImmutable());
        }

        private static bool IsPrimitiveOf(string name, int bits, Signedness signedness) =>
            (name, bits) switch
            {
                ("Int32", 32) or ("Int16", 16) or ("Int64", 64) or ("SByte", 8) => signedness != Signedness.Unsigned,
                ("UInt32", 32) or ("UInt16", 16) or ("UInt64", 64) or ("Byte", 8) => signedness != Signedness.Signed,
                _ => false
            };

        private (SemanticExpression Left, SemanticExpression Right)? ScalarOperands(SemanticExpression.Binary binary)
        {
            var (leftStruct, rightStruct) = (StructOf(binary.Left), StructOf(binary.Right));
            if (leftStruct is null && rightStruct is null)
            {
                // `args.Value != 0`：调用直接返回 <=16B 非 HFA 结构体（如 Nullable<long>）并仅测首字是否为 0 时，
                // 同样投影为首字段与 0 比较（如 `args.Value.HasValue`），不重复求值调用。
                if (binary.Operator is "==" or "!=")
                {
                    if (SemanticConstants.TryInt64(binary.Right, out var rightZero)
                        && rightZero == 0
                        && binary.Left is SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var leftCallType } }
                        && !IsPrimitive(leftCallType)
                        && lookup.IsValueType(leftCallType, context) == true
                        && ZeroTestedMember(binary.Left, leftCallType) is { } leftTested)
                    {
                        Folded++;
                        return (leftTested, new SemanticExpression.Constant(0L, leftTested.Type, binary.Right.Evidence));
                    }

                    if (SemanticConstants.TryInt64(binary.Left, out var leftZero)
                        && leftZero == 0
                        && binary.Right is SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var rightCallType } }
                        && !IsPrimitive(rightCallType)
                        && lookup.IsValueType(rightCallType, context) == true
                        && ZeroTestedMember(binary.Right, rightCallType) is { } rightTested)
                    {
                        Folded++;
                        return (new SemanticExpression.Constant(0L, rightTested.Type, binary.Left.Evidence), rightTested);
                    }
                }

                return null;
            }

            // 两颗结构体比相等是整颗比（成对读的两个字）。
            if (leftStruct is { } both && rightStruct is not null)
            {
                return binary.Operator is not ("==" or "!=")
                    && FirstMember(binary.Left, both) is { } first
                    && (ScalarBits(first.Type) ?? NarrowBits(first.Type)) is { } width
                    && Scalar(binary.Left, width, first.Type is TypeConstraint.Float) is { } left
                    && Scalar(binary.Right, width, first.Type is TypeConstraint.Float) is { } right
                        ? (left, right)
                        : null;
            }

            var (held, other) = leftStruct is not null ? (binary.Left, binary.Right) : (binary.Right, binary.Left);
            // 和 0 比（`cbz` / `cbnz`）测的是装着它的那一个寄存器。一个寄存器装得下、开头的成员铺满整颗（DOTween RectOptions 只有 bool snapping）：
            // 测的就是那个成员。两个寄存器的值（9–16 字节、非 HFA）只测第一个字，开头的成员正好一个字宽时就是它（UniTask 内联的 Status：
            // `source == null`；写成整颗比 Equals(default) 连 token 也看了，source 为空、token 非零时会去调 null.GetStatus，错码）。
            if (binary.Operator is "==" or "!="
                && SemanticConstants.TryInt64(other, out var zero)
                && zero == 0
                && ZeroTestedMember(held) is { } tested)
            {
                Folded++;
                var cleared = new SemanticExpression.Constant(0L, tested.Type, other.Evidence);
                return leftStruct is not null ? (tested, cleared) : (cleared, tested);
            }

            // 用掩码取开头的位：掩码落在成员的宽度以内就行（bool 成员的 `& 1`）；浮点只认 NaN 测试的那个掩码（别的掩码写出来是数值转换，值就错了）。
            int? expected = ScalarBits(other.Type);
            bool? expectFloatKind = other.Type is TypeConstraint.Float ? true : (other.Type is TypeConstraint.Integer or TypeConstraint.Enum ? false : null);
            if (binary.Operator == "&"
                && SemanticConstants.TryInt64(other, out var mask)
                && StructOf(held) is { } maskedOwner
                && FirstMember(held, maskedOwner) is { } masked
                && (ScalarBits(masked.Type) ?? NarrowBits(masked.Type)) is { } maskedBits
                && (masked.Type is TypeConstraint.Float
                    ? mask == (maskedBits == 64 ? long.MaxValue : int.MaxValue)
                    : maskedBits < 64 && mask >= 0 && mask < 1L << maskedBits))
            {
                expected = maskedBits;
                expectFloatKind = masked.Type is TypeConstraint.Float;
            }

            if (expected is not { } bits || Scalar(held, bits, expectFloatKind) is not { } scalar)
            {
                return null;
            }

            return leftStruct is not null ? (scalar, binary.Right) : (binary.Left, scalar);
        }

        /// <summary>
        /// 整颗结构体按无符号和 2^n − 1 比大小（<c>cmp w8, #0xff; cset hi</c>）：测的是第 n 位往上有没有 1，与开头 n 位无关。值体积里 [n/8, 末尾) 正好是一个
        /// 非浮点成员时，<c>&gt;</c> 是那个成员非零、<c>&lt;=</c> 是它为零（GoogleMobileAds Utils 的 <c>bool?</c> 两字节 {hasValue, value}：<c>x &gt; 255</c> 是 value 那个字节非零）。
        /// 只按位宽判，不看各成员的取值范围。
        /// </summary>
        private SemanticExpression? HighMemberTest(SemanticExpression.Binary binary)
        {
            if (binary.Operator is not (">" or "<=")
                || (binary.Left.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    && binary.Right.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    && binary.Left is not SemanticExpression.Unary { Operator: "cast", Type: TypeConstraint.Integer { Signedness: Signedness.Unsigned } }))
            {
                return null;
            }

            var leftOperand = binary.Left is SemanticExpression.Unary { Operator: "cast", Operand: var unwrappedLeft }
                ? unwrappedLeft
                : binary.Left;
            if ((StructOf(leftOperand)
                    ?? (leftOperand is SemanticExpression.Local { Id: var id } && _structLocals.TryGetValue(id, out var declared) ? declared : (TypeKey?)null)
                    // 调用返回的整颗结构体（属性 getter）：取的是这颗临时值的成员。
                    ?? (leftOperand is SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var returned } } && !IsPrimitive(returned) && lookup.IsValueType(returned, context) == true ? returned : (TypeKey?)null)) is not { } owner
                || !SemanticConstants.TryInt64(binary.Right, out var limit)
                || limit <= 0
                || ((limit + 1) & limit) != 0
                || lookup.UnboxedInstanceSize(owner, context) is not { } size
                || size > 8
                || System.Numerics.BitOperations.TrailingZeroCount((ulong)limit + 1) is var shift && shift % 8 != 0
                || shift / 8 >= size
                || lookup.FindInstanceField(owner, shift / 8, context) is not { } member
                || member.Type is TypeConstraint.Float
                || MemberBytes(member.Type) is not { } bytes
                || shift / 8 + bytes != size)
            {
                return null;
            }

            Folded++;
            var receiver = leftOperand.Type is TypeConstraint.ManagedValue ? leftOperand : leftOperand with { Type = new TypeConstraint.ManagedValue(owner, leftOperand.Evidence) };
            var read = new SemanticExpression.Field(member.Key, receiver, false, member.Type, binary.Evidence);
            return new SemanticExpression.Binary(
                binary.Operator == ">" ? "!=" : "==",
                read,
                new SemanticExpression.Constant(0L, member.Type, binary.Evidence),
                binary.Type,
                binary.Evidence);
        }

        /// <summary>
        /// AAPCS64 单寄存器值类型（体积 &lt;= 8 字节，如 <c>Color32</c>、<c>ObscuredChar</c>、<c>Nullable&lt;E&gt;</c>）
        /// 经右移（<c>s &gt;&gt;u (offset * 8)</c>）或右移加掩码（<c>(s &gt;&gt;u (offset * 8)) &amp; mask</c>）读取偏移 <c>offset</c> 处的字段。
        /// </summary>
        private SemanticExpression? BitfieldStructMember(SemanticExpression.RuntimeIntrinsic bitfield)
        {
            var srcIndex = bitfield.Name == "arm64.bfxil" ? 1 : 0;
            if (bitfield.Arguments.Length <= srcIndex)
            {
                return null;
            }

            var src = bitfield.Arguments[srcIndex];
            var owner = StructOf(src)
                ?? (src is SemanticExpression.Local { Id: var id } && _structLocals.TryGetValue(id, out var declared) ? declared : (TypeKey?)null);
            if (owner is null || Arm64BitfieldSemantics.Lower(bitfield) is not { } lowered)
            {
                return null;
            }

            var before = Folded;
            var rewritten = SemanticExpressionRewrite.Expression(lowered, node =>
                node is SemanticExpression.Binary { Operator: "&" or ">>u" or ">>", Type: not TypeConstraint.ManagedValue and not TypeConstraint.Integer { Width: > 64 } } shifted
                && ShiftedMember(shifted) is { } member
                    ? member
                    : node);
            return Folded > before ? rewritten : null;
        }

        private SemanticExpression? ShiftedMember(SemanticExpression.Binary binary)
        {
            if (binary.Operator == "&")
            {
                SemanticExpression.Binary? shiftExpr = null;
                long mask = 0;
                if (binary.Left is SemanticExpression.Binary { Operator: ">>u" or ">>" } ls && SemanticConstants.TryInt64(binary.Right, out mask))
                {
                    shiftExpr = ls;
                }
                else if (binary.Right is SemanticExpression.Binary { Operator: ">>u" or ">>" } rs && SemanticConstants.TryInt64(binary.Left, out mask))
                {
                    shiftExpr = rs;
                }

                if (shiftExpr is null || mask <= 0)
                {
                    return null;
                }

                if (TryExtractShiftedField(shiftExpr, requireTop: false, out var field, out var fieldBytes))
                {
                    var fullMask = fieldBytes >= 8 ? ulong.MaxValue : (1UL << (fieldBytes * 8)) - 1UL;
                    var uMask = unchecked((ulong)mask);
                    if ((uMask & ~fullMask) != 0)
                    {
                        return null;
                    }

                    Folded++;
                    if (uMask == fullMask)
                    {
                        return field;
                    }

                    return binary with
                    {
                        Left = field,
                        Right = new SemanticExpression.Constant(mask, binary.Right.Type, binary.Evidence)
                    };
                }

                // 掩码限制了输出位宽（如 `ubfx x2, x21, #15, #1` 降成的 `(value >>u 15) & 1`，取 `sbyte?`/`short?` 内
                // 有符号成员的符号位）：只要位区间 [bits, bits + maskBits) 完整落进某个标量整数/枚举字段内，
                // 即可投影为 `((s.f >>u (bits - byteOff * 8)) & mask)`——外层 `& mask` 会清零窄有符号类型提升后的高位符号扩展。
                if (TryExtractMaskedSubField(binary, shiftExpr, mask, out var maskedSubField))
                {
                    Folded++;
                    return maskedSubField;
                }

                return null;
            }

            if (binary.Operator is ">>u" or ">>"
                && TryExtractShiftedField(binary, requireTop: true, out var topField, out _))
            {
                Folded++;
                return topField;
            }

            // `((x & -4294967296L) * k) >>u 32`（ARM64 省去先右移 32 位的乘法优化，如 Vector2Int `x.y * dir.y`）：
            // 高 32 位字段左移 32 位后乘 k 再右移 32 位，模 2^32 位等价于 `x.fieldAt4 * k`。
            if (binary.Operator is ">>u" or ">>"
                && TryMaskedHighWordMultiplyShift(binary, out var highWordProduct))
            {
                Folded++;
                return highWordProduct;
            }

            // 紧凑 <=8B 结构体的顶端字段提取与字段内右移合并成单条移位指令（如 ARM64 `lsr x8, x8, #33`
            // 把 Nullable<PropertyPresence>.value（偏移 4、宽 4B）的 `>>u 32` 与范围测试 `>>u 1` 合并）：
            // 当移位量落在该顶端字段的位区间内且该字段直达有效字顶（上方无其他字段）时，还原为 `s.field >>u (bits - fieldByteOff * 8)`。
            if (binary.Operator is ">>u" or ">>"
                && TryExtractSubFieldShift(binary, out var shiftedTopField))
            {
                Folded++;
                return shiftedTopField;
            }

            return null;
        }

        private SemanticExpression? TryCombinedReferenceNullCheck(SemanticExpression.Binary binary)
        {
            if (binary.Operator is not ("==" or "!="))
            {
                return null;
            }

            SemanticExpression? orExpr = null;
            if (SemanticConstants.TryInt64(binary.Right, out var rightZero) && rightZero == 0)
            {
                orExpr = binary.Left;
            }
            else if (SemanticConstants.TryInt64(binary.Left, out var leftZero) && leftZero == 0)
            {
                orExpr = binary.Right;
            }

            if (orExpr is null)
            {
                return null;
            }

            orExpr = UnwrapCastAndDef(orExpr);
            if (orExpr is not SemanticExpression.Binary { Operator: "|" } orBinary)
            {
                return null;
            }

            var operands = new List<SemanticExpression>();
            if (!CollectManagedReferenceOrChain(orBinary, operands) || operands.Count < 2)
            {
                return null;
            }

            var compareOp = binary.Operator;
            var logicOp = compareOp == "==" ? "&&" : "||";
            var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, binary.Evidence);
            SemanticExpression? combined = null;
            foreach (var operand in operands)
            {
                var check = new SemanticExpression.Binary(
                    compareOp,
                    operand,
                    new SemanticExpression.Constant(0L, operand.Type, binary.Evidence),
                    boolType,
                    binary.Evidence);
                combined = combined is null
                    ? check
                    : new SemanticExpression.Binary(logicOp, combined, check, boolType, binary.Evidence);
            }

            Folded++;
            return combined;
        }

        private SemanticExpression UnwrapCastAndDef(SemanticExpression expr, int depth = 0)
        {
            var current = expr;
            for (var step = depth; step < 6; step++)
            {
                if (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend", Operand: var unwrapped })
                {
                    current = unwrapped;
                    continue;
                }

                if (current is SemanticExpression.Local { Id: var id } && _definitions.TryGetValue(id, out var def))
                {
                    current = def;
                    continue;
                }

                break;
            }

            return current;
        }

        private bool CollectManagedReferenceOrChain(SemanticExpression expr, List<SemanticExpression> operands)
        {
            if (operands.Count > 8)
            {
                return false;
            }

            var node = expr is SemanticExpression.Unary { Operator: "cast" or "zero_extend", Operand: var unwrapped }
                ? unwrapped
                : expr;
            if (node is SemanticExpression.Local { Id: var defId }
                && _definitions.TryGetValue(defId, out var defExpr)
                && defExpr is SemanticExpression.Binary { Operator: "|" } defOr)
            {
                return CollectManagedReferenceOrChain(defOr.Left, operands)
                    && CollectManagedReferenceOrChain(defOr.Right, operands);
            }

            if (node is SemanticExpression.Binary { Operator: "|" } nested)
            {
                return CollectManagedReferenceOrChain(nested.Left, operands)
                    && CollectManagedReferenceOrChain(nested.Right, operands);
            }

            if (node.Type is TypeConstraint.ManagedReference { Type: { } key }
                && lookup.IsValueType(key, context) != true)
            {
                operands.Add(node);
                return true;
            }

            return false;
        }

        private SemanticExpression? TrySubWordOverwrite(SemanticExpression.Binary binary)
        {
            if (binary.Operator != "|")
            {
                return null;
            }

            if (TryMatchSubWordOverwrite(binary.Left, binary.Right, out var written)
                || TryMatchSubWordOverwrite(binary.Right, binary.Left, out written))
            {
                Folded++;
                return written;
            }

            return null;
        }

        private bool TryMatchSubWordOverwrite(
            SemanticExpression maskedSide,
            SemanticExpression valueSide,
            out SemanticExpression written)
        {
            written = null!;
            var resolvedMask = UnwrapCastAndDef(maskedSide);
            if (resolvedMask is not SemanticExpression.Binary { Operator: "&" } masked)
            {
                return false;
            }

            SemanticExpression? prev = null;
            long mask = 0;
            if (SemanticConstants.TryInt64(masked.Right, out mask))
            {
                prev = masked.Left;
            }
            else if (SemanticConstants.TryInt64(masked.Left, out mask))
            {
                prev = masked.Right;
            }

            if (prev is null)
            {
                return false;
            }

            var val = valueSide is SemanticExpression.Unary { Operator: "cast" or "zero_extend", Operand: var unwrappedVal }
                ? unwrappedVal
                : valueSide;
            var owner = StructTypeOf(val);
            if (owner is not { } structType
                || lookup.UnboxedInstanceSize(structType, context) is not int size
                || size is <= 0 or >= 8)
            {
                return false;
            }

            var lowMask = (1L << (size * 8)) - 1L;
            if (mask != ~lowMask)
            {
                return false;
            }

            // 仅当被保留高位的原值与写入值属于同一窄值类型（例如 `bool? x = (x & -65536L) | y`），
            // 或原局部已被全方法证明高 (64 - size*8) 位死填充不可观测时，消除死填充位掩码。
            var prevOwner = StructTypeOf(prev);
            if (prevOwner is not { } prevType || !TypeKey.SameDefinition(prevType, structType))
            {
                var prevNode = prev is SemanticExpression.Unary { Operator: "cast" or "zero_extend", Operand: var uPrev } ? uPrev : prev;
                if (prevNode is not SemanticExpression.Local { Id: var prevId }
                    || !_deadHighBitLocals.TryGetValue(prevId, out var deadType)
                    || !TypeKey.SameDefinition(deadType, structType))
                {
                    return false;
                }
            }

            written = val.Type is TypeConstraint.ManagedValue
                ? val
                : val with { Type = new TypeConstraint.ManagedValue(structType, val.Evidence) };
            return true;
        }

        private Dictionary<int, TypeKey> CollectDeadHighBitLocals(SemanticMethod method, TypeConstraint returnType)
        {
            var seeds = new List<(int TargetId, int PrevId, TypeKey StructType, long HighMask)>();
            var copyNeighbors = new Dictionary<int, HashSet<int>>();
            foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: SemanticExpression.Local src }
                    && dst.Type is not TypeConstraint.ManagedValue
                    && src.Type is not TypeConstraint.ManagedValue)
                {
                    if (!copyNeighbors.TryGetValue(dst.Id, out var dstSet))
                    {
                        copyNeighbors[dst.Id] = dstSet = [];
                    }

                    dstSet.Add(src.Id);
                    if (!copyNeighbors.TryGetValue(src.Id, out var srcSet))
                    {
                        copyNeighbors[src.Id] = srcSet = [];
                    }

                    srcSet.Add(dst.Id);
                }

                if (stmt is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Binary { Operator: "|" } orExpr }
                    || target.Type is TypeConstraint.ManagedValue)
                {
                    continue;
                }

                if (MatchCandidate(orExpr.Left, orExpr.Right, out var prevId, out var structType, out var highMask)
                    || MatchCandidate(orExpr.Right, orExpr.Left, out prevId, out structType, out highMask))
                {
                    seeds.Add((target.Id, prevId, structType, highMask));
                }
            }

            if (seeds.Count == 0)
            {
                return [];
            }

            var verified = new Dictionary<int, TypeKey>();
            var visitedSeeds = new HashSet<int>();
            foreach (var (targetId, prevId, structType, highMask) in seeds)
            {
                if (visitedSeeds.Contains(targetId))
                {
                    continue;
                }

                // 沿 SSA φ 拷贝链扩展出与 `target = newVal | (prev & ~lowMask)` 连通的同一窄值类型载体局部组。
                var group = new HashSet<int> { targetId, prevId };
                var queue = new Queue<int>(group);
                while (queue.Count > 0 && group.Count <= 8)
                {
                    var current = queue.Dequeue();
                    if (copyNeighbors.TryGetValue(current, out var nexts))
                    {
                        foreach (var neighbor in nexts)
                        {
                            if (group.Add(neighbor))
                            {
                                queue.Enqueue(neighbor);
                            }
                        }
                    }
                }

                if (group.Count > 8)
                {
                    continue;
                }

                // 收集单定义辅助局部 `t = g & ~lowMask`（g ∈ group），它在 `g2 = newVal | t` 中只把死高位喂回组内局部。
                var helperIds = new HashSet<int>();
                foreach (var (helperId, def) in _definitions)
                {
                    if (def is SemanticExpression.Binary { Operator: "&" } andDef
                        && TrySelfMaskLocal(andDef, out var maskedLocal, out var maskVal)
                        && group.Contains(maskedLocal)
                        && maskVal == highMask)
                    {
                        helperIds.Add(helperId);
                    }
                }

                if (VerifyDeadHighBitsGroup(method, returnType, group, structType, highMask, helperIds))
                {
                    foreach (var id in group)
                    {
                        verified[id] = structType;
                        visitedSeeds.Add(id);
                    }
                }
            }

            return verified;

            bool MatchCandidate(SemanticExpression maskedSide, SemanticExpression valueSide, out int prevId, out TypeKey structType, out long highMask)
            {
                prevId = 0;
                structType = default;
                highMask = 0;
                var resolvedMask = UnwrapCastAndDef(maskedSide);
                if (resolvedMask is not SemanticExpression.Binary { Operator: "&" } masked
                    || !TrySelfMaskLocal(masked, out prevId, out var mask))
                {
                    return false;
                }

                var val = valueSide is SemanticExpression.Unary { Operator: "cast" or "zero_extend", Operand: var u } ? u : valueSide;
                if (StructTypeOf(val) is not { } st
                    || lookup.UnboxedInstanceSize(st, context) is not int size
                    || size is <= 0 or >= 8)
                {
                    return false;
                }

                var expectedHighMask = ~((1L << (size * 8)) - 1L);
                if (mask != expectedHighMask)
                {
                    return false;
                }

                structType = st;
                highMask = expectedHighMask;
                return true;
            }

            static bool TrySelfMaskLocal(SemanticExpression.Binary andExpr, out int localId, out long mask)
            {
                localId = 0;
                mask = 0;
                if (SemanticConstants.TryInt64(andExpr.Right, out mask)
                    && (andExpr.Left is SemanticExpression.Unary { Operator: "cast" or "zero_extend", Operand: var ul } ? ul : andExpr.Left) is SemanticExpression.Local ll)
                {
                    localId = ll.Id;
                    return true;
                }

                if (SemanticConstants.TryInt64(andExpr.Left, out mask)
                    && (andExpr.Right is SemanticExpression.Unary { Operator: "cast" or "zero_extend", Operand: var ur } ? ur : andExpr.Right) is SemanticExpression.Local rl)
                {
                    localId = rl.Id;
                    return true;
                }

                return false;
            }

            bool VerifyDeadHighBitsGroup(
                SemanticMethod currentMethod,
                TypeConstraint currentReturn,
                HashSet<int> group,
                TypeKey structType,
                long highMask,
                HashSet<int> helperIds)
            {
                foreach (var stmt in currentMethod.Blocks.SelectMany(b => b.Statements))
                {
                    // 辅助局部 t = g & highMask 自身不算外部逃逸，但随后必须核验 t 也只用在 g2 = newVal | t 里。
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local helperLoc }
                        && helperIds.Contains(helperLoc.Id))
                    {
                        continue;
                    }

                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local targetLoc, Value: var rhs }
                        && group.Contains(targetLoc.Id))
                    {
                        if (SemanticConstants.TryInt64(rhs, out var zero) && zero == 0)
                        {
                            continue;
                        }

                        if (rhs is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                            || rhs is SemanticExpression.Unknown)
                        {
                            continue;
                        }

                        if (rhs is SemanticExpression.Local rhsLoc && group.Contains(rhsLoc.Id))
                        {
                            continue;
                        }

                        if (StructTypeOf(rhs) is { } rhsSt && TypeKey.SameDefinition(rhsSt, structType))
                        {
                            continue;
                        }

                        if (rhs is SemanticExpression.Binary { Operator: "|" } orRhs
                            && (MatchCandidate(orRhs.Left, orRhs.Right, out var pA, out var stA, out var hmA) && group.Contains(pA) && TypeKey.SameDefinition(stA, structType) && hmA == highMask
                                || MatchCandidate(orRhs.Right, orRhs.Left, out var pB, out var stB, out var hmB) && group.Contains(pB) && TypeKey.SameDefinition(stB, structType) && hmB == highMask))
                        {
                            continue;
                        }

                        return false;
                    }

                    // 任何针对 helperIds 或组内局部的非预期使用一律否决。
                    foreach (var node in SemanticExpressionWalk.All(stmt))
                    {
                        if (node is SemanticExpression.AddressOf addr
                            && addr.Target is SemanticExpression.Local addrLoc
                            && (group.Contains(addrLoc.Id) || helperIds.Contains(addrLoc.Id)))
                        {
                            return false;
                        }

                        if (node is SemanticExpression.Local usedHelper && helperIds.Contains(usedHelper.Id))
                        {
                            return false;
                        }
                    }

                    if (!AllReadsConsumeGroupAsStruct(stmt, group, structType, currentReturn))
                    {
                        return false;
                    }
                }

                return true;
            }

            static bool ExpectsStruct(TypeConstraint expected, TypeKey structType) =>
                expected switch
                {
                    TypeConstraint.ManagedValue { Type: var v } => TypeKey.SameDefinition(v, structType),
                    TypeConstraint.ManagedByRef { Type: { } b, Direction: ByRefDirection.In } => TypeKey.SameDefinition(b, structType),
                    _ => false
                };

            static bool AllReadsConsumeGroupAsStruct(SemanticStatement stmt, HashSet<int> group, TypeKey structType, TypeConstraint currentReturn)
            {
                var uses = SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>().Count(l => group.Contains(l.Id));
                if (uses == 0)
                {
                    return true;
                }

                var accounted = 0;
                if (stmt is SemanticStatement.Return { Value: SemanticExpression.Local retLoc }
                    && group.Contains(retLoc.Id)
                    && ExpectsStruct(currentReturn, structType))
                {
                    accounted++;
                }

                if (stmt is SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Local assignRhs }
                    && group.Contains(assignRhs.Id)
                    && ExpectsStruct(target.Type, structType))
                {
                    accounted++;
                }

                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    var (args, paramTypes) = node switch
                    {
                        SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
                        SemanticExpression.NewObject created => (created.Arguments, created.ParameterTypes),
                        _ => default
                    };
                    if (args.IsDefaultOrEmpty || paramTypes.IsDefaultOrEmpty)
                    {
                        continue;
                    }

                    for (var i = 0; i < args.Length && i < paramTypes.Length; i++)
                    {
                        var argNode = args[i] is SemanticExpression.Unary { Operator: "cast" or "zero_extend", Operand: var u } ? u : args[i];
                        if (argNode is SemanticExpression.Local argLoc
                            && group.Contains(argLoc.Id)
                            && ExpectsStruct(paramTypes[i], structType))
                        {
                            accounted++;
                        }
                    }
                }

                return accounted == uses;
            }
        }

        private SemanticStatement RetypeDeadHighBitStatement(SemanticStatement statement)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs } assign
                && _deadHighBitLocals.TryGetValue(target.Id, out var deadType))
            {
                var typedTarget = target with { Type = new TypeConstraint.ManagedValue(deadType, target.Evidence) };
                if (SemanticConstants.TryInt64(rhs, out var zero) && zero == 0
                    || rhs is SemanticExpression.Unknown)
                {
                    Folded++;
                    return assign with
                    {
                        Target = typedTarget,
                        Value = new SemanticExpression.RuntimeIntrinsic("Default", [], typedTarget.Type, rhs.Evidence)
                    };
                }

                return assign with { Target = typedTarget };
            }

            return SemanticExpressionMap.Map(statement, expr =>
            {
                if (expr is SemanticExpression.Unary { Operator: "cast" or "zero_extend", Operand: SemanticExpression.Local castLoc }
                    && _deadHighBitLocals.TryGetValue(castLoc.Id, out var castDeadType))
                {
                    return castLoc with { Type = new TypeConstraint.ManagedValue(castDeadType, castLoc.Evidence) };
                }

                if (expr is SemanticExpression.Local loc && _deadHighBitLocals.TryGetValue(loc.Id, out var deadType))
                {
                    return loc with { Type = new TypeConstraint.ManagedValue(deadType, loc.Evidence) };
                }

                return expr;
            });
        }

        private bool TryMaskedHighWordMultiplyShift(
            SemanticExpression.Binary shift,
            out SemanticExpression rewritten)
        {
            rewritten = null!;
            if (!SemanticConstants.TryInt64(shift.Right, out var bits)
                || bits != 32)
            {
                return false;
            }

            var resolvedLeft = UnwrapCastAndDef(shift.Left);
            if (resolvedLeft is not SemanticExpression.Binary { Operator: "*" } mul)
            {
                return false;
            }

            SemanticExpression? structExpr = null;
            SemanticExpression? factor = null;
            if (TryHigh32Mask(mul.Left, out var leftMasked))
            {
                structExpr = leftMasked;
                factor = mul.Right;
            }
            else if (TryHigh32Mask(mul.Right, out var rightMasked))
            {
                structExpr = rightMasked;
                factor = mul.Left;
            }

            if (structExpr is null
                || factor is null
                || StructTypeOf(structExpr) is not { } structType
                || lookup.UnboxedInstanceSize(structType, context) is not int size
                || size != 8
                || lookup.FindInstanceField(structType, 4, context) is not { } member
                || member.Type is TypeConstraint.Float
                || MemberBytes(member.Type) != 4)
            {
                return false;
            }

            var receiver = structExpr.Type is TypeConstraint.ManagedValue
                ? structExpr
                : structExpr with { Type = new TypeConstraint.ManagedValue(structType, structExpr.Evidence) };
            var field = new SemanticExpression.Field(member.Key, receiver, false, member.Type, shift.Evidence);
            var productType = new TypeConstraint.Integer(
                32,
                shift.Operator == ">>u" ? Signedness.Unsigned : Signedness.Signed,
                shift.Evidence);
            rewritten = new SemanticExpression.Binary("*", field, factor, productType, shift.Evidence);
            return true;

            bool TryHigh32Mask(SemanticExpression expr, out SemanticExpression inner)
            {
                inner = null!;
                var node = UnwrapCastAndDef(expr);
                if (node is not SemanticExpression.Binary { Operator: "&" } andExpr)
                {
                    return false;
                }

                const long High32Mask = unchecked((long)0xFFFF_FFFF_0000_0000UL);
                if (SemanticConstants.TryInt64(andExpr.Right, out var rm) && rm == High32Mask)
                {
                    inner = andExpr.Left is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend", Operand: var u } ? u : andExpr.Left;
                    return true;
                }

                if (SemanticConstants.TryInt64(andExpr.Left, out var lm) && lm == High32Mask)
                {
                    inner = andExpr.Right is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend", Operand: var u } ? u : andExpr.Right;
                    return true;
                }

                return false;
            }
        }

        private TypeKey? StructTypeOf(SemanticExpression expr)
        {
            if (StructOf(expr) is { } direct)
            {
                return direct;
            }

            if (expr is SemanticExpression.Local { Id: var id } && _structLocals.TryGetValue(id, out var declared))
            {
                return declared;
            }

            if (expr is SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var returned } }
                && !IsPrimitive(returned)
                && lookup.IsValueType(returned, context) == true)
            {
                return returned;
            }

            if (expr is SemanticExpression.Field { Type: TypeConstraint.ManagedValue { Type: var fieldVal } }
                && !IsPrimitive(fieldVal)
                && lookup.IsValueType(fieldVal, context) == true)
            {
                return fieldVal;
            }

            // 字段本身在 metadata 里声明为值类型（如 Nullable<TEnum>），但 ARM64 `ldr x` 降层时把字段读节点标成了 `i64:Unsigned`：
            // 回查字段声明类型，确保 `property.NullValueHandling >>u 32UL` 能按真实布局解成 `.value`（`.GetValueOrDefault()`）。
            if (expr is SemanticExpression.Field { IsStatic: false } rawField
                && lookup.FindInstanceFieldByName(rawField.Key.DeclaringType, rawField.Key.Name, context)
                    is { Type: TypeConstraint.ManagedValue { Type: var metaVal } }
                && !IsPrimitive(metaVal)
                && lookup.IsValueType(metaVal, context) == true)
            {
                return metaVal;
            }

            return null;
        }

        private bool TryExtractMaskedSubField(
            SemanticExpression.Binary outerAnd,
            SemanticExpression.Binary shift,
            long mask,
            out SemanticExpression rewritten)
        {
            rewritten = null!;
            if (shift.Operator != ">>u"
                || mask <= 0
                || !SemanticConstants.TryInt64(shift.Right, out var bits)
                || bits <= 0)
            {
                return false;
            }

            var owner = StructTypeOf(shift.Left);
            if (owner is not { } structType
                || lookup.UnboxedInstanceSize(structType, context) is not int size
                || size is <= 0 or > 8)
            {
                return false;
            }

            var uMask = unchecked((ulong)mask);
            var maskBits = 64 - System.Numerics.BitOperations.LeadingZeroCount(uMask);
            if (bits + maskBits > size * 8L)
            {
                return false;
            }

            var maxByteOffset = Math.Min((int)(bits / 8), size - 1);
            for (var byteOffset = maxByteOffset; byteOffset >= 0; byteOffset--)
            {
                if (lookup.FindInstanceField(structType, byteOffset, context) is not { } member
                    || member.Type is TypeConstraint.Float
                    || MemberBytes(member.Type) is not int bytes
                    || bytes <= 0)
                {
                    continue;
                }

                var fieldStartBit = byteOffset * 8L;
                var fieldEndBit = (byteOffset + bytes) * 8L;
                if (bits < fieldStartBit || bits + maskBits > fieldEndBit)
                {
                    continue;
                }

                var localShift = bits - fieldStartBit;
                if (member.Type is TypeConstraint.Integer { Width: 1 } && localShift > 0)
                {
                    continue;
                }

                var receiver = shift.Left.Type is TypeConstraint.ManagedValue
                    ? shift.Left
                    : shift.Left with { Type = new TypeConstraint.ManagedValue(structType, shift.Left.Evidence) };
                var field = new SemanticExpression.Field(member.Key, receiver, false, member.Type, shift.Evidence);
                SemanticExpression lhs;
                if (localShift == 0)
                {
                    var fullMask = bytes >= 8 ? ulong.MaxValue : (1UL << (bytes * 8)) - 1UL;
                    if (uMask == fullMask)
                    {
                        rewritten = field;
                        return true;
                    }

                    lhs = field;
                }
                else
                {
                    var shiftWidth = bytes <= 4 ? 32 : 64;
                    lhs = new SemanticExpression.Binary(
                        ">>u",
                        field,
                        new SemanticExpression.Constant(localShift, new TypeConstraint.Integer(32, Signedness.Signed, shift.Evidence), shift.Evidence),
                        new TypeConstraint.Integer(shiftWidth, Signedness.Unsigned, shift.Evidence),
                        shift.Evidence);
                }

                rewritten = outerAnd with
                {
                    Left = lhs,
                    Right = new SemanticExpression.Constant(mask, outerAnd.Right.Type, outerAnd.Evidence)
                };
                return true;
            }

            return false;
        }

        private bool TryExtractSubFieldShift(
            SemanticExpression.Binary shift,
            out SemanticExpression rewritten)
        {
            rewritten = null!;
            if (!SemanticConstants.TryInt64(shift.Right, out var bits)
                || bits <= 0)
            {
                return false;
            }

            var owner = StructTypeOf(shift.Left);
            if (owner is not { } structType
                || lookup.UnboxedInstanceSize(structType, context) is not int size
                || size is <= 0 or > 8)
            {
                return false;
            }

            var effectiveSize = shift.Operator == ">>u" && shift.Type is TypeConstraint.Integer { Width: 32 }
                ? Math.Min(size, 4)
                : size;
            if (bits >= effectiveSize * 8)
            {
                return false;
            }

            var maxByteOffset = Math.Min((int)(bits / 8), effectiveSize - 1);
            for (var byteOffset = maxByteOffset; byteOffset >= 0; byteOffset--)
            {
                if (lookup.FindInstanceField(structType, byteOffset, context) is not { } member
                    || member.Type is TypeConstraint.Float
                    || MemberBytes(member.Type) is not int bytes
                    || byteOffset + bytes != effectiveSize)
                {
                    continue;
                }

                var extraBits = bits - byteOffset * 8L;
                if (extraBits <= 0 || extraBits >= bytes * 8)
                {
                    continue;
                }

                // 逻辑右移在非 4/8 字节有符号成员上不能靠提升到 uint 模拟（会错误符号扩展高位），仅允许 4/8 字节或无符号窄整型；
                // 算术右移只在字段顶对齐 32/64 位寄存器符号位（4/8 字节，或 32 位寄存器顶端的 1/2 字节有符号整型）时位等价。
                var isUnsignedMember = member.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    or TypeConstraint.Enum { Underlying.Signedness: Signedness.Unsigned };
                if (shift.Operator == ">>u" && bytes is not (4 or 8) && !isUnsignedMember)
                {
                    return false;
                }

                if (shift.Operator == ">>" && bytes is not (4 or 8))
                {
                    return false;
                }

                var receiver = shift.Left.Type is TypeConstraint.ManagedValue
                    ? shift.Left
                    : shift.Left with { Type = new TypeConstraint.ManagedValue(structType, shift.Left.Evidence) };
                var field = new SemanticExpression.Field(member.Key, receiver, false, member.Type, shift.Evidence);
                var shiftWidth = bytes <= 4 ? 32 : 64;
                var resultType = new TypeConstraint.Integer(
                    shiftWidth,
                    shift.Operator == ">>u" ? Signedness.Unsigned : Signedness.Signed,
                    shift.Evidence);
                rewritten = new SemanticExpression.Binary(
                    shift.Operator,
                    field,
                    new SemanticExpression.Constant(extraBits, new TypeConstraint.Integer(32, Signedness.Signed, shift.Evidence), shift.Evidence),
                    resultType,
                    shift.Evidence);
                return true;
            }

            return false;
        }

        private bool TryExtractShiftedField(
            SemanticExpression.Binary shift,
            bool requireTop,
            out SemanticExpression field,
            out int fieldBytes)
        {
            field = null!;
            fieldBytes = 0;
            if (!SemanticConstants.TryInt64(shift.Right, out var bits)
                || bits <= 0
                || bits % 8 != 0)
            {
                return false;
            }

            var owner = StructTypeOf(shift.Left);
            if (owner is not { } structType
                || lookup.UnboxedInstanceSize(structType, context) is not int size
                || size is <= 0 or > 8)
            {
                return false;
            }

            var byteOffset = (int)(bits / 8);
            if (byteOffset >= size
                || lookup.FindInstanceField(structType, byteOffset, context) is not { } member
                || member.Type is TypeConstraint.Float
                || MemberBytes(member.Type) is not int bytes
                || byteOffset + bytes > size)
            {
                return false;
            }

            // 32 位无符号右移（ARM64 `lsr wD, wN, #imm`）只作用在低 32 位、高 32 位清零，有效上界是 min(size, 4)。
            var shiftWidth = shift.Type is TypeConstraint.Integer { Width: 32 } ? 32 : 64;
            var effectiveSize = shift.Operator == ">>u" && shiftWidth == 32
                ? Math.Min(size, 4)
                : size;
            if (requireTop)
            {
                if (byteOffset + bytes != effectiveSize)
                {
                    return false;
                }

                var isUnsignedMember = member.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    or TypeConstraint.Enum { Underlying.Signedness: Signedness.Unsigned };
                var isSignedMember = member.Type is TypeConstraint.Integer { Signedness: Signedness.Signed }
                    or TypeConstraint.Enum { Underlying.Signedness: Signedness.Signed };
                if (shift.Operator == ">>")
                {
                    if ((byteOffset + bytes) * 8 != shiftWidth)
                    {
                        return false;
                    }

                    if (bytes * 8 < shiftWidth && !isSignedMember)
                    {
                        if (bytes == 4 && shiftWidth == 64 && isUnsignedMember)
                        {
                            var asrRecv = shift.Left.Type is TypeConstraint.ManagedValue
                                ? shift.Left
                                : shift.Left with { Type = new TypeConstraint.ManagedValue(structType, shift.Left.Evidence) };
                            var asrFld = new SemanticExpression.Field(member.Key, asrRecv, false, member.Type, shift.Evidence);
                            field = new SemanticExpression.Unary("cast", asrFld, new TypeConstraint.Integer(32, Signedness.Signed, shift.Evidence), shift.Evidence);
                            fieldBytes = bytes;
                            return true;
                        }

                        return false;
                    }
                }
                else if (shift.Operator == ">>u" && bytes < 4 && bytes * 8 < shiftWidth && !isUnsignedMember)
                {
                    return false;
                }
            }

            var receiver = shift.Left.Type is TypeConstraint.ManagedValue
                ? shift.Left
                : shift.Left with { Type = new TypeConstraint.ManagedValue(structType, shift.Left.Evidence) };
            field = new SemanticExpression.Field(member.Key, receiver, false, member.Type, shift.Evidence);
            fieldBytes = bytes;
            return true;
        }

        /// <summary>
        /// 整颗结构体和 0 比时实际测到的那个成员：一个寄存器装得下的值，开头的成员要铺满整颗；两个通用寄存器的值，开头的成员要正好一个字宽。
        /// 浮点成员不算（按位测零和浮点比零对 -0f 不一样）。对不上（开头两个 int 拼一个字）返回 null，整颗比照旧。
        /// </summary>
        private SemanticExpression? ZeroTestedMember(SemanticExpression held, TypeKey? explicitOwner = null)
        {
            var resolvedOwner = explicitOwner ?? StructOf(held);
            if (resolvedOwner is not { } owner
                || lookup.UnboxedInstanceSize(owner, context) is not { } size
                || FirstMember(held, owner) is not { } first
                || MemberBytes(first.Type) is not { } bytes)
            {
                return null;
            }

            var tested = size <= pointerSize
                ? size
                : size <= pointerSize * 2 && abi.Classify(new TypeConstraint.ManagedValue(owner, held.Evidence)) is not { IsHomogeneousFloatingAggregate: true }
                    ? pointerSize
                    : 0;
            if (tested <= 0)
            {
                return null;
            }

            if (bytes == tested)
            {
                return first;
            }

            // 第一个寄存器字内其余字节全是结构体对齐填充（例如 Nullable<long>：bool hasValue@0，[1..8) 填充，long value@8），
            // 没有第二个字段落进 [0, tested)，因此对首字的零测试测的必然是首字段。
            return bytes < tested
                && lookup.ValueTypeInstanceFields(owner, context) is { Length: > 0 } fields
                && !fields.Any(field => field.Offset > 0 && field.Offset < tested)
                ? first
                : null;
        }

        private int? MemberBytes(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.Integer { Width: var width } => Math.Max(1, width / 8),
                TypeConstraint.Enum { Underlying.Width: var width } => Math.Max(1, width / 8),
                TypeConstraint.ManagedValue { Type: { } valKey } when IsPrimitive(valKey) => PrimitiveBytes(valKey),
                TypeConstraint.ManagedReference { Type: { } key } when lookup.IsValueType(key, context) == false => pointerSize,
                TypeConstraint.NativePointer => pointerSize,
                _ => NarrowBits(type) is { } bits ? Math.Max(1, bits / 8) : null
            };

        private int? PrimitiveBytes(TypeKey type) =>
            type.Name switch
            {
                "Boolean" or "Byte" or "SByte" => 1,
                "Char" or "Int16" or "UInt16" => 2,
                "Int32" or "UInt32" or "Single" => 4,
                "Int64" or "UInt64" or "Double" => 8,
                "IntPtr" or "UIntPtr" => pointerSize,
                _ => null
            };

        /// <summary>整颗单字段结构体局部收到一个非零常数（或多字段结构体且高位字节全为 0 且仅有首字段）。绝不静默丢弃高位多字段位！</summary>
        private (SemanticExpression Target, SemanticExpression Value)? ConstantMember(SemanticExpression target, SemanticExpression value)
        {
            if (!SemanticConstants.TryInt64(value, out var bits)
                || bits == 0
                || StructOf(target) is not { } owner
                || FirstMember(target, owner) is not { } first
                || MemberBytes(first.Type) is not { } firstBytes
                || lookup.UnboxedInstanceSize(owner, context) is not { } size)
            {
                return null;
            }

            // 仅当首字段覆盖整颗结构体，或结构体无其他非填充字段且高位字节全 0 时，才可安全缩减为首字段赋值。
            if (firstBytes < size)
            {
                var hasOtherFields = lookup.ValueTypeInstanceFields(owner, context) is { Length: > 0 } fields
                    && fields.Any(field => field.Offset > 0);
                if (hasOtherFields || (firstBytes < 8 && (unchecked((ulong)bits) >> (firstBytes * 8)) != 0))
                {
                    return null;
                }
            }

            switch (first.Type)
            {
                case TypeConstraint.Float { Width: 32 } when bits is >= int.MinValue and <= uint.MaxValue:
                    Folded++;
                    return (first, new SemanticExpression.Constant(BitConverter.Int32BitsToSingle(unchecked((int)bits)), first.Type, value.Evidence));
                case TypeConstraint.Float { Width: 64 }:
                    Folded++;
                    return (first, new SemanticExpression.Constant(BitConverter.Int64BitsToDouble(bits), first.Type, value.Evidence));
                case TypeConstraint.Integer or TypeConstraint.Enum:
                    Folded++;
                    return (first, value);
                default:
                    return null;
            }
        }

        private ImmutableArray<SemanticExpression> Arguments(
            ImmutableArray<SemanticExpression> arguments,
            ImmutableArray<TypeConstraint> parameters,
            SemanticExpression? receiver = null,
            TypeKey? declaringType = null)
        {
            if (arguments.IsDefaultOrEmpty)
            {
                return arguments;
            }

            var receiverArgs = receiver?.Type switch
            {
                TypeConstraint.ManagedValue { Type.Arguments: { IsDefaultOrEmpty: false } ga } => ga,
                TypeConstraint.ManagedReference { Type: { Arguments: { IsDefaultOrEmpty: false } ga } } => ga,
                _ => default
            };

            var builder = arguments.ToBuilder();
            for (var index = 0; index < builder.Count && index < parameters.Length; index++)
            {
                var paramType = parameters[index];
                if (!receiverArgs.IsDefaultOrEmpty
                    && paramType is TypeConstraint.ManagedReference { Type: { } openParam }
                    && IsTypeParameter(openParam)
                    && builder[index].Type is TypeConstraint.ManagedValue { Type: var argVt }
                    && IsReceiverTypeArgumentMatch(openParam, argVt, receiverArgs, declaringType))
                {
                    continue;
                }

                builder[index] = Word(builder[index], paramType);
            }

            return builder.ToImmutable();
        }

        private static bool IsReceiverTypeArgumentMatch(
            TypeKey openParam,
            TypeKey actualValueType,
            ImmutableArray<TypeKey> receiverTypeArgs,
            TypeKey? declaringType)
        {
            if (declaringType is { Arguments: { IsDefaultOrEmpty: false } declArgs } && declArgs.Length == receiverTypeArgs.Length)
            {
                for (var i = 0; i < declArgs.Length; i++)
                {
                    if (declArgs[i].Name == openParam.Name && receiverTypeArgs[i].Equals(actualValueType))
                    {
                        return true;
                    }
                }

                return false;
            }

            if (receiverTypeArgs.Length == 1 && openParam.Name == "T" && receiverTypeArgs[0].Equals(actualValueType))
            {
                return true;
            }

            return false;
        }

        private SemanticExpression.Lambda RewriteLambda(SemanticExpression.Lambda lambda)
        {
            var lambdaReturn = LambdaReturn(lambda) ?? new TypeConstraint.Unknown(lambda.Evidence);
            var body = lambda.Body;
            if (!body.IsDefaultOrEmpty)
            {
                var builder = body.ToBuilder();
                var bodyChanged = false;
                for (var index = 0; index < builder.Count; index++)
                {
                    var next = Statement(builder[index], lambdaReturn);
                    if (!ReferenceEquals(next, builder[index]))
                    {
                        builder[index] = next;
                        bodyChanged = true;
                    }
                }

                if (bodyChanged)
                {
                    body = builder.ToImmutable();
                }
            }

            var graph = lambda.Graph is { } existing ? Rewrite(existing, lambdaReturn, mapExpressions: true) : null;
            return ReferenceEquals(body, lambda.Body) && ReferenceEquals(graph, lambda.Graph)
                ? lambda
                : lambda with { Body = body, Graph = graph };
        }

        /// <summary><c>Func&lt;…, TResult&gt;</c> 的 lambda：体里的 return 收的是 TResult。</summary>
        private TypeConstraint? LambdaReturn(SemanticExpression.Lambda lambda)
        {
            if (lambda.DelegateType is not { Name: var name, Arguments: [.., var result] }
                || !name.StartsWith("Func`", StringComparison.Ordinal))
            {
                return null;
            }

            return lookup.IsValueType(result, context) switch
            {
                false => new TypeConstraint.ManagedReference(result, lambda.Evidence),
                true => new TypeConstraint.ManagedValue(result, lambda.Evidence),
                _ => null
            };
        }

        private SemanticExpression Fold(SemanticExpression expression)
        {
            Folded++;
            return expression;
        }

        private bool TryBitCastFirstMember(
            SemanticExpression source,
            TypeConstraint? expected,
            out SemanticExpression member)
        {
            member = null!;
            var owner = StructOf(source) ?? StructTypeOf(source);
            if (owner is null
                && source.Type is TypeConstraint.ManagedValue { Type: var mv }
                && !IsPrimitive(mv)
                && NarrowBits(source.Type) is null
                && lookup.IsValueType(mv, context) == true)
            {
                owner = mv;
            }

            if (owner is not { } resolvedOwner
                || (!resolvedOwner.IsConstructed && resolvedOwner.Name.Contains('`', StringComparison.Ordinal)))
            {
                return false;
            }

            var typedSource = source.Type is TypeConstraint.ManagedValue
                ? source
                : source with { Type = new TypeConstraint.ManagedValue(resolvedOwner, source.Evidence) };
            if (FirstMember(typedSource, resolvedOwner) is not { } first
                || (ScalarBits(first.Type) ?? NarrowBits(first.Type)) is null)
            {
                return false;
            }

            if (expected is not null && !Receives(first.Type, expected))
            {
                return false;
            }

            member = first;
            return true;
        }

        private Dictionary<int, (SemanticExpression Member, TypeConstraint Type)> CollectBitCastFirstFieldLocals(
            SemanticMethod method,
            Dictionary<int, int> assignmentCounts,
            TypeConstraint returnType)
        {
            var candidates = new Dictionary<int, (SemanticExpression Member, TypeConstraint Type, TypeConstraint LocalType)>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Unary { Operator: "bit_cast", Operand: var src }
                    }
                    && assignmentCounts.GetValueOrDefault(target.Id) == 1
                    && TryBitCastFirstMember(src, expected: null, out var first))
                {
                    candidates[target.Id] = (first, first.Type, target.Type);
                }
            }

            if (candidates.Count == 0)
            {
                return [];
            }

            var totalUses = new Dictionary<int, int>();
            var validUses = new Dictionary<int, int>();
            var disqualified = new HashSet<int>();

            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                    ? new[] { assign.Value }
                    : SemanticExpressionWalk.Roots(statement).ToArray();
                foreach (var root in roots)
                {
                    foreach (var expr in SemanticExpressionWalk.All(root))
                    {
                        if (expr is SemanticExpression.Local loc && candidates.ContainsKey(loc.Id))
                        {
                            totalUses[loc.Id] = totalUses.GetValueOrDefault(loc.Id) + 1;
                        }
                    }
                }

                if (statement is SemanticStatement.Return { Value: SemanticExpression.Local retLoc }
                    && candidates.TryGetValue(retLoc.Id, out var retInfo))
                {
                    if (Receives(retInfo.Type, returnType))
                    {
                        validUses[retLoc.Id] = validUses.GetValueOrDefault(retLoc.Id) + 1;
                    }
                    else
                    {
                        disqualified.Add(retLoc.Id);
                    }
                }
                else if (statement is SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Local rhsLoc }
                    && candidates.TryGetValue(rhsLoc.Id, out var assignInfo))
                {
                    if (target.Type is not TypeConstraint.Unknown && Receives(assignInfo.Type, target.Type))
                    {
                        validUses[rhsLoc.Id] = validUses.GetValueOrDefault(rhsLoc.Id) + 1;
                    }
                    else if (target.Type is not TypeConstraint.Unknown)
                    {
                        disqualified.Add(rhsLoc.Id);
                    }
                }

                foreach (var node in roots.SelectMany(SemanticExpressionWalk.All))
                {
                    switch (node)
                    {
                        case SemanticExpression.Call { Arguments: var args, ParameterTypes: { IsDefaultOrEmpty: false } paramTypes }:
                            for (var i = 0; i < args.Length && i < paramTypes.Length; i++)
                            {
                                if (args[i] is SemanticExpression.Local argLoc && candidates.TryGetValue(argLoc.Id, out var callInfo))
                                {
                                    if (Receives(callInfo.Type, paramTypes[i]))
                                    {
                                        validUses[argLoc.Id] = validUses.GetValueOrDefault(argLoc.Id) + 1;
                                    }
                                    else
                                    {
                                        disqualified.Add(argLoc.Id);
                                    }
                                }
                            }

                            break;
                        case SemanticExpression.NewObject { Arguments: var args, ParameterTypes: { IsDefaultOrEmpty: false } paramTypes }:
                            for (var i = 0; i < args.Length && i < paramTypes.Length; i++)
                            {
                                if (args[i] is SemanticExpression.Local argLoc && candidates.TryGetValue(argLoc.Id, out var newInfo))
                                {
                                    if (Receives(newInfo.Type, paramTypes[i]))
                                    {
                                        validUses[argLoc.Id] = validUses.GetValueOrDefault(argLoc.Id) + 1;
                                    }
                                    else
                                    {
                                        disqualified.Add(argLoc.Id);
                                    }
                                }
                            }

                            break;
                        case SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Local castLoc, Type: var castType }
                            when candidates.TryGetValue(castLoc.Id, out var castInfo):
                            if (Receives(castInfo.Type, castType))
                            {
                                validUses[castLoc.Id] = validUses.GetValueOrDefault(castLoc.Id) + 1;
                            }
                            else
                            {
                                disqualified.Add(castLoc.Id);
                            }

                            break;
                        case SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f", Left: var left, Right: var right, Type: TypeConstraint.Float } floatBin:
                            if (left is SemanticExpression.Local leftLoc && candidates.TryGetValue(leftLoc.Id, out var leftInfo))
                            {
                                if (Receives(leftInfo.Type, floatBin.Type))
                                {
                                    validUses[leftLoc.Id] = validUses.GetValueOrDefault(leftLoc.Id) + 1;
                                }
                                else
                                {
                                    disqualified.Add(leftLoc.Id);
                                }
                            }

                            if (right is SemanticExpression.Local rightLoc && candidates.TryGetValue(rightLoc.Id, out var rightInfo))
                            {
                                if (Receives(rightInfo.Type, floatBin.Type))
                                {
                                    validUses[rightLoc.Id] = validUses.GetValueOrDefault(rightLoc.Id) + 1;
                                }
                                else
                                {
                                    disqualified.Add(rightLoc.Id);
                                }
                            }

                            break;
                    }
                }
            }

            var winners = new Dictionary<int, (SemanticExpression Member, TypeConstraint Type)>();
            foreach (var (id, info) in candidates)
            {
                if (disqualified.Contains(id))
                {
                    continue;
                }

                var uses = totalUses.GetValueOrDefault(id);
                var matched = validUses.GetValueOrDefault(id);
                if (uses > 0 && matched == uses
                    || (info.LocalType is not TypeConstraint.Unknown && Receives(info.Type, info.LocalType) && matched == uses))
                {
                    winners[id] = (info.Member, info.Type);
                }
            }

            return winners;
        }

        private SemanticStatement RewriteBitCastLocalStatement(
            SemanticStatement statement,
            IReadOnlyDictionary<int, (SemanticExpression Member, TypeConstraint Type)> bitCastLocals)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                && bitCastLocals.TryGetValue(target.Id, out var info))
            {
                Folded++;
                return assign with
                {
                    Target = target with { Type = info.Type },
                    Value = info.Member
                };
            }

            return SemanticExpressionMap.Map(statement, expr =>
                expr is SemanticExpression.Local loc && bitCastLocals.TryGetValue(loc.Id, out var localInfo)
                    ? loc with { Type = localInfo.Type }
                    : expr);
        }

        /// <summary>
        /// 只收一个寄存器的位置上的值类型 → 偏移 0 上那个字段。
        /// 值类型要按字段事实验收为寄存器里的聚合；开放泛型定义的体积要等实参定下来，不碰。
        /// </summary>
        private SemanticExpression Word(SemanticExpression value, TypeConstraint expected)
        {
            switch (value)
            {
                // 返回寄存器按声明的返回类型重解释（降层的 abi.return_cast）：对两寄存器值就是读它的第一个寄存器字。
                case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned] }
                    when Word(returned, expected) is var word && !ReferenceEquals(word, returned):
                    return word;
                // 选择的两臂各进这个位置。
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] } selected:
                {
                    var yes = Word(whenTrue, expected);
                    var no = Word(whenFalse, expected);
                    return ReferenceEquals(yes, whenTrue) && ReferenceEquals(no, whenFalse)
                        ? selected
                        : selected with { Arguments = [condition, yes, no] };
                }
                case SemanticExpression.Unary { Operator: "bit_cast", Operand: var bitCastSource }
                    when TryBitCastFirstMember(bitCastSource, expected, out var bitCastMember):
                    Folded++;
                    return bitCastMember;
                case SemanticExpression.Unary { Operator: "box" }:
                    return value;
            }

            if (Wrapped(value, expected) is { } wrapped)
            {
                Folded++;
                return wrapped;
            }

            var ownerOpt = value.Type switch
            {
                TypeConstraint.ManagedValue { Type: var mv } => (TypeKey?)mv,
                // 泛型字典/集合的 `get_Item` 等返回值在低层常保留 `ManagedReference(TValue)` 包装，
                // 元数据确认其为值类型时（如 `Dictionary<CoroutineHandle, ProcessIndex>.get_Item`）同样按值类型投影首字段。
                TypeConstraint.ManagedReference { Type: { } mr } when lookup.IsValueType(mr, context) == true => mr,
                _ => null
            };
            if (ownerOpt is not { } owner
                || (!owner.IsConstructed && owner.Name.Contains('`', StringComparison.Ordinal) && lookup.UnboxedInstanceSize(owner, context) is null))
            {
                return value;
            }

            // 较大值类型（或嵌套元组）按值传给其 0 偏移前导值类型成员形参（`AWholeValueGivenToAParameterOfItsLeadingMemberTypeIsThatMember`）
            if (expected is TypeConstraint.ManagedValue { Type: var wantedVt }
                && IsPlainRead(value)
                && !owner.Equals(wantedVt)
                && !IsPrimitive(wantedVt)
                && !IsTypeParameter(wantedVt)
                && lookup.IsValueType(wantedVt, context) == true)
            {
                var leadPath = value;
                var curLeadOwner = owner;
                for (var depth = 0; depth < 4; depth++)
                {
                    var f0 = lookup.FindInstanceField(curLeadOwner, 0, context)
                        ?? (lookup.CompleteUnboxedInstanceFields(curLeadOwner, context) is { Count: > 0 } cFields && cFields[0].Offset == 0 ? cFields[0].Field : null);
                    if (f0 is not { Type: TypeConstraint.ManagedValue { Type: var stepVt } }
                        || IsPrimitive(stepVt))
                    {
                        break;
                    }

                    leadPath = new SemanticExpression.Field(f0.Key, leadPath, false, f0.Type, value.Evidence);
                    if (stepVt.Equals(wantedVt))
                    {
                        Folded++;
                        return leadPath;
                    }

                    curLeadOwner = stepVt;
                }
            }

            var valueShapeType = value.Type is TypeConstraint.ManagedValue
                ? value.Type
                : new TypeConstraint.ManagedValue(owner, value.Evidence);
            var shape = abi.TryClassifyValueTypeReturn(valueShapeType);
            if (ValueTypeAbiLayout.IsSingleRegisterInteger(shape)
                && lookup.FindInstanceField(owner, 0, context) is { } head)
            {
                // 打包在一个寄存器里的结构体（如 `ProcessIndex { Segment seg; int i; }` / `ValueTuple<int, int>` / `KeyValuePair<枚举, float>`）：
                // 若偏移 0 的字段正好与目标枚举/窄整数同型或同宽且总大小大于首字段，直接取该首字段。
                var exactEnumOrValueMatch = (head.Type, expected) switch
                {
                    (TypeConstraint.Enum a, TypeConstraint.Enum b) => TypeKey.SameDefinition(a.Type, b.Type),
                    (TypeConstraint.Enum a, TypeConstraint.ManagedValue b) => TypeKey.SameDefinition(a.Type, b.Type),
                    (TypeConstraint.ManagedValue a, TypeConstraint.Enum b) => TypeKey.SameDefinition(a.Type, b.Type),
                    (TypeConstraint.ManagedValue a, TypeConstraint.ManagedValue b) => TypeKey.SameDefinition(a.Type, b.Type),
                    _ => false
                };
                if ((exactEnumOrValueMatch
                        || (NarrowBits(expected) is { } bits
                            && NarrowBits(head.Type) == bits
                            && lookup.UnboxedInstanceSize(owner, context) > bits / 8))
                    && (lookup.UnboxedInstanceSize(owner, context) is not { } totalSize
                        || lookup.UnboxedInstanceSize(head.Key.DeclaringType, context) is null
                        || totalSize > (NarrowBits(head.Type) ?? 32) / 8))
                {
                    Folded++;
                    return new SemanticExpression.Field(head.Key, value, false, head.Type, value.Evidence);
                }
            }

            // 支持 2-寄存器聚合、HFA 以及 >16B 大结构体（如 ColorGradingModel 的 ChannelMixerSettings/LinearWheelsSettings 等）
            // 偏移 0 上的标量/首字段投影：当目标期望一个标量（float/int/enum）或引用、且首成员链正好匹配目标时，提取该首字段而非留成非法强转 `(float)struct`。
            // 注意单寄存器小结构体（≤8B）已在上方分支处理，不可落入此处的宽泛标量提取（避免将单寄存器句柄/小值类型误投影为其首字段）。
            var allowLargeStructHead = !ValueTypeAbiLayout.IsSingleRegisterInteger(shape)
                && (ValueTypeAbiLayout.IsIndirectStructureReturn(shape)
                    || lookup.UnboxedInstanceSize(owner, context) is > 16)
                && expected is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference;
            if (value is SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: true })
            {
                return value;
            }

            if (value is SemanticExpression.Binary
                {
                    Operator: "+f" or "-f" or "*f" or "/f",
                    Type: TypeConstraint.ManagedValue { Type: var vecBinOwner }
                } vecBin
                && TypeKey.SameDefinition(vecBinOwner, owner)
                && expected is TypeConstraint.Float { Width: var expFloatBits }
                && lookup.FindInstanceField(owner, 0, context) is { Type: TypeConstraint.Float { Width: var f0Bits } }
                && f0Bits == expFloatBits)
            {
                var projLeft = StructOf(vecBin.Left) is { } lOwner && TypeKey.SameDefinition(lOwner, owner) && FirstMember(vecBin.Left, lOwner) is { } lf
                    ? lf
                    : vecBin.Left;
                var projRight = StructOf(vecBin.Right) is { } rOwner && TypeKey.SameDefinition(rOwner, owner) && FirstMember(vecBin.Right, rOwner) is { } rf
                    ? rf
                    : vecBin.Right;
                if (!ReferenceEquals(projLeft, vecBin.Left) || !ReferenceEquals(projRight, vecBin.Right))
                {
                    Folded++;
                    return vecBin with { Left = projLeft, Right = projRight, Type = expected };
                }
            }

            if ((!ValueTypeAbiLayout.IsTwoRegisterAggregate(shape)
                    && shape is not { IsHomogeneousFloatingAggregate: true }
                    && !allowLargeStructHead)
                || FirstMember(value, owner) is not { } first
                || !Receives(first.Type, expected)
                || (expected is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } }
                    && lookup.FindInstanceField(owner, 0, context)?.Type is TypeConstraint.ManagedReference { Type: { } firstRefKey }
                    && !(TypeKey.IsCoreLibAssembly(firstRefKey.Assembly) && firstRefKey.Namespace == "System" && firstRefKey.Name == "Object")
                    && !IsTypeParameter(firstRefKey)
                    && lookup.FindInstanceField(owner, pointerSize, context) is { Type: not TypeConstraint.ManagedReference }))
            {
                return value;
            }

            Folded++;
            // 拼成整颗的几条 lane 里只有第一条进这个位置（g2：`fsqrt s1, s0` 读 `fadd v0.2s` 的第 0 条，第 1 条是用不着的残余）。
            return value is SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false, Arguments: [var lane, ..] } && shape is { IsHomogeneousFloatingAggregate: true }
                ? lane
                : first;
        }

        /// <summary>
        /// 反过来的一种：这个位置要的是只包着一个字段的值类型（<c>UniTask.Awaiter { UniTask task }</c>），给的是那个字段类型的一颗值。
        /// 只有一个成员的聚合和那个成员体积相同、传法相同（AAPCS64 按成员给聚合分类），寄存器 / 内存里是同一串位，机器码里看不出「包」这一步——
        /// 源码里它是一颗 B，唯一的字段就是这颗值：按「各字段依次是这些值的一颗 B」写（和寄存器里拼出来的值同一种写法），
        /// 后面认成 <c>new B(a)</c> 或 <c>new B { f = a }</c>（StructuredInlinedValueMethodPass）。
        /// 以前原样把 A 放在 B 的位置上，发射时成了 <c>(B)a</c>——没有这种转换（CS0030）；碰巧有用户定义转换的，调的也不一定是这一步。
        /// 只认字段和值都是值类型、同一个定义、体积相同的；基元字段（<c>LayerMask { int }</c>）不在这里（那是转换运算符内联，要看运算符的体）。
        /// <c>in</c> 形参（只读引用，<c>TryInvokeContinuation(self, in awaiter)</c>）同样：传进去的是那颗值所在的地址，被调方只读，交一颗临时的 B 等价；
        /// <c>ref</c> / <c>out</c> 要的是一处 B 的存储（被调方会往里写），不在这里。
        /// </summary>
        private SemanticExpression? Wrapped(SemanticExpression value, TypeConstraint expected)
        {
            var outerType = expected switch
            {
                TypeConstraint.ManagedValue { Type: var byValue } => byValue,
                TypeConstraint.ManagedByRef { Type: { } readOnly, Direction: ByRefDirection.In } => readOnly,
                _ => default(TypeKey?)
            };
            if (outerType is not { } outer)
            {
                return null;
            }

            var wrapper = new TypeConstraint.ManagedValue(outer, expected.Evidence);

            // ARM64 上 32 位整型寄存器写入（`mov w1, w8` / `ldr w1`）架构级零扩展高 32 位：
            // 仅当目标 ABI 支持 32->64 隐式零扩展、值本身具有 32 位零扩展来源（常数、zero_extend、32 位掩码、32 位读/字段/调用、w 寄存器），
            // 且目标 8 字节双 32 位整型结构体声明了匹配的 2 参构造且未声明 op_Implicit 时，才包装为 `new T(value, 0)`。
            if (targetAbi.ImplicitZeroExtend32To64
                && pointerSize == 8
                && value.Type is TypeConstraint.Integer { Width: <= 32 } or TypeConstraint.Enum { Underlying.Width: <= 32 }
                && HasZeroExtended32BitProvenance(value, _definitions)
                && !IsPrimitive(outer)
                && lookup.UnboxedInstanceSize(outer, context) == 8
                && lookup.ValueTypeInstanceFields(outer, context) is { Length: 2 } pairFields)
            {
                var ordered = pairFields.OrderBy(f => f.Offset).ToArray();
                var hasMatchingCtor = lookup is not IConstructorSignatureLookup ctors
                    || (ctors.ConstructorParameterTypes(outer, 2) is { Length: 2 } ctorParams
                        && ctorParams[0] is TypeConstraint.Integer or TypeConstraint.Enum
                        && ctorParams[1] is TypeConstraint.Integer or TypeConstraint.Enum);
                if (hasMatchingCtor
                    && ordered[0].Offset == 0
                    && ordered[1].Offset == 4
                    && MemberBytes(ordered[0].Type) == 4
                    && MemberBytes(ordered[1].Type) == 4
                    && ordered[0].Type is TypeConstraint.Integer or TypeConstraint.Enum
                    && ordered[1].Type is TypeConstraint.Integer or TypeConstraint.Enum
                    && !(lookup is IOperatorDeclarationLookup ops && ops.DeclaresOperator(outer, "op_Implicit", [null])))
                {
                    var zero = new SemanticExpression.Constant(0, ordered[1].Type, value.Evidence);
                    return new SemanticExpression.NewObject(
                        outer,
                        [value, zero],
                        wrapper,
                        value.Evidence,
                        [ordered[0].Type, ordered[1].Type]);
                }
            }

            if (value.Type is not TypeConstraint.ManagedValue { Type: var inner }
                || TypeKey.SameDefinition(outer, inner))
            {
                return null;
            }

            var fields = lookup.ValueTypeInstanceFields(outer, context);
            if (s_traceWrapped)
            {
                Console.Error.WriteLine(
                    $"[wrapped] 要 {outer.FullName} 给 {inner.FullName}：字段 "
                    + (fields is { } listed ? string.Join(", ", listed.Select(field => $"{field.Key.Name}@{field.Offset}:{SemanticDump.Type(field.Type)}")) : "查不到")
                    + $" 体积 {lookup.UnboxedInstanceSize(outer, context)} / {lookup.UnboxedInstanceSize(inner, context)}");
            }

            if (fields is not { Length: 1 }
                || fields.Value[0] is not { Offset: 0, Type: TypeConstraint.ManagedValue { Type: var held } } only
                || !TypeKey.SameDefinition(held, inner)
                || lookup.UnboxedInstanceSize(outer, context) is not { } size
                || lookup.UnboxedInstanceSize(inner, context) != size)
            {
                return null;
            }

            // 和别处「按字段次序拼成的一颗值」同一种写法（按位置的 NewObject，形参类型是各字段的类型）：后面由 StructuredInlinedValueMethodPass
            // 按声明的构造函数认成 `new B(a)`，没有构造函数的写成 `new B { f = a }`。
            return new SemanticExpression.NewObject(outer, [value], wrapper, value.Evidence, [only.Type]);
        }

        /// <summary>IL2CPP_TRACE_WRAPPED=1：每次「要一个值类型、给的是另一个值类型」的位置打一行（要的类型的字段、两边的体积）。</summary>
        private static readonly bool s_traceWrapped = Environment.GetEnvironmentVariable("IL2CPP_TRACE_WRAPPED") == "1";

        private static string Short(TypeKey type) =>
            type.Name[(type.Name.LastIndexOfAny(['.', '+', '/']) + 1)..];

        /// <summary>目标是结构体 A，值是另一个结构体 B，A 沿首字段走得到一个 B：写的是那个字段。</summary>
        private SemanticExpression? WrapperField(SemanticExpression target, SemanticExpression value)
        {
            // 数组元素看数组的类型：这个节点的类型可能是按写进去的值定的（`GradientColorKey[]` 的元素标成了 Color）。
            if (target is SemanticExpression.ArrayElement { Second: null, Array.Type: var arrayType } slot
                && ManagedArrayType.TryElement(arrayType, out var declaredElement))
            {
                target = slot with { Type = declaredElement };
            }

            // 值类型方法的 this 定型成 ref T。
            var outer = target.Type switch
            {
                TypeConstraint.ManagedValue { Type: var held } => held,
                TypeConstraint.ManagedReference { Type: { } referenced } when lookup.IsValueType(referenced, context) == true => referenced,
                _ => default(TypeKey?)
            };
            if (outer is not { } outerType
                || value.Type is not TypeConstraint.ManagedValue { Type: var inner }
                || TypeKey.SameDefinition(outerType, inner)
                || lookup.UnboxedInstanceSize(outerType, context) < lookup.UnboxedInstanceSize(inner, context))
            {
                return null;
            }

            var path = target;
            var owner = outerType;
            for (var depth = 0; depth < 4; depth++)
            {
                // 按声明的那一层走：FindInstanceField 按位移会一路走到最里面的标量。
                if (lookup.ValueTypeInstanceFields(owner, context) is not { Length: > 0 } fields
                    || fields.OrderBy(item => item.Offset).First() is not { Type: TypeConstraint.ManagedValue { Type: var next } } field)
                {
                    return null;
                }

                path = new SemanticExpression.Field(field.Key, path, false, field.Type, value.Evidence);
                // 嵌套类型的键有时只写短名（`Enumerator` / `JSONNode.Enumerator`）；体积已经对过了。
                if (TypeKey.SameDefinition(next, inner) || Short(next) == Short(inner))
                {
                    Folded++;
                    return path;
                }

                owner = next;
            }

            return null;
        }

        private SemanticExpression? ReferenceHeadField(SemanticExpression target, SemanticExpression value)
        {
            if (target is SemanticExpression.ArrayElement { Second: null, Array.Type: var arrayType } slot
                && ManagedArrayType.TryElement(arrayType, out var declaredElement))
            {
                target = slot with { Type = declaredElement };
            }

            if (target.Type is not TypeConstraint.ManagedValue { Type: var ownerType }
                || lookup.IsValueType(ownerType, context) != true
                || value.Type is not TypeConstraint.ManagedReference { Type: { } valRef }
                || lookup.IsValueType(valRef, context) == true)
            {
                return null;
            }

            var path = target;
            var owner = ownerType;
            for (var depth = 0; depth < 4; depth++)
            {
                var f0 = lookup.FindInstanceField(owner, 0, context)
                    ?? (lookup.CompleteUnboxedInstanceFields(owner, context) is { Count: > 0 } cFields && cFields[0].Offset == 0 ? cFields[0].Field : null);
                if (f0 is null)
                {
                    return null;
                }

                path = new SemanticExpression.Field(f0.Key, path, false, f0.Type, value.Evidence);
                if (f0.Type is TypeConstraint.ManagedReference { Type: { } fldRef })
                {
                    if (TypeKey.SameDefinition(valRef, fldRef) || lookup.IsAssignableTo(valRef, fldRef, context) == true)
                    {
                        Folded++;
                        return path;
                    }

                    return null;
                }

                if (f0.Type is TypeConstraint.ManagedValue { Type: var nestedVt } && !IsPrimitive(nestedVt))
                {
                    owner = nestedVt;
                    continue;
                }

                return null;
            }

            return null;
        }

        /// <summary>偏移 0 上一路走到标量或引用：<c>kvp.Key</c>、<c>rect.min.x</c>。</summary>
        private SemanticExpression? FirstMember(SemanticExpression value, TypeKey owner)
        {
            var path = value;
            for (var depth = 0; depth < 4; depth++)
            {
                if (lookup.FindInstanceField(owner, 0, context) is not { } field)
                {
                    return null;
                }

                path = new SemanticExpression.Field(field.Key, path, false, field.Type, value.Evidence);
                if (field.Type is not TypeConstraint.ManagedValue { Type: var inner } || NarrowBits(field.Type) is not null || IsPrimitive(inner))
                {
                    return path;
                }

                owner = inner;
            }

            return null;
        }

        private static bool IsPrimitive(TypeKey type) =>
            type is { Namespace: "System", Name: "Boolean" or "Char" or "Byte" or "SByte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr" };

        /// <summary>这个位置收得下这个字段：一样宽的同一类寄存器内容。</summary>
        private bool Receives(TypeConstraint field, TypeConstraint expected) =>
            IsWord(expected) && IsWordField(field) && Fits(field, expected)
            || NarrowBits(expected) is { } bits && NarrowBits(field) == bits
            || field is TypeConstraint.Float { Width: var from } && expected is TypeConstraint.Float { Width: var to } && from == to;

        private static bool HasZeroExtended32BitProvenance(
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            int depth = 0)
        {
            if (depth > 6)
            {
                return false;
            }

            return expr switch
            {
                SemanticExpression.Constant => true,
                SemanticExpression.Unary { Operator: "zero_extend" or "uint_convert" } => true,
                SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right } =>
                    SemanticConstants.TryInt64(left, out var lm) && (unchecked((ulong)lm) >> 32) == 0
                    || SemanticConstants.TryInt64(right, out var rm) && (unchecked((ulong)rm) >> 32) == 0,
                SemanticExpression.Field { Type: TypeConstraint.Integer { Width: <= 32 } or TypeConstraint.Enum { Underlying.Width: <= 32 } } => true,
                SemanticExpression.Call { Type: TypeConstraint.Integer { Width: <= 32 } or TypeConstraint.Enum { Underlying.Width: <= 32 } } => true,
                SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 and <= 4 } => true,
                SemanticExpression.Local local =>
                    local.PreferredName is { Length: >= 2 } pref && pref[0] == 'w' && char.IsAsciiDigit(pref[1])
                    || definitions.TryGetValue(local.Id, out var def) && HasZeroExtended32BitProvenance(def, definitions, depth + 1),
                _ => false
            };
        }

        private static bool IsObject(TypeConstraint type) =>
            type is TypeConstraint.ManagedReference { Type: { } key }
            && TypeKey.IsCoreLibAssembly(key.Assembly)
            && key.Namespace == "System"
            && key.Name == "Object";

        /// <summary>收窄于一个寄存器字的标量的位宽：整数、枚举（泛型代换出来的枚举是值类型键）。</summary>
        private int? NarrowBits(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.Integer { Width: var width } when width < pointerSize * 8 => width,
                TypeConstraint.Enum { Underlying.Width: var width } when width < pointerSize * 8 => width,
                TypeConstraint.ManagedValue { Type: var key } when lookup.FindInstanceField(key, 0, context) is { Key.Name: "value__" } =>
                    lookup.UnboxedInstanceSize(key, context) is { } size && size < pointerSize ? size * 8 : null,
                _ => null
            };

        /// <summary>引用、指针、寄存器宽整数——都只占一个寄存器字。</summary>
        private bool IsWord(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.ManagedReference { Type: { } key } => lookup.IsValueType(key, context) == false,
                TypeConstraint.NativePointer => true,
                TypeConstraint.Integer { Width: var width } => width == pointerSize * 8,
                _ => false
            };

        private bool IsWordField(TypeConstraint type) =>
            type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            || type is TypeConstraint.Integer { Width: var width } && width == pointerSize * 8;

        private bool Fits(TypeConstraint field, TypeConstraint expected) =>
            (field, expected) switch
            {
                (TypeConstraint.ManagedReference { Type: { } from }, TypeConstraint.ManagedReference { Type: { } to }) =>
                    TypeKey.SameDefinition(from, to)
                    || IsTypeParameter(from)
                    || (TypeKey.IsCoreLibAssembly(from.Assembly) && from.Namespace == "System" && from.Name == "Object")
                    || lookup.IsAssignableTo(from, to, context) == true,
                (TypeConstraint.ManagedReference { Type: null }, TypeConstraint.ManagedReference) => true,
                (TypeConstraint.NativePointer, TypeConstraint.NativePointer) => true,
                (TypeConstraint.Integer { Width: var fw }, TypeConstraint.Integer { Width: var ew }) => fw == pointerSize * 8 && ew == pointerSize * 8,
                _ => false
            };

        /// <summary>
        /// 共享泛型字段的类型还是形参（<c>TKey</c>），或共享实例里代替引用实参的 object：
        /// 收它的位置要的是引用，这个实例里它就是那个引用。
        /// </summary>
        private static bool IsTypeParameter(TypeKey key) =>
            key.Assembly.Length == 0 && key.Namespace.Length == 0 && !key.IsConstructed;
    }
}
