using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class HfaValuePacking
{

    private static void ConsiderDivides(
        SemanticBlock block,
        SemanticExpression divisor,
        SemanticExpression lane0,
        SemanticExpression lane1,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyList<SemanticBlock> scope,
        List<SemanticExpression> found)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.Assign
                {
                    Value: SemanticExpression.Binary { Operator: "/" or "/f", Right: var right } binary
                }
                || !SameDivisor(right, divisor, definitions, scope)
                || binary.Equals(lane0)
                || binary.Equals(lane1)
                || found.Any(existing => existing.Equals(binary)))
            {
                continue;
            }

            found.Add(binary);
        }
    }

    /// <summary>
    /// <c>dup v.2s, s</c> / <c>v.s[0]</c> 和标量除法用的是同一个除数。
    /// 只剥广播，不把 <c>fsqrt</c> 再展开，两边停在同一颗局部上即可。
    /// </summary>
    private static bool SameDivisor(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyList<SemanticBlock> scope)
    {
        var canonicalLeft = CanonicalDivisor(left, definitions, scope);
        var canonicalRight = CanonicalDivisor(right, definitions, scope);
        return canonicalLeft is SemanticExpression.Local leftLocal
            && canonicalRight is SemanticExpression.Local rightLocal
            ? leftLocal.Id == rightLocal.Id
            : canonicalLeft.Equals(canonicalRight);
    }

    /// <summary>
    /// 同一寄存器号会在别的块里另有赋值，全局定义因此空着。
    /// 先用这条边自己的块；那里没有，再退回全局单赋值。
    /// </summary>
    private static SemanticExpression? ScopedDefinition(
        int id,
        IReadOnlyList<SemanticBlock> scope,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        SemanticExpression? found = null;
        foreach (var block in scope)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Id: var target },
                        Value: var value
                    }
                    || target != id)
                {
                    continue;
                }

                if (found is not null && !found.Equals(value))
                {
                    return definitions.TryGetValue(id, out var global) ? global : null;
                }

                found = value;
            }
        }

        return found ?? (definitions.TryGetValue(id, out var defined) ? defined : null);
    }

    private static SemanticExpression CanonicalDivisor(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyList<SemanticBlock> scope)
    {
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 6; depth++)
        {
            if (expression is SemanticExpression.Local local
                && seen.Add(local.Id)
                && ScopedDefinition(local.Id, scope, definitions) is { } defined
                && defined is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.lane_splat" or "arm64.dup" or "load.compound_part"
                }
                or SemanticExpression.Local)
            {
                expression = defined;
                continue;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.lane_splat" or "arm64.dup",
                    Arguments: [var splatted]
                })
            {
                expression = splatted;
                continue;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var host, var lane]
                }
                && SemanticConstants.TryInt64(lane, out var index)
                && index == 0)
            {
                expression = host;
                continue;
            }

            break;
        }

        return expression;
    }

    private static bool IsNullableKey(TypeKey key) =>
        key.Name is "Nullable`1" or "Nullable";

    /// <summary>
    /// SIMD 寄存器局部的这次定义只写了一条 32 位 lane：读出 / 算出的 4 字节标量（不是常量——<c>movi</c> 清的是整个寄存器，
    /// 零值在打包时还会按整颗收）。按 lane 算、操作数里有整颗 HFA 的（<c>fmul s0, s8, s0</c>，s0 按「首寄存器记整颗」是整颗
    /// Vector2）不算：那可以是整颗运算 <c>speed * dir</c> 的首 lane，配套的 s1 在同一臂里另算（g2 CoinsScreen.GetRandomizedGemVelocity
    /// 的 <c>c ? Vector2.zero : speed * Vector2.Normalize(…)</c>，定成标量就拆成了 <c>new Vector2(zero.x, y)</c>）。
    /// </summary>
    private static bool IsSingleLaneDefinition(SemanticExpression.Local local, SemanticExpression value, IAbiLayoutClassifier? abi) =>
        VirtualDispatchFolding.IsSimdRegister(local)
        && value is not (SemanticExpression.Constant or SemanticExpression.Local)
        && !(value is SemanticExpression.Field { Evidence: var wideRead } && WideAccessEvidence.Read(wideRead) is { Width: > 4 })
        && value.Type is TypeConstraint.Float { Width: 32 }
            or TypeConstraint.Integer { Width: 32 }
            or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" or "Int32" or "UInt32" } }
        && !LaneWiseOverWholeHfa(value, abi);

    /// <summary>按 lane 的算术（二元 / 一元运算一路往下）里有一个操作数是整颗多 lane 的 HFA。字段投影、调用、读出来的是真标量，不往里看。</summary>
    private static bool LaneWiseOverWholeHfa(SemanticExpression value, IAbiLayoutClassifier? abi) => value switch
    {
        SemanticExpression.Binary binary => LaneWiseOverWholeHfa(binary.Left, abi) || LaneWiseOverWholeHfa(binary.Right, abi),
        SemanticExpression.Unary unary => LaneWiseOverWholeHfa(unary.Operand, abi),
        SemanticExpression.Local or SemanticExpression.Parameter => HomogeneousCount(value.Type, abi) > 1,
        _ => false
    };

    private static IReadOnlyDictionary<int, TypeConstraint> CollectResultTypes(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IOperatorDeclarationLookup? operators = null)
    {
        var locals = new Dictionary<int, TypeConstraint>();
        var conflicted = new HashSet<int>();
        var singleLane = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local lane, Value: var laneValue }
                && IsSingleLaneDefinition(lane, laneValue, abi))
            {
                singleLane.Add(lane.Id);
            }

            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
                || conflicted.Contains(local.Id)
                || LeadingLanesOfOwnType(local, assign.Value)
                // 比字段宽的读（`ldr d1, [x19, #curPos.y]` 是 y、z 两条 lane）：字段的类型说不了寄存器。
                || local.Type is TypeConstraint.Float { Width: > 32 }
                    && assign.Value is SemanticExpression.Field { Evidence: var wideRead }
                    && WideAccessEvidence.Read(wideRead) is { Width: > 4 }
                || ResultType(assign.Value, locals, operators) is not { } type
                // 泛型值类型局部的实参不归这里管：`t = e` 里 e 的类型可能是相同代码折叠记错的实例（Enumerator<int, int> 只有 32 字节，t 按用处定成了 96 字节的那个）。
                || local.Type is TypeConstraint.ManagedValue { Type: { IsConstructed: true } own }
                    && type is TypeConstraint.ManagedValue { Type: var assigned }
                    && TypeKey.SameDefinition(own, assigned))
            {
                continue;
            }

            if (locals.TryGetValue(local.Id, out var existing))
            {
                if (WiderHomogeneous(existing, type, abi) is { } wider)
                {
                    locals[local.Id] = wider;
                }
                else if (TypeConstraintShape.Same(existing, type))
                {
                    // 两处赋值的类型一致，保留即可。
                }
                else if (existing is TypeConstraint.Float && type is TypeConstraint.Float)
                {
                    locals[local.Id] = MeetScalarFloat(existing, type);
                }
                else if (existing is TypeConstraint.Float { Width: > 32 } && HomogeneousCount(type, abi) > 1)
                {
                    // 原始向量寄存器（f64/f128）与同局部另一臂的 HFA 类型汇合时，HFA 是该寄存器的语义类型（与块遍历顺序无关）。
                    locals[local.Id] = type;
                }
                else if (type is TypeConstraint.Float { Width: > 32 } && HomogeneousCount(existing, abi) > 1)
                {
                    // 保留已收到的 HFA 语义类型。
                }
                else if ((existing is TypeConstraint.Float { Width: <= 32 } && IsHomogeneousLaneType(type, abi)
                        && abi?.Classify(type) is { HomogeneousElementKind: Aapcs64TypeKind.Float32 })
                    || (type is TypeConstraint.Float { Width: <= 32 } && IsHomogeneousLaneType(existing, abi)
                        && abi?.Classify(existing) is { HomogeneousElementKind: Aapcs64TypeKind.Float32 }))
                {
                    // 32 位标量与 Float32 HFA 汇合：只保留首 lane 的 32 位 float（见下方 singleLane 说明）。
                    locals[local.Id] = new TypeConstraint.Float(32, existing.Evidence);
                }
                else
                {
                    // 两种互不相容的值类型（例如两个不同枚举分支装箱到同一个 object 局部）不能用后一个覆盖前一个。
                    conflicted.Add(local.Id);
                    locals.Remove(local.Id);
                }

                continue;
            }

            locals[local.Id] = type;
        }

        // 按「首寄存器记整颗」的约定，整颗 HFA 只能从每一处定义都交出整颗的局部上认。另有一处定义只写了一条 32 位 lane
        // （iTween.ColorFrom：s12 一臂是 `fmov s12, s8`——整颗 Color 的 r——另一臂是 `(float)args["r"]`）：这个寄存器是那条 lane，
        // 整颗那几臂只交出首 lane。定成整颗的话标量那一臂就成了 `FromPointer<Color>(float)`。
        foreach (var id in singleLane)
        {
            if (locals.TryGetValue(id, out var whole)
                && IsHomogeneousLaneType(whole, abi)
                && abi?.Classify(whole) is { HomogeneousElementKind: Aapcs64TypeKind.Float32 })
            {
                locals[id] = new TypeConstraint.Float(32, whole.Evidence);
            }
        }

        var definitions = SemanticDefinitions.Collect(method);
        PromotePackedRegisters(method, locals, abi, definitions);
        PromotePeeledLaneRegisters(method, locals, abi);
        PromoteReturnedHomogeneousLocals(method, locals, abi, definitions);
        PromoteIncompleteInsertLocals(method, locals, abi);
        return locals;
    }

    /// <summary>
    /// 方法返回 HFA 时，只写了部分 lane 的 insert 局部仍停在 f128。
    /// 仅对确实经数据流到达 <c>return</c>（或已携带返回类型线索）的中间 insert 局部按返回类型定型；
    /// 绝不把方法内与返回值无关的其它结构体局部（例如 Color 方法里的临时 Vector2/Rect）误改写成返回类型。
    /// </summary>
    private static void PromoteIncompleteInsertLocals(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi)
    {
        if (HomogeneousCount(method.ReturnType, abi) <= 1)
        {
            return;
        }

        // 沿赋值图从所有 Return.Value 反向收集流向返回值的局部，防止劫持与返回值无关的活跃 insert 局部。
        var defsByLocal = new Dictionary<int, List<SemanticExpression>>();
        var readLocals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            SemanticExpression? assignTarget = null;
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local defTarget, Value: var defValue })
            {
                assignTarget = defTarget;
                if (!defsByLocal.TryGetValue(defTarget.Id, out var list))
                {
                    defsByLocal[defTarget.Id] = list = [];
                }

                list.Add(defValue);
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local read && !ReferenceEquals(read, assignTarget))
                {
                    readLocals.Add(read.Id);
                }
            }
        }

        var flowsToReturn = new HashSet<int>();
        var queue = new Queue<int>();
        void EnqueueLocals(SemanticExpression expr)
        {
            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                if (node is SemanticExpression.Local loc && flowsToReturn.Add(loc.Id))
                {
                    queue.Enqueue(loc.Id);
                }
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Return { Value: { } retValue })
            {
                EnqueueLocals(retValue);
            }
        }

        while (queue.Count > 0)
        {
            var id = queue.Dequeue();
            if (defsByLocal.TryGetValue(id, out var exprs))
            {
                foreach (var expr in exprs)
                {
                    EnqueueLocals(expr);
                }
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
                || (readLocals.Contains(local.Id) && !flowsToReturn.Contains(local.Id))
                || HomogeneousCount(TypeOf(local, locals), abi) > 1
                || !IsIncompleteInsertNest(value, abi))
            {
                continue;
            }

            locals[local.Id] = method.ReturnType;
        }
    }

    private static bool IsIncompleteInsertNest(
        SemanticExpression expression,
        IAbiLayoutClassifier? abi)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.compound_part"
            } intrinsic)
        {
            return false;
        }

        var written = new Dictionary<long, SemanticExpression>();
        CollectInsertedLanes(intrinsic, written);
        if (written.Count < 1)
        {
            return false;
        }

        var inferred = InferHomogeneousType(written, abi, null, intrinsic.Evidence);
        return inferred is null || HomogeneousCount(inferred, abi) > written.Count;
    }

    /// <summary>
    /// 返回 HFA 时，SIMD 寄存器还停在 f128 / double。把流进 return 的那颗
    /// 局部标成返回类型，后面 Clamp/insert 才能按槽数收，而不是 FromPointer。
    /// </summary>
    private static void PromoteReturnedHomogeneousLocals(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (HomogeneousCount(method.ReturnType, abi) <= 1)
        {
            return;
        }

        var seen = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Return { Value: { } value })
            {
                PromotePackedSources(value, method.ReturnType, definitions, locals, seen);
            }
        }
    }

    private static void PromotePackedSources(
        SemanticExpression expression,
        TypeConstraint packed,
        IReadOnlyDictionary<int, SemanticExpression> assigns,
        Dictionary<int, TypeConstraint> locals,
        HashSet<int> seen)
    {
        switch (expression)
        {
            case SemanticExpression.Local local:
                // 返回位置提供的是使用约束。已知结构体的转换发生在使用处，不能覆盖定义的类型。
                if (!seen.Add(local.Id)
                    || !assigns.TryGetValue(local.Id, out var defined)
                    || (TypeOf(local, locals) is TypeConstraint.ManagedValue known
                        && !TypeConstraintShape.Same(known, packed))
                    || (defined.Type is TypeConstraint.ManagedValue source
                        && !TypeConstraintShape.Same(source, packed)))
                {
                    return;
                }

                locals[local.Id] = packed;
                PromotePackedSources(defined, packed, assigns, locals, seen);

                return;
            case SemanticExpression.Call call
                when call.DisplayName == "Pow" && call.Arguments.Length >= 2:
                PromotePackedSources(call.Arguments[1], packed, assigns, locals, seen);
                return;
            case SemanticExpression.Call call
                when IsLaneWiseFloat(call) || call.DisplayName == "Exp2":
                if (!call.Arguments.IsDefaultOrEmpty)
                {
                    PromotePackedSources(
                        call.Arguments[0],
                        packed,
                        assigns,
                        locals,
                        seen);
                }

                return;
            case SemanticExpression.Binary binary
                when binary.Operator is "&" or "|" or "^" or "&~":
                PromotePackedSources(binary.Left, packed, assigns, locals, seen);
                PromotePackedSources(binary.Right, packed, assigns, locals, seen);
                return;
            case SemanticExpression.Unary unary:
                PromotePackedSources(unary.Operand, packed, assigns, locals, seen);
                return;
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments.Length: >= 3
                } select:
                // ssa.select(cond, trueVal, falseVal)：Arguments[0] 是布尔条件，绝不能定型成 HFA！只传播两臂。
                PromotePackedSources(select.Arguments[1], packed, assigns, locals, seen);
                PromotePackedSources(select.Arguments[2], packed, assigns, locals, seen);
                return;
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.fcmlt" or "arm64.fcmgt" or "arm64.fcmge"
                        or "arm64.fcmle" or "arm64.fcmeq"
                } compare
                when !compare.Arguments.IsDefaultOrEmpty:
                PromotePackedSources(
                    compare.Arguments[0],
                    packed,
                    assigns,
                    locals,
                    seen);
                return;
        }
    }

    /// <summary>
    /// SIMD 寄存器类型还停在 float，但已经用 <c>load.compound_part(v, i&gt;0)</c>
    /// 取后几个 lane：它其实是整颗 HFA。跟旁边的 Quaternion / Vector 运算一对上
    /// 就把类型写回去，后面 <c>new T(v, v[1], …)</c> 才能收成 v。
    /// </summary>
    private static void PromotePackedRegisters(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var packed = new HashSet<int>();
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part" or "insert.compound_part",
                    Arguments.Length: >= 2
                } part
                && SemanticConstants.TryInt64(part.Arguments[1], out var index)
                && index > 0
                && LocalId(part.Arguments[0]) is { } packedId)
            {
                packed.Add(packedId);
            }
        }

        if (packed.Count == 0)
        {
            return;
        }

        foreach (var id in packed)
        {
            if (definitions.TryGetValue(id, out var defined)
                && HomogeneousSourceType(defined, locals, abi, definitions) is { } source)
            {
                TryPromote(
                    new SemanticExpression.Local(id, "v", source, source.Evidence),
                    source,
                    packed,
                    locals,
                    abi,
                    definitions,
                    fromUsageContext: false);
            }
        }

        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            switch (expression)
            {
                case SemanticExpression.NewObject created
                    when HomogeneousCount(created.Type, abi) > 1:
                    foreach (var argument in created.Arguments)
                    {
                        TryPromote(argument, created.Type, packed, locals, abi, definitions, fromUsageContext: true);
                    }

                    break;
                case SemanticExpression.Binary binary
                    when binary.Operator is "*" or "*f" or "/" or "/f"
                        or "+" or "+f" or "-" or "-f":
                    var leftType = TypeOf(binary.Left, locals);
                    var rightType = TypeOf(binary.Right, locals);
                    if (IsOperatorOverloadType(leftType))
                    {
                        TryPromote(binary.Right, leftType, packed, locals, abi, definitions, fromUsageContext: true);
                    }

                    if (IsOperatorOverloadType(rightType))
                    {
                        TryPromote(binary.Left, rightType, packed, locals, abi, definitions, fromUsageContext: true);
                    }

                    if (TryLaneHost(binary.Left, out var leftHost)
                        && HomogeneousSourceType(binary.Right, locals, abi, definitions)
                            is { } fromRight)
                    {
                        TryPromote(leftHost, fromRight, packed, locals, abi, definitions, fromUsageContext: true);
                    }

                    if (TryLaneHost(binary.Right, out var rightHost)
                        && HomogeneousSourceType(binary.Left, locals, abi, definitions)
                            is { } fromLeft)
                    {
                        TryPromote(rightHost, fromLeft, packed, locals, abi, definitions, fromUsageContext: true);
                    }

                    if (TryLaneHost(binary.Left, out leftHost)
                        && TryLaneHost(binary.Right, out rightHost))
                    {
                        if (HomogeneousSourceType(leftHost, locals, abi, definitions)
                            is { } leftOwner)
                        {
                            TryPromote(rightHost, leftOwner, packed, locals, abi, definitions, fromUsageContext: true);
                        }

                        if (HomogeneousSourceType(rightHost, locals, abi, definitions)
                            is { } rightOwner)
                        {
                            TryPromote(leftHost, rightOwner, packed, locals, abi, definitions, fromUsageContext: true);
                        }
                    }

                    break;
                case SemanticExpression.Call call
                    when call.DisplayName is "op_Multiply" or "op_Addition" or "op_Subtraction":
                    foreach (var argument in call.Arguments)
                    {
                        var type = TypeOf(argument, locals);
                        if (!IsOperatorOverloadType(type))
                        {
                            continue;
                        }

                        foreach (var other in call.Arguments)
                        {
                            TryPromote(other, type, packed, locals, abi, definitions, fromUsageContext: true);
                        }
                    }

                    break;
            }
        }
    }

    private static bool TryLaneHost(
        SemanticExpression expression,
        out SemanticExpression host)
    {
        host = expression;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 1
            } part)
        {
            return false;
        }

        host = part.Arguments[0];
        return true;
    }

    private static TypeConstraint? HomogeneousSourceType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int>? visiting = null,
        int depth = 0)
    {
        // load.compound / 加减把同一棵树再绕回来时，只记局部号不够。
        // ImageSliceWithUV.ModifyMesh 的 UV 网格会留下这种环。
        if (depth > 64)
        {
            return null;
        }

        visiting ??= [];
        var current = SemanticDefinitions.Deref(expression, definitions);
        var typed = TypeOf(current, locals);
        if (IsHomogeneousLaneType(typed, abi))
        {
            return typed;
        }

        switch (current)
        {
            case SemanticExpression.Local local
                when visiting.Add(local.Id) && definitions.TryGetValue(local.Id, out var defined):
                return HomogeneousSourceType(defined, locals, abi, definitions, visiting, depth + 1);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.compound_part",
                Arguments.Length: >= 1
            } insertIntrinsic:
                return HomogeneousSourceType(
                    insertIntrinsic.Arguments[0],
                    locals,
                    abi,
                    definitions,
                    visiting,
                    depth + 1);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound",
                Arguments.Length: >= 1
            } loadIntrinsic
                when loadIntrinsic.Arguments.Length == 1
                    || (SemanticConstants.TryInt64(loadIntrinsic.Arguments[1], out var compoundOffset) && compoundOffset == 0):
                return HomogeneousSourceType(
                    loadIntrinsic.Arguments[0],
                    locals,
                    abi,
                    definitions,
                    visiting,
                    depth + 1);
            case SemanticExpression.Binary binary
                when binary.Operator is "+" or "+f" or "-" or "-f" or "*" or "*f" or "/" or "/f":
                var left = HomogeneousSourceType(binary.Left, locals, abi, definitions, visiting, depth + 1);
                var right = HomogeneousSourceType(binary.Right, locals, abi, definitions, visiting, depth + 1);
                if (left is not null
                    && right is not null
                    && TypeKeyOf(left) is { } leftKey
                    && TypeKeyOf(right) is { } rightKey
                    && TypeKey.SameDefinition(leftKey, rightKey))
                {
                    return left;
                }

                return left ?? right;
            default:
                return IsHomogeneousLaneType(current.Type, abi) ? current.Type : null;
        }
    }

    private static void TryPromote(
        SemanticExpression expression,
        TypeConstraint type,
        HashSet<int> packed,
        Dictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool fromUsageContext)
    {
        if (LocalId(expression) is not { } id
            || !packed.Contains(id)
            || locals.TryGetValue(id, out var existing)
                && existing is TypeConstraint.ManagedValue
            || !FitsRegister(expression, type, abi))
        {
            return;
        }

        // 由旁边运算/构造上下文倒推的 HFA 提升，绝不能覆盖「常量、已知字段读、或已有托管基址类型的 load.compound/load.unknown」：
        // 例如 `ldp s3, s4, [this, #32]` 读两个独立 float 字段 `x`/`y`，按旁边的 Vector3 运算把它标成 Vector3 会把第 1 条 lane 错写成 `this.x.y`；
        // `0L` 被标成 Quaternion 会产出 `0L.z` / `0L.w`。这类定义的真实类型只能由其基址对象元数据布局决定。
        if (fromUsageContext
            && definitions.TryGetValue(id, out var defined)
            && IsManagedLayoutOwnedDefinition(defined))
        {
            return;
        }

        locals[id] = type;
    }

    private static bool IsManagedLayoutOwnedDefinition(SemanticExpression defined) =>
        defined switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Field => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                Arguments: [var baseExpr, ..]
            } => baseExpr.Type is TypeConstraint.ManagedReference { Type: not null }
                or TypeConstraint.ManagedValue
                or TypeConstraint.ManagedByRef { Type: not null },
            _ => false
        };

    /// <summary>
    /// 一颗 d 寄存器局部（降层按指令定成 64 位）只有 8 个字节，装不下比它大的值：三个 float 的 Vector3 是 12 字节。
    /// 旁边的操作数是什么类型说明不了它是什么——<c>ldp d10, d1, [observer]</c> 读出来的是矩阵的 (m00, m10)，
    /// 逐 lane 乘的是一颗 Vector3 的 x：按旁边定成 Vector3 之后第 1 条 lane 成了 <c>.y</c>（发出来是 <c>m00.y</c>）。
    /// </summary>
    private static bool FitsRegister(SemanticExpression expression, TypeConstraint type, IAbiLayoutClassifier? abi) =>
        expression is not SemanticExpression.Local { Type: TypeConstraint.Float { Width: 64 } }
        || abi?.Classify(type) is not { Size: > 8 };

    /// <summary>
    /// SIMD 寄存器被剥成首 lane 之后，类型还停在 float。若每个赋值都能抬回同一颗
    /// HFA，且这个局部只当作 HFA 用（属性 setter、同构形参），就把类型写回去。
    /// 后面按 HFA 槽改写时，<c>(a.x-b.x)/s*k</c> 才能收成 <c>(a-b)/s*k</c>。
    /// 仍拿去乘加、比较的局部不要动——那是源码里的标量。
    /// </summary>
    private static void PromotePeeledLaneRegisters(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> locals,
        IAbiLayoutClassifier? abi)
    {
        if (abi is null)
        {
            return;
        }

        var assignments = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!assignments.TryGetValue(local.Id, out var values))
            {
                values = [];
                assignments[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var lifted = new Dictionary<int, TypeConstraint>();
        foreach (var (id, values) in assignments)
        {
            if (locals.TryGetValue(id, out var existing)
                && existing is TypeConstraint.ManagedValue)
            {
                continue;
            }

            TypeConstraint? type = null;
            var matches = true;
            foreach (var value in values)
            {
                if (TryAssignedHomogeneous(value, abi) is not { } next)
                {
                    matches = false;
                    break;
                }

                if (type is null)
                {
                    type = next;
                    continue;
                }

                if (TypeKeyOf(type) is not { } already
                    || TypeKeyOf(next) is not { } incoming
                    || !TypeKey.SameDefinition(already, incoming))
                {
                    matches = false;
                    break;
                }
            }

            if (matches && type is not null)
            {
                lifted[id] = type;
            }
        }

        if (lifted.Count == 0)
        {
            return;
        }

        var homogeneous = new HashSet<int>();
        var scalar = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            ClassifyHomogeneousUses(statement, lifted, abi, homogeneous, scalar);
        }

        foreach (var (id, type) in lifted)
        {
            if (homogeneous.Contains(id) && !scalar.Contains(id))
            {
                locals[id] = type;
            }
        }
    }

    private static TypeConstraint? TryAssignedHomogeneous(
        SemanticExpression value,
        IAbiLayoutClassifier? abi)
    {
        if (value.Type is TypeConstraint.ManagedValue managed
            && HomogeneousCount(managed, abi) > 1)
        {
            return managed;
        }

        return TryLiftFirstLane(value, null, null, abi)?.Type;
    }

    private static void ClassifyHomogeneousUses(
        SemanticStatement statement,
        Dictionary<int, TypeConstraint> lifted,
        IAbiLayoutClassifier? abi,
        HashSet<int> homogeneous,
        HashSet<int> scalar)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                if (assign.Target is SemanticExpression.Field field
                    && LocalId(assign.Value) is { } stored)
                {
                    RecordDeclaredUse(stored, field.Type, lifted, abi, homogeneous, scalar);
                }

                ClassifyHomogeneousUses(assign.Value, lifted, abi, homogeneous, scalar);
                break;
            case SemanticStatement.Expression expression:
                ClassifyHomogeneousUses(expression.Value, lifted, abi, homogeneous, scalar);
                break;
            case SemanticStatement.Return { Value: { } returned }:
                ClassifyHomogeneousUses(returned, lifted, abi, homogeneous, scalar);
                break;
            case SemanticStatement.Throw thrown:
                ClassifyHomogeneousUses(thrown.Value, lifted, abi, homogeneous, scalar);
                break;
            case SemanticStatement.ConditionalBranch branch:
                ClassifyHomogeneousUses(branch.Condition, lifted, abi, homogeneous, scalar);
                break;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    ClassifyHomogeneousUses(argument, lifted, abi, homogeneous, scalar);
                }

                break;
        }
    }

    private static void ClassifyHomogeneousUses(
        SemanticExpression expression,
        Dictionary<int, TypeConstraint> lifted,
        IAbiLayoutClassifier? abi,
        HashSet<int> homogeneous,
        HashSet<int> scalar)
    {
        switch (expression)
        {
            case SemanticExpression.Call call:
                ClassifyCallUses(call, lifted, abi, homogeneous, scalar);
                if (call.Receiver is { } receiver)
                {
                    ClassifyHomogeneousUses(receiver, lifted, abi, homogeneous, scalar);
                }

                foreach (var argument in call.Arguments)
                {
                    if (argument is not SemanticExpression.Local)
                    {
                        ClassifyHomogeneousUses(argument, lifted, abi, homogeneous, scalar);
                    }
                }

                break;
            case SemanticExpression.NewObject created:
                // `new Vector2(x, y)` 实参个数等于分量数：每个实参都是标量分量，不是装着整颗 HFA 的寄存器；
                // 只有 `new Vector3(vector2, 0f)` 这种实参少于分量数的构造，实参才可能是一颗更小的 HFA。
                var componentwise = created.Arguments.Length >= HomogeneousCount(created.Type, abi);
                foreach (var argument in created.Arguments)
                {
                    if (LocalId(argument) is { } packed)
                    {
                        if (componentwise)
                        {
                            RecordScalarLocal(argument, lifted, scalar);
                        }
                        else
                        {
                            RecordDeclaredUse(packed, created.Type, lifted, abi, homogeneous, scalar);
                        }

                        continue;
                    }

                    ClassifyHomogeneousUses(argument, lifted, abi, homogeneous, scalar);
                }

                break;
            case SemanticExpression.Binary binary:
                RecordScalarLocal(binary.Left, lifted, scalar);
                RecordScalarLocal(binary.Right, lifted, scalar);
                ClassifyHomogeneousUses(binary.Left, lifted, abi, homogeneous, scalar);
                ClassifyHomogeneousUses(binary.Right, lifted, abi, homogeneous, scalar);
                break;
            case SemanticExpression.Field { Receiver: { } fieldReceiver }:
                if (fieldReceiver is not SemanticExpression.Local)
                {
                    ClassifyHomogeneousUses(fieldReceiver, lifted, abi, homogeneous, scalar);
                }

                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (intrinsic.Name is "load.compound_part" or "insert.compound_part"
                    && intrinsic.Arguments.Length >= 1
                    && LocalId(intrinsic.Arguments[0]) is { } partId
                    && lifted.ContainsKey(partId))
                {
                    homogeneous.Add(partId);
                    break;
                }

                foreach (var argument in intrinsic.Arguments)
                {
                    RecordScalarLocal(argument, lifted, scalar);
                    if (argument is not SemanticExpression.Local)
                    {
                        ClassifyHomogeneousUses(argument, lifted, abi, homogeneous, scalar);
                    }
                }

                break;
            case SemanticExpression.Unary unary:
                RecordScalarLocal(unary.Operand, lifted, scalar);
                ClassifyHomogeneousUses(unary.Operand, lifted, abi, homogeneous, scalar);
                break;
        }
    }

    private static void ClassifyCallUses(
        SemanticExpression.Call call,
        Dictionary<int, TypeConstraint> lifted,
        IAbiLayoutClassifier? abi,
        HashSet<int> homogeneous,
        HashSet<int> scalar)
    {
        var types = call.ParameterTypes;
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (LocalId(call.Arguments[index]) is not { } id || !lifted.ContainsKey(id))
            {
                continue;
            }

            if (!types.IsDefaultOrEmpty && index < types.Length)
            {
                RecordDeclaredUse(id, types[index], lifted, abi, homogeneous, scalar);
                continue;
            }

            var name = call.DisplayName ?? call.Method?.Name;
            if (types.IsDefaultOrEmpty
                && call.Arguments.Length == 1
                && name is { Length: > 4 }
                && name.StartsWith("set_", StringComparison.Ordinal))
            {
                homogeneous.Add(id);
                continue;
            }

            scalar.Add(id);
        }
    }

    private static void RecordDeclaredUse(
        int id,
        TypeConstraint declared,
        Dictionary<int, TypeConstraint> lifted,
        IAbiLayoutClassifier? abi,
        HashSet<int> homogeneous,
        HashSet<int> scalar)
    {
        if (!lifted.ContainsKey(id))
        {
            return;
        }

        if (HomogeneousCount(declared, abi) > 1)
        {
            homogeneous.Add(id);
            return;
        }

        scalar.Add(id);
    }

    private static void RecordScalarLocal(
        SemanticExpression expression,
        Dictionary<int, TypeConstraint> lifted,
        HashSet<int> scalar)
    {
        if (LocalId(expression) is { } id && lifted.ContainsKey(id))
        {
            scalar.Add(id);
        }
    }

    private static int? LocalId(SemanticExpression expression) =>
        expression is SemanticExpression.Local local ? local.Id : null;

    private static TypeConstraint? ResultType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IOperatorDeclarationLookup? operators = null)
    {
        if (expression is SemanticExpression.Binary binary
            && OperatorResult(binary, value => TypeOf(value, locals), operators: operators) is { } vector)
        {
            return vector;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && FloatSelectType(intrinsic, value => TypeOf(value, locals)) is { } selected)
        {
            return selected;
        }

        if (ScalarMathFType(expression, locals) is { } math)
        {
            return math;
        }

        // 寄存器宽度的局部接住了值类型字段/调用（pressPosition 这种 HFA）：
        // 随后 new Vector2(local, y) 才能看见第一实参已经是目标类型。
        if (expression.Type is TypeConstraint.ManagedValue { Type.Namespace: not "System" } managed)
        {
            return managed;
        }

        // `a.z - b.z` 的局部还停在整数宽度时，后面的 `useZ ? t : 0` 会落成 object / 0UL。
        // 机器层 fsub 的定型经常是寄存器宽度，不能只看 expression.Type 是不是 Float。
        // AAPCS64 的 callee-saved 是 d8-d15：float32 除法写进 d10 仍是 float，
        // 不是 C# 的 double。
        if (expression is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } floatOp)
        {
            if (IsScalarFloat32(floatOp.Left, locals) && IsScalarFloat32(floatOp.Right, locals))
            {
                return new TypeConstraint.Float(32, floatOp.Evidence);
            }

            return floatOp.Type as TypeConstraint.Float
                ?? new TypeConstraint.Float(32, floatOp.Evidence);
        }

        // 读一条 lane 不会比 q 还宽：`ldp s1, s2` 的结果按寄存器的 φ 定型成 f128 时，读到的仍是 4 字节的一条。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Type: TypeConstraint.Float { Width: > 64 } } lane)
        {
            return new TypeConstraint.Float(32, lane.Evidence);
        }

        if (expression.Type is TypeConstraint.Float floatType)
        {
            return floatType;
        }

        return null;
    }

    /// <summary>
    /// 局部按 lane-0 约定是一颗 HFA 值类型，定义是从同型值开头的一次窄读（g3 SVG.PathArcTo 的 <c>ldr d3, [sp, #point]</c> 读 point 的 x、y 两条 lane）：
    /// 读按寄存器宽度记成 f64，可寄存器里装的是这颗值类型的头几条 lane，不是 double。按 f64 改定之后，lane 1 的 <c>v3.y</c> 落到了
    /// float 上，写出 <c>point.x.y</c>（错码）。这种局部留着自己的值类型。
    /// </summary>
    private static bool LeadingLanesOfOwnType(SemanticExpression.Local local, SemanticExpression value) =>
        local.Type is TypeConstraint.ManagedValue { Type: { Namespace: not "System" } own }
        && value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Type: TypeConstraint.Float } load
        && load.Arguments is [{ Type: TypeConstraint.ManagedValue { Type: var source } }, ..] arguments
        && (arguments.Length == 1 || SemanticConstants.TryInt64(arguments[1], out var offset) && offset == 0)
        && TypeKey.SameDefinition(source, own);

    private static TypeConstraint TypeOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals) =>
        expression is SemanticExpression.Local local
        && locals.TryGetValue(local.Id, out var typed)
            ? typed
            : expression.Type;

    /// <summary>
    /// 丢掉的 SIMD 累加器：<c>load.unknown(Default, 8)</c> /
    /// <c>load.compound_part(lost, 1)</c> 随后只跟 <c>VectorN.x/y/z</c> 做
    /// 浮点加减。源码就是 <c>var acc = Vector3.zero</c>，2020–6000 的 HFA
    /// 零值都是这套 lane。
    /// </summary>
    private static HashSet<int> CollectLostZeroLanes(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var addends = new HashSet<int>();
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.Binary
                {
                    Operator: "+" or "+f" or "-" or "-f"
                } binary)
            {
                continue;
            }

            if (IsHomogeneousComponentField(binary.Right)
                && binary.Left is SemanticExpression.Local left)
            {
                addends.Add(left.Id);
            }

            if (IsHomogeneousComponentField(binary.Left)
                && binary.Right is SemanticExpression.Local right)
            {
                addends.Add(right.Id);
            }
        }

        var zeros = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                }
                && addends.Contains(target.Id)
                && IsLostHomogeneousSeed(value, definitions))
            {
                zeros.Add(target.Id);
            }
        }

        return zeros;
    }

    private static bool IsHomogeneousComponentField(SemanticExpression expression) =>
        expression is SemanticExpression.Field
        {
            Key.Name: "x" or "y" or "z" or "w" or "r" or "g" or "b" or "a",
            Receiver: { Type: TypeConstraint.ManagedValue }
        };

    private static bool IsLostHomogeneousSeed(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var current = expression;
        var visited = new HashSet<int>();
        for (var depth = 0; depth < 6; depth++)
        {
            current = current switch
            {
                SemanticExpression.Unary { Operand: var inner } => inner,
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: "abi.return_cast" or "castclass" or "isinst" or "unbox",
                    Arguments.Length: >= 1
                } cast => cast.Arguments[0],
                _ => current
            };

            if (current is SemanticExpression.Unknown
                || SemanticAbi.IsPlaceholder(current)
                || current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "Default" or "Uninitialized"
                })
            {
                return true;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } load)
            {
                current = load.Arguments[0];
                continue;
            }

            if (current is not SemanticExpression.Local local || !visited.Add(local.Id))
            {
                return false;
            }

            if (definitions is null || !definitions.TryGetValue(local.Id, out current))
            {
                return local.Type is TypeConstraint.Unknown or TypeConstraint.ManagedReference;
            }
        }

        return false;
    }

    private static TypeConstraint FloatLaneType(
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        EvidenceSet evidence) =>
        TypeOf(local, locals) is TypeConstraint.Float { Width: 64 }
            ? new TypeConstraint.Float(64, evidence)
            : new TypeConstraint.Float(32, evidence);

    /// <summary>
    /// 只有一侧是非 System 值类型、且是乘除时，结果跟着它走：<c>scale * 0.75f</c>
    /// 仍是向量。加减是单 lane（<c>a.x - b</c>），不要提成整颗 HFA。
    /// </summary>
    private static TypeConstraint? OperatorResult(
        SemanticExpression.Binary binary,
        Func<SemanticExpression, TypeConstraint> typeOf,
        IAbiLayoutClassifier? abi = null,
        TypeConstraint? expected = null,
        IOperatorDeclarationLookup? operators = null)
    {
        if (binary.Operator is not ("*" or "*f" or "/" or "/f"))
        {
            return null;
        }

        var left = IsOperatorOverloadType(typeOf(binary.Left));
        var right = IsOperatorOverloadType(typeOf(binary.Right));
        if (left == right)
        {
            return null;
        }

        // 降层按指令定的结果是一条 32 位浮点（标量 `fmul s3, s3, s5`；向量指令在降层时已按 lane 拆成逐条标量）：机器只算了一条 lane，
        // 操作数寄存器里装着整颗多 lane 的值（`ldr q3` 重读的溢出槽）也只读第 0 条。用处要的就是那颗整值时（剥成首 lane 的算式交给收 Vector2 的 setter）
        // 才按首寄存器约定提成整颗；构造的一路、标量运算的一侧要的是这一条 lane，提成整颗会让「首实参已是整颗 T」把构造的其余几路当残渣丢掉
        // （jigsaw InitPiece 的 mainTextureOffset 丢了 y）。
        var aggregate = left ? typeOf(binary.Left) : typeOf(binary.Right);
        if (binary.Type is TypeConstraint.Float { Width: 32 }
            && HomogeneousCount(aggregate, abi) > 1
            && !(expected is TypeConstraint.ManagedValue { Type: var wanted }
                && aggregate is TypeConstraint.ManagedValue { Type: var held }
                && TypeKey.SameDefinition(wanted, held)))
        {
            return null;
        }

        // 整数乘除（GPR 上的 mul / sdiv）另一边是整数：是整数运算，值类型那一边只是定型旧了的寄存器标量
        // （g3 ArtifactsItem.PrepareItem 的 <c>myInfo.state * 100</c> 曾按 <c>Vector3 * float</c> 把 100 改成 100f、结果定成 ArtifactItem）。
        if (binary.Operator is "*" or "/" && typeOf(left ? binary.Right : binary.Left) is TypeConstraint.Integer)
        {
            return null;
        }

        // 元数据里该值类型本身没有声明对应的「值类型 × 标量」运算符（例如 Quaternion 没有 float * Quaternion / Quaternion * float）时，
        // 标量浮点乘除只是取首 lane 参与浮点运算，结果仍是标量，不能把结果局部误定成该值类型。
        if (operators is not null
            && aggregate is TypeConstraint.ManagedValue { Type: var owner }
            && typeOf(left ? binary.Right : binary.Left) is TypeConstraint.Float scalar)
        {
            var opName = binary.Operator is "*" or "*f" ? "op_Multiply" : "op_Division";
            TypeConstraint.Float?[] exactOperands = left ? [null, scalar] : [scalar, null];
            var declares = operators.DeclaresOperator(owner, opName, exactOperands);
            if (!declares && scalar.Width == 64 && binary.Operator is "*f" or "/f")
            {
                var narrow = new TypeConstraint.Float(32, binary.Evidence);
                TypeConstraint.Float?[] narrowOperands = left ? [null, narrow] : [narrow, null];
                declares = operators.DeclaresOperator(owner, opName, narrowOperands);
            }

            if (!declares)
            {
                return null;
            }
        }

        return left ? typeOf(binary.Left) : typeOf(binary.Right);
    }

    private static bool IsOperatorOverloadType(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type.Namespace: not "System" }
            or TypeConstraint.ManagedReference { Type: { Namespace: not "System" } };

    /// <summary>
    /// 能按 lane 拆的只有 HFA 值类型（ABI 事实齐的时候按分量数判；没有 ABI 时退回
    /// 「非 System 值类型」）。引用类型永远不是。
    /// </summary>
    private static bool IsHomogeneousLaneType(TypeConstraint type, IAbiLayoutClassifier? abi, IValueTypePartLookup? parts = null)
    {
        if (type is not TypeConstraint.ManagedValue { Type: { Namespace: not "System" } vt })
        {
            return false;
        }

        if (abi is not null)
        {
            return HomogeneousCount(type, abi) > 1;
        }

        if (parts is IInstanceFieldLookup lookup)
        {
            if (lookup.FindInstanceField(vt, 0) is { Key.Name: "value__" })
            {
                return false;
            }

            if (lookup.ValueTypeInstanceFields(vt) is { } members)
            {
                return members.Length is >= 2 and <= 4 && members.All(m => m.Type is TypeConstraint.Float);
            }
        }

        if (parts is not null)
        {
            return parts.FindInstanceFieldByLayoutIndex(vt, 0) is { Type: TypeConstraint.Float }
                && parts.FindInstanceFieldByLayoutIndex(vt, 1) is { Type: TypeConstraint.Float };
        }

        return true;
    }

    /// <summary>
    /// <c>csel</c> 一侧是整数 0、一侧是 float 常量：结果是 float，不是寄存器宽度。
    /// </summary>
    private static TypeConstraint? FloatSelectType(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        Func<SemanticExpression, TypeConstraint>? typeOf = null)
    {
        if (intrinsic is not
            {
                Name: "ssa.select",
                Arguments: [_, var whenTrue, var whenFalse]
            })
        {
            return null;
        }

        if (intrinsic.Type is TypeConstraint.Float)
        {
            return intrinsic.Type;
        }

        // csel 写进通用寄存器时，选择节点本身常还是 Unknown / 64 位整数。
        if (intrinsic.Type is not (TypeConstraint.Integer { Width: >= 32 } or TypeConstraint.Unknown))
        {
            return null;
        }

        var trueFloat = IsFloatValue(whenTrue, typeOf);
        var falseFloat = IsFloatValue(whenFalse, typeOf);
        if (!trueFloat && !falseFloat)
        {
            return null;
        }

        var width = TypeOfFloat(whenTrue, typeOf) == 64 || TypeOfFloat(whenFalse, typeOf) == 64
            ? 64
            : 32;
        return new TypeConstraint.Float(width, intrinsic.Evidence);
    }

    private static bool IsFloatValue(
        SemanticExpression expression,
        Func<SemanticExpression, TypeConstraint>? typeOf = null) =>
        (typeOf?.Invoke(expression) ?? expression.Type) is TypeConstraint.Float
        || expression is SemanticExpression.Constant { Value: float or double };

    private static int TypeOfFloat(
        SemanticExpression expression,
        Func<SemanticExpression, TypeConstraint>? typeOf = null) =>
        (typeOf?.Invoke(expression) ?? expression.Type) is TypeConstraint.Float { Width: 64 }
        || expression is SemanticExpression.Constant { Value: double }
            ? 64
            : 32;

    private static SemanticStatement RewriteStatement(
        SemanticStatement statement,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        TypeConstraint returnType,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                var target = Rewrite(assign.Target, abi, locals, state, parts: parts, definitions: definitions);
                var value = Rewrite(assign.Value, abi, locals, state, target.Type, parts, definitions);
                // `str s` / 字段是 float 时，机器只用 ext 结果的 lane 0。
                // imm 是按 float 滑过的字节数：ext(a, b, 4) 的 lane 0 是 a 的第二分量。
                if (target.Type is TypeConstraint.Float { Width: <= 32 })
                {
                    var defined = SemanticDefinitions.Deref(value, definitions);
                    var lane = ScalarizeVectorOperand(defined, abi, locals, parts, definitions);
                    if (!ReferenceEquals(lane, defined))
                    {
                        value = lane;
                    }
                }

                if (target is SemanticExpression.Local zeroed
                    && state.LostZeroLanes.Contains(zeroed.Id)
                    && IsLostHomogeneousSeed(assign.Value, definitions))
                {
                    value = Zero(FloatLaneType(zeroed, locals, assign.Evidence), assign.Evidence);
                }
                if (value.Type is TypeConstraint.Float { Width: <= 32 }
                    && target is SemanticExpression.Local local
                    && local.Type is TypeConstraint.Float { Width: > 32 }
                    && value is not SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "insert.compound_part" or "load.compound" or "load.unknown"
                    }
                    && WideAccessEvidence.Read(value.Evidence) is not { Width: > 4 })
                {
                    target = local with { Type = value.Type };
                }

                // 标量写进内存里的 HFA：只写 lane 0 那几个字节，别的分量不动（写寄存器才把高位清零）。按整颗写就把它们清了。
                if (target is SemanticExpression.Field or SemanticExpression.ArrayElement
                    && target.Type is TypeConstraint.ManagedValue { Type: var memoryType } memory
                    && HomogeneousCount(memory, abi) > 1
                    && !IsPackedValue(value, memory, abi)
                    && value is not SemanticExpression.Constant // 常量 0 是整颗清零（`str xzr, [x, #off]`，8 字节的 Vector2），不是 lane 0。
                && IsFirstLaneScalar(value, locals)
                    && parts?.FindInstanceFieldByLayoutIndex(memoryType, 0) is { Type: TypeConstraint.Float } leading)
                {
                    target = new SemanticExpression.Field(leading.Key, target, false, leading.Type, assign.Evidence);
                }

                if (TrySplatScalarStore(target, value, abi, assign.Evidence, locals, state.DoubledSplatLocals) is { } splat)
                {
                    value = splat;
                }
                else if (TryFirstLaneScalarStore(target, value, abi, locals, assign.Evidence) is { } firstLane)
                {
                    value = firstLane;
                }
                else if (TryRetypeHomogeneousConstruction(target, value, abi, assign.Evidence) is { } retyped)
                {
                    value = retyped;
                }

                return ReferenceEquals(target, assign.Target) && ReferenceEquals(value, assign.Value)
                    ? assign
                    : assign with { Target = target, Value = value };
            case SemanticStatement.Expression expression:
                var rewritten = Rewrite(expression.Value, abi, locals, state, parts: parts, definitions: definitions);
                return ReferenceEquals(rewritten, expression.Value)
                    ? expression
                    : expression with { Value = rewritten };
            case SemanticStatement.Return { Value: { } returned } ret:
                var expectedReturn = returned is SemanticExpression.NewObject or SemanticExpression.Binary { Type: TypeConstraint.ManagedValue }
                    ? null
                    : returnType;
                var next = Rewrite(returned, abi, locals, state, expectedReturn, parts, definitions);
                return ReferenceEquals(next, returned) ? ret : ret with { Value = next };
            case SemanticStatement.ConditionalBranch branch:
                var condition = Rewrite(branch.Condition, abi, locals, state, parts: parts, definitions: definitions);
                return ReferenceEquals(condition, branch.Condition)
                    ? branch
                    : branch with { Condition = condition };
            case SemanticStatement.StoreIntrinsic store:
                var arguments = RewriteAll(store.Arguments, abi, locals, state, parts: parts, definitions: definitions);
                return arguments == store.Arguments
                    ? store
                    : store with { Arguments = arguments };
            default:
                return statement;
        }
    }

    private static ImmutableArray<SemanticExpression> RewriteAll(
        ImmutableArray<SemanticExpression> arguments,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        ConstructedState state,
        ImmutableArray<TypeConstraint> expectedTypes = default,
        IValueTypePartLookup? parts = null,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        int rewriteDepth = 0)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            var expected = !expectedTypes.IsDefault && index < expectedTypes.Length
                ? expectedTypes[index]
                : null;
            var next = Rewrite(arguments[index], abi, locals, state, expected, parts, definitions, rewriteDepth);
            if (ReferenceEquals(next, arguments[index]))
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[index] = next;
        }

        return builder?.ToImmutable() ?? arguments;
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        ConstructedState state,
        TypeConstraint? expected = null,
        IValueTypePartLookup? parts = null,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        int rewriteDepth = 0,
        bool isBinaryOperand = false)
    {
        // insert.compound_part ↔ 加减互相生成时，剥 lane 再 Rewrite 会绕回去。
        // SplineMesh.Stretch 这类网格拉伸会留下这种环。
        if (rewriteDepth > 64)
        {
            return expression;
        }

        var nextDepth = rewriteDepth + 1;
        SemanticExpression current = expression switch
        {
            SemanticExpression.Local local => RetypeLocal(local, locals),
            SemanticExpression.Constant constant => NarrowConstant(constant, expected),
            SemanticExpression.Call call => RewriteCall(call, abi, locals, parts, definitions, expected, state, nextDepth),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                RewriteIntrinsic(intrinsic, abi, locals, expected, parts, definitions, state, nextDepth),
            SemanticExpression.NewObject created =>
                RewriteNewObject(created, abi, locals, parts, definitions, state, nextDepth),
            SemanticExpression.Binary binary =>
                RewriteBinary(binary, abi, locals, expected, parts, definitions, state, nextDepth),
            SemanticExpression.Field field => RewriteField(field, abi, locals, parts, definitions, state, nextDepth),
            SemanticExpression.Lambda lambda => RewriteLambda(lambda, abi, locals, parts, definitions, state),
            // 转换 / 取负的操作数里同样有 lane 读（`scvtf v0.2s` 逐 lane 之后是 `(float)lane0(v)`）；操作数的期望类型与结果无关。
            SemanticExpression.Unary unary when Rewrite(unary.Operand, abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: nextDepth) is var operand
                && !ReferenceEquals(operand, unary.Operand) => unary with { Operand = operand },
            _ => expression
        };

        // 运算的操作数位置上，成对读的令牌不是向量（见 TryLiftFirstLane）：赋给值类型局部、传给值类型形参的第 0 路才代表整颗值。
        if (expected is not null
            && HomogeneousCount(expected, abi) > 1
            && TryLiftFirstLane(current, definitions, expected, abi) is { } lifted
            && !(isBinaryOperand && lifted.Type is TypeConstraint.ManagedReference))
        {
            return lifted;
        }

        return PeelIfScalarExpected(current, expected, abi, locals, parts);
    }

    private static SemanticExpression RetypeLocal(
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, TypeConstraint> locals) =>
        locals.TryGetValue(local.Id, out var type)
        && !TypeConstraintShape.Same(type, local.Type)
            ? local with { Type = type }
            : local;

    private static SemanticExpression RewriteNewObject(
        SemanticExpression.NewObject created,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state,
        int rewriteDepth)
    {
        // 引用类型的 new 是一次真分配：`new Material(source)` 是拷贝构造出的另一个对象，不是 ABI 摊开的同类型值
        // （以前按值类型收成了 `source` 本身，Car 的材质克隆就成了改原材质）。只改写实参。
        if (created.Type is TypeConstraint.ManagedReference)
        {
            var rewrittenArguments = RewriteAll(created.Arguments, abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: rewriteDepth);
            return rewrittenArguments == created.Arguments ? created : created with { Arguments = rewrittenArguments };
        }

        var arguments = PeelLeadingHomogeneousArgument(
            RewriteAll(created.Arguments, abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: rewriteDepth),
            parts as IInstanceFieldLookup,
            parts);
        var constructed = created.Type is TypeConstraint.ManagedValue
            ? created.Type
            : new TypeConstraint.ManagedValue(created.ObjectType, created.Evidence);
        if (abi is not null && HomogeneousCount(constructed, abi) > 1)
        {
            arguments = NarrowHomogeneousArguments(arguments);
        }

        var next = arguments == created.Arguments
            ? created
            : created with { Arguments = arguments };
        next = TryFillLostHomogeneousLane(next, parts, definitions) ?? next;
        var simplified = SimplifyConstructed(next, abi, definitions, parts, state);
        if (simplified is not SemanticExpression.NewObject packed)
        {
            return simplified;
        }

        return TryShareMissingLaneFactor(packed)
            ?? simplified;
    }

    /// <summary>
    /// HFA 构造里 N-1 路已经是同一颗值的分量，剩下一路是
    /// <c>load.unknown(default, fpOff)</c>：sp 丢了之后 z/w 常打在丢失栈槽上。
    /// 构造参数顺序就是 AAPCS64 分量顺序，缺的那路补回对应字段。
    /// </summary>
    private static SemanticExpression.NewObject? TryFillLostHomogeneousLane(
        SemanticExpression.NewObject created,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (created.Arguments.Length is < 2 or > 4)
        {
            return null;
        }

        var lost = -1;
        SemanticExpression? receiver = null;
        for (var index = 0; index < created.Arguments.Length; index++)
        {
            var argument = created.Arguments[index];
            if (LostLoadCount(argument, definitions) == 1)
            {
                if (lost >= 0)
                {
                    return null;
                }

                lost = index;
                continue;
            }

            if (!TryPeelLaneReceiver(argument, index, definitions, out var aggregate))
            {
                return null;
            }

            if (receiver is null)
            {
                receiver = aggregate;
            }
            else if (!SameSource(receiver, aggregate))
            {
                return null;
            }
        }

        if (lost < 0
            || receiver is null
            || LostLaneField(created.ObjectType, lost, parts, created.Evidence)
                is not { } component
            || ReplaceLostLoad(
                created.Arguments[lost],
                new SemanticExpression.Field(
                    component.Key,
                    receiver,
                    false,
                    component.Type,
                    created.Evidence),
                definitions) is not { } filled)
        {
            return null;
        }

        return created with { Arguments = created.Arguments.SetItem(lost, filled) };
    }

    private static InstanceFieldBinding? LostLaneField(
        TypeKey owner,
        int index,
        IValueTypePartLookup? parts,
        EvidenceSet evidence)
    {
        if (parts is not null)
        {
            return parts.FindInstanceFieldByLayoutIndex(owner, index);
        }

        var name = (owner.Name, index) switch
        {
            ("Vector2" or "Vector2Int", 0) => "x",
            ("Vector2" or "Vector2Int", 1) => "y",
            ("Vector3" or "Vector3Int", 0) => "x",
            ("Vector3" or "Vector3Int", 1) => "y",
            ("Vector3" or "Vector3Int", 2) => "z",
            ("Vector4" or "Quaternion", 0) => "x",
            ("Vector4" or "Quaternion", 1) => "y",
            ("Vector4" or "Quaternion", 2) => "z",
            ("Vector4" or "Quaternion", 3) => "w",
            ("Color" or "Color32", 0) => "r",
            ("Color" or "Color32", 1) => "g",
            ("Color" or "Color32", 2) => "b",
            ("Color" or "Color32", 3) => "a",
            _ => null
        };
        return name is null
            ? null
            : new InstanceFieldBinding(
                new FieldKey(owner, name),
                new TypeConstraint.Float(32, evidence));
    }

    private static bool TryPeelLaneReceiver(
        SemanticExpression expression,
        int index,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression aggregate)
    {
        if (TryLaneAggregate(expression, index, definitions, out aggregate))
        {
            return true;
        }

        var current = DeepLane(expression, definitions);
        return current is SemanticExpression.Binary binary
            && (TryLaneAggregate(binary.Left, index, definitions, out aggregate)
                || TryLaneAggregate(binary.Right, index, definitions, out aggregate));
    }

    private static SemanticExpression DeepLane(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            var next = LaneArgument(current, definitions);
            if (ReferenceEquals(next, current))
            {
                break;
            }

            current = next;
        }

        return current;
    }

    private static int LostLoadCount(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        HashSet<int>? visiting = null,
        int depth = 0)
    {
        if (depth > 64)
        {
            return 0;
        }

        visiting ??= [];
        if (expression is SemanticExpression.Local local && !visiting.Add(local.Id))
        {
            return 0;
        }

        var current = DeepLane(expression, definitions);
        if (IsLostUnknownLoad(current, definitions))
        {
            return 1;
        }

        return current switch
        {
            SemanticExpression.Binary binary =>
                LostLoadCount(binary.Left, definitions, visiting, depth + 1)
                + LostLoadCount(binary.Right, definitions, visiting, depth + 1),
            SemanticExpression.Unary unary =>
                LostLoadCount(unary.Operand, definitions, visiting, depth + 1),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Sum(argument =>
                    LostLoadCount(argument, definitions, visiting, depth + 1)),
            _ => 0
        };
    }

    private static bool IsLostUnknownLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            || !SemanticConstants.TryInt64(load.Arguments[1], out var offset)
            || offset is < 1 or > 4096)
        {
            return false;
        }

        var basis = DeepLane(load.Arguments[0], definitions);
        return FramePointerAddressFolding.IsZeroLikeBase(basis)
            || basis is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0u }
            || basis is SemanticExpression.Local local
                && definitions is not null
                && !definitions.ContainsKey(local.Id);
    }

    private static SemanticExpression? ReplaceLostLoad(
        SemanticExpression expression,
        SemanticExpression replacement,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var current = DeepLane(expression, definitions);
        if (IsLostUnknownLoad(current, definitions))
        {
            return replacement;
        }

        switch (current)
        {
            case SemanticExpression.Binary binary:
                var leftCount = LostLoadCount(binary.Left, definitions);
                var rightCount = LostLoadCount(binary.Right, definitions);
                if (leftCount == 1 && rightCount == 0)
                {
                    return binary with
                    {
                        Left = ReplaceLostLoad(binary.Left, replacement, definitions) ?? binary.Left
                    };
                }

                if (rightCount == 1 && leftCount == 0)
                {
                    return binary with
                    {
                        Right = ReplaceLostLoad(binary.Right, replacement, definitions) ?? binary.Right
                    };
                }

                return null;
            case SemanticExpression.Unary unary
                when LostLoadCount(unary.Operand, definitions) == 1:
                return unary with
                {
                    Operand = ReplaceLostLoad(unary.Operand, replacement, definitions)
                        ?? unary.Operand
                };
            default:
                return null;
        }
    }

    private static ImmutableArray<SemanticExpression> NarrowHomogeneousArguments(
        ImmutableArray<SemanticExpression> arguments)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var next = NarrowExactFloatConstant(builder[index]);
            changed |= !ReferenceEquals(next, builder[index]);
            builder[index] = next;
        }

        return changed ? builder.ToImmutable() : arguments;
    }

    /// <summary>
    /// AAPCS64 把 HFA 第一 lane 留在整颗结构体上，后面几路已经是
    /// <c>.g / .y</c> 这种实例字段。构造函数要的是第一字段，不是整颗。
    /// 字段查找对不上时，用同构聚合的 lane 名约定（<c>r/g/b/a</c>、<c>x/y/z/w</c>）
    /// 补第一分量——这是 ABI 字段名，不是某个游戏的 IR。
    /// </summary>
    public static ImmutableArray<SemanticExpression> PeelLeadingHomogeneousArgument(
        ImmutableArray<SemanticExpression> arguments,
        IInstanceFieldLookup? lookup = null,
        IValueTypePartLookup? parts = null)
    {
        if (arguments.Length < 2
            || arguments[0].Type is not TypeConstraint.ManagedValue { Type: { } owner }
            || !TrailingAreLanesOf(arguments, owner))
        {
            return arguments;
        }

        var first = BindLeadingLane(arguments, owner, lookup, parts);
        if (first is null)
        {
            return arguments;
        }

        var peeled = arguments.ToBuilder();
        peeled[0] = new SemanticExpression.Field(
            first.Key,
            arguments[0],
            false,
            first.Type,
            arguments[0].Evidence);
        return peeled.ToImmutable();
    }

    private static bool TrailingAreLanesOf(
        ImmutableArray<SemanticExpression> arguments,
        TypeKey owner)
    {
        for (var index = 1; index < arguments.Length; index++)
        {
            if (!IsLaneOf(arguments[index], owner, index))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsLaneOf(SemanticExpression argument, TypeKey owner, int index) =>
        argument switch
        {
            SemanticExpression.Field { IsStatic: false, Key.DeclaringType: { } declaring }
                when TypeKey.SameDefinition(declaring, owner) =>
                true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: 2
            } part
                when SemanticConstants.TryInt64(part.Arguments[1], out var lane)
                    && lane == index
                    && TypeKeyOf(part.Arguments[0].Type) is { } aggregate
                    && TypeKey.SameDefinition(aggregate, owner) =>
                true,
            _ => false
        };

    private static InstanceFieldBinding? BindLeadingLane(
        ImmutableArray<SemanticExpression> arguments,
        TypeKey owner,
        IInstanceFieldLookup? lookup,
        IValueTypePartLookup? parts)
    {
        // 闭合实例上直接按实例取（ValueTuple<int, int> 的 Item1 是 int）：下面按兄弟字段的声明类型找到的是定义上的字段，类型还是形参 T。
        if (owner.IsConstructed
            && (parts?.FindInstanceFieldByLayoutIndex(owner, 0, owner) ?? lookup?.FindInstanceField(owner, 0, owner)) is { } closed)
        {
            return closed;
        }

        parts ??= lookup as IValueTypePartLookup;
        // ARM64 HFA 裸值寄存器（arguments[0]）总是占据结构体偏移 0（第 0 号布局字段，如 Vector3.x / Color.r），
        // 绝不可直接从 arguments[1] 倒退一位猜测（否则 new Vector2(pos.x, pos.z) 会被错写成 new Vector2(pos.y, pos.z)）。
        var fromOwner = parts?.FindInstanceFieldByLayoutIndex(owner, 0, owner)
            ?? lookup?.FindInstanceField(owner, 0, owner);
        if (fromOwner is not null)
        {
            return fromOwner;
        }

        if (arguments[1] is SemanticExpression.Field { Key: var key })
        {
            var fromDeclared = parts?.FindInstanceFieldByLayoutIndex(
                key.DeclaringType,
                0,
                key.DeclaringType)
                ?? lookup?.FindInstanceField(key.DeclaringType, 0, key.DeclaringType);
            if (fromDeclared is not null)
            {
                return fromDeclared;
            }

            if (LeadingHomogeneousLaneName([key.Name]) is not null)
            {
                var adjacent = lookup?.FindAdjacentInstanceField(
                    key.DeclaringType,
                    key.Name,
                    -1,
                    key.DeclaringType);
                if (adjacent is not null)
                {
                    return adjacent;
                }
            }
        }

        return HomogeneousLaneFallback(arguments, owner);
    }

    /// <summary>
    /// 后续分量已经是 <c>g,b,a</c> / <c>y,z,w</c> 时，缺的那一格就是 <c>r</c> / <c>x</c>。
    /// </summary>
    private static InstanceFieldBinding? HomogeneousLaneFallback(
        ImmutableArray<SemanticExpression> arguments,
        TypeKey owner)
    {
        var names = new string[arguments.Length - 1];
        for (var index = 1; index < arguments.Length; index++)
        {
            if (arguments[index] is not SemanticExpression.Field { Key.Name: { } name })
            {
                return null;
            }

            names[index - 1] = name;
        }

        var leading = LeadingHomogeneousLaneName(names);
        if (leading is null)
        {
            return null;
        }

        var declaring = arguments[1] is SemanticExpression.Field { Key.DeclaringType: { } fieldOwner }
            ? fieldOwner
            : owner;
        return new InstanceFieldBinding(
            new FieldKey(declaring, leading),
            arguments[1].Type);
    }

    internal static string? LeadingHomogeneousLaneName(IReadOnlyList<string> subsequent) =>
        MatchesLaneSuffix(["r", "g", "b", "a"], subsequent)
        ?? MatchesLaneSuffix(["x", "y", "z", "w"], subsequent);

    private static string? MatchesLaneSuffix(
        string[] lanes,
        IReadOnlyList<string> subsequent)
    {
        if (subsequent.Count == 0 || subsequent.Count >= lanes.Length)
        {
            return null;
        }

        for (var index = 0; index < subsequent.Count; index++)
        {
            if (!string.Equals(subsequent[index], lanes[index + 1], StringComparison.Ordinal))
            {
                return null;
            }
        }

        return lanes[0];
    }

    private static SemanticExpression RewriteField(
        SemanticExpression.Field field,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        ConstructedState state,
        int rewriteDepth)
    {
        if (field.Receiver is null)
        {
            return field;
        }

        var receiver = Rewrite(field.Receiver, abi, locals, state, parts: parts, definitions: definitions, rewriteDepth: rewriteDepth);
        if (TryLaneOfConstructed(receiver, field, parts) is { } lane)
        {
            return Rewrite(lane, abi, locals, state, field.Type, parts, definitions, rewriteDepth);
        }

        if (TryLaneOfScalar(receiver, field, locals) is { } scalar)
        {
            return scalar;
        }

        if (TryRealignComponentBinary(receiver, field) is { } realigned)
        {
            return Rewrite(realigned, abi, locals, state, field.Type, parts, definitions, rewriteDepth);
        }

        if (TryLaneOfPermute(receiver, field, locals, definitions, state) is { } permuted)
        {
            return Rewrite(permuted, abi, locals, state, field.Type, parts, definitions, rewriteDepth);
        }

        var next = ReferenceEquals(receiver, field.Receiver)
            ? field
            : ReprojectFieldReceiver(field, receiver, parts);
        return next;
    }

    /// <summary>
    /// 替换值类型字段读的接收者（寄存器混用拆分或 HFA 重定型把 <c>v:Vector2</c> 换成 <c>t:Color</c>）时，
    /// 若原字段所属类型与新接收者不同，按同字节偏移重新投影到新接收者的字段（例如 <c>Vector2.y</c>@4 → <c>Color.g</c>@4），
    /// 避免产出非法的跨类型成员访问（<c>Color.y</c>）。
    /// </summary>
    private static SemanticExpression.Field ReprojectFieldReceiver(
        SemanticExpression.Field field,
        SemanticExpression receiver,
        IValueTypePartLookup? parts)
    {
        if (field.IsStatic
            || parts is null
            || receiver.Type is not TypeConstraint.ManagedValue { Type: var actualOwner }
            || TypeKey.SameDefinition(actualOwner, field.Key.DeclaringType))
        {
            return field with { Receiver = receiver };
        }

        if (parts is IInstanceFieldLookup instanceLookup
            && instanceLookup.ValueTypeInstanceFields(field.Key.DeclaringType) is { IsDefaultOrEmpty: false } oldFields
            && instanceLookup.ValueTypeInstanceFields(actualOwner) is { IsDefaultOrEmpty: false } newFields)
        {
            foreach (var oldField in oldFields)
            {
                if (!FieldKey.SameDefinition(oldField.Key, field.Key))
                {
                    continue;
                }

                foreach (var newField in newFields)
                {
                    if (newField.Offset == oldField.Offset && SameFieldScalarShape(newField.Type, field.Type))
                    {
                        return field with
                        {
                            Key = newField.Key,
                            Receiver = receiver,
                            Type = newField.Type
                        };
                    }
                }

                break;
            }
        }
        else
        {
            for (var index = 0; index < 8; index++)
            {
                var oldField = parts.FindInstanceFieldByLayoutIndex(field.Key.DeclaringType, index);
                if (oldField is null)
                {
                    break;
                }

                if (FieldKey.SameDefinition(oldField.Key, field.Key))
                {
                    if (parts.FindInstanceFieldByLayoutIndex(actualOwner, index) is { } newField
                        && SameFieldScalarShape(newField.Type, field.Type))
                    {
                        return field with
                        {
                            Key = newField.Key,
                            Receiver = receiver,
                            Type = newField.Type
                        };
                    }

                    break;
                }
            }
        }

        return field with { Receiver = receiver };
    }

    private static bool SameFieldScalarShape(TypeConstraint left, TypeConstraint right) =>
        TypeConstraintShape.Same(left, right)
        || (left is TypeConstraint.Float { Width: var lw } && right is TypeConstraint.Float { Width: var rw } && lw == rw)
        || (left is TypeConstraint.Integer { Width: var li } && right is TypeConstraint.Integer { Width: var ri } && li == ri);

    /// <summary>
    /// 值类型在 GPR/SIMD 里的 64/128 位视图上，<c>&gt;&gt;u 32</c> 取出字节位移 4
    /// 上的那一格 32 位：<c>Vector3</c> 是 <c>.y</c>，<c>Nullable&lt;Vector3&gt;</c>
    /// 是 <c>Value.x</c>（hasValue 在 0、Value 从 4 起）。这是布局位图，不是脚本。
    /// </summary>
    private static SemanticExpression? TryHomogeneousWordShift(
        SemanticExpression.Binary binary,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts)
    {
        if (binary.Operator is not (">>u" or ">>" or "lsr" or "ushr" or "logical_shift_right")
            || !SemanticConstants.TryInt64(binary.Right, out var bits)
            || bits is not (32 or 64 or 96)
            || TypeOf(binary.Left, locals) is not TypeConstraint.ManagedValue { Type: { } owner } managed)
        {
            return null;
        }

        var byteOffset = (int)(bits / 8);
        var host = binary.Left;
        if (parts is IInstanceFieldLookup lookup
            && lookup.FindInstanceField(owner, byteOffset) is { } exact
            && IsWordLaneType(exact.Type))
        {
            return new SemanticExpression.Field(
                exact.Key,
                host,
                false,
                exact.Type,
                binary.Evidence);
        }

        if (parts is IInstanceFieldLookup enclosingLookup
            && enclosingLookup.FindInstanceField(owner, byteOffset) is
            {
                Type: TypeConstraint.ManagedValue { Type: { } nested }
            } enclosing
            && parts.FindInstanceFieldByLayoutIndex(nested, 0) is { } first
            && IsWordLaneType(first.Type))
        {
            var outer = new SemanticExpression.Field(
                enclosing.Key,
                host,
                false,
                enclosing.Type,
                binary.Evidence);
            // 移出来的是一格 32 位。首字段更窄、嵌套值本身正好 4 字节（Range { short lower, higher }）时这 4 个字节整颗就是它：
            // 以前一律取首字段，AreaIndexes 的 `>>u 32` 成了 `y.lower`，丢了 `y.higher`。
            if (LaneBytes(first.Type) != 4 && enclosingLookup.UnboxedInstanceSize(nested) == 4)
            {
                return outer;
            }

            return new SemanticExpression.Field(
                first.Key,
                outer,
                false,
                first.Type,
                binary.Evidence);
        }

        if (HomogeneousCount(managed, abi) > 1
            && parts?.FindInstanceFieldByLayoutIndex(owner, byteOffset / 4) is { } lane
            && IsWordLaneType(lane.Type))
        {
            return new SemanticExpression.Field(
                lane.Key,
                host,
                false,
                lane.Type,
                binary.Evidence);
        }

        if (IsNullableKey(owner)
            && owner.Arguments.Length == 1
            && byteOffset >= 4)
        {
            var inner = owner.Arguments[0];
            var innerType = new TypeConstraint.ManagedValue(inner, binary.Evidence);
            if (HomogeneousCount(innerType, abi) > 1
                && parts?.FindInstanceFieldByLayoutIndex(inner, (byteOffset - 4) / 4) is { } innerLane
                && IsWordLaneType(innerLane.Type))
            {
                var value = new SemanticExpression.Field(
                    new FieldKey(owner, "Value"),
                    host,
                    false,
                    innerType,
                    binary.Evidence);
                return new SemanticExpression.Field(
                    innerLane.Key,
                    value,
                    false,
                    innerLane.Type,
                    binary.Evidence);
            }
        }

        return null;
    }

    private static bool IsWordLaneType(TypeConstraint type) =>
        type is TypeConstraint.Float { Width: <= 32 }
            or TypeConstraint.Integer { Width: <= 32 };

    /// <summary>
    /// 浮点加减 0 是空操作。<c>v.x - Vector3.zero.y</c> 先被收成 <c>v.x - 0f</c>。
    /// </summary>
    private static SemanticExpression? TryFloatZeroIdentity(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        var leftT = TypeOf(binary.Left, locals);
        var rightT = TypeOf(binary.Right, locals);
        if (binary.Operator is not ("+" or "+f" or "-" or "-f")
            || (leftT is TypeConstraint.ManagedValue && rightT is TypeConstraint.Float)
            || (rightT is TypeConstraint.ManagedValue && leftT is TypeConstraint.Float)
            || (!IsFloatConstraint(TypeOf(binary, locals))
                && !IsFloatConstraint(leftT)
                && !IsFloatConstraint(rightT)))
        {
            return null;
        }

        if (IsFloatZero(binary.Right))
        {
            return binary.Left;
        }

        if (binary.Operator is "+" or "+f" && IsFloatZero(binary.Left))
        {
            return binary.Right;
        }

        return null;
    }

    private static bool IsFloatZero(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0f or 0d } => true,
            SemanticExpression.Constant { Value: float number } => number == 0f,
            SemanticExpression.Constant { Value: double number } => number == 0d,
            _ => false
        };

    /// <summary>
    /// 分量减法已经是 float，NEON 却仍写成 <c>(a.x - b.x).x</c>。首 lane
    /// 对标量就是它自己。
    ///
    /// <c>dup</c> 把一颗 float32 立即数铺进 q 寄存器后，每个 lane 读回来都是
    /// 那颗数。32 位位型装不下一颗 Vector3，所以 .y/.z 不是另一个字段。
    /// </summary>
    private static SemanticExpression? TryLaneOfScalar(
        SemanticExpression receiver,
        SemanticExpression.Field field,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (field.Key.Name is not ("x" or "y" or "z" or "w" or "r" or "g" or "b" or "a"))
        {
            return null;
        }

        if (TryFloatImmediateSplat(receiver) is { } splat)
        {
            return splat;
        }

        if (field.Key.Name is not ("x" or "r"))
        {
            return null;
        }

        if (TypeOf(receiver, locals) is TypeConstraint.Float)
        {
            return receiver;
        }

        return receiver is SemanticExpression.Binary binary
            && IsScalarFloat32(binary.Left, locals)
            && IsScalarFloat32(binary.Right, locals)
                ? receiver
                : null;
    }

    /// <summary>
    /// 逐 lane 拼出来的 HFA 局部上的一条 lane（<c>m.x</c>，<c>m = new Vector4(fcmgt(a.x, b.x), …)</c>）：那条 lane 的构造实参。
    /// 掩码寄存器拆 lane 之后，按 lane 的选择要看穿这一层才认得出比较（<see cref="Arm64IeeeFloatFolding"/>）。
    /// </summary>
    internal static SemanticExpression? ConstructedLane(
        SemanticExpression.Field field,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        TryProjectConstructorLane(field, definitions);

    /// <summary>
    /// <c>new Quaternion(x, y, z, w).z</c> 就是构造实参 z。分量序是这些 HFA 的 ABI，
    /// 和 Unity 版本无关。局部上的构造如果实参里还有调用，就不展开，避免算两遍。
    /// </summary>
    private static SemanticExpression? TryProjectConstructorLane(
        SemanticExpression.Field field,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TryHomogeneousLaneIndex(field.Key.Name, out var index)
            || field.Receiver is not { } receiver)
        {
            return null;
        }

        var host = SemanticDefinitions.Deref(receiver, definitions);
        if (host is not SemanticExpression.NewObject created
            || created.Arguments.Length != HomogeneousConstructorCount(created.ObjectType.Name)
            || index >= created.Arguments.Length)
        {
            return null;
        }

        var lane = created.Arguments[index];
        if (receiver is SemanticExpression.Local
            && SemanticExpressionWalk.All(lane).Any(expression => expression is SemanticExpression.Call))
        {
            return null;
        }

        return lane;
    }

    /// <summary>
    /// NEON <c>fmul</c>/<c>fadd</c> 是按 lane 做的。<c>(q * p.y).x</c> 是
    /// <c>q.x * p.y</c>，<c>(q * p).x</c> 是 <c>q.x * p.x</c>。不是 Hamilton 的 <c>op_Multiply</c>。
    /// </summary>
    private static SemanticExpression RewriteProjected(
        SemanticExpression projected,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        IValueTypePartLookup? parts,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        LeftoverState state,
        int projectDepth) =>
        SemanticExpressionRewrite.Expression(
            projected,
            expression => FoldLeftoverExpression(expression, abi, locals, parts, definitions, state, projectDepth));

    private static SemanticExpression? TryProjectVectorBinaryLane(
        SemanticExpression.Field field,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (!TryHomogeneousLaneIndex(field.Key.Name, out var index)
            || field.Receiver is not { } receiver)
        {
            return null;
        }

        var host = SemanticDefinitions.Deref(receiver, definitions);
        if (host is not SemanticExpression.Binary
            {
                Operator: "+f" or "-f" or "*f" or "/f"
            } binary
            || (IsScalarFloat32(binary.Left, locals) && IsScalarFloat32(binary.Right, locals)))
        {
            return null;
        }

        var left = VectorLane(binary.Left, index, field.Evidence, locals);
        var right = VectorLane(binary.Right, index, field.Evidence, locals);
        if (left is null || right is null)
        {
            return null;
        }

        return new SemanticExpression.Binary(
            binary.Operator,
            left,
            right,
            new TypeConstraint.Float(32, field.Evidence),
            field.Evidence);
    }

    private static SemanticExpression? VectorLane(
        SemanticExpression expression,
        int index,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        if (IsScalarFloat32(expression, locals))
        {
            return expression;
        }

        if (TypeOf(expression, locals) is TypeConstraint.ManagedValue { Type: { } key }
            && LaneName(key.Name, index) is { } name)
        {
            return new SemanticExpression.Field(
                new FieldKey(key, name),
                expression,
                false,
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        if (TypeOf(expression, locals) is TypeConstraint.Float { Width: >= 128 })
        {
            return new SemanticExpression.RuntimeIntrinsic(
                "load.compound_part",
                [
                    expression,
                    new SemanticExpression.Constant(
                        (long)index,
                        new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                        evidence)
                ],
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        return null;
    }

    private static string? LaneName(string typeName, int index) => (typeName, index) switch
    {
        ("Color", 0) => "r",
        ("Color", 1) => "g",
        ("Color", 2) => "b",
        ("Color", 3) => "a",
        ("Vector2", 0) or ("Vector3", 0) or ("Vector4", 0) or ("Quaternion", 0) => "x",
        ("Vector2", 1) or ("Vector3", 1) or ("Vector4", 1) or ("Quaternion", 1) => "y",
        ("Vector3", 2) or ("Vector4", 2) or ("Quaternion", 2) => "z",
        ("Vector4", 3) or ("Quaternion", 3) => "w",
        _ => null
    };

    private static int HomogeneousConstructorCount(string name) => name switch
    {
        "Vector2" => 2,
        "Vector3" => 3,
        "Vector4" or "Quaternion" or "Color" => 4,
        _ => 0
    };

    /// <summary>
    /// 只认能无损看成源码字面量的 32 位位型。<c>5</c> 这种小整数、以及
    /// 64 位里并排的两颗 float，都不是 <c>dup</c>。
    /// </summary>
    private static SemanticExpression? TryFloatImmediateSplat(SemanticExpression receiver)
    {
        if (receiver is SemanticExpression.Constant { Value: float } already)
        {
            return already;
        }

        if (receiver is SemanticExpression.Constant { Value: double value } asDouble
            && CanNarrowToFloat(value))
        {
            return Float32(asDouble, (float)value);
        }

        if (receiver is not SemanticExpression.Constant constant
            || !SemanticConstants.TryInt64(constant.Value, out var bits)
            || bits is < int.MinValue or > uint.MaxValue
            || ConstantPoolFolding.TryNiceFloat(unchecked((uint)bits)) is not { } decoded)
        {
            return null;
        }

        return Float32(constant, decoded);
    }

    /// <summary>
    /// 向量加减是按 lane 做的。<c>(a.x + b.x).z</c> 是 lowering 把 x 的和
    /// 又套了一层字段；对应分量是 <c>a.z + b.z</c>，不是把 x 的和再取 .z。
    /// </summary>
    private static SemanticExpression? TryRealignComponentBinary(
        SemanticExpression receiver,
        SemanticExpression.Field field)
    {
        if (receiver is not SemanticExpression.Binary binary
            || binary.Operator is not ("+" or "+f" or "-" or "-f" or "*" or "*f" or "/" or "/f")
            || !TryComponentField(binary.Left, out var left)
            || !TryComponentField(binary.Right, out var right)
            || !SameLaneFamily(left.Key.Name, field.Key.Name)
            || !SameLaneFamily(right.Key.Name, field.Key.Name)
            || left.Key.Name != right.Key.Name
            || !TypeKey.SameDefinition(left.Key.DeclaringType, field.Key.DeclaringType)
            || !TypeKey.SameDefinition(right.Key.DeclaringType, field.Key.DeclaringType))
        {
            return null;
        }

        if (left.Key.Name == field.Key.Name)
        {
            return binary;
        }

        return binary with
        {
            Left = RetargetLane(left, field),
            Right = RetargetLane(right, field),
            Type = field.Type
        };
    }

    private static SemanticExpression.Field RetargetLane(
        SemanticExpression.Field source,
        SemanticExpression.Field requested) =>
        source with
        {
            Key = new FieldKey(source.Key.DeclaringType, requested.Key.Name, requested.Key.Token),
            Type = requested.Type
        };

    private static bool TryComponentField(
        SemanticExpression expression,
        out SemanticExpression.Field field)
    {
        if (expression is SemanticExpression.Field candidate
            && candidate.Key.Name is "x" or "y" or "z" or "w" or "r" or "g" or "b" or "a")
        {
            field = candidate;
            return true;
        }

        field = null!;
        return false;
    }

    private static bool SameLaneFamily(string left, string right)
    {
        var xyzw = left is "x" or "y" or "z" or "w" && right is "x" or "y" or "z" or "w";
        var rgba = left is "r" or "g" or "b" or "a" && right is "r" or "g" or "b" or "a";
        return xyzw || rgba;
    }

    /// <summary>
    /// <c>(a + b) * k</c> 是逐 lane 的。三路里两路已经乘上同一个 k，
    /// 剩下一路还是裸的加法，就是那一路的乘法被字段投影吃掉了。
    /// </summary>
    private static SemanticExpression? TryShareMissingLaneFactor(SemanticExpression.NewObject created)
    {
        if (created.Arguments.Length is < 3 or > 4)
        {
            return null;
        }

        SemanticExpression? factor = null;
        string? mul = null;
        string? innerOp = null;
        SemanticExpression? leftReceiver = null;
        SemanticExpression? rightReceiver = null;
        var factored = 0;
        var bare = -1;
        foreach (var (index, argument) in created.Arguments.Index())
        {
            if (TryFactoredLane(argument, out var inner, out var laneFactor, out var laneMul))
            {
                if (!TryComponentAdd(inner, out var add, out var left, out var right))
                {
                    return null;
                }

                if (factor is null)
                {
                    factor = laneFactor;
                    mul = laneMul;
                    innerOp = add;
                    leftReceiver = left.Receiver;
                    rightReceiver = right.Receiver;
                }
                else if (mul != laneMul
                    || innerOp != add
                    || !SameFactor(factor, laneFactor)
                    || !SameReceiver(leftReceiver, left.Receiver)
                    || !SameReceiver(rightReceiver, right.Receiver))
                {
                    return null;
                }

                factored++;
                continue;
            }

            if (TryComponentAdd(argument, out var bareOp, out var bareLeft, out var bareRight))
            {
                if (bare >= 0)
                {
                    return null;
                }

                if (innerOp is null)
                {
                    innerOp = bareOp;
                    leftReceiver = bareLeft.Receiver;
                    rightReceiver = bareRight.Receiver;
                }
                else if (innerOp != bareOp
                    || !SameReceiver(leftReceiver, bareLeft.Receiver)
                    || !SameReceiver(rightReceiver, bareRight.Receiver))
                {
                    return null;
                }

                bare = index;
                continue;
            }

            return null;
        }

        if (factored < 2 || bare < 0 || factor is null || mul is null)
        {
            return null;
        }

        var bareBinary = (SemanticExpression.Binary)created.Arguments[bare];
        var scaled = new SemanticExpression.Binary(
            mul,
            bareBinary,
            factor,
            bareBinary.Type,
            bareBinary.Evidence);
        return created with { Arguments = created.Arguments.SetItem(bare, scaled) };
    }

    private static bool TryFactoredLane(
        SemanticExpression argument,
        out SemanticExpression inner,
        out SemanticExpression factor,
        out string mul)
    {
        inner = null!;
        factor = null!;
        mul = "";
        if (argument is not SemanticExpression.Binary binary
            || binary.Operator is not ("*" or "*f" or "/" or "/f"))
        {
            return false;
        }

        if (binary.Right is SemanticExpression.Constant && binary.Left is SemanticExpression.Binary)
        {
            inner = binary.Left;
            factor = binary.Right;
            mul = binary.Operator;
            return true;
        }

        if (binary.Operator is "*" or "*f"
            && binary.Left is SemanticExpression.Constant
            && binary.Right is SemanticExpression.Binary)
        {
            inner = binary.Right;
            factor = binary.Left;
            mul = binary.Operator;
            return true;
        }

        return false;
    }

    private static bool TryComponentAdd(
        SemanticExpression expression,
        out string op,
        out SemanticExpression.Field left,
        out SemanticExpression.Field right)
    {
        op = "";
        left = null!;
        right = null!;
        if (expression is not SemanticExpression.Binary binary
            || binary.Operator is not ("+" or "+f" or "-" or "-f")
            || !TryComponentField(binary.Left, out left)
            || !TryComponentField(binary.Right, out right)
            || left.Key.Name != right.Key.Name
            || !SameLaneFamily(left.Key.Name, right.Key.Name))
        {
            return false;
        }

        op = binary.Operator;
        return true;
    }

    private static bool SameFactor(SemanticExpression left, SemanticExpression right)
    {
        if (left is SemanticExpression.Constant leftConstant
            && right is SemanticExpression.Constant rightConstant)
        {
            return Equals(leftConstant.Value, rightConstant.Value);
        }

        return SameReceiver(left, right);
    }

    private static bool SameReceiver(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key.Name == b.Key.Name
                && TypeKey.SameDefinition(a.Key.DeclaringType, b.Key.DeclaringType)
                && SameReceiver(a.Receiver, b.Receiver),
            _ => false
        };

    /// <summary>
    /// <c>new Vector3(a, b, c).x</c> 就是 <c>a</c>。NEON 残余常先拼一颗 HFA 再取首 lane。
    /// </summary>
    private static SemanticExpression? TryLaneOfConstructed(
        SemanticExpression receiver,
        SemanticExpression.Field field,
        IValueTypePartLookup? parts)
    {
        if (receiver is not SemanticExpression.NewObject created
            || created.Arguments.IsDefaultOrEmpty
            || !TypeKey.SameDefinition(created.ObjectType, field.Key.DeclaringType)
            || LaneIndex(field, parts) is not { } index
            || index < 0
            || index >= created.Arguments.Length)
        {
            return null;
        }

        return created.Arguments[index];
    }

    // ------------------------------------------------------------------ 一元 HFA 与整颗值标量首分量投影（吸收原 SingleLaneHfaFolding 与 ScalarViewOfWholeValueFolding）

    public static (SemanticMethod Method, int Folded) FoldSingleLaneHfa(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return (method, 0);
        }

        var context = method.Method.DeclaringType;
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = SemanticExpressionRewrite.Statement(
                    statements[index],
                    expression => WrapSingleLaneArguments(expression, lookup, context, ref folded));
                statement = statement switch
                {
                    SemanticStatement.Return { Value: { } value } returned
                        when WrapSingleLane(method.ReturnType, value, lookup, context) is { } wrapped =>
                        CountSingleLane(returned with { Value = wrapped }, ref folded),
                    SemanticStatement.Assign { Target: var target, Value: var value } assign
                        when WrapSingleLane(target.Type, value, lookup, context) is { } wrapped =>
                        CountSingleLane(assign with { Value = wrapped }, ref folded),
                    _ => statement
                };
                if (!ReferenceEquals(statement, statements[index]))
                {
                    statements[index] = statement;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? (method, 0)
            : (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static SemanticStatement CountSingleLane(SemanticStatement statement, ref int folded)
    {
        folded++;
        return statement;
    }

    private static SemanticExpression WrapSingleLaneArguments(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context,
        ref int folded)
    {
        if (expression is SemanticExpression.Binary { Left: var left, Right: var right } binary
            && (binary.Type is TypeConstraint.Float || left.Type is TypeConstraint.Float || right.Type is TypeConstraint.Float))
        {
            var projectedLeft = ProjectSingleLane(left, lookup, context);
            var projectedRight = ProjectSingleLane(right, lookup, context);
            if (projectedLeft is not null || projectedRight is not null)
            {
                folded++;
                return binary with { Left = projectedLeft ?? left, Right = projectedRight ?? right };
            }
        }

        var (arguments, parameterTypes) = expression switch
        {
            SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
            SemanticExpression.NewObject created => (created.Arguments, created.ParameterTypes),
            _ => (ImmutableArray<SemanticExpression>.Empty, default)
        };
        if (parameterTypes.IsDefaultOrEmpty || arguments.Length != parameterTypes.Length)
        {
            return expression;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var position = 0; position < arguments.Length; position++)
        {
            if (WrapSingleLane(parameterTypes[position], arguments[position], lookup, context) is not { } wrapped)
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[position] = wrapped;
            folded++;
        }

        if (builder is null)
        {
            return expression;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with { Arguments = builder.MoveToImmutable() },
            SemanticExpression.NewObject created => created with { Arguments = builder.MoveToImmutable() },
            _ => expression
        };
    }

    private static SemanticExpression? ProjectSingleLane(SemanticExpression value, IInstanceFieldLookup lookup, TypeKey context) =>
        value.Type is TypeConstraint.ManagedValue { Type: var type }
        && SingleLaneFieldOf(type, lookup, context) is { } field
            ? new SemanticExpression.Field(field.Key, value, false, field.Type, value.Evidence)
            : null;

    private static ValueTypeField? SingleLaneFieldOf(TypeKey type, IInstanceFieldLookup lookup, TypeKey context) =>
        !IndirectResultAbi.IsPrimitive(new TypeConstraint.ManagedValue(type, EvidenceSet.Empty))
        && lookup.IsValueType(type, context) == true
        && lookup.ValueTypeInstanceFields(type, context) is [{ Type: TypeConstraint.Float { Width: var width } } field]
        && lookup.UnboxedInstanceSize(type, context) == width / 8
            ? field
            : null;

    private static SemanticExpression? WrapSingleLane(
        TypeConstraint? expected,
        SemanticExpression value,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var cast] })
        {
            value = cast;
        }

        if (value is SemanticExpression.Call { Method: { } callee }
            && lookup is IMethodReturnTypeLookup returns
            && returns.MethodReturnType(callee) is TypeConstraint.Float declared
            && !TypeConstraintShape.Same(declared, value.Type))
        {
            value = value with { Type = declared };
        }

        if (expected is not TypeConstraint.ManagedValue { Type: var type }
            || value.Type is not TypeConstraint.Float { Width: var width }
            || SingleLaneFieldOf(type, lookup, context) is not { Type: TypeConstraint.Float { Width: var fieldWidth } } field
            || fieldWidth != width)
        {
            return null;
        }

        return new SemanticExpression.NewObject(type, [value], expected, value.Evidence, [field.Type])
        {
            Members = [field.Key]
        };
    }

    public static SemanticMethod FoldScalarViewOfWholeValues(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        return SemanticExpressionMap.Map(method, expression => expression switch
        {
            SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f", Type: TypeConstraint.Float } scalar => OnScalarViewFloat(scalar, lookup, context),
            SemanticExpression.RuntimeIntrinsic { Name: var rounding, Arguments: [var arg] } rounded
                when IsScalarFloatRoundingOrConvert(rounding)
                     && RewriteScalarViewFloatOperand(arg, definitions, lookup, context) is { } scalarOperand =>
                rounded with { Arguments = [scalarOperand] },
            SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" or "compare.f" } compared => OnScalarViewCompare(compared, lookup, context),
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } lanes } field => OnScalarViewLane(field, lanes),
            SemanticExpression.Call { Method.DeclaringType: { Namespace: "System" } primitive, Receiver: { Type: TypeConstraint.ManagedValue { Type: var owner } } whole } onValue
                when primitive.Name is "Single" or "Double"
                     && !TypeKey.SameDefinition(owner, primitive)
                     && FirstFloatLeaf(whole, lookup, context) is var leaf
                     && !ReferenceEquals(leaf, whole) =>
                onValue with { Receiver = leaf },
            SemanticExpression.Binary { Operator: "&", Left: { } flag, Right: SemanticExpression.Constant mask }
                when IsScalarViewBoolean(flag.Type) && SemanticConstants.TryInt64(mask, out var bits) && (bits & 1) != 0 && bits != 1 => flag,
            _ => expression
        });
    }

    private static bool IsScalarFloatRoundingOrConvert(string name) =>
        name.StartsWith("arm64.frint", StringComparison.Ordinal)
        || name is "arm64.fcvtms" or "arm64.fcvtps" or "arm64.fcvtns" or "arm64.fcvtzs" or "arm64.fcvtas"
            or "arm64.fcvtmu" or "arm64.fcvtpu" or "arm64.fcvtnu" or "arm64.fcvtzu" or "arm64.fcvtau";

    private static SemanticExpression? RewriteScalarViewFloatOperand(
        SemanticExpression arg,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var resolved = arg is SemanticExpression.Local { Id: var id } && definitions.TryGetValue(id, out var def)
            ? def
            : arg;
        if (resolved is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f", Type: TypeConstraint.ManagedValue } operand
            && OnScalarViewFloat(operand, lookup, context) is SemanticExpression.Binary { Left: var left, Right: var right } lane
            && !ReferenceEquals(lane, operand)
            && (left.Type is TypeConstraint.Float || right.Type is TypeConstraint.Float))
        {
            var resultType = left.Type is TypeConstraint.Float ? left.Type : right.Type;
            return lane with { Type = resultType };
        }

        if (arg.Type is TypeConstraint.ManagedValue
            && FirstFloatLeaf(arg, lookup, context) is var leaf
            && !ReferenceEquals(leaf, arg))
        {
            return leaf;
        }

        return null;
    }

    private static SemanticExpression OnScalarViewFloat(SemanticExpression.Binary scalar, IInstanceFieldLookup lookup, TypeKey context)
    {
        var left = FirstFloatLeaf(scalar.Left, lookup, context);
        var right = FirstFloatLeaf(scalar.Right, lookup, context);
        return ReferenceEquals(left, scalar.Left) && ReferenceEquals(right, scalar.Right) ? scalar : scalar with { Left = left, Right = right };
    }

    private static SemanticExpression OnScalarViewCompare(SemanticExpression.Binary compared, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (compared.Left.Type is TypeConstraint.Float
            || compared.Right.Type is TypeConstraint.Float
            || compared.Operator is not ("==" or "!=") && compared.Left.Type is TypeConstraint.ManagedValue && TypeConstraintShape.Same(compared.Left.Type, compared.Right.Type))
        {
            var left = FirstFloatLeaf(compared.Left, lookup, context);
            var right = FirstFloatLeaf(compared.Right, lookup, context);
            return ReferenceEquals(left, compared.Left) && ReferenceEquals(right, compared.Right) ? compared : compared with { Left = left, Right = right };
        }

        if (compared.Left is not SemanticExpression.Constant && FirstScalarLeafOf(compared.Right, compared.Left.Type, lookup, context) is { } rightLeaf)
        {
            return compared with { Right = rightLeaf };
        }

        return compared.Right is not SemanticExpression.Constant && FirstScalarLeafOf(compared.Left, compared.Right.Type, lookup, context) is { } leftLeaf
            ? compared with { Left = leftLeaf }
            : compared;
    }

    private static SemanticExpression? FirstScalarLeafOf(SemanticExpression value, TypeConstraint other, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (value is SemanticExpression.Constant
            || value.Type is not TypeConstraint.ManagedValue { Type: var owner } whole
            || IndirectResultAbi.IsPrimitive(whole)
            || lookup.IsValueType(owner) != true
            || other is not (TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedValue)
            || TypeConstraintShape.Same(whole, other))
        {
            return null;
        }

        var current = value;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: var type }
                || lookup.ValueTypeInstanceFields(type, context) is not { Length: > 0 } fields)
            {
                break;
            }

            if (other is TypeConstraint.Integer { Width: var otherWidth }
                && fields.Length > 1
                && lookup.UnboxedInstanceSize(type, context) is { } structBytes
                && structBytes > 0
                && otherWidth >= structBytes * 8)
            {
                return null;
            }

            var first = fields.OrderBy(item => item.Offset).First();
            current = new SemanticExpression.Field(first.Key, current, false, first.Type, value.Evidence);
            if (TypeConstraintShape.Same(current.Type, other))
            {
                return current;
            }
        }

        return current.Type is TypeConstraint.Integer or TypeConstraint.Enum && other is TypeConstraint.Integer or TypeConstraint.Enum ? current : null;
    }

    private static SemanticExpression OnScalarViewLane(SemanticExpression.Field field, SemanticExpression.Binary lanes)
    {
        var left = lanes.Left.Type is TypeConstraint.ManagedValue { Type: var lt } && TypeKey.SameDefinition(lt, field.Key.DeclaringType)
            ? field with { Receiver = lanes.Left }
            : lanes.Left;
        var right = lanes.Right.Type is TypeConstraint.ManagedValue { Type: var rt } && TypeKey.SameDefinition(rt, field.Key.DeclaringType)
            ? field with { Receiver = lanes.Right }
            : lanes.Right;
        return lanes with { Left = left, Right = right, Type = field.Type };
    }

    private static SemanticExpression FirstFloatLeaf(SemanticExpression value, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (value is SemanticExpression.Constant
            || value.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || IndirectResultAbi.IsPrimitive((TypeConstraint.ManagedValue)value.Type)
            || lookup.IsValueType(owner) != true)
        {
            return value;
        }

        var current = value;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: var type }
                || lookup.ValueTypeInstanceFields(type, context) is not { Length: > 0 } fields)
            {
                break;
            }

            var first = fields.OrderBy(item => item.Offset).First();
            current = new SemanticExpression.Field(first.Key, current, false, first.Type, value.Evidence);
        }

        return current.Type is TypeConstraint.Float ? current : value;
    }

    private static bool IsScalarViewBoolean(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
        || type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };
}
