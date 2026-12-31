using System.Buffers.Binary;
using System.Collections.Generic;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class RuntimeHelperCallFolding
{
    private static SemanticExpression PeelDefined(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        expression = PeelConversions(expression);
        return expression is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var definition)
            ? PeelConversions(definition)
            : expression;
    }

    private static bool TryTypeKeyFromTypeName(
        SemanticExpression hint,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        long depthOffset,
        string typeName,
        out TypeKey type)
    {
        type = default!;
        if (PeelDefined(PeelConversions(hint), definitions) is SemanticExpression.Binary comparison)
        {
            foreach (var side in new[] { comparison.Left, comparison.Right })
            {
                if (TryOffsetLoad(PeelConversions(side), depthOffset, definitions, out var basis)
                    && TryTypeKey(basis, definitions, typeLocals, out type)
                    && NamesMatch(type, typeName))
                {
                    return true;
                }
            }
        }

        return TryTypeKeyFromFullName(typeName, out type);
    }

    private static bool TryTypeKeyFromFullName(string typeName, out TypeKey type)
    {
        if (FactDbVirtualDispatchResolver.TypeKeyFromFullName("", typeName) is { } key)
        {
            type = key;
            return true;
        }

        type = default!;
        return false;
    }

    private static bool NamesMatch(TypeKey type, string typeName)
    {
        var full = $"{type.Namespace}.{type.Name}".TrimStart('.');
        return string.Equals(full, typeName.TrimStart('.'), StringComparison.Ordinal)
            || string.Equals(type.Name, typeName, StringComparison.Ordinal);
    }

    /// <summary>
    /// <c>select(obj-&gt;klass == TypeInfo(T), obj, 0)</c> 以及两臂对调的
    /// <c>!=</c> 形态。比较一侧必须是 TypeInfo，另一侧必须是对象头读。
    /// </summary>
    private static bool TryIsInstSealed(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out SemanticExpression obj,
        out TypeKey type)
    {
        obj = default!;
        type = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var test, var whenTrue, var whenFalse]
            }
            || PeelConversions(test) is not SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } comparison
            || !TryKlassTypeCompare(
                comparison.Left,
                comparison.Right,
                definitions,
                typeLocals,
                out obj,
                out type))
        {
            return false;
        }

        var equal = comparison.Operator is "==" or "eq";
        var matched = equal ? whenTrue : whenFalse;
        var missed = equal ? whenFalse : whenTrue;
        return IsNull(missed)
            && SameObject(matched, obj, definitions);
    }

    private static bool TryKlassTypeCompare(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out SemanticExpression obj,
        out TypeKey type)
    {
        obj = default!;
        type = default!;
        var leftType = TryTypeKey(left, definitions, typeLocals, out var leftKey);
        var rightType = TryTypeKey(right, definitions, typeLocals, out var rightKey);
        if (leftType == rightType)
        {
            return false;
        }

        if (leftType)
        {
            if (!IsKlassLoad(right, definitions, typeLocals, out obj))
            {
                return false;
            }

            type = leftKey;
            return true;
        }

        if (!IsKlassLoad(left, definitions, typeLocals, out obj))
        {
            return false;
        }

        type = rightKey;
        return true;
    }

    private static bool TryTypeKey(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out TypeKey type)
    {
        type = default!;
        var peeled = PeelKlassLoad(expression, definitions);
        if (!TryTypeInfo(peeled, definitions, typeLocals, out var key)
            && !TryTypeInfo(expression, definitions, typeLocals, out key))
        {
            return false;
        }

        type = RefineTypeInfo(RefineTypeInfo(key, peeled.Type), expression.Type);
        return true;
    }

    // Usage 名只写定义。实参优先取自令牌，其次才是同一类型定义的局部。
    internal static TypeKey RefineTypeInfo(TypeKey key, TypeConstraint constraint)
    {
        if (key.IsConstructed)
        {
            return key;
        }

        TypeKey? candidate = constraint switch
        {
            TypeConstraint.ManagedReference { Type: { IsConstructed: true } full } => full,
            TypeConstraint.ManagedValue { Type: { IsConstructed: true } full } => full,
            _ => null
        };

        if (candidate is { } typed
            && (string.IsNullOrEmpty(key.Assembly) || string.IsNullOrEmpty(typed.Assembly)
                || TypeKey.SameAssemblyOrCoreLib(key.Assembly, typed.Assembly))
            && (string.Equals(typed.FullName, key.FullName, StringComparison.Ordinal)
                || TypeKey.SameDefinition(typed, key)
                || CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(typed.FullName, key.FullName)))
        {
            return string.IsNullOrEmpty(typed.Assembly) ? typed with { Assembly = key.Assembly } : typed;
        }

        return key;
    }

    private static bool IsKlassLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out SemanticExpression obj)
    {
        obj = default!;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part",
                Arguments.Length: >= 1
            } load
            || (load.Arguments.Length >= 2
                && !(SemanticConstants.TryInt64(load.Arguments[1], out var offset)
                    && offset == 0)))
        {
            return false;
        }

        obj = PeelConversions(load.Arguments[0]);
        return !TryTypeName(obj, definitions, typeLocals, out _);
    }

    /// <summary>
    /// <c>obj as T</c> 落在 SIMD 寄存器里时，真值是首 lane：
    /// <c>load.compound_part(as T, 0)</c>。那不是对象头、也不是 HFA 的 .x，
    /// 源码就是这次 <c>as</c>。只收数值定型的 lane，避免把 klass 读收成对象指针。
    /// </summary>
    private static bool TryAsPointerLane(
        SemanticExpression expression,
        out SemanticExpression asExpr)
    {
        asExpr = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part" or "load.compound",
                Arguments.Length: >= 1
            } load
            || load.Type is not (TypeConstraint.Float or TypeConstraint.Integer)
            || (load.Arguments.Length >= 2
                && !(SemanticConstants.TryInt64(load.Arguments[1], out var offset)
                    && offset == 0)))
        {
            return false;
        }

        var receiver = load.Arguments[0];
        for (var depth = 0; depth < 4; depth++)
        {
            if (receiver is SemanticExpression.Unary { Operator: "as" } unary)
            {
                asExpr = unary;
                return true;
            }

            if (receiver is not SemanticExpression.Unary conversion
                || conversion.Operator is "!" or "~" or "as")
            {
                return false;
            }

            receiver = conversion.Operand;
        }

        return false;
    }

    /// <summary>
    /// 语句级 <c>call.unknown(typeof(T), …)</c>：类初始化。
    /// 头一个实参必须是 TypeInfo——<c>Class::Init(klass)</c> 的 ABI。
    /// 后面跟的是按寄存器猜出来的残留（HFA 分量、占位），不能当成第二个类型实参；
    /// <c>raise_invalid_cast(obj, typeof(T))</c> 的 TypeInfo 在第二位，正好被这条挡掉。
    /// </summary>
    private static bool IsClassInit(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals)
    {
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Operation: null or RuntimeOperation.ClassInit
                } call
            }
            || call.Arguments.Length == 0
            || !TryTypeName(call.Arguments[0], definitions, typeLocals, out _))
        {
            return false;
        }

        return call.Arguments.Skip(1).All(argument =>
            !TryTypeName(argument, definitions, typeLocals, out _)
            && !IsMethodMetadataArgument(argument, definitions)
            && !IsStackPointerArgument(argument, definitions)
            && argument.Type is not (TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef));
    }

    private static bool IsMethodMetadataArgument(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(argument, definitions) is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && name.StartsWith("metadata.method:", StringComparison.Ordinal);

    private static bool IsStackPointerArgument(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        FramePointerAddressFolding.IsFrameAddress(SemanticDefinitions.Deref(argument, definitions))
        || Analyst.AddressForm.Of(argument, definitions).IsFrame
        || JointSolver.FrameSlotFacts.IsDynamicStackAllocation(argument, definitions);

    /// <summary>
    /// <c>if (obj-&gt;klass != typeof(T)) raise_invalid_cast</c> /
    /// <c>if (IsInst(obj, T) == null) raise_invalid_cast</c>。
    /// libil2cpp 的 <c>CastclassSealed</c> / <c>IsInstSealed</c> 快路径；源码里就是一次转型。
    /// TypeInfo 一侧经常是 <c>load.compound_part(typeof(T), 0)</c>（SIMD 首 lane），
    /// 失败边常带着 ABI 拷贝（<c>x0 = obj; x1 = type</c>），也不一定是 noreturn。
    /// </summary>
    private static bool TryCastClassSuccess(
        SemanticStatement.ConditionalBranch branch,
        CastClassSite site,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out int success,
        out SemanticExpression? castObj,
        out TypeKey? castType,
        out SemanticExpression.NewObject? nullFailure)
    {
        success = 0;
        castObj = null;
        castType = null;
        nullFailure = null;
        var blocks = site.Blocks;
        var condition = PeelConversions(branch.Condition);
        if (condition is SemanticExpression.RuntimeIntrinsic
            {
                Name: ("arm64.tbz" or "arm64.tbnz") and var tbName,
                Arguments: [var tbVal, var tbBit]
            }
            && SemanticConstants.TryInt64(tbBit, out var bitPos)
            && bitPos == 0)
        {
            var zeroConst = new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Unknown, branch.Evidence), branch.Evidence);
            if (TryIsInstFailure(
                    tbName == "arm64.tbz" ? "==" : "!=",
                    PeelConversions(tbVal),
                    zeroConst,
                    branch,
                    site,
                    definitions,
                    typeLocals,
                    out success,
                    out castObj,
                    out castType))
            {
                return true;
            }
        }

        if (condition is not SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } comparison)
        {
            return false;
        }

        var left = PeelConversions(comparison.Left);
        var right = PeelConversions(comparison.Right);
        if (TryIsInstFailure(
                comparison.Operator,
                left,
                right,
                branch,
                site,
                definitions,
                typeLocals,
                out success,
                out castObj,
                out castType))
        {
            return true;
        }

        var leftIsType = TryTypeName(left, definitions, typeLocals, out var leftType);
        var rightIsType = TryTypeName(right, definitions, typeLocals, out var rightType);
        if (leftIsType == rightIsType)
        {
            return false;
        }

        var expected = leftIsType ? leftType : rightType;
        var typeSide = leftIsType ? left : right;
        var objectSide = leftIsType ? right : left;
        if (!IsKlassLoad(objectSide, definitions, typeLocals, out var obj))
        {
            return false;
        }

        var mismatchIsTrue = comparison.Operator is "!=" or "ne";
        var throwBlock = mismatchIsTrue ? branch.TrueBlock : branch.FalseBlock;
        var okBlock = mismatchIsTrue ? branch.FalseBlock : branch.TrueBlock;
        if (throwBlock == okBlock
            || !IsCastClassHelperBlock(
                throwBlock,
                blocks,
                definitions,
                typeLocals,
                expected,
                obj,
                out nullFailure))
        {
            return false;
        }

        if (TryTypeKey(typeSide, definitions, typeLocals, out var resolvedKey))
        {
            castObj = obj;
            castType = resolvedKey;
        }

        success = okBlock;
        return true;
    }

    /// <summary>
    /// <c>result = IsInst(obj, T); if (result == null) raise</c>：libil2cpp 的 <c>Castclass</c>（vm 里那次 <c>IsInst</c> 调用不内联）。
    /// 认出来就记下 result 的那句定义：源码是 <c>(T)obj</c>，不是 <c>obj as T</c>——检查删掉之后再写成 <c>as</c>，
    /// 失败时就成了得到 null 往下走，而不是抛 InvalidCastException。
    /// </summary>
    private static bool TryIsInstFailure(
        string op,
        SemanticExpression left,
        SemanticExpression right,
        SemanticStatement.ConditionalBranch branch,
        CastClassSite site,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out int success,
        out SemanticExpression? castObj,
        out TypeKey? castType)
    {
        success = 0;
        castObj = null;
        castType = null;
        var blocks = site.Blocks;
        SemanticExpression result;
        if (IsNull(right))
        {
            result = left;
        }
        else if (IsNull(left))
        {
            result = right;
        }
        else
        {
            return false;
        }

        if (result is SemanticExpression.Binary { Operator: "&", Left: var maskL, Right: var maskR })
        {
            if (SemanticConstants.TryInt64(maskR, out var mr) && mr == 1)
            {
                result = PeelConversions(maskL);
            }
            else if (SemanticConstants.TryInt64(maskL, out var ml) && ml == 1)
            {
                result = PeelConversions(maskR);
            }
        }

        // 写屏障让 il2cpp 把 `f = (T)x` 的 Castclass 求值两遍，第二遍的结果与空臂的 0 汇合成同一个局部：
        // 那个局部有两次赋值，按定义表看不穿，按分支处的到达定义认。
        var defining = site.DefiningAssign(result);
        if (defining is not { Value: var value } || !IsUnknownCall(value, out var call)
            || !TryIsInstCall(call, definitions, typeLocals, out var obj, out var type, out var isBoolKlassCheck, ignoreLiveFloatRegisters: true))
        {
            return false;
        }

        var failureIsTrue = op is "==" or "eq";
        var throwBlock = failureIsTrue ? branch.TrueBlock : branch.FalseBlock;
        var okBlock = failureIsTrue ? branch.FalseBlock : branch.TrueBlock;
        if (throwBlock == okBlock)
        {
            return false;
        }

        // 只有本次检查的失败路径和对应的到达定义都已确认，才可把抛错挪到转换处。
        if (!IsCastClassHelperBlock(throwBlock, blocks, definitions, typeLocals, type.FullName, obj, out var nullFailure)
            || nullFailure is not null)
        {
            return false;
        }

        if (isBoolKlassCheck)
        {
            castObj = obj;
            castType = type;
        }
        else
        {
            site.CastResults.Add(defining);
        }

        success = okBlock;
        return true;
    }

    /// <summary>条件分支所在的块与整方法的块表、前驱，以及认定为 Castclass 结果的 IsInst 定义句（按引用）。</summary>
    private sealed record CastClassSite(
        SemanticBlock Block,
        IReadOnlyDictionary<int, SemanticBlock> Blocks,
        IReadOnlyDictionary<int, List<int>> Predecessors,
        HashSet<SemanticStatement> CastResults)
    {
        /// <summary>
        /// 被测局部在分支处的到达定义：本块从后往前找，没有就沿唯一前驱往上（至多八块）；仍找不到而它整方法只赋值一次时，取那一句。
        /// </summary>
        public SemanticStatement.Assign? DefiningAssign(SemanticExpression tested)
        {
            if (PeelConversions(tested) is not SemanticExpression.Local local)
            {
                return null;
            }

            var current = Block;
            var end = Block.Statements.Length - 1;
            for (var hop = 0; hop < 8; hop++)
            {
                for (var index = end - 1; index >= 0; index--)
                {
                    if (current.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                        && target.Id == local.Id)
                    {
                        return assign;
                    }
                }

                if (Predecessors.GetValueOrDefault(current.Id) is not [var single] || !Blocks.TryGetValue(single, out var previous))
                {
                    break;
                }

                current = previous;
                end = previous.Statements.Length;
            }

            var assigned = Blocks.Values
                .SelectMany(block => block.Statements)
                .OfType<SemanticStatement.Assign>()
                .Where(assign => assign.Target is SemanticExpression.Local { Id: var id } && id == local.Id)
                .Take(2)
                .ToList();
            return assigned.Count == 1 ? assigned[0] : null;
        }
    }

    /// <summary>
    /// 认定为 Castclass 结果的 IsInst 调用标成 <see cref="RuntimeOperation.CastClass"/>：<see cref="FoldIsInstValue"/>
    /// 据此写 <c>(T)obj</c>。其余形状趟照旧按 <c>call.unknown</c> 的形状认它。
    /// </summary>
    private static SemanticMethod MarkCastClassResults(SemanticMethod method, HashSet<SemanticStatement> castResults)
    {
        if (castResults.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.Select(block => block.Statements.Any(castResults.Contains)
            ? block with
            {
                Statements =
                [
                    .. block.Statements.Select(statement => castResults.Contains(statement)
                        && statement is SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic call } assign
                            ? assign with { Value = call with { Operation = RuntimeOperation.CastClass } }
                            : statement)
                ]
            }
            : block);
        return ReplaceBlocks(method, blocks);
    }

    /// <summary>
    /// libil2cpp 常把 ABI 拷贝和 <c>RaiseInvalidCastException</c> 拆开：失败边先
    /// <c>x0 = obj; x1 = type; goto helper</c>，真正的 <c>call.unknown</c> 在共享块。
    /// 只看起始块会漏掉；沿着纯拷贝 / 跳转跟过去，实参再按这条路上的别名认。
    /// </summary>
    private static bool IsCastClassHelperBlock(
        int startId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        string expectedType,
        SemanticExpression obj,
        out SemanticExpression.NewObject? nullFailure)
    {
        nullFailure = null;
        var aliasesObj = new HashSet<int>();
        var aliasesType = new HashSet<int>();
        if (TryLocalId(PeelKlassLoad(obj, definitions), definitions, out var objectId))
        {
            aliasesObj.Add(objectId);
        }

        var visited = new HashSet<int>();
        var currentId = startId;
        for (var hop = 0; hop < 8; hop++)
        {
            if (!visited.Add(currentId) || !blocks.TryGetValue(currentId, out var block))
            {
                return false;
            }

            SemanticExpression.RuntimeIntrinsic? call = null;
            int? next = null;
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Branch branch:
                        next = branch.TargetBlock;
                        continue;
                    case SemanticStatement.Throw:
                        continue;
                    case SemanticStatement.Assign { Value: SemanticExpression.Unknown }:
                        // foreach / 接口派发失败边上常残留未绑定的 caller-saved。
                        continue;
                    case SemanticStatement.Assign assign
                        when IsHelperCopy(
                            assign,
                            obj,
                            expectedType,
                            aliasesObj,
                            aliasesType,
                            definitions,
                            typeLocals):
                        RememberHelperCopy(
                            assign,
                            obj,
                            expectedType,
                            aliasesObj,
                            aliasesType,
                            definitions,
                            typeLocals);
                        continue;
                    case SemanticStatement.Expression expression
                        when call is null && IsUnknownCall(expression.Value, out var candidate):
                        call = candidate;
                        continue;
                    case SemanticStatement.Assign assign
                        when call is null && IsUnknownCall(assign.Value, out var candidate):
                        call = candidate;
                        continue;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local pureTarget } assign
                        when call is null
                            && IsPureAssignment(assign)
                            && !typeLocals.ContainsKey(pureTarget.Id)
                            && !aliasesObj.Contains(pureTarget.Id)
                            && !aliasesType.Contains(pureTarget.Id):
                        // 失败边共享一个 raise 块时，各前驱会把后续调用已提前的纯读（`v0 = this.endValueV3`）
                        // 也带着；这条路不会返回，纯读不影响认定。改写 obj / TypeInfo 别名的除外。
                        continue;
                    default:
                        return false;
                }
            }

            // 只有空跳板通向无参系统空引用异常时，才允许把抛出改由成功路径上的求值承担。
            // 显式保留异常结点，不能把这种失败当成 (T)obj。
            if (block.Statements.LastOrDefault() is SemanticStatement.Throw
                {
                    Value: SemanticExpression.NewObject
                    {
                        ObjectType: { Namespace: "System", Name: "NullReferenceException" },
                        Arguments.IsEmpty: true
                    } failure
                })
            {
                if (block.Statements.Length != 1 || !block.ExceptionSuccessors.IsEmpty
                    || ResolveThroughTrampolines(startId, blocks) != currentId)
                {
                    return false;
                }

                nullFailure = failure;
                return true;
            }

            if (call is not null
                && MatchesInvalidCast(
                    call,
                    definitions,
                    typeLocals,
                    expectedType,
                    aliasesObj,
                    aliasesType))
            {
                return true;
            }

            if (call is null && IsDirectExceptionThrow(block, "InvalidCastException"))
            {
                return true;
            }

            if (next is not { } target)
            {
                return false;
            }

            currentId = target;
        }

        return false;
    }

    private static bool IsDirectExceptionThrow(SemanticBlock block, string exceptionName)
    {
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Throw { Value: SemanticExpression.NewObject { ObjectType.Name: var name } }
                    when name == exceptionName:
                    return true;
                case SemanticStatement.Throw { Value: SemanticExpression.Local thrown }:
                    foreach (var assign in block.Statements)
                    {
                        if (assign is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local target,
                                Value: SemanticExpression.NewObject { ObjectType.Name: var created }
                            }
                            && target.Id == thrown.Id
                            && created == exceptionName)
                        {
                            return true;
                        }
                    }

                    break;
            }
        }

        return false;
    }

    private static bool IsHelperCopy(
        SemanticStatement.Assign assign,
        SemanticExpression obj,
        string expectedType,
        HashSet<int> aliasesObj,
        HashSet<int> aliasesType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals)
    {
        if (IsIdentityCopy(assign, obj, expectedType, definitions, typeLocals))
        {
            return true;
        }

        return assign.Target is SemanticExpression.Local
            && TryLocalId(assign.Value, definitions, out var source)
            && (aliasesObj.Contains(source) || aliasesType.Contains(source));
    }

    private static void RememberHelperCopy(
        SemanticStatement.Assign assign,
        SemanticExpression obj,
        string expectedType,
        HashSet<int> aliasesObj,
        HashSet<int> aliasesType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals)
    {
        if (assign.Target is not SemanticExpression.Local target)
        {
            return;
        }

        if (SameObject(assign.Value, obj, definitions)
            || TryLocalId(assign.Value, definitions, out var objectSource)
                && aliasesObj.Contains(objectSource))
        {
            aliasesObj.Add(target.Id);
        }

        if (TryTypeName(assign.Value, definitions, typeLocals, out var name)
                && string.Equals(name, expectedType, StringComparison.Ordinal)
            || TryLocalId(assign.Value, definitions, out var typeSource)
                && aliasesType.Contains(typeSource))
        {
            aliasesType.Add(target.Id);
        }
    }

    private static bool IsIdentityCopy(
        SemanticStatement.Assign assign,
        SemanticExpression obj,
        string expectedType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals)
    {
        if (assign.Target is not SemanticExpression.Local)
        {
            return false;
        }

        return SameObject(assign.Value, obj, definitions)
            || TryTypeName(assign.Value, definitions, typeLocals, out var name)
                && string.Equals(name, expectedType, StringComparison.Ordinal);
    }

    /// <summary>
    /// <c>new Vector3[4]</c> 常先落到无类型指针，随后
    /// <c>store.unknown(v, arr, 32 + i * stride)</c>。元素类型从这些写入恢复。
    /// </summary>
    private static Dictionary<int, TypeConstraint> ArrayTypesFromElementStores(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> existing)
    {
        var found = new Dictionary<int, TypeConstraint?>(
            existing.ToDictionary(entry => entry.Key, entry => (TypeConstraint?)entry.Value));
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.StoreIntrinsic store
                || store.Name is not ("store.unknown" or "store.compound")
                || store.Arguments.Length < 3
                || !SemanticConstants.TryInt64(store.Arguments[^1], out var offset)
                || offset < 32
                || store.Arguments[0].Type is not TypeConstraint.ManagedValue { Type: { } element })
            {
                continue;
            }

            var destination = store.Name == "store.compound" && store.Arguments.Length >= 4
                ? store.Arguments[2]
                : store.Arguments[1];
            if (destination is not SemanticExpression.Local array)
            {
                continue;
            }

            var arrayType = new TypeConstraint.ManagedReference(
                element with { Name = element.Name + "[]" },
                store.Evidence);
            MarkArrayType(found, array.Id, arrayType);
        }

        return found
            .Where(entry => entry.Value is not null)
            .ToDictionary(entry => entry.Key, entry => entry.Value!);
    }

    /// <summary>
    /// 赋值已经收成 <c>new T[n]</c> 之后，旁边那句丢掉返回值的
    /// <c>call.unknown(typeinfo, n)</c> 是同一次数组分配的 SSA 残影。
    /// </summary>
    private static bool IsUnusedArrayNew(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals) =>
        IsUnknownCall(value, out var call)
        && call.Arguments.Length >= 2
        && IsTypeInfo(call.Arguments[0], definitions, typeLocals)
        && SemanticConstants.TryInt64(
            SemanticDefinitions.Deref(call.Arguments[1], definitions),
            out var length)
        && length is >= 0 and <= 65536;

    /// <summary>
    /// 元素类型。直接赋给 <c>T[]</c> 字段时用目标类型；先落到无类型临时再拷到
    /// <c>T[]</c> 时，用那次拷贝的类型——<c>il2cpp_array_new</c> 的 TypeInfo 经常
    /// 还是 <c>metadata.candidate</c>。
    /// </summary>
    private static TypeConstraint ArrayNewTarget(
        SemanticExpression target,
        IReadOnlyDictionary<int, TypeConstraint> arrayTypes)
    {
        if (TrySzArrayElement(target.Type, out _))
        {
            return target.Type;
        }

        return target is SemanticExpression.Local local
            && arrayTypes.TryGetValue(local.Id, out var inferred)
                ? inferred
                : target.Type;
    }

    private static Dictionary<int, TypeConstraint> ArrayTypesFromCopies(SemanticMethod method)
    {
        var found = new Dictionary<int, TypeConstraint?>();
        var copies = new List<(int Destination, int Source)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign
                {
                    Target: { Type: { } targetType },
                    Value: SemanticExpression.Local source
                } when TrySzArrayElement(targetType, out _):
                    MarkArrayType(found, source.Id, targetType);
                    break;
                case SemanticStatement.Return { Value: SemanticExpression.Local returned }
                    when TrySzArrayElement(method.ReturnType, out _):
                    MarkArrayType(found, returned.Id, method.ReturnType);
                    break;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local destination,
                    Value: SemanticExpression.Local copied
                })
            {
                copies.Add((destination.Id, copied.Id));
            }

            foreach (var call in Calls(statement))
            {
                MarkParamsArray(found, call);
            }
        }

        bool changed;
        do
        {
            changed = false;
            foreach (var (destination, source) in copies)
            {
                changed |= PropagateArrayType(found, destination, source);
                changed |= PropagateArrayType(found, source, destination);
            }
        }
        while (changed);

        return found
            .Where(entry => entry.Value is not null)
            .ToDictionary(entry => entry.Key, entry => entry.Value!);
    }

    /// <summary>
    /// 把已经定成 <c>T[]</c> 的局部类型抄到拷贝的另一头。
    /// 两边类型打架就整条链作废，免得 <c>string[]</c> 和 <c>int[]</c> 混成一个 new。
    /// </summary>
    private static bool PropagateArrayType(
        Dictionary<int, TypeConstraint?> found,
        int from,
        int to)
    {
        if (!found.TryGetValue(from, out var type) || type is null)
        {
            return false;
        }

        if (!found.TryGetValue(to, out var existing))
        {
            found[to] = type;
            return true;
        }

        if (existing is null || TypeConstraintShape.Same(existing, type))
        {
            return false;
        }

        found[to] = null;
        return true;
    }

    private static void MarkArrayType(
        Dictionary<int, TypeConstraint?> found,
        int id,
        TypeConstraint type)
    {
        if (!found.TryGetValue(id, out var existing))
        {
            found[id] = type;
            return;
        }

        if (existing is null || TypeConstraintShape.Same(existing, type))
        {
            return;
        }

        found[id] = null;
    }

    /// <summary>
    /// <c>string.Concat(object[])</c> / <c>string.Format(fmt, object[])</c>
    /// 的实参就是刚才那次数组分配。TypeInfo 还是 candidate 时，用这次调用的
    /// params 形状把元素类型定成 <c>object</c>。
    /// </summary>
    private static void MarkParamsArray(
        Dictionary<int, TypeConstraint?> found,
        SemanticExpression.Call call)
    {
        SemanticExpression.Local? packed = call.DisplayName switch
        {
            "Concat" or "Join" when call.Arguments.Length == 1
                && call.Arguments[0] is SemanticExpression.Local single =>
                single,
            "Format" when call.Arguments.Length == 2
                && call.Arguments[1] is SemanticExpression.Local args =>
                args,
            _ => null
        };
        if (packed is null)
        {
            return;
        }

        MarkArrayType(
            found,
            packed.Id,
            new TypeConstraint.ManagedReference(
                new TypeKey("System.Private.CoreLib", "System", "Object[]"),
                packed.Type.Evidence));
    }

    private static IEnumerable<SemanticExpression.Call> Calls(SemanticStatement statement)
    {
        foreach (var expression in Expressions(statement))
        {
            if (expression is SemanticExpression.Call call)
            {
                yield return call;
            }
        }
    }

    private static IEnumerable<SemanticExpression> Expressions(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                Expressions(assign.Target).Concat(Expressions(assign.Value)),
            SemanticStatement.Expression expression => Expressions(expression.Value),
            SemanticStatement.Return { Value: { } value } => Expressions(value),
            _ => []
        };

    private static IEnumerable<SemanticExpression> Expressions(SemanticExpression expression)
    {
        yield return expression;
        switch (expression)
        {
            case SemanticExpression.Call call:
                if (call.Receiver is { } receiver)
                {
                    foreach (var part in Expressions(receiver))
                    {
                        yield return part;
                    }
                }

                foreach (var part in call.Arguments.SelectMany(Expressions))
                {
                    yield return part;
                }

                break;
            case SemanticExpression.Binary binary:
                foreach (var part in Expressions(binary.Left).Concat(Expressions(binary.Right)))
                {
                    yield return part;
                }

                break;
        }
    }

    /// <summary>
    /// <c>il2cpp_array_new(typeof(T[]), n)</c>。TypeInfo 对不上名字时仍是
    /// <c>metadata.candidate</c>，长度在第二实参；元素类型从赋值目标的 <c>T[]</c> 来。
    /// 内联之后 klass 经常已经被吃掉，只剩 <c>call.unknown(n)</c> 赋给 <c>T[]</c>。
    /// </summary>
    private static bool TryArrayNew(
        SemanticExpression value,
        TypeConstraint targetType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out SemanticExpression created)
    {
        created = default!;
        if (!IsUnknownCall(value, out var call))
        {
            return false;
        }

        // 全程序 helper 识别已经钉下这次调用是别的运行时操作（装箱、类型检查……）时，
        // 「klass + 整数」的形状不能再当成建数组：Box(klass, &value) 的第二实参也可能被定成整数。
        if (call.Operation is { } bound && bound != RuntimeOperation.ArrayNew)
        {
            return false;
        }

        // klass 实参自己就写着 `typeof(String[])`：元素类型以它为准，比目标局部的 object[] / Unknown 可靠。
        if (call.Arguments.Length >= 2
            && TryTypeKey(call.Arguments[0], definitions, typeLocals, out var arrayKey)
            && ManagedArrayType.RankOf(arrayKey.Name) == 1)
        {
            var typed = new TypeConstraint.ManagedReference(arrayKey, call.Evidence);
            if (TrySzArrayElement(typed, out var literal)
                && (!TrySzArrayElement(targetType, out var existing)
                    || string.IsNullOrEmpty(existing.Name)
                    || existing.Name == "Object" || literal.IsConstructed
                    // 目标的元素类型是按写进去的值猜的（`array[1].Item1 = range` 猜成 Range[]）或是基类：分配的类就写在这里。同一定义时目标可能带着实参，留目标。
                    || !TypeKey.SameDefinition(existing, literal)))
            {
                targetType = typed;
            }
        }

        if (!TrySzArrayElement(targetType, out var element))
        {
            return false;
        }

        SemanticExpression length;
        if (call.Arguments.Length >= 2
            && IsTypeInfo(call.Arguments[0], definitions, typeLocals))
        {
            length = call.Arguments[1];
        }
        else if (call.Arguments.Length == 1
            && IsArrayLength(call.Arguments[0], definitions))
        {
            length = call.Arguments[0];
        }
        else
        {
            return false;
        }

        created = new SemanticExpression.NewArray(
            element,
            length,
            targetType,
            call.Evidence);
        return true;
    }

    /// <summary>
    /// 共享泛型里的多维数组：klass 来自 RGCTX，降层时还不知道是数组（<c>call.unknown&lt;array_new&gt;(klass, sp + 8)</c>），走不到降层按形状认的那条路。
    /// RGCTX 解开之后 klass 写着 <c>T[,,]</c>：第二实参是帧上的 dims（每维 8 字节），各维长度是同一块里调用前写进去的。
    /// 要赶在帧变量恢复之前收：那之后帧地址就成了第一格的值（<c>call.unknown(typeof(T[,,]), numAreas)</c>）。
    /// </summary>
    public static SemanticMethod RectangularAllocations(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        Dictionary<int, SemanticExpression>? single = null;
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null;
        Dictionary<int, SemanticBlock>? rewritten = null;
        Dictionary<int, List<SemanticBlock>>? predecessors = null;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ArrayNew, Arguments: [var klass, var dims, ..] } call
                    } assign)
                {
                    continue;
                }

                definitions ??= SemanticDefinitions.Collect(method);
                single ??= new Dictionary<int, SemanticExpression>(definitions);
                if (!TryTypeKey(klass, definitions, new Dictionary<int, TypeKey>(), out var arrayKey)
                    || ManagedArrayType.RankOf(arrayKey.Name) is not (>= 2 and var rank)
                    || ComputeFrameOffset(dims, single, 0) is not { } start)
                {
                    continue;
                }

                var type = new TypeConstraint.ManagedReference(arrayKey, call.Evidence);
                var lengths = new SemanticExpression?[rank];
                // 写 dims 和调用之间常隔着类初始化的守卫：顺着唯一前驱往前找。
                predecessors ??= PredecessorMap(method);
                var walking = block;
                var position = index;
                for (var steps = 0; steps < 8 && lengths.Any(length => length is null); steps++)
                {
                    for (var earlier = position - 1; earlier >= 0; earlier--)
                    {
                        if (walking.Statements[earlier] is not SemanticStatement.StoreIntrinsic store)
                        {
                            continue;
                        }

                        foreach (var (value, at) in StoredCells(store, single))
                        {
                            var dimension = (at - start) / 8;
                            if ((at - start) % 8 == 0 && dimension >= 0 && dimension < rank)
                            {
                                lengths[dimension] ??= value;
                            }
                        }
                    }

                    if (!predecessors.TryGetValue(walking.Id, out var sources) || sources is not [var only])
                    {
                        break;
                    }

                    walking = only;
                    position = walking.Statements.Length;
                }

                if (lengths.Any(length => length is null)
                    || !ManagedArrayType.TryElement(type, out var element)
                    || ManagedArrayType.KeyOf(element) is not { } elementKey)
                {
                    continue;
                }

                var created = new SemanticExpression.NewArray(elementKey, lengths[0]!, type, call.Evidence)
                {
                    ExtraLengths = [.. lengths.Skip(1).Select(length => length!)]
                };
                var source = rewritten?.GetValueOrDefault(block.Id) ?? block;
                rewritten ??= [];
                rewritten[block.Id] = source with { Statements = source.Statements.SetItem(index, assign with { Value = created }) };
            }
        }

        return rewritten is null ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static Dictionary<int, List<SemanticBlock>> PredecessorMap(SemanticMethod method)
    {
        var map = new Dictionary<int, List<SemanticBlock>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block).Distinct())
            {
                if (!map.TryGetValue(successor, out var list))
                {
                    map[successor] = list = [];
                }

                list.Add(block);
            }
        }

        return map;
    }

    /// <summary>一条写落到帧上的各格（每格 8 字节）：<c>str x, [sp, #k]</c>、<c>stp x, y, [sp, #k]</c>。</summary>
    private static IEnumerable<(SemanticExpression Value, long At)> StoredCells(
        SemanticStatement.StoreIntrinsic store,
        Dictionary<int, SemanticExpression> definitions)
    {
        switch (store)
        {
            case { Name: "store.unknown", Arguments: [var value, var address, ..] rest }
                when StoredAt(address, rest.Length == 3 ? rest[2] : null, definitions) is { } at:
                yield return (value, at);
                break;
            case { Name: "store.compound", Arguments: [var low, var high, var address, ..] rest }
                when StoredAt(address, rest.Length == 4 ? rest[3] : null, definitions) is { } at:
                yield return (low, at);
                yield return (high, at + 8);
                break;
        }
    }

    private static long? StoredAt(SemanticExpression address, SemanticExpression? displacement, Dictionary<int, SemanticExpression> definitions)
    {
        var offset = 0L;
        return displacement is null || SemanticConstants.TryInt64(displacement, out offset)
            ? ComputeFrameOffset(address, definitions, 0) + offset
            : null;
    }

    private static long? ComputeFrameOffset(SemanticExpression expression, Dictionary<int, SemanticExpression> definitions, int depth)
    {
        if (depth > 8)
        {
            return null;
        }

        if (FramePointerAddressFolding.TryLostStackPointer(expression, out var lost))
        {
            return lost;
        }

        switch (expression)
        {
            case SemanticExpression.Unknown unknown when IsEntryStackPointerLiveIn(unknown.Reason):
                return 0;
            case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined):
                return ComputeFrameOffset(defined, definitions, depth + 1);
            case SemanticExpression.Binary { Operator: "+" } binary when SemanticConstants.TryInt64(binary.Left, out var left):
                return ComputeFrameOffset(binary.Right, definitions, depth + 1) + left;
            case SemanticExpression.Binary { Operator: "+" or "-" } binary when SemanticConstants.TryInt64(binary.Right, out var right):
                return ComputeFrameOffset(binary.Left, definitions, depth + 1) + (binary.Operator == "-" ? -right : right);
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback" or "arm64.address_writeback", Arguments: [var written, var delta] }
                when SemanticConstants.TryInt64(delta, out var step):
                return ComputeFrameOffset(written, definitions, depth + 1) + step;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a, var b] }:
                return SemanticConstants.TryInt64(b, out var addB) ? ComputeFrameOffset(a, definitions, depth + 1) + addB
                    : SemanticConstants.TryInt64(a, out var addA) ? ComputeFrameOffset(b, definitions, depth + 1) + addA
                    : null;
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.sub", Arguments: [var a, var b] } when SemanticConstants.TryInt64(b, out var sub):
                return ComputeFrameOffset(a, definitions, depth + 1) - sub;
            default:
                return null;
        }
    }

    private static bool IsEntryStackPointerLiveIn(string reason)
    {
        const string liveInPrefix = "未绑定的 SSA live-in ";
        if (!reason.StartsWith(liveInPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        var variable = reason[liveInPrefix.Length..].Trim();
        var hash = variable.IndexOf('#');
        if (hash >= 0)
        {
            variable = variable[..hash];
        }

        return variable is "sp" or "fp" or "x29" or "rsp" or "rbp" or "r13";
    }

    /// <summary>
    /// SZArray 长度是 32 位整数。对象指针、TypeInfo 不会带这种约束，避免把
    /// <c>object_new(klass)</c> 收成 <c>new T[]</c>。
    /// </summary>
    private static bool IsArrayLength(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current.Type is TypeConstraint.Integer { Width: <= 32 })
        {
            return true;
        }

        return SemanticConstants.TryInt64(current, out var length)
            && length is >= 0 and <= 65536;
    }

    private static bool IsTypeInfo(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals)
    {
        if (TryTypeName(expression, definitions, typeLocals, out _))
        {
            return true;
        }

        return SemanticDefinitions.Deref(expression, definitions)
            is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("metadata.candidate:", StringComparison.Ordinal));
    }

    private static bool TrySzArrayElement(TypeConstraint type, out TypeKey element)
    {
        element = default;
        if (type is not TypeConstraint.ManagedReference { Type: { } array }
            || !array.Name.EndsWith("[]", StringComparison.Ordinal)
            || array.Name.Length <= 2)
        {
            return false;
        }

        element = array with { Name = array.Name[..^2] };
        return true;
    }

    private static bool IsUnknownCall(
        SemanticExpression expression,
        out SemanticExpression.RuntimeIntrinsic call)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect"
            } candidate)
        {
            call = candidate;
            return true;
        }

        call = null!;
        return false;
    }

    /// <summary>
    /// <c>RaiseInvalidCastException(obj, klass)</c>。未知调用会带上 caller-saved
    /// 占位，不能卡死两个实参。失败边上的 <c>x0</c>/<c>x1</c> 经常是刚拷过的别名，
    /// Collect 对重复赋值的局部没有定义，要靠路径上记下的 id。
    /// </summary>
    private static bool MatchesInvalidCast(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        string expectedType,
        HashSet<int> aliasesObj,
        HashSet<int> aliasesType)
    {
        var types = 0;
        var objects = 0;
        var actual = "";
        foreach (var argument in call.Arguments)
        {
            if (TryTypeName(argument, definitions, typeLocals, out var name)
                || TryLocalId(argument, definitions, out var typeId)
                    && aliasesType.Contains(typeId))
            {
                types++;
                actual = string.IsNullOrEmpty(name) ? expectedType : name;
                continue;
            }

            if (SemanticDefinitions.Deref(argument, definitions) is SemanticExpression.Unknown)
            {
                continue;
            }

            objects++;
        }

        return types == 1
            && objects >= 1
            && string.Equals(actual, expectedType, StringComparison.Ordinal);
    }

    /// <summary>
    /// 同一个 SSA 名在不同块里装不同的 TypeInfo（switch 各臂各自 <c>x8 = typeof(T_i)</c>，失败边汇合到同一个
    /// raise 块，φ 拷贝并回后就剩一个名字）：全局表按"名字唯一"收不到它。块尾分支用到的 TypeInfo 局部，
    /// 以本块内最后一次赋值为准——在全局表上盖一层本块的。块里没有这种赋值就原样返回全局表。
    /// </summary>
    private static IReadOnlyDictionary<int, TypeKey> ScopedTypeLocals(
        SemanticBlock block,
        IReadOnlyDictionary<int, TypeKey> typeLocals) =>
        ScopedTypeLocals(block, typeLocals, reaching: null);

    /// <summary>
    /// 全局定义表（只收写一次的局部）叠上 <paramref name="block"/> 内的赋值：块尾分支读到的多写局部，
    /// 在本块内最后一次赋值就是它的值。递推（<c>x = x + 1</c>）不叠。
    /// </summary>
    private static IReadOnlyDictionary<int, SemanticExpression> BlockDefinitions(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SemanticBlock block)
    {
        Dictionary<int, SemanticExpression>? overlay = null;
        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                || definitions.ContainsKey(local.Id)
                || SemanticDefinitions.IsRecurrence(local.Id, value))
            {
                continue;
            }

            overlay ??= new Dictionary<int, SemanticExpression>(definitions);
            overlay[local.Id] = value;
        }

        return overlay ?? definitions;
    }

    /// <summary>
    /// 块尾可见的 TypeInfo 局部：块入口的到达值（<paramref name="reaching"/>，见 <see cref="ReachingTypeLocals"/>）
    /// 再按块内赋值逐句更新；两者都没有的按全局表。
    /// </summary>
    private static IReadOnlyDictionary<int, TypeKey> ScopedTypeLocals(
        SemanticBlock block,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        IReadOnlyDictionary<int, TypeKey>? reaching)
    {
        Dictionary<int, TypeKey>? scoped = null;
        if (reaching is { Count: > 0 })
        {
            scoped = new Dictionary<int, TypeKey>(typeLocals);
            foreach (var (id, name) in reaching)
            {
                scoped[id] = name;
            }
        }

        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                continue;
            }

            if (TryTypeToken(assign.Value, s_emptyDefinitions, out var name))
            {
                scoped ??= new Dictionary<int, TypeKey>(typeLocals);
                scoped[local.Id] = name;
            }
            else if (scoped is not null)
            {
                // 同块里随后又被别的值覆盖：从这句起它不再是那个 TypeInfo。
                scoped.Remove(local.Id);
            }
        }

        return scoped ?? typeLocals;
    }

    /// <summary>
    /// 每个块入口处"确定装着哪个 TypeInfo"的局部：沿 CFG 做一次前向传播，块内按赋值更新，
    /// 汇合点只留所有已算过的前驱都一致的项。深度比较在一个块、typeHierarchy 槽比较在下一个块，
    /// 而 TypeInfo 只在第一个块里赋过一次——只看本块是接不上的。
    /// </summary>
    private static Dictionary<int, IReadOnlyDictionary<int, TypeKey>> ReachingTypeLocals(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    list = [];
                    predecessors[successor] = list;
                }

                list.Add(block.Id);
            }
        }

        var outs = new Dictionary<int, Dictionary<int, TypeKey>>();
        var entries = new Dictionary<int, IReadOnlyDictionary<int, TypeKey>>();
        var worklist = new Queue<int>();
        var queued = new HashSet<int>();
        void Enqueue(int id)
        {
            if (queued.Add(id))
            {
                worklist.Enqueue(id);
            }
        }

        Enqueue(method.EntryBlockId);
        foreach (var block in method.Blocks)
        {
            Enqueue(block.Id);
        }

        var iterations = 0;
        while (worklist.Count > 0 && iterations++ < 50_000)
        {
            var id = worklist.Dequeue();
            queued.Remove(id);
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            Dictionary<int, TypeKey>? entry = null;
            if (predecessors.TryGetValue(id, out var preds))
            {
                foreach (var pred in preds)
                {
                    if (!outs.TryGetValue(pred, out var predOut))
                    {
                        continue;
                    }

                    if (entry is null)
                    {
                        entry = new Dictionary<int, TypeKey>(predOut);
                        continue;
                    }

                    foreach (var key in entry.Keys.ToArray())
                    {
                        if (!predOut.TryGetValue(key, out var other) || other != entry[key])
                        {
                            entry.Remove(key);
                        }
                    }
                }
            }

            entry ??= [];
            var exit = new Dictionary<int, TypeKey>(entry);
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
                {
                    continue;
                }

                if (TryTypeToken(assign.Value, definitions, out var name))
                {
                    exit[local.Id] = name;
                }
                else
                {
                    exit.Remove(local.Id);
                }
            }

            entries[id] = entry;
            if (outs.TryGetValue(id, out var previous)
                && previous.Count == exit.Count
                && previous.All(pair => exit.TryGetValue(pair.Key, out var value) && value == pair.Value))
            {
                continue;
            }

            outs[id] = exit;
            foreach (var successor in SemanticReachability.Successors(block))
            {
                Enqueue(successor);
            }
        }

        return entries;
    }

    /// <summary>
    /// TypeInfo 经常被抄进多个 SSA 名：<c>x1 = typeof(T); x1 = typeof(T)</c>。
    /// 全部定义指向同一个实例化类型时才可在整方法中使用。未知定义也会破坏该事实。
    /// </summary>
    private static Dictionary<int, TypeKey> CollectTypeInfoLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var known = new Dictionary<int, TypeKey>();
        var invalid = SemanticDefinitions.ByRefArguments(method);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
                || invalid.Contains(local.Id))
            {
                continue;
            }

            if (!TryTypeToken(assign.Value, definitions, out var type)
                || known.TryGetValue(local.Id, out var earlier) && type != earlier)
            {
                invalid.Add(local.Id);
                known.Remove(local.Id);
                continue;
            }

            known[local.Id] = type;
        }

        return known;
    }

    private static bool TryTypeToken(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out TypeKey type)
    {
        var token = PeelTypeCoercion(expression, definitions);
        // Class::InitFromCodegen returns the same klass. Preserve the call at its original site.
        if (JointSolver.RuntimeTypeHandleFacts.InitializedClass(token) is { } klass)
        {
            token = PeelTypeCoercion(klass, definitions);
        }

        // Older metadata usages include constant indices. They contribute no
        // evaluation effects or runtime type arguments.
        if (token is SemanticExpression.RuntimeIntrinsic { Arguments.IsDefaultOrEmpty: false } indexed
            && indexed.Arguments.All(a => SemanticConstants.TryInt64(a, out _)))
            token = indexed with { Arguments = [] };

        if (token is SemanticExpression.RuntimeIntrinsic intrinsic
            && JointSolver.BoxingFacts.TypeOf(intrinsic) is { } parsed)
        {
            type = parsed;
            return true;
        }

        type = default;
        return false;
    }

    /// <summary>
    /// codegen 常把 TypeInfo 收成 <c>(T)(object)typeof(T)</c> /
    /// <c>abi.return_cast(typeof(T))</c>。剥开之后才认得出类型槽。
    /// </summary>
    private static SemanticExpression PeelTypeCoercion(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        for (var depth = 0; depth < 6; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Unary { Operator: "as" or "cast" or "conv" } unary:
                    current = PeelConversions(SemanticDefinitions.Deref(unary.Operand, definitions));
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "abi.return_cast" or "castclass" or "isinst" or "unbox",
                    Arguments: [var inner, ..]
                }:
                    current = PeelConversions(SemanticDefinitions.Deref(inner, definitions));
                    continue;
                default:
                    return current;
            }
        }

        return current;
    }

    /// <summary>
    /// TypeInfo 指针经常落在 SIMD 首 lane：<c>load.compound_part(typeof(T), 0)</c>
    /// 或 <c>load.unknown(typeof(T))</c>。那就是 <c>Il2CppClass*</c> 本身，
    /// 和 <c>IsInstSealed</c> 比较的 <c>targetType</c> 是同一个值。
    /// </summary>
    private static bool TryTypeName(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out string fullName)
    {
        var found = TryTypeInfo(expression, definitions, typeLocals, out var key);
        fullName = found ? key.FullName : "";
        return found;
    }

    private static bool TryTypeInfo(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out TypeKey type)
    {
        var current = PeelTypeCoercion(expression, definitions);
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Local local && typeLocals.TryGetValue(local.Id, out type)
                || TryTypeToken(current, definitions, out type))
            {
                return true;
            }

            var peeled = PeelKlassLoad(current, definitions);
            if (ReferenceEquals(peeled, current) || peeled.Equals(current))
            {
                return false;
            }

            current = PeelTypeCoercion(peeled, definitions);
        }

        type = default;
        return false;
    }

    private static bool TryStandaloneIsInst(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out SemanticExpression obj,
        out TypeKey type,
        out bool isBooleanKlassCheck)
    {
        obj = default!;
        type = default!;
        isBooleanKlassCheck = false;
        return IsUnknownCall(expression, out var call)
            && TryIsInstCall(call, definitions, typeLocals, out obj, out type, out isBooleanKlassCheck)
            // C# 的 as 只能用于引用类型或可空类型。类型槽认得出基元之后，
            // 「一个类型加一个值」的两实参调用就会撞上 isinst 这条规则，
            // 收成 `x as long` 编不过——那种形状是别的 helper，不是 isinst。
            && !IsPrimitive(type);
    }

    /// <summary>
    /// 基元类型。<c>as</c> 与 <c>castclass</c> 都只对引用类型成立。
    /// </summary>
    private static bool IsPrimitive(TypeKey type) =>
        string.Equals(type.Namespace, "System", StringComparison.Ordinal)
        && PrimitiveNames.Contains(type.Name);

    private static readonly HashSet<string> PrimitiveNames = new(StringComparer.Ordinal)
    {
        "Boolean", "Byte", "SByte", "Char", "Int16", "UInt16", "Int32", "UInt32",
        "Int64", "UInt64", "Single", "Double", "IntPtr", "UIntPtr", "Void"
    };

    private static bool TryIsInstCall(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        out SemanticExpression obj,
        out TypeKey type,
        out bool isBooleanKlassCheck,
        bool ignoreLiveFloatRegisters = false)
    {
        obj = default!;
        type = default;
        isBooleanKlassCheck = false;
        if (!JointSolver.RuntimeOperandFacts.TryTypeTest(call, definitions, out var source, out var target, ignoreLiveFloatRegisters)
            || !TryTypeKey(target, definitions, typeLocals, out type)
            || TryTypeKey(source, definitions, typeLocals, out _))
            return false;

        // IsInst and CastClass receive the object itself. `Class::HasParent(obj->klass, targetKlass)` / `IsAssignableFrom`
        // consumes the header load `load.unknown(obj, 0)` where `obj` is a ManagedReference and returns a boolean 0/1.
        if (call.Operation == RuntimeOperation.IsAssignableFrom)
        {
            obj = PeelKlassLoad(source, definitions);
            isBooleanKlassCheck = true;
        }
        else
        {
            var derefSource = SemanticDefinitions.Deref(source, definitions);
            var peeledSource = PeelConversions(derefSource);
            if (peeledSource is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } headerLoad
                && (headerLoad.Arguments.Length == 1
                    || (SemanticConstants.TryInt64(headerLoad.Arguments[1], out var zeroOff) && zeroOff == 0))
                && PeelConversions(headerLoad.Arguments[0]) is { Type: TypeConstraint.ManagedReference } innerManagedObj
                && !TryTypeKey(innerManagedObj, definitions, typeLocals, out _))
            {
                obj = innerManagedObj;
                isBooleanKlassCheck = call.Operation != RuntimeOperation.CastClass;
            }
            else
            {
                obj = derefSource;
            }
        }

        return (obj is not (SemanticExpression.Constant or SemanticExpression.Unknown)
                || obj is SemanticExpression.Constant { Value: string })
            && !MethodInfoCallFolding.IsCompilerHiddenMethodInfo(obj, definitions);
    }

    private static SemanticExpression PeelKlassLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        // 2020–6000：obj->klass 一层；catch 过滤是 wrapper->ex->klass 两层。
        // 偏移 0 都是首指针，不是某个游戏自己的字段表。
        for (var depth = 0; depth < 3; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } load
                || (load.Arguments.Length >= 2
                    && !(SemanticConstants.TryInt64(load.Arguments[1], out var offset) && offset == 0)))
            {
                break;
            }

            current = PeelConversions(SemanticDefinitions.Deref(load.Arguments[0], definitions));
        }

        return PeelConversions(current);
    }

    private static SemanticExpression PeelConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            if (expression is not SemanticExpression.Unary unary)
            {
                return expression;
            }

            expression = unary.Operand;
        }

        return expression;
    }

    /// <summary>
    /// <c>class_is_assignable_from</c> 收成 <c>as T</c> 之后，把
    /// <c>(flag &amp; 1) == 0</c> 改成空检查。原生 helper 返回 0/1，
    /// 对象指针的低位测试没有这个含义。
    /// </summary>
    private static SemanticMethod RewriteAssignableBitTests(
        SemanticMethod method,
        ref int folded)
    {
        var asLocals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.Unary { Operator: "as" }
                })
            {
                asLocals.Add(local.Id);
            }
        }

        if (asLocals.Count == 0)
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
                var next = RewriteAssignableBitTestStatement(statements[index], asLocals, ref folded);
                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                statements[index] = next;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement RewriteAssignableBitTestStatement(
        SemanticStatement statement,
        IReadOnlySet<int> asLocals,
        ref int folded)
    {
        var count = new FoldCount(folded);
        var result = SemanticExpressionRewrite.Statement(
            statement,
            expression =>
            {
                if (expression is SemanticExpression.Binary { Operator: "==" or "!=" } compare
                    && (TryLowBitOfAs(compare.Left, asLocals, out var left)
                        && IsIntegerZero(compare.Right)
                        || TryLowBitOfAs(compare.Right, asLocals, out left)
                        && IsIntegerZero(compare.Left)))
                {
                    count.Value++;
                    return compare with
                    {
                        Left = left,
                        Right = new SemanticExpression.Constant(0L, compare.Right.Type, compare.Evidence)
                    };
                }

                return expression;
            },
            descendIntoLambdas: true);
        folded = count.Value;
        return result;
    }

    private static SemanticExpression RewriteAssignableBitTest(
        SemanticExpression expression,
        IReadOnlySet<int> asLocals,
        ref int folded)
    {
        if (expression is SemanticExpression.Binary { Operator: "==" or "!=" } compare
            && (TryLowBitOfAs(compare.Left, asLocals, out var left)
                && IsIntegerZero(compare.Right)
                || TryLowBitOfAs(compare.Right, asLocals, out left)
                && IsIntegerZero(compare.Left)))
        {
            folded++;
            return compare with
            {
                Left = left,
                Right = new SemanticExpression.Constant(0L, compare.Right.Type, compare.Evidence)
            };
        }

        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteAssignableBitTest(binary.Left, asLocals, ref folded),
                Right = RewriteAssignableBitTest(binary.Right, asLocals, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = RewriteAssignableBitTest(unary.Operand, asLocals, ref folded) },
            _ => expression
        };
    }

    private static bool TryLowBitOfAs(
        SemanticExpression expression,
        IReadOnlySet<int> asLocals,
        out SemanticExpression.Local local)
    {
        local = default!;
        if (expression is not SemanticExpression.Binary { Operator: "&" } mask)
        {
            return false;
        }

        if (mask.Left is SemanticExpression.Local left && asLocals.Contains(left.Id) && IsIntegerOne(mask.Right))
        {
            local = left;
            return true;
        }

        if (mask.Right is SemanticExpression.Local right && asLocals.Contains(right.Id) && IsIntegerOne(mask.Left))
        {
            local = right;
            return true;
        }

        return false;
    }

    private static bool IsIntegerZero(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0;

    private static bool IsIntegerOne(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 1;

    private static bool SameObject(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        left = PeelKlassLoad(left, definitions);
        right = PeelKlassLoad(right, definitions);
        if (TryLocalId(left, definitions, out var leftId)
            && TryLocalId(right, definitions, out var rightId))
        {
            return leftId == rightId;
        }

        return left.Equals(right);
    }

    private static bool TryLocalId(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int id)
    {
        var current = PeelConversions(expression);
        if (current is SemanticExpression.Local local)
        {
            if (definitions.TryGetValue(local.Id, out var next)
                && next is SemanticExpression.Local copied)
            {
                id = copied.Id;
                return true;
            }

            id = local.Id;
            return true;
        }

        id = -1;
        return false;
    }

    private static bool IsNull(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant { Value: { } value })
        {
            return expression is SemanticExpression.Constant { Value: null };
        }

        return value is 0L or 0UL or 0 or 0U or false or 0f or 0d
            || value is float single && single == 0
            || value is double number && number == 0;
    }
}
