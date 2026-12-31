using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.JointSolver;

namespace Khymics.Decompiler.Semantics;

public sealed record FloatBitPatternFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 浮点值的位型（IEEE 754）在整数指令里。<c>fmov w8, s0</c> 把 s0 的 32 位原样搬进通用寄存器，之后的 <c>mvn</c> / <c>and</c> / <c>tst</c> /
/// <c>cmp</c> / <c>tbz</c> 都作用在位上；降层把这次 fmov 当成拷贝，整数运算的操作数就留成了 float，发射成 <c>Il2CppIntrinsics.Unary&lt;float&gt;("~", x)</c>
/// （C# 没有对 float 的按位运算），掩码常数还会因为另一侧是 float 被读成 <c>float.PositiveInfinity</c>。
/// <list type="number">
/// <item>标志阶段（<see cref="MarkBitReads"/>，条件码折叠之前）：整数比较 / <c>tst</c> / <c>tbz</c> 的操作数里，浮点值作整数位运算的操作数、或直接被整数比较时，
/// 读的是它的位型——写成 <c>bit_cast</c>（同宽整数）。这时整数比较（<c>compare</c>）与浮点比较（<c>compare.f</c>）还分得开，折成关系运算之后就分不开了。</item>
/// <item>位型上的 IEEE 谓词按位等价收回（<see cref="Apply"/>）：指数位全 1 与否就是 IsFinite（clang 把 .NET 的 <c>(bits &amp; 0x7FFFFFFF) &lt; 0x7F800000</c>
/// 规范化成 <c>(~bits &amp; 0x7F800000) != 0</c>）、去掉符号位后大于 / 等于指数掩码是 IsNaN / IsInfinity。只认逐位等价的式子，合成的方法要本游戏 metadata 里声明了。</item>
/// <item>剩下的位型写成 <c>BitConverter.SingleToInt32Bits(x)</c> / <c>DoubleToInt64Bits(x)</c>（同样要声明了）。</item>
/// </list>
/// </summary>
public static class FloatBitPatternFolding
{
    internal const string BitCast = "bit_cast";

    /// <summary>
    /// 条件码折叠之前：读标志的整数指令（<c>compare</c>、<c>arm64.nzcv.*</c>、<c>arm64.tbz</c> / <c>tbnz</c>）的操作数里，
    /// 浮点值是整数运算的操作数（或直接被整数比较 / 测位）时，换成它的位型。
    /// </summary>
    public static SemanticMethod MarkBitReads(SemanticMethod method, IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var parameters = new OperandFacts(method.Parameters.ToDictionary(parameter => parameter.Index, parameter => parameter.Type), abi);
        var localDefs = new Dictionary<int, SemanticExpression>();
        var multiDefLocals = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local defLocal } assign)
                {
                    if (!localDefs.TryAdd(defLocal.Id, assign.Value))
                    {
                        multiDefLocals.Add(defLocal.Id);
                    }
                }
            }
        }

        foreach (var id in multiDefLocals)
        {
            localDefs.Remove(id);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var next = SemanticExpressionRewrite.Statement(statement, expression => FlagConsumer(expression, parameters) ?? expression);
                // 窄整数内存写（strb/strh 写 float 的低 1/2 字节，或 strb/strh/str w 写 double 的低 1/2/4 字节）：
                // ARM64 经 `fmov wN, sM; strb wN, [dst]` 写入的是 IEEE-754 位型的低字节，绝不是浮点到整数的数值截断。
                // 但 SIMD 打包向量（movi/dup/arm64.lane_splat/insert.compound_part/load.compound）在降层阶段暂挂 f64/f128，
                // 其 4 字节 `str s0` 写的是 0 号 lane（如 4 个打包 bool），绝不是 DoubleToInt64Bits。
                if (next is SemanticStatement.StoreIntrinsic { Name: "store.unknown", AccessWidth: > 0 and var storeBytes, Arguments.Length: >= 2 } store
                    && store.Arguments[0] is not SemanticExpression.Constant
                    && !IsPackedSimdVector(store.Arguments[0], localDefs)
                    && FloatWidth(store.Arguments[0], parameters) is { } floatWidth
                    && storeBytes * 8 < floatWidth)
                {
                    next = store with { Arguments = store.Arguments.SetItem(0, Bits(store.Arguments[0], floatWidth)) };
                }

                if (ReferenceEquals(next, statement))
                {
                    continue;
                }

                statements ??= block.Statements.ToBuilder();
                statements[index] = next;
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
    }

    /// <summary>
    /// 关系运算里的位型谓词收成 IEEE 谓词；<paramref name="spellLeftovers"/> 时剩下的位型写成 BitConverter 调用。
    /// 关系运算一侧是整数常数、另一侧是浮点值上的整数位运算时（字段读这时才定成 float），也按位型读——按位运算没有浮点的版本。
    /// </summary>
    public static FloatBitPatternFoldingResult Apply(
        SemanticMethod method,
        IMethodDeclarationLookup? methods,
        bool spellLeftovers,
        IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, methods as IInstanceFieldLookup);
        var singleType = new TypeKey(coreLib, "System", "Single");
        var doubleType = new TypeKey(coreLib, "System", "Double");
        var bitConverterType = new TypeKey(coreLib, "System", "BitConverter");
        var parameters = new OperandFacts(method.Parameters.ToDictionary(parameter => parameter.Index, parameter => parameter.Type), abi);
        var folded = 0;
        SemanticBlock useBlock = null!;
        var useIndex = 0;
        Dictionary<int, SemanticExpression>? definitions = null;
        HashSet<int>? uncovered = null;
        SemanticValueStability? stability = null;
        HashSet<int>? consumed = null;
        (SemanticExpression Value, int Width)? SavedBits(SemanticExpression.Local local)
        {
            if (local.Type is not TypeConstraint.Integer { Width: 32 or 64 } integer
                || !(definitions ??= SemanticDefinitions.Collect(method)).TryGetValue(local.Id, out var definition)
                || BitsOf(definition) is not var (source, width) || width != integer.Width
                || !IsValueRead(source)
                || (uncovered ??= DefinitionCoverage.Uncovered(method)).Contains(local.Id)
                || SemanticExpressionWalk.All(useBlock.Statements[useIndex]).Any(node =>
                    node is SemanticExpression.Lambda || EvaluationEffects.WritesMemory(node))
                || !(stability ??= new SemanticValueStability(method)).IsStableAt(local.Id, definition, useBlock.Id, useIndex))
            {
                return null;
            }

            return (source, width);
        }

        Func<SemanticExpression.Local, (SemanticExpression Value, int Width)?> resolve = SavedBits;
        SemanticExpression Rewrite(SemanticExpression expression)
        {
            if (NormalizeHfaBitCast(expression, parameters, methods as IInstanceFieldLookup, method.Method.DeclaringType) is { } normalizedHfa)
            {
                expression = normalizedHfa;
            }

            if (UnwrapFloatSlotBitCastRoundtrip(expression, parameters, methods as IInstanceFieldLookup, method.Method.DeclaringType) is { } unwrappedRoundtrip)
            {
                folded++;
                expression = unwrappedRoundtrip;
            }

            if (Relation(expression, parameters) is { } related)
            {
                expression = related;
            }

            if (Predicate(expression, methods, singleType, doubleType, resolve, out var consumedLocal) is { } predicate)
            {
                if (consumedLocal is { } id)
                {
                    (consumed ??= []).Add(id);
                }

                folded++;
                return predicate;
            }

            if (spellLeftovers && Spelled(expression, methods, bitConverterType) is { } spelled)
            {
                folded++;
                return spelled;
            }

            return expression;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                useBlock = block;
                useIndex = index;
                var next = SemanticExpressionRewrite.Statement(statement, Rewrite, descendIntoLambdas: true);
                if (next is SemanticStatement.Assign assignStmt
                    && FloatWidth(assignStmt.Target.Type) is { } targetFloatBits
                    && TryUnwrapFloatBitCastRoundtrip(assignStmt.Value, targetFloatBits, parameters, methods as IInstanceFieldLookup, method.Method.DeclaringType) is { } unwrappedAssignVal)
                {
                    folded++;
                    next = assignStmt with { Value = unwrappedAssignVal };
                }
                else if (next is SemanticStatement.Return { Value: { } retVal } retStmt
                    && FloatWidth(method.ReturnType) is { } retFloatBits
                    && TryUnwrapFloatBitCastRoundtrip(retVal, retFloatBits, parameters, methods as IInstanceFieldLookup, method.Method.DeclaringType) is { } unwrappedRetVal)
                {
                    folded++;
                    next = retStmt with { Value = unwrappedRetVal };
                }

                if (ReferenceEquals(next, statement))
                {
                    continue;
                }

                statements ??= block.Statements.ToBuilder();
                statements[index] = next;
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        if (rewritten.Count == 0)
        {
            var typedOnly = TypeFloatContextConstants(method, abi);
            return typedOnly;
        }

        var result = SemanticReachability.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
        if (consumed is not null)
        {
            var dead = DeadLocalElimination.DeadStores(result);
            result = SemanticReachability.WithBlocks(result, result.Blocks.Select(block => block with
            {
                Statements = [.. block.Statements.Where((statement, index) =>
                    !dead.Contains((block.Id, index))
                    || statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    || !consumed.Contains(target.Id) || BitsOf(value) is not { } bits || !IsValueRead(bits.Value))]
            }));
        }

        var postTyped = TypeFloatContextConstants(result, abi);
        return new FloatBitPatternFoldingResult(postTyped.Method, folded + postTyped.Folded);
    }

    public static FloatBitPatternFoldingResult TypeFloatContextConstants(
        SemanticMethod method,
        IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var parameters = new OperandFacts(method.Parameters.ToDictionary(p => p.Index, p => p.Type), abi);
        var folded = 0;

        SemanticExpression? InFloatSlot(SemanticExpression expr, int width)
        {
            if (expr is SemanticExpression.Constant { Value: not float and not double and not bool and not decimal } intConst
                && intConst.Type is TypeConstraint.Integer { Width: var intW }
                && SemanticConstants.TryInt64(intConst, out var raw))
            {
                var fType = new TypeConstraint.Float(width, intConst.Evidence);
                if (width == 64 && intW == 64)
                {
                    var d = System.BitConverter.Int64BitsToDouble(raw);
                    folded++;
                    return double.IsNaN(d)
                        ? intConst with { Type = fType }
                        : new SemanticExpression.Constant(d, fType, intConst.Evidence);
                }

                if (width == 32
                    && ((intW == 32 && raw is >= int.MinValue and <= uint.MaxValue)
                        || (intW == 64 && (ulong)raw <= uint.MaxValue)))
                {
                    var f = System.BitConverter.Int32BitsToSingle(unchecked((int)(uint)raw));
                    folded++;
                    return float.IsNaN(f)
                        ? intConst with { Type = fType }
                        : new SemanticExpression.Constant(f, fType, intConst.Evidence);
                }

                return null;
            }

            if (width == 32 && expr is SemanticExpression.Constant floatConst && floatConst.Type is TypeConstraint.Float { Width: var fw and > 32 })
            {
                var f32 = new TypeConstraint.Float(32, floatConst.Evidence);
                if (fw == 64)
                {
                    if (floatConst.Value is double d && (double)(float)d == d)
                    {
                        folded++;
                        return new SemanticExpression.Constant((float)d, f32, floatConst.Evidence);
                    }

                    if (floatConst.Value is not float and not double && SemanticConstants.TryInt64(floatConst, out var bits64))
                    {
                        var decoded64 = System.BitConverter.Int64BitsToDouble(bits64);
                        if ((double)(float)decoded64 == decoded64)
                        {
                            folded++;
                            return new SemanticExpression.Constant((float)decoded64, f32, floatConst.Evidence);
                        }
                    }
                }
                else if (fw == 128 && SemanticConstants.TryInt64(floatConst, out var bits128) && bits128 == 0)
                {
                    folded++;
                    return new SemanticExpression.Constant(0f, f32, floatConst.Evidence);
                }

                return null;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Type: TypeConstraint.Integer or TypeConstraint.Unknown,
                    Arguments: [var cond, var tArm, var fArm]
                } sel)
            {
                var rt = InFloatSlot(tArm, width);
                var rf = InFloatSlot(fArm, width);
                if (rt is not null && rf is not null)
                {
                    return sel with
                    {
                        Arguments = [cond, rt, rf],
                        Type = new TypeConstraint.Float(width, sel.Evidence)
                    };
                }
            }

            return null;
        }

        SemanticExpression RewriteExpr(SemanticExpression expr)
        {
            switch (expr)
            {
                case SemanticExpression.Call { Arguments.IsDefaultOrEmpty: false, ParameterTypes.IsDefaultOrEmpty: false } call:
                {
                    ImmutableArray<SemanticExpression>.Builder? builder = null;
                    for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                    {
                        if (FloatWidth(call.ParameterTypes[i]) is { } pw && InFloatSlot(call.Arguments[i], pw) is { } nextArg)
                        {
                            (builder ??= call.Arguments.ToBuilder())[i] = nextArg;
                        }
                    }

                    return builder is null ? call : call with { Arguments = builder.ToImmutable() };
                }

                case SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: false } created:
                {
                    int? hfaElemBits = null;
                    if ((created.ParameterTypes.IsDefault || created.ParameterTypes.Length < created.Arguments.Length)
                        && created.Type is TypeConstraint.ManagedValue mv
                        && abi?.Classify(mv) is { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: var elemKind, HomogeneousElementCount: var elemCount }
                        && created.Arguments.Length == elemCount)
                    {
                        hfaElemBits = elemKind == Aapcs64TypeKind.Float32 ? 32 : 64;
                    }

                    ImmutableArray<SemanticExpression>.Builder? builder = null;
                    for (var i = 0; i < created.Arguments.Length; i++)
                    {
                        var expected = !created.ParameterTypes.IsDefault && i < created.ParameterTypes.Length
                            ? FloatWidth(created.ParameterTypes[i])
                            : hfaElemBits;
                        if (expected is { } ew && InFloatSlot(created.Arguments[i], ew) is { } nextArg)
                        {
                            (builder ??= created.Arguments.ToBuilder())[i] = nextArg;
                        }
                    }

                    return builder is null ? created : created with { Arguments = builder.ToImmutable() };
                }

                case SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } arith:
                {
                    if (arith.Left is not SemanticExpression.Constant && FloatWidth(arith.Left, parameters) is { } lw)
                    {
                        if (InFloatSlot(arith.Right, lw) is { } nr)
                        {
                            return arith with { Right = nr };
                        }
                    }
                    else if (arith.Right is not SemanticExpression.Constant && FloatWidth(arith.Right, parameters) is { } rw)
                    {
                        if (InFloatSlot(arith.Left, rw) is { } nl)
                        {
                            return arith with { Left = nl };
                        }
                    }

                    if (arith.Operator is "*f" or "/f")
                    {
                        if (arith.Left.Type is TypeConstraint.ManagedValue lmv
                            && abi?.Classify(lmv) is { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: Aapcs64TypeKind.Float32 }
                            && InFloatSlot(arith.Right, 32) is { } hfaRight)
                        {
                            return arith with { Right = hfaRight };
                        }

                        if (arith.Right.Type is TypeConstraint.ManagedValue rmv
                            && abi?.Classify(rmv) is { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: Aapcs64TypeKind.Float32 }
                            && InFloatSlot(arith.Left, 32) is { } hfaLeft)
                        {
                            return arith with { Left = hfaLeft };
                        }
                    }

                    return arith;
                }

                case SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "compare.f" } cmp:
                {
                    if (!IsBitOperation(cmp.Left) && !IsBitOperation(cmp.Right))
                    {
                        if (cmp.Left is not SemanticExpression.Constant && FloatWidth(cmp.Left, parameters) is { } clw)
                        {
                            if (InFloatSlot(cmp.Right, clw) is { } nr)
                            {
                                return cmp with { Right = nr };
                            }
                        }
                        else if (cmp.Right is not SemanticExpression.Constant && FloatWidth(cmp.Right, parameters) is { } crw)
                        {
                            if (InFloatSlot(cmp.Left, crw) is { } nl)
                            {
                                return cmp with { Left = nl };
                            }
                        }
                        else if (cmp.Left is SemanticExpression.Constant && FloatWidth(cmp.Left.Type) is { } cflw
                            && cmp.Right is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" }
                            && InFloatSlot(cmp.Right, cflw) is { } selRight)
                        {
                            return cmp with { Right = selRight };
                        }
                        else if (cmp.Right is SemanticExpression.Constant && FloatWidth(cmp.Right.Type) is { } cfrw
                            && cmp.Left is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" }
                            && InFloatSlot(cmp.Left, cfrw) is { } selLeft)
                        {
                            return cmp with { Left = selLeft };
                        }
                    }

                    return cmp;
                }

                default:
                    return expr;
            }
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var st = block.Statements[i];
                var next = SemanticExpressionRewrite.Statement(st, RewriteExpr, descendIntoLambdas: true);
                if (next is SemanticStatement.Assign { Target: not SemanticExpression.Local } assignStmt
                    && FloatWidth(assignStmt.Target.Type) is { } assignWidth
                    && InFloatSlot(assignStmt.Value, assignWidth) is { } nextVal)
                {
                    next = assignStmt with { Value = nextVal };
                }
                else if (next is SemanticStatement.Return { Value: { } retVal } retStmt
                    && FloatWidth(method.ReturnType) is { } retWidth
                    && InFloatSlot(retVal, retWidth) is { } nextRet)
                {
                    next = retStmt with { Value = nextRet };
                }

                if (!ReferenceEquals(next, st))
                {
                    builder ??= block.Statements.ToBuilder();
                    builder[i] = next;
                }
            }

            if (builder is not null)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.ToImmutable() };
            }
        }

        return rewrittenBlocks.Count == 0
            ? new FloatBitPatternFoldingResult(method, 0)
            : new FloatBitPatternFoldingResult(
                SemanticReachability.WithBlocks(method, method.Blocks.Select(b => rewrittenBlocks.GetValueOrDefault(b.Id, b))),
                folded);
    }

    // 仅重读按值传递的数据及其字段。调用、数组和引用字段可能重复副作用或改变异常时机。
    private static bool IsValueRead(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver })
        {
            expression = receiver;
        }

        return expression is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }
            || expression is SemanticExpression.Parameter parameter && !ByRefParameterAccessFolding.IsByRef(parameter);
    }

    /// <summary>
    /// 修复跨分支合并后滞留为 <c>Conflict</c> / 整数位型的浮点局部常量：
    /// Clang 常经 <c>mov w, #0x3f800000; fmov s, w</c> / <c>fmov s, wzr</c> 在各分支装入 1.0f / 0.5f / 0.0f，
    /// 汇合局部因此标成 <c>Conflict</c> 且右值留成整数位型（1065353216 / 1056964608），发射成错误的
    /// <c>new Color(1065353216, 0, 0, 1f)</c>。
    /// 当局部的所有消费者均明确要求同宽 IEEE-754 浮点（32 或 64 位）、且全部赋值均为浮点或有限正规位型常量（含 0）时，
    /// 按位还原为精确浮点常量并统一该局部类型为 <c>float</c>/<c>double</c>。
    /// </summary>
    public static FloatBitPatternFoldingResult FoldFloatBitPatternLocals(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assignedValues = new Dictionary<int, List<SemanticExpression>>();
        var targetHasConflictOrFpReg = new Dictionary<int, bool>();
        var expectedWidths = new Dictionary<int, HashSet<int?>>();

        void Expect(SemanticExpression expr, int? width)
        {
            if (expr is SemanticExpression.Local loc)
            {
                if (!expectedWidths.TryGetValue(loc.Id, out var set))
                {
                    set = [];
                    expectedWidths[loc.Id] = set;
                }

                set.Add(width);
            }
        }

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal, Value: var assignedValue })
                {
                    if (!assignedValues.TryGetValue(targetLocal.Id, out var list))
                    {
                        list = [];
                        assignedValues[targetLocal.Id] = list;
                    }

                    list.Add(assignedValue);
                    var eligibleTarget = targetLocal.Type is TypeConstraint.Conflict
                        || IsFpRegisterName(targetLocal.PreferredName);
                    targetHasConflictOrFpReg[targetLocal.Id] =
                        targetHasConflictOrFpReg.TryGetValue(targetLocal.Id, out var prev)
                            ? prev && eligibleTarget
                            : eligibleTarget;
                }

                CollectLocalConsumerExpectations(stmt, method.ReturnType, method.Method.DeclaringType, lookup, Expect);
            }
        }

        var resolvedWidth = new Dictionary<int, int>();
        foreach (var (id, values) in assignedValues)
        {
            if (!targetHasConflictOrFpReg.GetValueOrDefault(id)
                || !expectedWidths.TryGetValue(id, out var widths)
                || widths.Count != 1
                || widths.First() is not { } width)
            {
                continue;
            }

            var hasIntConstant = false;
            var allValid = true;
            foreach (var val in values)
            {
                if (FloatWidth(val.Type) == width)
                {
                    continue;
                }

                if (TryDecodeNormalFloatBits(val, width, out _))
                {
                    hasIntConstant = true;
                    continue;
                }

                allValid = false;
                break;
            }

            if (allValid && hasIntConstant)
            {
                resolvedWidth[id] = width;
            }
        }

        if (resolvedWidth.Count == 0)
        {
            return new FloatBitPatternFoldingResult(method, 0);
        }

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                var next = stmt;
                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs } assign
                    && resolvedWidth.TryGetValue(target.Id, out var w))
                {
                    var floatType = new TypeConstraint.Float(w, rhs.Evidence);
                    var nextRhs = TryDecodeNormalFloatBits(rhs, w, out var decoded)
                        ? new SemanticExpression.Constant(decoded, floatType, rhs.Evidence)
                        : rhs;
                    next = assign with
                    {
                        Target = target with { Type = new TypeConstraint.Float(w, target.Evidence) },
                        Value = nextRhs
                    };
                    if (!ReferenceEquals(nextRhs, rhs))
                    {
                        folded++;
                    }
                }

                next = SemanticExpressionMap.Map(next, expr =>
                    expr is SemanticExpression.Local loc && resolvedWidth.TryGetValue(loc.Id, out var lw)
                        ? loc with { Type = new TypeConstraint.Float(lw, loc.Evidence) }
                        : expr);

                if (!ReferenceEquals(next, stmt))
                {
                    builder ??= block.Statements.ToBuilder();
                    builder[i] = next;
                }
            }

            if (builder is not null)
            {
                rewritten[block.Id] = block with { Statements = builder.ToImmutable() };
            }
        }

        return rewritten.Count == 0
            ? new FloatBitPatternFoldingResult(method, 0)
            : new FloatBitPatternFoldingResult(
                SemanticReachability.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block))),
                folded);

        static bool IsFpRegisterName(string? name) =>
            !string.IsNullOrEmpty(name)
            && (name[0] is 'v' or 's' or 'd' or 'q')
            && name.Length >= 2
            && char.IsAsciiDigit(name[1]);

        static bool TryDecodeNormalFloatBits(SemanticExpression expr, int width, out object decoded)
        {
            decoded = null!;
            if (expr is not SemanticExpression.Constant { Value: not float and not double } constant
                || !SemanticConstants.TryInt64(constant, out var raw))
            {
                return false;
            }

            if (width == 32)
            {
                if (raw == 0)
                {
                    decoded = 0f;
                    return true;
                }

                if ((ulong)raw > uint.MaxValue && raw < int.MinValue)
                {
                    return false;
                }

                var bits = unchecked((int)(uint)raw);
                var f = System.BitConverter.Int32BitsToSingle(bits);
                if (!float.IsFinite(f) || float.IsSubnormal(f))
                {
                    return false;
                }

                decoded = f;
                return true;
            }

            if (width == 64)
            {
                if (raw == 0)
                {
                    decoded = 0d;
                    return true;
                }

                var d = System.BitConverter.Int64BitsToDouble(raw);
                if (!double.IsFinite(d) || double.IsSubnormal(d))
                {
                    return false;
                }

                decoded = d;
                return true;
            }

            return false;
        }

        static void CollectLocalConsumerExpectations(
            SemanticStatement stmt,
            TypeConstraint methodReturnType,
            TypeKey context,
            IInstanceFieldLookup? fields,
            Action<SemanticExpression, int?> expect)
        {
            var matched = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
            void Mark(SemanticExpression operand, int? width)
            {
                if (operand is SemanticExpression.Local)
                {
                    matched.Add(operand);
                    expect(operand, width);
                }
            }

            switch (stmt)
            {
                case SemanticStatement.Assign assign:
                    if (assign.Target is SemanticExpression.Local targetLoc)
                    {
                        matched.Add(targetLoc);
                        if (FloatWidth(targetLoc.Type) is { } tw)
                        {
                            Mark(assign.Value, tw);
                        }
                    }
                    else
                    {
                        Mark(assign.Value, FloatWidth(assign.Target.Type));
                    }

                    break;
                case SemanticStatement.Return { Value: { } retVal }:
                    Mark(retVal, FloatWidth(methodReturnType));
                    break;
            }

            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                switch (expr)
                {
                    case SemanticExpression.Call call:
                        for (var i = 0; i < call.Arguments.Length; i++)
                        {
                            var pw = !call.ParameterTypes.IsDefault && i < call.ParameterTypes.Length
                                ? FloatWidth(call.ParameterTypes[i])
                                : null;
                            Mark(call.Arguments[i], pw);
                        }

                        break;
                    case SemanticExpression.NewObject created:
                        int? uniformFloatStructWidth = null;
                        if ((created.ParameterTypes.IsDefault || created.ParameterTypes.Length < created.Arguments.Length)
                            && fields?.ValueTypeInstanceFields(created.ObjectType, context) is { Length: > 0 } structFields
                            && structFields.Length == created.Arguments.Length
                            && structFields.All(f => FloatWidth(f.Type) is not null)
                            && structFields.Select(f => FloatWidth(f.Type)!.Value).Distinct().Count() == 1)
                        {
                            uniformFloatStructWidth = FloatWidth(structFields[0].Type);
                        }

                        for (var i = 0; i < created.Arguments.Length; i++)
                        {
                            int? pw = !created.ParameterTypes.IsDefault && i < created.ParameterTypes.Length
                                ? FloatWidth(created.ParameterTypes[i])
                                : null;
                            if (pw is null && !created.Members.IsDefault && i < created.Members.Length
                                && fields?.ValueTypeInstanceFields(created.ObjectType, context) is { Length: > 0 } initFields)
                            {
                                var memberName = created.Members[i].Name;
                                var matchedField = initFields.FirstOrDefault(f => f.Key.Name == memberName);
                                if (matchedField.Type is not null)
                                {
                                    pw = FloatWidth(matchedField.Type);
                                }
                            }

                            pw ??= uniformFloatStructWidth;
                            Mark(created.Arguments[i], pw);
                        }

                        break;
                    case SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" or "compare.f" } fpBin:
                        var bw = FloatWidth(fpBin.Type) ?? FloatWidth(fpBin.Left.Type) ?? FloatWidth(fpBin.Right.Type);
                        Mark(fpBin.Left, bw);
                        Mark(fpBin.Right, bw);
                        break;
                    case SemanticExpression.Unary { Operator: "-" or "neg.f" or "abs.f" } fpUn:
                        Mark(fpUn.Operand, FloatWidth(fpUn.Type));
                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var tArm, var fArm] } sel:
                        var sw = FloatWidth(sel.Type);
                        if (sw is not null)
                        {
                            Mark(tArm, sw);
                            Mark(fArm, sw);
                        }

                        break;
                }
            }

            // 任何未落在明确浮点槽位上的读取都保守标 null，避免误改非浮点局部。
            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.Local loc && !matched.Contains(loc))
                {
                    expect(loc, null);
                }
            }
        }
    }

    /// <summary>读标志的整数指令：操作数里的浮点按位型读。浮点比较（<c>compare.f</c> / <c>arm64.fcmp</c>）不在此列。</summary>
    private static SemanticExpression? FlagConsumer(SemanticExpression expression, OperandFacts parameters)
    {
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "compare" } compare:
                return IntegerComparison(compare, parameters, direct: true);

            case SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
                when name.StartsWith("arm64.nzcv.", StringComparison.Ordinal)
                    || name is "arm64.cmp" or "arm64.cmn" or "arm64.tst" or "arm64.tbz" or "arm64.tbnz":
            {
                var builder = intrinsic.Arguments.ToBuilder();
                var changed = false;
                // tbz / tbnz 的第二个实参是位号，不是被测的值。
                var count = name is "arm64.tbz" or "arm64.tbnz" ? Math.Min(1, builder.Count) : builder.Count;
                for (var index = 0; index < count; index++)
                {
                    var operand = IntegerOperand(builder[index], parameters, direct: true);
                    if (!ReferenceEquals(operand, builder[index]))
                    {
                        builder[index] = operand;
                        changed = true;
                    }
                }

                return changed ? intrinsic with { Arguments = builder.ToImmutable() } : null;
            }

            default:
                return null;
        }
    }

    /// <summary>
    /// 整数指令的一个操作数：浮点值本身（<paramref name="direct"/>，被整数比较 / 测位）或整数位运算（~ &amp; | ^ 移位）里的浮点操作数换成位型。
    /// 位运算的结果是同宽的整数。
    /// </summary>
    private static SemanticExpression IntegerOperand(
        SemanticExpression operand,
        OperandFacts parameters,
        bool direct)
    {
        // 位运算结点本身不是浮点值，不管它被带成了什么型（`~x` 跟着 x 定成了 float）：往里改它的操作数。
        if (!IsBitOperation(operand) && FloatWidth(operand, parameters) is { } width)
        {
            return direct && operand is not SemanticExpression.Constant ? Bits(operand, width) : operand;
        }

        switch (operand)
        {
            case SemanticExpression.Unary { Operator: "~" } complement:
            {
                var inner = BitOperand(complement.Operand, parameters);
                var result = IntegerResult(complement.Type, inner.Type);
                return ReferenceEquals(inner, complement.Operand) && ReferenceEquals(result, complement.Type)
                    ? operand
                    : complement with { Operand = inner, Type = result };
            }

            case SemanticExpression.Binary { Operator: "&" or "|" or "^" } logical:
            {
                var left = BitOperand(logical.Left, parameters);
                var right = BitOperand(logical.Right, parameters);
                var widthSource = left is SemanticExpression.Constant ? right.Type : left.Type;
                left = FloatConstantBits(left, widthSource);
                right = FloatConstantBits(right, widthSource);
                var result = left.Type is TypeConstraint.Integer li && right.Type is TypeConstraint.Integer ri && li.Width == ri.Width
                    ? IntegerResult(logical.Type, widthSource)
                    : logical.Type;
                if (ReferenceEquals(left, logical.Left) && ReferenceEquals(right, logical.Right) && ReferenceEquals(result, logical.Type))
                {
                    return operand;
                }

                // `orn w8, wzr, w8`（mvn 的另一种写法）降成 `0 | ~w8`：位型上或 0 就是它本身。
                if (logical.Operator == "|" && IsZero(left) && right.Type is TypeConstraint.Integer && result == right.Type)
                {
                    return right;
                }

                if (logical.Operator == "|" && IsZero(right) && left.Type is TypeConstraint.Integer && result == left.Type)
                {
                    return left;
                }

                return logical with { Left = left, Right = right, Type = result };
            }

            case SemanticExpression.Binary { Operator: "<<" or ">>" or ">>u" } shift:
            {
                var left = BitOperand(shift.Left, parameters);
                var result = IntegerResult(shift.Type, left.Type);
                return ReferenceEquals(left, shift.Left) && ReferenceEquals(result, shift.Type)
                    ? operand
                    : shift with { Left = left, Type = result };
            }

            default:
                return operand;
        }
    }

    /// <summary>整数位运算的操作数：浮点值换成位型，嵌套的位运算照样往里改。</summary>
    private static SemanticExpression BitOperand(SemanticExpression operand, OperandFacts parameters)
    {
        if (!IsBitOperation(operand) && FloatWidth(operand, parameters) is { } width && operand is not SemanticExpression.Constant)
        {
            return Bits(operand, width);
        }

        // HFA 聚合值（含形参、局部、字段、调用、或向量算术二元表达式如 `velocity * num4`）：
        // 整数指令经 `fmov w8, s0` 读到的是首个成员那一条 lane（第二条 lane 降层时已写成 `compound_part(value, 1)`）。
        if (operand is not SemanticExpression.Constant
            && operand.Type is TypeConstraint.ManagedValue whole
            && FloatWidth(whole) is null
            && parameters.Abi?.Classify(whole) is { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: var element })
        {
            var laneWidth = element == Aapcs64TypeKind.Float32 ? 32 : 64;
            var lane = new SemanticExpression.RuntimeIntrinsic(
                "load.compound_part",
                [operand, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, operand.Evidence), operand.Evidence)],
                new TypeConstraint.Float(laneWidth, operand.Evidence),
                operand.Evidence);
            return Bits(lane, laneWidth);
        }

        return IntegerOperand(operand, parameters, direct: false);
    }

    /// <summary>
    /// 关系运算（条件码折叠之后）：一侧是整数常数，另一侧是含浮点操作数的整数位运算——按位运算没有浮点的版本，比的是位型。
    /// </summary>
    private static SemanticExpression? Relation(SemanticExpression expression, OperandFacts parameters)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" } relation)
        {
            return null;
        }

        return IsIntegerConstant(relation.Right) && IsBitOperation(relation.Left)
            || IsIntegerConstant(relation.Left) && IsBitOperation(relation.Right)
                ? IntegerComparison(relation, parameters, direct: false)
                : null;
    }

    // 寄存器拆分可能只纠正了数据操作数。即使子树保持不变，比较两侧仍须统一解释零值。
    private static SemanticExpression? IntegerComparison(SemanticExpression.Binary comparison, OperandFacts parameters, bool direct)
    {
        var left = IntegerOperand(comparison.Left, parameters, direct);
        var right = IntegerOperand(comparison.Right, parameters, direct);
        if (IsBitOperation(comparison.Left))
        {
            right = IntegerZero(right, left.Type);
        }

        if (IsBitOperation(comparison.Right))
        {
            left = IntegerZero(left, right.Type);
        }

        return ReferenceEquals(left, comparison.Left) && ReferenceEquals(right, comparison.Right)
            ? null
            : comparison with { Left = left, Right = right };
    }

    private static bool IsBitOperation(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "~" }
            or SemanticExpression.Binary { Operator: "&" or "|" or "^" or "<<" or ">>" or ">>u" };

    /// <summary>
    /// 同一个寄存器先前装过引用，常数 0 可能被带成 <c>null</c>。和整数位运算比时它就是全 0 的位型。
    /// </summary>
    private static bool IsIntegerConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Type: TypeConstraint.Integer or TypeConstraint.Enum } constant
            && SemanticConstants.TryInt64(constant, out _)
        || expression is SemanticExpression.Constant { Type: TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.Unknown } zero
            && NullTestFacts.IsNull(zero);

    /// <summary>被比较的常数：0 / null 写成与位运算同宽的整数 0，别的整数常数原样。</summary>
    private static SemanticExpression IntegerZero(SemanticExpression constant, TypeConstraint operand) =>
        constant is SemanticExpression.Constant { Type: TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.Unknown } zero
        && NullTestFacts.IsNull(zero)
        && operand is TypeConstraint.Integer { Width: 32 or 64 } integer
            ? new SemanticExpression.Constant(0L, new TypeConstraint.Integer(integer.Width, integer.Signedness, zero.Evidence), zero.Evidence)
            : constant;

    /// <summary>
    /// IEEE 754 的位型谓词（E 是指数掩码 0x7F800000 / 0x7FF0000000000000，M 是去符号位掩码 0x7FFFFFFF / 0x7FFF…F）：
    /// <c>(~b &amp; E) != 0</c>、<c>(b &amp; E) != E</c>、<c>(b &amp; M) &lt; E</c> 是 IsFinite；<c>(b &amp; M) &gt; E</c> 是 IsNaN；<c>(b &amp; M) == E</c> 是 IsInfinity。
    /// 取反的比较是否定。M 位与之后的值非负，有无符号比较一样。
    /// </summary>
    private static SemanticExpression? Predicate(
        SemanticExpression expression,
        IMethodDeclarationLookup? methods,
        TypeKey singleType,
        TypeKey doubleType,
        Func<SemanticExpression.Local, (SemanticExpression Value, int Width)?> resolve,
        out int? consumedLocal)
    {
        consumedLocal = null;
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" } relation)
        {
            return null;
        }

        (SemanticExpression? masked, SemanticExpression? constantSide, string op) = SemanticConstants.TryInt64(relation.Right, out _)
            ? (relation.Left, relation.Right, relation.Operator)
            : SemanticConstants.TryInt64(relation.Left, out _)
                ? (relation.Right, relation.Left, Mirror(relation.Operator))
                : (null, null, relation.Operator);
        while (masked is SemanticExpression.Unary { Operator: "unsigned_view" or "signed_view" or "cast" or "zero_extend" or "sign_extend" or "truncate",
            Type: TypeConstraint.Integer outer, Operand: { Type: TypeConstraint.Integer inner } unwrappedMask }
            && outer.Width == inner.Width)
        {
            masked = unwrappedMask;
        }

        if (masked is not SemanticExpression.Binary { Operator: "&" } masking
            || constantSide is null
            || !SemanticConstants.TryInt64(constantSide, out var compared))
        {
            return null;
        }

        var (maskSide, valueSide) = SemanticConstants.TryInt64(masking.Right, out _) ? (masking.Right, masking.Left) : (masking.Left, masking.Right);
        if (!SemanticConstants.TryInt64(maskSide, out var mask))
        {
            return null;
        }

        var complemented = false;
        if (valueSide is SemanticExpression.Unary { Operator: "~", Operand: var complementedOperand })
        {
            complemented = true;
            valueSide = complementedOperand;
        }

        while (valueSide is SemanticExpression.Unary { Operator: "unsigned_view" or "signed_view",
            Type: TypeConstraint.Integer outerView, Operand: { Type: TypeConstraint.Integer innerView } unwrappedVal }
            && outerView.Width == innerView.Width)
        {
            valueSide = unwrappedVal;
        }

        if (valueSide.Type is not TypeConstraint.Integer { Width: 32 or 64 } integer
            || masking.Type is not TypeConstraint.Integer result || result.Width != integer.Width
            || maskSide.Type is not TypeConstraint.Integer maskType || maskType.Width != integer.Width
            || constantSide.Type is not TypeConstraint.Integer constantType || constantType.Width != integer.Width)
        {
            return null;
        }

        var width = integer.Width;
        var exponent = width == 32 ? 0x7F800000L : 0x7FF0000000000000L;
        var magnitude = width == 32 ? 0x7FFFFFFFL : 0x7FFFFFFFFFFFFFFFL;
        mask = SemanticConstants.LowBits(mask, width, signExtend: false);
        compared = SemanticConstants.LowBits(compared, width, signExtend: false);
        string? predicate = null;
        var negated = false;
        if (complemented && mask == exponent && compared == 0 && op is "==" or "!=")
        {
            predicate = "IsFinite";
            negated = op == "==";
        }
        else if (!complemented && mask == exponent && compared == exponent && op is "==" or "!=")
        {
            predicate = "IsFinite";
            negated = op == "==";
        }
        else if (!complemented && mask == magnitude && compared == exponent)
        {
            (predicate, negated) = op switch
            {
                "<" or "<u" => ("IsFinite", false),
                ">=" or ">=u" => ("IsFinite", true),
                ">" or ">u" => ("IsNaN", false),
                "<=" or "<=u" => ("IsNaN", true),
                "==" => ("IsInfinity", false),
                "!=" => ("IsInfinity", true),
                _ => ((string?)null, false)
            };
        }

        if (predicate is null)
        {
            return null;
        }

        var saved = valueSide as SemanticExpression.Local;
        var bits = saved is null ? BitsOf(valueSide) : resolve(saved);
        if (bits is not var (value, sourceWidth) || sourceWidth != width)
        {
            return null;
        }

        var owner = width == 32 ? singleType : doubleType;
        var floatType = new TypeConstraint.Float(width, relation.Evidence);
        var boolean = new TypeConstraint.Integer(1, Signedness.Unsigned, relation.Evidence);
        SemanticExpression? call = Declared(methods, owner, predicate, floatType)
            ? StaticCall(owner, predicate, value, floatType, boolean, relation.Evidence)
            : predicate == "IsFinite" && IsValueRead(value)
                && Declared(methods, owner, "IsNaN", floatType) && Declared(methods, owner, "IsInfinity", floatType)
                ? new SemanticExpression.Unary(
                    "!",
                    new SemanticExpression.Binary(
                        "||",
                        StaticCall(owner, "IsNaN", value, floatType, boolean, relation.Evidence),
                        StaticCall(owner, "IsInfinity", value, floatType, boolean, relation.Evidence),
                        boolean,
                        relation.Evidence),
                    boolean,
                    relation.Evidence)
                : null;
        if (call is null)
        {
            return null;
        }

        consumedLocal = saved?.Id;
        return negated ? new SemanticExpression.Unary("!", call, boolean, relation.Evidence) : call;
    }

    /// <summary>剩下的位型：<c>BitConverter.SingleToInt32Bits(x)</c> / <c>DoubleToInt64Bits(x)</c>，本游戏声明了才写。</summary>
    private static SemanticExpression? Spelled(SemanticExpression expression, IMethodDeclarationLookup? methods, TypeKey bitConverterType)
    {
        if (expression is not SemanticExpression.Unary { Operator: BitCast } cast || BitsOf(cast) is not var (value, width))
        {
            return null;
        }

        var name = width == 32 ? "SingleToInt32Bits" : "DoubleToInt64Bits";
        var floatType = new TypeConstraint.Float(width, cast.Evidence);
        return Declared(methods, bitConverterType, name, floatType)
            ? StaticCall(bitConverterType, name, value, floatType, new TypeConstraint.Integer(width, Signedness.Signed, cast.Evidence), cast.Evidence)
            : null;
    }

    private static bool Declared(IMethodDeclarationLookup? methods, TypeKey owner, string name, TypeConstraint parameter) =>
        methods is null || methods.DeclaresMethod(owner, name, true, [parameter]);

    private static SemanticExpression.Call StaticCall(
        TypeKey owner,
        string name,
        SemanticExpression argument,
        TypeConstraint parameter,
        TypeConstraint result,
        EvidenceSet evidence) =>
        new(new MethodKey(owner, name), name, null, [argument], CallDispatch.Direct, result, evidence, [parameter]);

    /// <summary>位型结点（<c>bit_cast</c> 或已经写成的 BitConverter 调用）的浮点操作数与宽度。</summary>
    private static (SemanticExpression Value, int Width)? BitsOf(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Unary { Operator: BitCast, Operand: var operand, Type: TypeConstraint.Integer { Width: 32 or 64 } target }
                when FloatWidth(operand, null) == target.Width => (operand, target.Width),
            SemanticExpression.Call
            {
                Method: { Name: "SingleToInt32Bits" or "DoubleToInt64Bits", DeclaringType: { Namespace: "System", Name: "BitConverter" } } method,
                Receiver: null,
                Type: TypeConstraint.Integer integer,
                Arguments: [var argument]
            } when integer.Width == (method.Name == "SingleToInt32Bits" ? 32 : 64)
                && FloatWidth(argument, null) == integer.Width => (argument, integer.Width),
            _ => null
        };

    private static SemanticExpression Bits(SemanticExpression value, int width) =>
        new SemanticExpression.Unary(BitCast, value, new TypeConstraint.Integer(width, Signedness.Signed, value.Evidence), value.Evidence);

    /// <summary>
    /// 已生成的 <c>bit_cast(hfa)</c>（如 <c>~bit_cast(velocity * num4)</c>）：HFA 的整数位视图读的是其 0 号标量浮点通道（如 <c>.x</c>），
    /// 投影到首字段后使 IEEE 谓词折叠（<c>IsNaN || IsInfinity</c>）与 <c>BitConverter</c> 拼写都能接住。
    /// </summary>
    private static SemanticExpression? NormalizeHfaBitCast(
        SemanticExpression expression,
        OperandFacts parameters,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (expression is not SemanticExpression.Unary { Operator: BitCast, Operand: var operand, Type: TypeConstraint.Integer { Width: (32 or 64) and var targetBits } } cast
            || operand.Type is not TypeConstraint.ManagedValue whole
            || FloatWidth(whole) is not null
            || parameters.Abi?.Classify(whole) is not { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: var element })
        {
            return null;
        }

        var laneBits = element == Aapcs64TypeKind.Float32 ? 32 : 64;
        if (laneBits != targetBits)
        {
            return null;
        }

        var projected = ProjectHfaLeadingFloat(operand, whole.Type, laneBits, lookup, context, cast.Evidence);
        return cast with { Operand = projected };
    }

    /// <summary>
    /// 浮点槽位（如 <c>new Vector4(float, float, float, float)</c> 或实参类型为 <c>float</c> 的调用）收到
    /// <c>truncate(bit_cast(center))</c> / <c>bit_cast(x)</c>：这是寄存器保存/恢复的 <c>fmov w, s; fmov s, w</c> 往返，
    /// 直接消去按位重解释还原为 <c>center.x</c> / <c>x</c>，既消除 <c>Il2CppIntrinsics.Unary("bit_cast")</c> 又避免把 IEEE 位型误当整数转浮点。
    /// </summary>
    private static SemanticExpression? UnwrapFloatSlotBitCastRoundtrip(
        SemanticExpression expression,
        OperandFacts parameters,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        switch (expression)
        {
            case SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: false } created:
            {
                int? uniformBits = null;
                if ((created.ParameterTypes.IsDefault || created.ParameterTypes.Length < created.Arguments.Length)
                    && lookup?.ValueTypeInstanceFields(created.ObjectType, context) is { Length: > 0 } structFields
                    && structFields.Length == created.Arguments.Length
                    && structFields.All(f => FloatWidth(f.Type) is not null)
                    && structFields.Select(f => FloatWidth(f.Type)!.Value).Distinct().Count() == 1)
                {
                    uniformBits = FloatWidth(structFields[0].Type);
                }

                ImmutableArray<SemanticExpression>.Builder? builder = null;
                for (var i = 0; i < created.Arguments.Length; i++)
                {
                    var expectedBits = !created.ParameterTypes.IsDefault && i < created.ParameterTypes.Length
                        ? FloatWidth(created.ParameterTypes[i])
                        : uniformBits;
                    if (expectedBits is { } bits
                        && TryUnwrapFloatBitCastRoundtrip(created.Arguments[i], bits, parameters, lookup, context) is { } restored)
                    {
                        (builder ??= created.Arguments.ToBuilder())[i] = restored;
                    }
                }

                return builder is not null ? created with { Arguments = builder.ToImmutable() } : null;
            }

            case SemanticExpression.Call { Arguments.IsDefaultOrEmpty: false, ParameterTypes.IsDefaultOrEmpty: false } call:
            {
                ImmutableArray<SemanticExpression>.Builder? builder = null;
                for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                {
                    if (FloatWidth(call.ParameterTypes[i]) is { } bits
                        && TryUnwrapFloatBitCastRoundtrip(call.Arguments[i], bits, parameters, lookup, context) is { } restored)
                    {
                        (builder ??= call.Arguments.ToBuilder())[i] = restored;
                    }
                }

                return builder is not null ? call with { Arguments = builder.ToImmutable() } : null;
            }

            case SemanticExpression.Unary { Operator: BitCast, Operand: var directSource } directBitCast
                when FloatWidth(directBitCast.Type) is { } directBits
                     && TryUnwrapFloatBitCastRoundtrip(directBitCast, directBits, parameters, lookup, context) is { } directRestored:
                return directRestored;

            case SemanticExpression.Unary { Operator: "cast" or "-" or "neg.f" or "abs.f", Operand: var unaryOp } floatUnary
                when FloatWidth(floatUnary.Type) is { } unaryBits
                     && TryUnwrapFloatBitCastRoundtrip(unaryOp, unaryBits, parameters, lookup, context) is { } unaryRestored:
                return floatUnary.Operator == "cast" && FloatWidth(unaryRestored, parameters) == unaryBits
                    ? unaryRestored
                    : floatUnary with { Operand = unaryRestored };

            case SemanticExpression.Binary binary
                when ResolveFloatBinarySlotWidth(binary, parameters) is { } binaryBits:
            {
                var leftRestored = TryUnwrapFloatBitCastRoundtrip(binary.Left, binaryBits, parameters, lookup, context);
                var rightRestored = TryUnwrapFloatBitCastRoundtrip(binary.Right, binaryBits, parameters, lookup, context);
                return leftRestored is not null || rightRestored is not null
                    ? binary with { Left = leftRestored ?? binary.Left, Right = rightRestored ?? binary.Right }
                    : null;
            }

            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond, var armTrue, var armFalse] } select
                when FloatWidth(select.Type) is { } selectBits:
            {
                var trueRestored = TryUnwrapFloatBitCastRoundtrip(armTrue, selectBits, parameters, lookup, context);
                var falseRestored = TryUnwrapFloatBitCastRoundtrip(armFalse, selectBits, parameters, lookup, context);
                return trueRestored is not null || falseRestored is not null
                    ? select with { Arguments = [cond, trueRestored ?? armTrue, falseRestored ?? armFalse] }
                    : null;
            }

            case SemanticExpression.NewArray { HasInitializer: true, Elements.IsDefaultOrEmpty: false } array
                when (array.ElementType.FullName switch
                {
                    "System.Single" or "float" => 32,
                    "System.Double" or "double" => 64,
                    _ => (int?)null
                }) is { } elemBits:
            {
                ImmutableArray<SemanticExpression>.Builder? builder = null;
                for (var i = 0; i < array.Elements.Length; i++)
                {
                    if (TryUnwrapFloatBitCastRoundtrip(array.Elements[i], elemBits, parameters, lookup, context) is { } restored)
                    {
                        (builder ??= array.Elements.ToBuilder())[i] = restored;
                    }
                }

                return builder is not null ? array with { Elements = builder.ToImmutable() } : null;
            }

            default:
                return null;
        }
    }

    private static int? ResolveFloatBinarySlotWidth(SemanticExpression.Binary binary, OperandFacts parameters)
    {
        if (binary.Operator is "+f" or "-f" or "*f" or "/f" or "compare.f")
        {
            return FloatWidth(binary.Type)
                ?? (binary.Left is not SemanticExpression.Constant ? FloatWidth(binary.Left, parameters) : null)
                ?? (binary.Right is not SemanticExpression.Constant ? FloatWidth(binary.Right, parameters) : null);
        }

        if (binary.Operator is "+" or "-" or "*" or "/" && FloatWidth(binary.Type) is { } arithBits)
        {
            return arithBits;
        }

        if (binary.Operator is "==" or "!=" or "<" or "<=" or ">" or ">=")
        {
            if (binary.Left is not SemanticExpression.Constant && FloatWidth(binary.Left, parameters) is { } lw)
            {
                return lw;
            }

            if (binary.Right is not SemanticExpression.Constant && FloatWidth(binary.Right, parameters) is { } rw)
            {
                return rw;
            }
        }

        return null;
    }

    private static SemanticExpression? TryUnwrapFloatBitCastRoundtrip(
        SemanticExpression arg,
        int expectedFloatBits,
        OperandFacts parameters,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        var cur = arg;
        for (var depth = 0; depth < 4; depth++)
        {
            if (cur is SemanticExpression.Unary { Operator: "truncate" or "cast" or "zero_extend" or "copy", Operand: var inner }
                && (cur.Type is TypeConstraint.Integer or TypeConstraint.Unknown || FloatWidth(cur.Type) == expectedFloatBits))
            {
                cur = inner;
                continue;
            }

            break;
        }

        if (cur is not SemanticExpression.Unary { Operator: BitCast, Operand: var source })
        {
            return null;
        }

        if (FloatWidth(source, parameters) == expectedFloatBits)
        {
            return source;
        }

        if (source.Type is TypeConstraint.ManagedValue whole
            && FloatWidth(whole) is null
            && parameters.Abi?.Classify(whole) is { IsHomogeneousFloatingAggregate: true, HomogeneousElementKind: var element }
            && (element == Aapcs64TypeKind.Float32 ? 32 : 64) == expectedFloatBits)
        {
            return ProjectHfaLeadingFloat(source, whole.Type, expectedFloatBits, lookup, context, arg.Evidence);
        }

        return null;
    }

    private static SemanticExpression ProjectHfaLeadingFloat(
        SemanticExpression hfa,
        TypeKey owner,
        int laneBits,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (lookup?.ValueTypeInstanceFields(owner, context) is { IsDefaultOrEmpty: false } fields)
        {
            foreach (var field in fields)
            {
                if (field.Offset == 0 && FloatWidth(field.Type) == laneBits)
                {
                    return new SemanticExpression.Field(field.Key, hfa, false, field.Type, evidence);
                }
            }
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "load.compound_part",
            [hfa, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
            new TypeConstraint.Float(laneBits, evidence),
            evidence);
    }

    /// <summary>
    /// 值的浮点宽度：定成 float / double（或 System.Single / Double 值类型）的出现；形参的出现定型不对时按声明。
    /// 常数不算——它就是那个位型，见 <see cref="FloatConstantBits"/>。
    /// </summary>
    private static int? FloatWidth(SemanticExpression expression, OperandFacts? parameters) =>
        FloatWidth(expression.Type)
        ?? (expression is SemanticExpression.Parameter parameter
            && parameters is not null
            && parameters.Declared.TryGetValue(parameter.Index, out var declared)
                ? FloatWidth(declared)
                : null);

    private static int? FloatWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: 32 or 64 } single => single.Width,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single", Arguments.Length: 0 } } => 32,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double", Arguments.Length: 0 } } => 64,
        _ => null
    };

    /// <summary>位运算另一侧的常数若已被读成浮点（另一侧是 float 时 <c>0x7F800000</c> 曾被写成 +Inf），换回它的位型。</summary>
    private static SemanticExpression FloatConstantBits(SemanticExpression expression, TypeConstraint widthSource)
    {
        if (expression is not SemanticExpression.Constant { Value: var raw } constant
            || widthSource is not TypeConstraint.Integer { Width: 32 or 64 } integer)
        {
            return expression;
        }

        // 被读成浮点的按位掩码立即数：非有限值（0x7F800000/NaN）、次正规数（0x007FFFFF 尾数掩码）、
        // 负零（0x80000000 符号位掩码）或非整数小数均是 IEEE 位型而非整数小常量。
        long? bits = raw switch
        {
            float single when integer.Width == 32
                && (!float.IsFinite(single)
                    || float.IsSubnormal(single)
                    || System.BitConverter.SingleToInt32Bits(single) == unchecked((int)0x80000000)
                    || single != MathF.Truncate(single))
                => System.BitConverter.SingleToInt32Bits(single),
            double real when integer.Width == 64
                && (!double.IsFinite(real)
                    || double.IsSubnormal(real)
                    || System.BitConverter.DoubleToInt64Bits(real) == unchecked((long)0x8000000000000000)
                    || real != Math.Truncate(real))
                => System.BitConverter.DoubleToInt64Bits(real),
            _ => null
        };
        return bits is { } word
            ? new SemanticExpression.Constant(word, new TypeConstraint.Integer(integer.Width, Signedness.Unsigned, constant.Evidence), constant.Evidence)
            : expression;
    }

    /// <summary>位运算的结果是操作数那么宽的整数：原来的定型（被浮点操作数带成 float / object）对不上宽度就换掉。</summary>
    private static TypeConstraint IntegerResult(TypeConstraint current, TypeConstraint operand)
    {
        if (operand is not TypeConstraint.Integer { Width: 32 or 64 } source
            || current is TypeConstraint.Enum or TypeConstraint.ManagedValue or TypeConstraint.Integer)
        {
            return current;
        }

        return new TypeConstraint.Integer(source.Width, source.Signedness, current.Evidence);
    }

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var value) && value == 0;

    /// <summary>
    /// SIMD 向量寄存器的打包值（<c>arm64.lane_splat</c>、<c>arm64.dup</c>、<c>insert.compound_part</c>、<c>load.compound</c> 等）
    /// 在降层阶段常按寄存器宽度暂挂 <c>f64</c>/<c>f128</c>，并非标量 IEEE-754 浮点。
    /// </summary>
    private static bool IsPackedSimdVector(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> localDefs, int depth = 0)
    {
        if (depth > 4)
        {
            return false;
        }

        return expression switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup" or "insert.compound_part" or "load.compound" } => true,
            SemanticExpression.Local local when localDefs.TryGetValue(local.Id, out var def) => IsPackedSimdVector(def, localDefs, depth + 1),
            _ => false
        };
    }

    /// <summary>形参的声明类型（出现上的定型可能被寄存器复用带偏）与 ABI 分类（HFA 形参按成员占 v 寄存器）。</summary>
    private sealed record OperandFacts(IReadOnlyDictionary<int, TypeConstraint> Declared, IAbiLayoutClassifier? Abi);

    private static string Mirror(string op) => op switch
    {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        "<u" => ">u",
        "<=u" => ">=u",
        ">u" => "<u",
        ">=u" => "<=u",
        _ => op
    };
}
