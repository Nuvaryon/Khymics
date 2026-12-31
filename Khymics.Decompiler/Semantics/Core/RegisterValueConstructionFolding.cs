using System.Collections.Immutable;
using System.Numerics;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RegisterValueConstructionFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 不超过 8 字节、字段全是整数的值类型（Color32）在通用寄存器里按位拼出来：
/// <c>((g &amp; 255) &lt;&lt; 8 | b &lt;&lt; 16) &amp; -256 | r &amp; 255 | -16777216</c>（bfi / orr / and 降层后的样子），
/// 写进那种类型的位置（<c>colors32[i] = …</c>，int → Color32 C# 编不过）。逐位跟踪：每一位是常数，或是某颗值的第几位；
/// 每个字段的位都来自同一颗值的一段连续的位（或全是常数）时，写成按字段的构造
/// <c>new Color32((byte)r, (byte)g, (byte)b, 255)</c>。<see cref="RegisterValueFieldShiftFolding"/> 是反方向（从寄存器里取字段）。
/// 只认按字段一一对应的唯一构造（形参个数、类型与字段逐个相同）；对不上就不动。
/// </summary>
public static class RegisterValueConstructionFolding
{
    private const int Bits = 64;

    /// <summary>一位的来历：常数 0 / 1，或第 <see cref="Atom"/> 颗值的第 <see cref="Index"/> 位。</summary>
    private readonly record struct BitSource(int Kind, int Atom, int Index)
    {
        public const int Zero = 0;
        public const int One = 1;
        public const int FromAtom = 2;

        /// <summary>
        /// 说不清的一位：比寄存器窄的那次字段读之上的位（可能是零扩展，也可能是一次宽读带进来的相邻字段），
        /// 有符号窄值宽度以上的位。落进字段就不收；被掩码清掉、被别的位盖掉才不碍事。
        /// </summary>
        public const int Opaque = 3;

        public static BitSource Constant(bool one) => new(one ? One : Zero, -1, -1);
    }

    /// <summary>
    /// 拆位时整颗当一颗值的那些子表达式（<see cref="BitSource.Atom"/> 是它在表里的位置），连同拆位用的定义表与位宽口径：
    /// 取字段时要再往一颗值的定义里看（它是另一颗两寄存器值的寄存器字、是在两个字里选出来的）就按同一份表拆。
    /// </summary>
    private sealed class Atoms(IReadOnlyDictionary<int, SemanticExpression> definitions, Func<TypeConstraint, int>? wordBits) : List<SemanticExpression>
    {
        /// <summary>用处视角的定义表：顺着它看穿的局部，定义式在用处重算还是同一颗值。</summary>
        public IReadOnlyDictionary<int, SemanticExpression> Definitions { get; } = definitions;

        public Func<TypeConstraint, int>? WordBits { get; } = wordBits;

        // Reconstructing a register copy needs physical provenance before scalar range narrowing.
        public bool TrackPhysicalBits { get; init; }

        /// <summary>
        /// 只认小结构体原子的位宽（单寄存器拼值的路径用，见 SmallValueBits）：两格路径里别的 wordBits 规矩（布尔一位、拆不开的值与掩码相与当说不清的位）不跟着打开——
        /// 单寄存器里 `x0 & 掩码`（x0 还没定型）整颗当一颗原子取首字段，打开那条之后成了说不清的位，整次构造失败（Mirror ChangeOwnerMessage 的 netId）。
        /// </summary>
        public Func<TypeConstraint, int>? StructBits { get; init; }

        /// <summary>
        /// HFA 值类型在通用寄存器位运算里按低 32 位首字段（<c>fmov w, s0</c>）拆位：如 <c>v0:val Vector3 | (v0.z &lt;&lt; 32)</c>
        /// 打包成 <c>Vector2(v0.x, v0.z)</c>。非 HFA 或无 32 位浮点首字段返回 null。
        /// </summary>
        public Func<SemanticExpression, SemanticExpression?>? HfaFirstFloatField { get; init; }

        /// <summary>方法内每个局部的全部赋值定义（用于多定义局部的严格无符号上界区间推导，如 <c>(byteA * byteB) / 255 &lt;= 255</c>）。</summary>
        public IReadOnlyDictionary<int, Dictionary<int, List<SemanticExpression>>>? MultiDefs { get; init; }

        /// <summary>被取址（ref/out/&amp;）的局部集合：绝不对其假设值域上界。</summary>
        public IReadOnlySet<int>? AddressTakenLocals { get; init; }

        public SemanticExpression Defined(SemanticExpression atom) =>
            atom is SemanticExpression.Local local && Definitions.TryGetValue(local.Id, out var defined) ? defined : atom;
    }

    /// <summary>选择套选择时往里看的层数（每层两臂各取一次）。</summary>
    private const int MaxChoiceDepth = 6;

    public static RegisterValueConstructionFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is not IConstructorSignatureLookup constructors)
        {
            return new RegisterValueConstructionFoldingResult(method, 0);
        }

        var pointerBytes = method.Abi.PointerSize == 4
            ? 4
            : SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        return ApplyCore(method, lookup, constructors, pointerBytes);
    }

    private static RegisterValueConstructionFoldingResult ApplyCore(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IConstructorSignatureLookup constructors,
        int pointerBytes)
    {
        var context = method.Method.DeclaringType;
        var folded = 0;
        method = NarrowLowLaneWords(method, lookup, context, pointerBytes);
        method = LiftPackedStructInductionVariables(method, lookup, constructors, context, pointerBytes, ref folded);
        var floatBitLocals = CollectFloatBitPatternLocals(method);
        var retypedFloatLocals = new HashSet<int>();
        var definitions = SemanticDefinitions.Collect(method);
        var multiDefs = CollectMultiBlockDefs(method);
        var addressTaken = SemanticMethodWalk.CollectAddressTakenLocals(method);
        var localReadCounts = CountLocalReads(method);
        // 看穿局部的定义（拆位、认整颗搬运），是把定义式里的值搬到用处去求：只看在用处重算仍是同一颗值、又不带调用 / 分配的定义。
        SemanticValueStability? stability = null;
        IReadOnlyDictionary<int, SemanticExpression> Expandable(int blockId, int position) =>
            (stability ??= new SemanticValueStability(method)).CopyableDefinitionsAt(definitions, blockId, position);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var deadStatements = new HashSet<int>();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (deadStatements.Contains(index))
                {
                    continue;
                }

                // 9–16 字节的值类型占两个通用寄存器：两格都留着的 lane 链（实参、返回值）按位拆回字段。
                var paired = SemanticExpressionRewrite.Statement(statements[index], expression =>
                    TryConstructPair(expression, definitions, () => Expandable(block.Id, index), lookup, constructors, context, pointerBytes, multiDefs, addressTaken) is { } pair
                        ? Counted(pair, ref folded)
                        : expression);
                if (!ReferenceEquals(paired, statements[index]))
                {
                    statements[index] = paired;
                    changed = true;
                }

                // 按值交出的小结构体在通用寄存器里也是按位拼的：返回值（x0）与按值传的实参，同样写成按字段的构造。
                // 构造调用与对象初始化器（`new StyleScale(scale)`、`new RewardCurrency { m_resourceData = ... }`）的实参同样按值交出；
                // 集合初始化器不在这里收。
                var passed = SemanticExpressionRewrite.Statement(statements[index], expression =>
                    expression switch
                    {
                        SemanticExpression.Call { ParameterTypes: { IsDefault: false } parameterTypes } call when call.Arguments.Length == parameterTypes.Length =>
                            ConstructArguments(call.Arguments, parameterTypes, definitions, () => Expandable(block.Id, index), lookup, constructors, context, pointerBytes, ref folded, multiDefs, statements, index, localReadCounts, deadStatements, addressTaken) is { } arguments
                                ? call with { Arguments = arguments }
                                : expression,
                        SemanticExpression.NewObject { ParameterTypes: { IsDefault: false } parameterTypes, CollectionItems.IsDefaultOrEmpty: true } created
                            when created.Arguments.Length == parameterTypes.Length =>
                            ConstructArguments(created.Arguments, parameterTypes, definitions, () => Expandable(block.Id, index), lookup, constructors, context, pointerBytes, ref folded, multiDefs, statements, index, localReadCounts, deadStatements, addressTaken) is { } arguments
                                ? created with { Arguments = arguments }
                                : expression,
                        _ => expression
                    });
                if (!ReferenceEquals(passed, statements[index]))
                {
                    statements[index] = passed;
                    changed = true;
                }

                // 装箱的载荷也是一个按值的去处：`Box(Vector2Int, bfi(x, y, #32, #32))`（ES3Type_Vector2Int.Read 的 `return new Vector2Int(x, y)`，
                // 交给 object 的返回值），按位拼的小结构体同样写成按字段的构造，装箱折叠再认它就是装进去的那颗值。
                // 只收真在拼位的载荷（bfi / 或 / 移位 / 掩码，含定义为拼位的局部）：一颗原样的寄存器值可能是值的地址，按位拆就拆错了。
                var boxed = SemanticExpressionRewrite.Statement(statements[index], expression =>
                    expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Operation: RuntimeOperation.Box,
                        Arguments: [var klass, { Type: TypeConstraint.Integer or TypeConstraint.Unknown } payload, ..]
                    } box
                    && IsBitPackingOrDefined(payload, Expandable(block.Id, index))
                    && BoxedValueType(klass) is { } boxedType
                    && lookup.IsValueType(boxedType, context) == true
                    && TryConstruct(boxedType, payload, Expandable(block.Id, index), lookup, constructors, context, box.Evidence, pointerBytes, assignment: false, floatBitLocals, retypedFloatLocals, multiDefs: multiDefs, addressTaken: addressTaken) is { } built
                        ? Counted(box with { Arguments = box.Arguments.SetItem(1, built) }, ref folded)
                        : expression);
                if (!ReferenceEquals(boxed, statements[index]))
                {
                    statements[index] = boxed;
                    changed = true;
                }

                if (statements[index] is SemanticStatement.Return { Value: { } returned } returnStatement
                    && method.ReturnType is TypeConstraint.ManagedValue { Type: var returnType }
                    && lookup.IsValueType(returnType, context) == true
                    && (returned is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var cast] } ? cast : returned)
                        is var rawReturn
                    && (rawReturn is SemanticExpression.Unary { Operator: "cast" or "from_pointer", Operand: var retInner }
                        && retInner.Type is TypeConstraint.Integer or TypeConstraint.Unknown
                            ? retInner
                            : rawReturn) is var packedReturn
                    && IsConstructibleCandidate(packedReturn)
                    && TryConstructWithSameBlockSink(returnType, packedReturn, Expandable(block.Id, index), lookup, constructors, context, returnStatement.Evidence, pointerBytes, assignment: false, floatBitLocals, retypedFloatLocals, definitions, statements, index, localReadCounts, deadStatements, multiDefs, addressTaken) is { } built)
                {
                    statements[index] = returnStatement with { Value = built };
                    changed = true;
                    folded++;
                    continue;
                }

                // 值类型数组的元素常被定成引用形（`ref Color32`）：元数据说是值类型就照值类型看。
                // 寄存器拼出的值外层可能包了一层 `cast(..., val T)` / `from_pointer`：剥开后按位分解。
                if (statements[index] is not SemanticStatement.Assign assign
                    || TargetValueType(assign.Target) is not { } type
                    || lookup.IsValueType(type, context) != true)
                {
                    continue;
                }

                var assignValue = assign.Value is SemanticExpression.Unary { Operator: "cast" or "from_pointer", Operand: var castInner }
                    && castInner.Type is TypeConstraint.Integer or TypeConstraint.Unknown
                        ? castInner
                        : assign.Value;
                if (!IsConstructibleCandidate(assignValue)
                    || TryConstructWithSameBlockSink(type, assignValue, Expandable(block.Id, index), lookup, constructors, context, assign.Evidence, pointerBytes, assignment: true, floatBitLocals, retypedFloatLocals, definitions, statements, index, localReadCounts, deadStatements, multiDefs, addressTaken) is not { } constructed)
                {
                    continue;
                }

                statements[index] = assign with { Value = constructed };
                changed = true;
                folded++;
            }

            if (changed)
            {
                var finalStatements = deadStatements.Count == 0
                    ? statements.ToImmutable()
                    : [.. statements.Where((_, idx) => !deadStatements.Contains(idx))];
                rewritten[block.Id] = new SemanticBlock(block.Id, finalStatements, block.ExceptionSuccessors);
            }
        }

        if (folded == 0)
        {
            return new RegisterValueConstructionFoldingResult(method, 0);
        }

        var updated = rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        if (retypedFloatLocals.Count > 0)
        {
            updated = RewriteFloatBitPatternLocals(updated, retypedFloatLocals);
        }

        return new RegisterValueConstructionFoldingResult(updated, folded);
    }

    private static bool IsConstructibleCandidate(SemanticExpression value) =>
        value is not SemanticExpression.NewObject
        && (value.Type is TypeConstraint.Integer or TypeConstraint.Unknown
            || value is SemanticExpression.Binary { Operator: "|" or "&" or "<<" or ">>u" }
            || (value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var t, var f] }
                && (t.Type is TypeConstraint.Integer or TypeConstraint.Unknown
                    || f.Type is TypeConstraint.Integer or TypeConstraint.Unknown
                    || t is SemanticExpression.Unary { Operator: "from_pointer" or "cast", Operand.Type: TypeConstraint.Integer or TypeConstraint.Unknown }
                    || f is SemanticExpression.Unary { Operator: "from_pointer" or "cast", Operand.Type: TypeConstraint.Integer or TypeConstraint.Unknown })));

    private static bool IsBitPackingOrDefined(SemanticExpression payload, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        IsBitPacking(payload)
        || (payload is SemanticExpression.Local loc
            && definitions.TryGetValue(loc.Id, out var def)
            && IsBitPacking(def));

    /// <summary>
    /// 收集每个局部在各基本块里的赋值列表，供跨分支协同双寄存器值识别（如两臂各写 <c>low = v; high = v.hi</c> 与 <c>low = default; high = 0</c>）使用。
    /// </summary>
    private static Dictionary<int, Dictionary<int, List<SemanticExpression>>> CollectMultiBlockDefs(SemanticMethod method)
    {
        var result = new Dictionary<int, Dictionary<int, List<SemanticExpression>>>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
                {
                    if (!result.TryGetValue(local.Id, out var byBlock))
                    {
                        result[local.Id] = byBlock = [];
                    }

                    if (!byBlock.TryGetValue(block.Id, out var list))
                    {
                        byBlock[block.Id] = list = [];
                    }

                    list.Add(value);
                }
            }
        }

        return result;
    }

    /// <summary>
    /// 打包 64 位结构体归纳变量提升（AAPCS64 8 字节双 4 字节标量结构体，如 <c>{ Segment seg @0, int i @4 }</c>）：
    /// Clang 在循环里把整颗 8 字节结构体装在单个 64 位 GPR 里，并用 <c>k = k + (step &lt;&lt; 32)</c>（低 32 位零进位）
    /// 直接递增高半字段。当局部 <c>k</c> 的全部定义仅包含可构造初值与高半仿射步进、且全部非步进读取均落入同一种 8 字节
    /// 双 4 字节结构体形参/目标时，把 <c>k</c> 提升回该结构体局部，步进改写为 <c>k.f1 = k.f1 + step</c>。
    /// </summary>
    private static SemanticMethod LiftPackedStructInductionVariables(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        IConstructorSignatureLookup constructors,
        TypeKey context,
        int pointerBytes,
        ref int folded)
    {
        var baseDefs = new Dictionary<int, List<(int BlockId, int StmtIndex, SemanticExpression Value)>>();
        var stepDefs = new Dictionary<int, List<(int BlockId, int StmtIndex, int Step)>>();
        var nonStepUses = new Dictionary<int, int>();
        var consumerTypes = new Dictionary<int, TypeConstraint.ManagedValue?>();
        var disqualified = new HashSet<int>();
        var localNodes = new Dictionary<int, SemanticExpression.Local>();

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var stmt = block.Statements[index];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    localNodes.TryAdd(target.Id, target);
                    if (TryHighWordStep(value, target.Id, out var step))
                    {
                        (stepDefs.TryGetValue(target.Id, out var steps) ? steps : stepDefs[target.Id] = []).Add((block.Id, index, step));
                        continue;
                    }

                    if (SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(l => l.Id == target.Id))
                    {
                        disqualified.Add(target.Id);
                    }
                    else
                    {
                        (baseDefs.TryGetValue(target.Id, out var bases) ? bases : baseDefs[target.Id] = []).Add((block.Id, index, value));
                    }

                    RecordReads(value, expectedType: TargetValueType(target) is { } tv ? new TypeConstraint.ManagedValue(tv, target.Evidence) : null);
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: var nonLocalTarget, Value: var assignVal })
                {
                    RecordReads(nonLocalTarget, null);
                    RecordReads(assignVal, TargetValueType(nonLocalTarget) is { } tv ? new TypeConstraint.ManagedValue(tv, nonLocalTarget.Evidence) : null);
                    continue;
                }

                if (stmt is SemanticStatement.Return { Value: { } retVal })
                {
                    RecordReads(retVal, method.ReturnType as TypeConstraint.ManagedValue);
                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    RecordReads(root, null);
                }
            }
        }

        if (baseDefs.Count == 0)
        {
            return method;
        }

        var singleDefs = SemanticDefinitions.Collect(method);
        var stability = new SemanticValueStability(method);
        var lifted = new Dictionary<int, (TypeConstraint.ManagedValue Type, ValueTypeField? HighField, Dictionary<(int BlockId, int StmtIndex), SemanticExpression> BuiltBases, Dictionary<(int BlockId, int StmtIndex), int> Steps)>();

        foreach (var (id, bases) in baseDefs)
        {
            stepDefs.TryGetValue(id, out var steps);
            var hasSteps = steps is { Count: > 0 };
            // 单赋值无步进的普通局部由常规使用点 TryConstruct 折叠；本趟处理跨分支多定义（φ）或带高半仿射步进的打包局部。
            if (!hasSteps && bases.Count < 2)
            {
                continue;
            }

            if (disqualified.Contains(id)
                || bases.Count == 0
                || nonStepUses.GetValueOrDefault(id) == 0
                || !consumerTypes.TryGetValue(id, out var expectedManaged) || expectedManaged is null)
            {
                continue;
            }

            var structType = expectedManaged.Type;
            if (lookup.IsValueType(structType, context) != true
                || lookup.UnboxedInstanceSize(structType, context) is not (> 0 and <= 8 and var structSize)
                || lookup.ValueTypeInstanceFields(structType, context) is not { Length: >= 2 } rawFields)
            {
                continue;
            }

            var leaves = rawFields
                .Where(f => ScalarFieldBytes(f.Type, lookup, context, pointerBytes) is int w
                    && !rawFields.Any(other => !ReferenceEquals(other, f)
                        && ScalarFieldBytes(other.Type, lookup, context, pointerBytes) is int ow
                        && ow < w && other.Offset >= f.Offset && other.Offset + ow <= f.Offset + w))
                .OrderBy(f => f.Offset)
                .ToList();
            ValueTypeField? highField = null;
            if (hasSteps)
            {
                if (structSize != 8
                    || leaves.Count != 2
                    || leaves[0].Offset != 0 || ScalarFieldBytes(leaves[0].Type, lookup, context, pointerBytes) != 4
                    || leaves[1].Offset != 4 || leaves[1].Type is not TypeConstraint.Integer { Width: 32 })
                {
                    continue;
                }

                highField = leaves[1];
            }
            else if (leaves.Count < 2)
            {
                continue;
            }

            var builtBases = new Dictionary<(int, int), SemanticExpression>();
            var allBasesOk = true;
            foreach (var (bid, sidx, val) in bases)
            {
                SemanticExpression? constructed = null;
                if (val.Type is TypeConstraint.ManagedValue { Type: var valStruct }
                    && TypeKey.SameDefinition(valStruct, structType))
                {
                    constructed = val;
                }
                else if (SemanticConstants.TryInt64(val, out var rawConst))
                {
                    var u = unchecked((ulong)rawConst);
                    if (u == 0)
                    {
                        constructed = new SemanticExpression.RuntimeIntrinsic("Default", [], expectedManaged, val.Evidence);
                    }
                    else if (structSize == 8 && leaves.Count == 2 && leaves[0].Offset == 0 && leaves[1].Offset == 4)
                    {
                        var loBits = unchecked((uint)u);
                        var hiBits = unchecked((uint)(u >> 32));
                        var loExpr = ConstantFor4ByteField(loBits, leaves[0].Type, val.Evidence);
                        var hiExpr = ConstantFor4ByteField(hiBits, leaves[1].Type, val.Evidence);
                        if (loExpr is not null && hiExpr is not null)
                        {
                            constructed = Built(structType, leaves, [loExpr, hiExpr], new Copies(singleDefs), constructors, val.Evidence);
                        }
                    }
                }
                else
                {
                    constructed = TryConstruct(
                        structType,
                        val,
                        stability.CopyableDefinitionsAt(singleDefs, bid, sidx),
                        lookup,
                        constructors,
                        context,
                        val.Evidence,
                        pointerBytes,
                        assignment: true,
                        allDefinitions: singleDefs);
                }

                if (constructed is null)
                {
                    allBasesOk = false;
                    break;
                }

                builtBases[(bid, sidx)] = constructed;
            }

            if (!allBasesOk)
            {
                continue;
            }

            var stepMap = new Dictionary<(int, int), int>();
            if (steps is not null)
            {
                foreach (var (bid, sidx, st) in steps)
                {
                    stepMap[(bid, sidx)] = st;
                }
            }

            lifted[id] = (expectedManaged, highField, builtBases, stepMap);
        }

        if (lifted.Count == 0)
        {
            return method;
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var blockChanged = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var stmt = statements[index];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && lifted.TryGetValue(target.Id, out var info))
                {
                    var typedLocal = target with { Type = info.Type };
                    if (info.BuiltBases.TryGetValue((block.Id, index), out var builtInit))
                    {
                        statements[index] = assign with { Target = typedLocal, Value = builtInit };
                        blockChanged = true;
                        folded++;
                        continue;
                    }

                    if (info.HighField is not null && info.Steps.TryGetValue((block.Id, index), out var stepDelta))
                    {
                        var highField = new SemanticExpression.Field(info.HighField.Key, typedLocal, false, info.HighField.Type, assign.Evidence);
                        var deltaConst = new SemanticExpression.Constant((long)stepDelta, info.HighField.Type, assign.Evidence);
                        var nextHigh = new SemanticExpression.Binary("+", highField, deltaConst, info.HighField.Type, assign.Evidence);
                        statements[index] = new SemanticStatement.Assign(highField, nextHigh, assign.Evidence);
                        blockChanged = true;
                        folded++;
                        continue;
                    }
                }

                var mapped = SemanticExpressionMap.Map(stmt, node =>
                    node is SemanticExpression.Local loc && lifted.TryGetValue(loc.Id, out var locInfo)
                        ? loc with { Type = locInfo.Type }
                        : node);
                if (!ReferenceEquals(mapped, stmt))
                {
                    statements[index] = mapped;
                    blockChanged = true;
                }
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewrittenBlocks.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewrittenBlocks);

        static bool TryHighWordStep(SemanticExpression expr, int localId, out int step)
        {
            step = 0;
            if (expr is not SemanticExpression.Binary { Operator: "+", Left: var l, Right: var r })
            {
                return false;
            }

            long raw;
            if (l is SemanticExpression.Local ll && ll.Id == localId && SemanticConstants.TryInt64(r, out raw))
            {
            }
            else if (r is SemanticExpression.Local rl && rl.Id == localId && SemanticConstants.TryInt64(l, out raw))
            {
            }
            else
            {
                return false;
            }

            var bits = unchecked((ulong)raw);
            if ((bits & 0xFFFFFFFFUL) != 0)
            {
                return false;
            }

            step = unchecked((int)(bits >> 32));
            return step != 0;
        }

        static SemanticExpression? ConstantFor4ByteField(uint bits, TypeConstraint fieldType, EvidenceSet evidence) =>
            fieldType switch
            {
                TypeConstraint.Float { Width: 32 } => new SemanticExpression.Constant(BitConverter.UInt32BitsToSingle(bits), fieldType, evidence),
                TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => new SemanticExpression.Constant((long)bits, fieldType, evidence),
                TypeConstraint.Integer { Width: 32 } => new SemanticExpression.Constant((long)unchecked((int)bits), fieldType, evidence),
                TypeConstraint.Enum or TypeConstraint.ManagedValue => new SemanticExpression.Constant((long)unchecked((int)bits), fieldType, evidence),
                _ => null
            };

        void RecordReads(SemanticExpression expr, TypeConstraint.ManagedValue? expectedType)
        {
            switch (expr)
            {
                case SemanticExpression.Local loc:
                    nonStepUses[loc.Id] = nonStepUses.GetValueOrDefault(loc.Id) + 1;
                    if (expectedType is null)
                    {
                        disqualified.Add(loc.Id);
                    }
                    else if (!consumerTypes.TryGetValue(loc.Id, out var prev))
                    {
                        consumerTypes[loc.Id] = expectedType;
                    }
                    else if (prev is null || !TypeKey.SameDefinition(prev.Type, expectedType.Type))
                    {
                        consumerTypes[loc.Id] = null;
                        disqualified.Add(loc.Id);
                    }

                    return;
                case SemanticExpression.Call { Receiver: var recv, Arguments: var args, ParameterTypes: var ptypes }:
                    if (recv is not null) RecordReads(recv, null);
                    for (var i = 0; i < args.Length; i++)
                    {
                        var pManaged = !ptypes.IsDefaultOrEmpty && i < ptypes.Length ? ptypes[i] as TypeConstraint.ManagedValue : null;
                        RecordReads(args[i], pManaged);
                    }

                    return;
                case SemanticExpression.NewObject { Arguments: var args, ParameterTypes: var ptypes }:
                    for (var i = 0; i < args.Length; i++)
                    {
                        var pManaged = !ptypes.IsDefaultOrEmpty && i < ptypes.Length ? ptypes[i] as TypeConstraint.ManagedValue : null;
                        RecordReads(args[i], pManaged);
                    }

                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expr))
                    {
                        RecordReads(child, null);
                    }

                    return;
            }
        }
    }

    /// <summary>
    /// 找出全部赋值都是 32 位 IEEE-754 有限浮点位型整数常量的多赋值局部（如 <c>num2 = 1068708659 / 1065353216</c>）：
    /// clang 在将 float 装入通用寄存器再移位拼进 8 字节返回值结构体时，以整数立即数形式持有常量。
    /// 至少含一个正规浮点指数（1..254）避免把普通 0/1/2 计数局部误认成次正规浮点；且所有出现都在寄存器拼位处。
    /// </summary>
    private static HashSet<int> CollectFloatBitPatternLocals(SemanticMethod method)
    {
        var defs = new Dictionary<int, List<SemanticExpression>>();
        var nonBitUses = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!defs.TryGetValue(target.Id, out var list))
                {
                    defs[target.Id] = list = [];
                }

                list.Add(value);
                Scan(value, inBitPack: false);
                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                Scan(root, inBitPack: false);
            }
        }

        var candidates = new HashSet<int>();
        foreach (var (id, values) in defs)
        {
            if (nonBitUses.Contains(id) || values.Count < 1)
            {
                continue;
            }

            var hasNormalFloat = false;
            var allValid = true;
            foreach (var value in values)
            {
                if (value is not SemanticExpression.Constant { Value: not (float or double or bool or char or string or null) }
                    || !SemanticConstants.TryInt64(value, out var raw))
                {
                    allValid = false;
                    break;
                }

                var bits = unchecked((uint)raw);
                if (bits == 0)
                {
                    continue;
                }

                var exponent = (bits >> 23) & 0xFF;
                if (exponent is < 1 or > 254 || !float.IsFinite(BitConverter.UInt32BitsToSingle(bits)))
                {
                    allValid = false;
                    break;
                }

                hasNormalFloat = true;
            }

            if (allValid && hasNormalFloat)
            {
                candidates.Add(id);
            }
        }

        return candidates;

        void Scan(SemanticExpression expr, bool inBitPack)
        {
            switch (expr)
            {
                case SemanticExpression.Local local:
                    if (!inBitPack)
                    {
                        nonBitUses.Add(local.Id);
                    }

                    return;
                case SemanticExpression.Binary { Operator: "<<" or "|" or "&" or "+" } binary:
                    Scan(binary.Left, inBitPack: true);
                    Scan(binary.Right, inBitPack: true);
                    return;
                case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" } unary:
                    Scan(unary.Operand, inBitPack);
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" or "arm64.bfxil" or "arm64.ubfiz" or "arm64.sbfiz" } bitfield:
                    foreach (var arg in bitfield.Arguments)
                    {
                        Scan(arg, inBitPack: true);
                    }

                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expr))
                    {
                        Scan(child, inBitPack: false);
                    }

                    return;
            }
        }
    }

    private static SemanticMethod RewriteFloatBitPatternLocals(SemanticMethod method, HashSet<int> floatLocals)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Constant value } assign
                    && floatLocals.Contains(target.Id)
                    && SemanticConstants.TryInt64(value, out var raw))
                {
                    var floatType = new TypeConstraint.Float(32, value.Evidence);
                    var single = BitConverter.UInt32BitsToSingle(unchecked((uint)raw));
                    statements[index] = assign with
                    {
                        Target = target with { Type = floatType },
                        Value = value with { Value = single, Type = floatType }
                    };
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool IsBitPacking(SemanticExpression payload) =>
        payload is SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" or "arm64.bfxil" or "arm64.ubfiz" or "arm64.ubfx" or "arm64.sbfiz" }
            or SemanticExpression.Binary { Operator: "|" or "<<" or "&" or "^" };

    private static Dictionary<int, int> CountLocalReads(SemanticMethod method)
    {
        var reads = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? [assign.Value]
                : SemanticExpressionWalk.Roots(statement);
            foreach (var local in roots.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
            }
        }

        return reads;
    }

    private static int CountImpureExpressions(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Count(node => node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
            or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or ['l', 'o', 'a', 'd', '.', ..] or ['s', 't', 'o', 'r', 'e', '.', ..] });

    private static bool IsPureLocalOnlyStatement(SemanticStatement statement) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
        && SemanticExpressionWalk.All(value).All(node => node is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
            or SemanticExpression.Binary or SemanticExpression.Unary
            or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "ssa.select" or "cselect" or "arm64.bfi" or "arm64.bfxil" or "arm64.ubfiz" or "arm64.ubfx" or "arm64.sbfiz" });

    /// <summary>
    /// 常规 TryConstruct 失败时，若待构造值是一个同块单读局部且其定义是含调用的按位打包式（例如 <c>x8 = type | (overrideAmount.Value &lt;&lt; 32)</c>），
    /// 且定义点到消费点之间无任何副作用/内存访问，则将该定义沉入构造式并在确认无调用复制后移除原定义语句，避免调用重复执行。
    /// </summary>
    private static SemanticExpression? TryConstructWithSameBlockSink(
        TypeKey type,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> expandableDefs,
        IInstanceFieldLookup lookup,
        IConstructorSignatureLookup constructors,
        TypeKey context,
        EvidenceSet evidence,
        int pointerBytes,
        bool assignment,
        HashSet<int>? floatBitLocals,
        HashSet<int>? retypedFloatLocals,
        IReadOnlyDictionary<int, SemanticExpression> allDefinitions,
        ImmutableArray<SemanticStatement>.Builder blockStatements,
        int consumerIndex,
        IReadOnlyDictionary<int, int> localReadCounts,
        HashSet<int> deadStatements,
        IReadOnlyDictionary<int, Dictionary<int, List<SemanticExpression>>>? multiDefs = null,
        IReadOnlySet<int>? addressTaken = null)
    {
        if (TryConstruct(type, value, expandableDefs, lookup, constructors, context, evidence, pointerBytes, assignment, floatBitLocals, retypedFloatLocals, allDefinitions: allDefinitions, multiDefs: multiDefs, addressTaken: addressTaken) is { } direct)
        {
            return direct;
        }

        if (value is not SemanticExpression.Local local
            || expandableDefs.TryGetValue(local.Id, out _)
            || localReadCounts.GetValueOrDefault(local.Id) != 1)
        {
            return null;
        }

        var defIndex = -1;
        SemanticExpression? defValue = null;
        for (var i = consumerIndex - 1; i >= 0; i--)
        {
            if (deadStatements.Contains(i))
            {
                continue;
            }

            if (blockStatements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs }
                && target.Id == local.Id)
            {
                defIndex = i;
                defValue = rhs;
                break;
            }

            if (!IsPureLocalOnlyStatement(blockStatements[i]))
            {
                return null;
            }
        }

        if (defIndex < 0 || defValue is null || !IsBitPacking(defValue))
        {
            return null;
        }

        var impureInDef = CountImpureExpressions(defValue);
        if (impureInDef == 0)
        {
            return null;
        }

        var extended = new Dictionary<int, SemanticExpression>(expandableDefs) { [local.Id] = defValue };
        if (TryConstruct(type, value, extended, lookup, constructors, context, evidence, pointerBytes, assignment, floatBitLocals, retypedFloatLocals, allDefinitions: allDefinitions, multiDefs: multiDefs, addressTaken: addressTaken) is not { } sunk)
        {
            return null;
        }

        // 确保按位分解未将同一有副作用表达式（如一次属性/方法调用）复制到多个字段上。
        if (CountImpureExpressions(sunk) > impureInDef)
        {
            return null;
        }

        deadStatements.Add(defIndex);
        return sunk;
    }

    /// <summary>装箱的类实参是字面的类（<c>metadata.type:K</c> / <c>typeof:K</c>）时那个类型（按 usage 名字取，不看它在 typeof 语义下的 System.Type）。</summary>
    private static TypeKey? BoxedValueType(SemanticExpression klass) =>
        klass is SemanticExpression.RuntimeIntrinsic literal
        && Metadata.FactDbVirtualDispatchResolver.TryParseTypeUsageName(literal.Name, out var assembly, out var fullName)
            ? Metadata.FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName)
            : null;

    private static SemanticExpression? PairOf(SemanticExpression chain, TypeConstraint type) =>
        chain is SemanticExpression.RuntimeIntrinsic
        {
            Name: RegisterLanes.Insert,
            Arguments:
            [
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: RegisterLanes.Insert,
                    Arguments: [SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } seed, var lowLane, var low]
                } inner,
                var highLane,
                var high
            ]
        } outer
            ? outer with { Type = type, Arguments = [inner with { Type = type, Arguments = [seed with { Type = type }, lowLane, low] }, highLane, high] }
            : null;

    /// <summary>按值交出的实参里拼出来的值类型写成构造；一个都没收时为 null。</summary>
    private static ImmutableArray<SemanticExpression>? ConstructArguments(
        ImmutableArray<SemanticExpression> passed,
        ImmutableArray<TypeConstraint> parameterTypes,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Func<IReadOnlyDictionary<int, SemanticExpression>> expandable,
        IInstanceFieldLookup lookup,
        IConstructorSignatureLookup constructors,
        TypeKey context,
        int pointerBytes,
        ref int folded,
        Dictionary<int, Dictionary<int, List<SemanticExpression>>>? multiDefs = null,
        ImmutableArray<SemanticStatement>.Builder? blockStatements = null,
        int consumerIndex = -1,
        IReadOnlyDictionary<int, int>? localReadCounts = null,
        HashSet<int>? deadStatements = null,
        IReadOnlySet<int>? addressTaken = null)
    {
        ImmutableArray<SemanticExpression>.Builder? arguments = null;
        for (var index = 0; index < passed.Length; index++)
        {
            // 两格的 lane 链在降层时还不知道形参是哪种值类型（完全共享的 `set_Item(TKey, TValue)`，种子 Default 没定型）：
            // 形参后来按接收者代换出了 T，这条链就是 T 的两格。
            if (parameterTypes[index] is TypeConstraint.ManagedValue pairParameter
                && (passed[index].Type is not TypeConstraint.ManagedValue
                    || passed[index].Type is TypeConstraint.ManagedValue { Type: var curPairKey }
                        && TypeKey.SameDefinition(curPairKey, pairParameter.Type)
                        && !curPairKey.Equals(pairParameter.Type)
                        && (!curPairKey.IsConstructed || SharedGenericUseFolding.MayHoldSharedArgument(passed[index].Type)))
                && PairOf(passed[index], pairParameter) is { } typedPair)
            {
                if (TryConstructPair(typedPair, definitions, expandable, lookup, constructors, context, pointerBytes, multiDefs, addressTaken) is { } pair)
                {
                    arguments ??= passed.ToBuilder();
                    arguments[index] = pair;
                    folded++;
                    continue;
                }

                if (SemanticLoweringSession.IsSpanLike(pairParameter.Type)
                    && AbiTypeKeys.IsFullyBound(pairParameter.Type)
                    && !SharedGenericUseFolding.MayHoldSharedArgument(pairParameter))
                {
                    arguments ??= passed.ToBuilder();
                    arguments[index] = typedPair;
                    folded++;
                    continue;
                }
            }

            if (parameterTypes[index] is not TypeConstraint.ManagedValue { Type: var parameter }
                || !IsConstructibleCandidate(passed[index])
                || lookup.IsValueType(parameter, context) != true)
            {
                continue;
            }

            var constructed = blockStatements is not null && localReadCounts is not null && deadStatements is not null && consumerIndex >= 0
                ? TryConstructWithSameBlockSink(parameter, passed[index], expandable(), lookup, constructors, context, passed[index].Evidence, pointerBytes, assignment: false, null, null, definitions, blockStatements, consumerIndex, localReadCounts, deadStatements, multiDefs, addressTaken)
                : TryConstruct(parameter, passed[index], expandable(), lookup, constructors, context, passed[index].Evidence, pointerBytes, assignment: false, allDefinitions: definitions, multiDefs: multiDefs, addressTaken: addressTaken);
            if (constructed is null)
            {
                continue;
            }

            arguments ??= passed.ToBuilder();
            arguments[index] = constructed;
            folded++;
        }

        return arguments?.ToImmutable();
    }

    private static SemanticExpression Counted(SemanticExpression built, ref int folded)
    {
        folded++;
        return built;
    }

    /// <summary>
    /// 两寄存器值类型的低格（<c>insert.register_lane(…, 0, a)</c>）是汇合出来的寄存器局部 a，几条来路里有一条装的是一整颗两寄存器值 V
    /// （约定：x0 = V 记的是整颗 V，x0 里实际只有它的头 8 字节），别的来路装的是一个字（引用、整数）：a 是一个 8 字节的字，
    /// 从 V 那条路来的是 V 的头 8 字节。CharacterCurrencyManager.AddCurrency：一条路 <c>x0 = currencyList[key]</c>（CurrencyNode），
    /// 另一条 <c>x0 = currency</c>；a 被并成 CurrencyNode，拼回 CurrencyNode 时整颗对不上，lane 链原样留着。
    /// 头 8 字节正好是一个非浮点字段（引用、64 位整数）时那一条路换成这个字段；a 除了当低格之外不在别处用。
    /// </summary>
    private static SemanticMethod NarrowLowLaneWords(SemanticMethod method, IInstanceFieldLookup lookup, TypeKey context, int pointerBytes)
    {
        var occurrences = new Dictionary<int, int>();
        var lowUses = new Dictionary<int, int>();
        var defs = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local local)
                {
                    occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
                }
                else if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: RegisterLanes.Insert,
                        Arguments: [SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }, var lane, SemanticExpression.Local low],
                        Type: TypeConstraint.ManagedValue { Type: var pair }
                    }
                    && SemanticConstants.TryInt64(lane, out var index) && index == 0
                    && IsRegisterPair(pair))
                {
                    lowUses[low.Id] = lowUses.GetValueOrDefault(low.Id) + 1;
                }
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!defs.TryGetValue(target.Id, out var values))
                {
                    defs[target.Id] = values = [];
                }

                values.Add(value);
            }
        }

        bool IsRegisterPair(TypeKey type) => IsRegisterPairType(type, lookup, context, pointerBytes);
        SemanticExpression? HeadWord(SemanticExpression value) => HeadWordOf(value, lookup, context, pointerBytes);

        var narrowed = new Dictionary<int, Dictionary<SemanticExpression, SemanticExpression>>();
        var types = new Dictionary<int, TypeConstraint>();
        foreach (var (id, uses) in lowUses)
        {
            if (!defs.TryGetValue(id, out var values)
                || occurrences.GetValueOrDefault(id) != uses + values.Count
                || !values.Exists(value => value.Type is TypeConstraint.ManagedValue)
                || values.TrueForAll(value => value.Type is TypeConstraint.ManagedValue))
            {
                continue;
            }

            var replaced = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
            foreach (var value in values.Where(value => value.Type is TypeConstraint.ManagedValue))
            {
                if (HeadWord(value) is not { } word)
                {
                    replaced = null;
                    break;
                }

                replaced[value] = word;
            }

            if (replaced is null)
            {
                continue;
            }

            narrowed[id] = replaced;
            var wordTypes = values.Select(value => replaced.TryGetValue(value, out var word) ? word.Type : value.Type).ToList();
            types[id] = wordTypes.TrueForAll(type => TypeConstraintShape.Same(type, wordTypes[0]))
                ? wordTypes[0]
                : new TypeConstraint.Unknown(wordTypes[0].Evidence);
        }

        if (narrowed.Count == 0)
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
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
                    && narrowed.TryGetValue(target.Id, out var replaced)
                    && replaced.TryGetValue(value, out var word))
                {
                    statements[index] = assign with { Value = word };
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return SemanticExpressionMap.Map(SemanticReachability.KeepReachable(method, rewritten), expression =>
            expression is SemanticExpression.Local local && types.TryGetValue(local.Id, out var type)
                ? local with { Type = type }
                : expression);
    }

    internal static bool IsRegisterPairType(TypeKey type, IInstanceFieldLookup lookup, TypeKey context, int pointerBytes) =>
        lookup.IsValueType(type, context) == true
        && lookup.UnboxedInstanceSize(type, context) is int size
        && size > pointerBytes
        && size <= 2 * pointerBytes;

    /// <summary>
    /// 整颗两寄存器值 V 当一格用（约定 x0 = V 记的是整颗 V）时那一格里的字：V 的头 8 字节正好是一个非浮点字段（引用、64 位整数）时就是它。
    /// 头上是浮点的（HFA 走 v 寄存器）、头 8 字节拼着几个字段的，不算。
    /// </summary>
    private static SemanticExpression? HeadWordOf(SemanticExpression value, IInstanceFieldLookup lookup, TypeKey context, int pointerBytes) =>
        value.Type is TypeConstraint.ManagedValue { Type: var whole }
        && IsRegisterPairType(whole, lookup, context, pointerBytes)
        && lookup.FindInstanceField(whole, 0, context) is { } head
        && (head.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            || head.Type is TypeConstraint.Integer { Width: var w } && w == pointerBytes * 8
            || head.Type is TypeConstraint.Enum { Underlying.Width: var ew } && ew == pointerBytes * 8)
        && lookup.FindInstanceField(whole, pointerBytes, context) is not null
            ? new SemanticExpression.Field(head.Key, value, false, head.Type, value.Evidence)
            : null;

    private static bool IsPlainRegisterOp(SemanticExpression.RuntimeIntrinsic node) =>
        !node.MarksReference && Fgs.FgsProtocolLifter.IsPlain(node)
        && !FrameByteIntervals.IsVolatileOrAcquireLoad(node);

    private static bool MayReadLane(SemanticExpression value, int word) =>
        value is not SemanticExpression.RuntimeIntrinsic op
        || IsPlainRegisterOp(op) && (op.Name != RegisterLanes.Load || op.AccessWidth == 0 || op.AccessWidth == word);

    internal static (SemanticExpression Low, SemanticExpression High, TypeKey Type)? RegisterPair(
        SemanticExpression expression, int word) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: RegisterLanes.Insert,
            Arguments:
            [
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: RegisterLanes.Insert,
                    Arguments:
                    [
                        SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "Default", Arguments.Length: 0, Type: TypeConstraint.ManagedValue { Type: var seed }
                        } initial,
                        var lowLane, var low
                    ],
                    Type: TypeConstraint.ManagedValue { Type: var inner },
                    AccessWidth: var lowWidth
                } lower,
                var highLane, var high
            ],
            Type: TypeConstraint.ManagedValue { Type: var type },
            AccessWidth: var highWidth
        } upper
        && IsPlainRegisterOp(initial) && IsPlainRegisterOp(lower) && IsPlainRegisterOp(upper)
        && MayReadLane(low, word) && MayReadLane(high, word)
        && seed == type && inner == type
        && (lowWidth == 0 || lowWidth == word) && (highWidth == 0 || highWidth == word)
        && SemanticConstants.TryInt64(lowLane, out var first) && first == 0
        && SemanticConstants.TryInt64(highLane, out var second) && second == 1
            ? (low, high, type) : null;

    /// <summary>
    /// 9–16 字节的非 HFA 值类型按 AAPCS64 占两个通用寄存器（实参、返回值）。降层拼不成按字段构造时两格都留成
    /// <c>insert.register_lane(insert.register_lane(Default(T), 0, 低), 1, 高)</c>：低格是字节 [0, 8)，高格是 [8, 16)。
    /// 两格正好是同一颗值的第 0、1 格（ldp 读出的一整颗、两寄存器返回的调用结果）就是那颗值；否则每格按位拆，
    /// 字段（嵌套的值类型逐层展开，引用 / 指针占对齐的一整格）落在哪一格的哪几位就取哪几位，写成构造。
    /// 有一个字段说不清（跨两格、位来自几颗值、浮点位落进整数字段……）就整颗不动，lane 链原样留着。
    /// </summary>
    private static SemanticExpression? TryConstructPair(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Func<IReadOnlyDictionary<int, SemanticExpression>> expandable,
        IInstanceFieldLookup lookup,
        IConstructorSignatureLookup constructors,
        TypeKey context,
        int pointerBytes,
        Dictionary<int, Dictionary<int, List<SemanticExpression>>>? multiDefs = null,
        IReadOnlySet<int>? addressTaken = null)
    {
        if (RegisterPair(expression, pointerBytes) is not (var low, var high, var type)
            || !IsRegisterPairType(type, lookup, context, pointerBytes))
        {
            return null;
        }

        var copied = new Copies(expandable());
        if (WholeOfLanePair(low, high, type, lookup, context, copied.Definitions, pointerBytes) is { } whole)
        {
            return whole;
        }

        // 跨分支协同双寄存器 φ：低格 local（类型已是 T）与高格 local 在完全同一组前驱块里各赋一次，
        // 且每条分支上 `(low_b, high_b)` 均还原为 `low_b`（例如臂 1 赋 `Default, 0`，臂 2 赋 `x, x.highWord`），
        // 则汇合处这两格合起来正是低格局部 `low` 本身。
        if (multiDefs is not null
            && TryCovariantMultiBranchPair(low, high, type, multiDefs, definitions, lookup, context, pointerBytes) is { } covariant)
        {
            return covariant;
        }

        if (SemanticLoweringSession.IsSpanLike(type))
        {
            return null;
        }

        // 低格是一整颗两寄存器值（foreach 元素 V 原样当低格、高格是 V 的第二个字段再掩一次）：那一格里只有 V 的头 8 字节。
        low = HeadWordOf(low, lookup, context, pointerBytes) ?? low;

        // 一格是还没定型的局部（`x2 = v.distance`，局部的类型还是 Unknown）：它装的就是定义的那种值，按定义的类型算位宽、对字段。
        low = Typed(low);
        high = Typed(high);
        SemanticExpression Typed(SemanticExpression lane) =>
            lane is SemanticExpression.Local { Type: TypeConstraint.Unknown } untyped
            && definitions.TryGetValue(untyped.Id, out var defined)
            && defined.Type is not TypeConstraint.Unknown
                ? untyped with { Type = defined.Type }
                : lane;

        var laneBits = pointerBytes * 8;
        var atoms = new Atoms(copied.Definitions, WordBits)
        {
            HfaFirstFloatField = expr => HfaHeadFloatField(expr, lookup, context),
            MultiDefs = multiDefs,
            AddressTakenLocals = addressTaken
        };
        // X 寄存器里的引用 / 指针、没定型的值占满寄存器位宽；枚举、≤8 字节的值类型见 SmallValueBits。
        int WordBits(TypeConstraint atom) => atom switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => laneBits,
            TypeConstraint.Unknown => laneBits,
            // 9–16 字节的两寄存器值出现在一格的位运算里（`and x9, x0, #0xffffffff00000000; orr x2, x9, x10`：留下第一个字的高半、
            // 低半换成新值，即 `t.a = v`）：按约定它记的是整颗值，寄存器里是它的第一个字——位移 [0, 8) 的内存映像，整 64 位都是它的。
            TypeConstraint.ManagedValue { Type: var key } when IsHeadWordStruct(key, lookup, context, pointerBytes) => laneBits,
            _ => SmallValueBits(atom, lookup, context, pointerBytes)
        };

        // 一格的值是比 8 字节窄的字段读：按宽读收窄的约定，这一格是接收者从那个字段起的 8 字节（与宽写切片的「字段尾巴」同一读法），
        // 格里的字段按接收者同一位置上的字段取；不是这种读，就按位拆，而直接拿字段读当一格时它宽度以上的位说不清（不当作 0）。
        var tails = new[] { TailOf(low, copied, lookup, context, pointerBytes) ?? WholeAsLowLane(low, lookup, context, pointerBytes), TailOf(high, copied, lookup, context, pointerBytes) };
        var lowBits = tails[0] is null ? Decompose(low, copied.Definitions, atoms, 0, WordBits) : new BitSource[Bits];
        var highBits = tails[1] is null ? Decompose(high, copied.Definitions, atoms, 0, WordBits) : new BitSource[Bits];

        // 不足 16 字节的值类型，高格只有前（体积 − 8）字节算数（见 MeaningfulHighLane）：那几位整段是同一颗值的对应位、
        // 它与低格合起来正是同一颗 V 的第 0、1 格时，就是 V。低格是整颗 V 时本来拆不了位，不看它的位。
        if (tails[1] is null
            && highBits is not null
            && MeaningfulHighLane(highBits, atoms, type, lookup, context, pointerBytes) is { } carried
            && WholeOfLanes(low, carried, type, copied, lookup, context, pointerBytes) is { } truncated)
        {
            return truncated;
        }

        if (lowBits is null || highBits is null)
        {
            return null;
        }

        MarkOpaqueAboveRead(low, lowBits, atoms, definitions);
        MarkOpaqueAboveRead(high, highBits, atoms, definitions);


        return Assemble(type, 0, new LaneBits([lowBits, highBits], tails), atoms, copied, lookup, constructors, context, expression.Evidence, pointerBytes, 0);
    }

    private static SemanticExpression? TryCovariantMultiBranchPair(
        SemanticExpression low,
        SemanticExpression high,
        TypeKey type,
        Dictionary<int, Dictionary<int, List<SemanticExpression>>> multiDefs,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerBytes)
    {
        if (low is not SemanticExpression.Local lowLocal
            || high is not SemanticExpression.Local highLocal
            || !(lowLocal.Type is TypeConstraint.Unknown
                || lowLocal.Type is TypeConstraint.ManagedValue { Type: var lowType } && lowType == type)
            || !multiDefs.TryGetValue(lowLocal.Id, out var lowByBlock)
            || !multiDefs.TryGetValue(highLocal.Id, out var highByBlock)
            || lowByBlock.Count < 2
            || lowByBlock.Count != highByBlock.Count)
        {
            return null;
        }

        var sawTypedArm = false;
        foreach (var (blockId, lowList) in lowByBlock)
        {
            if (lowList.Count != 1
                || !highByBlock.TryGetValue(blockId, out var highList)
                || highList.Count != 1)
            {
                return null;
            }

            var lowArm = lowList[0];
            var highArm = highList[0];
            if (IsZeroOrDefault(lowArm) && IsZeroOrDefault(highArm))
            {
                continue;
            }

            if (WholeOfLanePair(lowArm, highArm, type, lookup, context, definitions, pointerBytes) is not { } armWhole)
            {
                return null;
            }

            if (!SemanticDefinitions.StructurallyEqual(armWhole, lowArm)
                && !(lowArm is SemanticExpression.Local armLoc
                    && definitions.TryGetValue(armLoc.Id, out var armDef)
                    && SemanticDefinitions.StructurallyEqual(armWhole, armDef))
                && !(armWhole is SemanticExpression.Local wholeLoc
                    && definitions.TryGetValue(wholeLoc.Id, out var wholeDef)
                    && SemanticDefinitions.StructurallyEqual(wholeDef, lowArm)))
            {
                return null;
            }

            var armResolved = lowArm is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var locDef) ? locDef : lowArm;
            if (lowArm.Type is TypeConstraint.ManagedValue { Type: var directArmType } && directArmType == type
                || armResolved.Type is TypeConstraint.ManagedValue { Type: var defArmType } && defArmType == type)
            {
                sawTypedArm = true;
            }
            else if (lowLocal.Type is TypeConstraint.Unknown)
            {
                return null;
            }
        }

        if (lowLocal.Type is TypeConstraint.Unknown)
        {
            return sawTypedArm
                ? lowLocal with { Type = new TypeConstraint.ManagedValue(type, lowLocal.Evidence) }
                : null;
        }

        return low;
    }

    /// <summary>两格的位与各格的「字段尾巴」来源（有就按来源取字段，不看位）。</summary>
    private sealed record LaneBits(BitSource[][] Bits, LaneTail?[] Tails);

    /// <summary>一格是接收者 <see cref="Receiver"/>（类型 <see cref="Owner"/>）从 <see cref="Start"/> 起的 8 字节。</summary>
    private sealed record LaneTail(SemanticExpression Receiver, TypeKey Owner, long Start);

    private static LaneTail? TailOf(
        SemanticExpression lane,
        Copies copied,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerBytes)
    {
        // 经局部时那是读进寄存器时的快照：用处视角的定义表里有它，用处再读接收者的字段才是同样的字节。
        var read = AsFieldRead(lane is SemanticExpression.Local local && copied.Definitions.TryGetValue(local.Id, out var defined) ? defined : lane);
        // 明写的寄存器字 `load.register_lane(V, k)`：V 从位移 8k 起的 8 字节（字里几个字段时读就写成这样，不再收成首字段）。
        if (RegisterLanes.TryLoadLane(read, out var aggregate, out var word)
            && aggregate.Type is TypeConstraint.ManagedValue { Type: var held }
            && IsRegisterPairType(held, lookup, context, pointerBytes))
        {
            return new LaneTail(aggregate, held, word * pointerBytes);
        }

        if (read is not SemanticExpression.Field { Receiver: { } receiver, Key: var key, Type: var fieldType }
            || (FieldBytes(fieldType, pointerBytes) ?? ScalarFieldBytes(fieldType, lookup, context, pointerBytes)) is not int width
            || width >= pointerBytes
            || receiver.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || lookup.ValueTypeInstanceFields(owner, context) is not { } fields
            || fields.FirstOrDefault(field => field.Key.Name == key.Name) is not { } binding)
        {
            return null;
        }

        return new LaneTail(receiver, owner, binding.Offset);
    }

    /// <summary>
    /// 低格记的是一整颗两寄存器值 V（约定：x0 = V 记的是整颗 V，寄存器里实际只有它的头 8 字节；见 <see cref="NarrowLowLaneWords"/>）：
    /// 这一格是 V 从位移 0 起的 8 字节，格里的字段按 V 同一位置上的字段取。头 8 字节正好是一个 64 位字段的由 <see cref="HeadWordOf"/> 换成那个字段；
    /// 这里接头 8 字节里拼着几个字段的（Vector3Int 的 x、y，事件结构体的两个枚举）：高格另是一颗值（<c>e.Volume</c> 刚写进去的 volume）时
    /// 整颗认不成 V，按字段拼成构造 <c>new T(v.a, v.b, c)</c>。
    /// </summary>
    private static LaneTail? WholeAsLowLane(SemanticExpression low, IInstanceFieldLookup lookup, TypeKey context, int pointerBytes) =>
        low.Type is TypeConstraint.ManagedValue { Type: var whole }
        && !FactDbSemanticAdapters.IsPrimitiveValueType(whole)
        && lookup.IsValueType(whole, context) == true
        && lookup.UnboxedInstanceSize(whole, context) is int size
        && size >= pointerBytes
        && (lookup as IAbiLayoutClassifier)?.Classify(low.Type) is not { IsHomogeneousFloatingAggregate: true }
            ? new LaneTail(low, whole, 0)
            : null;

    /// <summary>一格的值直接就是一次字段读（或定义为字段读的局部）：它宽度以上的位不当作 0。</summary>
    private static void MarkOpaqueAboveRead(
        SemanticExpression lane,
        BitSource[] bits,
        Atoms atoms,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var read = lane is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined) ? defined : lane;
        if (read is not (SemanticExpression.Field or SemanticExpression.ArrayElement)
            || atoms.FindIndex(atom => SemanticDefinitions.StructurallyEqual(atom, lane)) is not (>= 0 and var atom))
        {
            return;
        }

        // bool 在寄存器里占一个字节，那个字节的高 7 位就是 0；说不清的是这个字节之上。
        var known = atoms[atom].Type is TypeConstraint.Integer { Width: 1 } ? 8 : 0;
        var reached = -1;
        for (var bit = 0; bit < Bits; bit++)
        {
            if (reached < 0 && bits[bit] is { Kind: BitSource.FromAtom } source && source.Atom == atom)
            {
                reached = bit;
            }

            if (reached >= 0 && bit >= reached + known && bits[bit].Kind == BitSource.Zero)
            {
                bits[bit] = new BitSource(BitSource.Opaque, -1, -1);
            }
        }
    }

    /// <summary>「字段尾巴」那一格里位移 <paramref name="within"/> 处、类型为 <paramref name="fieldType"/> 的字段：接收者同一位置上的同型字段。</summary>
    private static SemanticExpression? TailLeaf(
        LaneTail tail,
        long within,
        TypeConstraint fieldType,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        var owner = tail.Owner;
        var offset = tail.Start + within;
        SemanticExpression current = tail.Receiver;
        for (var depth = 0; depth < 4; depth++)
        {
            if (lookup.ValueTypeInstanceFields(owner, context) is not { } fields)
            {
                return null;
            }

            if (fields.FirstOrDefault(field => field.Offset == offset && TypeConstraintShape.Same(field.Type, fieldType)) is { } exact)
            {
                return new SemanticExpression.Field(exact.Key, current, false, exact.Type, evidence);
            }

            if (fields.FirstOrDefault(field => field.Type is TypeConstraint.ManagedValue { Type: var nested }
                    && field.Offset <= offset
                    && lookup.UnboxedInstanceSize(nested, context) is int size
                    && offset < field.Offset + size) is not { Type: TypeConstraint.ManagedValue { Type: var inner } } enclosing)
            {
                return null;
            }

            current = new SemanticExpression.Field(enclosing.Key, current, false, enclosing.Type, evidence);
            offset -= enclosing.Offset;
            owner = inner;
        }

        return null;
    }

    /// <summary>
    /// 整颗搬运的认法：字段值（剥掉宽度转换，顺着局部的定义）是同一颗 T 的同名字段。<see cref="Definitions"/> 是用处视角的定义表
    /// （<see cref="SemanticValueStability.CopyableDefinitionsAt"/>）：顺着它看穿的局部，定义式在用处重算还是同一颗值，
    /// 用处的 T 才是读字段时的那一颗——T 可以是局部、形参，也可以是数组元素、对象的字段。
    /// </summary>
    private sealed record Copies(IReadOnlyDictionary<int, SemanticExpression> Definitions)
    {
        public SemanticExpression.Field? FieldRead(SemanticExpression value)
        {
            for (var depth = 0; depth < 4; depth++)
            {
                switch (value)
                {
                    case SemanticExpression.Unary { Operator: "cast" } cast:
                        value = cast.Operand;
                        continue;
                    case SemanticExpression.Local local when Definitions.TryGetValue(local.Id, out var defined):
                        value = defined;
                        continue;
                    case SemanticExpression.Field or SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter }:
                        return AsFieldRead(value) as SemanticExpression.Field;
                }

                break;
            }

            return null;
        }
    }

    /// <summary>
    /// 折回成属性读的内联 getter（<c>v.get_HasValue()</c>、<c>v.GetValueOrDefault()</c>、<c>v.get_Low64()</c>）在二进制里就是一次字段读：
    /// 剥开保位的 64 位符号转换（<c>(long)v.Low64</c>）并当那个字段读看，字段链 / 字段尾巴 / 整颗搬运才认得出。
    /// g3 VoodooTuneManager 的 <c>long?</c> 实参两格是 <c>hasValue</c>、<c>value</c> 两次读；Newtonsoft ConvertUtils 的 <c>decimal</c> 高格是 <c>(long)value.Low64</c>。
    /// </summary>
    private static SemanticExpression AsFieldRead(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "copy" or "int_convert" or "uint_convert",
                Operand: var inner,
                Type: var outerType
            }
            && outerType is TypeConstraint.Integer { Width: 64 } or TypeConstraint.Unknown
            && inner.Type is TypeConstraint.Integer { Width: 64 } or TypeConstraint.Unknown)
        {
            current = inner;
        }

        if (current is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } field, Receiver: { } receiver } getter)
        {
            return new SemanticExpression.Field(field, receiver, false, getter.Type, getter.Evidence);
        }

        if (current is SemanticExpression.Call
            {
                Receiver: { Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Nullable`1" } nullable } } nullableRecv,
                Arguments.Length: 0,
                DisplayName: "GetValueOrDefault" or "get_HasValue"
            } nullableCall)
        {
            var memberName = nullableCall.DisplayName == "get_HasValue" ? "hasValue" : "value";
            return new SemanticExpression.Field(new FieldKey(nullable, memberName), nullableRecv, false, nullableCall.Type, nullableCall.Evidence);
        }

        if (current is SemanticExpression.Call
            {
                Receiver: { Type: TypeConstraint.ManagedValue { Type: var spanType } } spanRecv,
                Arguments.Length: 0
            } spanCall
            && ArrayAddressing.IsSpanType(spanType)
            && (spanCall.DisplayName == "get_Length" || spanCall.Method?.Name == "get_Length"))
        {
            return new SemanticExpression.Field(new FieldKey(spanType, "_length"), spanRecv, false, spanCall.Type, spanCall.Evidence);
        }

        return current;
    }

    private static int ResolvePointerBytes(IInstanceFieldLookup lookup, int? pointerBytes) =>
        pointerBytes
        ?? (lookup is IAbiLayoutClassifier { PointerSize: > 0 } abi ? abi.PointerSize
            : lookup is IStaticFieldLookup { PointerSize: > 0 } stat ? checked((int)stat.PointerSize)
            : RegisterLanes.LaneBytes);

    /// <summary>两格的值按字面就是同一颗 <paramref name="type"/> 值的第 0、1 格时给出那颗值（不看穿局部的定义，见 <see cref="WholeOfLanes"/>）。</summary>
    internal static SemanticExpression? WholeOfLanePair(
        SemanticExpression low,
        SemanticExpression high,
        TypeKey type,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int? pointerBytes = null) =>
        WholeOfLanes(low, high, type, new Copies(new Dictionary<int, SemanticExpression>()), lookup, context, ResolvePointerBytes(lookup, pointerBytes));

    /// <summary>
    /// 同上，经局部时按 <paramref name="definitions"/>（用处那一点上仍成立的定义）看穿；不足 16 字节的值类型，高格按它算数的那几个字节认
    /// （<c>and x1, x1, #0xffffffff</c> 掩过一次的第二格还是那颗值的第二格，见 <see cref="MeaningfulHighLane"/>）。
    /// </summary>
    internal static SemanticExpression? WholeOfLanePair(
        SemanticExpression low,
        SemanticExpression high,
        TypeKey type,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int? pointerBytes = null)
    {
        var resolvedPointerBytes = ResolvePointerBytes(lookup, pointerBytes);
        var copied = new Copies(definitions);
        if (WholeOfLanes(low, high, type, copied, lookup, context, resolvedPointerBytes) is { } whole)
        {
            return whole;
        }

        if (SemanticValueStability.HasEffects(high)
            || lookup.UnboxedInstanceSize(type, context) is not { } size
            || size <= resolvedPointerBytes || size >= resolvedPointerBytes * 2)
        {
            return null;
        }

        var atoms = new Atoms(definitions, null) { TrackPhysicalBits = true };
        return Decompose(high, definitions, atoms, 0) is { } bits
            && MeaningfulHighLane(bits, atoms, type, lookup, context, resolvedPointerBytes) is { } carried
                ? WholeOfLanes(low, carried, type, copied, lookup, context, resolvedPointerBytes)
                : null;
    }

    /// <summary>
    /// 不足 16 字节的值类型在第二个寄存器里只占前（体积 − 8）个字节，再往上的位 AAPCS64 不作规定：编译器常只把那几个字节插进一颗沿用旧值的
    /// 寄存器（g3 ObscuredBool 12 字节：<c>ldr w9, [elem, #8]</c> 再 <c>bfxil</c> 进上一轮的 x19），或把上面的位掩掉。
    /// 算数的那几位整段是同一颗值从第 0 位起的对应位时给出那颗值——高格里真正装着的东西；不是为 null。
    /// </summary>
    private static SemanticExpression? MeaningfulHighLane(BitSource[] highBits, Atoms atoms, TypeKey type, IInstanceFieldLookup lookup, TypeKey context, int pointerBytes) =>
        lookup.UnboxedInstanceSize(type, context) is int size
        && (size - pointerBytes) * 8 is > 0 and var meaningful
        && meaningful < pointerBytes * 8
        && highBits[0] is { Kind: BitSource.FromAtom } head
        && Enumerable.Range(0, meaningful).All(bit => highBits[bit] is { Kind: BitSource.FromAtom } source && source.Atom == head.Atom && source.Index == bit)
            ? atoms[head.Atom]
            : null;

    // A cast from a boxed object may still carry the reference tag. Only infer a value
    // copy when one paired load read both words from that same unboxing conversion.
    private static SemanticExpression? UnboxedPairSource(
        SemanticExpression low, SemanticExpression high, TypeKey type, IInstanceFieldLookup lookup, TypeKey context, int word)
    {
        if (word != 8
            || Read(low) is not { IsStatic: false, Receiver: SemanticExpression.Unary
                { Operator: "cast", Type: TypeConstraint.ManagedReference { Type: { } owner },
                    Operand: SemanticExpression.Parameter or SemanticExpression.Local } source } first
            || owner != type || source.Operand.Type is not TypeConstraint.ManagedReference
            || Read(high) is not { IsStatic: false, Receiver: SemanticExpression.Unary
                { Operator: "cast", Type: TypeConstraint.ManagedReference { Type: { } other } } target } second
            || other != type || !SemanticDefinitions.StructurallyEqual(source, target)
            || PairAddress(first, 0) is not { } address || PairAddress(second, word) != address
            || lookup.IsValueType(type, context) != true || lookup.UnboxedInstanceSize(type, context) != 2 * word
            || lookup.ValueTypeInstanceFields(type, context) is not { IsDefaultOrEmpty: false } layout
            || !layout.Any(f => f.Offset == 0 && FieldKey.TokenCompatibleEquals(f.Key, first.Key))
            || !layout.Any(f => f.Offset == word && FieldKey.TokenCompatibleEquals(f.Key, second.Key)))
        {
            return null;
        }

        var evidence = source.Evidence.Union(first.Evidence).Union(second.Evidence);
        return source with { Type = new TypeConstraint.ManagedValue(type, evidence), Evidence = evidence };

        static SemanticExpression.Field? Read(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Field field => field,
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: not null, Arguments.Length: 0 }
                => AsFieldRead(expression) as SemanticExpression.Field,
            _ => null
        };

        ulong? PairAddress(SemanticExpression.Field read, int offset)
        {
            if (PartialReadEvidence.Read(read.Evidence) is { } partial && partial != word
                || WideAccessEvidence.Read(read.Evidence) is { } wide && wide != (word, offset))
            {
                return null;
            }

            ulong? address = null;
            foreach (var item in read.Evidence.Items)
            {
                if (item.SourceKind != EvidenceSourceKind.Instruction)
                {
                    continue;
                }

                if (item is not { RuleId: "arm64.lift.load-pair", Confidence: EvidenceConfidence.Fact, AddressStart: { } start }
                    || item.PairElementBytes != word
                    || address is not null && address != start)
                {
                    return null;
                }

                address = start;
            }

            return address;
        }
    }

    /// <summary>
    /// 低格、高格是同一颗 <paramref name="type"/> 值 V 的第 0、1 个 8 字节 lane（<c>load.register_lane</c>、8 字节一份的 <c>load.compound_part</c>、
    /// 偏移正落在格起点的字段链读；低格也可以就是 V 本身，寄存器里是它的前 8 字节），可以先存进局部：就是 V。
    /// V 可以是局部、形参、数组元素、对象的字段——经局部时按用处视角的定义表看穿，用处的 V 才是取 lane 时的那一颗。
    /// </summary>
    private static SemanticExpression? WholeOfLanes(
        SemanticExpression low,
        SemanticExpression high,
        TypeKey type,
        Copies copied,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerBytes,
        int depth = 0)
    {
        var (lowValue, highValue) = (Defined(low), Defined(high));
        if (!MayReadLane(lowValue, pointerBytes) || !MayReadLane(highValue, pointerBytes)
            || SemanticValueStability.HasEffects(lowValue) || SemanticValueStability.HasEffects(highValue))
        {
            return null;
        }
        // 两格各是一次选择、条件相同（`if (!got) v = w;` 逐寄存器编成两条 csel）：选出来的两格来自同一臂，
        // 整颗就是在两臂的整颗里选。两个条件式都按用处那一点的定义看，式子相同就是同一个值。
        if (depth < 4
            && lowValue is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var lowCondition, var lowTaken, var lowOther] } chosen
            && highValue is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var highCondition, var highTaken, var highOther] }
            && SemanticDefinitions.StructurallyEqual(lowCondition, highCondition))
        {
            return WholeOfLanes(lowTaken, highTaken, type, copied, lookup, context, pointerBytes, depth + 1) is { } taken
                && WholeOfLanes(lowOther, highOther, type, copied, lookup, context, pointerBytes, depth + 1) is { } other
                    ? chosen with { Arguments = [lowCondition, taken, other], Type = new TypeConstraint.ManagedValue(type, chosen.Evidence) }
                    : null;
        }

        // 两格皆为 0（AAPCS64 下 9–16 字节非 HFA 值类型的全零表示，如 `flag ? result : default(decimal)` 的 csel 零臂）：
        // 按 ECMA-335 即 `default(T)`。
        if (SemanticConstants.TryInt64(lowValue, out var lowZero) && lowZero == 0
            && SemanticConstants.TryInt64(highValue, out var highZero) && highZero == 0
            && lookup.IsValueType(type, context) == true)
        {
            var zeroEvidence = lowValue.Evidence.Union(highValue.Evidence);
            return new SemanticExpression.RuntimeIntrinsic(
                "Default",
                [],
                new TypeConstraint.ManagedValue(type, zeroEvidence),
                zeroEvidence);
        }

        // 两格通用寄存器分别从同一托管基址（ref/byref/val）的连续偏移 [offset, offset + 8) 与 [offset + 8, ...) 读出，
        // 且宿主在 offset 处正好声明了类型为 type 的 9..16 字节值类型字段（AAPCS64 按双 GPR 传参，如 BackgroundPosition 12B）：
        // 这两格合起来就是整颗 `base.Field`。
        if (TryContiguousStructFieldLoad(lowValue, highValue, type, Same, lookup, context, pointerBytes) is { } contiguousField)
        {
            return contiguousField;
        }

        if (UnboxedPairSource(lowValue, highValue, type, lookup, context, pointerBytes) is { } unboxed)
        {
            return unboxed;
        }

        var lowLane = Lane(lowValue, pointerBytes) ?? FieldTail(lowValue);
        if ((Lane(highValue, pointerBytes) ?? FieldTail(highValue)) is not (var source, 1)
            || !(lowLane is (var lowSource, 0) && Same(lowSource, source)
                || lowValue.Type is TypeConstraint.ManagedValue && Same(lowValue, source)
                || low.Type is TypeConstraint.ManagedValue && Same(low, source)))
        {
            return null;
        }

        // A definition alone does not identify the storage layout of a closed generic value.
        if (source.Type is not TypeConstraint.ManagedValue { Type: var sourceType })
        {
            return null;
        }

        if (sourceType == type)
        {
            return source;
        }

        if (TypeKey.SameDefinition(sourceType, type)
            && (!type.IsConstructed && sourceType.IsConstructed
                || FullySharedGenericAbi.IsFixedLayoutGenericStruct(type)))
        {
            return type.IsConstructed && !sourceType.IsConstructed
                ? source with { Type = new TypeConstraint.ManagedValue(type, source.Evidence) }
                : source;
        }

        // 两格是另一颗值 S 的全部字节，而 T 的首个字段就是一颗 S、两者一样大：T 的字节就是 S 的字节，即 `new T { f = S }`
        // （g1 PlayerInventory：`new InventoryItemData { ItemId = oreId }`，InventoryItemData 只有一颗 ObscuredInt）。
        if (lookup.FindInstanceField(type, 0, context) is { Type: TypeConstraint.ManagedValue { Type: var headType } } head
            && headType == sourceType
            && lookup.UnboxedInstanceSize(type, context) is int whole
            && lookup.UnboxedInstanceSize(sourceType, context) == whole)
        {
            return new SemanticExpression.NewObject(type, [source], new TypeConstraint.ManagedValue(type, source.Evidence), source.Evidence, [head.Type])
            {
                Members = [head.Key]
            };
        }

        // 反过来：S 的首个字段就是一颗 T、两者一样大：两格（S 的全部字节）就是 S 的那个字段
        // （同一处：`GetItemDataById(oreToSellData[0].ItemId)` 的两格是整颗元素 InventoryItemData 读出来的）。
        return lookup.FindInstanceField(sourceType, 0, context) is { Type: TypeConstraint.ManagedValue { Type: var sourceHead } } inner
            && sourceHead == type
            && lookup.UnboxedInstanceSize(sourceType, context) is int sourceSize
            && lookup.UnboxedInstanceSize(type, context) == sourceSize
                ? new SemanticExpression.Field(inner.Key, source, false, inner.Type, source.Evidence)
                : null;

        // 两份各自读进局部的同一颗值（`a = arr[i]; b = arr[i]`，一份拿整颗、一份取字段）：两边都看穿到定义再比，用处重算都是同一颗。
        bool Same(SemanticExpression left, SemanticExpression right) =>
            TypeConstraintShape.Same(left.Type, right.Type)
            && (SemanticDefinitions.StructurallyEqual(left, right)
                || SemanticDefinitions.StructurallyEqual(Defined(left), Defined(right)));

        // 值类型 V 上的一条字段链读，它在 V 里的偏移正好是第 k 格的起点：按宽读收窄的约定那一格就是 V 的第 k 个 8 字节。
        // 沿链往外走到第一个类型是这对格的类型的接收者为止（里层的值类型字段、外层更大的值都不是 V）。
        (SemanticExpression Source, int Lane)? FieldTail(SemanticExpression expression)
        {
            var offset = 0L;
            var current = AsFieldRead(expression);
            while (current is SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue { Type: var owner } } receiver, Key: var key })
            {
                if (lookup.ValueTypeInstanceFields(owner, context)?.FirstOrDefault(field => FieldKey.TokenCompatibleEquals(field.Key, key)) is not { } binding)
                {
                    return null;
                }

                offset += binding.Offset;
                // 链上每一层都可能是折回的 getter（`s.value.z`：value 是内联的属性读，二进制里就是 s 上的字段读）。
                current = AsFieldRead(receiver);
                if (owner == type
                    || TypeKey.SameDefinition(owner, type)
                        && (!type.IsConstructed
                            || !owner.IsConstructed && FullySharedGenericAbi.IsFixedLayoutGenericStruct(type)
                            || SharedGenericUseFolding.MayHoldSharedArgument(new TypeConstraint.ManagedValue(type, current.Evidence))))
                {
                    return offset % pointerBytes == 0 && offset / pointerBytes is 0 or 1
                        ? (current, (int)(offset / pointerBytes))
                        : null;
                }
            }

            return null;
        }

        SemanticExpression Defined(SemanticExpression expression) =>
            expression is SemanticExpression.Local local && copied.Definitions.TryGetValue(local.Id, out var value) ? value : expression;

        static (SemanticExpression Source, int Lane)? Lane(SemanticExpression expression, int pointerBytes) =>
            RegisterLanes.TryLoadLane(expression, out var aggregate, out var lane)
                ? (aggregate, lane)
                : expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [var compound, var index]
                    } part
                    && SemanticConstants.TryInt64(index, out var position) && position is 0 or 1
                    && (part.AccessWidth == pointerBytes
                        || part.AccessWidth == 0 && (part.Type is TypeConstraint.Integer { Width: var w } && w == pointerBytes * 8 || part.Type is TypeConstraint.Unknown or TypeConstraint.ManagedReference))
                    ? (compound, (int)position)
                    // 还没收成字段的 8 字节读（`ldr x8, [sp, #v + 8]`）：读的就是值类型 V 位移 8k 上的那个寄存器字。
                    : RawWord(expression, pointerBytes);

        static (SemanticExpression Source, int Lane)? RawWord(SemanticExpression expression, int pointerBytes)
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    AccessWidth: var rawWidth,
                    Arguments: [{ Type: TypeConstraint.ManagedValue } held, .. var rest]
                }
                || rawWidth != pointerBytes
                || rest.Length > 1)
            {
                return null;
            }

            var start = 0L;
            if (rest.Length == 1 && !SemanticConstants.TryInt64(rest[0], out start))
            {
                return null;
            }

            return start == 0
                ? (held, 0)
                : start == pointerBytes
                    ? (held, 1)
                    : null;
        }
    }

    private static SemanticExpression? TryContiguousStructFieldLoad(
        SemanticExpression lowValue,
        SemanticExpression highValue,
        TypeKey expectedType,
        Func<SemanticExpression, SemanticExpression, bool> same,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerBytes)
    {
        if (!TryBaseOffsetLoad(lowValue, pointerBytes, pointerBytes, out var lowBase, out var lowOffset)
            || lookup.UnboxedInstanceSize(expectedType, context) is not { } size
            || size <= pointerBytes || size > 2 * pointerBytes
            || !TryBaseOffsetLoad(highValue, size - pointerBytes, pointerBytes, out var highBase, out var highOffset)
            || lowOffset < 0 || lowOffset > long.MaxValue - pointerBytes || highOffset != lowOffset + pointerBytes
            || !same(lowBase, highBase))
        {
            return null;
        }

        var owner = lowBase.Type switch
        {
            TypeConstraint.ManagedByRef { Type: { } byRef } => byRef,
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue { Type: { } value } => value,
            _ => (TypeKey?)null
        };
        if (owner is null
            || lookup.FindInstanceField(owner.Value, lowOffset, context) is not { Type: TypeConstraint.ManagedValue { Type: var fieldType } } field
            || fieldType != expectedType)
        {
            return null;
        }

        return new SemanticExpression.Field(field.Key, lowBase, false, field.Type, lowValue.Evidence);
    }

    private static bool TryBaseOffsetLoad(
        SemanticExpression expression, int required, int pointerBytes, out SemanticExpression address, out long offset)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var baseAddress, .. var rest] } read
            && (read.AccessWidth != 0 ? read.AccessWidth : FieldBytes(read.Type, pointerBytes)) is { } width
            && width >= required && width <= pointerBytes
            && rest.Length <= 1)
        {
            offset = 0;
            if (rest.Length == 0 || SemanticConstants.TryInt64(rest[0], out offset))
            {
                address = baseAddress;
                return true;
            }
        }

        address = null!;
        offset = 0;
        return false;
    }

    /// <summary>
    /// 值类型 <paramref name="type"/> 放在两格寄存器的字节 [<paramref name="offset"/>, offset + 体积) 上：逐个字段取位。
    /// 嵌套的值类型字段递归；字段互相重叠（显式布局的联合）说不清源码写的是哪个，不收。
    /// </summary>
    private static SemanticExpression? Assemble(
        TypeKey type,
        int offset,
        LaneBits lanes,
        Atoms atoms,
        Copies copied,
        IInstanceFieldLookup lookup,
        IConstructorSignatureLookup constructors,
        TypeKey context,
        EvidenceSet evidence,
        int pointerBytes,
        int depth)
    {
        if (depth > 4
            || lookup.ValueTypeInstanceFields(type, context) is not { Length: > 0 } fields
            || lookup.UnboxedInstanceSize(type, context) is not int size
            || offset + size > lanes.Bits.Length * pointerBytes)
        {
            return null;
        }

        // 显式布局的值类型（如 System.Decimal 同时含 flags/hi/lo/mid 与重叠的 ulomidLE）与 TryConstruct 同一口径：只取最内层非重叠叶子。
        var ordered = fields
            .Where(field => FieldSizeOf(field.Type, lookup, context, pointerBytes) is int width
                && !fields.Any(other => !ReferenceEquals(other, field)
                    && FieldSizeOf(other.Type, lookup, context, pointerBytes) is int otherWidth
                    && otherWidth < width
                    && other.Offset >= field.Offset
                    && other.Offset + otherWidth <= field.Offset + width))
            .OrderBy(field => field.Offset)
            .ToList();
        if (ordered.Count == 0)
        {
            return null;
        }

        var values = new List<SemanticExpression>(ordered.Count);
        var end = 0;
        foreach (var field in ordered)
        {
            if (field.Offset < end)
            {
                return null;
            }

            var start = offset + field.Offset;
            SemanticExpression? value;
            if (field.Type is TypeConstraint.ManagedValue { Type: var nested }
                && !FactDbSemanticAdapters.IsPrimitiveValueType(nested)
                && lookup.UnboxedInstanceSize(nested, context) is int nestedSize)
            {
                value = Assemble(nested, start, lanes, atoms, copied, lookup, constructors, context, evidence, pointerBytes, depth + 1);
                end = field.Offset + nestedSize;
            }
            else if (FieldBytes(field.Type, pointerBytes) is int width && start % pointerBytes + width <= pointerBytes)
            {
                value = lanes.Tails[start / pointerBytes] is { } tail
                    ? TailLeaf(tail, start % pointerBytes, field.Type, lookup, context, evidence)
                    : Leaf(lanes.Bits[start / pointerBytes], start % pointerBytes * 8, field.Type, atoms, evidence, lookup, context, pointerBytes);
                end = field.Offset + width;
            }
            else
            {
                return null;
            }

            if (value is null)
            {
                return null;
            }

            values.Add(value);
        }

        return Built(type, ordered, values, copied, constructors, evidence);
    }

    /// <summary>一个标量 / 引用字段的位。引用与指针占对齐的一整格：要么整格是同一颗值，要么全是 0（null）。</summary>
    private static SemanticExpression? Leaf(
        BitSource[] bits,
        int low,
        TypeConstraint fieldType,
        Atoms atoms,
        EvidenceSet evidence,
        IInstanceFieldLookup? lookup = null,
        TypeKey context = default,
        int pointerBytes = RegisterLanes.LaneBytes,
        int depth = 0)
    {
        if (fieldType is not (TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef))
        {
            return FieldValue(bits, low, fieldType, atoms, evidence, lookup, context, depth, pointerBytes: pointerBytes);
        }

        var laneBits = pointerBytes * 8;
        if (Enumerable.Range(0, laneBits).All(index => bits[index].Kind == BitSource.Zero))
        {
            return new SemanticExpression.Constant(null, fieldType, evidence);
        }

        var first = bits[0];
        if (low != 0
            || first.Kind != BitSource.FromAtom
            || first.Index != 0
            || !Enumerable.Range(0, laneBits).All(index => bits[index].Kind == BitSource.FromAtom && bits[index].Atom == first.Atom && bits[index].Index == index))
        {
            return null;
        }

        // 整格是一颗 8 字节的结构体：引用字段是它自己位移 0 上的那个引用字段（CancellationToken 的 m_source）。
        return atoms[first.Atom].Type switch
        {
            TypeConstraint.Float => null,
            TypeConstraint.ManagedValue => AtomField(atoms[first.Atom], 0, fieldType, lookup, context, evidence, pointerBytes),
            // 整格是另一颗两寄存器值的一个寄存器字、或在两个字里选出来的字：同 FieldValue 的两条。
            _ => LaneWordField(atoms.Defined(atoms[first.Atom]), 0, fieldType, lookup, context, evidence, pointerBytes)
                ?? PartOfChoice(atoms[first.Atom], 0, fieldType, atoms, evidence, lookup, context, depth, pointerBytes)
                ?? atoms[first.Atom]
        };
    }

    /// <summary>
    /// <paramref name="word"/> 是两寄存器值 V 的第 k 个寄存器字（<c>load.register_lane(V, k)</c>）：它的第 <paramref name="offset"/> 个字节起、
    /// 类型为 <paramref name="fieldType"/> 的那一段，是 V 位移 8k + offset 上的同型字段。对不上字段为 null。
    /// </summary>
    private static SemanticExpression? LaneWordField(
        SemanticExpression word,
        long offset,
        TypeConstraint fieldType,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        EvidenceSet evidence,
        int pointerBytes) =>
        lookup is not null
        && RegisterLanes.TryLoadLane(word, out var aggregate, out var lane)
        && aggregate.Type is TypeConstraint.ManagedValue { Type: var held }
        && IsRegisterPairType(held, lookup, context, pointerBytes)
            ? TailLeaf(new LaneTail(aggregate, held, lane * pointerBytes), offset, fieldType, lookup, context, evidence)
            : null;

    /// <summary>
    /// <paramref name="atom"/> 是一个寄存器字，定义是按条件在两个字里选一个（<c>csel x3, x23, x9</c>）：选出来的字从第 <paramref name="index"/> 位起的
    /// 那个字段，就是在两臂各自同一段取出的字段值里选——选择与取位可以交换。两臂取出来相同（这个字段两路都没动）就是那个值本身。
    /// 只看整数 / 没定型的字：定成引用、结构体、浮点的选择本身就是一颗值。有一臂取不出为 null。
    /// </summary>
    private static SemanticExpression? PartOfChoice(
        SemanticExpression atom,
        int index,
        TypeConstraint fieldType,
        Atoms atoms,
        EvidenceSet evidence,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        int depth,
        int pointerBytes)
    {
        if (depth >= MaxChoiceDepth
            || atoms.Defined(atom) is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var taken, var other],
                Type: TypeConstraint.Integer or TypeConstraint.Unknown
            } choice
            || Part(taken) is not { } first
            || Part(other) is not { } second)
        {
            return null;
        }

        return SemanticDefinitions.StructurallyEqual(first, second)
            ? first
            : choice with { Arguments = [condition, first, second], Type = fieldType };

        SemanticExpression? Part(SemanticExpression arm) =>
            Decompose(arm, atoms.Definitions, atoms, 0, atoms.WordBits) is { } bits
                ? Leaf(bits, index, fieldType, atoms, evidence, lookup, context, pointerBytes, depth + 1)
                : null;
    }

    /// <summary>
    /// 枚举与 ≤8 字节的值类型在一个通用寄存器里占低几位（<see cref="ValueBits"/> 的 wordBits；别的类型为 0）：
    /// 枚举按底层宽；枚举式的值类型（只有一个 value__，共享泛型里的 Int32Enum）是一个标量；
    /// 一般的 ≤8 字节结构体（Color32、CancellationToken、单字段的包装）按 AAPCS64 是它的内存映像，低 体积×8 位就是它的字节。
    /// 它不能当一串位拆给标量字段——落到字段上的位按它自己的布局认回字段（见 AtomField）；体积以上的位说不清（负数：见 AtomBits）。
    /// </summary>
    private static int SmallValueBits(TypeConstraint atom, IInstanceFieldLookup lookup, TypeKey context, int pointerBytes) => atom switch
    {
        TypeConstraint.Enum { Underlying.Width: 8 or 16 or 32 or 64 } enumeration => enumeration.Underlying.Width,
        TypeConstraint.ManagedValue { Type: var key } when lookup.UnboxedInstanceSize(key, context) is int bytes && bytes is 1 or 2 or 4 or 8
            && lookup.ValueTypeInstanceFields(key, context) is { } layout && ValueImageDecoding.IsEnumLayout(layout) => bytes * 8,
        TypeConstraint.ManagedValue { Type: var key } when IsWordStruct(key, lookup, context, pointerBytes) && lookup.UnboxedInstanceSize(key, context) is int bytes =>
            bytes == pointerBytes ? pointerBytes * 8 : -bytes * 8,
        _ => 0
    };

    /// <summary>≤8 字节、不是基元也不是枚举式的值类型：在寄存器里是它的内存映像，字段按布局取。</summary>
    private static bool IsWordStruct(TypeKey key, IInstanceFieldLookup lookup, TypeKey context, int pointerBytes) =>
        !FactDbSemanticAdapters.IsPrimitiveValueType(key)
        && lookup.IsValueType(key, context) == true
        && lookup.UnboxedInstanceSize(key, context) is int size
        && size > 0
        && size <= pointerBytes
        && lookup.ValueTypeInstanceFields(key, context) is { Length: > 0 } layout
        && !ValueImageDecoding.IsEnumLayout(layout);

    /// <summary>
    /// 9–16 字节、走两个通用寄存器的值类型（不是 HFA：那种走 v 寄存器，不会以整数字的样子出现）：
    /// 定成它的值在一格里是它的第一个寄存器字，位移 [0, 8) 上的字段按布局取。
    /// </summary>
    private static bool IsHeadWordStruct(TypeKey key, IInstanceFieldLookup lookup, TypeKey context, int pointerBytes) =>
        !FactDbSemanticAdapters.IsPrimitiveValueType(key)
        && IsRegisterPairType(key, lookup, context, pointerBytes)
        && lookup.ValueTypeInstanceFields(key, context) is { Length: > 0 }
        && (lookup as IAbiLayoutClassifier)?.Classify(new TypeConstraint.ManagedValue(key, EvidenceSet.Empty)) is not { IsHomogeneousFloatingAggregate: true };

    /// <summary>
    /// 寄存器里一颗结构体原子 <paramref name="atom"/> 的第 <paramref name="offset"/> 个字节起、类型为 <paramref name="fieldType"/> 的那一段：
    /// 它自己布局里同一位置上的同型字段（逐层进内嵌的值类型）。对不上字段（跨字段、落在填充里、类型不同）为 null。
    /// </summary>
    private static SemanticExpression? AtomField(
        SemanticExpression atom,
        long offset,
        TypeConstraint fieldType,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        EvidenceSet evidence,
        int pointerBytes) =>
        lookup is not null && atom.Type is TypeConstraint.ManagedValue { Type: var owner } && (IsWordStruct(owner, lookup, context, pointerBytes) || IsHeadWordStruct(owner, lookup, context, pointerBytes))
            ? TailLeaf(new LaneTail(atom, owner, 0), offset, fieldType, lookup, context, evidence)
            : null;

    /// <summary>
    /// 按字段取出的值写成 <paramref name="type"/>：全是 0 就是 default；每个字段都是同一颗 T 的同名字段就是那颗 T（整颗搬运）；
    /// <c>Nullable&lt;T&gt;</c> 按 hasValue 写成 <c>new T?(value)</c> / default（它的字段私有，写不成初始化器）；
    /// 有逐字段对应的构造就调它，否则写对象初始化器。
    /// </summary>
    private static SemanticExpression? Built(
        TypeKey type,
        List<ValueTypeField> fields,
        List<SemanticExpression> values,
        Copies copied,
        IConstructorSignatureLookup constructors,
        EvidenceSet evidence)
    {
        var valueType = new TypeConstraint.ManagedValue(type, evidence);
        if (values.All(IsZeroOrDefault))
        {
            return new SemanticExpression.RuntimeIntrinsic("Default", [], valueType, evidence);
        }

        if (copied.FieldRead(values[0]) is { Receiver: { Type: TypeConstraint.ManagedValue { Type: var holder } } receiver }
            && TypeKey.SameDefinition(holder, type)
            && values.Select((value, position) => copied.FieldRead(value) is { Receiver: { } other } read
                    && read.Key.Name == fields[position].Key.Name
                    && SemanticDefinitions.StructurallyEqual(other, receiver))
                .All(same => same))
        {
            return receiver;
        }

        if (type is { Namespace: "System", Name: "Nullable`1" } && fields.Count == 2)
        {
            return values[0] switch
            {
                SemanticExpression.Constant { Value: 1L or 1 or true } =>
                    new SemanticExpression.NewObject(type, [values[1]], valueType, evidence, [fields[1].Type]),
                _ when IsZeroOrDefault(values[0]) => new SemanticExpression.RuntimeIntrinsic("Default", [], valueType, evidence),
                _ => null
            };
        }

        // System.Decimal 的四个内部字段（flags@0, hi@4, lo@8, mid@12）均为私有，写不成对象初始化器；
        // 仅当 flags 是编译期常量且满足 ECMA-335 / BCL 合法性（保留位全 0 且 scale <= 28）时，按公开构造函数还原。
        // 否则（如加密 / 按位异或的原始 128 位模式）绝不能调 `new decimal(...)`（会在运行时抛 ArgumentOutOfRangeException 并抹掉保留位），
        // 留给 RawValueReinterpretationFolding 用 Unsafe.As 按位精确构造。
        if (type is { Namespace: "System", Name: "Decimal" } && fields.Count == 4)
        {
            var flagsIndex = fields.FindIndex(field => field.Key.Name == "flags");
            var hiIndex = fields.FindIndex(field => field.Key.Name == "hi");
            var loIndex = fields.FindIndex(field => field.Key.Name == "lo");
            var midIndex = fields.FindIndex(field => field.Key.Name == "mid");
            if (flagsIndex >= 0 && hiIndex >= 0 && loIndex >= 0 && midIndex >= 0
                && SemanticConstants.TryInt64(values[flagsIndex], out var rawFlags))
            {
                var f = unchecked((uint)rawFlags);
                var scaleValue = (byte)((f >> 16) & 0xFF);
                if ((f & 0x7F00FFFFU) == 0 && scaleValue <= 28)
                {
                    var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
                    var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
                    var byteType = new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
                    var isNegative = new SemanticExpression.Constant((f & 0x80000000U) != 0, boolType, evidence);
                    var scale = new SemanticExpression.Constant(scaleValue, byteType, evidence);
                    return new SemanticExpression.NewObject(
                        type,
                        [values[loIndex], values[midIndex], values[hiIndex], isNegative, scale],
                        valueType,
                        evidence,
                        [i32, i32, i32, boolType, byteType]);
                }
            }

            return null;
        }

        if (constructors.ConstructorParameterTypes(type, fields.Count) is { } parameters
            && parameters.Length == fields.Count
            && !fields.Where((field, position) => !TypeConstraintShape.Same(field.Type, parameters[position])).Any())
        {
            return new SemanticExpression.NewObject(type, [.. values], valueType, evidence, parameters);
        }

        var kept = Enumerable.Range(0, fields.Count).Where(position => !IsZeroOrDefault(values[position])).ToArray();
        return new SemanticExpression.NewObject(
            type,
            [.. kept.Select(position => values[position])],
            valueType,
            evidence,
            [.. kept.Select(position => fields[position].Type)])
        {
            Members = [.. kept.Select(position => fields[position].Key)]
        };
    }

    private static bool IsZeroOrDefault(SemanticExpression expression) =>
        IsZeroConstant(expression)
        || expression is SemanticExpression.Constant { Value: null }
        || expression is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 };

    private static TypeKey? TargetValueType(SemanticExpression target) =>
        target.Type switch
        {
            TypeConstraint.ManagedValue { Type: var value } => value,
            TypeConstraint.ManagedReference { Type: { } reference } when target is SemanticExpression.ArrayElement => reference,
            _ => null
        };

    private static SemanticExpression? TryConstruct(
        TypeKey type,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IConstructorSignatureLookup constructors,
        TypeKey context,
        EvidenceSet evidence,
        int pointerBytes,
        bool assignment = true,
        HashSet<int>? floatBitLocals = null,
        HashSet<int>? retypedFloatLocals = null,
        int depth = 0,
        IReadOnlyDictionary<int, SemanticExpression>? allDefinitions = null,
        IReadOnlyDictionary<int, Dictionary<int, List<SemanticExpression>>>? multiDefs = null,
        IReadOnlySet<int>? addressTaken = null)
    {
        if (depth > 4)
        {
            return null;
        }

        // 条件选择（`cond ? packedBits : existingStruct`）：递归对整数臂做按位构造，两臂均落地为目标值类型后返回整颗选择。
        if (value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var selCond, var selTrue, var selFalse] } select)
        {
            static SemanticExpression PeelWrap(SemanticExpression e) =>
                e is SemanticExpression.Unary { Operator: "cast" or "from_pointer", Operand: var inner }
                && inner.Type is TypeConstraint.Integer or TypeConstraint.Unknown
                    ? inner
                    : e;

            var trueIsTarget = selTrue.Type is TypeConstraint.ManagedValue { Type: var tt } && TypeKey.SameDefinition(tt, type);
            var falseIsTarget = selFalse.Type is TypeConstraint.ManagedValue { Type: var ft } && TypeKey.SameDefinition(ft, type);
            var trueBuilt = trueIsTarget
                ? selTrue
                : TryConstruct(type, PeelWrap(selTrue), definitions, lookup, constructors, context, evidence, pointerBytes, assignment, floatBitLocals, retypedFloatLocals, depth + 1, allDefinitions, multiDefs, addressTaken);
            var falseBuilt = falseIsTarget
                ? selFalse
                : TryConstruct(type, PeelWrap(selFalse), definitions, lookup, constructors, context, evidence, pointerBytes, assignment, floatBitLocals, retypedFloatLocals, depth + 1, allDefinitions, multiDefs, addressTaken);
            if (trueBuilt is not null && falseBuilt is not null && (!trueIsTarget || !falseIsTarget))
            {
                return select with
                {
                    Arguments = [selCond, trueBuilt, falseBuilt],
                    Type = new TypeConstraint.ManagedValue(type, evidence)
                };
            }

            return null;
        }

        // 无实例字段的空值类型（如 Mirror AddPlayerMessage）：合法值唯一，无副作用时就是 default(T)。
        if (lookup.ValueTypeInstanceFields(type, context) is { Length: 0 }
            && AsyncStateMachineGraph.IsSideEffectFree(value))
        {
            return new SemanticExpression.RuntimeIntrinsic("Default", [], new TypeConstraint.ManagedValue(type, evidence), evidence);
        }

        if (lookup.UnboxedInstanceSize(type, context) is not int size
            || size is not (> 0 and <= 8)
            || lookup.ValueTypeInstanceFields(type, context) is not { Length: >= 1 } fields)
        {
            return null;
        }

        // 单字段包装结构体（如 `struct RewardCurrency { ResourceData m_resourceData; }` 或单基元字段结构体
        // `struct FriendsGroupID_t { short m_FriendsGroupID; }` / `NetworkInstanceId { uint m_Value; }`，sizeof == sizeof(inner) <= 8）：
        // 若唯一字段是嵌套结构体则递归构造；若唯一字段是标量基元且存在可见的平凡单参构造 `S(fieldType)` 则直接构造 `new S(val)`。
        if (fields.Length == 1)
        {
            if (fields[0].Offset == 0
                && fields[0].Type is TypeConstraint.ManagedValue { Type: var wrapped }
                && !FactDbSemanticAdapters.IsPrimitiveValueType(wrapped)
                && lookup.IsValueType(wrapped, context) == true
                && lookup.UnboxedInstanceSize(wrapped, context) == size
                && TryConstruct(wrapped, value, definitions, lookup, constructors, context, evidence, pointerBytes, assignment, floatBitLocals, retypedFloatLocals, depth + 1, allDefinitions, multiDefs, addressTaken) is { } innerBuilt)
            {
                var wrapperConstraint = new TypeConstraint.ManagedValue(type, evidence);
                if (constructors.ConstructorParameterTypes(type, 1) is { Length: 1 } wrapParams
                    && TypeConstraintShape.Same(fields[0].Type, wrapParams[0])
                    && constructors.CanCallUniqueConstructorDirectly(type, 1, context))
                {
                    return new SemanticExpression.NewObject(type, [innerBuilt], wrapperConstraint, evidence, wrapParams);
                }

                return new SemanticExpression.NewObject(type, [innerBuilt], wrapperConstraint, evidence, [fields[0].Type])
                {
                    Members = [fields[0].Key]
                };
            }

            if (fields[0].Offset == 0
                && fields[0].Key.Name != "value__"
                && !FactDbSemanticAdapters.IsPrimitiveValueType(type)
                && ScalarFieldBytes(fields[0].Type, lookup, context, pointerBytes) is int scalarWidth
                && scalarWidth == size
                && !IsZeroOrDefault(value)
                && value.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.Unknown
                && constructors.ConstructorParameterTypes(type, 1) is { Length: 1 } scalarWrapParams
                && TypeConstraintShape.Same(NormalizePrimitiveFieldType(fields[0].Type), NormalizePrimitiveFieldType(scalarWrapParams[0]))
                && constructors.CanCallUniqueConstructorDirectly(type, 1, context)
                && (lookup is not ITrivialConstructorLookup trivialLookup
                    || (trivialLookup.TrivialConstructorFields(type, 1) is [var ctorField] && ctorField.Name == fields[0].Key.Name)))
            {
                var paramType = scalarWrapParams[0];
                var normalizedParam = NormalizePrimitiveFieldType(paramType);
                var scalarArg = TypeConstraintShape.Same(value.Type, paramType)
                    || TypeConstraintShape.Same(value.Type, normalizedParam)
                        ? value
                        : new SemanticExpression.Unary("cast", value, normalizedParam, evidence);
                return new SemanticExpression.NewObject(
                    type,
                    [scalarArg],
                    new TypeConstraint.ManagedValue(type, evidence),
                    evidence,
                    scalarWrapParams);
            }

            return null;
        }

        // 字段表里互相包含的（Color32 的 rgba 与 r/g/b/a 叠在同一段）只取最里层的：一个字段都不包含别的字段。
        var leaves = fields
            .Where(field => ScalarFieldBytes(field.Type, lookup, context, pointerBytes) is int width
                && !fields.Any(other => !ReferenceEquals(other, field)
                    && ScalarFieldBytes(other.Type, lookup, context, pointerBytes) is int otherWidth
                    && otherWidth < width
                    && other.Offset >= field.Offset
                    && other.Offset + otherWidth <= field.Offset + width))
            .OrderBy(field => field.Offset)
            .ToList();
        // 字段是整数（含 bool）、枚举（含 metadata 中表示为 ManagedValue 且 IsEnumLayout 的枚举字段）或 float / double；
        // 字段之间可以有填充（bool 之后对齐到 4 的 float）。
        if (leaves.Count < 2
            || leaves.Any(field => ScalarFieldBytes(field.Type, lookup, context, pointerBytes) is null)
            || leaves.Max(field => field.Offset + ScalarFieldBytes(field.Type, lookup, context, pointerBytes)!.Value) > size)
        {
            return null;
        }

        // 有逐字段对应的构造就调它；没有就写对象初始化器（值类型从零开始逐个写字段，与寄存器里拼出来的值一致）。
        var byConstructor = constructors.ConstructorParameterTypes(type, leaves.Count) is { } parameters
            && parameters.Length == leaves.Count
            && !leaves.Where((field, position) => !TypeConstraintShape.Same(field.Type, parameters[position])).Any();

        // 拼进来的字节可能来自另一颗小结构体（TextCore 的 `spriteColor.a = …` 编成 `bfi w21, w8, #24, #8`，其余三个字节是 spriteColor 的）：
        // 和两格的路径一样按它的内存映像算位，落到字段上的位按它自己的布局认回字段（`spriteColor.r`），不当一串整数位截取。
        var atoms = new Atoms(definitions, null)
        {
            StructBits = atom => SmallValueBits(atom, lookup, context, pointerBytes),
            HfaFirstFloatField = expr => HfaHeadFloatField(expr, lookup, context),
            MultiDefs = multiDefs,
            AddressTakenLocals = addressTaken
        };
        var bits = Decompose(value, definitions, atoms, 0);
        var constantOnlyFallback = false;
        if (bits is null
            || (bits[leaves[0].Offset * 8] is { Kind: BitSource.FromAtom } headCheck
                && atoms[headCheck.Atom] is SemanticExpression.Local unexpandedLocal
                && !definitions.TryGetValue(unexpandedLocal.Id, out _)
                && allDefinitions is not null
                && allDefinitions.ContainsKey(unexpandedLocal.Id)))
        {
            // 若该局部因操作数在循环里变化未进 CopyableDefinitionsAt，但按单赋值定义拆开后目标结构体覆盖的全部位都是编译期常量
            // （如 `x21 = 0xFFFFFFFFFFFF0000 & x29` 把 2 字节 bool? 低 16 位恒定清零，与 x29 是否变化无关），仍可安全求值。
            if (allDefinitions is not null && value is SemanticExpression.Local fallbackLoc && !definitions.TryGetValue(fallbackLoc.Id, out _) && allDefinitions.ContainsKey(fallbackLoc.Id))
            {
                var fallbackAtoms = new Atoms(allDefinitions, null)
                {
                    StructBits = atom => SmallValueBits(atom, lookup, context, pointerBytes),
                    HfaFirstFloatField = expr => HfaHeadFloatField(expr, lookup, context),
                    MultiDefs = multiDefs,
                    AddressTakenLocals = addressTaken
                };
                if (Decompose(value, allDefinitions, fallbackAtoms, 0) is { } fallbackBits)
                {
                    atoms = fallbackAtoms;
                    bits = fallbackBits;
                    constantOnlyFallback = true;
                }
            }
        }

        if (bits is null)
        {
            return null;
        }

        // 每个字段都恰是同一颗值在自己位移上的那几位：那是整颗值经通用寄存器搬过来（`ldr w8; str w8`），不是拼出来的。
        // 按位看是不是同一颗原子，不看原子表的项数 / 编号：一次没成的分解（`z + 1` 进位说不清）会先把 z 记进表里，整颗那颗就不是 0 号了
        // （SanAndreas WorldSystem.ForEachArea 的 `z.lower++` 曾被拆成 `new Range((short)num, (short)(num >>> 16))`，`(long)z` 编不过）。
        // 那颗原子得是承载值的东西（局部、形参、字段、调用结果……）：整串运算拆不开一段、整串当成一颗原子时（RoutePainter 的 SWAR 加法
        // `(a.x + b.x) | (hi & (a + (hi & b)))`），值是这串运算算出来的字，不是搬来的哪一颗值，字段就是它的那几段，照样逐字段构造。
        if (bits[leaves[0].Offset * 8] is { Kind: BitSource.FromAtom } head
            && leaves.All(field => bits[field.Offset * 8] is { Kind: BitSource.FromAtom } start && start.Atom == head.Atom && start.Index == field.Offset * 8)
            && (atoms[head.Atom] is not (SemanticExpression.Binary or SemanticExpression.Unary)
                || IsOpaqueStructMaskOrArithmetic(atoms[head.Atom])))
        {
            return null;
        }

        var pendingFloatLocals = new HashSet<int>();
        var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(leaves.Count);
        var fromAtoms = 0;
        foreach (var field in leaves)
        {
            if (FieldValue(bits, field.Offset * 8, field.Type, atoms, evidence, lookup, context, floatBitLocals: floatBitLocals, usedFloatLocals: pendingFloatLocals, pointerBytes: pointerBytes) is not { } argument)
            {
                return null;
            }

            fromAtoms += argument is SemanticExpression.Constant ? 0 : 1;
            arguments.Add(argument);
        }

        if (constantOnlyFallback && fromAtoms > 0)
        {
            return null;
        }

        // 全是常数时：裸整数立即数（含浮点字段 / 返回值 / 实参）留给字节像折叠（ValueImageDecoding）；
        // 非字面量掩码（如 `x & 0xFFFFFFFFFFFF0000` 把 2 字节 `bool?` 低 16 位全清零）ValueImageDecoding 不认，这里直接收成 default(T)；
        // 复合位运算式（如 `((long)1065353216 << 32) | 1`）同样直接按字段拼出构造。
        if (fromAtoms == 0)
        {
            if (arguments.All(IsZeroConstant))
            {
                return value is SemanticExpression.Constant
                    ? null
                    : new SemanticExpression.RuntimeIntrinsic("Default", [], new TypeConstraint.ManagedValue(type, evidence), evidence);
            }

            if (value is SemanticExpression.Constant && (!assignment || leaves.Any(field => field.Type is TypeConstraint.Float)))
            {
                return null;
            }
        }

        if (retypedFloatLocals is not null && pendingFloatLocals.Count > 0)
        {
            retypedFloatLocals.UnionWith(pendingFloatLocals);
        }

        // Nullable<T> 的私有字段 hasValue/value 不能写成对象初始化器，与 Built() 保持一致。
        if (type is { Namespace: "System", Name: "Nullable`1" } && leaves.Count == 2)
        {
            var nullableConstraint = new TypeConstraint.ManagedValue(type, evidence);
            return arguments[0] switch
            {
                SemanticExpression.Constant { Value: 1L or 1 or true } =>
                    new SemanticExpression.NewObject(type, [arguments[1]], nullableConstraint, evidence, [leaves[1].Type]),
                _ when IsZeroOrDefault(arguments[0]) =>
                    new SemanticExpression.RuntimeIntrinsic("Default", [], nullableConstraint, evidence),
                _ => null
            };
        }

        if (byConstructor)
        {
            return new SemanticExpression.NewObject(type, arguments.ToImmutable(), new TypeConstraint.ManagedValue(type, evidence), evidence);
        }

        var kept = Enumerable.Range(0, leaves.Count).Where(position => !IsZeroConstant(arguments[position])).ToArray();
        return new SemanticExpression.NewObject(
            type,
            [.. kept.Select(position => arguments[position])],
            new TypeConstraint.ManagedValue(type, evidence),
            evidence,
            [.. kept.Select(position => leaves[position].Type)])
        {
            Members = [.. kept.Select(position => leaves[position].Key)]
        };
    }

    private static bool IsZeroConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: 0L or 0UL or 0 or 0u or (short)0 or (ushort)0 or (sbyte)0 or (byte)0 or 0f or 0d or false };

    /// <summary>寄存器里从第 <paramref name="low"/> 位起、按 <paramref name="fieldType"/> 宽度的那段：常数、某颗值的一段、或说不清（null）。</summary>
    private static SemanticExpression? FieldValue(
        BitSource[] bits,
        int low,
        TypeConstraint fieldType,
        Atoms atoms,
        EvidenceSet evidence,
        IInstanceFieldLookup? lookup = null,
        TypeKey context = default,
        int depth = 0,
        HashSet<int>? floatBitLocals = null,
        HashSet<int>? usedFloatLocals = null,
        int pointerBytes = RegisterLanes.LaneBytes)
    {
        var normalizedType = NormalizePrimitiveFieldType(fieldType);
        if (ScalarFieldBytes(normalizedType, lookup, context, pointerBytes) is not int fieldByteWidth)
        {
            return null;
        }

        var width = fieldByteWidth * 8;
        var first = bits[low];
        if (first.Kind != BitSource.FromAtom)
        {
            ulong constant = 0;
            var allConstant = true;
            for (var bit = 0; bit < width; bit++)
            {
                switch (bits[low + bit].Kind)
                {
                    case BitSource.One:
                        constant |= 1UL << bit;
                        break;
                    case BitSource.Zero:
                        break;
                    default:
                        allConstant = false;
                        break;
                }

                if (!allConstant)
                {
                    break;
                }
            }

            if (!allConstant)
            {
                return ComposeFieldBytes(bits, low, width, normalizedType, atoms, evidence);
            }

            // float / double 字段的常数位就是 IEEE 位型（`mov x8, #0x447A0000_00000000` 的高半是 1000f）。
            return normalizedType switch
            {
                TypeConstraint.Float { Width: 32 } => new SemanticExpression.Constant(BitConverter.UInt32BitsToSingle((uint)constant), normalizedType, evidence),
                TypeConstraint.Float { Width: 64 } => new SemanticExpression.Constant(BitConverter.UInt64BitsToDouble(constant), normalizedType, evidence),
                TypeConstraint.Integer { Width: 1 } => new SemanticExpression.Constant(constant != 0, normalizedType, evidence),
                _ => new SemanticExpression.Constant((long)constant, normalizedType, evidence)
            };
        }

        // 位来自一颗结构体原子：这个字段的每一位都得是它连着的那几位，按它自己的布局认回同一位置上的同型字段；
        // 不是整字节对齐、对不上字段的不收。
        if (lookup is not null
            && atoms[first.Atom].Type is TypeConstraint.ManagedValue { Type: var structure }
            && (IsWordStruct(structure, lookup, context, pointerBytes) || IsHeadWordStruct(structure, lookup, context, pointerBytes)))
        {
            return Consecutive() && first.Index % 8 == 0 ? AtomField(atoms[first.Atom], first.Index / 8, fieldType, lookup, context, evidence, pointerBytes) : null;
        }

        // 这一段是另一颗两寄存器值 V 的一个寄存器字里连着的字节：V 同一位置上的同型字段（字里拼着几个字段时，读只能写成取整个字）。
        if (first.Index % 8 == 0
            && RegisterLanes.TryLoadLane(atoms.Defined(atoms[first.Atom]), out _, out _)
            && Consecutive()
            && LaneWordField(atoms.Defined(atoms[first.Atom]), first.Index / 8, fieldType, lookup, context, evidence, pointerBytes) is { } carried)
        {
            return carried;
        }

        bool Consecutive()
        {
            for (var bit = 1; bit < width; bit++)
            {
                var current = bits[low + bit];
                if (current.Kind != BitSource.FromAtom || current.Atom != first.Atom || current.Index != first.Index + bit)
                {
                    return false;
                }
            }

            return true;
        }

        // bool 字段（1 字节）：第 0 位来自一颗值，其余 7 位是 0（`orr x0, x8, w9, uxtb` 前先 `and w9, w9, #1`）。
        if (normalizedType is TypeConstraint.Integer { Width: 1 })
        {
            for (var bit = 1; bit < width; bit++)
            {
                if (bits[low + bit].Kind != BitSource.Zero)
                {
                    return null;
                }
            }

            var flag = atoms[first.Atom];
            if (first.Index == 0 && flag.Type is TypeConstraint.Integer { Width: 1 })
            {
                return flag;
            }

            var shifted = first.Index > 0
                ? new SemanticExpression.Binary(
                    ">>u",
                    flag,
                    new SemanticExpression.Constant((long)first.Index, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                    flag.Type,
                    evidence)
                : flag;
            return new SemanticExpression.Binary(
                "!=",
                new SemanticExpression.Binary("&", shifted, new SemanticExpression.Constant(1L, flag.Type, evidence), flag.Type, evidence),
                new SemanticExpression.Constant(0L, flag.Type, evidence),
                normalizedType,
                evidence);
        }

        if (!Consecutive())
        {
            return ComposeFieldBytes(bits, low, width, normalizedType, atoms, evidence);
        }

        SemanticExpression source = atoms[first.Atom];
        // 取的是一个字的一部分，而这个字是在两个字里选出来的：两臂各取这一段再选（见 PartOfChoice）。整个字原样落进字段的不拆。
        if ((first.Index > 0 || width < Math.Abs(ValueBits(source.Type, atoms.WordBits)))
            && PartOfChoice(source, first.Index, normalizedType, atoms, evidence, lookup, context, depth, pointerBytes) is { } chosen)
        {
            return chosen;
        }

        // 浮点的位只能整颗原样落进同宽的浮点字段（`fmov w9, s0` 再拼进高半）；或是一个全部赋值都是正规浮点位型整数常量的局部。
        if (source.Type is TypeConstraint.Float sourceFloat || normalizedType is TypeConstraint.Float)
        {
            if (first.Index == 0
                && source.Type is TypeConstraint.Float { Width: var sourceWidth }
                && normalizedType is TypeConstraint.Float { Width: var fieldWidth }
                && sourceWidth == fieldWidth)
            {
                return source;
            }

            if (first.Index == 0
                && normalizedType is TypeConstraint.Float { Width: 32 }
                && source is SemanticExpression.Local floatLocal
                && floatBitLocals is not null
                && floatBitLocals.Contains(floatLocal.Id))
            {
                usedFloatLocals?.Add(floatLocal.Id);
                return floatLocal with { Type = normalizedType };
            }

            return null;
        }

        if (first.Index > 0)
        {
            source = new SemanticExpression.Binary(
                ">>u",
                source,
                new SemanticExpression.Constant((long)first.Index, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                source.Type,
                evidence);
        }

        if (first.Index == 0 && (TypeConstraintShape.Same(source.Type, fieldType) || TypeConstraintShape.Same(source.Type, normalizedType)))
        {
            return source;
        }

        return new SemanticExpression.Unary("cast", source, normalizedType, evidence);
    }

    /// <summary>
    /// 表达式的 64 位各自从哪来。只走纯位运算（与 / 或 / 移位 / 位不相交的加法 / 宽度转换），以及定义也是这种运算、
    /// 在用处重算仍同值的局部（<paramref name="definitions"/> 是用处视角的定义表）；别的子表达式整颗当一颗值
    /// （它自己的低 W 位，W 位以上按 W 寄存器写入清零；有符号窄值之上说不清）。
    /// </summary>
    private static BitSource[]? Decompose(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Atoms atoms,
        int depth,
        Func<TypeConstraint, int>? wordBits = null)
    {
        if (depth > 16)
        {
            return null;
        }

        switch (expression)
        {
            case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var raw) && constant.Value is not (float or double):
                return ConstantBits(unchecked((ulong)raw));
            case SemanticExpression.Constant { Value: float single }:
                return ConstantBits(BitConverter.SingleToUInt32Bits(single));
            case SemanticExpression.Constant { Value: double wide }:
                return ConstantBits(BitConverter.DoubleToUInt64Bits(wide));
            case SemanticExpression.Binary { Operator: "|" or "+" } combine
                when Decompose(combine.Left, definitions, atoms, depth + 1, wordBits) is { } left
                    && Decompose(combine.Right, definitions, atoms, depth + 1, wordBits) is { } right:
                if (combine.Operator == "|")
                {
                    if (Or(LowWordUnder(left, right), LowWordUnder(right, left), additive: false) is { } ored)
                    {
                        return ored;
                    }

                    // 顶层按位或的位区间发生重叠（如 `(g << 8) | (r << 4)`）：不可退化成整颗不透明原子再强行按字节切回构造器。
                    if (depth == 0)
                    {
                        return null;
                    }

                    break;
                }

                // LowWordUnder 仅对按位或成立（掩去另一侧高 32 位的全 0 隐含区）；加法两侧的高 32 位可能都非零且相加，不能用 LowWordUnder 抹掉。
                if (Or(left, right, additive: true) is { } added)
                {
                    return added;
                }

                // 低 32 位至少一侧全 0 时，位 31 向位 32 绝无进位：高 32 位等价于两高半 32 位字模 2^32 相加（如 64 位寄存器打包的 Vector2Int.y + Vector2Int.y）。
                if (AddUpperWordCarryFree(left, right, atoms, combine.Evidence) is { } upperAdded)
                {
                    return upperAdded;
                }

                break;
            // 64 位减法 `L - (H_R * 2^32)`：右操作数低 32 位恒为 0 时位 31 向位 32 绝无借位，
            // 低 32 位保留左操作数，高 32 位精确等于 32 位差 `hiLeft - hiRight`（如 Vector3i.operator -）。
            case SemanticExpression.Binary { Operator: "-" } subtract
                when Decompose(subtract.Left, definitions, atoms, depth + 1, wordBits) is { } subLeft
                    && Decompose(subtract.Right, definitions, atoms, depth + 1, wordBits) is { } subRight
                    && SubUpperWordBorrowFree(subLeft, subRight, atoms, subtract.Evidence) is { } upperSubtracted:
                return upperSubtracted;
            // 64 位乘法 `(H * 2^32) * R ≡ ((H * (R mod 2^32)) mod 2^32) * 2^32 (mod 2^64)`：
            // 当一侧低 32 位恒为 0（如 LLVM 对打包 Vector3i.Scale 生成 `(a & 0xFFFFFFFF00000000UL) * (b >>u 32)`），
            // 低 32 位必为 0，高 32 位精确等于 32 位乘积 `H * L_other`。
            case SemanticExpression.Binary { Operator: "*" } multiply
                when Decompose(multiply.Left, definitions, atoms, depth + 1, wordBits) is { } mulLeft
                    && Decompose(multiply.Right, definitions, atoms, depth + 1, wordBits) is { } mulRight
                    && MulUpperWordShifted(mulLeft, mulRight, atoms, multiply.Evidence) is { } upperMultiplied:
                return upperMultiplied;
            case SemanticExpression.Binary { Operator: "&" } mask:
                if (SemanticConstants.TryInt64(mask.Right, out var rightMask)
                    && Decompose(mask.Left, definitions, atoms, depth + 1, wordBits) is { } masked)
                {
                    return And(masked, unchecked((ulong)rightMask));
                }

                if (SemanticConstants.TryInt64(mask.Left, out var leftMask)
                    && Decompose(mask.Right, definitions, atoms, depth + 1, wordBits) is { } maskedRight)
                {
                    return And(maskedRight, unchecked((ulong)leftMask));
                }

                // 拆不开的那颗（汇合的旧值）与常数掩码相与：掩掉的位是 0，留下的位说不清——用不到它们时不碍事
                // （高格只插低 32 位、上面沿用上一轮寄存器的 bfxil）。
                if ((wordBits is not null || atoms.TrackPhysicalBits)
                    && (SemanticConstants.TryInt64(mask.Right, out var keep) || SemanticConstants.TryInt64(mask.Left, out keep)))
                {
                    var opaque = new BitSource[Bits];
                    for (var bit = 0; bit < Bits; bit++)
                    {
                        opaque[bit] = ((unchecked((ulong)keep) >> bit) & 1) != 0 ? new BitSource(BitSource.Opaque, -1, -1) : BitSource.Constant(false);
                    }

                    return opaque;
                }

                break;
            case SemanticExpression.Binary { Operator: "<<" } shift
                when SemanticConstants.TryInt64(shift.Right, out var amount) && amount is >= 0 and < Bits
                    && Decompose(shift.Left, definitions, atoms, depth + 1, wordBits) is { } shifted:
                return ShiftLeft(shifted, (int)amount);
            case SemanticExpression.Binary { Operator: ">>u" } shift
                when SemanticConstants.TryInt64(shift.Right, out var amount) && amount is >= 0 and < Bits
                    && Decompose(shift.Left, definitions, atoms, depth + 1, wordBits) is { } shifted:
                return ShiftRight(shifted, (int)amount);
            // 零扩展 / 无符号宽化：低 fromWidth 位保持原位，高位 [fromWidth, 64) 按零扩展语义清零（消除有符号宽化/枚举带来的高位 Opaque）。
            case SemanticExpression.Unary { Operator: "zero_extend" or "uint_convert" } widened
                when widened.Type is TypeConstraint.Integer { Width: >= 32 }
                    && Decompose(widened.Operand, definitions, atoms, depth + 1, wordBits) is { } zeroInner:
            {
                var fromWidth = Math.Abs(ValueBits(widened.Operand.Type, wordBits));
                if (fromWidth is > 0 and < Bits)
                {
                    var zeroExtended = new BitSource[Bits];
                    for (var bit = 0; bit < Bits; bit++)
                    {
                        zeroExtended[bit] = bit < fromWidth ? zeroInner[bit] : BitSource.Constant(false);
                    }

                    return zeroExtended;
                }

                return zeroInner;
            }
            case SemanticExpression.Unary { Operator: "int_convert" } intConverted
                when intConverted.Type is TypeConstraint.Integer { Width: (8 or 16 or 32 or 64) and var toWidth, Signedness: var toSign }
                    && Decompose(intConverted.Operand, definitions, atoms, depth + 1, wordBits) is { } innerBits:
            {
                var fromWidth = Math.Abs(ValueBits(intConverted.Operand.Type, wordBits));
                if (toWidth >= 32 && (fromWidth == 0 || fromWidth >= toWidth))
                {
                    return innerBits;
                }

                // 无符号窄整型（bool/byte/ushort/char）拓宽按零扩展；有符号窄整型 [fromWidth, toWidth) 为符号扩展位（Opaque）；
                // 窄目标类型（byte/ushort）高位 [toWidth, 64) 同样零扩展（有符号 sbyte/short 保守记 Opaque）。
                var unsignedSource = intConverted.Operand.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" or "Byte" or "UInt16" or "Char" } };
                var validSource = fromWidth == 0 ? toWidth : Math.Min(fromWidth, toWidth);
                var highBit = toWidth >= 32 || toSign == Signedness.Unsigned
                    ? BitSource.Constant(false)
                    : new BitSource(BitSource.Opaque, -1, -1);
                var extended = new BitSource[Bits];
                for (var bit = 0; bit < Bits; bit++)
                {
                    extended[bit] = bit < validSource
                        ? innerBits[bit]
                        : bit < toWidth
                            ? unsignedSource ? BitSource.Constant(false) : new BitSource(BitSource.Opaque, -1, -1)
                            : highBit;
                }

                return extended;
            }
            case SemanticExpression.Unary { Operator: "truncate" } truncated
                when truncated.Type is TypeConstraint.Integer { Width: (8 or 16 or 32 or 64) and var truncWidth, Signedness: var truncSign }
                    && Decompose(truncated.Operand, definitions, atoms, depth + 1, wordBits) is { } truncInner:
            {
                var truncHigh = truncWidth >= 32 || truncSign == Signedness.Unsigned
                    ? BitSource.Constant(false)
                    : new BitSource(BitSource.Opaque, -1, -1);
                var truncBits = new BitSource[Bits];
                for (var bit = 0; bit < Bits; bit++)
                {
                    truncBits[bit] = bit < truncWidth ? truncInner[bit] : truncHigh;
                }

                return truncBits;
            }
            case SemanticExpression.Unary { Operator: "sign_extend" } signExt
                when signExt.Type is TypeConstraint.Integer { Width: (16 or 32 or 64) and var extWidth }
                    && Decompose(signExt.Operand, definitions, atoms, depth + 1, wordBits) is { } signExtInner:
            {
                var srcWidth = Math.Abs(ValueBits(signExt.Operand.Type, wordBits ?? atoms.StructBits));
                if (srcWidth is > 0 and < Bits)
                {
                    var keepBits = Math.Min(srcWidth, extWidth);
                    var signSrc = signExtInner[srcWidth - 1];
                    var fillBit = signSrc.Kind is BitSource.Zero or BitSource.One
                        ? signSrc
                        : new BitSource(BitSource.Opaque, -1, -1);
                    var extHigh = extWidth >= 32 ? BitSource.Constant(false) : new BitSource(BitSource.Opaque, -1, -1);
                    var extBits = new BitSource[Bits];
                    for (var bit = 0; bit < Bits; bit++)
                    {
                        extBits[bit] = bit < keepBits
                            ? signExtInner[bit]
                            : bit < extWidth
                                ? fillBit
                                : extHigh;
                    }

                    return extBits;
                }

                break;
            }
            case SemanticExpression.Unary { Operator: "cast" } widened
                when widened.Type is TypeConstraint.Integer { Width: >= 32 } or TypeConstraint.Unknown
                    && Decompose(widened.Operand, definitions, atoms, depth + 1, wordBits) is { } castInner:
            {
                var wideWidth = widened.Type is TypeConstraint.Integer { Width: var targetWidth } ? targetWidth : Bits;
                if (widened.Operand.Type is TypeConstraint.Integer operand
                        && (operand.Width >= wideWidth || operand.Signedness == Signedness.Unsigned)
                    || widened.Operand.Type is TypeConstraint.Float { Width: var floatWidth } && floatWidth == wideWidth
                    || widened.Operand.Type is TypeConstraint.Enum or TypeConstraint.ManagedValue
                        && Math.Abs(ValueBits(widened.Operand.Type, wordBits ?? atoms.StructBits)) is > 0 and var enumBits
                        && enumBits <= wideWidth)
                {
                    return castInner;
                }

                // 有符号窄整型宽化 cast（如 `(long)(rewarded ? 256 : 0)`、`(long)idx << 32`）：
                // 低 fromWidth 位严格保持源位，[fromWidth, toWidth) 为符号扩展位（Opaque），[toWidth, 64) 清零。
                var fromWidth = Math.Abs(ValueBits(widened.Operand.Type, wordBits ?? atoms.StructBits));
                if (fromWidth is > 0 and < Bits && fromWidth < wideWidth)
                {
                    var widenedBits = new BitSource[Bits];
                    for (var bit = 0; bit < Bits; bit++)
                    {
                        widenedBits[bit] = bit < fromWidth
                            ? castInner[bit]
                            : bit < wideWidth
                                ? new BitSource(BitSource.Opaque, -1, -1)
                                : BitSource.Constant(false);
                    }

                    return widenedBits;
                }

                break;
            }
            case SemanticExpression.Unary { Operator: "bit_cast" } bitCast
                when bitCast.Type is TypeConstraint.Integer { Width: >= 32 } bitWide
                    && bitCast.Operand.Type is TypeConstraint.Float { Width: var bitFloat } && bitFloat == bitWide.Width:
                return Decompose(bitCast.Operand, definitions, atoms, depth + 1, wordBits);
            // BitConverter.SingleToInt32Bits / SingleToUInt32Bits / DoubleToInt64Bits / DoubleToUInt64Bits 是按位 reinterpret（fmov w, s / fmov x, d），
            // 与 bit_cast 等价：穿透到内部浮点源，使其 32/64 位无损落回目标浮点字段。
            case SemanticExpression.Call
            {
                DisplayName: "SingleToInt32Bits" or "SingleToUInt32Bits",
                Arguments: [var singleArg]
            } when singleArg.Type is TypeConstraint.Float { Width: 32 }:
                return Decompose(singleArg, definitions, atoms, depth + 1, wordBits);
            case SemanticExpression.Call
            {
                DisplayName: "DoubleToInt64Bits" or "DoubleToUInt64Bits",
                Arguments: [var doubleArg]
            } when doubleArg.Type is TypeConstraint.Float { Width: 64 }:
                return Decompose(doubleArg, definitions, atoms, depth + 1, wordBits);
            // 位域指令（bfi / bfxil / ubfiz / ubfx）按 ARM 手册的移位与掩码写法往下看（Arm64BitfieldSemantics）。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" or "arm64.bfxil" or "arm64.ubfiz" or "arm64.ubfx" } bitfield
                when Arm64BitfieldSemantics.Lower(bitfield) is { } lowered
                    && Decompose(lowered, definitions, atoms, depth + 1, wordBits) is { } inserted:
                return inserted;
            // ARM64 `sbfiz dst, src, #lsb, #width`：[0, lsb) 清零，[lsb, lsb+width) 取 src 低 width 位，[lsb+width, regWidth) 为符号扩展位（Opaque）。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.sbfiz", Arguments: [var sbfizSrc, var sbfizLsbArg, var sbfizWidthArg] } sbfiz
                when SemanticConstants.TryInt64(sbfizLsbArg, out var sbfizLsb)
                    && SemanticConstants.TryInt64(sbfizWidthArg, out var sbfizWidth)
                    && sbfizLsb >= 0 && sbfizWidth >= 1 && sbfizLsb + sbfizWidth <= Bits
                    && Decompose(sbfizSrc, definitions, atoms, depth + 1, wordBits) is { } sbfizBits:
            {
                var regWidth = sbfizLsb + sbfizWidth > 32
                    || sbfiz.Type is TypeConstraint.Integer { Width: 64 } or TypeConstraint.Unknown
                        ? Bits
                        : 32;
                var resultBits = new BitSource[Bits];
                for (var bit = 0; bit < Bits; bit++)
                {
                    resultBits[bit] = bit < sbfizLsb
                        ? BitSource.Constant(false)
                        : bit < sbfizLsb + sbfizWidth
                            ? sbfizBits[bit - (int)sbfizLsb]
                            : bit < regWidth
                                ? new BitSource(BitSource.Opaque, -1, -1)
                                : BitSource.Constant(false);
                }

                return resultBits;
            }
            // ARM64 `ins vD.<T>[lane], rN` 降成的 `insert.compound_part(base, lane, elem)`：把第 lane 段连续位替换成 elem 的低 laneBits 位，
            // 其余位保留 base（clang 常在 64 位 d 寄存器里用两次 ins 拼好两个 32 位字段再 `fmov x2, d0` 交进两寄存器结构体高格）。
            case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var vectorBase, var laneArg, var elemArg] } insertPart
                when SemanticConstants.TryInt64(laneArg, out var laneIndex)
                    && laneIndex >= 0
                    && InsertPartLaneBits(insertPart, elemArg) is { } laneBits
                    && laneIndex * laneBits + laneBits <= Bits
                    && Decompose(vectorBase, definitions, atoms, depth + 1, wordBits) is { } baseBits
                    && Decompose(elemArg, definitions, atoms, depth + 1, wordBits) is { } elemBits:
            {
                var merged = (BitSource[])baseBits.Clone();
                var startBit = (int)(laneIndex * laneBits);
                for (var bit = 0; bit < laneBits; bit++)
                {
                    merged[startBit + bit] = elemBits[bit];
                }

                return merged;
            }
            // 条件选择按位归并：两臂相同的位直接保留，(1, 0) / (0, 1) 位记成布尔条件原子第 0 位
            // （如 Mirror ChangeOwnerMessage：`c ? (1L << 40) : 0L` 的第 40 位就是 `c`）；若有其他分歧则退回整颗原子由 PartOfChoice 按字段拆。
            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond, var taken, var other] }
                when Decompose(taken, definitions, atoms, depth + 1, wordBits) is { } takenBits
                    && Decompose(other, definitions, atoms, depth + 1, wordBits) is { } otherBits
                    && SelectBits(cond, takenBits, otherBits, atoms) is { } selectedBits:
                return selectedBits;
            case SemanticExpression.Local local
                when definitions.TryGetValue(local.Id, out var defined)
                    && defined is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var lCond, var lTaken, var lOther] }
                    && Decompose(lTaken, definitions, atoms, depth + 1, wordBits) is { } lTakenBits
                    && Decompose(lOther, definitions, atoms, depth + 1, wordBits) is { } lOtherBits
                    && SelectBits(lCond, lTakenBits, lOtherBits, atoms) is { } lSelectedBits:
                return lSelectedBits;
            case SemanticExpression.Local local
                when definitions.TryGetValue(local.Id, out var defined)
                    && defined is SemanticExpression.Binary { Operator: "|" or "&" or "<<" or ">>u" or "+" or "-" or "*" }
                        or SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "truncate" or "cast" or "copy" or "int_convert" or "uint_convert" or "bit_cast" }
                        or SemanticExpression.Call { DisplayName: "SingleToInt32Bits" or "SingleToUInt32Bits" or "DoubleToInt64Bits" or "DoubleToUInt64Bits", Arguments.Length: 1 }
                        or SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" or "arm64.bfxil" or "arm64.ubfiz" or "arm64.ubfx" or "arm64.sbfiz" or "insert.compound_part" }
                    && Decompose(defined, definitions, atoms, depth + 1, wordBits) is { } expanded:
                return expanded;
        }

        // 在位运算内部出现 HFA 值类型（例如 clang 的 `fmov w8, s0; orr x8, x8, x9, lsl #32` 在 HFA 折叠后写成
        // `v0:val Vector3 | (v0.z << 32)`）：w 寄存器只取 s0（偏移 0 的 32 位 float 首字段），高 32 位零扩展。
        if (depth > 0 && atoms.HfaFirstFloatField?.Invoke(expression) is { } hfaHead)
        {
            return AtomBits(hfaHead, atoms, wordBits);
        }

        return AtomBits(expression, atoms, wordBits);
    }

    private static SemanticExpression? HfaHeadFloatField(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (expression.Type is not TypeConstraint.ManagedValue { Type: var key }
            || FactDbSemanticAdapters.IsPrimitiveValueType(key)
            || (lookup as IAbiLayoutClassifier)?.Classify(expression.Type) is not { IsHomogeneousFloatingAggregate: true }
            || lookup.FindInstanceField(key, 0, context) is not { Type: TypeConstraint.Float { Width: 32 } } head)
        {
            return null;
        }

        return new SemanticExpression.Field(head.Key, expression, false, head.Type, expression.Evidence);
    }

    private static int? InsertPartLaneBits(SemanticExpression.RuntimeIntrinsic insertPart, SemanticExpression element)
    {
        if (insertPart.AccessWidth is 1 or 2 or 4 or 8)
        {
            return insertPart.AccessWidth * 8;
        }

        return element.Type switch
        {
            TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width,
            TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width,
            _ => null
        };
    }

    /// <summary>两臂按位归并：同位保留，(1, 0)/(0, 1) 位归为布尔条件原子；其他分歧返回 null。</summary>
    private static BitSource[]? SelectBits(
        SemanticExpression condition,
        BitSource[] taken,
        BitSource[] other,
        Atoms atoms)
    {
        var result = new BitSource[Bits];
        var positiveAtom = -1;
        var negativeAtom = -1;
        for (var bit = 0; bit < Bits; bit++)
        {
            var (t, f) = (taken[bit], other[bit]);
            if (t == f)
            {
                result[bit] = t;
                continue;
            }

            if (t.Kind == BitSource.One && f.Kind == BitSource.Zero)
            {
                if (positiveAtom < 0)
                {
                    positiveAtom = InternAtom(EnsureBoolCondition(condition), atoms);
                }

                result[bit] = new BitSource(BitSource.FromAtom, positiveAtom, 0);
                continue;
            }

            if (t.Kind == BitSource.Zero && f.Kind == BitSource.One)
            {
                if (negativeAtom < 0)
                {
                    var boolCond = EnsureBoolCondition(condition);
                    var negated = new SemanticExpression.Unary("!", boolCond, new TypeConstraint.Integer(1, Signedness.Unsigned, condition.Evidence), condition.Evidence);
                    negativeAtom = InternAtom(negated, atoms);
                }

                result[bit] = new BitSource(BitSource.FromAtom, negativeAtom, 0);
                continue;
            }

            return null;
        }

        return result;

        static SemanticExpression EnsureBoolCondition(SemanticExpression expr) =>
            expr.Type is TypeConstraint.Integer { Width: 1 }
                ? expr
                : new SemanticExpression.Binary(
                    "!=",
                    expr,
                    new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, expr.Evidence), expr.Evidence),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, expr.Evidence),
                    expr.Evidence);

        static int InternAtom(SemanticExpression expr, Atoms list)
        {
            var found = list.FindIndex(existing => SemanticDefinitions.StructurallyEqual(existing, expr));
            if (found >= 0)
            {
                return found;
            }

            list.Add(expr);
            return list.Count - 1;
        }
    }

    /// <summary>
    /// 多段字节拼成的 16/32/64 位整数字段（如 <c>ProperBitConverter.ToDecimal</c> / <c>ToGuid</c> 从 <c>byte[]</c> 逐字节组装出 <c>flags/hi/lo/mid</c>）：
    /// 按字节对齐切分成连续同源段与常量段，用位精确的无符号移位按位或还原字段值。
    /// </summary>
    private static SemanticExpression? ComposeFieldBytes(
        BitSource[] bits,
        int low,
        int width,
        TypeConstraint fieldType,
        Atoms atoms,
        EvidenceSet evidence)
    {
        if (fieldType is not TypeConstraint.Integer { Width: 16 or 32 or 64 }
            || low % 8 != 0
            || width % 8 != 0)
        {
            return null;
        }

        var totalBytes = width / 8;
        var arithmeticBits = Math.Max(32, width);
        var arithmeticType = new TypeConstraint.Integer(arithmeticBits, Signedness.Unsigned, evidence);
        var shiftCountType = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var terms = new List<SemanticExpression>();
        var pos = 0;
        while (pos < totalBytes)
        {
            var bitStart = low + pos * 8;
            var head = bits[bitStart];
            if (head.Kind is BitSource.Zero or BitSource.One)
            {
                ulong constVal = 0;
                var end = pos;
                while (end < totalBytes)
                {
                    var allConst = true;
                    ulong byteVal = 0;
                    for (var b = 0; b < 8; b++)
                    {
                        var cur = bits[low + end * 8 + b];
                        if (cur.Kind == BitSource.One)
                        {
                            byteVal |= 1UL << b;
                        }
                        else if (cur.Kind != BitSource.Zero)
                        {
                            allConst = false;
                            break;
                        }
                    }

                    if (!allConst)
                    {
                        break;
                    }

                    constVal |= byteVal << ((end - pos) * 8);
                    end++;
                }

                if (end == pos)
                {
                    return null;
                }

                if (constVal != 0)
                {
                    terms.Add(new SemanticExpression.Constant((long)(constVal << (pos * 8)), arithmeticType, evidence));
                }

                pos = end;
                continue;
            }

            if (head.Kind != BitSource.FromAtom || head.Index % 8 != 0)
            {
                return null;
            }

            var atomExpr = atoms[head.Atom];
            if (atomExpr.Type is TypeConstraint.Float or TypeConstraint.ManagedReference or TypeConstraint.ManagedValue)
            {
                return null;
            }

            var runBytes = 0;
            while (pos + runBytes < totalBytes)
            {
                var ok = true;
                for (var b = 0; b < 8; b++)
                {
                    var cur = bits[low + (pos + runBytes) * 8 + b];
                    if (cur.Kind != BitSource.FromAtom || cur.Atom != head.Atom || cur.Index != head.Index + runBytes * 8 + b)
                    {
                        ok = false;
                        break;
                    }
                }

                if (!ok)
                {
                    break;
                }

                runBytes++;
            }

            if (runBytes is not (1 or 2 or 4))
            {
                return null;
            }

            SemanticExpression piece = atomExpr;
            if (head.Index > 0)
            {
                piece = new SemanticExpression.Binary(
                    ">>u",
                    piece,
                    new SemanticExpression.Constant((long)head.Index, shiftCountType, evidence),
                    piece.Type is TypeConstraint.Integer ? piece.Type : arithmeticType,
                    evidence);
            }

            var pieceType = new TypeConstraint.Integer(runBytes * 8, Signedness.Unsigned, evidence);
            if (piece.Type is not TypeConstraint.Integer { Width: var pw, Signedness: Signedness.Unsigned } || pw != runBytes * 8)
            {
                piece = new SemanticExpression.Unary("int_convert", piece, pieceType, evidence);
            }

            var shift = pos * 8;
            if (shift == 0)
            {
                if (arithmeticBits > runBytes * 8)
                {
                    piece = new SemanticExpression.Unary("zero_extend", piece, arithmeticType, evidence);
                }

                terms.Add(piece);
            }
            else
            {
                var left = arithmeticBits == 64 && runBytes == 4 && shift < 32
                    ? new SemanticExpression.Unary("zero_extend", piece, arithmeticType, evidence)
                    : piece;
                terms.Add(new SemanticExpression.Binary(
                    "<<",
                    left,
                    new SemanticExpression.Constant((long)shift, shiftCountType, evidence),
                    arithmeticType,
                    evidence));
            }

            pos += runBytes;
        }

        if (terms.Count < 2)
        {
            return null;
        }

        var combined = terms[0];
        for (var i = 1; i < terms.Count; i++)
        {
            combined = new SemanticExpression.Binary("|", combined, terms[i], arithmeticType, evidence);
        }

        return TypeConstraintShape.Same(combined.Type, fieldType)
            ? combined
            : new SemanticExpression.Unary("cast", combined, fieldType, evidence);
    }

    /// <summary>
    /// 未能按位拆开的单一原子若是直接作用于托管值类型上的掩码/算术/移位/转换（如 <c>0xFFFFFFFF &amp; areaIndexes</c> 截取子结构体
    /// 或 <c>(long)range + 1</c> 对打包结构体做算术），绝不能将其硬拆成 <c>new T((T0)expr, (T1)(expr &gt;&gt; 16))</c>：
    /// 这类表达式必须留给按结构体布局工作的 <see cref="RegisterWordFieldFolding"/> 精确投影为子字段。
    /// 仅当原子是纯标量位拼装（如 SWAR 加法 <c>(a.x + b.x) | ...</c>）时才允许逐字段切片构造。
    /// </summary>
    private static bool IsOpaqueStructMaskOrArithmetic(SemanticExpression atom) =>
        atom switch
        {
            SemanticExpression.Unary { Operand: var inner } =>
                inner.Type is TypeConstraint.ManagedValue || IsOpaqueStructMaskOrArithmetic(inner),
            SemanticExpression.Binary { Operator: not "|", Left: var left, Right: var right } =>
                left.Type is TypeConstraint.ManagedValue
                || right.Type is TypeConstraint.ManagedValue
                || IsOpaqueStructMaskOrArithmetic(left)
                || IsOpaqueStructMaskOrArithmetic(right),
            _ => false
        };

    private static int? FieldSizeOf(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context, int pointerBytes) =>
        type is TypeConstraint.ManagedValue { Type: var nested } && !FactDbSemanticAdapters.IsPrimitiveValueType(nested)
            ? lookup.UnboxedInstanceSize(nested, context)
            : FieldBytes(type, pointerBytes);

    private static int PrimitiveWidth(string name) =>
        name switch
        {
            "Boolean" => 1,
            "Byte" or "SByte" => 8,
            "Int16" or "UInt16" or "Char" => 16,
            "Int32" or "UInt32" or "Single" => 32,
            "Int64" or "UInt64" or "Double" => 64,
            _ => 0
        };

    private static BitSource[] ConstantBits(ulong value)
    {
        var bits = new BitSource[Bits];
        for (var bit = 0; bit < Bits; bit++)
        {
            bits[bit] = BitSource.Constant(((value >> bit) & 1) != 0);
        }

        return bits;
    }

    /// <summary>一颗这种类型的值在通用寄存器里占低几位（负数：占低 |n| 位、再往上说不清；0：说不清）。</summary>
    /// <param name="wordBits">两格寄存器的一格：别的类型（引用 / 指针、没定型的值、小值类型）在 X 寄存器里占几位，0 为说不清。</param>
    private static int ValueBits(TypeConstraint type, Func<TypeConstraint, int>? wordBits) =>
        type switch
        {
            TypeConstraint.Integer { Width: 32 or 64 } integer => integer.Width,
            TypeConstraint.Integer { Width: 8 or 16 } narrow => narrow.Width,
            TypeConstraint.Enum { Underlying.Width: 8 or 16 or 32 or 64 } enumeration => enumeration.Underlying.Width,
            // bool 在寄存器里就是 0 / 1，其余位为 0。
            TypeConstraint.Integer { Width: 1 } => 1,
            // 浮点寄存器经 fmov 进通用寄存器：它的位型（S 写入的高位清零）。
            TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width,
            // 基元的托管写法（按接收者代换出来的 `KeyValuePair<Currency, int>.Value` / `Nullable<bool>.value`）：和整数 / 浮点同宽。
            TypeConstraint.ManagedValue { Type: { Namespace: "System" } primitive } when PrimitiveWidth(primitive.Name) is > 0 and var primitiveBits => primitiveBits,
            _ => wordBits?.Invoke(type) ?? 0
        };

    /// <param name="wordBits">见 <see cref="ValueBits"/>。</param>
    private static BitSource[]? AtomBits(SemanticExpression expression, Atoms atoms, Func<TypeConstraint, int>? wordBits = null)
    {
        var width = ValueBits(expression.Type, wordBits);
        if (width == 0 && wordBits is null && atoms.StructBits is { } structBits)
        {
            width = structBits(expression.Type);
        }

        if (width == 0)
        {
            return null;
        }

        // 负数：这颗值占低 |width| 位，再往上说不清（寄存器里一颗比它窄的结构体，没写到的位 ABI 不保证）。
        var opaqueAbove = width < 0;
        width = Math.Abs(width);

        var atom = atoms.FindIndex(existing => SemanticDefinitions.StructurallyEqual(existing, expression));
        if (atom < 0)
        {
            atoms.Add(expression);
            atom = atoms.Count - 1;
        }

        // 有符号的窄值（short / sbyte 的调用结果、ldrsh 读出的）宽度以上是符号位的拷贝，ABI 也不保证：说不清，
        // 要靠外面的掩码或 bfi 盖掉（`bfi x0, x23, #16, #16` 拼 short 对时以 x0 为底）。
        var above = opaqueAbove
                || expression.Type is TypeConstraint.Integer { Width: 8 or 16, Signedness: Signedness.Signed }
                    or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "SByte" or "Int16" } }
            ? new BitSource(BitSource.Opaque, -1, -1)
            : BitSource.Constant(false);

        // 严格无符号值域推导：即使多定义局部声明为 ulong/int（例如 tk2dTextMesh 中每臂均为 `(byteA * byteB) / 255`），
        // 若可证全部运行期取值均落在 `[0, maxVal]` 且高位恒为 0，则直接将有效位宽收紧到 BitWidth(maxVal) 并将更高位标为 0。
        if (!atoms.TrackPhysicalBits && !opaqueAbove
            && expression.Type is TypeConstraint.Integer or TypeConstraint.Unknown
            && TryProvenUnsignedMax(expression, atoms, [], 0) is { } maxVal)
        {
            var provenBits = maxVal == 0 ? 0 : 64 - BitOperations.LeadingZeroCount(maxVal);
            if (provenBits > 0 && provenBits < width)
            {
                width = provenBits;
                above = BitSource.Constant(false);
            }
        }

        var bits = new BitSource[Bits];
        for (var bit = 0; bit < Bits; bit++)
        {
            // W 寄存器写入把高 32 位清零；更窄的无符号值也是零扩展。
            bits[bit] = bit < width ? new BitSource(BitSource.FromAtom, atom, bit) : above;
        }

        return bits;
    }

    /// <summary>
    /// 严格保守的无符号上界推导：若可证明表达式在所有运行路径下均满足 <c>0 &lt;= value &lt;= max</c>，返回 <c>max</c>；否则返回 null。
    /// 仅基于类型位宽、非负常量、防溢出的无符号算术/位运算以及非取址多定义局部的逐定义上界并集。
    /// </summary>
    private static ulong? TryProvenUnsignedMax(
        SemanticExpression expression,
        Atoms atoms,
        HashSet<int> visiting,
        int depth)
    {
        if (depth > 10)
        {
            return null;
        }

        var typeBound = TypeUnsignedMax(expression.Type);
        ulong? exprBound = null;

        switch (expression)
        {
            case SemanticExpression.Constant constant
                when SemanticConstants.TryInt64(constant, out var raw) && constant.Value is not (float or double):
            {
                if (raw >= 0)
                {
                    exprBound = (ulong)raw;
                }
                else if (constant.Type is TypeConstraint.Integer { Width: (8 or 16 or 32) and var cw, Signedness: Signedness.Unsigned })
                {
                    exprBound = unchecked((ulong)raw) & ((1UL << cw) - 1);
                }

                break;
            }
            case SemanticExpression.Local local
                when atoms.AddressTakenLocals is null || !atoms.AddressTakenLocals.Contains(local.Id):
            {
                if (!visiting.Add(local.Id))
                {
                    break;
                }

                try
                {
                    if (atoms.MultiDefs is not null
                        && atoms.MultiDefs.TryGetValue(local.Id, out var byBlock)
                        && byBlock.Count > 0)
                    {
                        ulong maxDef = 0;
                        var anyDef = false;
                        var allBounded = true;
                        foreach (var list in byBlock.Values)
                        {
                            foreach (var rhs in list)
                            {
                                anyDef = true;
                                if (TryProvenUnsignedMax(rhs, atoms, visiting, depth + 1) is not { } defMax)
                                {
                                    allBounded = false;
                                    break;
                                }

                                if (defMax > maxDef)
                                {
                                    maxDef = defMax;
                                }
                            }

                            if (!allBounded)
                            {
                                break;
                            }
                        }

                        if (anyDef && allBounded)
                        {
                            exprBound = maxDef;
                        }
                    }
                    else if (atoms.Definitions.TryGetValue(local.Id, out var singleDef))
                    {
                        exprBound = TryProvenUnsignedMax(singleDef, atoms, visiting, depth + 1);
                    }
                }
                finally
                {
                    visiting.Remove(local.Id);
                }

                break;
            }
            case SemanticExpression.Unary { Operator: "zero_extend" or "uint_convert" or "copy" } u:
                exprBound = TryProvenUnsignedMax(u.Operand, atoms, visiting, depth + 1);
                break;
            case SemanticExpression.Unary { Operator: "cast" or "int_convert" or "truncate" } u
                when u.Type is TypeConstraint.Integer { Width: (8 or 16 or 32 or 64) and var toW, Signedness: var toSign }:
            {
                var inner = TryProvenUnsignedMax(u.Operand, atoms, visiting, depth + 1);
                if (toSign == Signedness.Unsigned)
                {
                    var mask = toW == 64 ? ulong.MaxValue : (1UL << toW) - 1;
                    exprBound = inner is { } iv ? Math.Min(iv, mask) : mask;
                }
                else if (inner is { } signedInner)
                {
                    var maxSigned = (1UL << (toW - 1)) - 1;
                    if (signedInner <= maxSigned)
                    {
                        exprBound = signedInner;
                    }
                }

                break;
            }
            case SemanticExpression.Binary { Operator: "&" } mask:
            {
                var leftMax = TryProvenUnsignedMax(mask.Left, atoms, visiting, depth + 1);
                var rightMax = TryProvenUnsignedMax(mask.Right, atoms, visiting, depth + 1);
                if (leftMax is not null && rightMax is not null)
                {
                    exprBound = Math.Min(leftMax.Value, rightMax.Value);
                }
                else
                {
                    exprBound = leftMax ?? rightMax;
                }

                break;
            }
            case SemanticExpression.Binary { Operator: "|" or "^" } bitop:
            {
                if (TryProvenUnsignedMax(bitop.Left, atoms, visiting, depth + 1) is { } lm
                    && TryProvenUnsignedMax(bitop.Right, atoms, visiting, depth + 1) is { } rm)
                {
                    var combined = lm | rm;
                    exprBound = combined == 0 ? 0UL : (1UL << (64 - BitOperations.LeadingZeroCount(combined))) - 1;
                }

                break;
            }
            case SemanticExpression.Binary { Operator: ">>u" } shr
                when SemanticConstants.TryInt64(shr.Right, out var amount) && amount is >= 0 and < 64:
            {
                var leftMax = TryProvenUnsignedMax(shr.Left, atoms, visiting, depth + 1);
                if (leftMax is null && shr.Left.Type is TypeConstraint.Integer { Width: (32 or 64) and var lw })
                {
                    leftMax = lw == 64 ? ulong.MaxValue : uint.MaxValue;
                }

                if (leftMax is { } lv)
                {
                    exprBound = lv >> (int)amount;
                }

                break;
            }
            case SemanticExpression.Binary { Operator: ">>" } sar
                when SemanticConstants.TryInt64(sar.Right, out var amount) && amount is >= 0 and < 64
                    && TryProvenUnsignedMax(sar.Left, atoms, visiting, depth + 1) is { } sarMax:
            {
                // 仅当左操作数可证非负（符号位为 0）时，算术右移才严格等价于逻辑右移。
                var opWidth = sar.Left.Type is TypeConstraint.Integer { Width: (8 or 16 or 32 or 64) and var sw } ? sw : 64;
                if (sarMax <= (1UL << (opWidth - 1)) - 1)
                {
                    exprBound = sarMax >> (int)amount;
                }

                break;
            }
            case SemanticExpression.Binary { Operator: "+" } add:
            {
                if (TryProvenUnsignedMax(add.Left, atoms, visiting, depth + 1) is { } lm
                    && TryProvenUnsignedMax(add.Right, atoms, visiting, depth + 1) is { } rm
                    && MaxNonOverflowValue(add.Type) is { } limit
                    && (UInt128)lm + (UInt128)rm <= limit)
                {
                    exprBound = lm + rm;
                }

                break;
            }
            case SemanticExpression.Binary { Operator: "*" } mul:
            {
                if (TryProvenUnsignedMax(mul.Left, atoms, visiting, depth + 1) is { } lm
                    && TryProvenUnsignedMax(mul.Right, atoms, visiting, depth + 1) is { } rm
                    && MaxNonOverflowValue(mul.Type) is { } limit
                    && (UInt128)lm * (UInt128)rm <= limit)
                {
                    exprBound = lm * rm;
                }

                break;
            }
            case SemanticExpression.Binary { Operator: "/" or "/u" } div
                when SemanticConstants.TryInt64(div.Right, out var divisor) && divisor > 0
                    && TryProvenUnsignedMax(div.Left, atoms, visiting, depth + 1) is { } numMax:
                exprBound = numMax / (ulong)divisor;
                break;
            case SemanticExpression.Binary { Operator: "%" or "%u" } rem
                when SemanticConstants.TryInt64(rem.Right, out var modulus) && modulus > 0
                    && TryProvenUnsignedMax(rem.Left, atoms, visiting, depth + 1) is { } remLeft:
                exprBound = Math.Min(remLeft, (ulong)modulus - 1);
                break;
            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var taken, var other] }:
            {
                if (TryProvenUnsignedMax(taken, atoms, visiting, depth + 1) is { } tm
                    && TryProvenUnsignedMax(other, atoms, visiting, depth + 1) is { } fm)
                {
                    exprBound = Math.Max(tm, fm);
                }

                break;
            }
            case SemanticExpression.Call { Receiver: null, DisplayName: "Min" or "Max", Method.DeclaringType.Name: "Math" or "Mathf" or "MathF", Arguments: [var argA, var argB] } mathCall:
            {
                if (TryProvenUnsignedMax(argA, atoms, visiting, depth + 1) is { } am
                    && TryProvenUnsignedMax(argB, atoms, visiting, depth + 1) is { } bm)
                {
                    exprBound = mathCall.DisplayName == "Min" ? Math.Min(am, bm) : Math.Max(am, bm);
                }

                break;
            }
        }

        if (typeBound is not null && exprBound is not null)
        {
            return Math.Min(typeBound.Value, exprBound.Value);
        }

        return exprBound ?? typeBound;

        static ulong? TypeUnsignedMax(TypeConstraint type) => type switch
        {
            TypeConstraint.Integer { Width: 1 } => 1UL,
            TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned } => byte.MaxValue,
            TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned } => ushort.MaxValue,
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => uint.MaxValue,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } } => 1UL,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Byte" } } => byte.MaxValue,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt16" or "Char" } } => ushort.MaxValue,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt32" } } => uint.MaxValue,
            _ => null
        };

        static ulong? MaxNonOverflowValue(TypeConstraint type) => type switch
        {
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => uint.MaxValue,
            TypeConstraint.Integer { Width: 32 } => int.MaxValue,
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => ulong.MaxValue,
            TypeConstraint.Integer { Width: 64 } => long.MaxValue,
            TypeConstraint.Unknown => ulong.MaxValue,
            _ => null
        };
    }

    /// <summary>
    /// <c>orr x1, x22, x19</c>，x19 只有高半（<c>j &lt;&lt; 32</c>）、x22 是加宽成 64 位的 int 计数器：高半能这样拼，x22 的高半必是 0（LLVM 证过非负才这么写）。
    /// 寄存器宽的那颗值只算低半；不是整颗 64 位的值就原样。
    /// </summary>
    private static BitSource[] LowWordUnder(BitSource[] value, BitSource[] other)
    {
        for (var bit = 0; bit < 32; bit++)
        {
            if (other[bit].Kind != BitSource.Zero)
            {
                return value;
            }
        }

        for (var bit = 32; bit < Bits; bit++)
        {
            if (value[bit].Kind != BitSource.FromAtom || value[bit].Atom != value[0].Atom || value[bit].Index != bit)
            {
                return value;
            }
        }

        return value[0].Kind == BitSource.FromAtom ? And(value, 0xFFFFFFFFUL) : value;
    }

    private static BitSource[]? Or(BitSource[] left, BitSource[] right, bool additive)
    {
        var bits = new BitSource[Bits];
        for (var bit = 0; bit < Bits; bit++)
        {
            var (a, b) = (left[bit], right[bit]);
            if (a.Kind == BitSource.Zero)
            {
                bits[bit] = b;
            }
            else if (b.Kind == BitSource.Zero)
            {
                bits[bit] = a;
            }
            else if (!additive && (a.Kind == BitSource.One || b.Kind == BitSource.One))
            {
                bits[bit] = BitSource.Constant(true);
            }
            else
            {
                // 两边在同一位上都可能是 1：或可能相同，加法会进位。说不清。
                return null;
            }
        }

        return bits;
    }

    /// <summary>
    /// 64 位加法 <c>L + R</c> 若有一侧低 32 位恒为 0，则位 31 向位 32 数学上绝无进位：
    /// 低 32 位保留非零一侧，高 32 位等于两侧高半 32 位字的模 2^32 加法（后续由 <see cref="RegisterValueFieldShiftFolding"/> 投回字段）。
    /// </summary>
    private static BitSource[]? AddUpperWordCarryFree(
        BitSource[] left,
        BitSource[] right,
        Atoms atoms,
        EvidenceSet evidence)
    {
        static bool LowWordZero(BitSource[] value)
        {
            for (var bit = 0; bit < 32; bit++)
            {
                if (value[bit].Kind != BitSource.Zero)
                {
                    return false;
                }
            }

            return true;
        }

        if (!LowWordZero(left) && !LowWordZero(right))
        {
            return null;
        }

        if (ExtractWord32(left, 32, atoms, evidence) is not { } hiLeft
            || ExtractWord32(right, 32, atoms, evidence) is not { } hiRight)
        {
            return null;
        }

        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var sum = new SemanticExpression.Binary("+", hiLeft, hiRight, i32, evidence);
        var sumAtom = atoms.FindIndex(existing => SemanticDefinitions.StructurallyEqual(existing, sum));
        if (sumAtom < 0)
        {
            atoms.Add(sum);
            sumAtom = atoms.Count - 1;
        }
        var result = new BitSource[Bits];
        for (var bit = 0; bit < 32; bit++)
        {
            result[bit] = left[bit].Kind == BitSource.Zero ? right[bit] : left[bit];
            result[32 + bit] = new BitSource(BitSource.FromAtom, sumAtom, bit);
        }

        return result;
    }

    /// <summary>
    /// 64 位减法 <c>L - R</c> 若右操作数低 32 位恒为 0，则位 31 向位 32 绝无借位：
    /// 低 32 位保持 <c>L</c>，高 32 位精确等于两高半 32 位字模 2^32 相减（如 64 位打包 <c>Vector3i.operator -</c>）。
    /// </summary>
    private static BitSource[]? SubUpperWordBorrowFree(
        BitSource[] left,
        BitSource[] right,
        Atoms atoms,
        EvidenceSet evidence)
    {
        for (var bit = 0; bit < 32; bit++)
        {
            if (right[bit].Kind != BitSource.Zero)
            {
                return null;
            }
        }

        if (ExtractWord32(left, 32, atoms, evidence) is not { } hiLeft
            || ExtractWord32(right, 32, atoms, evidence) is not { } hiRight)
        {
            return null;
        }

        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var diff = new SemanticExpression.Binary("-", hiLeft, hiRight, i32, evidence);
        var diffAtom = atoms.FindIndex(existing => SemanticDefinitions.StructurallyEqual(existing, diff));
        if (diffAtom < 0)
        {
            atoms.Add(diff);
            diffAtom = atoms.Count - 1;
        }

        var result = new BitSource[Bits];
        for (var bit = 0; bit < 32; bit++)
        {
            result[bit] = left[bit];
            result[32 + bit] = new BitSource(BitSource.FromAtom, diffAtom, bit);
        }

        return result;
    }

    /// <summary>
    /// 64 位乘法 <c>L * R</c> 若一侧低 32 位恒为 0（形如 <c>H * 2^32</c>），则模 2^64 乘积的低 32 位恒为 0，
    /// 高 32 位精确等于 <c>(H * (other mod 2^32)) mod 2^32</c>（例如 LLVM 对 <c>Vector3i.Scale</c> 生成的
    /// <c>(a &amp; 0xFFFFFFFF00000000UL) * (b &gt;&gt;u 32)</c>）。
    /// </summary>
    private static BitSource[]? MulUpperWordShifted(
        BitSource[] left,
        BitSource[] right,
        Atoms atoms,
        EvidenceSet evidence)
    {
        static bool LowWordZero(BitSource[] value)
        {
            for (var bit = 0; bit < 32; bit++)
            {
                if (value[bit].Kind != BitSource.Zero)
                {
                    return false;
                }
            }

            return true;
        }

        SemanticExpression? lhs32;
        SemanticExpression? rhs32;
        if (LowWordZero(left))
        {
            lhs32 = ExtractWord32(left, 32, atoms, evidence);
            rhs32 = ExtractWord32(right, 0, atoms, evidence);
        }
        else if (LowWordZero(right))
        {
            lhs32 = ExtractWord32(left, 0, atoms, evidence);
            rhs32 = ExtractWord32(right, 32, atoms, evidence);
        }
        else
        {
            return null;
        }

        if (lhs32 is null || rhs32 is null)
        {
            return null;
        }

        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var product = new SemanticExpression.Binary("*", lhs32, rhs32, i32, evidence);
        var prodAtom = atoms.FindIndex(existing => SemanticDefinitions.StructurallyEqual(existing, product));
        if (prodAtom < 0)
        {
            atoms.Add(product);
            prodAtom = atoms.Count - 1;
        }

        var result = new BitSource[Bits];
        for (var bit = 0; bit < 32; bit++)
        {
            result[bit] = BitSource.Constant(false);
            result[32 + bit] = new BitSource(BitSource.FromAtom, prodAtom, bit);
        }

        return result;
    }

    private static SemanticExpression? ExtractWord32(
        BitSource[] bits,
        int startBit,
        Atoms atoms,
        EvidenceSet evidence)
    {
        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var allConstant = true;
        uint constantValue = 0;
        for (var bit = 0; bit < 32; bit++)
        {
            var source = bits[startBit + bit];
            if (source.Kind == BitSource.One)
            {
                constantValue |= 1u << bit;
            }
            else if (source.Kind != BitSource.Zero)
            {
                allConstant = false;
                break;
            }
        }

        if (allConstant)
        {
            return new SemanticExpression.Constant(unchecked((int)constantValue), i32, evidence);
        }

        var first = bits[startBit];
        if (first.Kind != BitSource.FromAtom || first.Index is not (0 or 32))
        {
            return null;
        }

        for (var bit = 1; bit < 32; bit++)
        {
            var current = bits[startBit + bit];
            if (current.Kind != BitSource.FromAtom || current.Atom != first.Atom || current.Index != first.Index + bit)
            {
                return null;
            }
        }

        var atom = atoms[first.Atom];
        if (first.Index == 0)
        {
            return atom.Type is TypeConstraint.Integer { Width: 32 }
                ? atom
                : new SemanticExpression.Unary("truncate", atom, i32, evidence);
        }

        return new SemanticExpression.Binary(
            ">>u",
            atom,
            new SemanticExpression.Constant(32L, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
            i32,
            evidence);
    }

    private static BitSource[] And(BitSource[] value, ulong mask)
    {
        var bits = new BitSource[Bits];
        for (var bit = 0; bit < Bits; bit++)
        {
            bits[bit] = ((mask >> bit) & 1) != 0 ? value[bit] : BitSource.Constant(false);
        }

        return bits;
    }

    private static BitSource[] ShiftLeft(BitSource[] value, int amount)
    {
        var bits = new BitSource[Bits];
        for (var bit = 0; bit < Bits; bit++)
        {
            bits[bit] = bit >= amount ? value[bit - amount] : BitSource.Constant(false);
        }

        return bits;
    }

    private static BitSource[] ShiftRight(BitSource[] value, int amount)
    {
        var bits = new BitSource[Bits];
        for (var bit = 0; bit < Bits; bit++)
        {
            bits[bit] = bit + amount < Bits ? value[bit + amount] : BitSource.Constant(false);
        }

        return bits;
    }

    /// <summary>将泛型代换留下的基元 ManagedValue（如 <c>Nullable&lt;bool&gt;.value</c> 的 <c>val System.Boolean</c>）归一为标量类型约束。</summary>
    private static TypeConstraint NormalizePrimitiveFieldType(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: var name } }
            ? name switch
            {
                "Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, type.Evidence),
                "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, type.Evidence),
                "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, type.Evidence),
                "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, type.Evidence),
                "UInt16" or "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, type.Evidence),
                "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, type.Evidence),
                "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, type.Evidence),
                "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, type.Evidence),
                "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, type.Evidence),
                "Single" => new TypeConstraint.Float(32, type.Evidence),
                "Double" => new TypeConstraint.Float(64, type.Evidence),
                _ => type
            }
            : type;

    /// <summary>标量或枚举字段（含 metadata 中表示为 ManagedValue 的基元与枚举类型）在结构体中的字节宽；引用/复合结构体返回 null。</summary>
    private static int? ScalarFieldBytes(TypeConstraint type, IInstanceFieldLookup? lookup, TypeKey context, int pointerBytes) =>
        NormalizePrimitiveFieldType(type) switch
        {
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
            TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
            TypeConstraint.Enum { Underlying: var underlying } => FieldBytes(underlying, pointerBytes),
            TypeConstraint.ManagedValue { Type: var key }
                when lookup is not null
                    && lookup.UnboxedInstanceSize(key, context) is int enumBytes and (1 or 2 or 4 or 8)
                    && lookup.ValueTypeInstanceFields(key, context) is { } layout
                    && ValueImageDecoding.IsEnumLayout(layout) => enumBytes,
            _ => null
        };

    private static int? FieldBytes(TypeConstraint type, int pointerBytes) =>
        NormalizePrimitiveFieldType(type) switch
        {
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
            TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
            TypeConstraint.Enum { Underlying: var underlying } => FieldBytes(underlying, pointerBytes),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerBytes,
            _ => null
        };
}
