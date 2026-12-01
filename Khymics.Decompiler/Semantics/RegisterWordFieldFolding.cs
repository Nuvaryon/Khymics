using System.Collections.Immutable;
using System.Numerics;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RegisterWordFieldFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 寄存器里的小值类型被当成标量读。AAPCS64 把不超过 16 字节的非 HFA 聚合按内存布局装进一或两个通用寄存器：
/// 第 k 个寄存器字的第 b 字节就是值的第 8k+b 字节。于是整颗 <c>v</c> 当整数 / 浮点用（首个寄存器字）、
/// <c>v &gt;&gt;u 32</c>、<c>load.register_lane(v, 1)</c> 以及它们的截断，都是值里某个偏移上的一段字节。
/// 消费处给出要读的宽度和种类——HFA 构造的分量（<c>new Vector3(…)</c> 的 float）、标量形参、截断的目标整数、
/// 一次标量运算 / 比较的操作数（HFA 在 q 寄存器里整颗装着，<c>fmul s8, s9, s0</c> 只用 lane 0）——
/// 按「字节偏移 + 这个种类」在布局里找字段（可嵌套进值类型字段，枚举停在枚举本身）。
/// 判据只用 ABI 与 metadata 布局，不看类型名。
/// </summary>
public static class RegisterWordFieldFolding
{
    private const int RegisterBytes = 8;

    public static RegisterWordFieldFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new RegisterWordFieldFoldingResult(method, 0);
        }

        var stale = RetypeScalarDefined(method, lookup);
        var first = Once(stale.Method, lookup);
        first = first with { Folded = first.Folded + stale.Folded };
        // 字段按原位插回折成整颗值之后，读这个寄存器的移位切片才看得出落在哪个字段上。
        if (first.Folded == 0
            || !method.Blocks.SelectMany(block => block.Statements).Any(statement => statement is SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi", Arguments: [{ Type: TypeConstraint.ManagedValue }, ..] }
            }))
        {
            return first;
        }

        var second = Once(first.Method, lookup);
        return new RegisterWordFieldFoldingResult(second.Method, first.Folded + second.Folded);
    }

    /// <summary>
    /// 定义是一次标量字段读（g3 MenuArtifactsInfo：<c>ldp w2, w1, [x19, #0xbc]</c> 的第 0 个 4 字节 lane 解成 <c>x2 = this.myInfo.state</c>），
    /// 用处却还按降层时位移上的宿主字段定成整颗值类型（<c>x2:val ArtifactItem</c>）：寄存器里装的就是那个字段，比值类型窄，用处的类型是旧的。
    /// 不改回来，下面「整颗值交给标量形参读首字段」会再投一次（<c>state.state</c>），声明也因定义与用处冲突退成 object。
    /// </summary>
    private static RegisterWordFieldFoldingResult RetypeScalarDefined(SemanticMethod method, IInstanceFieldLookup lookup)
    {
        var scalars = new Dictionary<int, TypeConstraint>();
        foreach (var (id, value) in SemanticDefinitions.Collect(method))
        {
            if (value is SemanticExpression.Field { Type: TypeConstraint.Integer or TypeConstraint.Float } field
                && Bytes(field.Type) is not null)
            {
                scalars[id] = field.Type;
            }
        }

        if (scalars.Count == 0)
        {
            return new RegisterWordFieldFoldingResult(method, 0);
        }

        var folded = 0;
        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement => SemanticExpressionRewrite.Statement(statement, expression =>
            {
                if (expression is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var held } } local
                    && scalars.TryGetValue(local.Id, out var scalar)
                    && !IsPrimitive(held)
                    && lookup.UnboxedInstanceSize(held) is int size
                    && size > Bytes(scalar))
                {
                    folded++;
                    return local with { Type = scalar };
                }

                return expression;
            }))]
        }).ToList();
        return folded == 0
            ? new RegisterWordFieldFoldingResult(method, 0)
            : new RegisterWordFieldFoldingResult(AccessPathFolding.WithBlocks(method, blocks), folded);
    }

    private static RegisterWordFieldFoldingResult Once(SemanticMethod method, IInstanceFieldLookup lookup)
    {
        var resolver = new AccessPathResolver(lookup, method.Method.DeclaringType);
        var parts = lookup as IValueTypePartLookup;
        var definitions = SemanticDefinitions.Collect(method);
        var stability = new SemanticValueStability(method);
        var words = new WideWords(method, definitions, lookup);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        ReachingDefinitions? reaching = null;
        HashSet<int>? word32 = null;
        Dictionary<int, int>? maskedUses = null;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var at = (block.Id, index);
                var scope = new Scope(
                    stability.DefinitionsAt(definitions, block.Id, index),
                    words,
                    id => (reaching ??= new ReachingDefinitions(method)).TryResolve(id, at, out var value) ? value : null);
                var count = 0;
                // 返回 bool 的方法把一次位测试的掩码本身当返回值（`ubfx x0, x1, #40, #1` 降成 `return v & (1 << 40)`）：读的是真值，就是 `!= 0`。
                if (statement is SemanticStatement.Return { Value: SemanticExpression.Binary { Operator: "&" } masked } returned
                    && IsBoolean(method.ReturnType)
                    && SemanticConstants.TryInt64(masked.Right, out _) | SemanticConstants.TryInt64(masked.Left, out _)
                    && new SemanticExpression.Binary(
                        "!=",
                        masked,
                        new SemanticExpression.Constant(0L, masked.Type, masked.Evidence),
                        method.ReturnType,
                        masked.Evidence) is var truth
                    && (BitTest(truth, lookup, resolver, scope) ?? MaskCompare(truth, lookup, resolver, scope)) is { } tested)
                {
                    statement = returned with { Value = tested };
                    count++;
                }

                // 整颗值赋给一个标量（`item2.lower = list[i]`，List<Range>.get_Item 经 x0 返回 4 字节的 Range）：发射端会写成按目标宽度截断，
                // 读的就是首个寄存器字里目标宽度的那个字段。整颗值右移 8k 位再赋给窄的目标同理（`bytes[1] = color >>u 8`：strb 只写低字节，
                // 是从第 k 字节起目标宽度的那个字段，Color32.g）。
                if (statement is SemanticStatement.Assign { Target: var target, Value: var assigned } assignment
                    && Scalar(target.Type)
                    && (RegisterWord(assigned, lookup)
                        || assigned is SemanticExpression.Binary { Operator: ">>u" or ">>", Left: var shifted } && RegisterWord(shifted, lookup)
                        // 先算好放进局部（`x23 = a >>u 16; …; t.y = x23`）：写到的字段说明读多宽。
                        || target is SemanticExpression.Field
                            && assigned is SemanticExpression.Local carried
                            && scope.Visible.TryGetValue(carried.Id, out var carriedValue)
                            && carriedValue is SemanticExpression.Binary { Operator: ">>u", Left: var carriedWhole }
                            && RegisterWord(carriedWhole, lookup)
                        || assigned is SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var produced } }
                            && !IsPrimitive(produced)
                            && !IsItsOnlyField(produced, lookup))
                    && Project(assigned, target.Type, lookup, resolver, scope) is { } projected)
                {
                    statement = assignment with { Value = projected };
                    count++;
                }

                // 小值类型目标（如 `bool? bool_ = valueTuple >>u 8`）接收的是另一颗打包值的一段字节切片：按目标值类型投影出对应字段。
                if (statement is SemanticStatement.Assign
                    {
                        Target: { Type: TypeConstraint.ManagedValue { Type: var wantedValue } },
                        Value: var assignedSlice
                    } valueAssignment
                    && !IsPrimitive(wantedValue)
                    && assignedSlice.Type is not TypeConstraint.ManagedValue
                    && ProjectValue(assignedSlice, wantedValue, lookup, resolver, scope) is { } projectedValue)
                {
                    statement = valueAssignment with { Value = projectedValue };
                    count++;
                }

                // 一枚寄存器字交给一颗引用 / 指针局部：两寄存器返回的值类型（x0:x1）的首字 `mov x20, x0`（整颗值当首字用）、
                // 第二字 `mov x23, x1`（`load.register_lane(v, 1)`）。那 8 个字节在布局里正好是一个引用 / 指针字段时，读到的就是那个字段
                //（Mirror SyncIDictionary：`IEnumerator<KeyValuePair<TKey, TValue>>.Current` 的两格是 Key、Value，以前留成
                // `(TKey)(object)item` 与 `load.register_lane(item, 1)`）。只按字节区间与布局判，宽度必须正好相等。
                // 「目标只装一枚寄存器字」是机器事实（它是一颗 64 位通用寄存器的值），不看它被标成的类型：成对读 `ldp x0, x1` 的令牌局部
                // 装着整颗 16 字节，降层把它标成引用——按类型认会把整颗值换成首字段（TowerModel.GetTemplateData 的返回值丢了 Item2）。
                if (statement is SemanticStatement.Assign { Target: var wordTarget, Value: var word } wordAssignment
                    && Pointer(wordTarget.Type)
                    && (wordTarget is SemanticExpression.Local wordLocal
                            && Analysis.Origins.OriginScope.IsGeneralRegisterWord(wordLocal) == true
                        || wordTarget is SemanticExpression.Field or SemanticExpression.ArrayElement)
                    && RegisterWord(word, lookup)
                    && Project(word, wordTarget.Type, lookup, resolver, scope) is { } wordField)
                {
                    statement = wordAssignment with { Value = wordField };
                    count++;
                }

                // 整颗小值类型进了一个整数局部，而这个局部的每处读都只取低 k 字节（`x & 0xFF`）：这次赋值读到的就是值里偏移 0、宽 k 的那个字段，
                // 不按局部自己的宽度找（DOTween.Init 的 `mov w20, w2` 把整颗 bool? 搬进 w20，汇合后只 `tst w20, #0xff`：是 hasValue，
                // 另一路就是 useSafeMode.HasValue；按 4 字节找不到字段，留成了 ToPointer(useSafeMode)）。
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.Integer { Width: > 8 } } narrowed,
                        Value: var usedWhole
                    } narrowedAssignment
                    && (WholeValue(usedWhole, lookup)
                        || usedWhole is SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var wholeType } }
                            && !IsPrimitive(wholeType)
                            && !IsItsOnlyField(wholeType, lookup))
                    && (maskedUses ??= MaskedUseBytes(method)).TryGetValue(narrowed.Id, out var usedBytes)
                    && Project(usedWhole, new TypeConstraint.Integer(usedBytes * 8, Signedness.Unsigned, usedWhole.Evidence), lookup, resolver, scope) is { } usedField)
                {
                    statement = narrowedAssignment with { Value = usedField };
                    count++;
                }

                // Nullable 的低字节掩码算好放进局部（Newtonsoft ShouldWriteReference 的 `bool? isReference` 拆成两颗寄存器：
                // `num = property.IsReference & 255` 是 hasValue，另一颗按第二字节读成 GetValueOrDefault()）：这不是位测试，结构化阶段那一步
                // （StructuredNullablePackedComparePass，只认条件里直接对整颗 Nullable 的 `(x & 255) != 0`）管不到，这里就投成 hasValue。
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: SemanticExpression.Binary { Operator: "&" } nullableMask
                    } nullableAssignment
                    && MaskedField(nullableMask, lookup, resolver, scope, nullableMembers: true) is { } hasValueField
                    && NullableMember(hasValueField is SemanticExpression.Unary { Operand: var extended } ? extended : hasValueField))
                {
                    statement = nullableAssignment with { Value = hasValueField };
                    count++;
                }

                // 64 位的类型是寄存器给的（`mov x22, x0`），这个局部别的定义都是 32 位的（`mov w22, w1`）：它是个 32 位的值，这条路上读的是首个 32 位字段。
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.Integer { Width: 64 } } merged,
                        Value: var image
                    } imageAssignment
                    && WholeValue(image, lookup)
                    && (word32 ??= Word32Locals(method)).Contains(merged.Id)
                    && Project(image, new TypeConstraint.Integer(32, Signedness.Signed, image.Evidence), lookup, resolver, scope) is { } lowWord)
                {
                    statement = imageAssignment with { Value = lowWord };
                    count++;
                }

                // 高半字赋给还没定型的局部（`x = pair >>u 32`，之后拿去装箱）：右移 32 位只剩 4 个字节，读的就是第 4 字节起的那个 4 字节字段。
                if (statement is SemanticStatement.Assign
                    {
                        Target: { Type: TypeConstraint.Unknown },
                        Value: SemanticExpression.Binary { Operator: ">>u", Left: var whole, Right: var amount } high
                    } untyped
                    && SemanticConstants.TryInt64(amount, out var bits)
                    && bits == 32
                    && WholeValue(whole, lookup)
                    && Project(high, new TypeConstraint.Integer(32, Signedness.Signed, high.Evidence), lookup, resolver, scope) is { } highField)
                {
                    statement = untyped with { Value = highField };
                    count++;
                }

                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => Rewrite(expression, lookup, parts, resolver, scope, ref count));
                folded += count;
                changed |= !ReferenceEquals(next, block.Statements[index]);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        words.InsertReads(rewritten);
        return folded == 0
            ? new RegisterWordFieldFoldingResult(method, 0)
            : new RegisterWordFieldFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        IValueTypePartLookup? parts,
        AccessPathResolver resolver,
        Scope scope,
        ref int folded)
    {
        switch (expression)
        {
            // 把一颗值自己的字段按原位插回去（6 字节的结构体读进寄存器：`ldr w8, [x]; ldrh w9, [x, #4]; bfi x8, x9, #32, #16`）：结果就是这颗值，不管拿去做什么。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi", Arguments: [{ Type: TypeConstraint.ManagedValue { Type: var whole } }, ..] } inserted
                when Repacked(inserted, whole, lookup, scope) is { } same:
                folded++;
                return same;
            // 与低位全 1 的掩码按位与就是零扩展地读低 w 字节（`and w8, w8, #0xff`）：那一段寄存器字节按 w 字节无符号整数读。
            // 字段无符号（byte、ushort、bool、char）时掩码多余；有符号字段（sbyte、short）留着掩码，值仍是零扩展的那个。
            // 掩码盖住整颗小结构体（`DeserializeColor(s) & 0xFFFFFFFF`：返回 / 传值前把寄存器截到它的体积）：对这颗值是恒等，
            // 先收回整颗值，不投到同宽的联合成员上（Color32 的 int rgba）。要整数的地方另有「整颗值赋给标量」按宽度选成员。
            case SemanticExpression.Binary { Operator: "&" } covering
                when WholeMasked(covering, lookup) is { } whole:
                folded++;
                return whole;
            case SemanticExpression.Binary { Operator: "&" } mask
                when MaskedField(mask, lookup, resolver, scope) is { } masked:
                folded++;
                return masked;
            case SemanticExpression.Binary { Operator: "&" } lowBit
                when BooleanBit(lowBit, lookup, resolver, scope) is { } flag:
                folded++;
                return flag;
            case SemanticExpression.Binary { Operator: "==" or "!=" } test
                when BitTest(test, lookup, resolver, scope) is { } tested:
                folded++;
                return tested;
            case SemanticExpression.Binary { Operator: "==" or "!=" } compared
                when MaskCompare(compared, lookup, resolver, scope) is { } split:
                folded++;
                return split;
            // 返回位上整颗值按返回类型截断（`mov x0, x1; ret`，方法返回 short）：读的是首个寄存器字的低几字节，就是那里的字段。
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "abi.return_cast",
                    Arguments: [var whole],
                    Type: TypeConstraint.Integer { Width: <= 32 } narrowedType
                } when WholeValue(whole, lookup) && Project(whole, narrowedType, lookup, resolver, scope) is { } narrowedField:
                folded++;
                return narrowedField;
            case SemanticExpression.Binary { Operator: ">>" or ">>u", Type: TypeConstraint.Integer { Width: 32 or 64 } } shift
                when ShiftedField(shift, lookup, resolver, scope) is { } shifted:
                folded++;
                return shifted;
            // 移位取出的字段又截回它自己的宽度（`(int)(x1 >>u 32)`，ShiftedField 已把符号不一致的那次补位写成扩展）：补上的高位被截掉了，就是字段本身。
            case SemanticExpression.Unary
                {
                    Operator: "truncate",
                    Operand: SemanticExpression.Unary
                    {
                        Operator: "zero_extend" or "sign_extend",
                        Operand: SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Field { Type: TypeConstraint.Integer { Width: var fieldWidth } fieldType } narrowed }
                    },
                    Type: TypeConstraint.Integer { Width: var truncatedWidth } truncatedType
                }
                when fieldWidth == truncatedWidth
                    && (truncatedType.Signedness == fieldType.Signedness || truncatedType.Signedness == Signedness.Unknown):
                folded++;
                return narrowed;
            // 位域取出还是内建（`arm64.sbfx(v, lsb, w)`，发射时才写成 `(v << (R-lsb-w)) >> (R-w)`）：同一段字节，按指令定符号读。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.sbfx" or "arm64.ubfx", Arguments: [var packed, var lsb, var width] } extract
                when ExtractedField(extract, packed, lsb, width, lookup, resolver, scope) is { } extracted:
                folded++;
                return extracted;
            // 单字段包装结构体（体积就是那一个整数字段，LayerMask 的 m_Mask）整颗当整数运算：寄存器里的位就是字段的位。
            case SemanticExpression.Binary { Type: TypeConstraint.Integer } binary
                when IsIntegerOperator(binary.Operator) && Unwrapped(binary, lookup) is { } unwrapped:
                folded++;
                return unwrapped;
            // 一元按位取反同理（`~ignoreMask`：C# 里先隐式转成 int 再取反，op_Implicit 内联之后就是对 m_Mask 取反），结果是那个整数。
            case SemanticExpression.Unary { Operator: "~", Operand: var inverted } complement
                when (WrappedField(inverted, lookup) ?? FirstWordField(inverted, lookup)) is { } wrapped:
                folded++;
                return complement with { Operand = wrapped, Type = wrapped.Type };
            // 整颗值类型直接当整数转浮点（`scvtf s0, w8`）：转的是寄存器的低 32 / 64 位，也就是开头那个整数字段
            // （g2 Slingshot 把 LayerMask 当 maxDistance 传、g3 SpecialOffersManager 的 `(double)designRewards[i].count`）。
            case SemanticExpression.Unary { Operator: "float_convert", Operand: var converted } conversion
                when LeadingIntegerField(converted, lookup) is { } leading:
                folded++;
                return conversion with { Operand = leading };
            case SemanticExpression.NewObject created
                when parts is not null
                    && HomogeneousElement(created, parts) is { } element:
            {
                // HFA 的分量构造：每个实参都是一个同型浮点分量，读成这个宽度。
                var arguments = created.Arguments;
                for (var index = 0; index < arguments.Length; index++)
                {
                    if (Project(arguments[index], element, lookup, resolver, scope) is { } field)
                    {
                        arguments = arguments.SetItem(index, field);
                        folded++;
                    }
                }

                return arguments == created.Arguments ? expression : created with { Arguments = arguments };
            }

            // 构造实参同样按形参读（`new AreaIndex(a.x, a >>u 16, a.z)`：寄存器里的 6 字节小结构体右移 16 位，形参是 short，读的是第 2 字节起的字段）。
            case SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, Arguments.IsDefaultOrEmpty: false } constructed
                when (constructed.ParameterTypes.IsDefaultOrEmpty
                        ? (lookup as IConstructorSignatureLookup)?.ConstructorParameterTypes(constructed.ObjectType, constructed.Arguments.Length)
                        : constructed.ParameterTypes) is { IsDefaultOrEmpty: false } parameterTypes:
            {
                var arguments = constructed.Arguments;
                for (var index = 0; index < arguments.Length && index < parameterTypes.Length; index++)
                {
                    if (Scalar(parameterTypes[index])
                        && arguments[index].Type is not TypeConstraint.Float
                        && Project(arguments[index], parameterTypes[index], lookup, resolver, scope) is { } field)
                    {
                        arguments = arguments.SetItem(index, field);
                        folded++;
                    }
                }

                return arguments == constructed.Arguments ? expression : constructed with { Arguments = arguments };
            }

            case SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty:
            {
                var arguments = call.Arguments;
                for (var index = 0; index < arguments.Length && index < call.ParameterTypes.Length; index++)
                {
                    // 引用 / 指针形参收到一枚寄存器字（整颗两寄存器值的首字，或它的第 k 字）：那 8 个字节正好是一个引用字段时就是它。
                    if ((Scalar(call.ParameterTypes[index]) || Pointer(call.ParameterTypes[index]) && RegisterWord(arguments[index], lookup)
                            ? Project(arguments[index], call.ParameterTypes[index], lookup, resolver, scope)
                            : call.ParameterTypes[index] is TypeConstraint.ManagedValue { Type: var wanted } && !IsPrimitive(wanted)
                                ? ProjectValue(arguments[index], wanted, lookup, resolver, scope)
                                : null) is { } field)
                    {
                        arguments = arguments.SetItem(index, field);
                        folded++;
                    }
                }

                return arguments == call.Arguments ? expression : call with { Arguments = arguments };
            }

            case SemanticExpression.Unary
                {
                    Operator: "truncate" or "cast",
                    Type: TypeConstraint.Integer { Width: <= 32 } target,
                    Operand: var operand
                } unary
                when (unary.Operator == "truncate"
                    || operand.Type is TypeConstraint.Integer { Width: var srcWidth } && srcWidth > target.Width
                    || RegisterLanes.TryLoadLane(operand, out _, out _))
                    && Project(operand, target, lookup, resolver, scope) is { } narrowed
                    && narrowed is not SemanticExpression.Field { Key.Name: "value__" }:
                folded++;
                return narrowed;
            // 整颗值类型当一次标量运算的操作数：读的是首个寄存器字 / 首 lane，宽度和种类取运算的结果类型（比较取另一边）。
            // TaaComponent 的 <c>taaSettings *f jitter.x</c> 是 <c>taaSettings.jitterSpread * jitter.x</c>。
            // 按字节整倍右移的整颗值是一段切片（`(c >>u 8) & 255` 是 c.g），留给外层的掩码 / 截断按切片解；
            // 先把它投成首字段，显式布局的联合（Color32）就成了 `c.rgba >> 8`。
            case SemanticExpression.Binary binary
                when (WholeValue(binary.Left, lookup) || WholeValue(binary.Right, lookup)) && !IsByteSlice(binary, lookup)
                    && OperandAccess(binary) is { } access:
            {
                var left = WholeValue(binary.Left, lookup) ? ProjectWhole(binary.Left, access, lookup, resolver, scope) : null;
                var right = WholeValue(binary.Right, lookup) ? ProjectWhole(binary.Right, access, lookup, resolver, scope) : null;
                if (left is null && right is null)
                {
                    return expression;
                }

                folded += (left is null ? 0 : 1) + (right is null ? 0 : 1);
                return binary with { Left = left ?? binary.Left, Right = right ?? binary.Right };
            }
            // 寄存器字里按浮点颗粒取第 i 个分量（`fmov s, w` / `mov v.s[1]` 一类）：自身的类型就是读的种类。
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var word, var partIndex],
                    Type: TypeConstraint.Float { Width: var partBits } partType
                } when SemanticConstants.TryInt64(partIndex, out var part)
                    && part >= 0
                    && (ProjectWide(word, part * (partBits / 8), partType, lookup, resolver, scope)
                        ?? (TrySlice(word, scope.Visible, out var owner, out var source, out var start)
                            && !ReferenceEquals(source, word)
                                ? ProjectAt(source, owner, start + part * (partBits / 8), partType, word.Evidence, lookup, resolver)
                                : null)) is { } component:
                folded++;
                return component;
            default:
                return expression;
        }
    }

    /// <summary>
    /// 一段寄存器字节读成 <paramref name="access"/> 种类时对应的字段。读的字节必须落在同一个寄存器字里
    /// （移位不会跨字），值类型本身得是寄存器装得下的聚合（不超过 16 字节），或者寄存器字是一次 8 字节宽读（<see cref="WideWords"/>）。
    /// </summary>
    private static SemanticExpression? Project(
        SemanticExpression expression,
        TypeConstraint access,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        Scope scope) =>
        ProjectWide(expression, 0, access, lookup, resolver, scope)
        ?? (TrySlice(expression, scope.Visible, out var owner, out var value, out var offset)
            ? ProjectAt(value, owner, offset, access, expression.Evidence, lookup, resolver)
            : null);

    /// <summary>
    /// 一次 8 字节宽读的寄存器字里、首字段之后的那几个字节（再往后挪 <paramref name="extra"/> 字节）读成 <paramref name="access"/>：
    /// 宿主里那个位置上宽度正好的字段。寄存器字是经局部用到的，字段在那次读的原处补读（<see cref="WideWords.Read"/>）。
    /// 落在首字段自己身上的字节不归这里。
    /// </summary>
    private static SemanticExpression? ProjectWide(
        SemanticExpression expression,
        long extra,
        TypeConstraint access,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        Scope scope)
    {
        if (!TryWideSlice(expression, scope, out var word, out var offset)
            || Bytes(access) is not { } width
            || (offset += extra) < word.Start + FieldBytes(word.Read.Type, lookup)
            || offset + width > word.Start + RegisterBytes
            || resolver.ResolveValueField(word.Read.Receiver!, word.Owner, offset, access, expression.Evidence) is not SemanticExpression.Field field
            || FieldBytes(field.Type, lookup) != width)
        {
            return null;
        }

        return scope.Words.Read(word, field);
    }

    private static SemanticExpression? MaskedField(
        SemanticExpression.Binary mask,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        Scope scope,
        bool nullableMembers = false)
    {
        var (sliced, constant, width) = MaskBytes(mask.Right) is { } right
            ? (mask.Left, mask.Right, right)
            : MaskBytes(mask.Left) is { } left
                ? (mask.Right, mask.Left, left)
                : (null, null, 0);
        if (sliced is null
            || constant is null
            || Project(sliced, new TypeConstraint.Integer(width * 8, Signedness.Unsigned, mask.Evidence), lookup, resolver, scope)
                is not { } field)
        {
            return null;
        }

        // Nullable<T> 的位测试（`(x & 255) != 0`、Nullable<bool> 的 `x <= 255 && …`）由结构化阶段按 il2cpp 的
        // NullableHasValue（hasValue 是首字节）收成 HasValue / == false（StructuredNullablePackedComparePass）；
        // 这里先投成私有字段 hasValue 会让那一步认不出来。那一步只认整颗 Nullable 上的位测试：`ldp x27, x8, [p]` 读出来的低字先换回整颗 p。
        if (NullableMember(field) && !nullableMembers)
        {
            return field is SemanticExpression.Field { Receiver: { } whole } && !SemanticDefinitions.StructurallyEqual(sliced, whole)
                ? ReferenceEquals(constant, mask.Right) ? mask with { Left = whole } : mask with { Right = whole }
                : null;
        }

        if (field.Type is not (TypeConstraint.Integer { Signedness: Signedness.Unsigned } or TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.Integer { IsCharacter: true }))
        {
            return mask with { Left = field, Right = constant };
        }

        // 掩码本身是 64 位的值（`x0 & 0xFFFFFFFF` 交给 64 位减法，`sub x9, xzr, w0, uxtw`）而字段只有 32 位：零扩展回原宽，
        // 外面的运算才仍按 64 位算。sa CalculateAxisInfo 以前写成 `(long)(0U - worldSystemParams.worldSize)`，在 uint 里先回绕了。
        return mask.Type is TypeConstraint.Integer { Width: 64 } && field.Type is TypeConstraint.Integer { Width: < 64 }
            ? new SemanticExpression.Unary("zero_extend", field, mask.Type, mask.Evidence)
            : field;
    }

    /// <summary>
    /// 只留一段的最低位（<c>ubfx x8, x1, #40, #1</c>，就是 <c>(v &gt;&gt;&gt; 40) &amp; 1</c>）：那个字节是 bool 字段时读的就是这个 bool，bool 只有最低位有意义。
    /// </summary>
    private static SemanticExpression? BooleanBit(
        SemanticExpression.Binary mask,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        Scope scope) =>
        SemanticConstants.TryInt64(mask.Right, out var kept)
        && kept == 1
        && Project(mask.Left, new TypeConstraint.Integer(8, Signedness.Unsigned, mask.Evidence), lookup, resolver, scope)
            is SemanticExpression.Field { Type: TypeConstraint.Integer { Width: 1 } } flag
            ? flag
            : null;

    private static bool NullableMember(SemanticExpression projected) =>
        projected is SemanticExpression.Field { Key.DeclaringType: var owner } && Emit.CSharpTypeRenderer.IsNullable(owner);

    /// <summary>
    /// 位测试 <c>(v &amp; M) == 0</c> / <c>!= 0</c>（<c>tst</c>；<c>tbz</c> / <c>tbnz</c> 折成的也是这个形）：M 的置位都落在寄存器字里
    /// 同一个整数字段的字节上时，测的是那个字段——掩码挪到字段起点；bool 只有最低位，测到它就是测这个 bool 本身。
    /// AmbientOcclusionComponent 的 <c>tst x23, #0x100000000</c>（x23 是从 settings.sampleCount 起的 8 个字节）测的是 downsampling。
    /// </summary>
    private static SemanticExpression? BitTest(
        SemanticExpression.Binary test,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        Scope scope)
    {
        var masked = SemanticConstants.TryInt64(test.Right, out var right) && right == 0
            ? test.Left
            : SemanticConstants.TryInt64(test.Left, out var left) && left == 0
                ? test.Right
                : null;
        if (masked is not SemanticExpression.Binary { Operator: "&" } and)
        {
            return null;
        }

        var (value, maskBits) = SemanticConstants.TryInt64(and.Right, out var rightMask)
            ? (and.Left, rightMask)
            : SemanticConstants.TryInt64(and.Left, out var leftMask)
                ? (and.Right, leftMask)
                : (null, 0L);
        if (value is null || maskBits == 0)
        {
            return null;
        }

        var bits = unchecked((ulong)maskBits);
        var lowByte = BitOperations.TrailingZeroCount(bits) / 8;
        var highByte = (63 - BitOperations.LeadingZeroCount(bits)) / 8;
        var span = highByte - lowByte + 1;
        // 掩码位可能落在更宽标量字段内部而非起始字节（如 `Nullable<int>` 在偏移 4 处放 4 字节 `int value`，
        // `tbz x, #63` 测第 7 字节最高位 = `value` 的符号位）：从包含 [lowByte, highByte] 的所有合法字段起点与宽度里找宿主标量字段。
        foreach (var width in new[] { 1, 2, 4, 8 })
        {
            if (width < span)
            {
                continue;
            }

            var minStart = Math.Max(0, highByte - width + 1);
            for (var fieldByte = lowByte; fieldByte >= minStart; fieldByte--)
            {
                if (fieldByte + width > 8)
                {
                    continue;
                }

                var slice = fieldByte == 0
                    ? value
                    : new SemanticExpression.Binary(
                        ">>u",
                        value,
                        new SemanticExpression.Constant(fieldByte * 8L, new TypeConstraint.Integer(32, Signedness.Signed, and.Evidence), and.Evidence),
                        value.Type,
                        value.Evidence);
                if (Project(slice, new TypeConstraint.Integer(width * 8, Signedness.Unsigned, and.Evidence), lookup, resolver, scope)
                        is not { Type: TypeConstraint.Integer or TypeConstraint.Enum } field
                    || field is SemanticExpression.Field { Key.Name: "value__" }
                    // hasValue 的位测试留给结构化阶段（它还要认 `x <= 255 && …` 的组合）；value 那几个字节的测试（`(x & 0xFF00) != 0`，
                    // Newtonsoft JsonWriter.WriteValue(bool?) 内联的 GetValueOrDefault）那一步不管，这里就是 value 字段（发射成 GetValueOrDefault()）。
                    || NullableMember(field) && field is SemanticExpression.Field { Key.Name: "hasValue" })
                {
                    continue;
                }

                var fieldMask = bits >> (fieldByte * 8);
                var zero = new SemanticExpression.Constant(0L, field.Type, test.Evidence);
                if (field.Type is TypeConstraint.Integer { Width: 1 })
                {
                    // bool 只有 0 / 1：测不到最低位的掩码对它恒为 0，那不是在测它。
                    return (fieldMask & 1) == 0 ? null : test with { Left = field, Right = zero };
                }

                // 单一符号位测试（如 `tbz` 测有符号 `sbyte`/`short`/`int`/`long` 字段最高位）直接写成 `field >= 0` / `field < 0`。
                if (field.Type is TypeConstraint.Integer { Width: var fw and (8 or 16 or 32 or 64), Signedness: not Signedness.Unsigned }
                    && fieldMask == (1UL << (fw - 1)))
                {
                    return test with
                    {
                        Operator = test.Operator == "==" ? ">=" : "<",
                        Left = field,
                        Right = new SemanticExpression.Constant(fw <= 32 ? 0 : 0L, field.Type, test.Evidence)
                    };
                }

                var fullMask = width >= 8 ? ulong.MaxValue : (1UL << (width * 8)) - 1UL;
                return test with
                {
                    Left = fieldMask == fullMask
                        ? field
                        : new SemanticExpression.Binary(
                            "&",
                            field,
                            new SemanticExpression.Constant(unchecked((long)fieldMask), field.Type, and.Evidence),
                            field.Type,
                            and.Evidence),
                    Right = zero
                };
            }
        }

        return null;
    }

    /// <summary>
    /// 寄存器像上的掩码比较按字段拆开：<c>(v &amp; M) == C</c>、<c>(~v &amp; M) == 0</c>（就是 <c>(v &amp; M) == M</c>），M 的置位可以跨几个字段——
    /// 各字段上 <c>(f &amp; m_f) == c_f</c> 同时成立；bool 只有最低位，<c>m_f = 1</c> 时就是 <c>f</c> / <c>!f</c>。<c>!=</c> 是它的否定。
    /// <see cref="BitTest"/> 只管落在一个字段里、跟 0 比的那种。sanandreas WorldSystem 的 <c>Ranges.Where(r =&gt; !r.Item2 &amp;&amp; r.Item3)</c> 是
    /// <c>and x8, x1, #0x10100000000; cmp x8, #0x10000000000</c>，<c>r.Item2 &amp;&amp; r.Item3</c> 是 <c>bics xzr, x8, x1</c>（ValueTuple&lt;Range, bool, bool&gt;，两个 bool 在第 4、5 字节）。
    /// 每一段都得正好从某个字段的起点开始、读得出那个字段；C 有 M 之外的位、或 bool 上测的不是最低位，不动。
    /// </summary>
    private static SemanticExpression? MaskCompare(
        SemanticExpression.Binary test,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        Scope scope)
    {
        if (!SemanticConstants.TryInt64(test.Right, out var compared)
            || test.Left is not SemanticExpression.Binary { Operator: "&" } and)
        {
            return null;
        }

        var (operand, maskBits) = SemanticConstants.TryInt64(and.Right, out var rightMask)
            ? (and.Left, rightMask)
            : SemanticConstants.TryInt64(and.Left, out var leftMask)
                ? (and.Right, leftMask)
                : (null, 0L);
        if (operand is null || maskBits == 0)
        {
            return null;
        }

        var mask = unchecked((ulong)maskBits);
        var expected = unchecked((ulong)compared);
        if (operand is SemanticExpression.Unary { Operator: "~", Operand: var complemented })
        {
            if (expected != 0)
            {
                return null;
            }

            operand = complemented;
            expected = mask;
        }

        if ((expected & ~mask) != 0 || !WholeValue(operand, lookup))
        {
            return null;
        }

        var evidence = test.Evidence;
        SemanticExpression? conjunction = null;
        var remaining = mask;
        while (remaining != 0)
        {
            var start = BitOperations.TrailingZeroCount(remaining) / 8;
            SemanticExpression? term = null;
            var covered = 0UL;
            foreach (var width in new[] { 1, 2, 4, 8 })
            {
                if (start + width > RegisterBytes)
                {
                    break;
                }

                var slice = start == 0
                    ? operand
                    : new SemanticExpression.Binary(
                        ">>u",
                        operand,
                        new SemanticExpression.Constant(start * 8L, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence),
                        operand.Type,
                        evidence);
                if (Project(slice, new TypeConstraint.Integer(width * 8, Signedness.Unsigned, evidence), lookup, resolver, scope)
                        is not { Type: TypeConstraint.Integer or TypeConstraint.Enum } field
                    || field is SemanticExpression.Field { Key.Name: "value__" }
                    || NullableMember(field))
                {
                    continue;
                }

                var widthMask = width == RegisterBytes ? ulong.MaxValue : (1UL << (width * 8)) - 1;
                var fieldMask = (remaining >> (start * 8)) & widthMask;
                var fieldValue = (expected >> (start * 8)) & widthMask;
                covered = widthMask << (start * 8);
                if (field.Type is TypeConstraint.Integer { Width: 1 })
                {
                    // bool 只有 0 / 1：测的必须正好是最低位。
                    term = fieldMask == 1
                        ? fieldValue == 1 ? field : new SemanticExpression.Unary("!", field, test.Type, evidence)
                        : null;
                }
                else
                {
                    var tested = fieldMask == widthMask
                        ? field
                        : new SemanticExpression.Binary(
                            "&",
                            field,
                            new SemanticExpression.Constant(unchecked((long)fieldMask), field.Type, evidence),
                            field.Type,
                            evidence);
                    term = new SemanticExpression.Binary(
                        "==",
                        tested,
                        new SemanticExpression.Constant(unchecked((long)fieldValue), field.Type, evidence),
                        test.Type,
                        evidence);
                }

                break;
            }

            if (term is null)
            {
                return null;
            }

            remaining &= ~covered;
            conjunction = conjunction is null ? term : new SemanticExpression.Binary("&&", conjunction, term, test.Type, evidence);
        }

        return conjunction is null
            ? null
            : test.Operator == "=="
                ? conjunction
                : new SemanticExpression.Unary("!", conjunction, test.Type, evidence);
    }

    private static bool IsBoolean(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
        || type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };

    /// <summary>
    /// 打包值按 W 位整字节右移（<c>asr w8, w1, #16</c>、<c>asr x8, x1, #48</c>）：结果就是从第 s/8 字节起到这 W 位视图顶端的那几个字节，
    /// 算术右移是有符号地读、逻辑右移是无符号地读。宿主里那几个字节正好是一个同符号的整数字段时就是它
    /// （sanandreas <c>ForEachArea</c> 的 <c>areaIndexes &gt;&gt; 16</c> 是 <c>areaIndexes.x.higher</c>，<c>&gt;&gt; 48</c> 是 <c>y.higher</c>）。
    /// </summary>
    private static SemanticExpression? ShiftedField(
        SemanticExpression.Binary shift,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        Scope scope)
    {
        var view = ((TypeConstraint.Integer)shift.Type).Width;
        if (!SemanticConstants.TryInt64(shift.Right, out var bits)
            || bits <= 0
            || bits >= view
            || bits % 8 != 0)
        {
            return null;
        }

        // 先左移再右移（sbfx 的展开 `(v << (R-lsb-w)) >> (R-w)`）：左移挤掉的高位不在这次读里，视图从顶上收窄、右移量扣掉左移量
        // （sanandreas GetAreaAt 的 `areaIndex << 16 >> 48` 是 6 字节 AreaIndex 偏移 4 的 short）。
        var source = shift.Left;
        if (source is SemanticExpression.Binary { Operator: "<<", Left: var raised, Right: var raise }
            && SemanticConstants.TryInt64(raise, out var up)
            && up > 0
            && up <= bits
            && up % 8 == 0)
        {
            view -= (int)up;
            bits -= up;
            source = Unmasked(raised, lookup, scope) ?? raised;
        }

        if (!TrySlice(source, scope.Visible, out var owner, out var value, out var offset)
            || offset % RegisterBytes + view / 8 > RegisterBytes)
        {
            return null;
        }

        var signedness = shift.Operator == ">>" ? Signedness.Signed : Signedness.Unsigned;
        var access = new TypeConstraint.Integer((int)(view - bits), signedness, shift.Evidence);
        if (ProjectAt(value, owner, offset + bits / 8, access, shift.Evidence, lookup, resolver)
            is not SemanticExpression.Field { Type: TypeConstraint.Integer { Width: > 1, IsCharacter: false } integer } field)
        {
            return null;
        }

        if (integer.Signedness == signedness)
        {
            return field;
        }

        // 移位把那个字段的位原样搬到底，上面补的是 0（逻辑右移）或符号位（算术右移）：和字段自己的符号不一致时写明这次扩展
        // （ReadOnlyArray 两寄存器返回的第二颗 `x1 >>u 32` 是 int m_Length 零扩展成 64 位，以前放弃之后里层的 lane 被落成了 m_StartIndex）。
        if (integer.Width != view - bits
            || integer.Signedness is not (Signedness.Signed or Signedness.Unsigned))
        {
            return null;
        }

        var reinterpreted = new SemanticExpression.Unary("cast", field, integer with { Signedness = signedness }, shift.Evidence);
        return new SemanticExpression.Unary(signedness == Signedness.Unsigned ? "zero_extend" : "sign_extend", reinterpreted, shift.Type, shift.Evidence);
    }

    /// <summary>
    /// 位域取出 <c>sbfx / ubfx(v, lsb, w)</c>：从第 lsb/8 字节起 w 位，sbfx 有符号、ubfx 无符号地读（指令自带宽度，不靠移位量推）。
    /// 宿主里那几个字节正好是一个同符号的整数字段时就是它；被取的是整颗值按体积掩过的也一样。
    /// </summary>
    private static SemanticExpression? ExtractedField(
        SemanticExpression.RuntimeIntrinsic extract,
        SemanticExpression packed,
        SemanticExpression lsbArgument,
        SemanticExpression widthArgument,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        Scope scope)
    {
        if (!SemanticConstants.TryInt64(lsbArgument, out var lsb)
            || !SemanticConstants.TryInt64(widthArgument, out var width)
            || lsb < 0
            || lsb % 8 != 0
            || width < 8
            || width % 8 != 0
            || !TrySlice(Unmasked(packed, lookup, scope) ?? packed, scope.Visible, out var owner, out var value, out var offset)
            || offset % RegisterBytes + (lsb + width) / 8 > RegisterBytes)
        {
            return null;
        }

        var signedness = extract.Name == "arm64.sbfx" ? Signedness.Signed : Signedness.Unsigned;
        var access = new TypeConstraint.Integer((int)width, signedness, extract.Evidence);
        return ProjectAt(value, owner, offset + lsb / 8, access, extract.Evidence, lookup, resolver)
            is SemanticExpression.Field { Type: TypeConstraint.Integer { Width: > 1, IsCharacter: false } integer } field
            && integer.Signedness == signedness
                ? field
                : null;
    }

    /// <summary>
    /// 小值类型实参（装得进一个寄存器字）是另一颗打包值里的一段：<c>v &gt;&gt;u 32</c>、截断，或只留低几个字节的掩码
    /// （<c>v &amp; 0xFFFFFFFF</c>，宽度等于形参类型的体积时只是零扩展）。按字节偏移找宿主里类型正是形参类型的字段：
    /// sanandreas <c>GetAffectedRangesForAxis(oldIndexes.x, newIndexes.x)</c> 的两个 Range 是 AreaIndexes 首个寄存器字的低 4 字节，
    /// 以前留成 <c>FromPointer&lt;Range&gt;((long)oldIndexes &amp; 4294967295L)</c>。
    /// </summary>
    private static SemanticExpression? ProjectValue(
        SemanticExpression argument,
        TypeKey wanted,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        Scope scope)
    {
        // 自己的字段按原位插回自己（`bfi(v, v.f, 8·off(f), w)`：clang 按字段拼寄存器像传值），拼完还是 v。
        // 体积按那颗值自己的构造类型量：形参类型常是不带实参的定义，按定义量会超出一个寄存器字。
        if (Repacked(argument, wanted, lookup, scope) is { } whole)
        {
            return whole;
        }

        if (lookup.UnboxedInstanceSize(wanted) is not { } width || width is <= 0 or > RegisterBytes)
        {
            return null;
        }

        var sliced = argument;
        for (var depth = 0;
             depth < 4
             && sliced is SemanticExpression.Local { Type: not TypeConstraint.ManagedValue } local
             && scope.Visible.TryGetValue(local.Id, out var defined);
             depth++)
        {
            sliced = defined;
        }

        if (sliced is SemanticExpression.Binary { Operator: "&" } mask)
        {
            sliced = MaskBytes(mask.Right) == width ? mask.Left : MaskBytes(mask.Left) == width ? mask.Right : sliced;
        }

        if (!TrySlice(sliced, scope.Visible, out var owner, out var value, out var offset)
            || TypeKey.SameDefinition(owner, wanted)
            || offset % RegisterBytes + width > RegisterBytes
            || lookup.UnboxedInstanceSize(owner) is not { } size
            || size is <= 0 or > 2 * RegisterBytes
            || offset + width > size)
        {
            return null;
        }

        // 按定义比：字段声明的是 Range&lt;T&gt;，形参是代换过的那个实例，同一个定义就是同一种布局。
        var receiver = value;
        var host = owner;
        var at = offset;
        for (var depth = 0; depth < 4; depth++)
        {
            if (lookup.FindInstanceField(host, at) is not { Type: TypeConstraint.ManagedValue { Type: var inner } } binding)
            {
                return null;
            }

            receiver = new SemanticExpression.Field(binding.Key, receiver, false, binding.Type, argument.Evidence);
            if (TypeKey.SameDefinition(inner, wanted))
            {
                return receiver;
            }

            host = inner;
            at = 0;
        }

        return null;
    }

    /// <summary>与上盖住整颗值体积的低位掩码：被掩的是一整颗不超过一个寄存器字的结构体（局部 / 形参 / 字段 / 调用结果）时给出它本身。</summary>
    private static SemanticExpression? WholeMasked(SemanticExpression.Binary mask, IInstanceFieldLookup lookup)
    {
        SemanticExpression value;
        int bytes;
        if (LowBytes(mask.Right) is { } right)
        {
            (value, bytes) = (mask.Left, right);
        }
        else if (LowBytes(mask.Left) is { } left)
        {
            (value, bytes) = (mask.Right, left);
        }
        else
        {
            return null;
        }

        return (WholeValue(value, lookup)
                || value is SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var produced } } && !IsPrimitive(produced) && !IsItsOnlyField(produced, lookup))
            && value.Type is TypeConstraint.ManagedValue { Type: var key }
            && lookup.UnboxedInstanceSize(key) is { } size and > 0 and <= RegisterBytes
            && bytes >= size
                ? value
                : null;
    }

    /// <summary>整颗值按体积掩过（经局部也看进去，<c>num2 = areaIndex &amp; 0xFFFFFFFFFFFF</c>）：掩码对它是恒等，给出那颗值。</summary>
    private static SemanticExpression? Unmasked(SemanticExpression expression, IInstanceFieldLookup lookup, Scope scope)
    {
        for (var depth = 0;
             depth < 4 && expression is SemanticExpression.Local local && scope.Visible.TryGetValue(local.Id, out var defined);
             depth++)
        {
            expression = defined;
        }

        return expression is SemanticExpression.Binary { Operator: "&" } mask ? WholeMasked(mask, lookup) : null;
    }

    /// <summary>低 n 字节全 1 的掩码（n = 1..8）给出 n：按值类型体积截掉寄存器里超出那颗值的字节。</summary>
    private static int? LowBytes(SemanticExpression expression)
    {
        if (!SemanticConstants.TryInt64(expression, out var bits))
        {
            return null;
        }

        var mask = unchecked((ulong)bits);
        for (var bytes = 1; bytes <= RegisterBytes; bytes++)
        {
            if (mask == (bytes == RegisterBytes ? ulong.MaxValue : (1UL << (8 * bytes)) - 1))
            {
                return bytes;
            }
        }

        return null;
    }

    /// <summary>
    /// 寄存器像里把一颗值自己的字段按原位插回去（<c>bfi(v, v.f, 8·off(f), w)</c>，插入宽度盖住 f，多出的位是填充）：结果就是 v。
    /// clang 把按字段构造的小结构体实参拼进 x 寄存器、底座又已经折成那颗值本身时就是这样（sa AffectedRangesForAxis.ForEachWithValue 的
    /// <c>action((range.Item1, range.Item2))</c>，以前写成 <c>ToPointer(v) &amp; 0xFFFFFFFF | v.Item2 &lt;&lt; 32</c>）。
    /// v 必须正是要的类型，插回的字段在布局里正落在那个位移上；至少剥掉一层插入才算。底座也可以只是 v 开头的那个字段
    /// （栈槽前递把 4 字节的窄读认成首字段 <c>v.Item1</c> 之后就是这样），这时开头字段与插回的各段得盖住 v 的全部字段。
    /// 插入宽出字段的位只能落在填充上，或落在更外层又插回的字段上。
    /// </summary>
    private static SemanticExpression? Repacked(SemanticExpression expression, TypeKey wanted, IInstanceFieldLookup lookup, Scope scope)
    {
        var current = Through(expression);
        int? masked = null;
        if (current is SemanticExpression.Binary { Operator: "&" } mask)
        {
            if (LowBytes(mask.Right) is { } right)
            {
                masked = right;
                current = Through(mask.Left);
            }
            else if (LowBytes(mask.Left) is { } left)
            {
                masked = left;
                current = Through(mask.Right);
            }
        }

        // 由外向内剥插入，每层插回的都是同一颗值 v 的字段；剥完剩下的底座是 v 本身，或 v 开头的那个字段。
        var inserted = new List<(long Low, long Bits, SemanticExpression.Field Field, SemanticExpression Source)>();
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi", Arguments: [var host, var piece, var lsb, var count] }
                || !SemanticConstants.TryInt64(lsb, out var low)
                || low % 8 != 0
                || !SemanticConstants.TryInt64(count, out var bits)
                || Through(piece) is not SemanticExpression.Field { Receiver: { } source } field)
            {
                break;
            }

            inserted.Add((low, bits, field, Through(source)));
            current = Through(host);
        }

        // 底座是 v 开头的那个字段（4 字节读出的 `v.Item1`：W 写入，寄存器里只有 v 的前几个字节、上面清零）：同样是在拼 v，
        // 只是没插回的字段成了 0，下面要求开头字段与插回的各段盖住 v 的全部字段。
        string? leading = null;
        if (inserted.Count > 0
            && current is SemanticExpression.Field { IsStatic: false, Receiver: { } owner } head
            && SameValue(inserted[^1].Source, Through(owner)))
        {
            leading = head.Key.Name;
            current = Through(owner);
        }

        if (inserted.Count == 0
            || inserted.Any(piece => !SameValue(piece.Source, current))
            || current is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field)
            || current.Type is not TypeConstraint.ManagedValue { Type: var key }
            || !TypeKey.SameDefinition(key, wanted)
            || lookup.UnboxedInstanceSize(key) is not { } size
            || size is <= 0 or > RegisterBytes
            || masked is { } kept && kept < size)
        {
            return null;
        }

        var fields = lookup.CompleteUnboxedInstanceFields(key);
        if (leading is not null
            && (fields is null
                || lookup.FindInstanceField(key, 0) is not { } first
                || first.Key.Name != leading
                || fields.Any(other => other.Field.Key.Name != leading && !inserted.Any(piece => piece.Field.Key.Name == other.Field.Key.Name))))
        {
            return null;
        }

        // 插回的每一段都是这颗值自己在那个位移上的字段，宽度盖住字段、不出寄存器字；多出的位落在填充上，或落在更外层又插回的字段上。
        for (var index = 0; index < inserted.Count; index++)
        {
            var (low, bits, field, _) = inserted[index];
            if (lookup.FindInstanceField(key, low / 8) is not { } binding
                || binding.Key.Name != field.Key.Name
                || FieldBytes(field.Type, lookup) is not { } fieldBytes
                || bits < fieldBytes * 8
                || low + bits > 8 * RegisterBytes
                || fields is not null && fields.Any(other => other.Offset * 8 > low && other.Offset * 8 < low + bits
                    && other.Field.Key.Name != field.Key.Name
                    && !inserted.Take(index).Any(outer => outer.Field.Key.Name == other.Field.Key.Name)))
            {
                return null;
            }
        }

        return current;

        bool SameValue(SemanticExpression left, SemanticExpression right) =>
            ReferenceEquals(left, right)
            || left is SemanticExpression.Local one && right is SemanticExpression.Local other && one.Id == other.Id
            // 同一个对象上同一个字段的两次读（`ldr w8, [x]; ldrh w9, [x, #4]` 读的是同一颗值的两段）。
            || left is SemanticExpression.Field { IsStatic: false, Key: var leftKey, Receiver: { } leftOwner }
                && right is SemanticExpression.Field { IsStatic: false, Key: var rightKey, Receiver: { } rightOwner }
                && leftKey.Name == rightKey.Name
                && SameValue(Through(leftOwner), Through(rightOwner))
            || left is SemanticExpression.Parameter { Index: var leftIndex } && right is SemanticExpression.Parameter { Index: var rightIndex } && leftIndex == rightIndex;

        SemanticExpression Through(SemanticExpression value)
        {
            for (var hop = 0; hop < 4; hop++)
            {
                if (value is SemanticExpression.Unary { Operator: "zero_extend" or "cast" or "truncate" } unary)
                {
                    value = unary.Operand;
                    continue;
                }

                // 整颗值的拷贝（`t719 = t716`）看回源头；寄存器字的中间局部看回它的定义。几个分支复用的临时量按这一句处到达的那次赋值看。
                if (value is SemanticExpression.Local local
                    && (scope.Visible.TryGetValue(local.Id, out var defined)
                        || local.Type is TypeConstraint.ManagedValue && scope.Reaching?.Invoke(local.Id) is { } reached && (defined = reached) is not null)
                    && (local.Type is not TypeConstraint.ManagedValue || defined is SemanticExpression.Local))
                {
                    value = defined;
                    continue;
                }

                break;
            }

            return value;
        }
    }

    private static int? MaskBytes(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var bits)
            ? bits switch
            {
                0xFF => 1,
                0xFFFF => 2,
                0xFFFFFFFF => 4,
                _ => null
            }
            : null;

    private static bool IsIntegerOperator(string op) =>
        op is "+" or "-" or "*" or "&" or "|" or "^" or "<<" or ">>" or ">>u" or "==" or "!=" or "<" or "<=" or ">" or ">=";

    private static SemanticExpression.Binary? Unwrapped(SemanticExpression.Binary binary, IInstanceFieldLookup lookup)
    {
        var left = WrappedField(binary.Left, lookup);
        var right = WrappedField(binary.Right, lookup);
        return left is null && right is null
            ? null
            : binary with { Left = left ?? binary.Left, Right = right ?? binary.Right };
    }

    /// <summary>
    /// 整颗值类型（局部 / 形参 / 字段 / 数组元素，不是枚举、不超过两个寄存器字）开头那个 4 / 8 字节的整数字段：把整颗值当整数读时，
    /// 寄存器的低 32 / 64 位就是它。单字段包装（LayerMask）与多字段的小结构体（<c>{int count; BombType type}</c>）一样；
    /// 首字段不是这样宽的整数就不动。
    /// </summary>
    private static SemanticExpression.Field? LeadingIntegerField(SemanticExpression expression, IInstanceFieldLookup lookup)
    {
        if (expression is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement)
            || expression.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || IsPrimitive(owner)
            || lookup.UnboxedInstanceSize(owner) is not (> 0 and <= 2 * RegisterBytes)
            || lookup.FindInstanceField(owner, 0) is not { Type: TypeConstraint.Integer { Width: 32 or 64 } } field
            || field.Key.Name == "value__")
        {
            return null;
        }

        return new SemanticExpression.Field(field.Key, expression, false, field.Type, expression.Evidence);
    }

    /// <summary>
    /// 通用寄存器里装着的小值类型（不超过两个寄存器字）整颗当整数运算的操作数：一条通用寄存器指令最多读首个寄存器字（字节 0–7）。
    /// 这 8 个字节正好是一个 8 字节整数字段时，不管指令是 w 还是 x 宽，读到的都只是它（w 宽读的是它的低 32 位，结果照样截断）。
    /// ClipperLib.Int128（<c>{long hi; ulong lo}</c>，x0:x1）的取负：<c>mvn x8, x0</c> 是 <c>~val.hi</c>，以前留成 <c>Il2CppIntrinsics.Unary&lt;long&gt;("~", val)</c>。
    /// 首字段更窄时 x 宽的指令会读到后面的字段，说不清，不动。
    /// </summary>
    private static SemanticExpression.Field? FirstWordField(SemanticExpression expression, IInstanceFieldLookup lookup)
    {
        if (expression is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement)
            || expression.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || IsPrimitive(owner)
            || lookup.UnboxedInstanceSize(owner) is not (> RegisterBytes and <= 2 * RegisterBytes)
            || lookup.FindInstanceField(owner, 0) is not { Type: TypeConstraint.Integer { Width: 64 } } field
            || field.Key.Name == "value__")
        {
            return null;
        }

        return new SemanticExpression.Field(field.Key, expression, false, field.Type, expression.Evidence);
    }

    /// <summary>
    /// 只有一个整数实例字段、体积正好是它的值类型（不是枚举）：整颗值就是那个字段。
    /// </summary>
    private static SemanticExpression.Field? WrappedField(SemanticExpression expression, IInstanceFieldLookup lookup)
    {
        if (expression is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field)
            || expression.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || IsPrimitive(owner)
            || lookup.UnboxedInstanceSize(owner) is not int size
            || lookup.FindInstanceField(owner, 0) is not { Type: TypeConstraint.Integer { Width: > 1 } integer } field
            || field.Key.Name == "value__"
            || (integer.Width + 7) / 8 != size)
        {
            return null;
        }

        return new SemanticExpression.Field(field.Key, expression, false, field.Type, expression.Evidence);
    }

    /// <summary>
    /// 整颗值的首 lane。结构体不能含有自己类型的字段：按外层结构体定型的字段读（MotionBlurComponent 的 <c>settings.shutterAngle</c>
    /// 被定成 Settings）不是一整颗 Settings，切出来的首 lane 若就是它自己，按切出来的字段型改回、不再套一层
    /// （原来写成 <c>settings.shutterAngle.shutterAngle</c>）；切到别的字段说明不了什么，不动。
    /// </summary>
    private static SemanticExpression? ProjectWhole(
        SemanticExpression operand,
        TypeConstraint access,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver,
        Scope scope)
    {
        if (Project(operand, access, lookup, resolver, scope) is not { } projected)
        {
            return null;
        }

        if (operand is SemanticExpression.Field { Key: var key, Type: TypeConstraint.ManagedValue { Type: var whole } } self
            && DeclaredIn(key, whole, lookup))
        {
            return projected is SemanticExpression.Field { Key: var first } && FieldKey.SameDefinition(first, key)
                ? self with { Type = projected.Type }
                : null;
        }

        return projected;
    }

    /// <summary>T 的布局里有这个字段：按 T 定型的这次读其实只读了 T 的一个字段（值类型不能含有自己类型的字段）。</summary>
    private static bool DeclaredIn(FieldKey key, TypeKey whole, IInstanceFieldLookup lookup) =>
        lookup.UnboxedInstanceSize(whole) is int size and > 0 and <= 2 * RegisterBytes
        && Enumerable.Range(0, size).Any(offset => lookup.FindInstanceField(whole, offset) is { } found && FieldKey.SameDefinition(found.Key, key));

    private static SemanticExpression? ProjectAt(
        SemanticExpression value,
        TypeKey owner,
        long offset,
        TypeConstraint access,
        Evidence.EvidenceSet evidence,
        IInstanceFieldLookup lookup,
        AccessPathResolver resolver)
    {
        if (Bytes(access) is not { } width
            || offset % RegisterBytes + width > RegisterBytes
            || access is TypeConstraint.ManagedValue { Type: var wanted } && TypeKey.SameDefinition(wanted, owner)
            || lookup.UnboxedInstanceSize(owner) is not int size
            || size is <= 0 or > 2 * RegisterBytes
            || offset + width > size)
        {
            return null;
        }

        // 宽度必须正好相等：32 位读落在 1 字节的 bool 上时，另外三个字节属于别的字段，读到的不只是它。
        return resolver.ResolveValueField(value, owner, offset, access, evidence) is SemanticExpression.Field field
            && FieldBytes(field.Type, lookup) == width
                ? field
                : null;
    }

    /// <summary>
    /// 分量构造的元素类型：值类型的全部实例字段（按布局下标）都是同一种浮点、个数与实参个数相同时，就是 HFA 的打包构造，
    /// 实参与字段一一对应。普通构造函数的实参顺序与字段无关，不在此列。
    /// </summary>
    private static TypeConstraint? HomogeneousElement(SemanticExpression.NewObject created, IValueTypePartLookup parts)
    {
        if (created.Arguments.IsDefaultOrEmpty
            || parts.FindInstanceFieldByLayoutIndex(created.ObjectType, created.Arguments.Length) is not null)
        {
            return null;
        }

        TypeConstraint.Float? element = null;
        for (var index = 0; index < created.Arguments.Length; index++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(created.ObjectType, index) is not { Type: TypeConstraint.Float component }
                || element is not null && element.Width != component.Width)
            {
                return null;
            }

            element ??= component;
        }

        return element;
    }

    private static int? FieldBytes(TypeConstraint type, IInstanceFieldLookup lookup) =>
        type is TypeConstraint.ManagedValue { Type: var key }
        && lookup.FindInstanceField(key, 0) is { Key.Name: "value__", Type: var underlying }
            ? Bytes(underlying)
            : Bytes(type);

    /// <summary>
    /// 寄存器字的一段：<c>v</c>（首字）、<c>load.register_lane(v, k)</c>（第 k 字）、对它们按整字节右移、截断。
    /// v 必须是非基元的值类型。
    /// </summary>
    private static bool TrySlice(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> visible,
        out TypeKey owner,
        out SemanticExpression value,
        out long offset,
        int depth = 0)
    {
        value = null!;
        owner = default;
        offset = 0;
        switch (expression)
        {
            case SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
                when expression.Type is TypeConstraint.ManagedValue { Type: var key } && !IsPrimitive(key):
                value = expression;
                owner = key;
                return true;
            // 调用返回的小值类型装在寄存器里（`JToken.Value<float?>` 的 Nullable<float> 经 x0 返回）：局部按寄存器宽度定成了整数，
            // 装的就是那颗返回值。按返回类型看这个局部，不把调用复制到使用处。
            case SemanticExpression.Local local
                when visible.TryGetValue(local.Id, out var produced)
                    && produced is SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type: var returned } }
                    && !IsPrimitive(returned):
                value = local with { Type = produced.Type };
                owner = returned;
                return true;
            // 先算好放进局部的一段（`num3 = aCol >>u 8`，用处才截 / 掩）：定义在这里重算仍是同一个值时沿它看进去。
            case SemanticExpression.Local local
                when depth < 4 && visible.TryGetValue(local.Id, out var definition):
                return TrySlice(definition, visible, out owner, out value, out offset, depth + 1);
            // `fmov s0, w8`：整数寄存器的低 32 位原样搬进 s 寄存器当 float 读，还是那一段字节。
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [{ Type: TypeConstraint.Integer } bits, var part]
                } when SemanticConstants.TryInt64(part, out var low) && low == 0:
                return TrySlice(bits, visible, out owner, out value, out offset, depth);
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: RegisterLanes.Load,
                    Arguments: [{ Type: TypeConstraint.ManagedValue { Type: var laneOwner } } source, var laneIndex]
                } when !IsPrimitive(laneOwner)
                    && SemanticConstants.TryInt64(laneIndex, out var lane)
                    && lane is 0 or 1:
                value = source;
                owner = laneOwner;
                offset = lane * RegisterBytes;
                return true;
            // 成对读的第 k 路（`ldp x0, x1` 把一颗 16 字节的值读进两个寄存器字，ObscuredInt 按值拷贝）：一路 8 字节，第 k 路从 8k 起。
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [{ Type: TypeConstraint.ManagedValue { Type: var pairOwner } } pair, var pairIndex],
                    AccessWidth: RegisterBytes
                } when !IsPrimitive(pairOwner)
                    && SemanticConstants.TryInt64(pairIndex, out var word)
                    && word is 0 or 1:
                value = pair;
                owner = pairOwner;
                offset = word * RegisterBytes;
                return true;
            // 同上，成对读进来的局部按首个寄存器字定成了别的类型（Mirror SendToObservers：16 字节的 ArraySegment 从帧上 `ldp x26, x27` 读回，
            // 局部按 x26 的数组定成引用，后来定义改写成那颗 ArraySegment 帧变量，局部自己的类型没跟着改）：一个值的类型就是它定义的类型，
            // 按可见的定义看这一字（第 k 个 8 字节字，取 64 位整数）。
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local { Type: not TypeConstraint.ManagedValue } pairLocal, var definedIndex]
                } compoundWord when (compoundWord.AccessWidth == RegisterBytes || compoundWord.Type is TypeConstraint.Integer { Width: 64 })
                    && visible.TryGetValue(pairLocal.Id, out var pairDefinition)
                    && pairDefinition.Type is TypeConstraint.ManagedValue { Type: var definedOwner } definedType
                    && !IsPrimitive(definedOwner)
                    && SemanticConstants.TryInt64(definedIndex, out var definedWord)
                    && definedWord is 0 or 1:
                value = pairLocal with { Type = definedType };
                owner = definedOwner;
                offset = definedWord * RegisterBytes;
                return true;
            case SemanticExpression.Binary { Operator: ">>u" or ">>", Left: var shifted, Right: var amount }
                when SemanticConstants.TryInt64(amount, out var bits)
                    && bits is > 0 and < 64
                    && bits % 8 == 0
                    && TrySlice(shifted, visible, out owner, out value, out offset, depth):
                offset += bits / 8;
                return true;
            case SemanticExpression.Unary { Operator: "truncate" or "zero_extend", Operand: var inner }:
                return TrySlice(inner, visible, out owner, out value, out offset, depth);
            default:
                return false;
        }
    }

    /// <summary>
    /// 操作数本身就是一整颗值类型（局部 / 形参 / 字段），不是已经切出来的一段；基元值类型由 <see cref="TrySlice"/> 挡掉。
    /// 整颗值就是它的 0 号字段的不切：枚举（唯一的实例字段是 <c>value__</c>，ECMA-335 II.14.3）的值就是那个整数——IAPManager 的
    /// <c>switch (packId)</c> 切成 <c>packId.value__</c> 之后，二分出来的各次比较对不上同一个选择子，switch 合不回来；
    /// 单字段包装（LayerMask 的私有 <c>m_Mask</c>）源码靠类型自己的转换当整数用，切成字段就成了访问不到的私有成员。
    /// </summary>
    /// <summary>整颗值按 8 的整倍数右移：从那个字节起的一段切片（见 <see cref="TrySlice"/>）。</summary>
    private static bool IsByteSlice(SemanticExpression.Binary binary, IInstanceFieldLookup lookup) =>
        binary.Operator is ">>u" or ">>"
        && WholeValue(binary.Left, lookup)
        && SemanticConstants.TryInt64(binary.Right, out var bits)
        && bits is > 0 and < 64
        && bits % 8 == 0;

    /// <summary>有几处定义、除整颗值类型之外的定义全是不超过 32 位的整数的局部。</summary>
    /// <summary>
    /// 每处读都是「与低位全 1 的掩码按位与」（<c>x &amp; 0xFF</c>）的局部：读到的只有低 k 字节，k 取各处掩码里最宽的。
    /// 有一处别的读（整颗参与运算、比较、交给调用、按引用交出、作接收者）就不算。赋值目标本身不是读。
    /// </summary>
    private static Dictionary<int, int> MaskedUseBytes(SemanticMethod method)
    {
        var widths = new Dictionary<int, int>();
        var masked = new Dictionary<int, int>();
        var reads = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var nodes = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.All(statement);
            foreach (var node in nodes)
            {
                switch (node)
                {
                    case SemanticExpression.Local local:
                        reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
                        break;
                    case SemanticExpression.Binary { Operator: "&", Left: SemanticExpression.Local left, Right: var leftMask } when MaskBytes(leftMask) is { } leftBytes:
                        Note(left.Id, leftBytes);
                        break;
                    case SemanticExpression.Binary { Operator: "&", Right: SemanticExpression.Local right, Left: var rightMask } when MaskBytes(rightMask) is { } rightBytes:
                        Note(right.Id, rightBytes);
                        break;
                }
            }
        }

        return widths
            .Where(pair => masked[pair.Key] == reads.GetValueOrDefault(pair.Key))
            .ToDictionary(pair => pair.Key, pair => pair.Value);

        void Note(int id, int bytes)
        {
            masked[id] = masked.GetValueOrDefault(id) + 1;
            widths[id] = Math.Max(widths.GetValueOrDefault(id), bytes);
        }
    }

    private static HashSet<int> Word32Locals(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(group => group.Any(assign => assign.Value.Type is TypeConstraint.Integer { Width: <= 32 })
                && group.All(assign => assign.Value.Type is TypeConstraint.Integer { Width: <= 32 } or TypeConstraint.ManagedValue))
            .Select(group => group.Key)
            .ToHashSet();

    private static bool WholeValue(SemanticExpression operand, IInstanceFieldLookup lookup) =>
        operand is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
        && operand.Type is TypeConstraint.ManagedValue { Type: var key }
        && !IsItsOnlyField(key, lookup);

    private static bool IsItsOnlyField(TypeKey key, IInstanceFieldLookup lookup) =>
        lookup.FindInstanceField(key, 0) is { } first
        && lookup.UnboxedInstanceSize(key) is int size
        && FieldBytes(first.Type, lookup) == size;

    /// <summary>这次运算按什么读操作数：比较取另一边的类型，其余取结果类型；不是标量就不读。</summary>
    private static TypeConstraint? OperandAccess(SemanticExpression.Binary binary)
    {
        if (binary.Operator is "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u")
        {
            return Scalar(binary.Left.Type) ? binary.Left.Type : Scalar(binary.Right.Type) ? binary.Right.Type : null;
        }

        return Scalar(binary.Type) ? binary.Type : null;
    }

    private static bool Scalar(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 1 } or TypeConstraint.Float or TypeConstraint.Enum;

    /// <summary>占一整枚通用寄存器的引用 / 指针（按引用传的 ref / out 不算：那是取地址）。</summary>
    private static bool Pointer(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer;

    /// <summary>一枚寄存器字：整颗（多于一个字段的）值类型当首字用，或显式的第 k 字 <c>load.register_lane(v, k)</c>。</summary>
    private static bool RegisterWord(SemanticExpression expression, IInstanceFieldLookup lookup) =>
        WholeValue(expression, lookup)
        || RegisterLanes.TryLoadLane(expression, out var aggregate, out _) && aggregate.Type is TypeConstraint.ManagedValue;

    private static int? Bytes(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 1 and var bits } => (bits + 7) / 8,
        TypeConstraint.Integer => 1,
        TypeConstraint.Float { Width: var bits } => bits / 8,
        TypeConstraint.Enum { Underlying.Width: var bits } => (bits + 7) / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => RegisterBytes,
        _ => null
    };

    /// <summary>
    /// 寄存器字的一段，寄存器字是一次 8 字节宽读（<see cref="WideWords"/>）：读本身、装着它的局部，对它们按整字节右移、截断 / 零扩展、
    /// <c>fmov s, w</c>（取低 32 位当 float）。<paramref name="offset"/> 是宿主里的字节位移。
    /// </summary>
    private static bool TryWideSlice(SemanticExpression expression, Scope scope, out WideWord word, out long offset, int depth = 0)
    {
        word = null!;
        offset = 0;
        switch (expression)
        {
            // 读就在这个表达式里：相邻字段就地读。经局部的定义看进来的读不算——那是在用处重读一次内存。
            case SemanticExpression.Field read when depth == 0 && scope.Words.Of(read) is { } direct:
                word = direct;
                offset = direct.Start;
                return true;
            case SemanticExpression.Local local when scope.Words.Of(local) is { } held:
                word = held;
                offset = held.Start;
                return true;
            case SemanticExpression.Local local when depth < 4 && scope.Visible.TryGetValue(local.Id, out var definition):
                return TryWideSlice(definition, scope, out word, out offset, depth + 1);
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [{ Type: TypeConstraint.Integer } bits, var part]
                } when SemanticConstants.TryInt64(part, out var low) && low == 0:
                return TryWideSlice(bits, scope, out word, out offset, depth);
            case SemanticExpression.Binary { Operator: ">>u" or ">>", Left: var shifted, Right: var amount }
                when SemanticConstants.TryInt64(amount, out var bits)
                    && bits is > 0 and < 64
                    && bits % 8 == 0
                    && TryWideSlice(shifted, scope, out word, out offset, depth):
                offset += bits / 8;
                return true;
            case SemanticExpression.Unary { Operator: "truncate" or "zero_extend", Operand: var inner }:
                return TryWideSlice(inner, scope, out word, out offset, depth);
            default:
                return false;
        }
    }

    /// <summary>一条语句处可用的定义（<see cref="SemanticValueStability"/> 的稳定视图），和本方法里的宽读寄存器字。</summary>
    /// <param name="Reaching">局部在这一句处唯一到达的定义（多次赋值的临时量，如几个分支复用的同一个帧槽）；按需才算。</param>
    private sealed record Scope(IReadOnlyDictionary<int, SemanticExpression> Visible, WideWords Words, Func<int, SemanticExpression?>? Reaching = null);

    /// <summary>
    /// 宽读寄存器字：<paramref name="Read"/> 是落在首字段上的那次读，寄存器字是宿主 <paramref name="Owner"/> 里从 <paramref name="Start"/>
    /// 起的 8 个字节（与降层记的位移同一口径：值类型相对起点，对象含对象头）。经局部用到时 <paramref name="Local"/> 是装着它的那颗局部。
    /// </summary>
    private sealed record WideWord(SemanticExpression.Field Read, TypeKey Owner, long Start, int? Local);

    /// <summary>
    /// 一条 8 字节读落在比它窄的首字段上（降层 / 宽读折叠在字段证据里记下读宽与起点，<see cref="WideAccessEvidence"/>）：
    /// 寄存器字装着宿主里从这个字段起的 8 个字节，首字段之后的几个字节是同一次读读到的相邻字段。
    /// AmbientOcclusionComponent 的 <c>ldur x23, [model, #28]</c> 读进 <c>settings.sampleCount</c> 与后面四个 bool，
    /// <c>tst x23, #0x100000000</c> 测的是 downsampling。以前这些切片留在首字段上，32 位截断随后把掩码截成 0（静默错码）。
    /// 经局部用到的切片在那次读的原处补读相邻字段（<c>downsampling = model.settings.downsampling</c> 紧跟在读 sampleCount 那句之后），
    /// 使用处换成这颗局部：读的时刻不变，中间的调用和写挡不住它。所以宿主表达式要能在那里原样再求一次值
    /// （局部、形参、字段链、数组元素、内联取值器）。
    /// </summary>
    private sealed class WideWords
    {
        private readonly SemanticMethod _method;
        private readonly IInstanceFieldLookup _lookup;
        private readonly Dictionary<int, WideWord> _locals = [];
        private readonly Dictionary<(int Local, FieldKey Field), SemanticExpression.Local> _reads = [];
        private readonly Dictionary<int, List<SemanticStatement.Assign>> _after = [];
        private int? _next;

        public WideWords(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> definitions, IInstanceFieldLookup lookup)
        {
            _method = method;
            _lookup = lookup;
            foreach (var (id, definition) in definitions)
            {
                if (definition is SemanticExpression.Field read
                    && Of(read) is { } word
                    && Reevaluable(read.Receiver!))
                {
                    _locals[id] = word with { Local = id };
                }
            }
        }

        public WideWord? Of(SemanticExpression.Local local) => _locals.GetValueOrDefault(local.Id);

        public WideWord? Of(SemanticExpression.Field read) =>
            read is { IsStatic: false, Receiver: { } receiver }
            && WideAccessEvidence.Read(read.Evidence) is { Width: RegisterBytes, Offset: var start }
            && FieldBytes(read.Type, _lookup) is > 0 and < RegisterBytes
            && Owner(receiver.Type) is { } owner
                ? new WideWord(read, owner, start, null)
                : null;

        /// <summary>寄存器字里 <paramref name="field"/> 那几个字节：直接是这次读时就地读它；经局部时在读的原处补读，返回装它的局部。</summary>
        public SemanticExpression Read(WideWord word, SemanticExpression.Field field)
        {
            if (word.Local is not { } local)
            {
                return field;
            }

            if (!_reads.TryGetValue((local, field.Key), out var split))
            {
                _next ??= HfaReturnUseFolding.NextLocalId(_method);
                split = new SemanticExpression.Local(_next.Value, field.Key.Name, field.Type, field.Evidence);
                _next++;
                _reads[(local, field.Key)] = split;
                if (!_after.TryGetValue(local, out var reads))
                {
                    reads = [];
                    _after[local] = reads;
                }

                reads.Add(new SemanticStatement.Assign(split, field, field.Evidence));
            }

            return split;
        }

        /// <summary>把用上了的补读插在装宽读的那颗局部的每次赋值之后（只赋一次，或每次都是同一次读）。</summary>
        public void InsertReads(Dictionary<int, SemanticBlock> rewritten)
        {
            if (_after.Count == 0)
            {
                return;
            }

            var used = new HashSet<int>();
            foreach (var block in _method.Blocks)
            {
                foreach (var node in rewritten.GetValueOrDefault(block.Id, block).Statements.SelectMany(SemanticExpressionWalk.All))
                {
                    if (node is SemanticExpression.Local local)
                    {
                        used.Add(local.Id);
                    }
                }
            }

            foreach (var block in _method.Blocks)
            {
                var current = rewritten.GetValueOrDefault(block.Id, block);
                ImmutableArray<SemanticStatement>.Builder? statements = null;
                for (var index = 0; index < current.Statements.Length; index++)
                {
                    var statement = current.Statements[index];
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                        && _after.TryGetValue(target.Id, out var reads)
                        && reads.Where(read => used.Contains(((SemanticExpression.Local)read.Target).Id)).ToArray() is { Length: > 0 } live)
                    {
                        statements ??= ImmutableArray.CreateRange(current.Statements.Take(index)).ToBuilder();
                        statements.Add(statement);
                        statements.AddRange(live);
                        continue;
                    }

                    statements?.Add(statement);
                }

                if (statements is not null)
                {
                    rewritten[block.Id] = current with { Statements = statements.ToImmutable() };
                }
            }
        }

        private static TypeKey? Owner(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } when !ManagedArrayType.IsArray(type) => reference,
            TypeConstraint.ManagedValue { Type: var value } when !IsPrimitive(value) => value,
            _ => null
        };

        /// <summary>能在读的原处原样再求一次值：局部、形参、常量、字段链、数组元素、内联取值器（二进制里就是一次字段读）。</summary>
        private static bool Reevaluable(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field field => field.Receiver is null || Reevaluable(field.Receiver),
            SemanticExpression.ArrayElement element => element.Second is null && Reevaluable(element.Array) && Reevaluable(element.Index),
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Arguments.IsDefaultOrEmpty: true } getter =>
                getter.Receiver is null || Reevaluable(getter.Receiver),
            _ => false
        };
    }

    private static bool IsPrimitive(TypeKey key) =>
        key.Namespace == "System"
        && key.Name is "Single" or "Double" or "Int32" or "Int64" or "UInt32" or "UInt64" or "Int16" or "UInt16"
            or "Byte" or "SByte" or "Boolean" or "Char" or "IntPtr" or "UIntPtr" or "Void";

    /// <summary>
    /// 寄存器内 ≤8 字节值类型的按位掩码 / 无符号右移字段提取（<c>(V &gt;&gt;u 8k) &amp; mask</c>、<c>V &amp; mask</c>、
    /// 与 V 同宽的 <c>V &gt;&gt;u 8k</c>）及空值类型 AAPCS64 单字节零扩展掩码剥离。
    /// </summary>
    public static RegisterWordFieldFoldingResult FoldMaskedFields(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new RegisterWordFieldFoldingResult(method, 0);
        }

        var folded = 0;
        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = SemanticExpressionMap.Map(method, expression =>
        {
            if (ExtractMaskedField(expression, definitions, lookup, method.Method, context) is { } field)
            {
                folded++;
                return field;
            }

            return expression;
        });
        return new RegisterWordFieldFoldingResult(folded == 0 ? method : rewritten, folded);
    }

    private static SemanticExpression? ExtractMaskedField(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        MethodKey methodKey,
        TypeKey context)
    {
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "&" } masked
                when (ByteMaskWidth(masked.Right) ?? ByteMaskWidth(masked.Left)) is { } width
                     && (ByteMaskWidth(masked.Right) is not null ? masked.Left : masked.Right) is var operand:
            {
                var (value, shift) = operand is SemanticExpression.Binary { Operator: ">>u" } shifted && SemanticConstants.TryInt64(shifted.Right, out var amount)
                    ? (shifted.Left, amount)
                    : (operand, 0L);
                if (shift % 8 != 0)
                {
                    return null;
                }

                if (MaskedFieldOf(value, shift / 8, width, lookup, context) is { } field)
                {
                    return field;
                }

                // AAPCS64 子字空结构体经寄存器返回/传递时高位未定义，clang 发 `and xD, xS, #0xFF` 清高位；恒等于该值本身。
                if (shift == 0 && WholeSubWordStruct(value, width, definitions, lookup, methodKey, context) is { } whole)
                {
                    return whole;
                }

                return null;
            }

            case SemanticExpression.Binary { Operator: ">>u", Type: TypeConstraint.Integer { Width: var bits } } shifted
                when SemanticConstants.TryInt64(shifted.Right, out var amount)
                     && amount % 8 == 0
                     && SmallStructSize(shifted.Left, lookup, context) is { } size
                     && bits == size * 8
                     && amount / 8 < size:
                return MaskedFieldOf(shifted.Left, amount / 8, size - (int)(amount / 8), lookup, context);
        }

        return null;
    }

    private static SemanticExpression? WholeSubWordStruct(
        SemanticExpression value,
        int width,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        MethodKey methodKey,
        TypeKey context)
    {
        var effectiveType = value.Type;
        if (effectiveType is TypeConstraint.Integer or TypeConstraint.Unknown
            && value is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined))
        {
            effectiveType = defined.Type;
        }

        TypeKey? typeKey = effectiveType switch
        {
            TypeConstraint.ManagedValue { Type: var valueType } => valueType,
            TypeConstraint.ManagedReference { Type: { } openParam }
                when FactDbSemanticAdapters.IsBareTypeParameter(openParam) =>
                    ResolvePositionalTypeParameter(openParam, methodKey) ?? openParam,
            _ => null
        };
        if (typeKey is not { } structType
            || width != 1
            || IsPrimitiveOrEnum(structType, lookup, context)
            || !lookup.IsEmptyValueType(structType, context))
        {
            return null;
        }

        return value is SemanticExpression.Local loc && loc.Type != effectiveType
            ? loc with { Type = effectiveType }
            : value;
    }

    private static TypeKey? ResolvePositionalTypeParameter(TypeKey key, MethodKey methodKey)
    {
        var index = key.Name == "T"
            ? 0
            : key.Name.Length >= 2 && key.Name[0] == 'T' && int.TryParse(key.Name.AsSpan(1), out var parsed)
                ? parsed
                : -1;
        if (index < 0)
        {
            return null;
        }

        var classArgs = PrintedGenericTypeKeys.Normalize(methodKey.DeclaringType).Arguments;
        if (index < classArgs.Length)
        {
            return classArgs[index];
        }

        var methodArgs = methodKey.Arguments;
        if (index < methodArgs.Length)
        {
            return methodArgs[index];
        }

        if (PrintedGenericTypeKeys.TryParse(new TypeKey(string.Empty, string.Empty, methodKey.Name), out var printedMethod)
            && index < printedMethod.Arguments.Length)
        {
            return printedMethod.Arguments[index];
        }

        return null;
    }

    private static bool IsPrimitiveOrEnum(TypeKey type, IInstanceFieldLookup lookup, TypeKey context) =>
        IsPrimitive(type) || lookup.ValueTypeInstanceFields(type, context) is [{ Key.Name: "value__" }];

    private static int? ByteMaskWidth(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var mask)
            ? mask switch
            {
                0xFF => 1,
                0xFFFF => 2,
                0xFFFFFFFF => 4,
                _ => null
            }
            : null;

    private static int? SmallStructSize(SemanticExpression value, IInstanceFieldLookup lookup, TypeKey context) =>
        value.Type is TypeConstraint.ManagedValue { Type: var type }
        && lookup.UnboxedInstanceSize(type, context) is > 0 and <= 8 and var size
            ? size
            : null;

    private static SemanticExpression.Field? MaskedFieldOf(SemanticExpression value, long offset, int width, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (SmallStructSize(value, lookup, context) is not { } size
            || offset + width > size
            || value.Type is not TypeConstraint.ManagedValue { Type: var type }
            || lookup.CompleteUnboxedInstanceFields(type, context) is not { } fields)
        {
            return null;
        }

        var matches = fields
            .Where(field => field.Offset == offset
                && field.Field.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: var bits }
                && bits == width * 8)
            .ToArray();
        if (matches.Length != 1
            || lookup is IInlinedAccessorPolicy policy && !policy.CanAccessFieldDirectly(matches[0].Field.Key, context, value.Type))
        {
            return null;
        }

        return new SemanticExpression.Field(matches[0].Field.Key, value, false, matches[0].Field.Type, value.Evidence);
    }
}
