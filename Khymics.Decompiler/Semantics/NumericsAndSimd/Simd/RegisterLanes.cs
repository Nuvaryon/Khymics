using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 9–16 字节的非 HFA 值类型按 AAPCS64 用两个 8 字节通用寄存器（<c>x0</c>/<c>x1</c>）
/// 传递。这里的 lane 是 8 字节的寄存器字，与 HFA 的 <c>load.compound_part</c>
/// （4 字节 float lane）刻意分开命名——那套折叠按 float 步长算偏移，混用会把
/// 第 1 个寄存器字当成偏移 4 的字段。libil2cpp 2020–6000 生成的值类型都走这套 ABI。
/// </summary>
internal static class RegisterLanes
{
    public const string Load = "load.register_lane";

    public const string Insert = "insert.register_lane";

    public const int LaneBytes = 8;

    public static SemanticExpression LoadLane(
        SemanticExpression aggregate,
        int lane,
        EvidenceSet evidence) =>
        new SemanticExpression.RuntimeIntrinsic(
            Load,
            [aggregate, LaneIndex(lane, evidence)],
            new TypeConstraint.Integer(64, Signedness.Unknown, evidence),
            evidence);

    public static SemanticExpression InsertLane(
        SemanticExpression aggregate,
        int lane,
        SemanticExpression value,
        EvidenceSet evidence) =>
        new SemanticExpression.RuntimeIntrinsic(
            Insert,
            [aggregate, LaneIndex(lane, evidence), value],
            aggregate.Type,
            evidence);

    /// <summary><c>load.register_lane(V, k)</c>：返回 V 与 k。</summary>
    public static bool TryLoadLane(
        SemanticExpression expression,
        out SemanticExpression aggregate,
        out int lane)
    {
        aggregate = null!;
        lane = -1;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: Load,
                Arguments: [var source, var index]
            }
            && SemanticConstants.TryInt64(index, out var value)
            && value is >= 0 and <= 1)
        {
            aggregate = source;
            lane = (int)value;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 运行时 helper 的对象实参（IsInst / Castclass / UnBox / UnBox_Any 的第一个实参是 <c>Il2CppObject*</c>）是一枚寄存器字。
    /// 交进来的若是一颗非基元值类型的值，那是提升把装着它的寄存器记成了整颗值（x0:x1 返回的 9–16 字节结构体，结果局部代表整颗、
    /// 第二格另记成 lane 1）：寄存器里只有它的 [0, 8)。Newtonsoft DictionaryWrapper.CopyTo 的 <c>(TKey)entry.Key</c>：<c>e.Entry</c> 经 x0:x1
    /// 返回，castclass / UnBox_Any 收的是 x0，以前写成 <c>(T)entry</c>。装箱另有 <c>Unary("box")</c>，值类型的值本身不会直接当对象交给 helper。
    /// 这一格是哪个字段由 lane 读的折叠按布局定（首字段是引用时就是它）。
    /// </summary>
    public static SemanticExpression ObjectWord(SemanticExpression argument, EvidenceSet evidence, string coreLib = "mscorlib.dll") =>
        argument.Type is TypeConstraint.ManagedValue { Type: { } type }
        && !FactDbSemanticAdapters.IsPrimitiveValueType(type)
        // 引用共享泛型里的无约束类型形参 T 与完整共享占位在运行期本身就是单寄存器对象指针，不是 9–16 字节两寄存器结构体。
        && !FactDbSemanticAdapters.IsBareTypeParameter(type)
        && !type.Name.StartsWith("__Il2CppFullyShared", StringComparison.Ordinal)
            ? ((SemanticExpression.RuntimeIntrinsic)LoadLane(argument, 0, evidence)) with
            {
                Type = new TypeConstraint.ManagedReference(new Model.TypeKey(coreLib, "System", "Object"), evidence)
            }
            : argument;

    private static SemanticExpression LaneIndex(int lane, EvidenceSet evidence) =>
        new SemanticExpression.Constant(
            (long)lane,
            new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            evidence);

    /// <summary>
    /// 只做「读走一整个寄存器字 / 开头几条 lane 的读还是那颗值」这一步：
    /// 成对写认整颗（<see cref="RegisterLaneStoreFolding"/>）要先看得见两格各是哪颗值的第几格。
    /// </summary>
    internal static SemanticMethod KeepRegisterWordReads(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;
        return lookup is null ? method : KeepLanePrefixReads(method, lookup, ref folded);
    }

    internal static SemanticMethod KeepLanePrefixReads(SemanticMethod method, IInstanceFieldLookup lookup, ref int folded)
    {
        var paths = new AccessPathResolver(lookup, method.Method.DeclaringType);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } wanted } },
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown",
                            AccessWidth: > 0 and var width,
                            Arguments: [SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } held } } whole, ..] arguments
                        }
                    } assign
                    && (arguments.Length == 1 || SemanticConstants.TryInt64(arguments[1], out var at) && at == 0)
                    && Model.TypeKey.SameDefinition(wanted, held)
                    && paths.PiecesInSpan(held, 0, width) is { Count: >= 2 })
                {
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = assign with { Value = whole };
                    folded++;
                }
                else if (RegisterWordRead(block.Statements[index], paths, lookup, method.Method.DeclaringType) is { } word)
                {
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = word;
                    folded++;
                }
            }

            if (statements is not null)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement? RegisterWordRead(SemanticStatement statement, AccessPathResolver paths, IInstanceFieldLookup lookup, Model.TypeKey context)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local { Type: not TypeConstraint.Float } target,
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound_part",
                    Type: not TypeConstraint.Float,
                    Arguments: [(SemanticExpression.Local or SemanticExpression.Parameter) and { Type: TypeConstraint.ManagedValue { Type: { } held } } whole, ..] arguments
                } load
            } assign
            || !IsGeneralRegister(target)
            || arguments.Length > 2
            || target.Type is TypeConstraint.ManagedValue { Type: var wanted } && !Model.TypeKey.SameDefinition(wanted, held))
        {
            return null;
        }

        var at = 0L;
        if (load.Name == "load.compound_part")
        {
            if (arguments.Length != 2
                || !SemanticConstants.TryInt64(arguments[1], out var lane)
                || lane is not (0 or 1)
                || load.AccessWidth is not (0 or LaneBytes))
            {
                return null;
            }

            at = lane * LaneBytes;
        }
        else if (load.AccessWidth != LaneBytes || arguments.Length == 2 && !SemanticConstants.TryInt64(arguments[1], out at))
        {
            return null;
        }

        if (at is not (0 or LaneBytes)
            || lookup.UnboxedInstanceSize(held, context) is not { } size
            || size is <= LaneBytes or > 2 * LaneBytes
            || at >= size
            || paths.PiecesInSpan(held, at, (int)Math.Min(LaneBytes, size - at)) is not { Count: >= 2 })
        {
            return null;
        }

        if (at != 0 && target.Type is TypeConstraint.ManagedValue)
        {
            return null;
        }

        return assign with { Value = at == 0 ? whole : LoadLane(whole, 1, load.Evidence) };
    }

    private static bool IsGeneralRegister(SemanticExpression.Local local) =>
        local.PreferredName is ['x' or 'w', _, ..] name && name[1..].All(char.IsAsciiDigit);
}
