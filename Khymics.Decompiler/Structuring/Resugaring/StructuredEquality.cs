using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化语句的浅层相等。只用于认出「同一份前缀被留在两处」，
/// 不依赖 Unity / metadata / 脚本名字。
/// </summary>
internal static class StructuredEquality
{
    public static bool IsPrefix(
        IReadOnlyList<StructuredStatement> prefix,
        IReadOnlyList<StructuredStatement> full)
    {
        if (prefix.Count == 0 || prefix.Count > full.Count)
        {
            return false;
        }

        for (var index = 0; index < prefix.Count; index++)
        {
            if (!SameStatement(prefix[index], full[index]))
            {
                return false;
            }
        }

        return true;
    }

    public static bool IsSuffix(
        IReadOnlyList<StructuredStatement> suffix,
        IReadOnlyList<StructuredStatement> full)
    {
        if (suffix.Count == 0 || suffix.Count > full.Count)
        {
            return false;
        }

        var offset = full.Count - suffix.Count;
        for (var index = 0; index < suffix.Count; index++)
        {
            if (!SameStatement(suffix[index], full[offset + index]))
            {
                return false;
            }
        }

        return true;
    }

    public static bool IsInfix(
        IReadOnlyList<StructuredStatement> needle,
        IReadOnlyList<StructuredStatement> haystack)
    {
        if (needle.Count == 0 || needle.Count > haystack.Count)
        {
            return false;
        }

        for (var start = 0; start <= haystack.Count - needle.Count; start++)
        {
            var matched = true;
            for (var index = 0; index < needle.Count; index++)
            {
                if (!SameStatement(needle[index], haystack[start + index]))
                {
                    matched = false;
                    break;
                }
            }

            if (matched)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 针在 haystack 顶层或嵌套 If/Block 里连续出现。用来认「case 体是共享收尾的切片」。
    /// </summary>
    public static bool ContainsSlice(
        IReadOnlyList<StructuredStatement> slice,
        IReadOnlyList<StructuredStatement> tree)
    {
        if (IsInfix(slice, Visible(tree)))
        {
            return true;
        }

        foreach (var statement in tree)
        {
            if (ContainsSliceNested(slice, statement))
            {
                return true;
            }
        }

        return false;
    }

    public static bool SameInverted(SemanticExpression left, SemanticExpression right) =>
        SameExpression(left, StructuredStatementFactory.Negate(right))
        || SameExpression(StructuredStatementFactory.Negate(left), right);

    public static bool Same(SemanticExpression? left, SemanticExpression? right) =>
        SameExpression(left, right);

    private static bool ContainsSliceNested(
        IReadOnlyList<StructuredStatement> slice,
        StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => ContainsSlice(slice, block.Statements),
            StructuredStatement.If conditional =>
                ContainsSlice(slice, conditional.Then.Statements)
                || conditional.Else is { } otherwise
                    && ContainsSlice(slice, otherwise.Statements),
            _ => false
        };

    private static List<StructuredStatement> Visible(
        IReadOnlyList<StructuredStatement> statements)
    {
        var visible = new List<StructuredStatement>();
        foreach (var statement in statements)
        {
            if (statement is StructuredStatement.Label
                || StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            visible.Add(statement);
        }

        return visible;
    }

    public static int CommonSuffixLength(
        IReadOnlyList<StructuredStatement> left,
        IReadOnlyList<StructuredStatement> right)
    {
        var length = 0;
        var limit = Math.Min(left.Count, right.Count);
        while (length < limit
            && SameStatement(left[left.Count - 1 - length], right[right.Count - 1 - length]))
        {
            length++;
        }

        return length;
    }

    public static bool SameStatement(StructuredStatement left, StructuredStatement right) =>
        (left, right) switch
        {
            (StructuredStatement.Semantic first, StructuredStatement.Semantic second) =>
                SameSemantic(first.Statement, second.Statement),
            (StructuredStatement.Goto first, StructuredStatement.Goto second) =>
                first.TargetLabel == second.TargetLabel,
            (StructuredStatement.GotoCase first, StructuredStatement.GotoCase second) =>
                SameExpression(first.CaseValue, second.CaseValue),
            (StructuredStatement.Break, StructuredStatement.Break) => true,
            (StructuredStatement.Continue, StructuredStatement.Continue) => true,
            (StructuredStatement.Block first, StructuredStatement.Block second) =>
                first.Statements.Length == second.Statements.Length
                && first.Statements
                    .Zip(second.Statements, SameStatement)
                    .All(equal => equal),
            (StructuredStatement.If first, StructuredStatement.If second) =>
                SameExpression(first.Condition, second.Condition)
                && SameStatement(first.Then, second.Then)
                && (first.Else, second.Else) switch
                {
                    (null, null) => true,
                    ({ } leftElse, { } rightElse) => SameStatement(leftElse, rightElse),
                    _ => false
                },
            _ => false
        };

    /// <summary>
    /// 严格叶子引用恒等的结构比较（用于 <see cref="ControlFlowStructurer"/> 快速短路空改写趟）：
    /// 仅当两棵结构化树的全部控制流外壳完全同形、且所有叶子 <see cref="SemanticStatement"/> /
    /// <see cref="SemanticExpression"/> 为同一对象引用（<see cref="object.ReferenceEquals"/>）时才返回 true。
    /// 既能在 O(控制流节点数) 微秒内跳过未改写任何语句却重建外壳的趟（免去重复 <see cref="FlowEquivalence"/> /
    /// <see cref="StructuredEffects"/> / <see cref="StructuredDefiniteAssignment"/> 闸门开销），
    /// 又绝不吞掉任何类型细化、局部重编号或表达式改写。
    /// </summary>
    public static bool SameStructureWithSameLeaves(StructuredStatement? left, StructuredStatement? right)
    {
        if (ReferenceEquals(left, right))
        {
            return true;
        }

        if (left is null || right is null || left.GetType() != right.GetType())
        {
            return false;
        }

        switch (left)
        {
            case StructuredStatement.Semantic ls:
                return ReferenceEquals(ls.Statement, ((StructuredStatement.Semantic)right).Statement);
            case StructuredStatement.Block lb:
                return SameBlockList(lb.Statements, ((StructuredStatement.Block)right).Statements);
            case StructuredStatement.If li:
            {
                var ri = (StructuredStatement.If)right;
                return ReferenceEquals(li.Condition, ri.Condition)
                    && SameStructureWithSameLeaves(li.Then, ri.Then)
                    && SameStructureWithSameLeaves(li.Else, ri.Else);
            }
            case StructuredStatement.While lw:
            {
                var rw = (StructuredStatement.While)right;
                return ReferenceEquals(lw.Condition, rw.Condition)
                    && SameStructureWithSameLeaves(lw.Body, rw.Body);
            }
            case StructuredStatement.DoWhile ld:
            {
                var rd = (StructuredStatement.DoWhile)right;
                return ReferenceEquals(ld.Condition, rd.Condition)
                    && SameStructureWithSameLeaves(ld.Body, rd.Body);
            }
            case StructuredStatement.For lf:
            {
                var rf = (StructuredStatement.For)right;
                return ReferenceEquals(lf.Initializer, rf.Initializer)
                    && ReferenceEquals(lf.Condition, rf.Condition)
                    && ReferenceEquals(lf.Iterator, rf.Iterator)
                    && SameAssignArray(lf.ExtraInitializers, rf.ExtraInitializers)
                    && SameAssignArray(lf.ExtraIterators, rf.ExtraIterators)
                    && SameStructureWithSameLeaves(lf.Body, rf.Body);
            }
            case StructuredStatement.ForEach lfe:
            {
                var rfe = (StructuredStatement.ForEach)right;
                return lfe.TypedItem == rfe.TypedItem
                    && ReferenceEquals(lfe.Item, rfe.Item)
                    && ReferenceEquals(lfe.Collection, rfe.Collection)
                    && SameStructureWithSameLeaves(lfe.Body, rfe.Body);
            }
            case StructuredStatement.Using lu:
            {
                var ru = (StructuredStatement.Using)right;
                return lu.IsLock == ru.IsLock
                    && ReferenceEquals(lu.Resource, ru.Resource)
                    && ReferenceEquals(lu.Initializer, ru.Initializer)
                    && SameStructureWithSameLeaves(lu.Body, ru.Body);
            }
            case StructuredStatement.Break:
            case StructuredStatement.Continue:
                return true;
            case StructuredStatement.Label ll:
                return string.Equals(ll.Name, ((StructuredStatement.Label)right).Name, StringComparison.Ordinal);
            case StructuredStatement.Goto lg:
                return string.Equals(lg.TargetLabel, ((StructuredStatement.Goto)right).TargetLabel, StringComparison.Ordinal);
            case StructuredStatement.GotoCase lgc:
                return ReferenceEquals(lgc.CaseValue, ((StructuredStatement.GotoCase)right).CaseValue);
            case StructuredStatement.Switch lsw:
            {
                var rsw = (StructuredStatement.Switch)right;
                if (!ReferenceEquals(lsw.Selector, rsw.Selector)
                    || !SameStructureWithSameLeaves(lsw.Default, rsw.Default))
                {
                    return false;
                }

                var lCases = lsw.Cases.IsDefault ? [] : lsw.Cases;
                var rCases = rsw.Cases.IsDefault ? [] : rsw.Cases;
                if (lCases.Length != rCases.Length)
                {
                    return false;
                }

                for (var i = 0; i < lCases.Length; i++)
                {
                    var lc = lCases[i];
                    var rc = rCases[i];
                    if (ReferenceEquals(lc, rc))
                    {
                        continue;
                    }

                    if (lc.IncludesDefault != rc.IncludesDefault
                        || !SameExprRefArray(lc.Matches, rc.Matches)
                        || !SameStructureWithSameLeaves(lc.Body, rc.Body))
                    {
                        return false;
                    }
                }

                return true;
            }
            case StructuredStatement.Try lt:
            {
                var rt = (StructuredStatement.Try)right;
                if (lt.IsFinally != rt.IsFinally
                    || lt.IsFault != rt.IsFault
                    || !ReferenceEquals(lt.Exception, rt.Exception)
                    || !Equals(lt.CatchType, rt.CatchType)
                    || !SameStructureWithSameLeaves(lt.Body, rt.Body)
                    || !SameStructureWithSameLeaves(lt.Handler, rt.Handler)
                    || !SameStructureWithSameLeaves(lt.Finally, rt.Finally))
                {
                    return false;
                }

                var lCatches = lt.Catches.IsDefault ? [] : lt.Catches;
                var rCatches = rt.Catches.IsDefault ? [] : rt.Catches;
                if (lCatches.Length != rCatches.Length)
                {
                    return false;
                }

                for (var i = 0; i < lCatches.Length; i++)
                {
                    var lc = lCatches[i];
                    var rc = rCatches[i];
                    if (ReferenceEquals(lc, rc))
                    {
                        continue;
                    }

                    if (!ReferenceEquals(lc.Exception, rc.Exception)
                        || !Equals(lc.CatchType, rc.CatchType)
                        || !ReferenceEquals(lc.Filter, rc.Filter)
                        || !SameStructureWithSameLeaves(lc.Body, rc.Body))
                    {
                        return false;
                    }
                }

                return true;
            }
            default:
                return false;
        }
    }

    private static bool SameBlockList(
        ImmutableArray<StructuredStatement> left,
        ImmutableArray<StructuredStatement> right)
    {
        if (left.IsDefault)
        {
            return right.IsDefault || right.Length == 0;
        }

        if (right.IsDefault)
        {
            return left.Length == 0;
        }

        if (left.Length != right.Length)
        {
            return false;
        }

        for (var i = 0; i < left.Length; i++)
        {
            if (!SameStructureWithSameLeaves(left[i], right[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameAssignArray(
        ImmutableArray<SemanticStatement.Assign> left,
        ImmutableArray<SemanticStatement.Assign> right)
    {
        var lCount = left.IsDefault ? 0 : left.Length;
        var rCount = right.IsDefault ? 0 : right.Length;
        if (lCount != rCount)
        {
            return false;
        }

        for (var i = 0; i < lCount; i++)
        {
            if (!ReferenceEquals(left[i], right[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameExprRefArray(
        ImmutableArray<SemanticExpression> left,
        ImmutableArray<SemanticExpression> right)
    {
        var lCount = left.IsDefault ? 0 : left.Length;
        var rCount = right.IsDefault ? 0 : right.Length;
        if (lCount != rCount)
        {
            return false;
        }

        for (var i = 0; i < lCount; i++)
        {
            if (!ReferenceEquals(left[i], right[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameSemantic(SemanticStatement left, SemanticStatement right) =>
        (left, right) switch
        {
            (SemanticStatement.Assign first, SemanticStatement.Assign second) =>
                SameExpression(first.Target, second.Target)
                && SameExpression(first.Value, second.Value),
            (SemanticStatement.Expression first, SemanticStatement.Expression second) =>
                SameExpression(first.Value, second.Value),
            (SemanticStatement.StoreIntrinsic first, SemanticStatement.StoreIntrinsic second) =>
                first.Name == second.Name
                && SameWidth(first.AccessWidth, second.AccessWidth)
                && SameExpressions(first.Arguments, second.Arguments),
            (SemanticStatement.Return first, SemanticStatement.Return second) =>
                SameExpression(first.Value, second.Value),
            (SemanticStatement.Throw first, SemanticStatement.Throw second) =>
                first.IsRethrow == second.IsRethrow
                && first.RuntimeRaised == second.RuntimeRaised
                && SameExpression(first.Value, second.Value),
            (SemanticStatement.MemoryFence, SemanticStatement.MemoryFence) => true,
            _ => false
        };

    private static bool SameExpressions(
        ImmutableArray<SemanticExpression> left,
        ImmutableArray<SemanticExpression> right)
    {
        if (left.Length != right.Length)
        {
            return false;
        }

        for (var index = 0; index < left.Length; index++)
        {
            if (!SameExpression(left[index], right[index]))
            {
                return false;
            }
        }

        return true;
    }

    private static ImmutableArray<SemanticExpression> Items(ImmutableArray<SemanticExpression> items) =>
        items.IsDefault ? [] : items;

    /// <summary>访存宽度（字节）：0 是不知道，不能与具体宽度划等号。4 字节的写与 8 字节的写不是同一句。</summary>
    private static bool SameWidth(int left, int right) => left == right;

    private static bool SameExpression(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (null, _) or (_, null) => false,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                SameConstant(first.Value, second.Value),
            // 只认 SSA 编号。ARM 会把 x0 先后交给 as IList 和 as IDictionary，
            // 名字相同不是同一个值。隐藏 MethodInfo 的不同编号由各趟跳过，不在这里并。
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            // 实例字段连接收者一起比：a.Count 与 b.Count 不是同一个值（只比字段键时，NullCoalesceAssign 之类会把
            // `if (a.f == null) b.f = v;` 认成 `a.f ??= v`）。
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                Model.FieldKey.TokenCompatibleEquals(first.Key, second.Key)
                && first.IsStatic == second.IsStatic
                && SameExpression(first.Receiver, second.Receiver),
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator
                && SameExpression(first.Left, second.Left)
                && SameExpression(first.Right, second.Right),
            // 转换的目标是运算的一部分（见 SemanticConversions）：以前只有 as / cast 比，而且是连证据一起比的记录相等——
            // 两处各自降层出来的同一个转换证据不同，比不上；截断 / 扩展 / 浮点转换的宽度又完全不比。
            (SemanticExpression.Unary first, SemanticExpression.Unary second) =>
                first.Operator == second.Operator
                && (!SemanticConversions.IsConversion(first.Operator) || SemanticConversions.SameTarget(first.Operator, first.Type, second.Type))
                && SameExpression(first.Operand, second.Operand),
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && first.Dispatch == second.Dispatch
                && Equals(first.Method, second.Method)
                && SameExpression(first.Receiver, second.Receiver)
                && SameExpression(first.StructureReturn, second.StructureReturn)
                && SameExpressions(first.Arguments, second.Arguments),
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                SameExpression(first.Array, second.Array)
                && SameExpression(first.Index, second.Index)
                && SameExpression(first.Second, second.Second)
                && SameExpressions(Items(first.ExtraIndices), Items(second.ExtraIndices)),
            (SemanticExpression.NewObject first, SemanticExpression.NewObject second) =>
                first.ObjectType == second.ObjectType
                && first.SameInitializerForm(second)
                && SameExpressions(first.Arguments, second.Arguments),
            (SemanticExpression.NewArray first, SemanticExpression.NewArray second) =>
                first.ElementType == second.ElementType
                && SameExpression(first.Length, second.Length)
                && SameExpressions(Items(first.ExtraLengths), Items(second.ExtraLengths))
                && SameExpressions(Items(first.Elements), Items(second.Elements))
                && SameBytes(first.RawByteElements, second.RawByteElements),
            (SemanticExpression.Dereference first, SemanticExpression.Dereference second) =>
                SameExpression(first.Pointer, second.Pointer)
                && SemanticConversions.SameTarget(first.Type, second.Type),
            (SemanticExpression.AddressOf first, SemanticExpression.AddressOf second) =>
                SameExpression(first.Target, second.Target),
            (SemanticExpression.StackAlloc first, SemanticExpression.StackAlloc second) =>
                first.ElementType == second.ElementType
                && SameExpression(first.Count, second.Count),
            (SemanticExpression.Lambda first, SemanticExpression.Lambda second) =>
                ReferenceEquals(first, second),
            (SemanticExpression.RuntimeIntrinsic first, SemanticExpression.RuntimeIntrinsic second) =>
                first.Name == second.Name
                && SameWidth(first.AccessWidth, second.AccessWidth)
                && (first.Name != "Default" || SemanticConversions.SameTarget(first.Type, second.Type))
                && SameExpression(first.StructureReturn, second.StructureReturn)
                && SameExpressions(Items(first.FloatRegisters), Items(second.FloatRegisters))
                && SameExpressions(first.Arguments, second.Arguments),
            (SemanticExpression.Await first, SemanticExpression.Await second) =>
                SameExpression(first.Expression, second.Expression),
            (SemanticExpression.Unknown first, SemanticExpression.Unknown second) =>
                first.Reason == second.Reason && first.Address == second.Address,
            _ => false
        };

    private static bool SameConstant(object? left, object? right) =>
        (left, right) switch
        {
            (float a, float b) => BitConverter.SingleToInt32Bits(a) == BitConverter.SingleToInt32Bits(b),
            (double a, double b) => BitConverter.DoubleToInt64Bits(a) == BitConverter.DoubleToInt64Bits(b),
            (float or double, _) or (_, float or double) => false,
            (sbyte or byte or short or ushort or int or uint or long or ulong,
             sbyte or byte or short or ushort or int or uint or long or ulong) =>
                TryIntegerValue(left, out var ln) && TryIntegerValue(right, out var rn) && ln == rn,
            _ => Equals(left, right)
        };

    private static bool TryIntegerValue(object value, out decimal numeric)
    {
        switch (value)
        {
            case ulong u:
                numeric = u;
                return true;
            case long s:
                numeric = s;
                return true;
            case uint u:
                numeric = u;
                return true;
            case int s:
                numeric = s;
                return true;
            case ushort u:
                numeric = u;
                return true;
            case short s:
                numeric = s;
                return true;
            case byte u:
                numeric = u;
                return true;
            case sbyte s:
                numeric = s;
                return true;
            default:
                numeric = 0m;
                return false;
        }
    }

    private static bool SameBytes(ImmutableArray<byte> left, ImmutableArray<byte> right)
    {
        if (left.IsDefaultOrEmpty && right.IsDefaultOrEmpty)
        {
            return true;
        }

        if (left.IsDefaultOrEmpty || right.IsDefaultOrEmpty || left.Length != right.Length)
        {
            return false;
        }

        return left.AsSpan().SequenceEqual(right.AsSpan());
    }
}
