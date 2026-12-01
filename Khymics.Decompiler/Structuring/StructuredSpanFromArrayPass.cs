using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 内联展开的 <c>new Span&lt;T&gt;(arr)</c>：Span / ReadOnlySpan 按值传，两个通用寄存器里是（首元素的托管指针, 长度），
/// 构造体内联之后就是 <c>arr == null ? (null, 0) : (arr + 32, arr.Length)</c>（il2cpp 数组数据从 32 起，2020–6000 相同）。
/// 降层把拼不回字段构造的这种实参两格都留成 <c>insert.register_lane</c>；这里认出两格是同一个数组的数据起点与长度
/// （各自可以挂在同一个判空的选择下）时写成 <c>new Span&lt;T&gt;(arr)</c>——数组为 null 时构造得到 default，与机器码一致。
/// Unity 6 的 <c>GeometryUtility.TestPlanesAABB</c> / <c>CalculateFrustumPlanes</c> 这类绑定都这么传。
/// 判据只有 ABI 与数组头布局。
/// </summary>
public sealed class StructuredSpanFromArrayPass : IStructuredResugaringPass
{
    private static readonly TypeKey MemoryExtensionsTypeKey = new("mscorlib.dll", "System", "MemoryExtensions");
    private static readonly TypeKey MemoryMarshalTypeKey = new("mscorlib.dll", "System.Runtime.InteropServices", "MemoryMarshal");
    private static readonly TypeKey UnsafeTypeKey = new("mscorlib.dll", "System.Runtime.CompilerServices", "Unsafe");

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var run = new StructuredSpanFromArrayPass { _singleAssigned = SingleAssigned(body) };
        return run.RewriteCore(body, context);
    }

    private StructuredStatement.Block RewriteCore(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        var counts = StructuredExpressionWalk.CountLocals(body);
        var rewritten = RewriteBlock(body, counts);
        var byRefLocals = CollectByRefLocals(rewritten);
        rewritten = RewriteSpanHeadAndByRefAssignments(rewritten, byRefLocals);
        return StructuredExpressionMap.Map(
            rewritten,
            expression => SpanOf(expression, context, byRefLocals)
                ?? SpanLaneRead(expression)
                ?? SpanByRefCallArgument(expression)
                ?? ByReferenceElementLoad(expression, context, byRefLocals)
                ?? expression);
    }

    private (SemanticExpression Span, TypeKey SpanType, TypeKey ElementType)? ResolveSpanValue(SemanticExpression expression)
    {
        var current = PeelCast(expression);
        if (current is SemanticExpression.Local local
            && current.Type is not TypeConstraint.ManagedValue
            && _singleAssigned is { } single
            && single.TryGetValue(local.Id, out var defined))
        {
            current = PeelCast(defined);
        }

        if (current.Type is TypeConstraint.ManagedValue { Type: var spanType }
            && SemanticLoweringSession.IsSpanLike(spanType)
            && spanType.Arguments.Length == 1
            && AbiTypeKeys.IsFullyBound(spanType.Arguments[0]))
        {
            return (current, spanType, spanType.Arguments[0]);
        }

        return null;
    }

    private static TypeKey? ByRefElementOf(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "ByReference`1", Arguments: [var elem] } }
                when AbiTypeKeys.IsFullyBound(elem) => elem,
            // Unity 6000.5+ / CoreCLR：Span<T> / ReadOnlySpan<T> 不再使用 Mono ByReference<T> _pointer，
            // 直接使用 C# 11 `internal readonly ref T _reference`（TypeConstraint.ManagedByRef）。
            TypeConstraint.ManagedByRef { Type: { } refElem }
                when AbiTypeKeys.IsFullyBound(refElem) => refElem,
            _ => null
        };

    /// <summary>
    /// 识别跨分支承载 <c>ByReference&lt;T&gt;</c> 的局部（一臂赋 <c>span._pointer</c>，另一臂因 AAPCS64 首寄存器字约定
    /// 赋整颗 <c>Span&lt;T&gt;</c>/<c>ReadOnlySpan&lt;T&gt;</c>）：所有定义都来自同一元素类型 <c>T</c> 的
    /// <c>ByReference&lt;T&gt;</c> 或 <c>Span&lt;T&gt;</c>/<c>ReadOnlySpan&lt;T&gt;</c>，且至少有一处明确是 <c>ByReference&lt;T&gt;</c>。
    /// </summary>
    private Dictionary<int, TypeKey> CollectByRefLocals(StructuredStatement.Block body)
    {
        var defs = new Dictionary<int, List<SemanticExpression>>();
        Collect(body);
        var result = new Dictionary<int, TypeKey>();
        foreach (var (id, values) in defs)
        {
            TypeKey? elem = null;
            var hasExplicitByRef = false;
            var valid = values.Count > 0;
            foreach (var value in values)
            {
                if (value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.Length: 0 })
                {
                    continue;
                }

                TypeKey? candidate = null;
                if (ByRefElementOf(value.Type) is { } directElem)
                {
                    candidate = directElem;
                    hasExplicitByRef = true;
                }
                else if (ResolveSpanValue(value) is var (_, _, spanElem))
                {
                    candidate = spanElem;
                }

                if (candidate is null || (elem is { } existing && !TypeKey.SameDefinition(existing, candidate.Value)))
                {
                    valid = false;
                    break;
                }

                elem = candidate;
            }

            if (valid && hasExplicitByRef && elem is { } resolved)
            {
                result[id] = resolved;
            }
        }

        return result;

        void Collect(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }:
                    if (!defs.TryGetValue(target.Id, out var list))
                    {
                        defs[target.Id] = list = [];
                    }

                    list.Add(value);
                    break;
                case StructuredStatement.Block block:
                    foreach (var nested in block.Statements)
                    {
                        Collect(nested);
                    }

                    break;
                case StructuredStatement.If branch:
                    Collect(branch.Then);
                    if (branch.Else is { } otherwise)
                    {
                        Collect(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Collect(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Collect(loop.Body);
                    break;
                case StructuredStatement.For loop:
                    Collect(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    Collect(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    Collect(scope.Body);
                    break;
                case StructuredStatement.Switch selection:
                    foreach (var item in selection.Cases)
                    {
                        Collect(item.Body);
                    }

                    Collect(selection.Default);
                    break;
                case StructuredStatement.Try guarded:
                    Collect(guarded.Body);
                    Collect(guarded.Handler);
                    break;
            }
        }
    }

    private StructuredStatement.Block RewriteSpanHeadAndByRefAssignments(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, TypeKey> byRefLocals)
    {
        if (byRefLocals.Count == 0)
        {
            return block;
        }

        return MapBlock(block);

        StructuredStatement.Block MapBlock(StructuredStatement.Block current) =>
            current with { Statements = [.. current.Statements.Select(MapStatement)] };

        StructuredStatement MapStatement(StructuredStatement statement) => statement switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
            } semantic
                when byRefLocals.TryGetValue(target.Id, out var elem)
                     && ResolveSpanValue(value) is var (spanExpr, spanType, spanElem)
                     && TypeKey.SameDefinition(elem, spanElem) =>
                semantic with
                {
                    Statement = assign with
                    {
                        Target = target.Type is TypeConstraint.Unknown
                            ? target with { Type = new TypeConstraint.ManagedValue(MakeByRefKey(elem), target.Evidence) }
                            : target,
                        Value = MakeSpanPointerField(spanExpr, spanType, elem, value.Evidence)
                    }
                },
            StructuredStatement.Block nested => MapBlock(nested),
            StructuredStatement.If branch => branch with
            {
                Then = MapBlock(branch.Then),
                Else = branch.Else is { } otherwise ? MapBlock(otherwise) : null
            },
            StructuredStatement.While loop => loop with { Body = MapBlock(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = MapBlock(loop.Body) },
            StructuredStatement.For loop => loop with { Body = MapBlock(loop.Body) },
            StructuredStatement.ForEach loop => loop with { Body = MapBlock(loop.Body) },
            StructuredStatement.Using scope => scope with { Body = MapBlock(scope.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(c => c with { Body = MapBlock(c.Body) })],
                Default = MapBlock(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = MapBlock(guarded.Body),
                Handler = MapBlock(guarded.Handler)
            },
            _ => statement
        };
    }

    private static TypeKey MakeByRefKey(TypeKey elem) =>
        new("mscorlib.dll", "System", "ByReference`1", GenericArguments: [elem]);

    private static SemanticExpression.Field MakeSpanPointerField(SemanticExpression spanExpr, TypeKey spanType, TypeKey elem, EvidenceSet evidence) =>
        new(
            new FieldKey(spanType, "_pointer"),
            spanExpr,
            false,
            new TypeConstraint.ManagedValue(MakeByRefKey(elem), evidence),
            evidence);

    private static SemanticExpression.Field MakeSpanLengthField(SemanticExpression spanExpr, TypeKey spanType, EvidenceSet evidence) =>
        new(
            new FieldKey(spanType, "_length"),
            spanExpr,
            false,
            new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            evidence);

    /// <summary><c>load.compound_part(span, 1)</c> 读取 Span/ReadOnlySpan 高位 8 字节寄存器字，其有效载荷为 <c>span._length</c>。</summary>
    private SemanticExpression? SpanLaneRead(SemanticExpression expression)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var source, var laneExpr]
            }
            && SemanticConstants.TryInt64(laneExpr, out var lane)
            && ResolveSpanValue(source) is var (spanExpr, spanType, elem))
        {
            if (lane == 0)
            {
                return MakeSpanPointerField(spanExpr, spanType, elem, expression.Evidence);
            }

            if (lane == 1)
            {
                return MakeSpanLengthField(spanExpr, spanType, expression.Evidence);
            }
        }

        return null;
    }

    /// <summary>
    /// AAPCS64 中将 <c>Span&lt;T&gt;</c>/<c>ReadOnlySpan&lt;T&gt;</c> 的首寄存器字直接传给 <c>ref T</c> 形参
    /// （如内联的 <c>SpanHelpers.IndexOf(ref char, char, int)</c>）：实参就是 <c>span._pointer.Value</c>（按 ref 传递），
    /// 不能把整颗 <c>ReadOnlySpan&lt;T&gt;</c> 强转成 <c>T</c>（否则触发 <c>Il2CppIntrinsics.ToPointer</c>）。
    /// </summary>
    private SemanticExpression? SpanByRefCallArgument(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
        {
            return null;
        }

        ImmutableArray<SemanticExpression>.Builder? updated = null;
        var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
        for (var i = 0; i < count; i++)
        {
            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Type: { } expectedElem }
                && ResolveSpanValue(call.Arguments[i]) is var (spanExpr, spanType, spanElem)
                && TypeKey.SameDefinition(expectedElem, spanElem))
            {
                updated ??= call.Arguments.ToBuilder();
                var ev = call.Arguments[i].Evidence;
                var byRefKey = MakeByRefKey(spanElem);
                var ptrField = MakeSpanPointerField(spanExpr, spanType, spanElem, ev);
                updated[i] = new SemanticExpression.Field(
                    new FieldKey(byRefKey, "Value"),
                    ptrField,
                    false,
                    new TypeConstraint.ManagedByRef(spanElem, ev),
                    ev);
            }
        }

        return updated is null ? null : call with { Arguments = updated.ToImmutable() };
    }

    /// <summary>整个体里只赋值过一次的局部与那次的值（数据起点常被提到循环外算好：`array = A + 32`，再在用处复用）。</summary>
    private Dictionary<int, SemanticExpression>? _singleAssigned;

    private static Dictionary<int, SemanticExpression> SingleAssigned(StructuredStatement.Block body)
    {
        var values = new Dictionary<int, SemanticExpression?>();
        Collect(body);
        return values.Where(pair => pair.Value is not null).ToDictionary(pair => pair.Key, pair => pair.Value!);

        void Collect(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } }:
                    values[local.Id] = values.ContainsKey(local.Id) ? null : value;
                    break;
                case StructuredStatement.Block block:
                    foreach (var nested in block.Statements)
                    {
                        Collect(nested);
                    }

                    break;
                case StructuredStatement.If branch:
                    Collect(branch.Then);
                    if (branch.Else is { } otherwise)
                    {
                        Collect(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Collect(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Collect(loop.Body);
                    break;
                case StructuredStatement.For loop:
                    // for 的初值 / 步进也是赋值：经它们改的局部不算只赋一次。
                    foreach (var local in new[] { loop.Initializer, loop.Iterator }
                                 .Where(part => part is not null)
                                 .SelectMany(part => SemanticExpressionWalk.All(part!))
                                 .OfType<SemanticExpression.Local>())
                    {
                        values[local.Id] = null;
                    }

                    Collect(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    // `foreach (var _ in …)` 没有迭代变量。
                    if (loop.Item is { } variable)
                    {
                        values[variable.Id] = null;
                    }

                    Collect(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    values[scope.Resource.Id] = null;
                    Collect(scope.Body);
                    break;
                case StructuredStatement.Switch selection:
                    foreach (var item in selection.Cases)
                    {
                        Collect(item.Body);
                    }

                    Collect(selection.Default);
                    break;
                case StructuredStatement.Try guarded:
                    if (guarded.Exception is { } caught)
                    {
                        values[caught.Id] = null;
                    }

                    Collect(guarded.Body);
                    Collect(guarded.Handler);
                    break;
            }
        }
    }

    /// <summary>
    /// 两格分别落在两个局部里、由紧挨在前面的一个 if/else 赋值（`if (A != null) { length = A.Length; p = A + 32; } else { length = 0; p = null; }`，
    /// 两个变量的选择收不成 <c>ssa.select</c>）：这两个局部别处都不用时，去掉那个 if，用处写成 <c>new Span&lt;T&gt;(A)</c>。
    /// </summary>
    private StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, IReadOnlyDictionary<int, int> counts)
    {
        var statements = block.Statements.Select(statement => RewriteNested(statement, counts)).ToList();
        for (var index = 0; index + 1 < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.If branch
                || BranchLanes(branch) is not var (pointer, length, source, isString))
            {
                continue;
            }

            // 前面同一块里给这两个局部的声明占位（`v = Uninitialized`，发射成不带初值的声明）随它们一起去掉。
            var placeholders = Enumerable.Range(0, index)
                .Where(at => IsPlaceholder(statements[at], pointer) || IsPlaceholder(statements[at], length))
                .ToList();
            var placed = placeholders.Count(at => IsPlaceholder(statements[at], pointer));
            if (counts.GetValueOrDefault(pointer) != 3 + placed
                || counts.GetValueOrDefault(length) != 3 + placeholders.Count - placed)
            {
                continue;
            }

            // 允许消费点不在紧邻的下一句，而在同一块之后的任意语句（例如后面 do/while 循环里复用提前算好的 string span），
            // 只要中间没有改写源对象局部。
            var consumer = -1;
            StructuredStatement? replaced = null;
            for (var target = index + 1; target < statements.Count; target++)
            {
                if (ReplaceLanes(statements[target], pointer, length, source, isString) is { } candidate)
                {
                    consumer = target;
                    replaced = candidate;
                    break;
                }

                if (ReassignsSource(statements[target], source))
                {
                    break;
                }
            }

            if (consumer < 0 || replaced is null)
            {
                continue;
            }

            statements[consumer] = replaced;
            statements.RemoveAt(index);
            foreach (var at in Enumerable.Reverse(placeholders))
            {
                statements.RemoveAt(at);
            }

            index -= placeholders.Count;
        }

        return block with { Statements = [.. statements] };
    }

    private static bool IsPlaceholder(StructuredStatement statement, int local) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.Length: 0 }
            }
        }
        && target.Id == local;

    private StructuredStatement RewriteNested(StructuredStatement statement, IReadOnlyDictionary<int, int> counts) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, counts),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then, counts),
                Else = conditional.Else is { } otherwise ? RewriteBlock(otherwise, counts) : null
            },
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, counts) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, counts) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, counts) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, counts) },
            StructuredStatement.Using scope => scope with { Body = RewriteBlock(scope.Body, counts) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = RewriteBlock(item.Body, counts) })],
                Default = RewriteBlock(selection.Default, counts)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, counts),
                Handler = RewriteBlock(guarded.Handler, counts)
            },
            _ => statement
        };

    private static bool ReassignsSource(StructuredStatement statement, SemanticExpression source)
    {
        if (source is not SemanticExpression.Local and not SemanticExpression.Parameter)
        {
            return true;
        }

        return HasAssignment(statement, source);

        static bool HasAssignment(StructuredStatement current, SemanticExpression target) => current switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } =>
                StructuredEquality.Same(assign.Target, target),
            StructuredStatement.Block block => block.Statements.Any(s => HasAssignment(s, target)),
            StructuredStatement.If branch => HasAssignment(branch.Then, target)
                || (branch.Else is { } otherwise && HasAssignment(otherwise, target)),
            StructuredStatement.While loop => HasAssignment(loop.Body, target),
            StructuredStatement.DoWhile loop => HasAssignment(loop.Body, target),
            StructuredStatement.For loop => HasAssignment(loop.Body, target),
            StructuredStatement.ForEach loop => HasAssignment(loop.Body, target),
            StructuredStatement.Using scope => HasAssignment(scope.Body, target),
            StructuredStatement.Switch selection => selection.Cases.Any(c => HasAssignment(c.Body, target))
                || HasAssignment(selection.Default, target),
            StructuredStatement.Try guarded => HasAssignment(guarded.Body, target) || HasAssignment(guarded.Handler, target),
            _ => false
        };
    }

    /// <summary>
    /// if/else 两臂各给两个局部赋一次值：一臂是数组 A 的（数据起点, 长度）或字符串 S 的（GetRawStringData(), Length），
    /// 另一臂是 (null, 0)，条件是 A / S 的判空、方向对得上。
    /// </summary>
    private (int Pointer, int Length, SemanticExpression Source, bool IsString)? BranchLanes(StructuredStatement.If branch)
    {
        if (branch.Else is not { } otherwise
            || NullTest(branch.Condition) is not var (tested, isNullWhenTrue)
            || ArmAssigns(isNullWhenTrue ? otherwise : branch.Then) is not { } full
            || ArmAssigns(isNullWhenTrue ? branch.Then : otherwise) is not { } empty)
        {
            return null;
        }

        foreach (var (pointer, length) in new[] { (0, 1), (1, 0) })
        {
            if (full[pointer].Local.Id == empty[pointer].Local.Id
                && full[length].Local.Id == empty[length].Local.Id
                && full[pointer].Local.Id != full[length].Local.Id
                && IsZero(empty[pointer].Value)
                && IsZero(empty[length].Value))
            {
                if (DataStartOf(full[pointer].Value) is { } array
                    && LengthOf(full[length].Value) is { } measured
                    && StructuredEquality.Same(array, measured)
                    && StructuredEquality.Same(array, tested))
                {
                    return (full[pointer].Local.Id, full[length].Local.Id, array, false);
                }

                if (StringDataStartOf(full[pointer].Value) is { } text
                    && StringLengthOf(full[length].Value) is { } textLength
                    && StructuredEquality.Same(text, textLength)
                    && StructuredEquality.Same(text, tested))
                {
                    return (full[pointer].Local.Id, full[length].Local.Id, text, true);
                }
            }
        }

        return null;
    }

    /// <summary>
    /// 一臂给两个局部赋一次值；允许前面夹一句单次使用的临时局部（如 `tmp = (nint)model.GetRawStringData(); length = model.Length; ptr = tmp;`）。
    /// </summary>
    private static (SemanticExpression.Local Local, SemanticExpression Value)[]? ArmAssigns(StructuredStatement.Block arm)
    {
        var flat = StructuredBlocks.Flatten(arm).Statements;
        if (flat.Length == 2)
        {
            var assigns = new (SemanticExpression.Local, SemanticExpression)[2];
            for (var index = 0; index < 2; index++)
            {
                if (flat[index] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } })
                {
                    return null;
                }

                assigns[index] = (local, value);
            }

            return assigns;
        }

        if (flat.Length == 3
            && flat[0] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local temp, Value: var tempValue } }
            && flat[1] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local second, Value: var secondValue } }
            && flat[2] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local third, Value: var thirdValue } })
        {
            if (PeelCast(thirdValue) is SemanticExpression.Local usedThird && usedThird.Id == temp.Id)
            {
                return [(second, secondValue), (third, tempValue)];
            }

            if (PeelCast(secondValue) is SemanticExpression.Local usedSecond && usedSecond.Id == temp.Id)
            {
                return [(second, tempValue), (third, thirdValue)];
            }
        }

        return null;
    }

    /// <summary>这一句里正好一处 `insert(insert(default, 0, 指针局部), 1, 长度局部)` 换成 `new Span&lt;T&gt;(A)` 或 `MemoryExtensions.AsSpan(S)`。</summary>
    private static StructuredStatement? ReplaceLanes(StructuredStatement statement, int pointer, int length, SemanticExpression source, bool isString)
    {
        var replaced = 0;
        var rewritten = StructuredExpressionMap.Map(statement, expression =>
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: RegisterLanes.Insert,
                    Arguments:
                    [
                        SemanticExpression.RuntimeIntrinsic
                        {
                            Name: RegisterLanes.Insert,
                            Arguments: [SemanticExpression.RuntimeIntrinsic { Name: "Default" }, _, SemanticExpression.Local first]
                        },
                        _,
                        SemanticExpression.Local second
                    ],
                    Type: TypeConstraint.ManagedValue { Type: var spanType }
                }
                && first.Id == pointer
                && second.Id == length
                && (isString
                    ? ConstructedStringSpan(spanType, source, expression.Evidence)
                    : Constructed(spanType, source, expression.Evidence)) is { } constructed)
            {
                replaced++;
                return constructed;
            }

            return expression;
        });
        return replaced == 1 ? rewritten : null;
    }

    private SemanticExpression? SpanOf(
        SemanticExpression expression,
        StructuredResugaringContext context,
        IReadOnlyDictionary<int, TypeKey> byRefLocals)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: RegisterLanes.Insert,
                Arguments:
                [
                    SemanticExpression.RuntimeIntrinsic
                    {
                        Name: RegisterLanes.Insert,
                        Arguments: [SemanticExpression.RuntimeIntrinsic { Name: "Default" }, var firstLane, var pointer]
                    },
                    var secondLane,
                    var length
                ],
                Type: TypeConstraint.ManagedValue { Type: var spanType }
            }
            || !SemanticLoweringSession.IsSpanLike(spanType)
            || !SemanticConstants.TryInt64(firstLane, out var first) || first != 0
            || !SemanticConstants.TryInt64(secondLane, out var second) || second != 1)
        {
            return null;
        }

        if (ArrayOf(pointer, length) is { } array
            && Constructed(spanType, array, expression.Evidence) is { } arraySpan)
        {
            return arraySpan;
        }

        if (StringOf(pointer, length) is { } text
            && ConstructedStringSpan(spanType, text, expression.Evidence) is { } stringSpan)
        {
            return stringSpan;
        }

        // 通用两格构造回退：Span<T> / ReadOnlySpan<T> 的两格是 (ByReference<T> 或 ref T 首元素指针, int 长度)，
        // 按标准 BCL MemoryMarshal.CreateReadOnlySpan<T> / CreateSpan<T>(ref ptr.Value, (int)len) 还原。
        return TryCreateSpanFromPointerAndLength(spanType, pointer, length, expression.Evidence, context, byRefLocals);
    }

    /// <summary>
    /// 将内联的 <c>ByReference&lt;T&gt;</c> 按步长元素读取（如 <c>load.unknown(pointer, index &lt;&lt; 1)</c> 读 <c>char</c>）
    /// 还原为 <c>Unsafe.Add&lt;T&gt;(ref pointer.Value, index)</c>（与 BCL <c>Span&lt;T&gt;.this[int]</c> 实现一致）。
    /// </summary>
    private static SemanticExpression? ByReferenceElementLoad(
        SemanticExpression expression,
        StructuredResugaringContext context,
        IReadOnlyDictionary<int, TypeKey> byRefLocals)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
            || load.Arguments.Length is < 1 or > 2)
        {
            return null;
        }

        var pointer = load.Arguments[0];
        TypeKey? byRefType = null;
        TypeKey elemType;
        var isCoreClrDirectRef = false;
        if (pointer.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "ByReference`1", Arguments: [var directElem] } directByRef }
            && AbiTypeKeys.IsFullyBound(directElem))
        {
            byRefType = directByRef;
            elemType = directElem;
        }
        else if (pointer.Type is TypeConstraint.ManagedByRef { Type: { } refElem }
            && AbiTypeKeys.IsFullyBound(refElem))
        {
            elemType = refElem;
            isCoreClrDirectRef = true;
        }
        else if (pointer is SemanticExpression.Local ptrLocal && byRefLocals.TryGetValue(ptrLocal.Id, out var inferredElem))
        {
            byRefType = MakeByRefKey(inferredElem);
            elemType = inferredElem;
            if (ptrLocal.Type is TypeConstraint.Unknown)
            {
                pointer = ptrLocal with { Type = new TypeConstraint.ManagedValue(byRefType.Value, ptrLocal.Evidence) };
            }
        }
        else
        {
            return null;
        }

        if (ElementByteSize(elemType, context) is not (> 0 and var elemSize))
        {
            return null;
        }

        if (load.AccessWidth > 0 && load.AccessWidth != elemSize)
        {
            return null;
        }

        SemanticExpression? indexExpr;
        if (load.Arguments.Length == 1)
        {
            indexExpr = null;
        }
        else if (ExtractElementIndex(load.Arguments[1], elemSize) is { } extracted)
        {
            indexExpr = extracted;
        }
        else
        {
            return null;
        }

        var evidence = load.Evidence;
        var elemByRef = new TypeConstraint.ManagedByRef(elemType, evidence);
        SemanticExpression valueRef = isCoreClrDirectRef
            ? pointer
            : new SemanticExpression.Field(new FieldKey(byRefType!.Value, "Value"), pointer, false, elemByRef, evidence);
        if (indexExpr is null || (SemanticConstants.TryInt64(indexExpr, out var zero) && zero == 0))
        {
            return valueRef;
        }

        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var indexArg = indexExpr.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed }
            ? indexExpr
            : new SemanticExpression.Unary("cast", indexExpr, i32, evidence);
        return new SemanticExpression.Call(
            new MethodKey(UnsafeTypeKey, "Add", GenericArity: 1, GenericArguments: [elemType]),
            "Unsafe.Add",
            null,
            [valueRef, indexArg],
            CallDispatch.Direct,
            elemByRef,
            evidence,
            [elemByRef, i32])
        {
            GenericArgumentsProven = true
        };
    }

    private static SemanticExpression? TryCreateSpanFromPointerAndLength(
        TypeKey spanType,
        SemanticExpression pointer,
        SemanticExpression length,
        EvidenceSet evidence,
        StructuredResugaringContext context,
        IReadOnlyDictionary<int, TypeKey> byRefLocals)
    {
        var inferredByRefElem = pointer is SemanticExpression.Local ptrLocal && byRefLocals.TryGetValue(ptrLocal.Id, out var inferred)
            ? inferred
            : (TypeKey?)null;
        var elementKey = spanType.Arguments.Length == 1
            ? spanType.Arguments[0]
            : ByRefElementOf(pointer.Type) ?? inferredByRefElem;
        if (elementKey is not { } elem || !AbiTypeKeys.IsFullyBound(elem))
        {
            return null;
        }

        var isReadOnly = spanType.Name == "ReadOnlySpan`1";
        var constructed = spanType with { GenericArguments = [elem] };
        var resultType = new TypeConstraint.ManagedValue(constructed, evidence);
        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var lenArg = length.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed }
            ? length
            : new SemanticExpression.Unary("cast", length, i32, evidence);
        var elemByRef = new TypeConstraint.ManagedByRef(elem, evidence);

        SemanticExpression? refArg = null;
        if (pointer.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "ByReference`1" } byRefType })
        {
            refArg = new SemanticExpression.Field(new FieldKey(byRefType, "Value"), pointer, false, elemByRef, evidence);
        }
        else if (inferredByRefElem is { } inferredKey)
        {
            var typedPtr = pointer is SemanticExpression.Local { Type: TypeConstraint.Unknown } untypedLocal
                ? untypedLocal with { Type = new TypeConstraint.ManagedValue(MakeByRefKey(inferredKey), untypedLocal.Evidence) }
                : pointer;
            refArg = new SemanticExpression.Field(new FieldKey(MakeByRefKey(inferredKey), "Value"), typedPtr, false, elemByRef, evidence);
        }
        else if (pointer.Type is TypeConstraint.ManagedByRef)
        {
            refArg = pointer;
        }

        if (refArg is null)
        {
            return null;
        }

        var methodName = isReadOnly ? "CreateReadOnlySpan" : "CreateSpan";
        return new SemanticExpression.Call(
            new MethodKey(MemoryMarshalTypeKey, methodName, GenericArity: 1, GenericArguments: [elem]),
            $"MemoryMarshal.{methodName}",
            null,
            [refArg, lenArg],
            CallDispatch.Direct,
            resultType,
            evidence,
            [elemByRef, i32])
        {
            GenericArgumentsProven = true
        };
    }

    private static SemanticExpression? ConstructedStringSpan(TypeKey spanType, SemanticExpression text, EvidenceSet evidence)
    {
        if (spanType.Name != "ReadOnlySpan`1" || !IsStringType(text.Type))
        {
            return null;
        }

        var charKey = new TypeKey("mscorlib.dll", "System", "Char");
        var constructed = spanType with { GenericArguments = [charKey] };
        return new SemanticExpression.Call(
            new MethodKey(MemoryExtensionsTypeKey, "AsSpan"),
            "MemoryExtensions.AsSpan",
            null,
            [text],
            CallDispatch.Direct,
            new TypeConstraint.ManagedValue(constructed, evidence),
            evidence,
            [text.Type]);
    }

    private SemanticExpression? StringOf(SemanticExpression pointer, SemanticExpression length)
    {
        if (StringDataStartOf(pointer) is { } direct && StringLengthOf(length) is { } measured && StructuredEquality.Same(direct, measured))
        {
            return direct;
        }

        if (pointer is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var test, var pointerTrue, var pointerFalse] }
            || length is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var lengthTest, var lengthTrue, var lengthFalse] }
            || !StructuredEquality.Same(test, lengthTest)
            || NullTest(test) is not var (tested, isNullWhenTrue))
        {
            return null;
        }

        var (emptyPointer, emptyLength, fullPointer, fullLength) = isNullWhenTrue
            ? (pointerTrue, lengthTrue, pointerFalse, lengthFalse)
            : (pointerFalse, lengthFalse, pointerTrue, lengthTrue);
        return IsZero(emptyPointer) && IsZero(emptyLength) && StringOf(fullPointer, fullLength) is { } text && StructuredEquality.Same(text, tested)
            ? text
            : null;
    }

    private SemanticExpression? StringDataStartOf(SemanticExpression expression)
    {
        var current = PeelCast(expression);
        if (current is SemanticExpression.Local local
            && _singleAssigned is { } single
            && single.TryGetValue(local.Id, out var defined))
        {
            current = PeelCast(defined);
        }

        return current is SemanticExpression.Call
        {
            Method.Name: "GetRawStringData",
            Receiver: { } receiver,
            Arguments.Length: 0
        } && IsStringType(receiver.Type)
            ? receiver
            : null;
    }

    private SemanticExpression? StringLengthOf(SemanticExpression expression)
    {
        var current = PeelCast(expression);
        if (current is SemanticExpression.Local local
            && _singleAssigned is { } single
            && single.TryGetValue(local.Id, out var defined))
        {
            current = PeelCast(defined);
        }

        return current switch
        {
            SemanticExpression.Field { Key.Name: "Length" or "_stringLength", IsStatic: false, Receiver: { } receiver } when IsStringType(receiver.Type) => receiver,
            SemanticExpression.Call { Method.Name: "get_Length", Receiver: { } receiver, Arguments.Length: 0 } when IsStringType(receiver.Type) => receiver,
            _ => null
        };
    }

    private static bool IsStringType(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "String" } };

    private static SemanticExpression PeelCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate", Operand: var inner })
        {
            current = inner;
        }

        return current;
    }

    private static int ElementByteSize(TypeKey elemType, StructuredResugaringContext context) => elemType switch
    {
        { Namespace: "System", Name: "Byte" or "SByte" or "Boolean" } => 1,
        { Namespace: "System", Name: "Char" or "Int16" or "UInt16" } => 2,
        { Namespace: "System", Name: "Int32" or "UInt32" or "Single" } => 4,
        { Namespace: "System", Name: "Int64" or "UInt64" or "Double" or "IntPtr" or "UIntPtr" } => 8,
        _ => context.FieldLookup?.UnboxedInstanceSize(elemType, context.Semantic.Method.DeclaringType) ?? 0
    };

    private static SemanticExpression? ExtractElementIndex(SemanticExpression offset, int elemSize)
    {
        var current = PeelCast(offset);
        if (SemanticConstants.TryInt64(current, out var constant))
        {
            return constant >= 0 && constant % elemSize == 0
                ? new SemanticExpression.Constant((int)(constant / elemSize), new TypeConstraint.Integer(32, Signedness.Signed, offset.Evidence), offset.Evidence)
                : null;
        }

        if (elemSize == 1)
        {
            return current;
        }

        if (current is SemanticExpression.Binary { Operator: "<<" or "shl", Left: var shifted, Right: var shift }
            && SemanticConstants.TryInt64(shift, out var bits)
            && bits is >= 0 and < 16
            && (1 << (int)bits) == elemSize)
        {
            return shifted;
        }

        if (current is SemanticExpression.Binary { Operator: "*" or "mul", Left: var left, Right: var right })
        {
            if (SemanticConstants.TryInt64(right, out var rightScale) && rightScale == elemSize)
            {
                return left;
            }

            if (SemanticConstants.TryInt64(left, out var leftScale) && leftScale == elemSize)
            {
                return right;
            }
        }

        return null;
    }

    /// <summary><c>new Span&lt;元素&gt;(A)</c>：类型实参取数组的元素类型（形参上常是光杆的 <c>Span`1</c>）。</summary>
    private static SemanticExpression? Constructed(TypeKey spanType, SemanticExpression array, EvidenceSet evidence)
    {
        if (!SemanticLoweringSession.IsSpanLike(spanType)
            || !ManagedArrayType.TryElement(array.Type, out var element)
            || ElementKey(element) is not { } elementKey)
        {
            return null;
        }

        var constructed = spanType with { GenericArguments = [elementKey] };
        return new SemanticExpression.NewObject(
            constructed,
            [array],
            new TypeConstraint.ManagedValue(constructed, evidence),
            evidence,
            [array.Type]);
    }

    /// <summary>
    /// 两格是同一个数组 A 的（数据起点, 长度）：直接是 <c>(A + 32, A.Length)</c>，或者挂在同一个条件下、一臂是 (0, 0)、另一臂是它。
    /// 条件得是 A 的判空（A 为 null 时构造给 default，正是那 (0, 0) 一臂）。
    /// </summary>
    private SemanticExpression? ArrayOf(SemanticExpression pointer, SemanticExpression length)
    {
        if (DataStartOf(pointer) is { } direct && LengthOf(length) is { } measured && StructuredEquality.Same(direct, measured))
        {
            return direct;
        }

        if (pointer is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var test, var pointerTrue, var pointerFalse] }
            || length is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var lengthTest, var lengthTrue, var lengthFalse] }
            || !StructuredEquality.Same(test, lengthTest)
            || NullTest(test) is not var (tested, isNullWhenTrue))
        {
            return null;
        }

        var (emptyPointer, emptyLength, fullPointer, fullLength) = isNullWhenTrue
            ? (pointerTrue, lengthTrue, pointerFalse, lengthFalse)
            : (pointerFalse, lengthFalse, pointerTrue, lengthTrue);
        return IsZero(emptyPointer) && IsZero(emptyLength) && ArrayOf(fullPointer, fullLength) is { } array && StructuredEquality.Same(array, tested)
            ? array
            : null;
    }

    /// <summary><c>A + 32</c> / <c>ptr.add(A, 32)</c>（两边次序不限），A 是一维数组；只赋值过一次的局部按那次的值看。</summary>
    private SemanticExpression? DataStartOf(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Local local
            && _singleAssigned is { } single
            && single.TryGetValue(local.Id, out var defined))
        {
            expression = defined;
        }

        var (left, right) = expression switch
        {
            SemanticExpression.Binary { Operator: "+", Left: var a, Right: var b } => (a, b),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var a, var b] } => (a, b),
            _ => (null, null)
        };
        if (left is null || right is null)
        {
            return null;
        }

        var (array, offset) = SemanticConstants.TryInt64(right, out var rightOffset)
            ? (left, rightOffset)
            : SemanticConstants.TryInt64(left, out var leftOffset) ? (right, leftOffset) : (null, 0L);
        return array is not null && offset == ManagedArrayType.VectorOffset && ManagedArrayType.IsSingleDimensional(array.Type)
            ? array
            : null;
    }

    private static SemanticExpression? LengthOf(SemanticExpression expression) =>
        expression is SemanticExpression.Field { Key.Name: "Length", IsStatic: false, Receiver: { } array }
        && ManagedArrayType.IsSingleDimensional(array.Type)
            ? array
            : null;

    /// <summary><c>A == null</c>（为真时 A 是 null）或 <c>A != null</c>（为假时是 null）。</summary>
    private static (SemanticExpression Tested, bool IsNullWhenTrue)? NullTest(SemanticExpression test) => test switch
    {
        SemanticExpression.Binary { Operator: "==" or "!=" } binary when IsZero(binary.Right) =>
            (binary.Left, binary.Operator == "=="),
        SemanticExpression.Binary { Operator: "==" or "!=" } binary when IsZero(binary.Left) =>
            (binary.Right, binary.Operator == "=="),
        _ => null
    };

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var value) && value == 0;

    private static TypeKey? ElementKey(TypeConstraint element) => element switch
    {
        TypeConstraint.ManagedValue { Type: var key } => key,
        TypeConstraint.ManagedReference { Type: { } key } => key,
        _ => null
    };
}
