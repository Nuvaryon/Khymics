using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 整颗赋值后面紧跟着又改写它的一个字段：
/// <list type="bullet">
/// <item><c>T = new Vector3(a, b, c); T.z = d;</c> → <c>T = new Vector3(a, b, d);</c>：平凡构造器（<see cref="ITrivialConstructorLookup"/>，
/// 第 k 个形参原样写进一个字段）的第 k 个形参写的就是这个字段；</item>
/// <item><c>T = E; T.f = E.f;</c> → <c>T = E;</c>：把刚抄进去的值再抄一遍。</item>
/// </list>
/// HFA 的 x / y 按一个 d 寄存器整写、z 另用一个 s 寄存器补写（ARM64 上 12 字节的 Vector3 就是这么存的），整颗那一句里 z 那一格是
/// 别处的值，紧接着才写真正的 z（BombGen 的 <c>lerpBombPos = new Vector3(…, …, …); lerpBombPos.z = z + num;</c>、RopeVisual 的
/// <c>_pos[0] = A; _pos[0].z = A.z;</c>）。
///
/// 合并只在不改语义时做：T 的求值没有副作用（局部、字段链、下标是局部 / 形参 / 常量的数组元素）；所有实参和新值都是纯值
/// （字面量、局部、形参、字段读和它们的运算），新值不读 T 可能落到的存储——同一个局部、同一个字段键、同一种元素的数组元素——
/// 先求值后求值才没有差别；被换掉的实参没有副作用，丢掉不改行为。
/// </summary>
public sealed class StructuredConstructionOverwritePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return new Rewriter(context.FieldLookup as ITrivialConstructorLookup).Block(body);
    }

    private sealed class Rewriter(ITrivialConstructorLookup? constructors)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block)
        {
            var statements = block.Statements.Select(Statement).ToList();
            var changed = statements.Where((statement, index) => !ReferenceEquals(statement, block.Statements[index])).Any();
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign whole } holder
                    || whole.Target.Type is not TypeConstraint.ManagedValue
                    || !IsPureTarget(whole.Target))
                {
                    continue;
                }

                while (Next(statements, index) is { } next
                    && statements[next] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field,
                            Value: var value
                        }
                    }
                    && SameLocation(receiver, whole.Target)
                    && Merge(whole, field, value) is { } merged)
                {
                    if (!ReferenceEquals(merged, whole))
                    {
                        whole = merged;
                        statements[index] = holder with { Statement = whole };
                    }

                    statements.RemoveAt(next);
                    changed = true;
                }
            }

            return changed ? block with { Statements = [.. statements] } : block;
        }

        /// <summary>并好的整颗赋值；只是重复写同一个值时原样返回 <paramref name="whole"/>；合不了为 null。</summary>
        private SemanticStatement.Assign? Merge(SemanticStatement.Assign whole, SemanticExpression.Field field, SemanticExpression value)
        {
            // T = E; T.f = E.f：再抄一遍。
            if (value is SemanticExpression.Field { IsStatic: false, Receiver: { } source } copied
                && copied.Key.Name == field.Key.Name
                && TypeKey.SameDefinition(copied.Key.DeclaringType, field.Key.DeclaringType)
                && (copied.Key.Token is null || field.Key.Token is null || copied.Key.Token == field.Key.Token)
                && SameLocation(source, whole.Value)
                && IsPure(whole.Value))
            {
                return whole;
            }

            // Unity 向量隐式拓宽转换（Vector2 → Vector3/Vector4、Vector3 → Vector4）在 C# 中自动将多出的尾部分量清零：
            // 紧随其后的 `target.z = 0f` / `target.w = 0f` 是二进制按 8B + 4B 分段写入留下的冗余清零，直接吸收。
            if (IsZeroValue(value)
                && whole.Target.Type is TypeConstraint.ManagedValue { Type: { Namespace: "UnityEngine" } targetVec }
                && whole.Value.Type is TypeConstraint.ManagedValue { Type: { Namespace: "UnityEngine" } sourceVec }
                && ((sourceVec.Name == "Vector2" && targetVec.Name == "Vector3" && field.Key.Name == "z")
                    || (sourceVec.Name == "Vector2" && targetVec.Name == "Vector4" && field.Key.Name is "z" or "w")
                    || (sourceVec.Name == "Vector3" && targetVec.Name == "Vector4" && field.Key.Name == "w")))
            {
                return whole;
            }

            if (whole.Value is not SemanticExpression.NewObject created
                || (!created.ParameterTypes.IsDefault && created.ParameterTypes.Any(type => type is TypeConstraint.ManagedByRef))
                || !IsPure(value)
                || ReadsStorageOf(value, whole.Target))
            {
                return null;
            }

            // 对象初始化器 new T { a = x, … } 从零开始按顺序写成员：同名成员换掉值，没有就接在最后（之后的那句写本来也在最后）。
            if (!created.Members.IsDefault)
            {
                if (!created.Arguments.All(IsNonThrowingPure) || !IsNonThrowingPure(value))
                {
                    return null;
                }

                var member = FindMember(created.Members, field.Key);
                return member >= 0
                    ? whole with { Value = created with { Arguments = created.Arguments.SetItem(member, value) } }
                    : whole with
                    {
                        Value = created with
                        {
                            Arguments = created.Arguments.Add(value),
                            ParameterTypes = created.ParameterTypes.IsDefault ? created.ParameterTypes : created.ParameterTypes.Add(field.Type),
                            Members = created.Members.Add(field.Key)
                        }
                    };
            }

            if (constructors?.TrivialConstructorFields(created.ObjectType, created.Arguments.Length) is not { } assigned
                || assigned.Length != created.Arguments.Length)
            {
                return null;
            }

            // 平凡构造没写的字段在 new T(…) 之后就是 0（值类型从全零开始，构造体里另写的也只是清零）：紧跟着再写 0 是空操作
            // （UniTask<bool>(source, token) 在栈上拼时还单独 `strb wzr` 写了一次 result）。
            if (!assigned.Any(written => written.Name == field.Key.Name))
            {
                return IsZeroValue(value) ? whole : null;
            }

            // 换掉第 k 个实参：新值挪到第 k 个实参的位置求值，排在它后面的实参要纯且不抛（求值次序改了），被换掉的那个也要纯且不抛（丢掉不改行为）；
            // 前面的实参照旧先求值（`(IUniTaskSource<bool>)this` 的转换在前面没关系）。
            return assigned.Select((written, position) => (written, position)).Where(pair => pair.written.Name == field.Key.Name).ToList() is [var slot]
                && IsNonThrowingPure(created.Arguments[slot.position])
                && created.Arguments.Skip(slot.position + 1).All(IsNonThrowingPure)
                && (slot.position == created.Arguments.Length - 1 || IsNonThrowingPure(value))
                    ? whole with { Value = created with { Arguments = created.Arguments.SetItem(slot.position, value) } }
                    : null;
        }

        private static int FindMember(ImmutableArray<FieldKey> members, FieldKey field)
        {
            for (var index = 0; index < members.Length; index++)
            {
                var key = members[index];
                if (key.Name == field.Name
                    && TypeKey.SameDefinition(key.DeclaringType, field.DeclaringType)
                    && (key.Token is null || field.Token is null || key.Token == field.Token))
                {
                    return index;
                }
            }

            return -1;
        }

        private static bool IsZeroValue(SemanticExpression value) =>
            value is SemanticExpression.Constant { Value: null or false }
            || value is SemanticExpression.Constant { Value: float single } && single == 0f && !float.IsNegative(single)
            || value is SemanticExpression.Constant { Value: double wide } && wide == 0.0 && !double.IsNegative(wide)
            || value is SemanticExpression.Constant { Value: not (float or double or string) } && SemanticConstants.TryInt64(value, out var bits) && bits == 0;

        /// <summary>
        /// 同一处存储：同一个局部 / 形参、同一个字段（名字相同、声明类型是同一个定义、token 相同或有一边没记）读在同一处上、
        /// 同一个数组的同一个下标。同一个字段的两个键可能一个带 metadata token、一个不带（StaticValues 的静态字段与其分量写）。
        /// </summary>
        private static bool SameLocation(SemanticExpression left, SemanticExpression right) =>
            (left, right) switch
            {
                (SemanticExpression.Local first, SemanticExpression.Local second) => first.Id == second.Id,
                (SemanticExpression.Parameter first, SemanticExpression.Parameter second) => first.Index == second.Index,
                (SemanticExpression.Field first, SemanticExpression.Field second) =>
                    first.IsStatic == second.IsStatic
                    && first.Key.Name == second.Key.Name
                    && TypeKey.SameDefinition(first.Key.DeclaringType, second.Key.DeclaringType)
                    && (first.Key.Token is null || second.Key.Token is null || first.Key.Token == second.Key.Token)
                    && (first.Receiver, second.Receiver) switch
                    {
                        (null, null) => true,
                        ({ } a, { } b) => SameLocation(a, b),
                        _ => false
                    },
                (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                    first.Second is null
                    && second.Second is null
                    && first.ExtraIndices.Length == second.ExtraIndices.Length
                    && SameLocation(first.Array, second.Array)
                    && StructuralEquality.Equal(first.Index, second.Index)
                    && first.ExtraIndices.Zip(second.ExtraIndices).All(pair => StructuralEquality.Equal(pair.First, pair.Second)),
                _ => StructuralEquality.Equal(left, right)
            };

        private static int? Next(List<StructuredStatement> statements, int index)
        {
            for (var at = index + 1; at < statements.Count; at++)
            {
                if (!StructuredContinuation.IsInvisible(statements[at]))
                {
                    return at;
                }
            }

            return null;
        }

        /// <summary>求值没有副作用、两次求值落到同一处的写入目标。</summary>
        private static bool IsPureTarget(SemanticExpression target) =>
            target switch
            {
                SemanticExpression.Local => true,
                SemanticExpression.Field { Receiver: null } => true,
                SemanticExpression.Field { Receiver: { } receiver } => receiver is SemanticExpression.Parameter || IsPureTarget(receiver),
                SemanticExpression.ArrayElement { Second: null, Array: var array, Index: var index, ExtraIndices: var extra } =>
                    IsPureTarget(array)
                    && IsIndexPure(index)
                    && (extra.IsDefaultOrEmpty || extra.All(IsIndexPure)),
                _ => false
            };

        private static bool IsIndexPure(SemanticExpression index) =>
            index is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant;

        /// <summary>
        /// 新值读到 T 可能所在的存储：同一个局部、同一个形参、同一个字段键（经别的引用也可能是同一个对象）、同一种元素类型的数组元素（下标可能相等）。
        /// </summary>
        private static bool ReadsStorageOf(SemanticExpression value, SemanticExpression target)
        {
            var root = target;
            while (root is SemanticExpression.Field { Receiver: { } owner } && owner.Type is TypeConstraint.ManagedValue)
            {
                root = owner;
            }

            return SemanticExpressionWalk.All(value).Any(node => (node, root) switch
            {
                (SemanticExpression.Local read, SemanticExpression.Local written) => read.Id == written.Id,
                (SemanticExpression.Parameter read, SemanticExpression.Parameter written) => read.Index == written.Index,
                (SemanticExpression.Field read, SemanticExpression.Field written) => read.Key.Name == written.Key.Name
                    && TypeKey.SameDefinition(read.Key.DeclaringType, written.Key.DeclaringType),
                (SemanticExpression.Call load, SemanticExpression.Field written) when InlinedAccessorPurity.IsPureLoad(load) =>
                    !written.IsStatic,
                (SemanticExpression.ArrayElement read, SemanticExpression.ArrayElement written) =>
                    TypeConstraintShape.Same(read.Type, written.Type),
                _ => false
            });
        }

        /// <summary>没有副作用、可以挪动求值时刻的值：字面量、局部、形参、字段读（含折回的内联取值器，机器码里就是一次字段读）与它们的运算。</summary>
        private static bool IsPure(SemanticExpression expression) =>
            expression.Type is not TypeConstraint.ManagedByRef
            && expression switch
            {
                SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Field field => field.Receiver is null || IsPure(field.Receiver),
                SemanticExpression.Call call when InlinedAccessorPurity.IsPureLoad(call) => IsPure(call.Receiver!),
                SemanticExpression.Unary unary => IsPureUnaryOperator(unary.Operator)
                    && unary.Operand.Type is not TypeConstraint.ManagedByRef
                    && IsPure(unary.Operand),
                SemanticExpression.Binary binary => IsPureBinaryOperator(binary.Operator)
                    && IsPure(binary.Left)
                    && IsPure(binary.Right),
                _ => false
            };

        private static bool IsNonThrowingPure(SemanticExpression expression) =>
            IsPure(expression) && CannotThrow(expression);

        private static bool CannotThrow(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.Field field => field.Receiver is null
                    ? field.IsStatic
                    : (field.Receiver is SemanticExpression.Parameter { Index: < 0 }
                        || field.Receiver.Type is TypeConstraint.ManagedValue)
                      && CannotThrow(field.Receiver),
                SemanticExpression.Call call when InlinedAccessorPurity.IsPureLoad(call) =>
                    call.Receiver is SemanticExpression.Parameter { Index: < 0 }
                    || (call.Receiver is { Type: TypeConstraint.ManagedValue } && CannotThrow(call.Receiver)),
                SemanticExpression.Unary unary => IsPureUnaryOperator(unary.Operator) && CannotThrow(unary.Operand),
                SemanticExpression.Binary binary => IsPureBinaryOperator(binary.Operator)
                    && CannotThrow(binary.Left)
                    && CannotThrow(binary.Right),
                _ => false
            };

        private static bool IsPureUnaryOperator(string op) =>
            op is not (
                "as" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "*" or "deref" or "box"
                or "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                or "&" or "ref" or "out" or "byref" or "address_of" or "addressof");

        private static bool IsPureBinaryOperator(string op) =>
            op is not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un");

        private StructuredStatement Statement(StructuredStatement statement) =>
            StructuredRewrite.MapBlocks(statement, Block);
    }
}
