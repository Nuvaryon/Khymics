using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// clang 把两臂上同一个取值器提到选择外面只调一次：源码 <c>main != null ? main.transform : transform</c> 成了
/// <c>((main != null) ? main : this).transform</c>（g2 SeaWaterPlane.GetFollowPosition、sa Weapon.GetFireDirWithoutPed）。
/// 两臂类型不同（Camera / SeaWaterPlane）时 C# 定不出条件表达式的类型（CS0173），把这次无参调用 / 字段读分进两臂：
/// <c>(c ? a.transform : this.transform)</c>。每次仍只有一臂求值、恰好读一次。两臂是同一个类型时原样（本来就编得过）。
/// </summary>
public sealed class StructuredSelectMemberPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return MapBlock(body);
    }

    private static StructuredStatement.Block MapBlock(StructuredStatement.Block block) =>
        block with { Statements = [.. block.Statements.Select(MapStructured)] };

    private static StructuredStatement MapStructured(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic plain => plain with { Statement = RewriteStatement(plain.Statement) },
            StructuredStatement.Block nested => MapBlock(nested),
            StructuredStatement.If branch => branch with
            {
                Condition = RewriteExpr(branch.Condition, isLValue: false),
                Then = MapBlock(branch.Then),
                Else = branch.Else is { } otherwise ? MapBlock(otherwise) : null
            },
            StructuredStatement.While loop => loop with
            {
                Condition = RewriteExpr(loop.Condition, isLValue: false),
                Body = MapBlock(loop.Body)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = MapBlock(loop.Body),
                Condition = RewriteExpr(loop.Condition, isLValue: false)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = RewriteStatement(loop.Initializer) is SemanticStatement.Assign initAssign ? initAssign : loop.Initializer,
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(e => RewriteStatement(e) is SemanticStatement.Assign ea ? ea : e)],
                Condition = RewriteExpr(loop.Condition, isLValue: false),
                Iterator = RewriteStatement(loop.Iterator) is SemanticStatement.Assign iterAssign ? iterAssign : loop.Iterator,
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(e => RewriteStatement(e) is SemanticStatement.Assign ea ? ea : e)],
                Body = MapBlock(loop.Body)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Collection = RewriteExpr(loop.Collection, isLValue: false),
                Body = MapBlock(loop.Body)
            },
            StructuredStatement.Using scope => scope with
            {
                Initializer = RewriteExpr(scope.Initializer, isLValue: false),
                Body = MapBlock(scope.Body)
            },
            StructuredStatement.GotoCase { CaseValue: { } caseValue } gotoCase => gotoCase with
            {
                CaseValue = RewriteExpr(caseValue, isLValue: false)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = RewriteExpr(selection.Selector, isLValue: false),
                Cases =
                [
                    .. selection.Cases.Select(arm => arm with
                    {
                        Matches = [.. arm.Matches.Select(m => RewriteExpr(m, isLValue: false))],
                        Body = MapBlock(arm.Body)
                    })
                ],
                Default = MapBlock(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = MapBlock(guarded.Body),
                Handler = MapBlock(guarded.Handler),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Filter = clause.Filter is { } f ? RewriteExpr(f, isLValue: false) : null,
                        Body = MapBlock(clause.Body)
                    })],
                Finally = guarded.Finally is { } fin ? MapBlock(fin) : null
            },
            _ => statement
        };

    private static SemanticStatement RewriteStatement(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = RewriteExpr(assign.Target, isLValue: true),
                Value = RewriteExpr(assign.Value, isLValue: false)
            },
            SemanticStatement.Expression expr => expr with { Value = RewriteExpr(expr.Value, isLValue: false) },
            SemanticStatement.Return { Value: { } val } ret => ret with { Value = RewriteExpr(val, isLValue: false) },
            SemanticStatement.Throw { IsRethrow: false } th => th with { Value = RewriteExpr(th.Value, isLValue: false) },
            SemanticStatement.StoreIntrinsic st => st with
            {
                Arguments = st.Arguments.IsDefaultOrEmpty ? st.Arguments : [.. st.Arguments.Select(a => RewriteExpr(a, isLValue: false))]
            },
            SemanticStatement.ConditionalBranch cb => cb with { Condition = RewriteExpr(cb.Condition, isLValue: false) },
            SemanticStatement.IndirectBranch ib => ib with { Target = RewriteExpr(ib.Target, isLValue: false) },
            _ => statement
        };

    private static SemanticExpression RewriteExpr(SemanticExpression expression, bool isLValue)
    {
        var mapped = expression switch
        {
            SemanticExpression.Unary unary when IsLValueUnary(unary.Operator) =>
                unary with { Operand = RewriteExpr(unary.Operand, isLValue: true) },
            SemanticExpression.AddressOf addr =>
                addr with { Target = RewriteExpr(addr.Target, isLValue: true) },
            SemanticExpression.Field field =>
                field with
                {
                    Receiver = field.Receiver is { } rec
                        ? RewriteExpr(rec, isLValue && rec.Type is TypeConstraint.ManagedValue)
                        : null
                },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } rec
                    ? RewriteExpr(rec, rec.Type is TypeConstraint.ManagedValue && !KnownPureCalls.IsPure(call) && !KnownPureCalls.IsReadOnly(call))
                    : null,
                Arguments = RewriteCallArgs(call.Arguments, call.ParameterTypes),
                StructureReturn = call.StructureReturn is { } sret ? RewriteExpr(sret, isLValue: true) : null,
                HiddenMethodInfo = call.HiddenMethodInfo is { } hidden ? RewriteExpr(hidden, isLValue: false) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteCallArgs(created.Arguments, created.ParameterTypes)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteExpr(binary.Left, isLValue: false),
                Right = RewriteExpr(binary.Right, isLValue: false)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteExpr(unary.Operand, isLValue: false)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteExpr(element.Array, isLValue: false),
                Index = RewriteExpr(element.Index, isLValue: false),
                Second = element.Second is { } second ? RewriteExpr(second, isLValue: false) : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : [.. element.ExtraIndices.Select(extra => RewriteExpr(extra, isLValue: false))]
            },
            SemanticExpression.NewArray array => array with
            {
                Length = RewriteExpr(array.Length, isLValue: false),
                ExtraLengths = array.ExtraLengths.IsDefaultOrEmpty
                    ? array.ExtraLengths
                    : [.. array.ExtraLengths.Select(l => RewriteExpr(l, isLValue: false))],
                Elements = array.Elements.IsDefaultOrEmpty
                    ? array.Elements
                    : [.. array.Elements.Select(item => RewriteExpr(item, isLValue: false))]
            },
            SemanticExpression.Dereference deref => deref with
            {
                Pointer = RewriteExpr(deref.Pointer, isLValue: false)
            },
            SemanticExpression.StackAlloc alloc => alloc with
            {
                Count = RewriteExpr(alloc.Count, isLValue: false)
            },
            SemanticExpression.Await awaited => awaited with
            {
                Expression = RewriteExpr(awaited.Expression, isLValue: false)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments.IsDefaultOrEmpty
                    ? intrinsic.Arguments
                    : [.. intrinsic.Arguments.Select(arg => RewriteExpr(arg, isLValue: false))],
                StructureReturn = intrinsic.StructureReturn is { } sret ? RewriteExpr(sret, isLValue: true) : null,
                FloatRegisters = intrinsic.FloatRegisters.IsDefaultOrEmpty
                    ? intrinsic.FloatRegisters
                    : [.. intrinsic.FloatRegisters.Select(f => RewriteExpr(f, isLValue: false))]
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = lambda.Body.IsDefaultOrEmpty
                    ? lambda.Body
                    : [.. lambda.Body.Select(RewriteStatement)],
                StructuredBody = lambda.StructuredBody is StructuredStatement.Block structuredBody
                    ? MapBlock(structuredBody)
                    : lambda.StructuredBody
            },
            _ => expression
        };

        return isLValue ? mapped : Distribute(mapped);
    }

    private static System.Collections.Immutable.ImmutableArray<SemanticExpression> RewriteCallArgs(
        System.Collections.Immutable.ImmutableArray<SemanticExpression> arguments,
        System.Collections.Immutable.ImmutableArray<TypeConstraint> parameterTypes)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        System.Collections.Immutable.ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var i = 0; i < arguments.Length; i++)
        {
            var byRef = !parameterTypes.IsDefault && i < parameterTypes.Length && parameterTypes[i] is TypeConstraint.ManagedByRef;
            var rewritten = RewriteExpr(arguments[i], isLValue: byRef);
            if (!ReferenceEquals(rewritten, arguments[i]))
            {
                builder ??= arguments.ToBuilder();
                builder[i] = rewritten;
            }
        }

        return builder is null ? arguments : builder.ToImmutable();
    }

    private static bool IsLValueUnary(string op) =>
        op is "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
            or "&" or "addr_of" or "ref" or "out";

    private static SemanticExpression Distribute(SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.Call { Receiver: SemanticExpression.RuntimeIntrinsic select, Arguments: [], StructureReturn: null } call
                when DifferentArms(select) is var (leftArm, rightArm):
                return select with
                {
                    Arguments = [select.Arguments[0], call with { Receiver = leftArm }, call with { Receiver = rightArm }],
                    Type = call.Type
                };
            case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.RuntimeIntrinsic select } field
                when DifferentArms(select) is var (leftArm, rightArm):
                return select with
                {
                    Arguments = [select.Arguments[0], field with { Receiver = leftArm }, field with { Receiver = rightArm }],
                    Type = field.Type
                };
            default:
                return expression;
        }
    }

    private static SemanticExpression UnwrapArmUpcast(SemanticExpression arm, TypeConstraint selectType) =>
        selectType is TypeConstraint.ManagedReference { Type: { } selectKey }
        && arm is SemanticExpression.Unary
        {
            Operator: "cast",
            Operand: { Type: TypeConstraint.ManagedReference } inner,
            Type: TypeConstraint.ManagedReference { Type: { } castKey }
        }
        && TypeKey.SameDefinition(castKey, selectKey)
            ? inner
            : arm;

    /// <summary>两臂是不同的引用类型的选择。</summary>
    private static (SemanticExpression Left, SemanticExpression Right)? DifferentArms(SemanticExpression.RuntimeIntrinsic select)
    {
        if (!SemanticSubstitution.IsSelect(select.Name) || select.Arguments.Length != 3)
        {
            return null;
        }

        var leftArm = UnwrapArmUpcast(select.Arguments[1], select.Type);
        var rightArm = UnwrapArmUpcast(select.Arguments[2], select.Type);
        return leftArm is not SemanticExpression.Constant { Value: null } and { Type: TypeConstraint.ManagedReference { Type: { } left } }
            && rightArm is not SemanticExpression.Constant { Value: null } and { Type: TypeConstraint.ManagedReference { Type: { } right } }
            && !left.Equals(right)
                ? (leftArm, rightArm)
                : null;
    }
}
