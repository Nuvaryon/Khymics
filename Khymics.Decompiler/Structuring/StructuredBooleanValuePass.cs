using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 只看真假的 0 / 1 值写回 bool。clang 跨 φ 传 i1 时寄存器只保证第 0 位，测试也只看第 0 位：
/// 源码 <c>bool valid = true; … valid &amp;= layer == ground; return hasSurface &amp;&amp; valid;</c>（FurnitureObject.CanBePlaced）
/// 反编译成 <c>int num2 = 1; … num2 = (int)(num2 &amp; (int)((… == …) ? 1 : 0)); … return (num &amp; 1) != 0;</c>。
///
/// 布尔值：类型是 bool；比较、<c>!</c>、<c>&amp;&amp;</c>、<c>||</c>；两侧都是布尔值的 <c>&amp; | ^</c>；两臂都是布尔值的选择；
/// 0 / 1 常数与零值占位；认定为布尔的局部；外面套的宽度转换不改变它（截断、零扩展、符号扩展都保留第 0 位与非零性）。
/// 只看真假的位置：<c>(E &amp; 1) != 0</c> / <c>== 0</c> 与 <c>E != 0</c> / <c>== 0</c> 里的 E（E 是布尔值时它们就是 E / !E）；
/// if / while / for 的条件；<c>!</c>、<c>&amp;&amp;</c>、<c>||</c> 的操作数与选择的条件；只看真假的布尔运算的操作数；bool 形参、
/// bool 返回、bool 目标的赋值；另一个布尔局部的整颗赋值。
///
/// 整数局部每次定义都是布尔值、每次出现都在只看真假的位置上时定成 bool（最大不动点：先全收，不满足的逐个剔除，
/// 别处的出现——下标、运算、整数形参、foreach / using / catch 声明、lambda 里——都算不满足）。定成 bool 之后它被观察到的
/// 只有真假，与原来的第 0 位 / 非零测试处处相同。最后把 <c>(E &amp; 1) != 0</c> 写回 E、<c>== 0</c> 写回 !E，
/// 只看真假的位置上的 0 / 1 写成 false / true、布尔运算定成 bool。
/// </summary>
public sealed class StructuredBooleanValuePass : IStructuredResugaringPass
{
    private static readonly HashSet<string> Extensions =
        new(StringComparer.Ordinal) { "zero_extend", "sign_extend", "cast", "int_convert", "uint_convert", "truncate" };

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var returnsBool = IsBoolType(context.Semantic.ReturnType);
        var flags = Flags(body, returnsBool);
        return new Rewriter(flags, returnsBool).Block(body);
    }

    private static HashSet<int> Flags(StructuredStatement.Block body, bool returnsBool)
    {
        var counts = StructuredExpressionWalk.CountLocals(body);
        var candidates = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .Where(group => group.Key < SemanticLocalRenumbering.NestedBase
                && group.All(local => IsRegisterType(local.Type))
                && group.Any(local => !IsBoolType(local.Type)))
            .Select(group => group.Key)
            .ToHashSet();
        while (candidates.Count > 0)
        {
            var checker = new Checker(candidates, returnsBool);
            checker.Block(body);
            var rejected = candidates
                .Where(id => checker.Defined.Contains(id) is false
                    || checker.Rejected.Contains(id)
                    || checker.Accounted.GetValueOrDefault(id) != counts.GetValueOrDefault(id))
                .ToList();
            if (rejected.Count == 0)
            {
                break;
            }

            candidates.ExceptWith(rejected);
        }

        return candidates;
    }

    private static TypeConstraint Bool(SemanticExpression expression) =>
        new TypeConstraint.Integer(1, Signedness.Unsigned, expression.Evidence);

    /// <summary>
    /// 能当候选的局部类型：整数（非 char）、寄存器合并留下的 Conflict / Unknown、指针。浮点、结构体、引用不收——
    /// 候选资格只看定义与出现，IR 上的类型本来就只是寄存器的宽度。
    /// </summary>
    private static bool IsRegisterType(TypeConstraint type) =>
        type is TypeConstraint.Integer { IsCharacter: false }
            or TypeConstraint.Conflict
            or TypeConstraint.Unknown
            or TypeConstraint.NativePointer;

    private static bool IsBoolType(TypeConstraint? type) =>
        type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };

    private static bool IsComparison(string operation) =>
        operation is "==" or "!=" or "<" or "<=" or ">" or ">=" or "&&" or "||";

    private static bool IsBit(SemanticExpression expression, long bit) =>
        expression is SemanticExpression.Constant { Value: bool truth } ? (truth ? 1 : 0) == bit
            : SemanticConstants.TryInt64(expression, out var value) && value == bit;

    /// <summary>
    /// 剥掉布尔值外面的宽度转换与 bool 返回位上的 <c>abi.return_cast</c>（返回 bool 时调用方只看低位）。
    /// 里面不是布尔值的不剥：<c>(bool)obj</c> 的 cast 是拆箱，剥掉就成了拿 object 当条件。
    /// </summary>
    private static SemanticExpression StripExtensions(SemanticExpression expression, IReadOnlySet<int> flags)
    {
        while (true)
        {
            switch (expression)
            {
                case SemanticExpression.Unary unary when Extensions.Contains(unary.Operator) && IsBoolean(unary.Operand, flags):
                    expression = unary.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } when IsBoolean(inner, flags):
                    expression = inner;
                    continue;
                default:
                    return expression;
            }
        }
    }

    private static bool IsBoolParameter(SemanticExpression.Call call, int index) =>
        !call.ParameterTypes.IsDefaultOrEmpty
        && index < call.ParameterTypes.Length
        && IsBoolType(call.ParameterTypes[index]);

    /// <summary>布尔值（见类注释）；<paramref name="flags"/> 是当前认定为布尔的局部。</summary>
    private static bool IsBoolean(SemanticExpression expression, IReadOnlySet<int> flags) =>
        IsBoolType(expression.Type)
        || expression switch
        {
            SemanticExpression.Constant => IsBit(expression, 0) || IsBit(expression, 1),
            SemanticExpression.RuntimeIntrinsic { Name: "Default" } => true,
            SemanticExpression.Local local => flags.Contains(local.Id),
            SemanticExpression.Binary binary when IsComparison(binary.Operator) => true,
            SemanticExpression.Binary { Operator: "&" or "|" or "^" } binary =>
                IsBoolean(binary.Left, flags) && IsBoolean(binary.Right, flags),
            SemanticExpression.Unary { Operator: "!" } => true,
            SemanticExpression.Unary unary when Extensions.Contains(unary.Operator) => IsBoolean(unary.Operand, flags),
            SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } => IsBoolean(inner, flags),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] } =>
                IsBoolean(whenTrue, flags) && IsBoolean(whenFalse, flags),
            _ => false
        };

    /// <summary>
    /// <c>(E &amp; 1) != 0</c> / <c>== 0</c>、<c>E != 0</c> / <c>== 0</c>（两侧可以套宽度转换），E 是布尔值。
    /// <paramref name="negated"/> 为真表示 <c>== 0</c>，即 !E。
    /// </summary>
    private static bool IsTruthTest(
        SemanticExpression expression,
        IReadOnlySet<int> flags,
        out SemanticExpression tested,
        out bool negated)
    {
        tested = expression;
        negated = false;
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" } comparison)
        {
            return false;
        }

        SemanticExpression other;
        if (IsBit(StripExtensions(comparison.Right, flags), 0) && comparison.Right.Type is not TypeConstraint.Float)
        {
            other = StripExtensions(comparison.Left, flags);
        }
        else if (IsBit(StripExtensions(comparison.Left, flags), 0) && comparison.Left.Type is not TypeConstraint.Float)
        {
            other = StripExtensions(comparison.Right, flags);
        }
        else
        {
            return false;
        }

        if (other is SemanticExpression.Binary { Operator: "&" } mask
            && (IsBit(StripExtensions(mask.Right, flags), 1) && IsBoolean(mask.Left, flags)
                || IsBit(StripExtensions(mask.Left, flags), 1) && IsBoolean(mask.Right, flags)))
        {
            tested = IsBit(StripExtensions(mask.Right, flags), 1) ? mask.Left : mask.Right;
        }
        else if (IsBoolean(other, flags) && other.Type is not TypeConstraint.Float)
        {
            tested = other;
        }
        else
        {
            return false;
        }

        negated = comparison.Operator == "==";
        return true;
    }

    /// <summary>
    /// 数候选局部的出现：定义（整颗赋值的目标）与只看真假的位置上的读算「满足」，定义的值不是布尔值的记为拒绝。
    /// 别的出现不计数——与 <see cref="StructuredExpressionWalk.CountLocals"/> 的总数对不上就剔除。
    /// </summary>
    private sealed class Checker(IReadOnlySet<int> flags, bool returnsBool)
    {
        public Dictionary<int, int> Accounted { get; } = [];

        public HashSet<int> Defined { get; } = [];

        public HashSet<int> Rejected { get; } = [];

        public void Block(StructuredStatement.Block block)
        {
            foreach (var statement in block.Statements)
            {
                Statement(statement);
            }
        }

        private void Statement(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    Semantic(semantic.Statement);
                    break;
                case StructuredStatement.Block block:
                    Block(block);
                    break;
                case StructuredStatement.If conditional:
                    Truth(conditional.Condition);
                    Block(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Block(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Truth(loop.Condition);
                    Block(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Block(loop.Body);
                    Truth(loop.Condition);
                    break;
                case StructuredStatement.For loop:
                    Semantic(loop.Initializer);
                    Truth(loop.Condition);
                    Semantic(loop.Iterator);
                    Block(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    Scan(loop.Collection);
                    Block(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    Scan(scope.Initializer);
                    Block(scope.Body);
                    break;
                case StructuredStatement.Switch selection:
                    Scan(selection.Selector);
                    foreach (var item in selection.Cases)
                    {
                        Block(item.Body);
                    }

                    Block(selection.Default);
                    break;
                case StructuredStatement.Try guarded:
                    Block(guarded.Body);
                    Block(guarded.Handler);
                    break;
            }
        }

        private void Semantic(SemanticStatement statement)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local local } assign when flags.Contains(local.Id):
                    Count(local.Id);
                    Defined.Add(local.Id);
                    if (!IsBoolean(assign.Value, flags))
                    {
                        Rejected.Add(local.Id);
                    }

                    Truth(assign.Value);
                    break;
                case SemanticStatement.Assign assign:
                    foreach (var child in SemanticExpressionWalk.Children(assign.Target))
                    {
                        Scan(child);
                    }

                    if (IsBoolType(assign.Target.Type))
                    {
                        Truth(assign.Value);
                    }
                    else
                    {
                        Scan(assign.Value);
                    }

                    break;
                case SemanticStatement.Return { Value: { } value } when returnsBool:
                    Truth(value);
                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Scan(root);
                    }

                    break;
            }
        }

        private void Count(int id) => Accounted[id] = Accounted.GetValueOrDefault(id) + 1;

        /// <summary>值位置：本身不算只看真假，只往里找嵌着的只看真假的位置。</summary>
        private void Scan(SemanticExpression expression)
        {
            if (IsTruthTest(expression, flags, out var tested, out _))
            {
                Truth(tested);
                return;
            }

            switch (expression)
            {
                case SemanticExpression.Unary { Operator: "!" } not:
                    Truth(not.Operand);
                    return;
                case SemanticExpression.Binary { Operator: "&&" or "||" } logical:
                    Truth(logical.Left);
                    Truth(logical.Right);
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] }:
                    Truth(condition);
                    Scan(whenTrue);
                    Scan(whenFalse);
                    return;
                case SemanticExpression.Call call:
                    foreach (var part in new[] { call.Receiver, call.StructureReturn })
                    {
                        if (part is not null)
                        {
                            Scan(part);
                        }
                    }

                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (IsBoolParameter(call, index))
                        {
                            Truth(call.Arguments[index]);
                        }
                        else
                        {
                            Scan(call.Arguments[index]);
                        }
                    }

                    return;
                case SemanticExpression.Lambda:
                    return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Scan(child);
            }
        }

        /// <summary>只看真假的位置。</summary>
        private void Truth(SemanticExpression expression)
        {
            if (!IsBoolean(expression, flags))
            {
                Scan(expression);
                return;
            }

            switch (StripExtensions(expression, flags))
            {
                case SemanticExpression.Local local when flags.Contains(local.Id):
                    Count(local.Id);
                    return;
                case SemanticExpression.Binary { Operator: "&" or "|" or "^" or "&&" or "||" } logical
                    when IsBoolean(logical.Left, flags) && IsBoolean(logical.Right, flags):
                    Truth(logical.Left);
                    Truth(logical.Right);
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] }:
                    Truth(condition);
                    Truth(whenTrue);
                    Truth(whenFalse);
                    return;
                case var other:
                    Scan(other);
                    return;
            }
        }
    }

    /// <summary>认定的局部定成 bool；只看真假的位置上的值写成布尔写法；<c>(E &amp; 1) != 0</c> 写回 E。</summary>
    private sealed class Rewriter(IReadOnlySet<int> flags, bool returnsBool)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block) =>
            block with { Statements = [.. block.Statements.Select(Statement)] };

        private StructuredStatement Statement(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic semantic => semantic with { Statement = Semantic(semantic.Statement) },
                StructuredStatement.Block block => Block(block),
                StructuredStatement.If conditional => conditional with
                {
                    Condition = Truth(Map(conditional.Condition)),
                    Then = Block(conditional.Then),
                    Else = conditional.Else is { } otherwise ? Block(otherwise) : null
                },
                StructuredStatement.While loop => loop with { Condition = Truth(Map(loop.Condition)), Body = Block(loop.Body) },
                StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body), Condition = Truth(Map(loop.Condition)) },
                StructuredStatement.For loop => loop with
                {
                    Initializer = (SemanticStatement.Assign)Semantic(loop.Initializer),
                    Condition = Truth(Map(loop.Condition)),
                    Iterator = (SemanticStatement.Assign)Semantic(loop.Iterator),
                    Body = Block(loop.Body)
                },
                StructuredStatement.ForEach loop => loop with { Collection = Map(loop.Collection), Body = Block(loop.Body) },
                StructuredStatement.Using scope => scope with { Initializer = Map(scope.Initializer), Body = Block(scope.Body) },
                StructuredStatement.Switch selection => selection with
                {
                    Selector = Map(selection.Selector),
                    Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body) })],
                    Default = Block(selection.Default)
                },
                StructuredStatement.Try guarded => guarded with { Body = Block(guarded.Body), Handler = Block(guarded.Handler) },
                _ => statement
            };

        private SemanticStatement Semantic(SemanticStatement statement)
        {
            var mapped = SemanticExpressionMap.Map(statement, Node);
            return mapped switch
            {
                SemanticStatement.Assign assign when IsBoolType(assign.Target.Type) => assign with { Value = Truth(assign.Value) },
                SemanticStatement.Return { Value: { } value } returned when returnsBool => returned with { Value = Truth(value) },
                _ => mapped
            };
        }

        private SemanticExpression Map(SemanticExpression expression) => SemanticExpressionMap.Map(expression, Node);

        /// <summary>
        /// 只看真假的位置上的符号位：有符号整数的 <c>x &gt;&gt;u (W - 1)</c>（8/16 位带外层 <c>&amp; 1</c> 以清零提升高位，
        /// 32/64 位有无 <c>&amp; 1</c> 均可）只可能是 0 / 1，就是 <c>x &lt; 0</c>；<c>~x &gt;&gt;u (W - 1)</c> 是 <c>x &gt;= 0</c>。
        /// 操作数是无符号数时不认（那是测最高位）。
        /// </summary>
        private static SemanticExpression? SignBit(SemanticExpression expression)
        {
            var hasMask1 = false;
            var candidate = expression;
            if (candidate is SemanticExpression.Binary { Operator: "&" } mask)
            {
                if (SemanticConstants.TryInt64(mask.Right, out var rm) && rm == 1)
                {
                    candidate = mask.Left;
                    hasMask1 = true;
                }
                else if (SemanticConstants.TryInt64(mask.Left, out var lm) && lm == 1)
                {
                    candidate = mask.Right;
                    hasMask1 = true;
                }
            }

            if (candidate is not SemanticExpression.Binary { Operator: ">>u", Left: var shifted, Right: var amount } shift
                || !SemanticConstants.TryInt64(amount, out var bits))
            {
                return null;
            }

            var inverted = shifted is SemanticExpression.Unary { Operator: "~" };
            var operand = inverted ? ((SemanticExpression.Unary)shifted).Operand : shifted;
            if (operand.Type is not TypeConstraint.Integer { Width: var width, Signedness: not Signedness.Unsigned } integer
                || bits != width - 1
                || width is not (8 or 16 or 32 or 64)
                || width is 8 or 16 && !hasMask1)
            {
                return null;
            }

            return new SemanticExpression.Binary(
                inverted ? ">=" : "<",
                operand,
                new SemanticExpression.Constant(width <= 32 ? 0 : 0L, integer, expression.Evidence),
                new TypeConstraint.Integer(1, Signedness.Unsigned, expression.Evidence),
                expression.Evidence);
        }

        /// <summary>自底向上：局部换类型，<c>(E &amp; 1) != 0</c> 写回 E，逻辑运算与 bool 形参上的值写成布尔写法。</summary>
        private SemanticExpression Node(SemanticExpression expression)
        {
            if (expression is SemanticExpression.Local local && flags.Contains(local.Id))
            {
                return local with { Type = Bool(local) };
            }

            if (IsTruthTest(expression, flags, out var tested, out var negated))
            {
                var value = Truth(tested);
                return negated ? StructuredStatementFactory.Negate(value) : value;
            }

            return expression switch
            {
                SemanticExpression.Unary { Operator: "!" } not => not with { Operand = Truth(not.Operand), Type = Bool(not) },
                SemanticExpression.Binary { Operator: "&&" or "||" } logical => logical with
                {
                    Left = Truth(logical.Left),
                    Right = Truth(logical.Right),
                    Type = Bool(logical)
                },
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select =>
                    select with { Arguments = [Truth(condition), whenTrue, whenFalse] },
                SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty => call with
                {
                    Arguments = [.. call.Arguments.Select((argument, index) => IsBoolParameter(call, index) ? Truth(argument) : argument)]
                },
                _ => expression
            };
        }

        /// <summary>只看真假的位置上的布尔值写成 bool：去掉宽度转换，0 / 1 写成 false / true，布尔运算与选择定成 bool。</summary>
        private SemanticExpression Truth(SemanticExpression expression)
        {
            if (SignBit(StripExtensions(expression, flags)) is { } sign)
            {
                return sign;
            }

            // bool 返回位上的值还包着一层 ABI 返回转换。
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned] } cast
                && SignBit(StripExtensions(returned, flags)) is { } returnedSign)
            {
                return cast with { Arguments = [returnedSign] };
            }

            if (!IsBoolean(expression, flags))
            {
                return expression;
            }

            var value = StripExtensions(expression, flags);
            return value switch
            {
                SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" } =>
                    new SemanticExpression.Constant(IsBit(value, 1), Bool(value), value.Evidence),
                SemanticExpression.Binary { Operator: "&" } mask when IsBit(StripExtensions(mask.Right, flags), 1) => Truth(mask.Left),
                SemanticExpression.Binary { Operator: "&" } mask when IsBit(StripExtensions(mask.Left, flags), 1) => Truth(mask.Right),
                SemanticExpression.Binary { Operator: "&" or "|" or "^" } logical => logical with
                {
                    Left = Truth(logical.Left),
                    Right = Truth(logical.Right),
                    Type = Bool(logical)
                },
                SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select =>
                    select with { Arguments = [Truth(condition), Truth(whenTrue), Truth(whenFalse)], Type = Bool(select) },
                _ when IsBoolType(value.Type) => value,
                _ => value with { Type = Bool(value) }
            };
        }
    }
}
