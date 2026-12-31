using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 循环出口测试之前那句两条后继共有的语句放回两边。源码 <c>for (…; i &lt; arr.Length; i++) { S; … } S; …</c> 里循环体的开头和循环后的第一句是同一句 S，
/// clang（SimplifyCFG 把两个后继开头相同的指令提到分叉之前）把它提到了出口测试前面，结构化成
/// <c>while (true) { len = arr.Length; S; if (i &gt;= len) break; …; i++; }</c>——测试卡在 S 后面，<see cref="StructuredHeadReadLoopPass"/> 认不出，
/// 留成 <c>while (true)</c>（g3 ParticleManager.Awake：S 是 <c>tempTransform = Instantiate(obj_folder, thisTransform).transform</c>）。
/// 写回 <c>while (true) { len = arr.Length; if (i &gt;= len) break; S; …; i++; } S;</c>，之后的头部读值 / for 识别接手。
/// <para>
/// 判据：<c>while (true)</c> 体的开头是若干句「局部 = 纯读」，接着一句 S（单句的赋值或表达式），紧接着 <c>if (C) break;</c>（没有 else），
/// 测试之后还有不是寄存器步进的语句（只剩步进的是底部测试的循环，S 就是体）；
/// 这是本循环唯一的 break；C 只读寄存器上的值（局部、常量与它们的不抛运算；S 是纯读时还可以读字段链与数组长度），不读 S 写的局部——于是 C 先求值还是 S 先执行
/// 不可观察；S 照旧每圈执行一次，出口那一圈在循环后执行。循环里有标签 / goto、S 写的局部被 lambda 读时不动。判据不看名字。
/// </para>
/// </summary>
public sealed class StructuredHoistedExitStatementPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var captured = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(lambda => SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
            .Select(local => local.Id)
            .ToHashSet();
        var changed = false;

        StructuredStatement.Block Visit(StructuredStatement.Block block)
        {
            var statements = new List<StructuredStatement>(block.Statements.Length);
            foreach (var original in block.Statements)
            {
                var statement = StructuredRewrite.MapChildren(original, JumpScope.Root(null), (child, _) => Visit(child));
                if (Sunk(statement) is { } sunk)
                {
                    statements.Add(sunk.Loop);
                    statements.Add(sunk.Copy);
                    changed = true;
                    continue;
                }

                statements.Add(statement);
            }

            return block with { Statements = [.. statements] };
        }

        (StructuredStatement Loop, StructuredStatement Copy)? Sunk(StructuredStatement statement)
        {
            if (statement is not StructuredStatement.While { Condition: SemanticExpression.Constant { Value: true } } loop
                || Breaks(loop.Body) != 1
                || HasJump(loop.Body))
            {
                return null;
            }

            var items = loop.Body.Statements;
            var at = 0;
            while (at < items.Length && IsPureDefinition(items[at]))
            {
                at++;
            }

            // S 自己也是一句纯读时被上面的前缀吃掉了：前缀之后直接是出口测试时，前缀里条件不读、前缀后面几句也不读的那句纯读就是 S
            // （g3 MenuTaskCenter.Awake：`length = chests_types.Length; chests_type = chests_types[num]; if (num2 >= chests_type.Length) break;`，
            // length 留给外层循环的条件用）。纯读之间换先后读到的值不变——只要越过的那几句也不写 S 读的局部：前缀里的步进
            // （`v8 = v[i].y; i = i + 1;`）被越过之后 S 读到的是下一格（g3 MeshUtility.ToOBJString 的 y 读成了下一个顶点的）。
            var sunkAt = at;
            if (at >= 1
                && at < items.Length
                && items[at] is StructuredStatement.If { Else: null, Then.Statements: [StructuredStatement.Break], Condition: var direct })
            {
                for (var candidate = at - 1; candidate >= 0; candidate--)
                {
                    if (items[candidate] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var defined } } moved }
                        && !Reads(direct, defined)
                        && SemanticExpressionWalk.All(moved).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet() is var touched
                        && !items.Skip(candidate + 1).Take(at - candidate - 1).Any(later =>
                            StructuredExpressionWalk.All(later).Any(node => node is SemanticExpression.Local { Id: var read } && read == defined)
                            || later is StructuredStatement.Semantic { Statement: var crossed } && Written(crossed).Overlaps(touched)))
                    {
                        sunkAt = candidate;
                        break;
                    }
                }
            }

            var testAt = sunkAt == at ? at + 1 : at;
            if (testAt >= items.Length
                || items[sunkAt] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign or SemanticStatement.Expression } hoisted
                || items[testAt] is not StructuredStatement.If { Else: null, Then.Statements: [StructuredStatement.Break], Condition: var test } exit
                || !(IsRegisterValue(test) || IsPureDefinition(hoisted) && IsMemoryValue(test)))
            {
                return null;
            }

            // 测试之后得还有真正的循环体（调用、写内存）：只剩寄存器上的步进时这是底部测试的循环（`体; if (出口) break; i = next;`，
            // Dreamteck Utilities.Shuffle），出口前那句就是循环体本身，不是从两个后继提上来的。给下一圈先读好的值（经地址 φ 拆到回边上的读
            // `z = v[i].z`）也不是体：没有副作用（g3 MeshUtility.ToOBJString 以前把 Append 拆成循环里外两份）。
            if (!items.Skip(testAt + 1).Any(item => !IsRegisterStep(item) && !IsPureDefinition(item)))
            {
                return null;
            }

            var written = Written(hoisted.Statement);
            if (written.Overlaps(captured)
                || SemanticExpressionWalk.All(test).Any(node => node is SemanticExpression.Local local && written.Contains(local.Id)))
            {
                return null;
            }

            var rest = items.RemoveAt(sunkAt).Insert(testAt, hoisted);
            return (loop with { Body = loop.Body with { Statements = rest } }, hoisted);
        }

        var result = Visit(body);
        return changed ? result : body;
    }

    private static bool Reads(SemanticExpression expression, int local) =>
        SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local { Id: var read } && read == local);

    /// <summary>S 写的局部：赋值目标，以及按引用交出去的局部（ref / out 实参）。</summary>
    private static HashSet<int> Written(SemanticStatement statement)
    {
        var written = new HashSet<int>();
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
        {
            written.Add(target.Id);
        }

        foreach (var local in SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
        {
            if (StructuredLocalWrites.Writes(statement, local.Id))
            {
                written.Add(local.Id);
            }
        }

        return written;
    }

    /// <summary>
    /// 寄存器上的步进：给局部赋只读局部 / 形参 / 常量的运算（TaaComponent 的 Halton 序列 <c>n = n / 3</c>：除以非 0、非 -1 的常数不会抛）。
    /// 测试之后只剩这种语句的循环是底部测试的。
    /// </summary>
    private static bool IsRegisterStep(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } }
        && IsRegisterArithmetic(value);

    private static bool IsRegisterArithmetic(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("as" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "deref" or "*")
                && IsRegisterArithmetic(unary.Operand),
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } division =>
                (division.Type is TypeConstraint.Float && division.Operator is "/" or "%" or "div" or "rem"
                    || division.Right is SemanticExpression.Constant divisor
                        && Semantics.SemanticConstants.TryInt64(divisor, out var by)
                        && by is not (0 or -1))
                && IsRegisterArithmetic(division.Left)
                && IsRegisterArithmetic(division.Right),
            SemanticExpression.Binary binary => IsRegisterArithmetic(binary.Left) && IsRegisterArithmetic(binary.Right),
            _ => false
        };

    /// <summary>
    /// 「局部 = 纯读」：常量、非 byref 局部/形参、字段、下标数组元素和它们的不抛运算，不分配；调用只认按契约纯的与只读的
    /// （<see cref="Semantics.KnownPureCalls"/>：<c>list.Count</c>、引擎取值——不写托管对象，与读字段一样）。
    /// </summary>
    private static bool IsPureDefinition(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } }
        && IsPure(value);

    private static bool IsPure(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Call call => (Semantics.KnownPureCalls.IsPure(call) || Semantics.KnownPureCalls.IsReadOnly(call))
                && (call.Receiver is null || IsPure(call.Receiver))
                && call.Arguments.All(IsPure),
            SemanticExpression.Field field => field.Receiver is null || IsPure(field.Receiver),
            SemanticExpression.ArrayElement { Second: null, ExtraIndices.IsDefaultOrEmpty: true } element => IsPure(element.Array) && IsPure(element.Index),
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("as" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "deref" or "*")
                && IsPure(unary.Operand),
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float
                && IsPure(binary.Left)
                && IsPure(binary.Right),
            SemanticExpression.Binary binary => IsPure(binary.Left) && IsPure(binary.Right),
            _ => false
        };

    /// <summary>
    /// 只在寄存器上算、不抛：非 byref 局部、常量与它们的运算（除法会抛，不算）。形参不算：S 可能给它赋值，
    /// 条件也可能本是这一块算出来的值（随机图回归里块 b 的条件取决于 b 执行了几次）。
    /// </summary>
    private static bool IsRegisterValue(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            // 局部数组的长度：数组建好就不变，读它与读寄存器一样（g2 Car.OnCollisionEnter 的 `num3 >= contacts.Length`）。
            SemanticExpression.Field { Key.Name: "Length", Receiver: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } array } when ManagedArrayType.IsArray(array.Type) => true,
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("as" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "deref" or "*")
                && IsRegisterValue(unary.Operand),
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float
                && IsRegisterValue(binary.Left)
                && IsRegisterValue(binary.Right),
            SemanticExpression.Binary binary => IsRegisterValue(binary.Left) && IsRegisterValue(binary.Right),
            _ => false
        };

    /// <summary>
    /// S 本身是一句纯读（「局部 = 读」，不写内存、不调用）时，条件还可以读内存：字段链（根是静态、局部或 this）、数组长度。
    /// 两边都不写，谁先求值都读到同样的值（g3 DifficultyManager.RefreshDifficultyValues：S 是 <c>decreaseDifficulty = DataDifficulty.data.decreaseDifficulty</c>，
    /// 条件是 <c>num &gt;= DataDifficulty.data.bombsAttack.Length</c>）。形参仍不认（见 <see cref="IsRegisterValue"/>）。
    /// </summary>
    private static bool IsMemoryValue(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Field { Receiver: { } receiver } => receiver is not SemanticExpression.Parameter && IsMemoryValue(receiver),
            SemanticExpression.Unary unary =>
                !SemanticAliasing.IsMutatingUnary(unary)
                && !SemanticAliasing.IsAddressTakenUnary(unary)
                && unary.Operator is not ("as" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "box" or "deref" or "*")
                && IsMemoryValue(unary.Operand),
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un" } binary =>
                binary.Operator is "/" or "%" or "div" or "rem"
                && binary.Type is TypeConstraint.Float
                && IsMemoryValue(binary.Left)
                && IsMemoryValue(binary.Right),
            SemanticExpression.Binary binary => IsMemoryValue(binary.Left) && IsMemoryValue(binary.Right),
            _ => false
        };

    /// <summary>体里本循环的 break（内层循环、switch 里的不算）。</summary>
    private static int Breaks(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break => 1,
            StructuredStatement.Block block => block.Statements.Sum(Breaks),
            StructuredStatement.If conditional => Breaks(conditional.Then) + (conditional.Else is { } otherwise ? Breaks(otherwise) : 0),
            StructuredStatement.Using scope => Breaks(scope.Body),
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded).Sum(Breaks),
            _ => 0
        };

    /// <summary>标签 / goto：别处可能跳进来。</summary>
    private static bool HasJump(StructuredStatement statement)
    {
        if (statement is StructuredStatement.Label or StructuredStatement.Goto)
        {
            return true;
        }

        if (statement is StructuredStatement.Block block)
        {
            return block.Statements.Any(HasJump);
        }

        var found = false;
        StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
        {
            found |= HasJump(child);
            return child;
        });
        return found;
    }
}
