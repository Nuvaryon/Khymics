using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Emit.Hir;

/// <summary>
/// 统一发射前 HIR 合法化与 BCL 语义还原引擎（Phase 4B）：
/// 在 <see cref="CSharpStatementEmitter"/> / <see cref="CSharpExpressionEmitter"/> 打印任何语法树前，
/// 对结构化方法执行确定性、通用、严格保语义的 C# 合法化变换，从根源消灭常见编译错误与内联残留：
/// <list type="number">
/// <item>完整 BCL <c>List&lt;T&gt;.Clear()</c> 还原（覆盖 <c>RuntimeHelpers.IsReferenceOrContainsReferences&lt;T&gt;()</c> 双分支与特化单分支，消除全部 <c>List._items</c> CS1061）；</item>
/// <item>ARM64/LLVM 位或空引用判等还原（<c>(a | b) == 0</c> → <c>a == null &amp;&amp; b == null</c>、<c>(long)a != 0</c> → <c>a != null</c>，消除 CS0019/CS0030）；</item>
/// <item>构造器后紧邻的冗余/补位值类型字段写折回（消除 CS1612、CS8341 与 <c>readonly struct</c> 错码）；</item>
/// <item>FGS 泛型值类型动态栈槽 <c>InitBlockUnaligned</c>/<c>CopyBlockUnaligned</c> 链折叠、泛型实参类型细化与死栈槽清理（消除 CS0029/CS0030/CS0120 与死 <c>store.unknown</c>）；</item>
/// <item>枚举对象初始化器与直接指针强转合法化。</item>
/// </list>
/// </summary>
public static class HirLegalizer
{
    private const long AllocaAlignmentMask = 0x1FFFFFFF0L; // 8589934576L = ((long)(uint)x + 15) & 0x1FFFFFFF0

    public static StructuredMethod Legalize(
        StructuredMethod method,
        IEnumMemberNamer? enumMembers = null,
        IParameterNameLookup? parameterNames = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var localTypes = new Dictionary<int, TypeConstraint>(DeclaredMemberCollector.LocalTypes(method.Body, method.Locals));
        var body = method.Body;

        // 1. 完整 BCL List<T>.Clear() 还原（双分支 IsReferenceOrContainsReferences 与顺序特化单分支）
        body = FoldListClearBlock(body);

        // 2. FGS 泛型值类型 InitBlockUnaligned / CopyBlockUnaligned 链折叠 + 局部类型细化 + 死动态栈槽清理
        var refinedTypes = new Dictionary<int, TypeConstraint>();
        body = FoldFgsCopyChains(body, localTypes, refinedTypes);
        if (refinedTypes.Count > 0)
        {
            foreach (var (id, refined) in refinedTypes)
            {
                localTypes[id] = refined;
            }

            body = ApplyRefinedLocalTypes(body, refinedTypes);
        }

        // 3. 构造器后紧邻的值类型字段/自动属性冗余写与占位实参回填（防止 CS1612 / CS8341 并恢复真实构造参数）
        body = FoldPostCtorStructWrites(body, parameterNames);

        // 4. 表达式级合法化：ARM64 位或空引用判等、(long)ref != 0、new Enum { value__ = k } 等
        body = RewriteAllExpressions(body, expr => LegalizeExpression(expr, localTypes, enumMembers));

        // 5. 若局部类型被 FGS 细化，同步更新 method.Locals（权威局部符号表）
        var locals = method.Locals;
        if (refinedTypes.Count > 0 && locals is not null)
        {
            var cloned = new SemanticLocalTable();
            cloned.CopyFrom(locals);
            foreach (var (id, refined) in refinedTypes)
            {
                if (cloned.TryGet(id, out var existing))
                {
                    cloned.Declare(existing with { DeclaredType = refined });
                }
            }

            locals = cloned;
        }

        return ReferenceEquals(body, method.Body) && ReferenceEquals(locals, method.Locals)
            ? method
            : method with { Body = body, Locals = locals };
    }

    // ═══════════════════════════════════════════════════════════════════════════
    // 1. Complete BCL List<T>.Clear() Refolding
    // ═══════════════════════════════════════════════════════════════════════════

    private static StructuredStatement.Block FoldListClearBlock(StructuredStatement.Block block)
    {
        var changed = false;
        var stmts = new List<StructuredStatement>(block.Statements.Length);
        foreach (var raw in block.Statements)
        {
            var mapped = MapChildBlocks(raw, FoldListClearBlock);
            if (!ReferenceEquals(mapped, raw))
            {
                changed = true;
            }

            // 形态 A：if (RuntimeHelpers.IsReferenceOrContainsReferences<T>()) { ... list.Clear() ... } else { list.Clear(); }
            if (mapped is StructuredStatement.If { Else: { } elseBlock } cond
                && IsRuntimeHelpersRefCheck(cond.Condition, out var negated))
            {
                var refBranch = negated ? elseBlock : cond.Then;
                var valBranch = negated ? cond.Then : elseBlock;
                if ((TryMatchRefListClearBranch(refBranch, out var listReceiver, out var listType, out var refEvidence)
                        || TryMatchSingleListClearBranch(refBranch, out listReceiver, out listType, out refEvidence))
                    && TryMatchSimpleListClearBranch(valBranch, listReceiver))
                {
                    stmts.Add(MakeListClearStatement(listType, listReceiver, refEvidence));
                    changed = true;
                    continue;
                }
            }

            stmts.Add(mapped);
        }

        // 形态 B：顺序特化形态（RuntimeHelpers.IsReferenceOrContainsReferences<ConcreteRef>() 已常量折叠为 true）：
        // [int count = list.Count / list._size;]
        // list.Clear() / list._size = 0;
        // if (count >= 1 / count > 0 / count != 0) { Array.Clear(list._items, 0, count); }
        var foldedSequential = FoldSequentialListClear(stmts, out var seqChanged);
        if (seqChanged)
        {
            changed = true;
            stmts = foldedSequential;
        }

        return changed ? block with { Statements = [.. stmts] } : block;
    }

    private static List<StructuredStatement> FoldSequentialListClear(List<StructuredStatement> input, out bool changed)
    {
        changed = false;
        if (input.Count < 2)
        {
            return input;
        }

        var output = new List<StructuredStatement>(input.Count);
        var i = 0;
        while (i < input.Count)
        {
            // 模式 B1：3 条语句：count = list.Count/_size; list.Clear()/_size=0; if (count > 0) Array.Clear(list._items, 0, count);
            if (i + 2 < input.Count
                && TryMatchListCountCapture(input[i], out var countLocal, out var capList)
                && TryMatchListClearOrSizeZero(input[i + 1], out var clrList, out var clrType, out var clrEv)
                && SameExpression(capList, clrList)
                && TryMatchArrayClearGuard(input[i + 2], clrList, countLocal))
            {
                // 确保 countLocal 在后续语句里不再被读（否则仍保留 count 捕获）
                if (!LocalUsedInRange(input, i + 3, countLocal.Id))
                {
                    output.Add(MakeListClearStatement(clrType, clrList, clrEv));
                    changed = true;
                    i += 3;
                    continue;
                }

                output.Add(input[i]);
                output.Add(MakeListClearStatement(clrType, clrList, clrEv));
                changed = true;
                i += 3;
                continue;
            }

            // 模式 B2：2 条语句：list.Clear(); if (count >= 1) Array.Clear(list._items, 0, count);
            if (i + 1 < input.Count
                && TryMatchListClearOrSizeZero(input[i], out var clrList2, out var clrType2, out var clrEv2)
                && TryMatchArrayClearGuard(input[i + 1], clrList2, expectedCountLocal: null))
            {
                output.Add(MakeListClearStatement(clrType2, clrList2, clrEv2));
                changed = true;
                i += 2;
                continue;
            }

            // 模式 B3：2 条语句：int count = list.Count; if (count >= 1) { list.Clear(); Array.Clear(list._items, 0, count); }
            if (i + 1 < input.Count
                && TryMatchListCountCapture(input[i], out var countLocal3, out var capList3)
                && input[i + 1] is StructuredStatement.If { Else: null } guard3
                && IsPositiveCountCondition(guard3.Condition, countLocal3)
                && TryMatchClearAndArrayClearPair(guard3.Then, capList3, countLocal3, out var clrType3, out var clrEv3))
            {
                if (LocalUsedInRange(input, i + 2, countLocal3.Id))
                {
                    output.Add(input[i]);
                }

                output.Add(MakeListClearStatement(clrType3, capList3, clrEv3));
                changed = true;
                i += 2;
                continue;
            }

            // 模式 B4：单条 if (list.Count >= 1) { list.Clear(); Array.Clear(list._items, 0, ...); }
            if (input[i] is StructuredStatement.If { Else: null } guard4
                && TryMatchDirectArrayClearBlock(guard4.Then, out var clrList4, out var clrType4, out var clrEv4)
                && MentionsReceiver(guard4.Condition, clrList4))
            {
                output.Add(MakeListClearStatement(clrType4, clrList4, clrEv4));
                changed = true;
                i++;
                continue;
            }

            // 模式 B5：早退形态：if ([!]RuntimeHelpers.IsReferenceOrContainsReferences<T>()) { list.Clear(); return; } list.Clear();
            if (i + 1 < input.Count
                && input[i] is StructuredStatement.If { Else: null } earlyGuard
                && IsRuntimeHelpersRefCheck(earlyGuard.Condition, out _)
                && TryMatchListClearAndReturn(earlyGuard.Then, out var earlyList, out var earlyType, out var earlyEv)
                && TryMatchListClearOrSizeZero(input[i + 1], out var tailList, out _, out _)
                && SameExpression(earlyList, tailList)
                && i + 2 == input.Count)
            {
                output.Add(MakeListClearStatement(earlyType, earlyList, earlyEv));
                changed = true;
                i += 2;
                continue;
            }

            output.Add(input[i]);
            i++;
        }

        return output;
    }

    private static bool IsRuntimeHelpersRefCheck(SemanticExpression condition, out bool negated)
    {
        negated = false;
        var current = condition;
        while (current is SemanticExpression.Unary { Operator: "!" } unary)
        {
            negated = !negated;
            current = unary.Operand;
        }

        if (current is SemanticExpression.Binary { Operator: "==" or "!=" } bin)
        {
            if (SemanticConstants.TryInt64(bin.Right, out var rv) && rv == 0)
            {
                negated = bin.Operator == "==" ? !negated : negated;
                current = bin.Left;
            }
            else if (SemanticConstants.TryInt64(bin.Left, out var lv) && lv == 0)
            {
                negated = bin.Operator == "==" ? !negated : negated;
                current = bin.Right;
            }
        }

        return current is SemanticExpression.Call
        {
            DisplayName: "IsReferenceOrContainsReferences"
                or "System.Runtime.CompilerServices.RuntimeHelpers.IsReferenceOrContainsReferences"
        } call
            || (current is SemanticExpression.Call { Method.Name: "IsReferenceOrContainsReferences" });
    }

    private static bool TryMatchRefListClearBranch(
        StructuredStatement.Block branch,
        out SemanticExpression receiver,
        out TypeKey listType,
        out EvidenceSet evidence)
    {
        receiver = null!;
        listType = default;
        evidence = EvidenceSet.Empty;

        // 跳过可能残留的 _version 写
        var core = branch.Statements.Where(s => !IsListVersionWrite(s)).ToList();
        if (core.Count == 3
            && TryMatchListCountCapture(core[0], out var countLocal, out var capList)
            && TryMatchListClearOrSizeZero(core[1], out var clrList, out var clrType, out var clrEv)
            && SameExpression(capList, clrList)
            && TryMatchArrayClearGuard(core[2], clrList, countLocal))
        {
            receiver = clrList;
            listType = clrType;
            evidence = clrEv;
            return true;
        }

        if (core.Count == 2
            && TryMatchListClearOrSizeZero(core[0], out var clrList2, out var clrType2, out var clrEv2)
            && TryMatchArrayClearGuard(core[1], clrList2, expectedCountLocal: null))
        {
            receiver = clrList2;
            listType = clrType2;
            evidence = clrEv2;
            return true;
        }

        if (core.Count == 2
            && TryMatchListCountCapture(core[0], out var countLocal3, out var capList3)
            && core[1] is StructuredStatement.If { Else: null } guard3
            && IsPositiveCountCondition(guard3.Condition, countLocal3)
            && TryMatchClearAndArrayClearPair(guard3.Then, capList3, countLocal3, out var clrType3, out var clrEv3))
        {
            receiver = capList3;
            listType = clrType3;
            evidence = clrEv3;
            return true;
        }

        return false;
    }

    private static bool TryMatchListClearAndReturn(
        StructuredStatement.Block block,
        out SemanticExpression receiver,
        out TypeKey listType,
        out EvidenceSet evidence)
    {
        receiver = null!;
        listType = default;
        evidence = EvidenceSet.Empty;
        var core = block.Statements.Where(s => !IsListVersionWrite(s)).ToList();
        return core.Count == 2
            && TryMatchListClearOrSizeZero(core[0], out receiver, out listType, out evidence)
            && core[1] is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } };
    }

    private static bool TryMatchSingleListClearBranch(
        StructuredStatement.Block branch,
        out SemanticExpression receiver,
        out TypeKey listType,
        out EvidenceSet evidence)
    {
        receiver = null!;
        listType = default;
        evidence = EvidenceSet.Empty;
        var core = branch.Statements.Where(s => !IsListVersionWrite(s)).ToList();
        return core.Count == 1
            && TryMatchListClearOrSizeZero(core[0], out receiver, out listType, out evidence);
    }

    private static bool TryMatchSimpleListClearBranch(StructuredStatement.Block branch, SemanticExpression expectedReceiver)
    {
        var core = branch.Statements.Where(s => !IsListVersionWrite(s)).ToList();
        return core.Count == 1
            && TryMatchListClearOrSizeZero(core[0], out var actualReceiver, out _, out _)
            && SameExpression(actualReceiver, expectedReceiver);
    }

    private static bool IsListVersionWrite(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Key.Name: "_version", Key.DeclaringType: var owner }
            }
        } && CollectionAddFolding.IsList(owner);

    private static bool TryMatchListCountCapture(
        StructuredStatement statement,
        out SemanticExpression.Local countLocal,
        out SemanticExpression listReceiver)
    {
        countLocal = null!;
        listReceiver = null!;
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
            })
        {
            return false;
        }

        if (value is SemanticExpression.Field { Key.Name: "_size", Key.DeclaringType: var owner, Receiver: { } fieldRecv }
            && CollectionAddFolding.IsList(owner))
        {
            countLocal = target;
            listReceiver = fieldRecv;
            return true;
        }

        if (value is SemanticExpression.Call
            {
                DisplayName: "get_Count" or "Count",
                Receiver: { } callRecv,
                Arguments.IsEmpty: true
            } call
            && ((call.Method is { DeclaringType: var mOwner } && CollectionAddFolding.IsList(mOwner))
                || (callRecv.Type is TypeConstraint.ManagedReference { Type: { } rType } && CollectionAddFolding.IsList(rType))))
        {
            countLocal = target;
            listReceiver = callRecv;
            return true;
        }

        return false;
    }

    private static bool TryMatchListClearOrSizeZero(
        StructuredStatement statement,
        out SemanticExpression receiver,
        out TypeKey listType,
        out EvidenceSet evidence)
    {
        receiver = null!;
        listType = default;
        evidence = EvidenceSet.Empty;

        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        DisplayName: "Clear",
                        Receiver: { } callRecv,
                        Arguments.IsEmpty: true
                    } call
                }
            } s1)
        {
            if (call.Method is { DeclaringType: var mOwner } && CollectionAddFolding.IsList(mOwner))
            {
                receiver = callRecv;
                listType = mOwner;
                evidence = s1.Evidence;
                return true;
            }

            if (callRecv.Type is TypeConstraint.ManagedReference { Type: { } rType } && CollectionAddFolding.IsList(rType))
            {
                receiver = callRecv;
                listType = rType;
                evidence = s1.Evidence;
                return true;
            }
        }

        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { Key.Name: "_size", Key.DeclaringType: var owner, Receiver: { } fieldRecv },
                    Value: var val
                }
            } s2
            && CollectionAddFolding.IsList(owner)
            && SemanticConstants.TryInt64(val, out var zero)
            && zero == 0)
        {
            receiver = fieldRecv;
            listType = owner;
            evidence = s2.Evidence;
            return true;
        }

        return false;
    }

    private static bool TryMatchArrayClearGuard(
        StructuredStatement statement,
        SemanticExpression listReceiver,
        SemanticExpression.Local? expectedCountLocal)
    {
        if (statement is not StructuredStatement.If { Else: null } guard)
        {
            return false;
        }

        if (expectedCountLocal is not null && !IsPositiveCountCondition(guard.Condition, expectedCountLocal))
        {
            return false;
        }

        var inner = guard.Then.Statements.Where(s => !IsListVersionWrite(s)).ToList();
        return inner.Count == 1 && IsArrayClearListItems(inner[0], listReceiver, expectedCountLocal);
    }

    private static bool TryMatchClearAndArrayClearPair(
        StructuredStatement.Block block,
        SemanticExpression listReceiver,
        SemanticExpression.Local countLocal,
        out TypeKey listType,
        out EvidenceSet evidence)
    {
        listType = default;
        evidence = EvidenceSet.Empty;
        var inner = block.Statements.Where(s => !IsListVersionWrite(s)).ToList();
        if (inner.Count == 2
            && TryMatchListClearOrSizeZero(inner[0], out var r1, out var lt1, out var ev1)
            && SameExpression(r1, listReceiver)
            && IsArrayClearListItems(inner[1], listReceiver, countLocal))
        {
            listType = lt1;
            evidence = ev1;
            return true;
        }

        if (inner.Count == 2
            && IsArrayClearListItems(inner[0], listReceiver, countLocal)
            && TryMatchListClearOrSizeZero(inner[1], out var r2, out var lt2, out var ev2)
            && SameExpression(r2, listReceiver))
        {
            listType = lt2;
            evidence = ev2;
            return true;
        }

        return false;
    }

    private static bool TryMatchDirectArrayClearBlock(
        StructuredStatement.Block block,
        out SemanticExpression listReceiver,
        out TypeKey listType,
        out EvidenceSet evidence)
    {
        listReceiver = null!;
        listType = default;
        evidence = EvidenceSet.Empty;
        var inner = block.Statements.Where(s => !IsListVersionWrite(s)).ToList();
        if (inner.Count == 2
            && TryMatchListClearOrSizeZero(inner[0], out var r1, out var lt1, out var ev1)
            && IsArrayClearListItems(inner[1], r1, expectedCountLocal: null))
        {
            listReceiver = r1;
            listType = lt1;
            evidence = ev1;
            return true;
        }

        return false;
    }

    private static bool IsArrayClearListItems(
        StructuredStatement statement,
        SemanticExpression listReceiver,
        SemanticExpression.Local? expectedCountLocal)
    {
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call { Arguments.Length: 3 } call
                }
            })
        {
            return false;
        }

        var isArrayClear = (call.Method is { Name: "Clear", DeclaringType: { Namespace: "System", Name: "Array" } })
            || call.DisplayName is "Clear" or "Array.Clear" or "System.Array.Clear";
        if (!isArrayClear)
        {
            return false;
        }

        if (call.Arguments[0] is not SemanticExpression.Field
            {
                Key.Name: "_items",
                Key.DeclaringType: var owner,
                Receiver: { } itemsRecv
            }
            || !CollectionAddFolding.IsList(owner)
            || !SameExpression(itemsRecv, listReceiver))
        {
            return false;
        }

        if (!SemanticConstants.TryInt64(call.Arguments[1], out var startIdx) || startIdx != 0)
        {
            return false;
        }

        if (expectedCountLocal is not null)
        {
            var lenExpr = UnwrapTrivialCast(call.Arguments[2]);
            return lenExpr is SemanticExpression.Local lenLocal && lenLocal.Id == expectedCountLocal.Id;
        }

        return true;
    }

    private static bool IsPositiveCountCondition(SemanticExpression condition, SemanticExpression.Local countLocal)
    {
        if (condition is not SemanticExpression.Binary bin)
        {
            return false;
        }

        var left = UnwrapTrivialCast(bin.Left);
        var right = UnwrapTrivialCast(bin.Right);
        if (left is SemanticExpression.Local l && l.Id == countLocal.Id && SemanticConstants.TryInt64(right, out var rv))
        {
            return (bin.Operator is ">=" or ">=u" && rv == 1)
                || (bin.Operator is ">" or ">u" or "!=" && rv == 0);
        }

        if (right is SemanticExpression.Local r && r.Id == countLocal.Id && SemanticConstants.TryInt64(left, out var lv))
        {
            return (bin.Operator is "<=" or "<=u" && lv == 1)
                || (bin.Operator is "<" or "<u" or "!=" && lv == 0);
        }

        return false;
    }

    private static StructuredStatement.Semantic MakeListClearStatement(
        TypeKey listType,
        SemanticExpression receiver,
        EvidenceSet evidence)
    {
        var voidType = new TypeConstraint.ManagedValue(new TypeKey(string.Empty, "System", "Void"), evidence);
        var call = new SemanticExpression.Call(
            new MethodKey(listType, "Clear"),
            "Clear",
            receiver,
            [],
            CallDispatch.Direct,
            voidType,
            evidence,
            []);
        return new StructuredStatement.Semantic(new SemanticStatement.Expression(call, evidence), evidence);
    }

    // ═══════════════════════════════════════════════════════════════════════════
    // 2. FGS Generic Value-Type Block-Init & Copy-Through-Buffer Folding
    // ═══════════════════════════════════════════════════════════════════════════

    private static StructuredStatement.Block FoldFgsCopyChains(
        StructuredStatement.Block root,
        Dictionary<int, TypeConstraint> localTypes,
        Dictionary<int, TypeConstraint> refinedTypes)
    {
        // Step 2a: 递归折叠 InitBlockUnaligned / CopyBlockUnaligned 链为标准值赋值
        var rewritten = FoldFgsCopyBlockRecursive(root, localTypes, refinedTypes, out var changed);
        // Step 2b: 若 foreach 体内第一句把循环变量直接拷给某个仅在循环内读的 FGS 临时结构体局部（如 kv = item;），
        // 且原 foreach 变量被 FGS 标为指针/整数，直接把循环体内对该临时局部的读替换为循环变量，消除 FromPointer 与多余副本。
        rewritten = EliminateForEachFgsCopyLocal(rewritten, localTypes, refinedTypes);

        // Step 2c: 清理因 CopyBlock / InitBlock（本趟或前序语义趟）折回后悬空的 FGS 动态 alloca 指针算术局部与死栈槽写
        rewritten = CleanupDeadFgsAllocaLocals(rewritten, localTypes);

        return rewritten;
    }

    private static StructuredStatement.Block EliminateForEachFgsCopyLocal(
        StructuredStatement.Block root,
        Dictionary<int, TypeConstraint> localTypes,
        Dictionary<int, TypeConstraint> refinedTypes)
    {
        // 收集所有 foreach 体中 `tmpLocal = fe.Item` 且 tmpLocal 在 foreach 外只有 `tmpLocal = default`（无读/无其他写）的局部
        var candidates = new Dictionary<int, (int ForEachItemId, SemanticExpression.Local ForEachItem)>();
        void Scan(StructuredStatement stmt)
        {
            if (stmt is StructuredStatement.ForEach { Item: { } feItem } fe
                && fe.Body.Statements.Length >= 2
                && fe.Body.Statements[0] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local copyTarget,
                        Value: SemanticExpression.Local copySource
                    }
                }
                && copySource.Id == feItem.Id
                && copyTarget.Id != feItem.Id
                && IsManagedValueLocal(copyTarget, localTypes))
            {
                candidates.TryAdd(copyTarget.Id, (feItem.Id, feItem));
            }

            foreach (var child in ChildBlocksOf(stmt))
            {
                foreach (var s in child.Statements)
                {
                    Scan(s);
                }
            }
        }

        Scan(root);
        if (candidates.Count == 0)
        {
            return root;
        }

        // 验证每个候选 copyTarget 在整个方法内除了 `= default` 和 `foreach` 内那一次赋值外不被其他地方写或读
        var eligible = new Dictionary<int, SemanticExpression.Local>();
        foreach (var (copyId, (_, feItem)) in candidates)
        {
            var valid = true;
            var insideForEachCount = 0;
            void Verify(StructuredStatement stmt, bool insideTargetForEach)
            {
                if (!valid)
                {
                    return;
                }

                if (stmt is StructuredStatement.ForEach { Item: { } item } fe && item.Id == feItem.Id)
                {
                    if (SemanticExpressionWalk.All(fe.Collection).Any(e => e is SemanticExpression.Local l && l.Id == copyId))
                    {
                        valid = false;
                        return;
                    }

                    insideForEachCount++;
                    // 在该 foreach 体内：除首句 `copyTarget = feItem` 外不允许再赋值给 copyTarget 或对其取址
                    for (var idx = 1; idx < fe.Body.Statements.Length; idx++)
                    {
                        foreach (var sem in StructuredExpressionWalk.Semantics(fe.Body.Statements[idx]))
                        {
                            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local t } && t.Id == copyId)
                            {
                                valid = false;
                                return;
                            }

                            foreach (var expr in SemanticExpressionWalk.All(sem))
                            {
                                if (expr is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLocal }
                                    && addrLocal.Id == copyId)
                                {
                                    valid = false;
                                    return;
                                }
                            }
                        }
                    }

                    return;
                }

                if (stmt is StructuredStatement.Semantic { Statement: var s })
                {
                    if (s is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local t,
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                        } && t.Id == copyId)
                    {
                        return;
                    }

                    foreach (var expr in SemanticExpressionWalk.All(s))
                    {
                        if (expr is SemanticExpression.Local l && l.Id == copyId)
                        {
                            valid = false;
                            return;
                        }
                    }

                    return;
                }

                foreach (var expr in HeaderExpressionsOnly(stmt))
                {
                    if (SemanticExpressionWalk.All(expr).Any(e => e is SemanticExpression.Local l && l.Id == copyId))
                    {
                        valid = false;
                        return;
                    }
                }

                foreach (var child in ChildBlocksOf(stmt))
                {
                    foreach (var cs in child.Statements)
                    {
                        Verify(cs, insideTargetForEach);
                    }
                }
            }

            Verify(root, false);
            if (valid && insideForEachCount == 1)
            {
                eligible[copyId] = feItem;
            }
        }

        if (eligible.Count == 0)
        {
            return root;
        }

        StructuredStatement.Block RewriteBlock(StructuredStatement.Block block)
        {
            var list = new List<StructuredStatement>(block.Statements.Length);
            foreach (var stmt in block.Statements)
            {
                // 删除外层 `copyTarget = default;`
                if (stmt is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local t,
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                        }
                    } && eligible.ContainsKey(t.Id))
                {
                    continue;
                }

                if (stmt is StructuredStatement.ForEach { Item: { } item } fe
                    && fe.Body.Statements.Length >= 2
                    && fe.Body.Statements[0] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copyTarget }
                    }
                    && eligible.TryGetValue(copyTarget.Id, out var matchedItem)
                    && matchedItem.Id == item.Id)
                {
                    // 用 foreach 的 item 局部（类型统一为 copyTarget 的托管值类型）替换体中全部 copyTarget 引用，删掉首句赋值。
                    var copyType = localTypes.TryGetValue(copyTarget.Id, out var ct) ? ct : copyTarget.Type;
                    var typedItem = item with { Type = copyType };
                    localTypes[item.Id] = copyType;
                    refinedTypes[item.Id] = copyType;
                    var tail = fe.Body with { Statements = [.. fe.Body.Statements.Skip(1)] };
                    var replacedTail = RewriteAllExpressions(tail, expr =>
                        expr is SemanticExpression.Local l && l.Id == copyTarget.Id ? typedItem with { Evidence = l.Evidence } : expr);
                    list.Add(fe with { Item = typedItem, Body = RewriteBlock(replacedTail) });
                    continue;
                }

                list.Add(MapChildBlocks(stmt, RewriteBlock));
            }

            return block with { Statements = [.. list] };
        }

        return RewriteBlock(root);
    }

    private static IEnumerable<StructuredStatement.Block> ChildBlocksOf(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Block b:
                yield return b;
                break;
            case StructuredStatement.If i:
                yield return i.Then;
                if (i.Else is not null) yield return i.Else;
                break;
            case StructuredStatement.While w:
                yield return w.Body;
                break;
            case StructuredStatement.DoWhile dw:
                yield return dw.Body;
                break;
            case StructuredStatement.For f:
                yield return f.Body;
                break;
            case StructuredStatement.ForEach fe:
                yield return fe.Body;
                break;
            case StructuredStatement.Using u:
                yield return u.Body;
                break;
            case StructuredStatement.Switch sw:
                foreach (var c in sw.Cases) yield return c.Body;
                yield return sw.Default;
                break;
            case StructuredStatement.Try t:
                yield return t.Body;
                foreach (var c in t.AllCatches()) yield return c.Body;
                if (t.EffectiveFinally is { } fin) yield return fin;
                break;
        }
    }

    private static StructuredStatement.Block FoldFgsCopyBlockRecursive(
        StructuredStatement.Block block,
        Dictionary<int, TypeConstraint> localTypes,
        Dictionary<int, TypeConstraint> refinedTypes,
        out bool changed)
    {
        var anyChanged = false;
        var stmts = new List<StructuredStatement>(block.Statements.Length);
        foreach (var raw in block.Statements)
        {
            var mapped = MapChildBlocks(raw, child =>
            {
                var sub = FoldFgsCopyBlockRecursive(child, localTypes, refinedTypes, out var subChanged);
                if (subChanged)
                {
                    anyChanged = true;
                }

                return sub;
            });
            stmts.Add(mapped);
        }

        changed = anyChanged;

        var output = new List<StructuredStatement>(stmts.Count);
        var i = 0;
        while (i < stmts.Count)
        {
            // 模式 1：CopyBlockUnaligned(tmpBuf, src, size1); CopyBlockUnaligned(dstLocal, tmpBuf, size2);
            // 其中 dstLocal 是托管值类型局部（如 KeyValuePair<TKey, TValue>），tmpBuf 是临时动态栈地址局部
            if (i + 1 < stmts.Count
                && TryMatchCopyBlock(stmts[i], out var dst1, out var src1, out var ev1)
                && TryMatchCopyBlock(stmts[i + 1], out var dst2, out var src2, out var ev2)
                && UnwrapPointerCast(dst1) is SemanticExpression.Local tmpBuf1
                && UnwrapPointerCast(src2) is SemanticExpression.Local tmpBuf2
                && tmpBuf1.Id == tmpBuf2.Id
                && UnwrapPointerCast(dst2) is SemanticExpression.Local targetLocal
                && IsManagedValueLocal(targetLocal, localTypes))
            {
                var unwrappedSrc = UnwrapPointerCast(src1);
                if (IsManagedValueSource(unwrappedSrc, localTypes))
                {
                    TryRecordRefinedType(targetLocal, unwrappedSrc, localTypes, refinedTypes);
                    output.Add(new StructuredStatement.Semantic(
                        new SemanticStatement.Assign(targetLocal, unwrappedSrc, ev2),
                        ev2));
                    changed = true;
                    i += 2;
                    continue;
                }
            }

            // 模式 2：单条 CopyBlockUnaligned(dstLocal, src, size)
            if (TryMatchCopyBlock(stmts[i], out var sDst, out var sSrc, out var sEv)
                && UnwrapPointerCast(sDst) is SemanticExpression.Local directTarget
                && IsManagedValueLocal(directTarget, localTypes))
            {
                var unwrappedSrc = UnwrapPointerCast(sSrc);
                if (IsManagedValueSource(unwrappedSrc, localTypes))
                {
                    TryRecordRefinedType(directTarget, unwrappedSrc, localTypes, refinedTypes);
                    output.Add(new StructuredStatement.Semantic(
                        new SemanticStatement.Assign(directTarget, unwrappedSrc, sEv),
                        sEv));
                    changed = true;
                    i++;
                    continue;
                }
            }

            // 模式 3：InitBlockUnaligned(dstLocal, 0, size) → dstLocal = default;
            if (TryMatchInitBlockZero(stmts[i], out var zDst, out var zEv)
                && UnwrapPointerCast(zDst) is SemanticExpression.Local zeroTarget
                && IsManagedValueLocal(zeroTarget, localTypes))
            {
                var defaultExpr = new SemanticExpression.RuntimeIntrinsic("Default", [], zeroTarget.Type, zEv);
                output.Add(new StructuredStatement.Semantic(
                    new SemanticStatement.Assign(zeroTarget, defaultExpr, zEv),
                    zEv));
                changed = true;
                i++;
                continue;
            }

            output.Add(stmts[i]);
            i++;
        }

        // 若前一条语句把虚假的指针算术赋给托管值类型局部（如 KeyValuePair kv = num6 - num4 - num5;，
        // 含 Binary("+/-") 与 RuntimeIntrinsic("ptr.add"/"ptr.subtract")），且紧跟一句把它清零（kv = default;），
        // 则去掉虚假指针算术初始化，只留 kv = default;。
        var deduped = new List<StructuredStatement>(output.Count);
        for (var k = 0; k < output.Count; k++)
        {
            if (k + 1 < output.Count
                && output[k] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local ptrTarget,
                        Value: var ptrVal
                    }
                }
                && IsPointerOffsetExpression(ptrVal)
                && IsManagedValueLocal(ptrTarget, localTypes)
                && output[k + 1] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local nextTarget,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                    }
                }
                && nextTarget.Id == ptrTarget.Id)
            {
                changed = true;
                continue;
            }

            deduped.Add(output[k]);
        }

        return changed ? block with { Statements = [.. deduped] } : block;
    }

    private static StructuredStatement.Block CleanupDeadFgsAllocaLocals(
        StructuredStatement.Block root,
        Dictionary<int, TypeConstraint> localTypes)
    {
        // 仅在方法内实际存在 FGS 动态 alloca 标志（sizeof 或 16 字节对齐掩码 0x1FFFFFFF0）时启用，防止误触普通代码。
        if (!HasFgsAllocaMarker(root))
        {
            return root;
        }

        // 识别动态 alloca 算术局部（sizeof(...)、0 - N、sp - N、((long)(uint)x + 15) & 0x1FFFFFFF0、alloca - alignedSize）
        // 仅当整个方法内该局部只被其它死 alloca 局部或死 store.unknown/store.compound 引用（无任何读/调用/返回）时，迭代删除。
        var current = root;
        for (var round = 0; round < 8; round++)
        {
            var allocaDefs = new HashSet<int>();
            var allDefCounts = new Dictionary<int, int>();
            foreach (var stmt in StructuredExpressionWalk.Semantics(current))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val })
                {
                    allDefCounts[target.Id] = allDefCounts.GetValueOrDefault(target.Id) + 1;
                    if (IsFgsAllocaArithmetic(val, allocaDefs))
                    {
                        allocaDefs.Add(target.Id);
                    }
                }
            }

            // 多遍扩展依赖集合（如 num6 = num - aligned - num4 - num5）
            var grew = true;
            while (grew)
            {
                grew = false;
                foreach (var stmt in StructuredExpressionWalk.Semantics(current))
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val }
                        && allDefCounts.GetValueOrDefault(target.Id) == 1
                        && !allocaDefs.Contains(target.Id)
                        && IsFgsAllocaArithmetic(val, allocaDefs))
                    {
                        allocaDefs.Add(target.Id);
                        grew = true;
                    }
                }
            }

            if (allocaDefs.Count == 0)
            {
                break;
            }

            // 找出被任何非死语句（非 alloca 定义、非死 store.unknown/store.compound 到 alloca 基址）读取的局部
            var liveLocals = new HashSet<int>();
            foreach (var stmt in StructuredExpressionWalk.Semantics(current))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && allocaDefs.Contains(target.Id))
                {
                    continue;
                }

                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && IsStoreSolelyOverAllocaLocals(store, allocaDefs))
                {
                    continue;
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Local l)
                    {
                        liveLocals.Add(l.Id);
                    }
                }
            }

            // Also check non-semantic structured statement conditions / foreach collections / switch selectors / for loops
            CollectStructuredHeaderLocals(current, liveLocals);

            // 闭包反向传播活跃性（活局部依赖的 alloca 局部也是活的）
            var liveGrew = true;
            while (liveGrew)
            {
                liveGrew = false;
                foreach (var stmt in StructuredExpressionWalk.Semantics(current))
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val }
                        && liveLocals.Contains(target.Id))
                    {
                        foreach (var expr in SemanticExpressionWalk.All(val))
                        {
                            if (expr is SemanticExpression.Local dep && liveLocals.Add(dep.Id))
                            {
                                liveGrew = true;
                            }
                        }
                    }
                }
            }

            var deadAllocas = new HashSet<int>(allocaDefs.Where(id => !liveLocals.Contains(id)));
            if (deadAllocas.Count == 0)
            {
                break;
            }

            var next = RemoveDeadAllocaStatements(current, deadAllocas, out var removedAny);
            if (!removedAny)
            {
                break;
            }

            current = next;
        }

        return current;
    }

    private static bool HasFgsAllocaMarker(StructuredStatement.Block root)
    {
        foreach (var stmt in StructuredExpressionWalk.Semantics(root))
        {
            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.RuntimeIntrinsic { Name: "sizeof" or "SizeOf" or "runtime.sizeof" })
                {
                    return true;
                }

                if (expr is SemanticExpression.Binary { Operator: "&" } andExpr
                    && ((SemanticConstants.TryInt64(andExpr.Right, out var rMask) && rMask == AllocaAlignmentMask)
                        || (SemanticConstants.TryInt64(andExpr.Left, out var lMask) && lMask == AllocaAlignmentMask)))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool IsZeroOrDefaultBase(SemanticExpression expr) =>
        UnwrapTrivialCast(expr) is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
        || (SemanticConstants.TryInt64(UnwrapTrivialCast(expr), out var z) && z == 0);

    private static bool IsPointerOffsetExpression(SemanticExpression expr) =>
        UnwrapTrivialCast(expr) is SemanticExpression.Binary { Operator: "-" or "+" }
            or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" };

    private static bool IsFgsAllocaArithmetic(SemanticExpression expr, HashSet<int> knownAllocaLocals)
    {
        switch (expr)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "sizeof" or "SizeOf" or "runtime.sizeof" }:
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract", Arguments.Length: 2 } ptrOp:
                if (IsZeroOrDefaultBase(ptrOp.Arguments[0])
                    && SemanticConstants.TryInt64(ptrOp.Arguments[1], out _))
                {
                    return true;
                }

                return IsAllocaAtom(ptrOp.Arguments[0], knownAllocaLocals)
                    && IsAllocaAtom(ptrOp.Arguments[1], knownAllocaLocals);
            case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "zext" or "sext" or "trunc" } u:
                return IsFgsAllocaArithmetic(u.Operand, knownAllocaLocals);
            case SemanticExpression.Binary { Operator: "&" } andExpr
                when (SemanticConstants.TryInt64(andExpr.Right, out var rMask) && (rMask == AllocaAlignmentMask || rMask == -16L))
                     || (SemanticConstants.TryInt64(andExpr.Left, out var lMask) && (lMask == AllocaAlignmentMask || lMask == -16L)):
                return true;
            case SemanticExpression.Binary { Operator: "-" or "+" } sub
                when IsZeroOrDefaultBase(sub.Left)
                     && SemanticConstants.TryInt64(sub.Right, out _):
                return true;
            case SemanticExpression.Binary { Operator: "-" or "+" } bin:
                return IsAllocaAtom(bin.Left, knownAllocaLocals) && IsAllocaAtom(bin.Right, knownAllocaLocals);
            case SemanticExpression.Local l:
                return knownAllocaLocals.Contains(l.Id);
            default:
                return false;
        }
    }

    private static bool IsAllocaAtom(SemanticExpression expr, HashSet<int> knownAllocaLocals) =>
        expr is SemanticExpression.Constant
        || (expr is SemanticExpression.Local l && knownAllocaLocals.Contains(l.Id))
        || IsFgsAllocaArithmetic(expr, knownAllocaLocals);

    private static bool IsStoreSolelyOverAllocaLocals(
        SemanticStatement.StoreIntrinsic store,
        HashSet<int> allocaDefs)
    {
        var sawAlloca = false;
        foreach (var arg in store.Arguments)
        {
            if (arg is SemanticExpression.Constant)
            {
                continue;
            }

            if (arg is SemanticExpression.Local l && allocaDefs.Contains(l.Id))
            {
                sawAlloca = true;
                continue;
            }

            if (IsFgsAllocaArithmetic(arg, allocaDefs))
            {
                sawAlloca = true;
                continue;
            }

            return false;
        }

        return sawAlloca;
    }

    /// <summary>
    /// 仅返回当前结构化控制流节点自身的头部表达式（条件、集合、选择子、for 头、catch 过滤器等），
    /// 绝不递归进入子块，也不包含 <see cref="StructuredStatement.Semantic"/> 内部表达式。
    /// </summary>
    private static IEnumerable<SemanticExpression> HeaderExpressionsOnly(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.If branch:
                yield return branch.Condition;
                break;
            case StructuredStatement.While loop:
                yield return loop.Condition;
                break;
            case StructuredStatement.DoWhile loop:
                yield return loop.Condition;
                break;
            case StructuredStatement.For loop:
                foreach (var expr in SemanticExpressionWalk.Roots(loop.Initializer))
                {
                    yield return expr;
                }

                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        foreach (var expr in SemanticExpressionWalk.Roots(extra))
                        {
                            yield return expr;
                        }
                    }
                }

                yield return loop.Condition;

                foreach (var expr in SemanticExpressionWalk.Roots(loop.Iterator))
                {
                    yield return expr;
                }

                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        foreach (var expr in SemanticExpressionWalk.Roots(extra))
                        {
                            yield return expr;
                        }
                    }
                }

                break;
            case StructuredStatement.ForEach loop:
                if (loop.Item is { } item)
                {
                    yield return item;
                }

                yield return loop.Collection;
                break;
            case StructuredStatement.Using scope:
                yield return scope.Resource;
                yield return scope.Initializer;
                break;
            case StructuredStatement.GotoCase { CaseValue: { } label }:
                yield return label;
                break;
            case StructuredStatement.Switch selection:
                yield return selection.Selector;
                foreach (var c in selection.Cases)
                {
                    foreach (var m in c.Matches)
                    {
                        yield return m;
                    }
                }

                break;
            case StructuredStatement.Try guarded:
                foreach (var c in guarded.AllCatches())
                {
                    if (c.Exception is { } ex)
                    {
                        yield return ex;
                    }

                    if (c.Filter is { } f)
                    {
                        yield return f;
                    }
                }

                break;
        }
    }

    private static void CollectStructuredHeaderLocals(StructuredStatement statement, HashSet<int> live)
    {
        foreach (var expr in HeaderExpressionsOnly(statement))
        {
            foreach (var sub in SemanticExpressionWalk.All(expr))
            {
                if (sub is SemanticExpression.Local l)
                {
                    live.Add(l.Id);
                }
            }
        }

        switch (statement)
        {
            case StructuredStatement.Block b:
                foreach (var s in b.Statements)
                {
                    CollectStructuredHeaderLocals(s, live);
                }

                break;
            case StructuredStatement.If i:
                CollectStructuredHeaderLocals(i.Then, live);
                if (i.Else is not null)
                {
                    CollectStructuredHeaderLocals(i.Else, live);
                }

                break;
            case StructuredStatement.While w:
                CollectStructuredHeaderLocals(w.Body, live);
                break;
            case StructuredStatement.DoWhile dw:
                CollectStructuredHeaderLocals(dw.Body, live);
                break;
            case StructuredStatement.For f:
                CollectStructuredHeaderLocals(f.Body, live);
                break;
            case StructuredStatement.ForEach fe:
                CollectStructuredHeaderLocals(fe.Body, live);
                break;
            case StructuredStatement.Using u:
                CollectStructuredHeaderLocals(u.Body, live);
                break;
            case StructuredStatement.Switch sw:
                foreach (var c in sw.Cases)
                {
                    CollectStructuredHeaderLocals(c.Body, live);
                }

                CollectStructuredHeaderLocals(sw.Default, live);
                break;
            case StructuredStatement.Try t:
                CollectStructuredHeaderLocals(t.Body, live);
                foreach (var c in t.AllCatches())
                {
                    CollectStructuredHeaderLocals(c.Body, live);
                }

                if (t.EffectiveFinally is { } fin)
                {
                    CollectStructuredHeaderLocals(fin, live);
                }

                break;
        }
    }

    private static StructuredStatement.Block RemoveDeadAllocaStatements(
        StructuredStatement.Block block,
        HashSet<int> deadAllocas,
        out bool removedAny)
    {
        removedAny = false;
        var kept = new List<StructuredStatement>(block.Statements.Length);
        foreach (var stmt in block.Statements)
        {
            if (stmt is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target }
                }
                && deadAllocas.Contains(target.Id))
            {
                removedAny = true;
                continue;
            }

            if (stmt is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                }
                && IsStoreSolelyOverAllocaLocals(store, deadAllocas))
            {
                removedAny = true;
                continue;
            }

            var subRemoved = false;
            var mapped = MapChildBlocks(stmt, child =>
            {
                var nextChild = RemoveDeadAllocaStatements(child, deadAllocas, out var r);
                subRemoved |= r;
                return nextChild;
            });
            removedAny |= subRemoved;
            kept.Add(mapped);
        }

        return removedAny ? block with { Statements = [.. kept] } : block;
    }

    private static bool TryMatchCopyBlock(
        StructuredStatement stmt,
        out SemanticExpression dest,
        out SemanticExpression src,
        out EvidenceSet evidence)
    {
        dest = null!;
        src = null!;
        evidence = EvidenceSet.Empty;
        if (stmt is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        Method.Name: "CopyBlockUnaligned" or "CopyBlock",
                        Arguments.Length: 3
                    } call
                }
            } s)
        {
            dest = call.Arguments[0];
            src = call.Arguments[1];
            evidence = s.Evidence;
            return true;
        }

        return false;
    }

    private static bool TryMatchInitBlockZero(
        StructuredStatement stmt,
        out SemanticExpression dest,
        out EvidenceSet evidence)
    {
        dest = null!;
        evidence = EvidenceSet.Empty;
        if (stmt is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        Method.Name: "InitBlockUnaligned" or "InitBlock",
                        Arguments.Length: 3
                    } call
                }
            } s
            && SemanticConstants.TryInt64(UnwrapTrivialCast(call.Arguments[1]), out var fill)
            && fill == 0)
        {
            dest = call.Arguments[0];
            evidence = s.Evidence;
            return true;
        }

        return false;
    }

    private static bool IsManagedValueLocal(SemanticExpression.Local local, Dictionary<int, TypeConstraint> localTypes)
    {
        var type = localTypes.TryGetValue(local.Id, out var unified) ? unified : local.Type;
        return type is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference { Type: not null };
    }

    private static bool IsManagedValueSource(SemanticExpression expr, Dictionary<int, TypeConstraint> localTypes)
    {
        // foreach 项局部（有时标注为 NativePointer / Unknown）或 enumerator.Current 调用都是有效托管值源
        return expr is SemanticExpression.Local
            or SemanticExpression.Call
            or SemanticExpression.Field
            or SemanticExpression.Parameter
            or SemanticExpression.ArrayElement;
    }

    private static void TryRecordRefinedType(
        SemanticExpression.Local target,
        SemanticExpression source,
        Dictionary<int, TypeConstraint> localTypes,
        Dictionary<int, TypeConstraint> refinedTypes)
    {
        var targetType = localTypes.TryGetValue(target.Id, out var lt) ? lt : target.Type;
        var sourceType = source is SemanticExpression.Local sl && localTypes.TryGetValue(sl.Id, out var slt)
            ? slt
            : source.Type;
        if (!TryExtractManagedTypeKey(targetType, out var targetKey)
            || !TryExtractManagedTypeKey(sourceType, out var sourceKey))
        {
            return;
        }

        if (!TypeKey.SameDefinition(targetKey, sourceKey))
        {
            return;
        }

        if (HasErasedOrMissingGenericArgs(targetKey) && !HasErasedOrMissingGenericArgs(sourceKey))
        {
            refinedTypes[target.Id] = sourceType;
        }
    }

    private static bool TryExtractManagedTypeKey(TypeConstraint type, out TypeKey key)
    {
        switch (type)
        {
            case TypeConstraint.ManagedValue { Type: var vk }:
                key = vk;
                return true;
            case TypeConstraint.ManagedReference { Type: { } rk }:
                key = rk;
                return true;
            default:
                key = default;
                return false;
        }
    }

    private static bool HasErasedOrMissingGenericArgs(TypeKey key)
    {
        var openArity = CSharpNames.OpenGenericArity(key);
        if (openArity > 0 && key.Arguments.IsDefaultOrEmpty)
        {
            return true;
        }

        return !key.Arguments.IsDefaultOrEmpty
            && key.Arguments.Any(arg =>
                arg is { Namespace: "System", Name: "Object" }
                || arg.Name is FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName);
    }

    private static StructuredStatement.Block ApplyRefinedLocalTypes(
        StructuredStatement.Block block,
        Dictionary<int, TypeConstraint> refinedTypes)
    {
        var updated = RewriteAllExpressions(block, expr => expr switch
        {
            SemanticExpression.Local l when refinedTypes.TryGetValue(l.Id, out var refined) =>
                l with { Type = refined },
            SemanticExpression.Field f when f.Receiver is SemanticExpression.Local l
                && refinedTypes.TryGetValue(l.Id, out var refined)
                && TryExtractManagedTypeKey(refined, out var refinedKey)
                && TypeKey.SameDefinition(f.Key.DeclaringType, refinedKey) =>
                f with { Key = f.Key with { DeclaringType = refinedKey } },
            _ => expr
        });

        // 同步更新 `local = default(T)` 中 Default 节点与局部类型一致，避免 DeclaredMemberCollector 混入旧的 object 占位实参
        StructuredStatement.Block FixDefaultValues(StructuredStatement.Block b)
        {
            var changed = false;
            var list = b.Statements.ToBuilder();
            for (var idx = 0; idx < list.Count; idx++)
            {
                if (list[idx] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local l,
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" } def
                        } assign
                    } sem
                    && refinedTypes.TryGetValue(l.Id, out var refined))
                {
                    list[idx] = sem with { Statement = assign with { Value = def with { Type = refined } } };
                    changed = true;
                    continue;
                }

                var mapped = MapChildBlocks(list[idx], FixDefaultValues);
                if (!ReferenceEquals(mapped, list[idx]))
                {
                    list[idx] = mapped;
                    changed = true;
                }
            }

            return changed ? b with { Statements = list.ToImmutable() } : b;
        }

        return FixDefaultValues(updated);
    }

    // ═══════════════════════════════════════════════════════════════════════════
    // 3. Post-Constructor Struct Field/Property Folding
    // ═══════════════════════════════════════════════════════════════════════════

    private static StructuredStatement.Block FoldPostCtorStructWrites(
        StructuredStatement.Block block,
        IParameterNameLookup? parameterNames)
    {
        var changed = false;
        var mapped = new List<StructuredStatement>(block.Statements.Length);
        foreach (var stmt in block.Statements)
        {
            var next = MapChildBlocks(stmt, child => FoldPostCtorStructWrites(child, parameterNames));
            if (!ReferenceEquals(next, stmt))
            {
                changed = true;
            }

            mapped.Add(next);
        }

        var output = new List<StructuredStatement>(mapped.Count);
        var i = 0;
        while (i < mapped.Count)
        {
            if (mapped[i] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local structLocal,
                        Value: SemanticExpression.NewObject newObj
                    } assignStmt
                } ctorStmt
                && newObj.Members.IsDefaultOrEmpty
                && newObj.CollectionItems.IsDefaultOrEmpty
                && newObj.Arguments.Length > 0
                && newObj.Type is TypeConstraint.ManagedValue)
            {
                var ctorKey = new MethodKey(newObj.ObjectType, ".ctor");
                ImmutableArray<string> paramNames = default;
                var hasParamNames = parameterNames is not null
                    && parameterNames.TryGetNames(ctorKey, newObj.Arguments.Length, out paramNames);
                var argsBuilder = newObj.Arguments.ToBuilder();
                var ctorModified = false;
                var consumed = 0;

                while (i + 1 + consumed < mapped.Count)
                {
                    var candidate = mapped[i + 1 + consumed];
                    if (candidate is not StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign { Target: SemanticExpression.Field targetField, Value: var writeVal }
                        })
                    {
                        break;
                    }

                    // 情况 1：嵌套子字段冗余写，例如 `r.LandingNormal.z = hitNormal.z`（r.LandingNormal 已由 ctor 实参 hitNormal 初始化）
                    if (targetField.Receiver is SemanticExpression.Field outerField
                        && outerField.Receiver is SemanticExpression.Local nestedLocal
                        && nestedLocal.Id == structLocal.Id
                        && writeVal is SemanticExpression.Field rhsField
                        && string.Equals(rhsField.Key.Name, targetField.Key.Name, StringComparison.Ordinal)
                        && rhsField.Receiver is { } rhsOwner)
                    {
                        var paramIndex = MatchCtorParameterIndex(outerField.Key.Name, newObj, hasParamNames ? paramNames : default, rhsOwner);
                        if (paramIndex >= 0 && SameExpression(argsBuilder[paramIndex], rhsOwner))
                        {
                            consumed++;
                            changed = true;
                            continue;
                        }
                    }

                    // 情况 2：直接字段/自动属性写，例如 `r.HasLandingPoint = true;`
                    if (targetField.Receiver is SemanticExpression.Local directLocal
                        && directLocal.Id == structLocal.Id
                        && !MentionsLocal(writeVal, structLocal.Id))
                    {
                        var paramIndex = MatchCtorParameterIndex(targetField.Key.Name, newObj, hasParamNames ? paramNames : default, writeVal);
                        if (paramIndex >= 0)
                        {
                            // 子情况 2a：与已传入的构造实参完全等价 → 冗余写直接移除
                            if (SameExpression(argsBuilder[paramIndex], writeVal))
                            {
                                consumed++;
                                changed = true;
                                continue;
                            }

                            // 子情况 2b：构造实参是占位零值/false/default → 直接折回构造器实参位
                            if (IsDefaultPlaceholder(argsBuilder[paramIndex]))
                            {
                                argsBuilder[paramIndex] = writeVal;
                                ctorModified = true;
                                consumed++;
                                changed = true;
                                continue;
                            }
                        }
                    }

                    break;
                }

                if (ctorModified)
                {
                    var updatedNew = newObj with { Arguments = argsBuilder.ToImmutable() };
                    output.Add(ctorStmt with { Statement = assignStmt with { Value = updatedNew } });
                }
                else
                {
                    output.Add(ctorStmt);
                }

                i += 1 + consumed;
                continue;
            }

            output.Add(mapped[i]);
            i++;
        }

        return changed ? block with { Statements = [.. output] } : block;
    }

    private static int MatchCtorParameterIndex(
        string fieldName,
        SemanticExpression.NewObject newObj,
        ImmutableArray<string> paramNames,
        SemanticExpression candidateValue)
    {
        var logicalName = NormalizeMemberName(fieldName);
        if (!paramNames.IsDefaultOrEmpty && paramNames.Length == newObj.Arguments.Length)
        {
            for (var p = 0; p < paramNames.Length; p++)
            {
                if (string.Equals(NormalizeMemberName(paramNames[p]), logicalName, StringComparison.OrdinalIgnoreCase))
                {
                    return p;
                }
            }
        }

        // 无形参名元数据时的保守回退：仅当某实参与 candidateValue 完全一致，且类型唯一匹配时命中
        var matchIndex = -1;
        for (var p = 0; p < newObj.Arguments.Length; p++)
        {
            if (SameExpression(newObj.Arguments[p], candidateValue))
            {
                if (matchIndex >= 0)
                {
                    return -1;
                }

                matchIndex = p;
            }
        }

        return matchIndex;
    }

    private static string NormalizeMemberName(string name)
    {
        var prop = CSharpNames.BackingProperty(name) ?? name;
        if (prop.StartsWith("m_", StringComparison.Ordinal))
        {
            prop = prop[2..];
        }
        else if (prop.StartsWith('_'))
        {
            prop = prop[1..];
        }

        return prop;
    }

    private static bool IsDefaultPlaceholder(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "Default" } => true,
            SemanticExpression.Constant { Value: null or false or 0 or 0L or 0u or 0UL or 0f or 0d } => true,
            _ => false
        };

    // ═══════════════════════════════════════════════════════════════════════════
    // 4. Expression-Level C# Legality (ARM64 Bitwise-OR Null Test, Enum Ctor)
    // ═══════════════════════════════════════════════════════════════════════════

    private static SemanticExpression LegalizeExpression(
        SemanticExpression expr,
        Dictionary<int, TypeConstraint> localTypes,
        IEnumMemberNamer? enumMembers)
    {
        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        // 规则 4a：ARM64/LLVM 位或空引用判等
        // `(a | b) == 0` → `a == null && b == null`
        // `(a | b) != 0` → `a != null || b != null`
        // `(long)a == 0` → `a == null`；`(long)a != 0` → `a != null`
        if (expr is SemanticExpression.Binary { Operator: "==" or "!=" } cmp)
        {
            SemanticExpression? subject = null;
            if (SemanticConstants.TryInt64(cmp.Right, out var rv) && rv == 0)
            {
                subject = cmp.Left;
            }
            else if (SemanticConstants.TryInt64(cmp.Left, out var lv) && lv == 0)
            {
                subject = cmp.Right;
            }

            if (subject is not null)
            {
                var unwrappedSubject = UnwrapTrivialCast(subject);
                if (unwrappedSubject is SemanticExpression.Binary { Operator: "|" } bitOr)
                {
                    var leftOp = UnwrapTrivialCast(bitOr.Left);
                    var rightOp = UnwrapTrivialCast(bitOr.Right);
                    if (IsManagedReferenceLike(leftOp, localTypes, enumMembers)
                        && IsManagedReferenceLike(rightOp, localTypes, enumMembers))
                    {
                        var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, cmp.Evidence);
                        var nullConst = new SemanticExpression.Constant(null, new TypeConstraint.ManagedReference(null, cmp.Evidence), cmp.Evidence);
                        var op = cmp.Operator;
                        var combine = op == "==" ? "&&" : "||";
                        var leftCheck = new SemanticExpression.Binary(op, leftOp, nullConst, boolType, cmp.Evidence);
                        var rightCheck = new SemanticExpression.Binary(op, rightOp, nullConst, boolType, cmp.Evidence);
                        return new SemanticExpression.Binary(combine, leftCheck, rightCheck, boolType, cmp.Evidence);
                    }
                }

                // `(long)refExpr == 0` / `refExpr == 0` / `genericT == 0` → `refExpr == null`
                if (IsManagedReferenceLike(unwrappedSubject, localTypes, enumMembers))
                {
                    var nullConst = new SemanticExpression.Constant(null, new TypeConstraint.ManagedReference(null, cmp.Evidence), cmp.Evidence);
                    return cmp with { Left = unwrappedSubject, Right = nullConst };
                }
            }
        }

        // 规则 4c：位级恒等化简 `truncate_32(zero_extend_64(cast_u32(inner_32)))` → `inner_32`
        // 32 位截断只读低 32 位，外层由 ARM64 隐式零扩展引入的 `(ulong)(uint)` 在截回 32 位时完全抵消。
        if (expr is SemanticExpression.Unary
            {
                Operator: "truncate" or "trunc",
                Type: TypeConstraint.Integer { Width: 32 },
                Operand: SemanticExpression.Unary
                {
                    Operator: "zero_extend" or "zext",
                    Operand: var zextOperand
                }
            })
        {
            var inner = zextOperand is SemanticExpression.Unary { Operator: "cast", Operand: var castInner }
                ? castInner
                : zextOperand;
            if (inner.Type is TypeConstraint.Integer { Width: <= 32 })
            {
                return inner;
            }
        }

        // 规则 4b：`new EnumType { value__ = k }` → `(EnumType)k`
        if (expr is SemanticExpression.NewObject newEnum
            && !newEnum.Members.IsDefaultOrEmpty
            && newEnum.Members.Length == 1
            && !newEnum.Arguments.IsDefaultOrEmpty
            && newEnum.Arguments.Length == 1
            && newEnum.Members[0].Name == "value__"
            && (newEnum.Type is TypeConstraint.Enum || enumMembers?.IsEnum(newEnum.ObjectType) == true))
        {
            return new SemanticExpression.Unary("cast", newEnum.Arguments[0], newEnum.Type, newEnum.Evidence);
        }

        return expr;
    }

    private static bool IsManagedReferenceLike(
        SemanticExpression expr,
        Dictionary<int, TypeConstraint> localTypes,
        IEnumMemberNamer? enumMembers)
    {
        var type = expr is SemanticExpression.Local l && localTypes.TryGetValue(l.Id, out var u) ? u : expr.Type;
        if (type is TypeConstraint.ManagedReference mr)
        {
            return mr.Type is not { } key || enumMembers?.IsEnum(key) != true;
        }

        // 裸泛型形参（如 `ref T` 解引用后的 `ManagedValue(T)`）在 C# 中同样绝不能做位运算或与整数 0 比较，
        // 按标准引用/泛型判空重写为 `== null` / `!= null`（完全合法且还原源码语义）。
        if (type is TypeConstraint.ManagedValue { Type: var valKey }
            && string.IsNullOrEmpty(valKey.Namespace)
            && !string.IsNullOrEmpty(valKey.Name)
            && !valKey.Name.Contains('.')
            && !valKey.Name.Contains('`')
            && !valKey.Name.Contains('[')
            && !valKey.Name.Contains('+')
            && valKey.Name != "Void"
            && enumMembers?.IsEnum(valKey) != true)
        {
            return true;
        }

        return false;
    }

    // ═══════════════════════════════════════════════════════════════════════════
    // Shared Structural Helpers
    // ═══════════════════════════════════════════════════════════════════════════

    private static SemanticExpression UnwrapTrivialCast(SemanticExpression expr)
    {
        var current = expr;
        while (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "zext" or "sext" or "trunc" or "bitcast" } u)
        {
            current = u.Operand;
        }

        return current;
    }

    private static SemanticExpression UnwrapPointerCast(SemanticExpression expr)
    {
        var current = expr;
        while (true)
        {
            if (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "zext" or "sext" or "trunc" or "bitcast" or "&" } u)
            {
                current = u.Operand;
                continue;
            }

            if (current is SemanticExpression.AddressOf addr)
            {
                current = addr.Target;
                continue;
            }

            return current;
        }
    }

    private static bool SameExpression(SemanticExpression a, SemanticExpression b)
    {
        if (ReferenceEquals(a, b))
        {
            return true;
        }

        return (a, b) switch
        {
            (SemanticExpression.Local la, SemanticExpression.Local lb) => la.Id == lb.Id,
            (SemanticExpression.Parameter pa, SemanticExpression.Parameter pb) => pa.Index == pb.Index,
            (SemanticExpression.Constant ca, SemanticExpression.Constant cb) => Equals(ca.Value, cb.Value),
            (SemanticExpression.Field fa, SemanticExpression.Field fb) =>
                fa.IsStatic == fb.IsStatic
                && string.Equals(fa.Key.Name, fb.Key.Name, StringComparison.Ordinal)
                && TypeKey.SameDefinition(fa.Key.DeclaringType, fb.Key.DeclaringType)
                && ((fa.Receiver is null && fb.Receiver is null)
                    || (fa.Receiver is not null && fb.Receiver is not null && SameExpression(fa.Receiver, fb.Receiver))),
            (SemanticExpression.Call ca, SemanticExpression.Call cb) =>
                string.Equals(ca.DisplayName, cb.DisplayName, StringComparison.Ordinal)
                && ca.Arguments.Length == cb.Arguments.Length
                && ((ca.Receiver is null && cb.Receiver is null)
                    || (ca.Receiver is not null && cb.Receiver is not null && SameExpression(ca.Receiver, cb.Receiver)))
                && ca.Arguments.Zip(cb.Arguments, SameExpression).All(x => x),
            _ => false
        };
    }

    private static bool MentionsReceiver(SemanticExpression expr, SemanticExpression receiver) =>
        SemanticExpressionWalk.All(expr).Any(node => SameExpression(node, receiver));

    private static bool MentionsLocal(SemanticExpression expr, int localId) =>
        SemanticExpressionWalk.All(expr).Any(node => node is SemanticExpression.Local l && l.Id == localId);

    private static bool LocalUsedInRange(List<StructuredStatement> statements, int startIndex, int localId)
    {
        for (var i = startIndex; i < statements.Count; i++)
        {
            if (StructuredExpressionWalk.All(statements[i]).Any(node => node is SemanticExpression.Local l && l.Id == localId))
            {
                return true;
            }
        }

        return false;
    }

    private static StructuredStatement MapChildBlocks(
        StructuredStatement statement,
        Func<StructuredStatement.Block, StructuredStatement.Block> map)
    {
        switch (statement)
        {
            case StructuredStatement.Block b:
                return map(b);
            case StructuredStatement.If i:
            {
                var thenBlock = map(i.Then);
                var elseBlock = i.Else is not null ? map(i.Else) : null;
                return ReferenceEquals(thenBlock, i.Then) && ReferenceEquals(elseBlock, i.Else)
                    ? i
                    : i with { Then = thenBlock, Else = elseBlock };
            }
            case StructuredStatement.While w:
            {
                var body = map(w.Body);
                return ReferenceEquals(body, w.Body) ? w : w with { Body = body };
            }
            case StructuredStatement.DoWhile dw:
            {
                var body = map(dw.Body);
                return ReferenceEquals(body, dw.Body) ? dw : dw with { Body = body };
            }
            case StructuredStatement.For f:
            {
                var body = map(f.Body);
                return ReferenceEquals(body, f.Body) ? f : f with { Body = body };
            }
            case StructuredStatement.ForEach fe:
            {
                var body = map(fe.Body);
                return ReferenceEquals(body, fe.Body) ? fe : fe with { Body = body };
            }
            case StructuredStatement.Using u:
            {
                var body = map(u.Body);
                return ReferenceEquals(body, u.Body) ? u : u with { Body = body };
            }
            case StructuredStatement.Switch sw:
            {
                var changed = false;
                var cases = sw.Cases.ToBuilder();
                for (var idx = 0; idx < cases.Count; idx++)
                {
                    var cBody = map(cases[idx].Body);
                    if (!ReferenceEquals(cBody, cases[idx].Body))
                    {
                        cases[idx] = cases[idx] with { Body = cBody };
                        changed = true;
                    }
                }

                var def = map(sw.Default);
                changed |= !ReferenceEquals(def, sw.Default);
                return changed ? sw with { Cases = cases.ToImmutable(), Default = def } : sw;
            }
            case StructuredStatement.Try t:
            {
                var body = map(t.Body);
                var handler = map(t.Handler);
                var changed = !ReferenceEquals(body, t.Body) || !ReferenceEquals(handler, t.Handler);
                var catches = t.Catches;
                if (!catches.IsDefaultOrEmpty)
                {
                    var builder = catches.ToBuilder();
                    for (var idx = 0; idx < builder.Count; idx++)
                    {
                        var cBody = map(builder[idx].Body);
                        if (!ReferenceEquals(cBody, builder[idx].Body))
                        {
                            builder[idx] = builder[idx] with { Body = cBody };
                            changed = true;
                        }
                    }

                    catches = builder.ToImmutable();
                }

                var fin = t.Finally is not null ? map(t.Finally) : null;
                changed |= !ReferenceEquals(fin, t.Finally);
                return changed ? t with { Body = body, Handler = handler, Catches = catches, Finally = fin } : t;
            }
            default:
                return statement;
        }
    }

    private static StructuredStatement.Block RewriteAllExpressions(
        StructuredStatement.Block block,
        Func<SemanticExpression, SemanticExpression> rewrite)
    {
        var changed = false;
        var builder = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        foreach (var stmt in block.Statements)
        {
            var next = RewriteStatementExpressions(stmt, rewrite);
            if (!ReferenceEquals(next, stmt))
            {
                changed = true;
            }

            builder.Add(next);
        }

        return changed ? block with { Statements = builder.MoveToImmutable() } : block;
    }

    private static StructuredStatement RewriteStatementExpressions(
        StructuredStatement statement,
        Func<SemanticExpression, SemanticExpression> rewrite)
    {
        SemanticExpression MapExpr(SemanticExpression e) => SemanticExpressionRewrite.Expression(e, rewrite);

        switch (statement)
        {
            case StructuredStatement.Block b:
                return RewriteAllExpressions(b, rewrite);
            case StructuredStatement.Semantic s:
            {
                var nextStmt = SemanticExpressionRewrite.Statement(s.Statement, rewrite);
                return ReferenceEquals(nextStmt, s.Statement) ? s : s with { Statement = nextStmt };
            }
            case StructuredStatement.If i:
            {
                var cond = MapExpr(i.Condition);
                var thenBlock = RewriteAllExpressions(i.Then, rewrite);
                var elseBlock = i.Else is not null ? RewriteAllExpressions(i.Else, rewrite) : null;
                return ReferenceEquals(cond, i.Condition) && ReferenceEquals(thenBlock, i.Then) && ReferenceEquals(elseBlock, i.Else)
                    ? i
                    : i with { Condition = cond, Then = thenBlock, Else = elseBlock };
            }
            case StructuredStatement.While w:
            {
                var cond = MapExpr(w.Condition);
                var body = RewriteAllExpressions(w.Body, rewrite);
                return ReferenceEquals(cond, w.Condition) && ReferenceEquals(body, w.Body)
                    ? w
                    : w with { Condition = cond, Body = body };
            }
            case StructuredStatement.DoWhile dw:
            {
                var body = RewriteAllExpressions(dw.Body, rewrite);
                var cond = MapExpr(dw.Condition);
                return ReferenceEquals(body, dw.Body) && ReferenceEquals(cond, dw.Condition)
                    ? dw
                    : dw with { Body = body, Condition = cond };
            }
            case StructuredStatement.For f:
            {
                var init = (SemanticStatement.Assign)SemanticExpressionRewrite.Statement(f.Initializer, rewrite);
                var cond = MapExpr(f.Condition);
                var iter = (SemanticStatement.Assign)SemanticExpressionRewrite.Statement(f.Iterator, rewrite);
                var body = RewriteAllExpressions(f.Body, rewrite);
                return ReferenceEquals(init, f.Initializer) && ReferenceEquals(cond, f.Condition) && ReferenceEquals(iter, f.Iterator) && ReferenceEquals(body, f.Body)
                    ? f
                    : f with { Initializer = init, Condition = cond, Iterator = iter, Body = body };
            }
            case StructuredStatement.ForEach fe:
            {
                var item = fe.Item is not null ? MapExpr(fe.Item) as SemanticExpression.Local ?? fe.Item : null;
                var coll = MapExpr(fe.Collection);
                var body = RewriteAllExpressions(fe.Body, rewrite);
                return ReferenceEquals(item, fe.Item) && ReferenceEquals(coll, fe.Collection) && ReferenceEquals(body, fe.Body)
                    ? fe
                    : fe with { Item = item, Collection = coll, Body = body };
            }
            case StructuredStatement.Using u:
            {
                var res = MapExpr(u.Resource) as SemanticExpression.Local ?? u.Resource;
                var init = MapExpr(u.Initializer);
                var body = RewriteAllExpressions(u.Body, rewrite);
                return ReferenceEquals(res, u.Resource) && ReferenceEquals(init, u.Initializer) && ReferenceEquals(body, u.Body)
                    ? u
                    : u with { Resource = res, Initializer = init, Body = body };
            }
            case StructuredStatement.Switch sw:
            {
                var selector = MapExpr(sw.Selector);
                var changed = !ReferenceEquals(selector, sw.Selector);
                var cases = sw.Cases.ToBuilder();
                for (var idx = 0; idx < cases.Count; idx++)
                {
                    var cBody = RewriteAllExpressions(cases[idx].Body, rewrite);
                    if (!ReferenceEquals(cBody, cases[idx].Body))
                    {
                        cases[idx] = cases[idx] with { Body = cBody };
                        changed = true;
                    }
                }

                var def = RewriteAllExpressions(sw.Default, rewrite);
                changed |= !ReferenceEquals(def, sw.Default);
                return changed ? sw with { Selector = selector, Cases = cases.ToImmutable(), Default = def } : sw;
            }
            case StructuredStatement.Try t:
            {
                var body = RewriteAllExpressions(t.Body, rewrite);
                var handler = RewriteAllExpressions(t.Handler, rewrite);
                var changed = !ReferenceEquals(body, t.Body) || !ReferenceEquals(handler, t.Handler);
                var catches = t.Catches;
                if (!catches.IsDefaultOrEmpty)
                {
                    var builder = catches.ToBuilder();
                    for (var idx = 0; idx < builder.Count; idx++)
                    {
                        var cBody = RewriteAllExpressions(builder[idx].Body, rewrite);
                        var filter = builder[idx].Filter is not null ? MapExpr(builder[idx].Filter!) : null;
                        if (!ReferenceEquals(cBody, builder[idx].Body) || !ReferenceEquals(filter, builder[idx].Filter))
                        {
                            builder[idx] = builder[idx] with { Body = cBody, Filter = filter };
                            changed = true;
                        }
                    }

                    catches = builder.ToImmutable();
                }

                var fin = t.Finally is not null ? RewriteAllExpressions(t.Finally, rewrite) : null;
                changed |= !ReferenceEquals(fin, t.Finally);
                return changed ? t with { Body = body, Handler = handler, Catches = catches, Finally = fin } : t;
            }
            default:
                return statement;
        }
    }
}
