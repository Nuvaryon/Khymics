using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record BoundHelperFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 按全程序 helper 识别（<see cref="HelperWrapperBinder"/>）钉下的操作精确处理运行时调用。这里不看形状：
/// 调用点的名字仍写 <c>call.unknown</c>（让各形状趟照常认惯用形），操作挂在
/// <see cref="SemanticExpression.RuntimeIntrinsic.Operation"/> 上，凭它就能确定语义：
/// <list type="bullet">
/// <item><c>il2cpp_codegen_initialize_runtime_metadata(&amp;slot)</c> 结果被用 → 就是槽里的常量（typeof / MethodInfo / 字串）；
/// 结果没人用 → 删。</item>
/// <item>晚期：写屏障 <c>Il2CppCodeGenWriteBarrier(dest, value)</c> 本身不存值（存在调用点内联），
/// 字段写回收完之后剩下的屏障语句删；守卫没认出来而剩下的 <c>il2cpp_codegen_runtime_class_init(klass)</c>
/// 也删（C# 由运行时隐式触发静态构造）。</item>
/// </list>
/// </summary>
public static class BoundHelperFolding
{
    /// <summary>早期：元数据懒初始化与类初始化。</summary>
    public static BoundHelperFoldingResult ApplyEarly(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;
        var definitions = SemanticDefinitions.Collect(method);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var declaringType = method.Method.DeclaringType;
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup);
        var assemblyType = new TypeKey(coreLib, "System.Reflection", "Assembly");
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    // 内存屏障（il2cpp_codegen_memory_barrier）绝不能静默删除丢失并发同步语义：
                    // 无论以 Expression 还是 Assign（残留 x0 返回值）形态出现，均降层为一等 SemanticStatement.MemoryFence。
                    case SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.MemoryBarrier
                        }
                    }:
                    case SemanticStatement.Assign
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.MemoryBarrier
                        }
                    }:
                        statements.Add(new SemanticStatement.MemoryFence(MemoryFenceKind.Full, statement.Evidence));
                        folded++;
                        changed = true;
                        continue;

                    case SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.ReadMemoryBarrier
                        }
                    }:
                    case SemanticStatement.Assign
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.ReadMemoryBarrier
                        }
                    }:
                        statements.Add(new SemanticStatement.MemoryFence(MemoryFenceKind.Acquire, statement.Evidence));
                        folded++;
                        changed = true;
                        continue;

                    // 描出来的 MetadataInit / NullCheck(p) / ArrayElementTypeCheck(array, value)：
                    // 对应运行时隐式检查，无副作用结果时可安全消除。
                    case SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.MetadataInit or RuntimeOperation.NullCheck
                                or RuntimeOperation.ArrayStoreCheck or RuntimeOperation.ThreadStaticData
                        }
                    }:
                        folded++;
                        changed = true;
                        continue;

                    // NullCheck(p) 非空时原样返回 p（x0 不动）：结果就是 p。
                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local checkedTarget,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.NullCheck,
                            Arguments: [var checkedValue, ..]
                        }
                    } nullChecked:
                        statements.Add(nullChecked with
                        {
                            Target = checkedTarget.Type is TypeConstraint.Unknown ? checkedTarget with { Type = checkedValue.Type } : checkedTarget,
                            Value = checkedValue
                        });
                        folded++;
                        changed = true;
                        continue;

                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.MetadataInit } init
                    } assign when InitializedValue(init, definitions, pointerSize) is { } initialized:
                        statements.Add(assign with
                        {
                            Target = target with { Type = initialized.Type },
                            Value = initialized
                        });
                        folded++;
                        changed = true;
                        continue;

                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local elemTarget,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.ArrayElementLoad,
                            Arguments: [var arrayExpr, var indexExpr, ..]
                        } elemLoad
                    } elemAssign:
                    {
                        var elementType = ElementTypeOfArray(arrayExpr, elemLoad.Type, lookup, declaringType);
                        var elementAccess = new SemanticExpression.ArrayElement(arrayExpr, indexExpr, elementType, elemLoad.Evidence);
                        statements.Add(elemAssign with
                        {
                            Target = elemTarget.Type is TypeConstraint.Unknown ? elemTarget with { Type = elementType } : elemTarget,
                            Value = elementAccess
                        });
                        folded++;
                        changed = true;
                        continue;
                    }

                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local assemblyTarget,
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.GetExecutingAssembly
                        } execAsm
                    } asmAssign:
                    {
                        var asmType = new TypeConstraint.ManagedReference(assemblyType, execAsm.Evidence);
                        var asmCall = new SemanticExpression.Call(
                            new MethodKey(assemblyType, "GetExecutingAssembly"),
                            "GetExecutingAssembly",
                            null,
                            [],
                            CallDispatch.Direct,
                            asmType,
                            execAsm.Evidence,
                            []);
                        statements.Add(asmAssign with
                        {
                            Target = assemblyTarget.Type is TypeConstraint.Unknown ? assemblyTarget with { Type = asmType } : assemblyTarget,
                            Value = asmCall
                        });
                        folded++;
                        changed = true;
                        continue;
                    }
                }

                // 调用也可能直接作为实参或返回值。
                if (SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.RuntimeIntrinsic
                    { Operation: RuntimeOperation.GetExecutingAssembly or RuntimeOperation.ArrayElementLoad or RuntimeOperation.MetadataInit }))
                {
                    var mapped = SemanticExpressionRewrite.Statement(statement, expression =>
                    {
                        if (expression is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.MetadataInit } nested
                            && InitializedValue(nested, definitions, pointerSize) is { } value)
                        {
                            folded++;
                            return value;
                        }

                        if (expression is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.GetExecutingAssembly } execAsm)
                        {
                            folded++;
                            var asmType = new TypeConstraint.ManagedReference(assemblyType, execAsm.Evidence);
                            return new SemanticExpression.Call(
                                new MethodKey(assemblyType, "GetExecutingAssembly"),
                                "GetExecutingAssembly",
                                null,
                                [],
                                CallDispatch.Direct,
                                asmType,
                                execAsm.Evidence,
                                []);
                        }

                        if (expression is SemanticExpression.RuntimeIntrinsic
                            {
                                Operation: RuntimeOperation.ArrayElementLoad,
                                Arguments: [var arrayExpr, var indexExpr, ..]
                            } elemLoad)
                        {
                            folded++;
                            return new SemanticExpression.ArrayElement(
                                arrayExpr,
                                indexExpr,
                                ElementTypeOfArray(arrayExpr, elemLoad.Type, lookup, declaringType),
                                elemLoad.Evidence);
                        }

                        return expression;
                    });
                    changed |= !ReferenceEquals(mapped, statement);
                    statements.Add(mapped);
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? new BoundHelperFoldingResult(method, 0)
            : new BoundHelperFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    /// <summary>晚期：字段写回收完后剩下的写屏障语句。</summary>
    public static BoundHelperFoldingResult ApplyLate(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var blocksById = method.Blocks.ToDictionary(block => block.Id);
        foreach (var block in method.Blocks)
        {
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var drop = statement switch
                {
                    SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Operation: var operation } }
                        => IsVoidHelper(operation),
                    SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: SemanticExpression.RuntimeIntrinsic { Operation: var operation } }
                        => IsVoidHelper(operation) && !HasReachableReadAfter(blocksById, block, index, id),
                    _ => false
                };
                if (!drop)
                {
                    kept.Add(statement);
                }
            }

            if (kept.Count != block.Statements.Length)
            {
                folded += block.Statements.Length - kept.Count;
                rewritten[block.Id] = new SemanticBlock(block.Id, kept.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? new BoundHelperFoldingResult(method, 0)
            : new BoundHelperFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    /// <summary>
    /// 判定在 <paramref name="startBlock"/> 的第 <paramref name="assignIndex"/> 条语句对局部 <paramref name="localId"/> 赋值之后，
    /// 是否存在任意不经重定义的控制流路径（含异常边）真正读取该次赋值。
    /// 落地点入口 <c>__cxa_begin_catch(x0)</c> 读取的是 personality 交来的异常对象，不计为对前序 <c>x0</c> 局部的读。
    /// </summary>
    private static bool HasReachableReadAfter(
        IReadOnlyDictionary<int, SemanticBlock> blocksById,
        SemanticBlock startBlock,
        int assignIndex,
        int localId)
    {
        if (ScanBlock(startBlock, assignIndex + 1, localId, out var killedInStart))
        {
            return true;
        }

        if (killedInStart)
        {
            return false;
        }

        var visited = new HashSet<int>();
        var work = new Stack<int>();
        foreach (var succ in SemanticReachability.Successors(startBlock))
        {
            work.Push(succ);
        }

        while (work.TryPop(out var blockId))
        {
            if (!visited.Add(blockId) || !blocksById.TryGetValue(blockId, out var block))
            {
                continue;
            }

            if (ScanBlock(block, 0, localId, out var killed))
            {
                return true;
            }

            if (killed)
            {
                continue;
            }

            foreach (var succ in SemanticReachability.Successors(block))
            {
                work.Push(succ);
            }
        }

        return false;

        static bool ScanBlock(SemanticBlock block, int fromIndex, int targetId, out bool killed)
        {
            killed = false;
            for (var i = fromIndex; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                var all = SemanticExpressionWalk.All(stmt).ToList();
                var personalityOperands = all
                    .Where(Structuring.StructuredCxxPersonality.IsBeginCatch)
                    .SelectMany(call => call switch
                    {
                        SemanticExpression.Call { Arguments: var arguments } => arguments,
                        SemanticExpression.RuntimeIntrinsic { Arguments: var arguments } => arguments,
                        _ => []
                    })
                    .ToHashSet(ReferenceEqualityComparer.Instance);
                foreach (var local in all.OfType<SemanticExpression.Local>())
                {
                    if (local.Id != targetId
                        || personalityOperands.Contains(local)
                        || (stmt is SemanticStatement.Assign assign && ReferenceEquals(assign.Target, local)))
                    {
                        continue;
                    }

                    return true;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } } && written == targetId)
                {
                    killed = true;
                    return false;
                }
            }

            return false;
        }
    }

    private static readonly TypeKey InterlockedType = new("mscorlib.dll", "System.Threading", "Interlocked");
    private static readonly TypeKey AssemblyType = new("mscorlib.dll", "System.Reflection", "Assembly");

    /// <summary>
    /// 已绑定的原子读写 helper（<see cref="RuntimeOperation.CompareExchange"/> / <see cref="RuntimeOperation.Exchange"/>）：
    /// 按通用地址求值（<see cref="AddressEvaluator"/> + <see cref="AccessPathResolver"/>）把第 0 实参解回托管左值（实例字段 / 静态字段 / 数组元素），
    /// 写回 <c>Interlocked.CompareExchange(ref loc, value, comparand)</c> 或 <c>Interlocked.Exchange(ref loc, value)</c>。
    /// </summary>
    public static BoundHelperFoldingResult FoldAtomics(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null
            || !method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All)
                .Any(node => node is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.CompareExchange or RuntimeOperation.Exchange }))
        {
            return new BoundHelperFoldingResult(method, 0);
        }

        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup);
        var facts = new AccessPathFacts(method);
        var evaluator = new AddressEvaluator(facts);
        var resolver = new AccessPathResolver(lookup, method.Method.DeclaringType) { Definition = facts.SingleDefinition };
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                evaluator.Use = (block.Id, index);
                evaluator.Statement = block.Statements[index];
                var next = SemanticExpressionRewrite.Statement(
                    block.Statements[index],
                    expression => TryFoldAtomic(expression, evaluator, resolver, coreLib) is { } call
                        ? Count(call)
                        : expression);
                changed |= !ReferenceEquals(next, block.Statements[index]);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return folded == 0
            ? new BoundHelperFoldingResult(method, 0)
            : new BoundHelperFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);

        SemanticExpression Count(SemanticExpression result)
        {
            folded++;
            return result;
        }
    }

    private static SemanticExpression? TryFoldAtomic(
        SemanticExpression expression,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        string coreLib)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Operation: (RuntimeOperation.CompareExchange or RuntimeOperation.Exchange) and var op,
                Arguments: var arguments
            } intrinsic)
        {
            return null;
        }

        var expectedArity = op == RuntimeOperation.CompareExchange ? 3 : 2;
        if (arguments.Length < expectedArity)
        {
            return null;
        }

        var location = ResolveAtomicLocation(arguments[0], evaluator, resolver, intrinsic.Evidence);
        if (location is null)
        {
            return null;
        }

        var targetType = location.Type;
        if (intrinsic.MarksReference && targetType is not TypeConstraint.ManagedReference)
            return null;
        if (intrinsic.AccessWidth != 0 && Analyst.ProposalVerifier.WidthOf(targetType) != intrinsic.AccessWidth)
            return null;
        var byRefType = targetType switch
        {
            TypeConstraint.ManagedReference { Type: var r } => new TypeConstraint.ManagedByRef(r, intrinsic.Evidence),
            TypeConstraint.ManagedValue { Type: var v } => new TypeConstraint.ManagedByRef(v, intrinsic.Evidence),
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => new TypeConstraint.ManagedByRef(new TypeKey(coreLib, "System", "UInt32"), intrinsic.Evidence),
            TypeConstraint.Integer { Width: 32 } => new TypeConstraint.ManagedByRef(new TypeKey(coreLib, "System", "Int32"), intrinsic.Evidence),
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => new TypeConstraint.ManagedByRef(new TypeKey(coreLib, "System", "UInt64"), intrinsic.Evidence),
            TypeConstraint.Integer { Width: 64 } => new TypeConstraint.ManagedByRef(new TypeKey(coreLib, "System", "Int64"), intrinsic.Evidence),
            TypeConstraint.Float { Width: 32 } => new TypeConstraint.ManagedByRef(new TypeKey(coreLib, "System", "Single"), intrinsic.Evidence),
            TypeConstraint.Float { Width: 64 } => new TypeConstraint.ManagedByRef(new TypeKey(coreLib, "System", "Double"), intrinsic.Evidence),
            _ => new TypeConstraint.ManagedByRef(new TypeKey(coreLib, "System", "Object"), intrinsic.Evidence)
        };

        var value = CoerceNullConstant(arguments[1], targetType);
        var methodName = op == RuntimeOperation.CompareExchange ? "CompareExchange" : "Exchange";
        ImmutableArray<SemanticExpression> callArgs = op == RuntimeOperation.CompareExchange
            ? [location, value, CoerceNullConstant(arguments[2], targetType)]
            : [location, value];
        ImmutableArray<TypeConstraint> paramTypes = op == RuntimeOperation.CompareExchange
            ? [byRefType, targetType, targetType]
            : [byRefType, targetType];

        var interlockedType = new TypeKey(coreLib, "System.Threading", "Interlocked");
        return new SemanticExpression.Call(
            new MethodKey(interlockedType, methodName),
            methodName,
            null,
            callArgs,
            CallDispatch.Direct,
            targetType,
            intrinsic.Evidence,
            paramTypes);
    }

    private static SemanticExpression? ResolveAtomicLocation(
        SemanticExpression address,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        Evidence.EvidenceSet evidence)
    {
        if (address is SemanticExpression.Field or SemanticExpression.ArrayElement)
        {
            return address;
        }

        if (evaluator.Evaluate(address, out _) is not { } linear)
        {
            return null;
        }

        return resolver.Resolve(linear, new TypeConstraint.Unknown(evidence), evidence, out _) is
            (SemanticExpression.Field or SemanticExpression.ArrayElement) and var resolved
                ? resolved
                : null;
    }

    private static SemanticExpression CoerceNullConstant(SemanticExpression argument, TypeConstraint targetType) =>
        targetType is TypeConstraint.ManagedReference
        && SemanticConstants.TryInt64(argument, out var bits)
        && bits == 0
            ? new SemanticExpression.Constant(null, targetType, argument.Evidence)
            : argument;

    private static TypeConstraint ElementTypeOfArray(
        SemanticExpression arrayExpr,
        TypeConstraint fallback,
        IInstanceFieldLookup? lookup,
        TypeKey declaringType)
    {
        if (ManagedArrayType.TryElement(
                arrayExpr.Type,
                lookup is null ? null : key => lookup.IsValueType(key, declaringType),
                out var element))
        {
            return element;
        }

        return fallback;
    }

    private static bool IsVoidHelper(RuntimeOperation? operation) =>
        operation is RuntimeOperation.WriteBarrier or RuntimeOperation.MetadataInit or RuntimeOperation.ClassInit
            or RuntimeOperation.TypeInit or RuntimeOperation.ThreadStaticData;

    internal static SemanticExpression? InitializedValue(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int pointerSize)
    {
        if (call is not
            {
                Operation: RuntimeOperation.MetadataInit,
                Arguments: [var slot],
                Access: null,
                MarksReference: false,
                AccessWidth: 0,
                IsSlotAddress: false,
                CallsResolvedMethod: false,
                StructureReturn: null,
                FloatRegisters.IsDefaultOrEmpty: true,
                UsageMethod: null,
                UsageField: null,
                UsageType: null
            })
        {
            return null;
        }

        Dictionary<int, SemanticExpression?>? resolved = null;
        return Project(slot, 0);

        SemanticExpression? Project(SemanticExpression source, int depth)
        {
            if (depth >= 32)
            {
                return null;
            }

            if (source is SemanticExpression.Constant { Value: string })
            {
                return source;
            }

            if (source is SemanticExpression.Local local)
            {
                resolved ??= [];
                if (resolved.TryGetValue(local.Id, out var known))
                {
                    return known;
                }

                if (!definitions.TryGetValue(local.Id, out var definition))
                {
                    return null;
                }

                resolved[local.Id] = null;
                var result = Project(definition, depth + 1);
                return resolved[local.Id] = ReferenceEquals(result, definition) ? local : result;
            }

            if (source is not SemanticExpression.RuntimeIntrinsic
                {
                    Operation: null,
                    Access: null,
                    MarksReference: false,
                    StructureReturn: null,
                    CallsResolvedMethod: false,
                    IsTailCall: false,
                    DirectCallSite: null,
                    FloatRegisters.IsDefaultOrEmpty: true
                } node)
            {
                return null;
            }

            if (node.AccessWidth != 0
                && (node.AccessWidth != pointerSize
                    || node.Kind is SemanticIntrinsicKind.SsaSelect or SemanticIntrinsicKind.CSelect))
            {
                return null;
            }

            if (node is
                {
                    Kind: SemanticIntrinsicKind.SsaSelect or SemanticIntrinsicKind.CSelect,
                    IsSlotAddress: false,
                    Arguments: [var condition, var first, var second]
                })
            {
                if (Project(first, depth + 1) is not { } left || Project(second, depth + 1) is not { } right)
                {
                    return null;
                }

                if (ReferenceEquals(first, left) && ReferenceEquals(second, right))
                {
                    return node;
                }

                if (!SemanticSubstitution.CannotThrow(condition) || SemanticSubstitution.HasSideEffects(condition))
                {
                    return null;
                }

                return node with { Arguments = [condition, left, right], Evidence = node.Evidence.Union(call.Evidence) };
            }

            if (node.Kind is not (SemanticIntrinsicKind.MetadataType or SemanticIntrinsicKind.MetadataMethod
                    or SemanticIntrinsicKind.MetadataString or SemanticIntrinsicKind.MetadataFieldRva)
                && !node.Name.StartsWith("metadata.field:", StringComparison.Ordinal)
                && !node.Name.StartsWith("metadata.runtimegenericcontext:", StringComparison.Ordinal))
            {
                return null;
            }

            if (!node.IsSlotAddress)
            {
                return node;
            }

            if (node.Arguments.Any(arg => !SemanticSubstitution.CannotThrow(arg) || SemanticSubstitution.HasSideEffects(arg)))
            {
                return null;
            }

            return node with
            {
                IsSlotAddress = false,
                Evidence = node.Evidence.Union(call.Evidence)
            };
        }
    }
}
