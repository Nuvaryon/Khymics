using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// Itanium / libstdc++ 的 catch personality。il2cpp（2020–6000）把托管
/// <c>try/catch</c> 编成 <c>catch (Il2CppExceptionWrapper&amp;)</c>，clang 再
/// 给 catch 体里的每次 invoke 登记调用点。落地点往往只有
/// <c>__cxa_end_catch</c> 和 resume，不是源码里的嵌套 try。
///
/// 认名字与边，不绑类型名、脚本或 Unity 版本。
/// </summary>
internal static class StructuredCxxPersonality
{
    /// <summary>
    /// <c>__cxa_begin_catch</c> 的返回值是 <c>Il2CppExceptionWrapper*</c>。
    /// 2020–6000 的 wrapper 只有一个指针字段 <c>ex</c>，就在偏移 0。
    /// </summary>
    public const string CaughtWrapperName = "caught.wrapper";

    /// <summary>wrapper 剥开之后的托管异常对象。</summary>
    public const string CaughtExceptionName = "caught.exception";

    public static TypeKey SystemException { get; } =
        new("mscorlib.dll", "System", "Exception");

    public static TypeConstraint ExceptionReference(EvidenceSet evidence) =>
        new TypeConstraint.ManagedReference(SystemException, evidence);

    public static SemanticExpression CaughtWrapper(EvidenceSet evidence) =>
        new SemanticExpression.RuntimeIntrinsic(
            CaughtWrapperName,
            [],
            new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence),
            evidence);

    public static SemanticExpression CaughtException(EvidenceSet evidence) =>
        new SemanticExpression.RuntimeIntrinsic(
            CaughtExceptionName,
            [],
            ExceptionReference(evidence),
            evidence);

    public static bool IsCaughtWrapper(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: CaughtWrapperName };

    public static bool IsCaughtException(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: CaughtExceptionName };

    public static bool IsBeginCatch(SemanticExpression expression) =>
        IsCxa(expression, "begin_catch");

    public static bool IsEndCatch(SemanticExpression expression) =>
        IsCxa(expression, "end_catch");

    public static bool IsCxaThrow(SemanticExpression expression) =>
        IsCxa(expression, "throw")
        || IsCxa(expression, "rethrow")
        || IsCxa(expression, "allocate_exception");

    public static bool IsCxa(SemanticExpression expression, string leaf)
    {
        var name = NameOf(expression);
        if (name is null)
        {
            return false;
        }

        var suffix = "__cxa_" + leaf;
        return name.Equals(suffix, StringComparison.Ordinal)
            || name.Equals("call." + suffix, StringComparison.Ordinal)
            || name.EndsWith("." + suffix, StringComparison.Ordinal);
    }

    public static bool IsResume(SemanticExpression expression, bool allowUnboundUnwind = false) =>
        IsBoundUnwind(expression)
        || (allowUnboundUnwind && expression is SemanticExpression.Unknown);

    /// <summary>
    /// 全程序 helper 识别或 ELF PLT 导入认出来的展开收尾：<c>_Unwind_Resume</c>、<c>__clang_call_terminate</c>、<c>_ZSt9terminatev</c>。
    /// 名字可能是 <c>call.unknown</c>（静态链接 helper，操作挂在 <see cref="SemanticExpression.RuntimeIntrinsic.Operation"/> 上），
    /// 也可能是 PLT 导入名 <c>call._Unwind_Resume</c> / <c>_Unwind_Resume</c>。
    /// </summary>
    public static bool IsBoundUnwind(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.UnwindResume or RuntimeOperation.Terminate }
        || IsNamedUnwind(expression);

    private static bool IsUnresolvedCall(SemanticExpression expression) =>
        NameOf(expression) is "call.unknown" or "call.indirect"
        && !IsBoundUnwind(expression);

    private static bool IsNamedUnwind(SemanticExpression expression)
    {
        var name = NameOf(expression);
        if (name is null)
        {
            return false;
        }

        return name is "_Unwind_Resume" or "call._Unwind_Resume"
            or "__clang_call_terminate" or "call.__clang_call_terminate"
            or "_ZSt9terminatev" or "call._ZSt9terminatev"
            || name.EndsWith("._Unwind_Resume", StringComparison.Ordinal)
            || name.EndsWith(".__clang_call_terminate", StringComparison.Ordinal)
            || name.EndsWith("._ZSt9terminatev", StringComparison.Ordinal);
    }

    /// <summary>
    /// 落地点里真正的 personality 值：end_catch / resume / 占位 / 合成默认。
    /// 用户局部和参数不是——<c>depth = depth</c> 是 switch 第三路 default
    /// 对归纳变量的抄写，2020–6000 的二分 <c>switch (c)</c> 都会留下这一路。
    /// </summary>
    public static bool IsPersonalityValue(SemanticExpression expression, bool allowUnboundUnwind = false) =>
        IsEndCatch(expression)
        || IsCxaThrow(expression)
        || IsResume(expression, allowUnboundUnwind)
        || SemanticAbi.IsPlaceholder(expression)
        || expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized" or "load.unknown"
        };

    /// <summary>
    /// 臂里有真正的展开：<c>__cxa_*</c>、已确认的 resume、
    /// 合成 noreturn。只有局部抄写 / Default 的不算——那是用户 default 臂。
    /// </summary>
    public static bool ContainsUnwind(StructuredStatement.Block block) =>
        StructuredExpressionWalk.Semantics(block).Any(SyntheticNoreturn.IsTerminator)
        || StructuredExpressionWalk.Evaluated(block).Any(expression =>
            IsCxaThrow(expression)
            || IsEndCatch(expression)
            || IsBoundUnwind(expression));

    /// <summary>
    /// 这一句自己做了 <c>__cxa_begin_catch</c>。只看它自己执行到的表达式：实参里的 lambda 带着自己那份落地点脚手架
    /// （体里有 using / try），那是另一个函数的，不能把宿主这一句认成 personality 残渣（整条 else 臂会被当成再抛臂拆掉）。
    /// </summary>
    public static bool ContainsBeginCatch(SemanticStatement statement)
    {
        foreach (var expression in SemanticExpressionWalk.Evaluated(statement))
        {
            if (IsBeginCatch(expression))
            {
                return true;
            }
        }

        return false;
    }

    public static bool IsPersonalityResidue(SemanticStatement statement, bool allowUnboundUnwind = true)
    {
        foreach (var expression in SemanticExpressionWalk.Evaluated(statement))
        {
            if (IsBeginCatch(expression) || IsUnresolvedCall(expression))
            {
                return false;
            }
        }

        if (SyntheticNoreturn.IsTerminator(statement))
        {
            return true;
        }

        return statement switch
        {
            SemanticStatement.Assign { Value: var value } =>
                IsPersonalityValue(value, allowUnboundUnwind) || IsPersonalityCopy(value),
            SemanticStatement.Expression { Value: var value } =>
                IsPersonalityValue(value, allowUnboundUnwind),
            // 运行时抛出 helper 自己造的异常（隐式检查失败：`throw new NullReferenceException()`，没有实参）：仍是展开残渣，不是用户 throw。
            // 带着消息的（il2cpp 生成的 NotSupported 之类）和交给 `il2cpp_codegen_raise_exception(ex)` 的（源码里的 throw、
            // finally 的 RETHROW_IF_UNHANDLED，后者不标运行时抛出）是处理器真正的内容，不剥——剥了异常就被吞了。
            SemanticStatement.Throw { RuntimeRaised: true, Value: SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: true } } => true,
            SemanticStatement.Throw { Value: var value } =>
                IsPersonalityValue(value, allowUnboundUnwind) || SyntheticNoreturn.IsThrowValue(value),
            _ => false
        };
    }

    public static bool IsRethrowArm(StructuredStatement.Block block, bool allowUnboundUnwind = false) =>
        IsPersonalityOnly(block, requireResidue: true, allowUnboundUnwind);

    /// <summary>
    /// 块里除标签 / 不可见句 / 落到已吸收落地点的 goto 外，全是
    /// end_catch、resume、合成 noreturn，或再包一层 catch-goto 的
    /// personality try。空块不算——那可能是源码里的空臂。
    /// </summary>
    public static bool IsPersonalityOnly(
        StructuredStatement.Block block,
        bool requireResidue = true,
        bool allowUnboundUnwind = false)
    {
        var sawResidue = false;
        HashSet<int>? allocLocals = null;
        HashSet<int>? pendingStoredAllocs = null;
        foreach (var statement in block.Statements)
        {
            if (StructuredContinuation.IsInvisible(statement)
                || statement is StructuredStatement.Label
                || statement is StructuredStatement.Goto)
            {
                continue;
            }

            if (statement is StructuredStatement.Block nested)
            {
                if (!IsPersonalityOnly(nested, requireResidue: false, allowUnboundUnwind)
                    && !StructuredCompilerCheck.IsEmpty(nested))
                {
                    return false;
                }

                if (IsPersonalityOnly(nested, requireResidue: true, allowUnboundUnwind))
                {
                    sawResidue = true;
                }

                continue;
            }

            if (statement is StructuredStatement.Try guarded
                && IsPersonalityTry(guarded, allowUnboundUnwind))
            {
                sawResidue = true;
                continue;
            }

            if (statement is StructuredStatement.Semantic { Statement: var semantic })
            {
                if (semantic is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local alloc,
                        Value: var allocValue
                    }
                    && IsCxa(allocValue, "allocate_exception"))
                {
                    allocLocals ??= [];
                    allocLocals.Add(alloc.Id);
                    sawResidue = true;
                    continue;
                }

                if (TryMatchAllocStore(semantic, out var stored, out var dst)
                    && allocLocals is not null
                    && allocLocals.Contains(dst.Id)
                    && IsValidStoredException(stored, allowUnboundUnwind))
                {
                    pendingStoredAllocs ??= [];
                    pendingStoredAllocs.Add(dst.Id);
                    sawResidue = true;
                    continue;
                }

                if (semantic is SemanticStatement.Expression { Value: var thrownExpr }
                    && IsCxa(thrownExpr, "throw")
                    && TryGetCxaThrowFirstArg(thrownExpr, out var firstArg)
                    && firstArg is SemanticExpression.Local thrownAlloc)
                {
                    pendingStoredAllocs?.Remove(thrownAlloc.Id);
                }

                if (IsPersonalityResidue(semantic, allowUnboundUnwind) || ContainsBeginCatch(semantic))
                {
                    sawResidue = true;
                    continue;
                }
            }

            return false;
        }

        if (pendingStoredAllocs is { Count: > 0 })
        {
            return false;
        }

        return !requireResidue || sawResidue;
    }

    public static bool TryMatchAllocStore(
        SemanticStatement statement,
        out SemanticExpression stored,
        out SemanticExpression.Local destination)
    {
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: [var s1, SemanticExpression.Local d1]
            }:
                stored = s1;
                destination = d1;
                return true;
            case SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "store.unknown",
                    Arguments: [var s2, SemanticExpression.Local d2]
                }
            }:
                stored = s2;
                destination = d2;
                return true;
            case SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    DisplayName: "store.unknown",
                    Arguments: [var s3, SemanticExpression.Local d3]
                }
            }:
                stored = s3;
                destination = d3;
                return true;
            default:
                stored = default!;
                destination = default!;
                return false;
        }
    }

    public static bool TryGetCxaThrowFirstArg(SemanticExpression expression, out SemanticExpression firstArg)
    {
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic { Arguments: [var arg0, ..] }
                when IsCxa(expression, "throw"):
                firstArg = arg0;
                return true;
            case SemanticExpression.Call { Arguments: [var arg0, ..] }
                when IsCxa(expression, "throw"):
                firstArg = arg0;
                return true;
            default:
                firstArg = default!;
                return false;
        }
    }

    private static bool IsValidStoredException(SemanticExpression expression, bool allowUnboundUnwind)
    {
        var current = expression;
        while (current is SemanticExpression.Unary { Operator: "copy" or "cast" or "as" or "zero_extend" or "sign_extend", Operand: var inner })
        {
            current = inner;
        }

        return current is SemanticExpression.Local
            || IsCaughtException(current)
            || IsCaughtWrapper(current)
            || IsBeginCatch(current)
            || IsPersonalityValue(current, allowUnboundUnwind);
    }

    public static bool IsPersonalityTry(StructuredStatement.Try guarded, bool allowUnboundUnwind = false) =>
        !guarded.IsFinally
        && !guarded.IsFault
        && guarded.Catches.IsDefaultOrEmpty
        && guarded.Finally is null
        && (IsEndCatchOnly(guarded.Body) && !StructuredExpressionWalk.Evaluated(guarded.Handler).Any(IsUnresolvedCall)
            || (IsCatchGoto(guarded.Handler, out _)
                || StructuredCompilerCheck.IsEmpty(guarded.Handler)
                || IsPersonalityOnly(guarded.Handler, requireResidue: false, allowUnboundUnwind))
            && (IsPersonalityOnly(guarded.Body, requireResidue: true, allowUnboundUnwind)
                || StructuredCompilerCheck.IsEmpty(guarded.Body)));

    /// <summary>
    /// 体里只剩 <c>__cxa_end_catch</c>：这层 try 是 clang 给 end_catch
    /// 自己套的落地点。handler 经常是抄出来的 <c>Dispose</c> / 空 / goto，
    /// 不是源码嵌套 catch。只认 end_catch，不把 <c>load.unknown</c> 当脚手架。
    /// </summary>
    public static bool IsEndCatchOnly(StructuredStatement.Block block)
    {
        var sawEnd = false;
        foreach (var statement in block.Statements)
        {
            if (StructuredContinuation.IsInvisible(statement)
                || statement is StructuredStatement.Label
                || statement is StructuredStatement.Goto)
            {
                continue;
            }

            if (statement is StructuredStatement.Block nested)
            {
                if (!IsEndCatchOnly(nested) && !StructuredCompilerCheck.IsEmpty(nested))
                {
                    return false;
                }

                sawEnd |= IsEndCatchOnly(nested);
                continue;
            }

            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression { Value: var value }
                }
                && IsEndCatch(value))
            {
                sawEnd = true;
                continue;
            }

            return false;
        }

        return sawEnd;
    }

    public static bool IsCatchGoto(StructuredStatement.Block block, out string label)
    {
        label = "";
        string? found = null;
        foreach (var statement in block.Statements)
        {
            if (StructuredContinuation.IsInvisible(statement)
                || statement is StructuredStatement.Label)
            {
                continue;
            }

            if (statement is StructuredStatement.Goto jump)
            {
                if (found is not null && found != jump.TargetLabel)
                {
                    return false;
                }

                found = jump.TargetLabel;
                continue;
            }

            return false;
        }

        if (found is null)
        {
            return false;
        }

        label = found;
        return true;
    }

    public static string? NameOf(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Call { DisplayName: { } display } => display,
            SemanticExpression.RuntimeIntrinsic { Name: { } name } => name,
            _ => null
        };

    private static bool IsPersonalityCopy(SemanticExpression value) =>
        value is SemanticExpression.Unknown
        || SemanticAbi.IsPlaceholder(value)
        || value is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized"
        };

    /// <summary>
    /// <c>x = __cxa_begin_catch(...)</c> 收成 wrapper；
    /// <c>x = load(begin_catch, 0)</c> 直接收成托管异常。
    /// 单独成句的 begin_catch 没有绑定，丢掉。
    /// </summary>
    public static bool TryRewriteCatchBinding(
        SemanticStatement statement,
        out SemanticStatement? rewritten)
    {
        rewritten = statement;
        switch (statement)
        {
            case SemanticStatement.Assign assign
                when ContainsBeginCatch(assign):
                rewritten = assign with { Value = RewriteCatchValue(assign.Value, assign.Evidence) };
                return true;
            case SemanticStatement.Expression { Value: var value }
                when IsBeginCatch(value):
                rewritten = null;
                return true;
            default:
                return false;
        }
    }

    public static SemanticExpression RewriteCatchValue(
        SemanticExpression expression,
        EvidenceSet evidence)
    {
        if (expression is SemanticExpression.Unary
            {
                Operator: "as" or "cast",
                Operand: var operand
            } unary)
        {
            var inner = RewriteCatchValue(operand, evidence);
            return IsCaughtException(inner) || IsCaughtWrapper(inner)
                ? CaughtException(evidence) with { Type = unary.Type }
                : expression;
        }

        if (TryOffsetZeroLoad(expression, out var source) && IsBeginCatch(source))
        {
            return CaughtException(evidence);
        }

        return IsBeginCatch(expression) ? CaughtWrapper(evidence) : expression;
    }

    /// <summary>
    /// wrapper 只有 <c>ex</c> 一个指针字段，就在偏移 0。ARM64 上常编成
    /// 单参数 <c>load.unknown(wrapper)</c>（隐式 0），和显式
    /// <c>load(wrapper, 0)</c> 是同一件事。不是任意对象的 <c>klass</c>
    /// （也在 0）。只在源是 wrapper / begin_catch 时剥。
    /// </summary>
    public static bool TryOffsetZeroLoad(
        SemanticExpression expression,
        out SemanticExpression source)
    {
        source = expression;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        if (load.Arguments.Length >= 2
            && (!SemanticConstants.TryInt64(load.Arguments[1], out var offset) || offset != 0))
        {
            return false;
        }

        source = load.Arguments[0];
        return true;
    }

    public static bool IsWrapperBinding(SemanticExpression expression) =>
        IsCaughtWrapper(expression) || IsBeginCatch(expression);
}
