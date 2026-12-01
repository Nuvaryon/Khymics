using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record TypeHandleFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 <c>Type.GetTypeFromHandle(typeof(T))</c> 收成 <c>typeof(T)</c>。
///
/// IL 是 <c>ldtoken</c> + <c>GetTypeFromHandle</c>，C# 源码就是 <c>typeof</c>。
/// TypeInfo 槽的语义类型经常还是 <c>T</c> 本身，接到 <c>System.Type</c> 形参上
/// 会在发射层绕成 <c>(RuntimeTypeHandle)((object)typeof(T))</c>。
/// </summary>
public static class TypeHandleFolding
{
    private static readonly TypeKey SystemType = new("mscorlib.dll", "System", "Type");

    /// <summary>IL2CPP 中 <c>Il2CppClass::byval_arg</c> 相对类头的固定偏移（image / gc_desc / name / namespaze 共 4 个指针 = 32 字节，Unity 2020–6000 不变）。</summary>
    private const long ByValArgOffset = 32;

    public static TypeHandleFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.CollectSeeingThroughCopies(method);
        var multiHandleLocals = CollectMultiAssignedTypeHandleLocals(method, definitions);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Rewrite(statement, definitions, multiHandleLocals, ref folded);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? new TypeHandleFoldingResult(method, 0)
            : new TypeHandleFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// 多分支合流赋值的 <c>RuntimeTypeHandle</c> 局部（各臂分别赋 <c>typeof(T1) + 32</c> / <c>typeof(T2)</c>，
    /// 汇合处统一调 <c>Type.GetTypeFromHandle(local)</c>）：每处赋值都可解析为 <c>typeof(T)</c> 且所有使用点都是
    /// <c>GetTypeFromHandle(local)</c> 或 <c>System.Type</c> 时，直接把各臂改成 <c>typeof(T)</c>、汇合处省掉 <c>GetTypeFromHandle</c>。
    /// </summary>
    private static HashSet<int> CollectMultiAssignedTypeHandleLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var assignments = new Dictionary<int, List<SemanticExpression>>();
        var handleCalls = new HashSet<int>();
        var otherUses = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!assignments.TryGetValue(target.Id, out var list))
                {
                    list = [];
                    assignments[target.Id] = list;
                }

                list.Add(value);
                ScanUses(value, inHandleCall: false);
                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                ScanUses(root, inHandleCall: false);
            }
        }

        var result = new HashSet<int>();
        foreach (var (id, values) in assignments)
        {
            if (values.Count >= 2
                && handleCalls.Contains(id)
                && !otherUses.Contains(id)
                && values.All(value => TryTypeof(value, definitions) is not null))
            {
                result.Add(id);
            }
        }

        return result;

        void ScanUses(SemanticExpression expression, bool inHandleCall)
        {
            if (expression is SemanticExpression.Call call
                && IsGetTypeFromHandle(call)
                && call.Arguments is [var arg])
            {
                var peeled = PeelHandleWrapper(arg);
                if (peeled is SemanticExpression.Local local)
                {
                    handleCalls.Add(local.Id);
                    return;
                }

                ScanUses(arg, inHandleCall: true);
                return;
            }

            if (expression is SemanticExpression.Local used)
            {
                if (!inHandleCall)
                {
                    otherUses.Add(used.Id);
                }

                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                ScanUses(child, inHandleCall: false);
            }
        }
    }

    private static SemanticExpression PeelHandleWrapper(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Unary unary)
            {
                current = unary.Operand;
                continue;
            }

            if (current is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "RuntimeTypeHandle" } }, Arguments: [var inner] })
            {
                current = inner;
                continue;
            }

            break;
        }

        return current;
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        ref int folded)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } multiAssign
            && multiHandleLocals.Contains(target.Id)
            && TryTypeof(value, definitions) is { } multiTypeOf)
        {
            folded++;
            var typedTarget = target with { Type = new TypeConstraint.ManagedReference(SystemType, target.Evidence) };
            return multiAssign with { Target = typedTarget, Value = WithSystemType(multiTypeOf) };
        }

        return statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(
                    assign.Value,
                    definitions,
                    multiHandleLocals,
                    ExpectedType(assign.Target),
                    ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, multiHandleLocals, null, ref folded)
            },
            SemanticStatement.Return { Value: { } returnedValue } returned =>
                returned with { Value = Rewrite(returnedValue, definitions, multiHandleLocals, null, ref folded) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, definitions, multiHandleLocals, null, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, definitions, multiHandleLocals, null, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteAll(store.Arguments, definitions, multiHandleLocals, ref folded)
            },
            _ => statement
        };
    }

    private static ImmutableArray<SemanticExpression> RewriteAll(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, multiHandleLocals, null, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        TypeConstraint? expected,
        ref int folded)
    {
        if (TryTypeFromHandle(expression, definitions, multiHandleLocals, ref folded) is { } typeOf)
        {
            return typeOf;
        }

        if (TryBareTypeof(expression, definitions, expected, ref folded) is { } bare)
        {
            return bare;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, multiHandleLocals, null, ref folded)
                    : null,
                Arguments = RewriteCallArguments(call, definitions, multiHandleLocals, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } fieldReceiver
                    ? Rewrite(fieldReceiver, definitions, multiHandleLocals, null, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, multiHandleLocals, null, ref folded),
                Right = Rewrite(binary.Right, definitions, multiHandleLocals, null, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, definitions, multiHandleLocals, null, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteAll(intrinsic.Arguments, definitions, multiHandleLocals, ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteAll(created.Arguments, definitions, multiHandleLocals, ref folded)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, multiHandleLocals, null, ref folded),
                Index = Rewrite(element.Index, definitions, multiHandleLocals, null, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, multiHandleLocals, null, ref folded) : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambdaBody(lambda.Body, definitions, multiHandleLocals, ref folded)
            },
            SemanticExpression.Await awaitExpression => awaitExpression with
            {
                Expression = Rewrite(awaitExpression.Expression, definitions, multiHandleLocals, null, ref folded)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticStatement> RewriteLambdaBody(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticStatement>(body.Length);
        var changed = false;
        foreach (var statement in body)
        {
            var next = Rewrite(statement, definitions, multiHandleLocals, ref folded);
            changed |= !ReferenceEquals(next, statement);
            builder.Add(next);
        }

        return changed ? builder.ToImmutable() : body;
    }

    private static ImmutableArray<SemanticExpression> RewriteCallArguments(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        ref int folded)
    {
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return call.Arguments;
        }

        var builder = call.Arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                definitions,
                multiHandleLocals,
                ParameterType(call, index),
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression? TryTypeFromHandle(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> multiHandleLocals,
        ref int folded)
    {
        if (expression is not SemanticExpression.Call call
            || !IsGetTypeFromHandle(call)
            || call.Arguments.Length != 1)
        {
            return null;
        }

        if (PeelHandleWrapper(call.Arguments[0]) is SemanticExpression.Local multiLocal
            && multiHandleLocals.Contains(multiLocal.Id))
        {
            folded++;
            return multiLocal with { Type = new TypeConstraint.ManagedReference(SystemType, multiLocal.Evidence) };
        }

        if (TryTypeof(call.Arguments[0], definitions) is not { } typeOf)
        {
            return null;
        }

        folded++;
        return WithSystemType(typeOf);
    }

    private static SemanticExpression? TryBareTypeof(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeConstraint? expected,
        ref int folded)
    {
        if (TryTypeof(expression, definitions) is not { } typeOf)
        {
            return null;
        }

        var needsType = expected is { } wanted && IsSystemType(wanted)
            || expression is SemanticExpression.RuntimeIntrinsic { Arguments.Length: > 0 };
        if (!needsType)
        {
            return null;
        }

        if (typeOf is SemanticExpression.RuntimeIntrinsic intrinsic
            && (!intrinsic.Arguments.IsDefaultOrEmpty || !IsSystemType(intrinsic.Type)))
        {
            folded++;
            return WithSystemType(intrinsic with { Arguments = [] });
        }

        if (!IsSystemType(typeOf.Type))
        {
            folded++;
            return WithSystemType(typeOf);
        }

        return null;
    }

    private static SemanticExpression? TryTypeof(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined))
            {
                current = defined;
                continue;
            }

            // GetTypeFromHandle 的形参是 RuntimeTypeHandle：codegen 会先
            // `(RuntimeTypeHandle)typeof(T)` / `new RuntimeTypeHandle(...)` / `&klass->byval_arg`（klass + 32）。
            if (current is SemanticExpression.Unary unary)
            {
                current = unary.Operand;
                continue;
            }

            if (current is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "RuntimeTypeHandle" } }, Arguments: [var handleArg] })
            {
                current = handleArg;
                continue;
            }

            if (TryUnwrapByValArg(current) is { } klass)
            {
                current = klass;
                continue;
            }

            return IsTypeof(current) ? current : null;
        }

        return IsTypeof(current) ? current : null;
    }

    /// <summary><c>klass + 32</c> / <c>ptr.add(klass, 32)</c>：取 <c>&amp;Il2CppClass::byval_arg</c> 作为 <c>Il2CppType*</c>（<c>RuntimeTypeHandle</c>）。</summary>
    private static SemanticExpression? TryUnwrapByValArg(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }
                when SemanticConstants.TryInt64(right, out var offR) && offR == ByValArgOffset => left,
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }
                when SemanticConstants.TryInt64(left, out var offL) && offL == ByValArgOffset => right,
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] }
                when SemanticConstants.TryInt64(right, out var offR) && offR == ByValArgOffset => left,
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] }
                when SemanticConstants.TryInt64(left, out var offL) && offL == ByValArgOffset => right,
            _ => null
        };

    private static SemanticExpression WithSystemType(SemanticExpression expression)
    {
        var type = new TypeConstraint.ManagedReference(SystemType, expression.Evidence);
        return WithArguments(expression) with { Type = type };
    }

    /// <summary>
    /// 换成 System.Type 之前，令牌自己的类型是封闭泛型（<c>List&lt;int&gt;</c>）时把实参写进名字（见 <see cref="TypeofName"/>）：
    /// usage 名不带实参，类型一换掉实参就没了，发射时只能按 arity 补 object。
    /// </summary>
    private static SemanticExpression WithArguments(SemanticExpression expression)
    {
        var key = expression.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue { Type: { } value } => value,
            _ => (TypeKey?)null
        };
        return expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && key is { IsConstructed: true } constructed
            && intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out _, out var fullName)
            && fullName == constructed.FullName
                ? intrinsic with { Name = "metadata.type:" + TypeofName.Of(constructed) }
                : expression;
    }

    private static bool IsGetTypeFromHandle(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        if (!name.EndsWith("GetTypeFromHandle", StringComparison.Ordinal))
        {
            return false;
        }

        return call.Method is not { } method
            || method.DeclaringType.Name == "Type"
                && method.DeclaringType.Namespace == "System";
    }

    private static bool IsTypeof(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return false;
        }

        return intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
            || FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out _, out _);
    }

    private static TypeConstraint? ExpectedType(SemanticExpression target) =>
        target.Type;

    private static TypeConstraint? ParameterType(SemanticExpression.Call call, int index)
    {
        if (!call.ParameterTypes.IsDefaultOrEmpty
            && index < call.ParameterTypes.Length)
        {
            return call.ParameterTypes[index];
        }

        return IsSystemTypeName(call.Method?.DeclaringType, "Type")
            && (call.Method?.Name ?? call.DisplayName) is "GetTypeFromHandle"
                ? new TypeConstraint.ManagedValue(
                    new TypeKey("mscorlib.dll", "System", "RuntimeTypeHandle"),
                    call.Evidence)
                : null;
    }

    private static bool IsSystemType(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
            && IsSystemTypeName(key, "Type");

    private static bool IsSystemTypeName(TypeKey? type, string name) =>
        type is { } key
        && key.Namespace == "System"
        && key.Name == name;
}
