using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record QuaternionEulerFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 Unity 四元数的 <c>Internal_*</c> 折回源码会写的公开 API。
///
/// <c>LookRotation</c> 的实现就是 <c>Internal_LookRotation</c>；
/// <c>identity</c> 就是 <c>Internal_FromEulerRad(0)</c>。
/// <c>quaternion.eulerAngles</c> 就是
/// <c>Internal_MakePositive(Internal_ToEulerRad(q) * Rad2Deg)</c>；
/// 乘 Rad2Deg 若在 HFA 通道里丢了，仍收成公开 getter——游戏随后按度用。
/// <c>Quaternion.Euler(x, y, z)</c> 是
/// <c>Internal_FromEulerRad(new Vector3(x, y, z) * Deg2Rad)</c>。机器码里是栈上
/// Vector3 按 0/4/8 写分量，或整向量乘 <c>π/180</c>。编译器常把
/// <c>±90f * Deg2Rad</c> 收成 rodata 里的 <c>±π/2</c>，或用 <c>arm64.dup</c>
/// 广播 Deg2Rad 的 float 位型；这两处也认。没看见 Deg2Rad 或公认弧度就不能折——
/// 那会把弧度当成度。这是引擎 API 约定，不是某个脚本的魔法数。
/// </summary>
public static class QuaternionEulerFolding
{
    private static readonly TypeKey Quaternion =
        new("UnityEngine.CoreModule.dll", "UnityEngine", "Quaternion");

    private static readonly TypeKey Vector3 =
        new("UnityEngine.CoreModule.dll", "UnityEngine", "Vector3");

    public static QuaternionEulerFoldingResult Apply(
        SemanticMethod method,
        IMethodDeclarationLookup? methods = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var writes = CollectWrites(method);
        var (unityAssembly, consumed) = DiscoverConsumed(method, definitions);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var position = 0; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                if (consumed.Contains(statement))
                {
                    changed = true;
                    continue;
                }

                var next = Rewrite(statement, definitions, writes, unityAssembly, ref folded);
                if (!ReferenceEquals(next, statement))
                {
                    changed = true;
                }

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

        if (folded == 0 && consumed.Count == 0)
        {
            return new QuaternionEulerFoldingResult(method, 0);
        }

        return new QuaternionEulerFoldingResult(
            SemanticReachability.KeepReachable(method, rewritten),
            folded == 0 ? 1 : folded);
    }

    private static (string UnityAssembly, HashSet<SemanticStatement> Consumed) DiscoverConsumed(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var unityAssembly = "UnityEngine.CoreModule.dll";
        var consumedReceivers = new List<SemanticExpression>();
        var consumedExpressions = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks)
        {
            for (var position = 0; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.Call { Method.DeclaringType.Assembly: "UnityEngine.dll" }
                        || expression is SemanticExpression.Field { Key.DeclaringType.Assembly: "UnityEngine.dll" })
                    {
                        unityAssembly = "UnityEngine.dll";
                    }

                    if (expression is not SemanticExpression.Call call)
                    {
                        continue;
                    }

                    if (TryEulerAngles(call, definitions, unityAssembly, out var innerToEuler) is { } foldedEuler)
                    {
                        consumedExpressions.Add(call);
                        if (innerToEuler is not null)
                        {
                            consumedExpressions.Add(innerToEuler);
                        }

                        if (foldedEuler.Receiver is { } foldedRecv)
                        {
                            consumedReceivers.Add(foldedRecv);
                        }
                    }
                    else if (string.Equals(call.DisplayName, "get_eulerAngles", StringComparison.Ordinal))
                    {
                        if (call.Receiver is { } recv)
                        {
                            consumedReceivers.Add(recv);
                        }
                    }
                }
            }
        }

        var consumed = new HashSet<SemanticStatement>();
        if (consumedReceivers.Count > 0 || consumedExpressions.Count > 0)
        {
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call leftover
                    }
                    && (IsToEulerRad(leftover) || IsMakePositive(leftover)))
                {
                    var argTarget = leftover.Receiver ?? (leftover.Arguments.Length >= 1 ? leftover.Arguments[0] : null);
                    var matchesTarget = consumedExpressions.Contains(leftover)
                        || argTarget is not null && consumedReceivers.Any(r =>
                            SemanticDefinitions.StructurallyEqual(
                                SemanticDefinitions.Deref(r, definitions),
                                SemanticDefinitions.Deref(argTarget, definitions)));
                    if (matchesTarget)
                    {
                        consumed.Add(statement);
                    }
                }
            }
        }

        return (unityAssembly, consumed);
    }

    private sealed record ComponentWrite(
        int LocalId,
        int Axis,
        SemanticExpression Value,
        SemanticStatement Statement,
        int BlockId,
        int Index = -1);

    /// <summary>
    /// <see cref="ComponentWrite.Axis"/> 取这个值时是对向量局部的整体赋值（<c>t = v</c>），只为有分量写的局部收。
    /// 「没写到的分量补 0」的几种折法要靠它知道：<c>t = v; t.z = w</c> 里没写的 x、y 是 v 的，不是 0。
    /// </summary>
    private const int WholeAxis = 3;

    private static List<ComponentWrite> CollectWrites(SemanticMethod method)
    {
        var writes = new List<ComponentWrite>();
        foreach (var block in method.Blocks)
        {
            for (var position = 0; position < block.Statements.Length; position++)
            {
                var statement = block.Statements[position];
                if (statement is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown",
                        Arguments: { Length: >= 2 } arguments
                    })
                {
                    var axis = arguments.Length >= 3
                        ? TryAxisOffset(arguments[2]) ?? -1
                        : 0;
                    // 目的不必是局部：HFA 实参常直接 `str` 到 `sp-64` 这种指针。
                    // 不收的话，整颗向量 × Deg2Rad 会丢掉，只剩 z 分量的 Euler(0,0,z)。
                    writes.Add(
                        new ComponentWrite(
                            LocalId(arguments[1]) ?? int.MinValue,
                            axis,
                            arguments[0],
                            statement,
                            block.Id,
                            position));
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound",
                        Arguments: { Length: >= 3 } compound
                    }
                    && TryScalarCompoundAxes(compound, out var compoundDest, out var scalars))
                {
                    for (var axis = 0; axis < scalars.Length; axis++)
                    {
                        writes.Add(new ComponentWrite(
                            compoundDest,
                            axis,
                            scalars[axis],
                            statement,
                            block.Id,
                            position));
                    }
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            Receiver: { } receiver,
                            Key.Name: { } name
                        }
                    } assign
                    && LocalId(receiver) is { } fieldLocal
                    && AxisName(name) is { } fieldAxis)
                {
                    writes.Add(new ComponentWrite(fieldLocal, fieldAxis, assign.Value, statement, block.Id, position));
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local whole
                    } wholeAssign)
                {
                    writes.Add(new ComponentWrite(whole.Id, WholeAxis, wholeAssign.Value, statement, block.Id, position));
                }
            }
        }

        var vectors = writes.Where(write => write.Axis != WholeAxis).Select(write => write.LocalId).ToHashSet();
        writes.RemoveAll(write => write.Axis == WholeAxis && !vectors.Contains(write.LocalId));
        return writes;
    }

    private static bool TryScalarCompoundAxes(
        ImmutableArray<SemanticExpression> arguments,
        out int destination,
        out ImmutableArray<SemanticExpression> scalars)
    {
        destination = 0;
        scalars = default;
        if (arguments.Length == 4
            && LocalId(arguments[2]) is { } slot
            && !LooksLikeVector(arguments[0])
            && !LooksLikeVector(arguments[1]))
        {
            destination = slot;
            scalars = [arguments[0], arguments[1]];
            return true;
        }

        if (arguments.Length == 3
            && LocalId(arguments[2]) is { } two
            && !LooksLikeVector(arguments[0])
            && !LooksLikeVector(arguments[1]))
        {
            destination = two;
            scalars = [arguments[0], arguments[1]];
            return true;
        }

        return false;
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<ComponentWrite> writes,
        string unityAssembly,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, definitions, writes, unityAssembly, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, writes, unityAssembly, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, definitions, writes, unityAssembly, ref folded) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, definitions, writes, unityAssembly, ref folded) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, definitions, writes, unityAssembly, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, definitions, writes, unityAssembly, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<ComponentWrite> writes,
        string unityAssembly,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                definitions,
                writes,
                unityAssembly,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<ComponentWrite> writes,
        string unityAssembly,
        ref int folded)
    {
        var current = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? Rewrite(nested, definitions, writes, unityAssembly, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, writes, unityAssembly, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? Rewrite(nested, definitions, writes, unityAssembly, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, writes, unityAssembly, ref folded),
                Right = Rewrite(binary.Right, definitions, writes, unityAssembly, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, definitions, writes, unityAssembly, ref folded) },
            SemanticExpression.NewObject created =>
                created with { Arguments = Rewrite(created.Arguments, definitions, writes, unityAssembly, ref folded) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, definitions, writes, unityAssembly, ref folded) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, writes, unityAssembly, ref folded),
                Index = Rewrite(element.Index, definitions, writes, unityAssembly, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, writes, unityAssembly, ref folded) : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambda(lambda.Body, definitions, writes, unityAssembly, ref folded)
            },
            _ => expression
        };

        if (current is SemanticExpression.Call candidate)
        {
            if (TryPublicApi(candidate, definitions, writes, unityAssembly) is { } api)
            {
                return Count(api, ref folded);
            }
        }

        return current;
    }

    /// <summary>
    /// Unity 把公开 API 编成 <c>Internal_*</c>。名字已经落地时直接换回源码会写的那个：
    /// <c>LookRotation</c>、<c>identity</c>、<c>eulerAngles</c>。没看见 Deg2Rad 的
    /// <c>FromEulerRad</c> 不能收成 <c>Euler</c>。
    /// </summary>
    private static SemanticExpression.Call? TryPublicApi(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<ComponentWrite> writes,
        string unityAssembly)
    {
        var quaternionKey = new TypeKey(unityAssembly, "UnityEngine", "Quaternion");
        if (TryEulerAngles(call, definitions, unityAssembly, out _) is { } eulerAngles)
        {
            return eulerAngles;
        }

        if (IsInternal(call, "Internal_LookRotation")
            || IsInternal(call, "Internal_LookRotation_Injected"))
        {
            return call with
            {
                Method = call.Method is { } key
                    ? key with { Name = "LookRotation" }
                    : new MethodKey(quaternionKey, "LookRotation"),
                DisplayName = "LookRotation"
            };
        }

        if (IsInternal(call, "Internal_AngleAxis")
            || IsInternal(call, "Internal_AngleAxis_Injected"))
        {
            return call with
            {
                Method = call.Method is { } angleKey
                    ? angleKey with { Name = "AngleAxis" }
                    : new MethodKey(quaternionKey, "AngleAxis"),
                DisplayName = "AngleAxis"
            };
        }

        if (IsFromEulerRad(call)
            && call.Arguments.Length >= 1
            && IsZeroRotationArgument(call.Arguments[0], definitions, writes))
        {
            return new SemanticExpression.Call(
                new MethodKey(quaternionKey, "get_identity"),
                "get_identity",
                null,
                [],
                CallDispatch.Direct,
                new TypeConstraint.ManagedValue(quaternionKey, call.Evidence),
                call.Evidence);
        }

        return null;
    }

    /// <summary>
    /// Unity 的 <c>eulerAngles</c> getter 就是
    /// <c>Internal_MakePositive(Internal_ToEulerRad(this) * Rad2Deg)</c>。
    /// 乘 <c>Rad2Deg</c> 常和 HFA×标量叠在一起看不见，仍然收成公开属性。
    /// </summary>
    private static SemanticExpression.Call? TryEulerAngles(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        string unityAssembly,
        out SemanticExpression.Call? innerToEuler)
    {
        innerToEuler = null;
        if (!IsMakePositive(call))
        {
            return null;
        }

        var input = call.Receiver
            ?? (call.Arguments.Length >= 1 ? call.Arguments[0] : null);
        if (input is null
            || QuaternionOfEulerRad(input, definitions, out innerToEuler) is not { } quaternion)
        {
            return null;
        }

        var quaternionKey = new TypeKey(unityAssembly, "UnityEngine", "Quaternion");
        var vector3Key = new TypeKey(unityAssembly, "UnityEngine", "Vector3");
        return new SemanticExpression.Call(
            new MethodKey(quaternionKey, "get_eulerAngles"),
            "get_eulerAngles",
            quaternion,
            [],
            CallDispatch.Direct,
            new TypeConstraint.ManagedValue(vector3Key, call.Evidence),
            call.Evidence);
    }

    private static SemanticExpression? QuaternionOfEulerRad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Call? toEulerCall)
    {
        toEulerCall = null;
        var current = PeelRad2Deg(SemanticDefinitions.Deref(expression, definitions), definitions);
        current = SemanticDefinitions.Deref(current, definitions);
        if (current is not SemanticExpression.Call toEuler || !IsToEulerRad(toEuler))
        {
            return null;
        }

        toEulerCall = toEuler;
        if (toEuler.Receiver is { } receiver)
        {
            return receiver;
        }

        return toEuler.Arguments.Length >= 1 ? toEuler.Arguments[0] : null;
    }

    private static SemanticExpression PeelRad2Deg(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        if (current is SemanticExpression.Binary { Operator: "*" or "*f" } binary)
        {
            var left = SemanticDefinitions.Deref(binary.Left, definitions);
            var right = SemanticDefinitions.Deref(binary.Right, definitions);
            if (IsRad2Deg(right, definitions))
            {
                current = binary.Left;
            }
            else if (IsRad2Deg(left, definitions))
            {
                current = binary.Right;
            }
        }

        return current;
    }

    private static bool IsMakePositive(SemanticExpression.Call call) =>
        IsInternal(call, "Internal_MakePositive")
        || IsInternal(call, "Internal_MakePositive_Injected")
        || IsInternal(call, "MakePositive");

    private static bool IsToEulerRad(SemanticExpression.Call call) =>
        IsInternal(call, "Internal_ToEulerRad")
        || IsInternal(call, "Internal_ToEulerRad_Injected")
        || IsInternal(call, "ToEulerRad");

    /// <summary>
    /// 调用点上的零向量才是 <c>identity</c>。只顺着「局部 = 整数字面量 0」看回去；
    /// <c>default</c> 清零的栈槽后面往往还有 <c>store.compound</c> 写分量，不能收。
    /// </summary>
    private static bool IsZeroRotationArgument(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<ComponentWrite> writes)
    {
        var current = expression;
        var visited = new HashSet<int>();
        while (current is SemanticExpression.Local local
            && visited.Add(local.Id)
            && definitions.TryGetValue(local.Id, out var definition)
            && definition is SemanticExpression.Constant)
        {
            if (writes.Exists(write => write.LocalId == local.Id))
            {
                return false;
            }

            current = definition;
        }

        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "float_convert" or "int_convert" or "uint_convert"
                    or "sign_extend" or "zero_extend" or "truncate" or "bit_cast"
            } unary)
        {
            current = unary.Operand;
        }

        return IsZeroRotation(current);
    }

    private static bool IsZeroRotation(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant { Value: { } value } => IsNumericZero(value),
            SemanticExpression.RuntimeIntrinsic { Name: "Default" } => true,
            SemanticExpression.Field { IsStatic: true, Key.Name: "zero" } => true,
            _ => false
        };

    private static bool IsNumericZero(object value) =>
        value switch
        {
            nint n => n == 0,
            nuint n => n == 0,
            IConvertible convertible
                when convertible.GetTypeCode() is TypeCode.Byte or TypeCode.SByte
                    or TypeCode.Int16 or TypeCode.UInt16
                    or TypeCode.Int32 or TypeCode.UInt32
                    or TypeCode.Int64 or TypeCode.UInt64
                    or TypeCode.Single or TypeCode.Double
                    or TypeCode.Decimal =>
                Convert.ToDouble(convertible) == 0,
            _ => false
        };

    private static ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<ComponentWrite> writes,
        string unityAssembly,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                definitions,
                writes,
                unityAssembly,
                ref folded);
        }

        return builder.ToImmutable();
    }


    /// <summary>
    /// <c>Quaternion.Euler</c>。三个 float 的重载本游戏 metadata 里没有、只有 <c>Euler(Vector3)</c> 时写那个重载；
    /// 两个 <c>Euler</c> 重载都被 Unity 代码裁剪且保留了 <c>set_eulerAngles(Vector3)</c> 时，改写为语义等价的
    /// <c>new Quaternion { eulerAngles = ... }</c>（其实现正是 <c>Internal_FromEulerRad(v * Deg2Rad)</c>）；
    /// 全都被裁剪时返回 null，绝不捏造不存在的成员（CS0117）。查不了 metadata 时照旧。
    /// </summary>
    internal static SemanticExpression? Euler(
        ImmutableArray<SemanticExpression> arguments,
        SemanticExpression.Call source,
        IMethodDeclarationLookup? methods = null)
    {
        var single = new TypeConstraint.Float(32, source.Evidence);
        var quaternion = new TypeConstraint.ManagedValue(Quaternion, source.Evidence);
        var vector = new TypeConstraint.ManagedValue(Vector3, source.Evidence);
        if (methods is not null)
        {
            if (arguments.Length == 3)
            {
                if (methods.DeclaresMethod(Quaternion, "Euler", true, [single, single, single]))
                {
                    return new SemanticExpression.Call(
                        new MethodKey(Quaternion, "Euler"),
                        "Euler",
                        null,
                        arguments,
                        CallDispatch.Direct,
                        quaternion,
                        source.Evidence,
                        [single, single, single]);
                }

                if (!methods.DeclaresMethod(Vector3, ".ctor", false, [single, single, single]))
                {
                    return null;
                }

                var created = new SemanticExpression.NewObject(Vector3, arguments, vector, source.Evidence, [single, single, single]);
                if (methods.DeclaresMethod(Quaternion, "Euler", true, [vector]))
                {
                    return new SemanticExpression.Call(new MethodKey(Quaternion, "Euler"), "Euler", null, [created], CallDispatch.Direct, quaternion, source.Evidence, [vector]);
                }

                if (methods.DeclaresMethod(Quaternion, "set_eulerAngles", false, [vector]))
                {
                    return new SemanticExpression.NewObject(Quaternion, [created], quaternion, source.Evidence, [vector])
                    {
                        Members = [new FieldKey(Quaternion, "eulerAngles")]
                    };
                }

                return null;
            }

            if (arguments.Length == 1)
            {
                if (methods.DeclaresMethod(Quaternion, "Euler", true, [vector]))
                {
                    return new SemanticExpression.Call(new MethodKey(Quaternion, "Euler"), "Euler", null, arguments, CallDispatch.Direct, quaternion, source.Evidence, [vector]);
                }

                if (methods.DeclaresMethod(Quaternion, "set_eulerAngles", false, [vector]))
                {
                    return new SemanticExpression.NewObject(Quaternion, arguments, quaternion, source.Evidence, [vector])
                    {
                        Members = [new FieldKey(Quaternion, "eulerAngles")]
                    };
                }

                return null;
            }
        }

        return new SemanticExpression.Call(
            new MethodKey(Quaternion, "Euler"),
            "Euler",
            null,
            arguments,
            CallDispatch.Direct,
            quaternion,
            source.Evidence,
            arguments.Length == 3 ? [.. arguments.Select(_ => (TypeConstraint)single)] : default);
    }

    private static SemanticExpression.Call Count(SemanticExpression.Call call, ref int folded)
    {
        folded++;
        return call;
    }

    internal static bool IsFromEulerRad(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        var tail = name;
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        if (separator >= 0)
        {
            tail = name[(separator + 2)..];
        }

        return string.Equals(tail, "Internal_FromEulerRad", StringComparison.Ordinal);
    }

    private static bool IsInternal(SemanticExpression.Call call, string internalName) =>
        NameEquals(call.DisplayName, internalName) || NameEquals(call.Method?.Name, internalName);

    /// <summary>
    /// IL2CPP 的 metadata 名、script.json 的 <c>Type$$Method</c>、以及
    /// <c>*_Injected</c> 都是同一个 API。DisplayName 已经收成 <c>Internal_*</c>
    /// 时，不能因为 Method.Name 还带着 <c>$$</c> / <c>_Injected</c> 就认不出。
    /// </summary>
    private static bool NameEquals(string? name, string expected)
    {
        if (string.IsNullOrEmpty(name) || string.IsNullOrEmpty(expected))
        {
            return false;
        }

        var tail = name;
        var colon = name.LastIndexOf("::", StringComparison.Ordinal);
        if (colon >= 0)
        {
            tail = name[(colon + 2)..];
        }
        else if (Pipeline.ScriptMethodNames.TrySplitTypeAndMethod(name, out _, out var methodPart))
        {
            tail = methodPart;
        }

        const string injected = "_Injected";
        if (tail.EndsWith(injected, StringComparison.Ordinal))
        {
            tail = tail[..^injected.Length];
        }

        return string.Equals(tail, expected, StringComparison.Ordinal);
    }

    // 编译器会把 `±90/180/270/360 * Deg2Rad` 收成 rodata 里的 ±π/2、±π、±3π/2、±2π。
    private static readonly (float Radian, float Degree)[] KnownDegrees =
    [
        ((float)(Math.PI / 2.0), 90f),
        ((float)Math.PI, 180f),
        ((float)(Math.PI * 1.5), 270f),
        ((float)(Math.PI * 2.0), 360f)
    ];

    private static bool IsRad2Deg(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.dup",
                Arguments.Length: >= 1
            } dup)
        {
            current = SemanticDefinitions.Deref(dup.Arguments[0], definitions);
        }

        if (current is SemanticExpression.Field { Key.Name: "Rad2Deg" })
        {
            return true;
        }

        return current is SemanticExpression.Constant { Value: { } value }
            && ConstantPoolFolding.IsRadianDegree(value);
    }

    private static bool LooksLikeVector(SemanticExpression expression) =>
        expression is SemanticExpression.NewObject
            or SemanticExpression.Local
            or SemanticExpression.Field
            or SemanticExpression.Parameter
            or SemanticExpression.Call
        && expression is not SemanticExpression.Constant
        && expression.Type is not TypeConstraint.Float
        && expression.Type is not TypeConstraint.Integer;

    private static int? LocalId(SemanticExpression expression) =>
        expression is SemanticExpression.Local local ? local.Id : null;

    private static int? TryAxisOffset(SemanticExpression expression) =>
        TryInteger(expression) switch
        {
            0 => 0,
            4 => 1,
            8 => 2,
            _ => null
        };

    private static int? AxisName(string name) => name switch
    {
        "x" => 0,
        "y" => 1,
        "z" => 2,
        _ => null
    };

    private static long? TryInteger(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
            ? value switch
            {
                int number => number,
                long number => number,
                uint number => number,
                ulong number when number <= long.MaxValue => (long)number,
                _ => null
            }
            : null;
}
