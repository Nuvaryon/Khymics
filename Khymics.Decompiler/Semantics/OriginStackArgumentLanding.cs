using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 入口栈上的读落到栈传形参上（docs/ORIGIN_ENGINE.md ③，帧模型 M4 的入参区一段）。
///
/// 事实（AAPCS64 §6.8.2）：寄存器用完之后的实参按声明次序摆在调用方的出参区，被调方入口时它们就在 <c>入口 sp</c> 往上。
/// 所以地址的线性形是 <c>入口 sp + c</c>（c ≥ 0）的读，读的是位移 c 上那个栈传形参的字节：整颗读就是形参本身，
/// 读其中一段就是它在那个位移上的字段（<c>Vector3 p3</c> 整颗在栈上时 <c>[入口 sp + 20]</c> 是 <c>p3.y</c>）。
/// 间接传的大结构体家里放的是副本地址，读出来的那颗值由 <see cref="OriginTypes"/> 定成「指向这个形参的值指针」，访问路径照常解，不在这里改写。
///
/// 地址怎么算出来的（直接 <c>[sp, #n]</c>、开帧之后的 <c>[新 sp, #帧大小 + n]</c>、先 <c>add x8, sp, #n</c> 再经 x8 读、经帧指针读）在线性形里都是同一个 c，
/// 不认形状。旧的 IncomingStackArgumentFolding 按几种写法认，认不出的写法以前留成 <c>load.unknown(default(long) + 20)</c>
/// （g2 Cinemachine SplineHelpers.BezierTangent3）。这一趟排在语义阶段末尾，只收旧层剩下的。
/// </summary>
public static class OriginStackArgumentLanding
{
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

    public static (SemanticMethod Method, int Landed) Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null || OriginScope.Current is not { } facts || OriginScope.CurrentTypes is not { } types)
        {
            return (method, 0);
        }

        AccessPathResolver? resolver = null;
        var landed = 0;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is SemanticExpression.Call call)
            {
                return LandByRefCallOperands(call, facts, types, lookup, method, ref resolver, ref landed);
            }

            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var address, ..] } load
                || load.Arguments.Length > 2
                || OriginScope.FormOf(address) is not { } form)
            {
                return expression;
            }

            if (load.Arguments.Length == 2)
            {
                if (!SemanticConstants.TryInt64(load.Arguments[1], out var displacement))
                {
                    return expression;
                }

                form = form.Offset(displacement);
            }

            var size = load.AccessWidth > 0 ? load.AccessWidth : Bytes(load.Type);
            if (size <= 0
                || facts.Classify(form) is not { Kind: AddressKind.Frame, Offset: >= 0 and var offset }
                || types.StackHomeCovering(offset, size) is not { Indirect: false } home)
            {
                return expression;
            }

            var parameter = home.Parameter;
            var value = Whole(parameter, home.Inner, size, lookup, method, load.Evidence)
                ?? Part(parameter, home.Inner, size, resolver ??= new AccessPathResolver(lookup, method.Method.DeclaringType), load.Evidence);
            if (value is null)
            {
                return expression;
            }

            landed++;
            return value;
        });
        if (landed > 0 && s_trace)
        {
            Console.Error.WriteLine($"[origin-stack-argument] {method.Method} landed={landed}");
        }

        return (landed > 0 ? result : method, landed);
    }

    /// <summary>
    /// 栈传形参按 <c>ref</c> / <c>out</c> 或值类型实例接收者传给下游调用时（AAPCS64 §6.8.2）：
    /// 调用点传进去的是 <c>入口 sp + c</c>（非间接栈家本身的地址），落回对应的形参存储或其字段。
    /// </summary>
    private static SemanticExpression.Call LandByRefCallOperands(
        SemanticExpression.Call call,
        OriginFacts facts,
        OriginTypes types,
        IInstanceFieldLookup lookup,
        SemanticMethod method,
        ref AccessPathResolver? resolver,
        ref int landed)
    {
        var receiver = call.Receiver;
        var changed = false;
        if (receiver is not null
            && call.Method is { DeclaringType: var owner }
            && lookup.IsValueType(owner) == true
            && TryLandByRefAddress(
                receiver,
                new TypeConstraint.ManagedValue(owner, receiver.Evidence),
                facts,
                types,
                lookup,
                method,
                ref resolver) is { } landedReceiver)
        {
            receiver = landedReceiver;
            landed++;
            changed = true;
        }

        var arguments = call.Arguments;
        if (!call.ParameterTypes.IsDefaultOrEmpty && !arguments.IsDefaultOrEmpty)
        {
            System.Collections.Immutable.ImmutableArray<SemanticExpression>.Builder? builder = null;
            var count = Math.Min(arguments.Length, call.ParameterTypes.Length);
            for (var index = 0; index < count; index++)
            {
                if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef byRef
                    && TryLandByRefAddress(arguments[index], TargetTypeOf(byRef, lookup, method.Method.DeclaringType), facts, types, lookup, method, ref resolver) is { } landedArg)
                {
                    builder ??= arguments.ToBuilder();
                    builder[index] = landedArg;
                    landed++;
                    changed = true;
                }
            }

            if (builder is not null)
            {
                arguments = builder.ToImmutable();
            }
        }

        return changed ? call with { Receiver = receiver, Arguments = arguments } : call;
    }

    private static SemanticExpression? TryLandByRefAddress(
        SemanticExpression address,
        TypeConstraint target,
        OriginFacts facts,
        OriginTypes types,
        IInstanceFieldLookup lookup,
        SemanticMethod method,
        ref AccessPathResolver? resolver)
    {
        if (address is SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement
            || OriginScope.FormOf(address) is not { } form)
        {
            return null;
        }

        var size = target is TypeConstraint.ManagedValue { Type: var valueType }
            ? lookup.UnboxedInstanceSize(valueType, method.Method.DeclaringType) ?? 0
            : Bytes(target);
        if (size <= 0
            || facts.Classify(form) is not { Kind: AddressKind.Frame, Offset: >= 0 and var offset }
            || types.StackHomeCovering(offset, size) is not { Indirect: false } home
            || home.Parameter.Type is TypeConstraint.ManagedByRef)
        {
            return null;
        }

        var parameter = home.Parameter;
        var value = Whole(parameter, home.Inner, size, lookup, method, address.Evidence)
            ?? Part(parameter, home.Inner, size, resolver ??= new AccessPathResolver(lookup, method.Method.DeclaringType), address.Evidence);
        return value is not null && ByRefTargetMatches(value.Type, target)
            ? value
            : null;
    }

    private static TypeConstraint TargetTypeOf(
        TypeConstraint.ManagedByRef byRef,
        IInstanceFieldLookup lookup,
        Model.TypeKey context)
    {
        if (byRef.Type is { } key)
        {
            return lookup.IsValueType(key, context) == true
                ? new TypeConstraint.ManagedValue(key, byRef.Evidence)
                : new TypeConstraint.ManagedReference(key, byRef.Evidence);
        }

        return byRef.ErasedReference
            ? new TypeConstraint.ManagedReference(null, byRef.Evidence)
            : new TypeConstraint.Unknown(byRef.Evidence);
    }

    private static bool ByRefTargetMatches(TypeConstraint actual, TypeConstraint target) =>
        (actual, target) switch
        {
            (_, TypeConstraint.Unknown) => true,
            (TypeConstraint.ManagedValue { Type: var left }, TypeConstraint.ManagedValue { Type: var right }) =>
                Model.TypeKey.SameDefinition(left, right),
            (TypeConstraint.ManagedReference, TypeConstraint.ManagedReference) => true,
            (TypeConstraint.Integer { Width: var left }, TypeConstraint.Integer { Width: var right }) => left == right,
            (TypeConstraint.Float { Width: var left }, TypeConstraint.Float { Width: var right }) => left == right,
            (TypeConstraint.Enum { Underlying.Width: var left }, TypeConstraint.Enum { Underlying.Width: var right }) => left == right,
            (TypeConstraint.Enum { Underlying.Width: var left }, TypeConstraint.Integer { Width: var right }) => left == right,
            (TypeConstraint.Integer { Width: var left }, TypeConstraint.Enum { Underlying.Width: var right }) => left == right,
            _ => false
        };

    /// <summary>这段读正好是形参整颗：标量按它自己的宽度（栈格里多出来的字节没有定义），值类型按未装箱的大小。</summary>
    private static SemanticExpression? Whole(
        SemanticParameterModel parameter,
        long inner,
        int size,
        IInstanceFieldLookup lookup,
        SemanticMethod method,
        EvidenceSet evidence)
    {
        if (inner != 0)
        {
            return null;
        }

        var natural = parameter.Type is TypeConstraint.ManagedValue { Type: var owner }
            ? lookup.UnboxedInstanceSize(owner, method.Method.DeclaringType)
            : Bytes(parameter.Type);
        return natural == size
            ? new SemanticExpression.Parameter(parameter.Index, parameter.Name, parameter.Type, evidence)
            : null;
    }

    /// <summary>值类型形参里的一段：那个位移上正好这么宽的字段（往里走到叶子）。对不上字段的不落。</summary>
    private static SemanticExpression? Part(SemanticParameterModel parameter, long inner, int size, AccessPathResolver resolver, EvidenceSet evidence)
    {
        if (parameter.Type is not TypeConstraint.ManagedValue { Type: var owner })
        {
            return null;
        }

        var storage = new SemanticExpression.Parameter(parameter.Index, parameter.Name, new TypeConstraint.ManagedByRef(owner, evidence), evidence);
        resolver.AccessBytes = size;
        try
        {
            return resolver.Resolve(new LinearAddress(storage, [], inner), new TypeConstraint.Unknown(evidence), evidence, out _) is { } field
                && Bytes(field.Type) == size
                    ? field
                    : null;
        }
        finally
        {
            resolver.AccessBytes = 0;
        }
    }

    /// <summary>标量 / 引用的值宽（字节）；值类型、说不清的为 0。</summary>
    private static int Bytes(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
            TypeConstraint.Integer { Width: >= 8 and var bits } => bits / 8,
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Float { Width: var bits } => bits / 8,
            TypeConstraint.Enum { Underlying.Width: >= 8 and var bits } => bits / 8,
            _ => 0
        };
}
