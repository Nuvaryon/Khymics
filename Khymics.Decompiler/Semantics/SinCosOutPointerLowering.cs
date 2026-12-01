using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// libc 的 <c>sincosf(x, &amp;s, &amp;c)</c> 就是两次写：往第一个指针写 sin(x)，往第二个写 cos(x)（clang 把相邻的 Mathf.Sin / Mathf.Cos 合成了这一次调用）。
/// 趁地址还是地址，把调用换成这两次写，之后就和源码里的 <c>c = Mathf.Cos(x); s = Mathf.Sin(x);</c> 没有区别：
/// 帧恢复给两格定型，宽读按字段拆，字段折叠认字段，指针指向哪里（帧上的标量、结构体字段、数组元素）都不用再逐个形状去认。
/// </summary>
public static class SinCosOutPointerLowering
{
    private static readonly TypeKey Math = new("mscorlib.dll", "System", "Math");
    private static readonly TypeKey MathF = new("mscorlib.dll", "System", "MathF");

    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!method.Blocks.Any(block => block.Statements.Any(statement => IsSinCos(statement) is not null)))
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var mentions = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .ToDictionary(group => group.Key, group => group.Count());
        var next = mentions.Keys.DefaultIfEmpty(0).Max() + 1;
        var changed = false;
        var blocks = method.Blocks.Select(block =>
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                // 结果还有人用就不是这个函数（它没有返回值）：target 在 All 里也算一次。
                if (IsSinCos(statement) is { } call
                    && (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } || mentions.GetValueOrDefault(target.Id) == 1)
                    && Operands(call, definitions) is var (sine, cosine, angle))
                {
                    var isDouble = call.Name == "call.sincos";
                    var bits = isDouble ? 64 : 32;
                    var width = isDouble ? 8 : 4;
                    var mathType = isDouble ? Math : MathF;
                    var evidence = statement.Evidence;
                    if (angle is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant))
                    {
                        var bound = new SemanticExpression.Local(next++, null, new TypeConstraint.Float(bits, evidence), evidence);
                        statements.Add(new SemanticStatement.Assign(bound, angle, evidence));
                        angle = bound;
                    }

                    foreach (var (name, pointer) in new[] { ("Cos", cosine), ("Sin", sine) })
                    {
                        var value = new SemanticExpression.Local(next++, null, new TypeConstraint.Float(bits, evidence), evidence);
                        statements.Add(new SemanticStatement.Assign(
                            value,
                            new SemanticExpression.Call(new MethodKey(mathType, name), name, null, [angle], CallDispatch.Direct, value.Type, evidence),
                            evidence));
                        // 把指针规整为 (帧基局部, 常量位移)，与常规 store.unknown(v, sp, off) 同形，
                        // 让 StackSlotForwarding / FrameVariableRecovery 直接看见相邻的两个槽。
                        ImmutableArray<SemanticExpression> storeArgs =
                            FrameAddresses.TryFlatten(pointer, definitions, null, chaseLoads: false, out var ptrRoot, out var ptrOffset)
                                ? ptrOffset == 0
                                    ? [value, ptrRoot]
                                    : [value, ptrRoot, new SemanticExpression.Constant(ptrOffset, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)]
                                : [value, pointer];
                        statements.Add(new SemanticStatement.StoreIntrinsic("store.unknown", storeArgs, evidence) { AccessWidth = width });
                    }

                    changed = true;
                    continue;
                }

                statements.Add(statement);
            }

            return block with { Statements = statements.ToImmutable() };
        }).ToList();
        return changed ? AccessPathFolding.WithBlocks(method, blocks) : method;
    }

    private static SemanticExpression.RuntimeIntrinsic? IsSinCos(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.sincos" or "call.sincosf" } call } => call,
            SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.sincos" or "call.sincosf" } call } => call,
            _ => null
        };

    /// <summary>实参表按调用约定列着活的寄存器：整数类的前两个是 x0、x1，浮点类的第一个是 s0。</summary>
    private static (SemanticExpression Sine, SemanticExpression Cosine, SemanticExpression Angle)? Operands(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var angle = call.Arguments.FirstOrDefault(argument => IsFloat(argument, definitions));
        var pointers = call.Arguments.Where(argument => !IsFloat(argument, definitions)).ToList();
        return angle is null || pointers.Count < 2 ? null : (pointers[0], pointers[1], angle);
    }

    private static bool IsFloat(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        expression.Type is TypeConstraint.Float
        || expression is SemanticExpression.Local { PreferredName: ['v', >= '0' and <= '9', ..] }
        || SemanticDefinitions.Deref(expression, definitions).Type is TypeConstraint.Float;
}
