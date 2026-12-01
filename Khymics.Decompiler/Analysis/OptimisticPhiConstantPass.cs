using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis;

/// <summary>
/// 乐观的 φ 常量传播（Wegman–Zadeck 的 φ 规则，不剪不可达边）。普通常量折叠只认输入已经全是常量的运算，
/// 循环里转一圈回来的值永远起不了头：计数器加一又减一（<c>φ(0, (φ + 1) - 1)</c>）、各路分别写入同一个常量
/// （两个不同的常量值 <c>φ(0₁, 0₂)</c>），冗余 φ 消除也只认同一个值。
/// 这里沿 φ 与可折叠运算的依赖图求不动点：值先当「还没定下来」，φ 的输入里没定下来的不算、定下来的都等于同一个常量，
/// φ 就是那个常量；可折叠运算按 <see cref="ConstantFoldingPass.TryEvaluateWith"/> 在格上求值；别的定义、没有定义的值（入口活入、
/// 调用毁掉的寄存器）都是变化值。每个值只会下降两次，工作表按使用者传播。
/// 结论对每次执行都成立：对执行步数归纳，每个求出常量的值在它被定义时都等于那个常量（到达 φ 的那条边上的输入要么已定为同一常量，
/// 要么根本到不了——全由没定下来的值组成的环没有入口）。求出的常量 φ 照普通折叠的样子落成常量，下一轮折叠接着往下算。
/// IL2CPP 的 <c>ExceptionSupportStack</c> 计数（<c>m_Storage[m_count]</c> 的下标）在每处都是嵌套深度：PlayerLoopRunner.RunCore 里
/// 它经 w25 跨块转手、push 加一 pop 减一，以前一直是变量，按下标的帧访存定不了格。
/// </summary>
public sealed class OptimisticPhiConstantPass : ISsaPass
{
    public string Name => "optimistic-phi-constant";

    private static readonly bool Disabled = Environment.GetEnvironmentVariable("IL2CPP_NO_OPTIMISTIC_PHI") == "1";

    public bool Run(SsaPassContext context)
    {
        ArgumentNullException.ThrowIfNull(context);
        if (Disabled)
        {
            return false;
        }

        var phis = context.Method.Blocks.Values
            .SelectMany(block => block.Operations)
            .Where(operation => operation is { Opcode: MachineOpcode.Phi, Outputs.Length: 1, MemoryOutput: null, PhiInputs.Length: > 0 }
                && !context.Constants.ContainsKey(operation.Outputs[0]))
            .ToArray();
        if (phis.Length == 0)
        {
            return false;
        }

        var solved = Solve(context, phis.Select(operation => operation.Outputs[0]));
        var found = phis
            .Where(operation => solved.ContainsKey(operation.Outputs[0]))
            .ToDictionary(operation => operation.Outputs[0], operation => solved[operation.Outputs[0]]);
        if (found.Count == 0)
        {
            return false;
        }

        context.UpdateConstants(found);
        context.RewriteOperations((_, operation) =>
            operation.Opcode == MachineOpcode.Phi && operation.Outputs.Length == 1 && found.ContainsKey(operation.Outputs[0])
                ? SsaPassContext.FoldedConstant(operation)
                : operation);
        return true;
    }

    /// <summary>从 <paramref name="roots"/> 往回的依赖图上求格的不动点，返回定为常量的值。</summary>
    private static Dictionary<SsaValueId, ulong> Solve(SsaPassContext context, IEnumerable<SsaValueId> roots)
    {
        var definitions = new Dictionary<SsaValueId, SsaOperation>();
        foreach (var operation in context.Method.Blocks.Values.SelectMany(block => block.Operations))
        {
            foreach (var output in operation.Outputs)
            {
                definitions.TryAdd(output, operation);
            }
        }

        var known = context.Constants;
        var slice = new HashSet<SsaValueId>();
        var users = new Dictionary<SsaValueId, List<SsaValueId>>();
        var pending = new Stack<SsaValueId>(roots);
        while (pending.Count != 0)
        {
            var value = pending.Pop();
            if (!slice.Add(value) || known.ContainsKey(value) || !definitions.TryGetValue(value, out var definition))
            {
                continue;
            }

            foreach (var input in Inputs(definition))
            {
                if (!users.TryGetValue(input, out var list))
                {
                    users[input] = list = [];
                }

                list.Add(value);
                pending.Push(input);
            }
        }

        // 缺席 = 还没定下来；null = 变化值。
        var state = new Dictionary<SsaValueId, ulong?>();
        foreach (var value in slice)
        {
            if (known.TryGetValue(value, out var constant))
            {
                state[value] = constant;
            }
        }

        var work = new Queue<SsaValueId>(slice.Where(value => !known.ContainsKey(value)));
        var queued = new HashSet<SsaValueId>(work);
        while (work.TryDequeue(out var value))
        {
            queued.Remove(value);
            var (settled, next) = definitions.TryGetValue(value, out var definition)
                ? Evaluate(context, definition, state)
                : (true, null);
            if (!settled || state.TryGetValue(value, out var previous) && previous == next)
            {
                continue;
            }

            // 只往下走：未定 → 常量 → 变化值；常量改成另一个常量也是变化值。
            state[value] = state.ContainsKey(value) ? null : next;
            foreach (var user in users.GetValueOrDefault(value, []))
            {
                if (!known.ContainsKey(user) && !(state.TryGetValue(user, out var current) && current is null) && queued.Add(user))
                {
                    work.Enqueue(user);
                }
            }
        }

        return state
            .Where(pair => pair.Value is not null && !known.ContainsKey(pair.Key))
            .ToDictionary(pair => pair.Key, pair => pair.Value!.Value);
    }

    private static IEnumerable<SsaValueId> Inputs(SsaOperation operation) =>
        operation.Opcode == MachineOpcode.Phi
            ? operation.PhiInputs.Select(input => input.Value)
            : Evaluable(operation)
                ? operation.Inputs
                : [];

    private static bool Evaluable(SsaOperation operation) =>
        operation.Outputs.Length == 1
        && operation.MemoryOutput is null
        && ConstantFoldingPass.IsFoldable(operation.Opcode);

    /// <summary>(Settled=false) 还有输入没定下来；Value=null 是变化值。</summary>
    private static (bool Settled, ulong? Value) Evaluate(
        SsaPassContext context,
        SsaOperation operation,
        IReadOnlyDictionary<SsaValueId, ulong?> state)
    {
        if (operation.Opcode == MachineOpcode.Phi)
        {
            if (operation.MemoryOutput is not null)
            {
                return (true, null);
            }

            ulong? agreed = null;
            foreach (var input in operation.PhiInputs)
            {
                if (!state.TryGetValue(input.Value, out var value))
                {
                    continue;
                }

                if (value is null || agreed is not null && agreed != value)
                {
                    return (true, null);
                }

                agreed = value;
            }

            return agreed is null ? (false, null) : (true, agreed);
        }

        if (!Evaluable(operation))
        {
            return (true, null);
        }

        var inputs = new Dictionary<SsaValueId, ulong>();
        foreach (var input in operation.Inputs)
        {
            if (!state.TryGetValue(input, out var value))
            {
                return (false, null);
            }

            if (value is null)
            {
                return (true, null);
            }

            inputs[input] = value.Value;
        }

        return ConstantFoldingPass.TryEvaluateWith(context, operation, inputs, out var result)
            ? (true, result)
            : (true, null);
    }
}
