using System.Collections.Immutable;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal readonly record struct InvokerOperandFacts(int Receiver, int Table, int? Result, int? Constraint = null)
{
    // A BLR target is separate from the argument registers. Recover the two
    // metadata lanes independently of expression order or SSA display names.
    internal static bool HasSlots(ImmutableArray<string> registers) =>
        !registers.IsDefaultOrEmpty && registers.Any(reg => reg is ['x', >= '0' and <= '7']);

    internal static int Unique(ImmutableArray<string> registers, string name)
    {
        int index = registers.IndexOf(name);
        return index >= 0 && registers.LastIndexOf(name) != index ? -2 : index;
    }

    // Constrained helpers insert a box buffer before the receiver. Both helpers
    // may omit an unused result. The normal invoker follows the runtime profile.
    public static bool TryBind(int count, ImmutableArray<string> registers, int method,
        bool identified, bool constrained, bool delegateInvoke, bool hasResult, bool unknownLayout,
        out InvokerOperandFacts slots)
    {
        slots = default;
        if (method < 0 || method >= count || constrained && delegateInvoke)
            return false;
        var helper = constrained || delegateInvoke;
        if ((helper || identified) && HasSlots(registers))
        {
            int firstOperand = Unique(registers, "x0");
            if (registers.Length != count || Unique(registers, "x1") != method
                || firstOperand == -2 || constrained && firstOperand < 0)
                return false;
            int receiver = Unique(registers, constrained ? "x3" : "x2");
            int table = Unique(registers, constrained ? "x4" : "x3");
            int result = helper || hasResult ? Unique(registers, constrained ? "x5" : "x4") : -1;
            if (receiver < 0 || table < 0 || result == -2
                || result == -1 && !helper && hasResult && !unknownLayout)
                return false;
            slots = new(receiver, table, result < 0 ? null : result, constrained ? firstOperand : null);
            return true;
        }

        if (helper)
        {
            int receiver = method + (constrained ? 2 : 1);
            if (receiver + 1 >= count)
                return false;
            slots = new(receiver, receiver + 1, receiver + 2 < count ? receiver + 2 : null, constrained ? 0 : null);
            return true;
        }

        bool resultPresent = hasResult && count >= method + 4;
        if (hasResult && !resultPresent && (!unknownLayout || count < 4))
            return false;
        int first = count - (resultPresent ? 3 : 2);
        if (first <= method)
            return false;
        slots = new(first, first + 1, resultPresent ? first + 2 : null);
        return true;

    }
}
