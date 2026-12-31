using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Analysis.Origins;

/// <summary>
/// 调用指令的输入各在哪颗传参寄存器里。提升时调用把调用点上的传参寄存器按 <c>argument-registers</c>（<c>x0-x7,v0-v7,x8</c>）的顺序全列成输入，
/// 间接调用的目标寄存器跟在最后。「这一格是哪颗寄存器」看它在输入里的位置，不看值叫什么：<c>mov x0, x8</c> 被拷贝传播之后 x0 格里的值名叫 x8，
/// 那仍是 x0 传的实参，不是间接结果指针。
/// </summary>
public static class CallSlots
{
    /// <summary>各输入所在的寄存器名（间接目标那一格不算，长度到它为止）；输入个数与布局对不上（被裁过）为空。</summary>
    public static string[]? Registers(SsaOperation call)
    {
        if (call.Attributes?.GetValueOrDefault("argument-registers") is not { Length: > 0 } layout)
        {
            return null;
        }

        var names = new List<string>();
        foreach (var part in layout.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries))
        {
            var dash = part.IndexOf('-');
            if (dash < 0)
            {
                names.Add(part);
                continue;
            }

            var startText = part[..dash].Trim();
            var endText = part[(dash + 1)..].Trim();
            if (!TrySplitRegister(startText, out var startPrefix, out var from)
                || !TrySplitRegister(endText, out var endPrefix, out var to)
                || !string.Equals(startPrefix, endPrefix, StringComparison.OrdinalIgnoreCase)
                || from > to)
            {
                return null;
            }

            for (var register = from; register <= to; register++)
            {
                names.Add(string.Create(CultureInfo.InvariantCulture, $"{startPrefix}{register}"));
            }
        }

        return (TargetInput(call) ?? call.Inputs.Length) == names.Count ? [.. names] : null;
    }

    private static bool TrySplitRegister(string name, out string prefix, out int number)
    {
        prefix = string.Empty;
        number = 0;
        var digitIndex = 0;
        while (digitIndex < name.Length && !char.IsAsciiDigit(name[digitIndex]))
        {
            digitIndex++;
        }

        if (digitIndex == 0 || digitIndex >= name.Length)
        {
            return false;
        }

        prefix = name[..digitIndex];
        return int.TryParse(name.AsSpan(digitIndex), NumberStyles.None, CultureInfo.InvariantCulture, out number);
    }

    /// <summary>间接调用（<c>blr xn</c>）的目标在输入里的下标；直接调用为空。</summary>
    public static int? TargetInput(SsaOperation call) =>
        call.Attributes?.GetValueOrDefault("indirect") == "true"
        && call.Attributes.GetValueOrDefault("target-input-index") is { } text
        && int.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out var index)
        && index >= 0
        && index < call.Inputs.Length
            ? index
            : null;

    /// <summary>直接调用（<c>bl 地址</c>）的目标地址；间接调用、没记目标的为空。</summary>
    public static ulong? DirectTarget(SsaOperation call)
    {
        if (call.Attributes?.GetValueOrDefault("target") is not { Length: > 0 } text)
        {
            return null;
        }

        var digits = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? text[2..] : text;
        return ulong.TryParse(digits, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var target) && target != 0 ? target : null;
    }
}
