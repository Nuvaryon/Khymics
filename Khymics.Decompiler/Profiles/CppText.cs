using System.Text;

namespace Khymics.Decompiler.Profiles;

internal static class CppText
{
    public static string RemoveComments(string source)
    {
        var result = new StringBuilder(source.Length);
        var state = ScanState.Code;

        for (var index = 0; index < source.Length; index++)
        {
            var current = source[index];
            var next = index + 1 < source.Length ? source[index + 1] : '\0';

            if (state == ScanState.Code && current == '/' && next == '/')
            {
                result.Append("  ");
                index++;
                state = ScanState.LineComment;
            }
            else if (state == ScanState.Code && current == '/' && next == '*')
            {
                result.Append("  ");
                index++;
                state = ScanState.BlockComment;
            }
            else if (state == ScanState.LineComment)
            {
                result.Append(current is '\r' or '\n' ? current : ' ');
                if (current == '\n')
                {
                    state = ScanState.Code;
                }
            }
            else if (state == ScanState.BlockComment)
            {
                if (current == '*' && next == '/')
                {
                    result.Append("  ");
                    index++;
                    state = ScanState.Code;
                }
                else
                {
                    result.Append(current is '\r' or '\n' ? current : ' ');
                }
            }
            else
            {
                result.Append(current);
                UpdateLiteralState(current, next, ref state, ref index, result);
            }
        }

        return result.ToString();
    }

    public static int FindMatching(string source, int openIndex, char open, char close)
    {
        var depth = 0;
        var state = ScanState.Code;

        for (var index = openIndex; index < source.Length; index++)
        {
            var current = source[index];
            var next = index + 1 < source.Length ? source[index + 1] : '\0';
            if (state != ScanState.Code)
            {
                SkipLiteral(current, next, ref state, ref index);
                continue;
            }

            if (current == '"')
            {
                state = ScanState.String;
                continue;
            }

            if (current == '\'')
            {
                state = ScanState.Character;
                continue;
            }

            if (current == open)
            {
                depth++;
            }
            else if (current == close && --depth == 0)
            {
                return index;
            }
        }

        return -1;
    }

    /// <summary>
    /// 只留下 <c>__cplusplus</c> 条件里 C++ 那一侧。
    ///
    /// 这些头文件按 C 和 C++ 两套写同一个结构体：C++ 里继承 <c>Il2CppObject</c>，C 里改成一个
    /// 名叫 <c>obj</c> 的成员。两侧都收下来，画像里就会记上 C++ 编译时并不存在的成员名，
    /// 探针一取 <c>offsetof</c> 就编不过。探针是按 C++ 编的，取值口径必须跟它一致。
    ///
    /// 其余条件（<c>IL2CPP_*</c> 之类）照旧两侧都留：那些是编译选项，跟这里的取值口径无关，
    /// 少留一侧反而会漏掉字段。
    /// </summary>
    public static string SelectCplusplusBranches(string source)
    {
        ArgumentNullException.ThrowIfNull(source);
        var result = new StringBuilder(source.Length);
        var frames = new Stack<ConditionalFrame>();
        foreach (var line in source.Replace("\r\n", "\n", StringComparison.Ordinal).Split('\n'))
        {
            var text = line.TrimStart();
            if (text.StartsWith('#'))
            {
                if (TryOpen(text, out var frame))
                {
                    frames.Push(frame);
                }
                else if (IsDirective(text, "else") && frames.TryPop(out var opened))
                {
                    frames.Push(opened.Otherwise());
                }
                else if (IsDirective(text, "elif") && frames.TryPop(out var pending))
                {
                    // 前面已经取过一侧就不再取，否则按未跟踪处理（两侧都留）。
                    frames.Push(pending.Tracked ? pending.Otherwise() : pending);
                }
                else if (IsDirective(text, "endif"))
                {
                    frames.TryPop(out _);
                }
            }

            if (frames.All(frame => frame.Keeping))
            {
                result.AppendLine(line);
            }
        }

        return result.ToString();
    }

    private static bool TryOpen(string text, out ConditionalFrame frame)
    {
        frame = default;
        if (IsDirective(text, "ifdef") || IsDirective(text, "ifndef") || IsDirective(text, "if"))
        {
            var isIfndef = IsDirective(text, "ifndef");
            if (text.Contains("__cplusplus", StringComparison.Ordinal))
            {
                var negated = isIfndef || text.Contains("!defined", StringComparison.Ordinal);
                frame = new ConditionalFrame(true, !negated);
                return true;
            }

            // 标准 Unity ARM64/Android 运行时恒为非 Tiny（IL2CPP_TINY=0, RUNTIME_TINY=0）且小端（IL2CPP_BIG_ENDIAN=0）。
            // 不求值这些条件会把 #else 里的 Tiny/大端成员并进标准结构体，导致 Il2CppMulticastDelegate.delegates 错位 +32B、Il2CppDecimal 字节序颠倒。
            if (TryEvaluateStaticMacro(text, isIfndef, out var keeping))
            {
                frame = new ConditionalFrame(true, keeping);
                return true;
            }

            frame = new ConditionalFrame(false, true);
            return true;
        }

        return false;
    }

    private static bool TryEvaluateStaticMacro(string text, bool isIfndef, out bool keeping)
    {
        keeping = true;
        var expr = text.TrimStart();
        if (expr.StartsWith('#'))
        {
            expr = expr[1..].TrimStart();
        }

        var space = expr.IndexOfAny([' ', '\t', '(']);
        if (space < 0)
        {
            return false;
        }

        var cond = expr[space..].Trim();
        if (cond.Contains("IL2CPP_BYTE_ORDER", StringComparison.Ordinal))
        {
            if (cond.Contains("IL2CPP_BIG_ENDIAN", StringComparison.Ordinal))
            {
                keeping = cond.Contains("!=", StringComparison.Ordinal);
                return true;
            }

            if (cond.Contains("IL2CPP_LITTLE_ENDIAN", StringComparison.Ordinal))
            {
                keeping = !cond.Contains("!=", StringComparison.Ordinal);
                return true;
            }
        }

        if (cond is "IL2CPP_TINY" or "RUNTIME_TINY" or "defined(IL2CPP_TINY)" or "defined(RUNTIME_TINY)")
        {
            keeping = isIfndef;
            return true;
        }

        if (cond is "!IL2CPP_TINY" or "!RUNTIME_TINY" or "!defined(IL2CPP_TINY)" or "!defined(RUNTIME_TINY)"
            || cond.StartsWith("!IL2CPP_TINY ||", StringComparison.Ordinal)
            || cond.StartsWith("!RUNTIME_TINY ||", StringComparison.Ordinal))
        {
            keeping = true;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 这一行是不是 <c>#name</c> 指令。<c>#else</c> 后面可以什么都不跟，也可以跟注释，
    /// 但不能是 <c>#elseif</c> 那样接着字母。
    /// </summary>
    private static bool IsDirective(string text, string name)
    {
        if (text.Length == 0 || text[0] != '#')
        {
            return false;
        }

        var body = text.AsSpan(1).TrimStart();
        if (!body.StartsWith(name, StringComparison.Ordinal))
        {
            return false;
        }

        var rest = body[name.Length..];
        return rest.Length == 0 || !char.IsLetterOrDigit(rest[0]);
    }

    private readonly record struct ConditionalFrame(bool Tracked, bool Keeping)
    {
        public ConditionalFrame Otherwise() =>
            Tracked ? new(true, !Keeping) : new(false, true);
    }

    public static string RemoveDirectives(string source)
    {
        var result = new StringBuilder(source.Length);
        var continuing = false;
        foreach (var line in source.Replace("\r\n", "\n", StringComparison.Ordinal).Split('\n'))
        {
            var directive = continuing || line.TrimStart().StartsWith('#');
            if (!directive)
            {
                result.AppendLine(line);
            }

            continuing = directive && line.TrimEnd().EndsWith('\\');
        }

        return result.ToString();
    }

    private static void UpdateLiteralState(
        char current,
        char next,
        ref ScanState state,
        ref int index,
        StringBuilder result)
    {
        if (state == ScanState.Code && current == '"')
        {
            state = ScanState.String;
        }
        else if (state == ScanState.Code && current == '\'')
        {
            state = ScanState.Character;
        }
        else if (state is ScanState.String or ScanState.Character)
        {
            if (current == '\\' && next != '\0')
            {
                result.Append(next);
                index++;
            }
            else if ((state == ScanState.String && current == '"') ||
                     (state == ScanState.Character && current == '\''))
            {
                state = ScanState.Code;
            }
        }
    }

    private static void SkipLiteral(
        char current,
        char next,
        ref ScanState state,
        ref int index)
    {
        if (current == '\\' && next != '\0')
        {
            index++;
        }
        else if ((state == ScanState.String && current == '"') ||
                 (state == ScanState.Character && current == '\''))
        {
            state = ScanState.Code;
        }
    }

    private enum ScanState
    {
        Code,
        LineComment,
        BlockComment,
        String,
        Character
    }
}
