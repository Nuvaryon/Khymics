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
    public static string SelectCplusplusBranches(string source) =>
        SelectCplusplusBranches(source, targetMacros: null);

    public static string SelectCplusplusBranches(
        string source,
        IReadOnlyDictionary<string, long>? targetMacros)
    {
        ArgumentNullException.ThrowIfNull(source);
        var result = new StringBuilder(source.Length);
        var frames = new Stack<ConditionalFrame>();
        foreach (var line in source.Replace("\r\n", "\n", StringComparison.Ordinal).Split('\n'))
        {
            var text = line.TrimStart();
            if (text.StartsWith('#'))
            {
                if (TryOpen(text, targetMacros, out var frame))
                {
                    frames.Push(frame);
                }
                else if (IsDirective(text, "else") && frames.TryPop(out var opened))
                {
                    frames.Push(opened.Otherwise());
                }
                else if (IsDirective(text, "elif") && frames.TryPop(out var pending))
                {
                    if (!pending.Tracked)
                    {
                        frames.Push(pending);
                    }
                    else if (pending.Taken)
                    {
                        frames.Push(new ConditionalFrame(Tracked: true, Keeping: false, Taken: true));
                    }
                    else if (TryEvaluateCondition(text, isIfdef: false, isIfndef: false, targetMacros, out var keeping))
                    {
                        frames.Push(new ConditionalFrame(Tracked: true, Keeping: keeping, Taken: keeping));
                    }
                    else
                    {
                        frames.Push(new ConditionalFrame(Tracked: false, Keeping: true, Taken: false));
                    }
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

    private static bool TryOpen(
        string text,
        IReadOnlyDictionary<string, long>? targetMacros,
        out ConditionalFrame frame)
    {
        frame = default;
        var isIfdef = IsDirective(text, "ifdef");
        var isIfndef = IsDirective(text, "ifndef");
        if (isIfdef || isIfndef || IsDirective(text, "if"))
        {
            if (TryEvaluateCondition(text, isIfdef, isIfndef, targetMacros, out var keeping))
            {
                frame = new ConditionalFrame(Tracked: true, Keeping: keeping, Taken: keeping);
                return true;
            }

            frame = new ConditionalFrame(Tracked: false, Keeping: true, Taken: false);
            return true;
        }

        return false;
    }

    private static bool TryEvaluateCondition(
        string text,
        bool isIfdef,
        bool isIfndef,
        IReadOnlyDictionary<string, long>? targetMacros,
        out bool keeping)
    {
        keeping = true;
        if (text.Contains("__cplusplus", StringComparison.Ordinal)
            && (targetMacros is null || !targetMacros.ContainsKey("__cplusplus")))
        {
            var negated = isIfndef || text.Contains("!defined", StringComparison.Ordinal);
            keeping = !negated;
            return true;
        }

        if (targetMacros is not null
            && TryEvaluateTargetMacro(text, isIfdef, isIfndef, targetMacros, out keeping))
        {
            return true;
        }

        // 标准 Unity ARM64/Android 运行时恒为非 Tiny（IL2CPP_TINY=0, RUNTIME_TINY=0）且小端（IL2CPP_BIG_ENDIAN=0）。
        // 不求值这些条件会把 #else 里的 Tiny/大端成员并进标准结构体，导致 Il2CppMulticastDelegate.delegates 错位 +32B、Il2CppDecimal 字节序颠倒。
        return TryEvaluateStaticMacro(text, isIfndef, out keeping);
    }

    private static bool TryEvaluateTargetMacro(
        string text,
        bool isIfdef,
        bool isIfndef,
        IReadOnlyDictionary<string, long> targetMacros,
        out bool keeping)
    {
        keeping = true;
        var cond = ExtractDirectiveCondition(text);
        if (string.IsNullOrEmpty(cond))
        {
            return false;
        }

        if (isIfdef || isIfndef)
        {
            var name = TrimParentheses(cond);
            if (targetMacros.TryGetValue(name, out var val))
            {
                keeping = isIfndef ? val == 0 : val != 0;
                return true;
            }

            return false;
        }

        return TryEvaluateTargetExpression(cond, targetMacros, out keeping);
    }

    private static bool TryEvaluateTargetExpression(
        string expr,
        IReadOnlyDictionary<string, long> targetMacros,
        out bool result)
    {
        result = false;
        var parser = new TargetExprParser(expr.AsSpan(), targetMacros);
        if (!parser.TryParseOr(out var value))
        {
            return false;
        }

        parser.SkipWhitespace();
        if (!parser.IsAtEnd || value is not { } resolved)
        {
            return false;
        }

        result = resolved != 0;
        return true;
    }

    private ref struct TargetExprParser(
        ReadOnlySpan<char> source,
        IReadOnlyDictionary<string, long> targetMacros)
    {
        private readonly ReadOnlySpan<char> _source = source;
        private readonly IReadOnlyDictionary<string, long> _targetMacros = targetMacros;
        private int _pos = 0;

        public readonly bool IsAtEnd => _pos >= _source.Length;

        public void SkipWhitespace()
        {
            while (_pos < _source.Length && _source[_pos] is ' ' or '\t' or '\r')
            {
                _pos++;
            }
        }

        public bool TryParseOr(out long? value)
        {
            if (!TryParseAnd(out value))
            {
                return false;
            }

            while (Match("||"))
            {
                if (!TryParseAnd(out var rhs))
                {
                    return false;
                }

                if ((value is { } lhsVal && lhsVal != 0) || (rhs is { } rhsVal && rhsVal != 0))
                {
                    value = 1L;
                }
                else if (value is null || rhs is null)
                {
                    value = null;
                }
                else
                {
                    value = 0L;
                }
            }

            return true;
        }

        private bool TryParseAnd(out long? value)
        {
            if (!TryParseEquality(out value))
            {
                return false;
            }

            while (Match("&&"))
            {
                if (!TryParseEquality(out var rhs))
                {
                    return false;
                }

                if ((value is { } lhsVal && lhsVal == 0) || (rhs is { } rhsVal && rhsVal == 0))
                {
                    value = 0L;
                }
                else if (value is null || rhs is null)
                {
                    value = null;
                }
                else
                {
                    value = 1L;
                }
            }

            return true;
        }

        private bool TryParseEquality(out long? value)
        {
            if (!TryParseRelational(out value))
            {
                return false;
            }

            while (true)
            {
                bool isEq;
                if (Match("=="))
                {
                    isEq = true;
                }
                else if (Match("!="))
                {
                    isEq = false;
                }
                else
                {
                    return true;
                }

                if (!TryParseRelational(out var rhs))
                {
                    return false;
                }

                value = value is { } lhs && rhs is { } right
                    ? (isEq ? lhs == right : lhs != right) ? 1L : 0L
                    : null;
            }
        }

        private bool TryParseRelational(out long? value)
        {
            if (!TryParseShift(out value))
            {
                return false;
            }

            while (true)
            {
                int op;
                if (Match(">="))
                {
                    op = 0;
                }
                else if (Match("<="))
                {
                    op = 1;
                }
                else if (!Peek(">>") && Match(">"))
                {
                    op = 2;
                }
                else if (!Peek("<<") && Match("<"))
                {
                    op = 3;
                }
                else
                {
                    return true;
                }

                if (!TryParseShift(out var rhs))
                {
                    return false;
                }

                value = value is { } lhs && rhs is { } right
                    ? (op switch
                    {
                        0 => lhs >= right,
                        1 => lhs <= right,
                        2 => lhs > right,
                        _ => lhs < right
                    }) ? 1L : 0L
                    : null;
            }
        }

        private bool TryParseShift(out long? value)
        {
            if (!TryParseAdditive(out value))
            {
                return false;
            }

            while (true)
            {
                bool leftShift;
                if (Match("<<"))
                {
                    leftShift = true;
                }
                else if (Match(">>"))
                {
                    leftShift = false;
                }
                else
                {
                    return true;
                }

                if (!TryParseAdditive(out var rhs))
                {
                    return false;
                }

                value = value is { } lhs && rhs is { } right and >= 0 and < 64
                    ? leftShift ? unchecked(lhs << (int)right) : lhs >> (int)right
                    : null;
            }
        }

        private bool TryParseAdditive(out long? value)
        {
            if (!TryParseUnary(out value))
            {
                return false;
            }

            while (true)
            {
                bool isAdd;
                if (Match('+'))
                {
                    isAdd = true;
                }
                else if (Match('-'))
                {
                    isAdd = false;
                }
                else
                {
                    return true;
                }

                if (!TryParseUnary(out var rhs))
                {
                    return false;
                }

                value = value is { } lhs && rhs is { } right
                    ? isAdd ? unchecked(lhs + right) : unchecked(lhs - right)
                    : null;
            }
        }

        private bool TryParseUnary(out long? value)
        {
            SkipWhitespace();
            if (Match('!'))
            {
                if (!TryParseUnary(out var inner))
                {
                    value = null;
                    return false;
                }

                value = inner is { } v ? (v == 0 ? 1L : 0L) : null;
                return true;
            }

            if (Match('+'))
            {
                return TryParseUnary(out value);
            }

            if (Match('-'))
            {
                if (!TryParseUnary(out var inner))
                {
                    value = null;
                    return false;
                }

                value = inner is { } v ? unchecked(-v) : null;
                return true;
            }

            return TryParsePrimary(out value);
        }

        private bool TryParsePrimary(out long? value)
        {
            value = null;
            SkipWhitespace();
            if (_pos >= _source.Length)
            {
                return false;
            }

            if (Match('('))
            {
                if (!TryParseOr(out value))
                {
                    return false;
                }

                SkipWhitespace();
                return Match(')');
            }

            var ch = _source[_pos];
            if (IsIdentifierStart(ch))
            {
                var start = _pos;
                _pos++;
                while (_pos < _source.Length && IsIdentifierPart(_source[_pos]))
                {
                    _pos++;
                }

                var ident = _source[start.._pos];
                if (ident.Equals("defined", StringComparison.Ordinal))
                {
                    SkipWhitespace();
                    var hasParen = Match('(');
                    SkipWhitespace();
                    if (_pos >= _source.Length || !IsIdentifierStart(_source[_pos]))
                    {
                        return false;
                    }

                    var nameStart = _pos;
                    _pos++;
                    while (_pos < _source.Length && IsIdentifierPart(_source[_pos]))
                    {
                        _pos++;
                    }

                    var macroName = _source[nameStart.._pos].ToString();
                    if (hasParen)
                    {
                        SkipWhitespace();
                        if (!Match(')'))
                        {
                            return false;
                        }
                    }

                    value = _targetMacros.TryGetValue(macroName, out var defVal)
                        ? (defVal != 0 ? 1L : 0L)
                        : null;
                    return true;
                }

                SkipWhitespace();
                if (_pos < _source.Length && _source[_pos] == '(')
                {
                    // 函数式宏（如 IL2CPP_VERSION_AT_LEAST(...)）不做臆测，回退保守保留两侧。
                    return false;
                }

                value = _targetMacros.TryGetValue(ident.ToString(), out var macroVal)
                    ? macroVal
                    : null;
                return true;
            }

            if (ch is >= '0' and <= '9')
            {
                var start = _pos;
                _pos++;
                while (_pos < _source.Length && IsIdentifierPart(_source[_pos]))
                {
                    _pos++;
                }

                var token = _source[start.._pos].TrimEnd("uUlL");
                if (token.StartsWith("0x", StringComparison.OrdinalIgnoreCase))
                {
                    if (long.TryParse(
                        token[2..],
                        System.Globalization.NumberStyles.AllowHexSpecifier,
                        System.Globalization.CultureInfo.InvariantCulture,
                        out var hexVal))
                    {
                        value = hexVal;
                        return true;
                    }

                    return false;
                }

                if (long.TryParse(
                    token,
                    System.Globalization.NumberStyles.Integer,
                    System.Globalization.CultureInfo.InvariantCulture,
                    out var decVal))
                {
                    value = decVal;
                    return true;
                }

                return false;
            }

            return false;
        }

        private bool Match(char expected)
        {
            SkipWhitespace();
            if (_pos < _source.Length && _source[_pos] == expected)
            {
                _pos++;
                return true;
            }

            return false;
        }

        private bool Match(string expected)
        {
            SkipWhitespace();
            if (_pos + expected.Length <= _source.Length
                && _source.Slice(_pos, expected.Length).SequenceEqual(expected))
            {
                _pos += expected.Length;
                return true;
            }

            return false;
        }

        private readonly bool Peek(string expected)
        {
            var p = _pos;
            while (p < _source.Length && _source[p] is ' ' or '\t' or '\r')
            {
                p++;
            }

            return p + expected.Length <= _source.Length
                && _source.Slice(p, expected.Length).SequenceEqual(expected);
        }

        private static bool IsIdentifierStart(char c) =>
            c is (>= 'a' and <= 'z') or (>= 'A' and <= 'Z') or '_';

        private static bool IsIdentifierPart(char c) =>
            IsIdentifierStart(c) || c is >= '0' and <= '9';
    }

    private static string ExtractDirectiveCondition(string text)
    {
        var expr = text.TrimStart();
        if (expr.StartsWith('#'))
        {
            expr = expr[1..].TrimStart();
        }

        var space = expr.IndexOfAny([' ', '\t', '(']);
        if (space < 0)
        {
            return string.Empty;
        }

        var cond = expr[space..].Trim();
        var lineComment = cond.IndexOf("//", StringComparison.Ordinal);
        if (lineComment >= 0)
        {
            cond = cond[..lineComment].TrimEnd();
        }

        var blockComment = cond.IndexOf("/*", StringComparison.Ordinal);
        if (blockComment >= 0)
        {
            cond = cond[..blockComment].TrimEnd();
        }

        return cond;
    }

    private static string TrimParentheses(string text)
    {
        while (text.Length >= 2 && text[0] == '(' && text[^1] == ')')
        {
            var depth = 0;
            var wrapsAll = true;
            for (var i = 0; i < text.Length - 1; i++)
            {
                if (text[i] == '(') depth++;
                else if (text[i] == ')')
                {
                    depth--;
                    if (depth == 0)
                    {
                        wrapsAll = false;
                        break;
                    }
                }
            }

            if (!wrapsAll || depth != 1)
            {
                break;
            }

            text = text[1..^1].Trim();
        }

        return text;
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

    private readonly record struct ConditionalFrame(bool Tracked, bool Keeping, bool Taken)
    {
        public ConditionalFrame Otherwise() =>
            Tracked ? new(true, !Taken, true) : new(false, true, false);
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
