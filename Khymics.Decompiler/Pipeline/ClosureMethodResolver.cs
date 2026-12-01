using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 按 usage 名找回闭包方法并分析出语义 IR。会话构造完管道之后再 <see cref="Attach"/>，
/// 避免构造期循环依赖。
/// </summary>
internal sealed class ClosureMethodResolver : IClosureMethodResolver
{
    private NativeDecompilerSession? _session;
    private readonly HashSet<ulong> _analyzing = [];
    private readonly Dictionary<string, SemanticMethod?> _cache = new(StringComparer.Ordinal);

    public void Attach(NativeDecompilerSession session) =>
        _session = session ?? throw new ArgumentNullException(nameof(session));

    /// <summary>正在分析的方法（script 名），最内层在栈顶：泛型宿主按它的实例挑闭包 / 状态机的那一份实例。</summary>
    private readonly Stack<string> _hosts = new();

    internal void EnterHost(string scriptName) => _hosts.Push(scriptName);

    internal void ExitHost() => _hosts.Pop();

    private static readonly bool s_trace =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_CLOSURE") == "1";

    private static void Trace(string message)
    {
        if (s_trace)
        {
            Console.Error.WriteLine("[closure] " + message);
        }
    }

    private readonly Dictionary<(ulong Address, string Return), SemanticMethod?> _natives = [];

    public SemanticMethod? ResolveNativeFunction(ulong address) => ResolveNativeFunction(address, null);

    public SemanticMethod? ResolveNativeFloatLanes(ulong address, int laneCount)
    {
        if (_session is null || laneCount is < 2 or > 4)
        {
            return null;
        }

        var key = (address, $"lanes:{laneCount}");
        if (_natives.TryGetValue(key, out var cached))
        {
            return cached;
        }

        if (!_analyzing.Add(address))
        {
            return null;
        }

        try
        {
            var semantic = _session.AnalyzeNativeFloatLanes(address, laneCount, _session.ActiveCancellation);
            _natives[key] = semantic;
            return semantic;
        }
        catch (Exception exception) when (exception is
            InvalidDataException
            or KeyNotFoundException
            or NotSupportedException
            or ArgumentException
            or InvalidOperationException
            or OverflowException
            or IndexOutOfRangeException
            or NullReferenceException
            or InvalidCastException
            or InsufficientExecutionStackException)
        {
            Trace($"原生多浮点函数 0x{address:X} ({laneCount} lanes) 分析失败：{exception.GetType().Name}: {exception.Message}");
            _natives[key] = null;
            return null;
        }
        finally
        {
            _analyzing.Remove(address);
        }
    }

    public SemanticMethod? ResolveNativeFunction(ulong address, TypeConstraint? returnType)
    {
        if (_session is null)
        {
            return null;
        }

        var key = (address, returnType is null ? "" : SemanticDump.Type(returnType));
        if (_natives.TryGetValue(key, out var cached))
        {
            return cached;
        }

        if (!_analyzing.Add(address))
        {
            return null;
        }

        try
        {
            var semantic = _session.AnalyzeNativeFunction(address, returnType, _session.ActiveCancellation);
            _natives[key] = semantic;
            return semantic;
        }
        catch (Exception exception) when (exception is
            InvalidDataException
            or KeyNotFoundException
            or NotSupportedException
            or ArgumentException
            or InvalidOperationException
            or OverflowException
            or IndexOutOfRangeException
            or NullReferenceException
            or InvalidCastException
            or InsufficientExecutionStackException)
        {
            Trace($"原生函数 0x{address:X} 分析失败：{exception.GetType().Name}: {exception.Message}");
            _natives[key] = null;
            return null;
        }
        finally
        {
            _analyzing.Remove(address);
        }
    }

    public SemanticMethod? ResolveClosure(string metadataMethodUsage, TypeKey enclosingType)
    {
        if (_session is null || string.IsNullOrWhiteSpace(metadataMethodUsage))
        {
            return null;
        }

        // 同一个 usage 名（命名空间 + 编译器类型名）可能在几个外层类型里各有一个（Benchmark01.<Start>d__10 与
        // Benchmark01_UGUI.<Start>d__10）：缓存要连外层类型一起作键，否则后来的宿主会拿到别人的 MoveNext。
        var instance = _hosts.TryPeek(out var host) ? Instantiation(host) : "";
        var cacheKey = metadataMethodUsage + "|" + enclosingType + "|" + instance;
        if (_cache.TryGetValue(cacheKey, out var cached))
        {
            return cached;
        }

        if (!FactDbVirtualDispatchResolver.TryParseUsageName(
                metadataMethodUsage,
                out _,
                out var fullName,
                out var methodName))
        {
            _cache[cacheKey] = null;
            return null;
        }

        var typeName = fullName.Contains('.', StringComparison.Ordinal)
            ? fullName[(fullName.LastIndexOf('.') + 1)..]
            : fullName;
        var ordinal = CompilerGeneratedNames.ClosureOrdinal(methodName);
        // 从状态机 / 显示类的 MoveNext 里解析闭包时，enclosing 是 d__ / <>c，
        // 真正的 b__ 在外层类型或 <>c 上。编译器类型名对不上就把 enclosing 拿掉。
        var enclosing = enclosingType.Name;
        if (DisplayClassLambdaFolding.IsStateMachineName(enclosing)
            || DisplayClassLambdaFolding.IsDisplayClassName(enclosing))
        {
            enclosing = null;
        }

        // usage 里的类型是全路径（`PlayerManager.<>c__DisplayClass25_0`），script 名就是 `全路径$$方法名`。
        // 先按整名精确对，别的类型里同号的显示类（`Foo.<>c__DisplayClass25_0$$<Bar>b__0`）就不会混进来；
        // 从状态机 MoveNext 里解析时 enclosing 被拿掉，只剩这一层能把它们分开。
        var exact = CompilerGeneratedNames.Normalize(fullName + "$$" + methodName);
        var matches = _session.Methods
            .Where(record => string.Equals(CompilerGeneratedNames.Normalize(record.Name), exact, StringComparison.Ordinal))
            .ToArray();
        // 泛型闭包 / 泛型局部函数：usage 带着全路径与元数（`Outer.<>c__DisplayClass32_1`2::<M>b__1`），
        // script 名里是实参表（`Outer.<>c__DisplayClass32_1<T1, T2>$$<M>b__1`）。按「去掉元数与实参表后的整名」
        // 精确对，别的类型里同号显示类（`Other.<>c__DisplayClass32_1$$<Other>b__1`）不会混进来。
        if (matches.Length != 1)
        {
            var fullDefinition = CompilerGeneratedNames.Normalize(
                StripArity(fullName) + "$$" + StripArity(methodName));
            var definitionMatches = _session.Methods
                .Where(record => string.Equals(
                    CompilerGeneratedNames.Normalize(WithoutInstantiation(record.Name)),
                    fullDefinition,
                    StringComparison.Ordinal))
                .ToArray();
            if (definitionMatches.Length > 0)
            {
                matches = definitionMatches;
            }
        }

        // 编译器类型嵌在宿主类型里：script 名是「宿主全名.编译器类型$$方法」，先按这个整名对。
        if (matches.Length == 0 && !string.IsNullOrEmpty(enclosing))
        {
            var nested = CompilerGeneratedNames.Normalize(
                EnclosingFullName(enclosingType) + "." + typeName + "$$" + methodName);
            var nestedMatches = _session.Methods
                .Where(record => string.Equals(CompilerGeneratedNames.Normalize(record.Name), nested, StringComparison.Ordinal))
                .ToArray();
            if (nestedMatches.Length == 1)
            {
                matches = nestedMatches;
            }
        }

        if (matches.Length == 0)
        {
            matches = _session.Methods
                .Where(record => MatchesClosure(record.Name, typeName, methodName, ordinal, enclosing))
                .ToArray();
        }

        if (matches.Length == 0)
        {
            matches = _session.Methods
                .Where(record => MatchesClosure(record.Name, typeName, methodName, ordinal, enclosing: null))
                .ToArray();
        }

        // 只有方法表的转储里编译器类型的 script 名不带外层类型（`<SpawnEnemySoldier>d__13$$MoveNext`）：两个宿主各有一个同名状态机时
        // 名字分不开。metadata 里嵌套类型记着外层类型，按入口地址找回方法定义，留下声明类型嵌在这个宿主里的那个。
        if (matches.Length > 1 && !string.IsNullOrEmpty(enclosing))
        {
            var hosted = matches
                .Where(record => _session.Adapters.EnclosingTypeOfMethodAt(record.Address) is { } outer
                    && TypeKey.SameDefinition(outer, enclosingType))
                .ToArray();
            if (hosted.Length == 1)
            {
                matches = hosted;
            }
        }

        // 同一个闭包 / 状态机的几份泛型实例（`<ReturnSelf>d__2<object>` 与 `<…__Il2CppFullySharedGenericType>`）：
        // Roslyn 把方法级类型参数搬到编译器生成的类型上，宿主实例的实参就是它的实参，按宿主挑那一份。
        if (matches.Length > 1
            && SameInstance([.. matches.Select(record => record.Name)], GenericDefinition(fullName, methodName), instance) is { } pick)
        {
            matches = [matches[pick]];
        }

        if (matches.Length != 1)
        {
            Trace($"闭包 {metadataMethodUsage} 匹配到 {matches.Length} 个方法，不解析：{string.Join(" | ", matches.Take(6).Select(record => record.Name))}；宿主实例 {instance}");
            _cache[cacheKey] = null;
            return null;
        }

        if (_analyzing.Contains(matches[0].Address))
        {
            // 正在分析中（递归）：这次给不出体，但不能把失败缓存住——外层分析完之后再问就能拿到。
            Trace($"闭包 {metadataMethodUsage} 正在分析中，暂不解析");
            return null;
        }

        _analyzing.Add(matches[0].Address);
        try
        {
            var semantic = _session.AnalyzeSemantic(matches[0].Address, _session.ActiveCancellation);
            // A semantic pass may legitimately return null while its input is
            // still being materialized (for example when a nested state-machine
            // query re-enters the host method).  Do not turn that transient
            // result into a permanent negative cache entry: a later pass can
            // resolve the same closure after the host's facts are available.
            // Deterministic lookup failures above are still cached, but only a
            // successful semantic body is reusable here.
            if (semantic is not null)
            {
                _cache[cacheKey] = semantic;
            }
            return semantic;
        }
        catch (Exception exception) when (
            exception is KeyNotFoundException
                or InvalidDataException
                or NotSupportedException
                or ArgumentException
                or OverflowException
                or IndexOutOfRangeException
                or NullReferenceException
                or InvalidCastException
                or InsufficientExecutionStackException)
        {
            Trace($"闭包 {metadataMethodUsage} 分析失败：{exception.GetType().Name}: {exception.Message}");
            // These failures are deterministic for this immutable session, so
            // remember the negative result and avoid repeating an expensive
            // semantic pass on every late closure stage.
            _cache[cacheKey] = null;
            return null;
        }
        catch (InvalidOperationException exception)
        {
            Trace($"闭包 {metadataMethodUsage} 分析暂不可用：{exception.Message}");
            // InvalidOperationException is also used by recursive lowering
            // while facts are still being materialized.  It is retryable and
            // must not poison this session's closure cache.
            return null;
        }
        finally
        {
            _analyzing.Remove(matches[0].Address);
        }
    }

    /// <summary>
    /// script 名里的泛型实参段，按出现顺序连起来：跟在标识符字符后面的 <c>&lt;…&gt;</c>（括号配平）。
    /// 编译器名里打头的 <c>&lt;Name&gt;</c>（<c>.&lt;ReturnSelf&gt;d__2</c>、<c>$$&lt;M&gt;b__0</c>）前面不是标识符字符，不算。
    /// </summary>
    internal static string Instantiation(string scriptName) => string.Concat(InstantiationSpans(scriptName).Select(span => scriptName[span.Start..span.End]));

    /// <summary>
    /// 候选里 usage 那个泛型方法（<paramref name="definition"/>，见 <see cref="GenericDefinition"/>）的几份实例：去掉实例段后
    /// 同一个全名、至少两份时，实例段与宿主相同的那一个的下标；不止一个或没有就是 null。
    /// 按名字的模糊匹配还会带进同类型里别的闭包，先按定义筛掉。
    /// </summary>
    internal static int? SameInstance(IReadOnlyList<string> names, string definition, string instance)
    {
        // 转储里的 script 名可能是规整过的（`__c__DisplayClass43_1`），usage 还是原样（`<>c__DisplayClass43_1`）。
        definition = CompilerGeneratedNames.Normalize(definition);
        var instances = names
            .Select((name, index) => (Name: name, Index: index))
            .Where(pair => CompilerGeneratedNames.Normalize(SimpleKey(WithoutInstantiation(pair.Name))) == definition)
            .ToArray();
        if (instances.Length == 1)
        {
            return instances[0].Index;
        }

        if (instances.Length < 2
            || instances.Select(pair => WithoutInstantiation(pair.Name)).Distinct(StringComparer.Ordinal).Count() != 1)
        {
            return null;
        }

        var hits = instances.Where(pair => Instantiation(pair.Name) == instance).ToArray();
        if (hits is [var hit])
        {
            return hit.Index;
        }

        // 非泛型宿主里的泛型局部函数 / 闭包（例如 `void M() { void Local<T>() { ... } }`）：
        // 宿主没有类型实参，局部函数本身既有共享引用实例（`<object>`）也有完全共享实例（`<__Il2CppFullySharedGenericType>`）。
        // 优先取纯引用共享实例（无 FGS 盒装/memcpy 协议噪声），其次取唯一的非 FGS 实例。
        if (string.IsNullOrEmpty(instance))
        {
            var objectShared = instances.Where(pair => IsPureObjectInstantiation(Instantiation(pair.Name))).ToArray();
            if (objectShared is [var sharedHit])
            {
                return sharedHit.Index;
            }

            var nonFgs = instances.Where(pair => !Instantiation(pair.Name).Contains("__Il2CppFullySharedGenericType", StringComparison.Ordinal)).ToArray();
            if (nonFgs is [var nonFgsHit])
            {
                return nonFgsHit.Index;
            }
        }

        return null;
    }

    private static string StripArity(string text) =>
        System.Text.RegularExpressions.Regex.Replace(text, @"`\d+", "");

    private static bool IsPureObjectInstantiation(string instantiation)
    {
        if (instantiation.Length < 3 || instantiation[0] != '<' || instantiation[^1] != '>')
        {
            return false;
        }

        foreach (var part in instantiation[1..^1].Split(','))
        {
            if (!string.Equals(part.Trim(), "object", StringComparison.Ordinal))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// usage 里的泛型定义（<c>Outer.&lt;&gt;c__DisplayClass15_0`1</c> 与 <c>&lt;M&gt;b__0`0</c>）：去掉元数标记，只留最内层类型名与方法名
    /// ——状态机的 usage 不带中间那层嵌套类型（<c>Outer.&lt;M&gt;d__2`1</c>，script 名里是 <c>Outer.Inner.&lt;M&gt;d__2&lt;object&gt;</c>）。
    /// </summary>
    internal static string GenericDefinition(string fullName, string methodName) =>
        SimpleKey(StripArity(fullName) + "$$" + StripArity(methodName));

    private static string SimpleKey(string scriptName)
    {
        var separator = scriptName.IndexOf("$$", StringComparison.Ordinal);
        var type = separator < 0 ? scriptName : scriptName[..separator];
        var method = separator < 0 ? "" : scriptName[separator..];
        return type[(type.LastIndexOf('.') + 1)..] + method;
    }

    private static string WithoutInstantiation(string scriptName)
    {
        var builder = new System.Text.StringBuilder(scriptName.Length);
        var next = 0;
        foreach (var (start, end) in InstantiationSpans(scriptName))
        {
            builder.Append(scriptName, next, start - next);
            next = end;
        }

        return builder.Append(scriptName, next, scriptName.Length - next).ToString();
    }

    private static IEnumerable<(int Start, int End)> InstantiationSpans(string scriptName)
    {
        for (var index = 1; index < scriptName.Length; index++)
        {
            if (scriptName[index] != '<'
                || !(char.IsLetterOrDigit(scriptName[index - 1]) || scriptName[index - 1] == '_'))
            {
                continue;
            }

            var depth = 0;
            var end = index;
            for (; end < scriptName.Length; end++)
            {
                depth += scriptName[end] switch { '<' => 1, '>' => -1, _ => 0 };
                if (depth == 0)
                {
                    break;
                }
            }

            if (end >= scriptName.Length)
            {
                yield break;
            }

            yield return (index, end + 1);
            index = end;
        }
    }

    /// <summary>宿主类型的全名（命名空间 + 名字，嵌套分隔符统一成点）。</summary>
    private static string EnclosingFullName(TypeKey type)
    {
        var name = type.Name.Replace('+', '.').Replace('/', '.');
        return string.IsNullOrEmpty(type.Namespace) ? name : type.Namespace + "." + name;
    }

    private static bool MatchesClosure(
        string scriptName,
        string typeName,
        string methodName,
        string ordinal,
        string? enclosing)
    {
        if (string.IsNullOrEmpty(scriptName))
        {
            return false;
        }

        var typeOk = HasTypeMarker(scriptName, typeName);
        if (!typeOk)
        {
            return false;
        }

        if (!string.IsNullOrEmpty(enclosing)
            && !CompilerGeneratedNames.ScriptMentionsEnclosing(scriptName, enclosing))
        {
            return false;
        }

        var marker = "$$" + methodName;
        if (scriptName.EndsWith(marker, StringComparison.Ordinal)
            || CompilerGeneratedNames.Normalize(scriptName)
                .EndsWith("$$" + CompilerGeneratedNames.Normalize(methodName), StringComparison.Ordinal))
        {
            return true;
        }

        return !string.IsNullOrEmpty(ordinal)
            && (scriptName.Contains("$$" + ordinal, StringComparison.Ordinal)
                || CompilerGeneratedNames.ContainsNormalized(scriptName, ordinal));
    }

    private static bool HasTypeMarker(string scriptName, string typeName) =>
        CompilerGeneratedNames.ScriptMentionsType(scriptName, typeName);
}
