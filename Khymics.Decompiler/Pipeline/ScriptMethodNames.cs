using System.Collections.Immutable;
using Khymics.Decompiler.Benchmarking;
using Khymics.Decompiler.Metadata;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 转储里方法记录名的所有者统一成完整 Il2CppDumper 转储的写法 <c>命名空间.外层.内层$$方法</c>。
/// 只有方法表的转储（trench）里嵌套类型只写最内层的名字：<c>ActionMethodDelegate$$.ctor</c>、
/// <c>&lt;timeBeforeMortarHitting&gt;d__22$$MoveNext</c>、<c>Enumerator$$MoveNext</c>。引擎有好几处按记录名拆声明类型
/// （<see cref="ScriptMethodRecord.Method"/>）、按名字找闭包 / 状态机的方法，拆出来的 <c>("", "ActionMethodDelegate")</c>
/// 与 metadata 用法给的 <c>("LTDescr", "ActionMethodDelegate")</c> 对不上：委托构造合不成 <c>new</c>、lambda 折不回去；
/// 各个类里重名的 <c>&lt;Start&gt;d__5</c> 也分不开。按 (镜像, token) 从 metadata 取声明类型的嵌套链补全，各处看到的就是同一种名字。
/// </summary>
internal static class ScriptMethodNames
{
    /// <summary>
    /// 所有者正是 metadata 里嵌套声明类型的最内层名字、方法名也对得上的记录补全所有者（泛型实例的实参照抄在尾巴上，
    /// 完整转储也这么写：<c>IEnumeratorAwaitExtensions.&lt;&gt;c__DisplayClass12_0&lt;__Il2CppFullySharedGenericType&gt;$$…</c>）；
    /// 顶层类型、已经是完整写法的（四个完整转储）、token 对不上的都不动。
    /// </summary>
    public static ImmutableArray<ScriptMethodRecord> Qualify(ImmutableArray<ScriptMethodRecord> records, MetadataMemberModel model)
    {
        ArgumentNullException.ThrowIfNull(model);
        var methods = new Dictionary<(string Image, uint Token), int>();
        foreach (var image in model.Images)
        {
            for (var type = image.TypeStart; type < image.TypeStart + image.TypeCount && type < model.Types.Length; type++)
            {
                var range = model.Types[type].Methods;
                for (var method = range.Start; method < range.End && method < model.Methods.Length; method++)
                {
                    methods.TryAdd((StripDll(image.Name), model.Methods[method].Token), method);
                }
            }
        }

        var builder = ImmutableArray.CreateBuilder<ScriptMethodRecord>(records.Length);
        foreach (var record in records)
        {
            builder.Add(Qualified(record, model, methods));
        }

        return builder.MoveToImmutable();
    }

    private static ScriptMethodRecord Qualified(
        ScriptMethodRecord record,
        MetadataMemberModel model,
        Dictionary<(string Image, uint Token), int> methods)
    {
        var separator = record.Name.LastIndexOf("$$", StringComparison.Ordinal);
        if (separator <= 0
            || record.Token is not { } token
            || !methods.TryGetValue((StripDll(record.ImageName), token), out var index))
        {
            return record;
        }

        var method = model.Methods[index];
        var (owner, ownerArguments) = SplitArguments(record.Name[..separator]);
        var (name, methodArguments) = SplitArguments(record.Name[(separator + 2)..]);
        if (!string.Equals(name, method.Name, StringComparison.Ordinal)
            || !model.DeclaringTypes.ContainsKey(method.DeclaringTypeIndex)
            || model.TypeAt(method.DeclaringTypeIndex) is not { } declaring
            || !string.Equals(owner, declaring.Name, StringComparison.Ordinal)
                && !string.Equals(owner, Simple(declaring.Name), StringComparison.Ordinal))
        {
            return record;
        }

        return record with { Name = OwnerName(model, method.DeclaringTypeIndex) + ownerArguments + "$$" + name + methodArguments };
    }

    /// <summary>
    /// 名字尾巴上配对的那组 <c>&lt;实参&gt;</c> 切下来。<c>&lt;Start&gt;d__5</c>、<c>&lt;&gt;c</c> 这种尖括号是名字的一部分，
    /// 切完前面什么也不剩的（<c>&lt;Module&gt;</c>）也是。
    /// </summary>
    private static (string Name, string Arguments) SplitArguments(string printed)
    {
        if (!printed.EndsWith('>'))
        {
            return (printed, string.Empty);
        }

        var depth = 0;
        for (var index = printed.Length - 1; index > 0; index--)
        {
            depth += printed[index] switch { '>' => 1, '<' => -1, _ => 0 };
            if (depth == 0)
            {
                return (printed[..index], printed[index..]);
            }
        }

        return (printed, string.Empty);
    }

    /// <summary>Il2CppDumper 的所有者写法：外层逐层用点连起来、顶层前面是命名空间、去掉反引号元数。</summary>
    private static string OwnerName(MetadataMemberModel model, int type)
    {
        if (model.TypeAt(type) is not { } initial)
        {
            return string.Empty;
        }

        var segments = new List<string>(4);
        var visited = new HashSet<int>();
        var currentIndex = type;
        var current = initial;
        while (visited.Add(currentIndex) && segments.Count < 32)
        {
            if (model.DeclaringTypes.TryGetValue(currentIndex, out var outer)
                && outer != currentIndex
                && !visited.Contains(outer)
                && model.TypeAt(outer) is { } outerDef)
            {
                segments.Add(Simple(current.Name));
                currentIndex = outer;
                current = outerDef;
                continue;
            }

            var root = string.IsNullOrEmpty(current.Namespace)
                ? Simple(current.Name)
                : current.Namespace + "." + Simple(current.Name);
            segments.Add(root);
            segments.Reverse();
            return string.Join(".", segments);
        }

        segments.Add(string.IsNullOrEmpty(current.Namespace)
            ? Simple(current.Name)
            : current.Namespace + "." + Simple(current.Name));
        segments.Reverse();
        return string.Join(".", segments);
    }

    private static string Simple(string name) =>
        name.IndexOf('`', StringComparison.Ordinal) is var tick and >= 0 ? name[..tick] : name;

    private static string StripDll(string? name) =>
        name is not null && name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? name[..^4] : name ?? string.Empty;
}
