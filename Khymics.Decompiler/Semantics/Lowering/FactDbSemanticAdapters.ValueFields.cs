using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class FactDbSemanticAdapters : ITrivialConstructorLookup
{
    private readonly ConcurrentDictionary<(TypeKey Owner, int Arity), ImmutableArray<FieldKey>?> _trivialConstructors = new();
    private readonly AsyncLocal<ImmutableHashSet<(TypeKey Owner, int Arity)>> _verifyingConstructors = new();

    /// <summary>IL2CPP_TRACE_TRIVIAL_CTOR=1：平凡构造的认定现场（体提没提出来、写了哪些字段）。</summary>
    private static readonly bool TraceTrivialConstructors = Environment.GetEnvironmentVariable("IL2CPP_TRACE_TRIVIAL_CTOR") == "1";

    /// <inheritdoc cref="ITrivialConstructorLookup.TrivialConstructorFields"/>
    public ImmutableArray<FieldKey>? TrivialConstructorFields(TypeKey owner, int arity)
    {
        if (arity <= 0 || AccessorBodyLifter is not { } lift || IsValueType(owner) != true)
        {
            return null;
        }

        var key = (owner, arity);
        if (_trivialConstructors.TryGetValue(key, out var known))
        {
            return known;
        }

        // 提升构造器体时又问到同一个（不会发生在结构化之外，仍防一手）：这次不认、不缓存。
        var verifying = _verifyingConstructors.Value ?? ImmutableHashSet<(TypeKey Owner, int Arity)>.Empty;
        if (verifying.Contains(key))
        {
            return null;
        }

        _verifyingConstructors.Value = verifying.Add(key);
        try
        {
            ImmutableArray<FieldKey>? result = null;
            if (MatchUniqueType(owner) is { } type && UniqueConstructorToken(type, arity) is { } token)
            {
                SemanticMethod? body;
                try
                {
                    body = lift(new MethodKey(DefinitionKey(type), ".ctor", token));
                }
                catch (Exception exception) when (
                    exception is KeyNotFoundException
                        or InvalidDataException
                        or NotSupportedException
                        or InvalidOperationException)
                {
                    body = null;
                }

                if (body is not null && TrivialConstructorBodies.Fields(body, arity) is { } names)
                {
                    result = [.. names.Select(name => new FieldKey(owner, name))];
                }

                if (TraceTrivialConstructors)
                {
                    Console.Error.WriteLine($"[trivial-ctor] {owner} /{arity} 体={(body is null ? "无" : $"{body.Blocks.Count} 块")} 字段={(result is { } found ? string.Join(",", found.Select(field => field.Name)) : "-")}");
                    if (body is not null && result is null)
                    {
                        foreach (var statement in body.Blocks.SelectMany(block => block.Statements))
                        {
                            Console.Error.WriteLine($"[trivial-ctor]   {SemanticDump.Statement(statement)}");
                        }
                    }
                }
            }
            else if (TraceTrivialConstructors)
            {
                Console.Error.WriteLine($"[trivial-ctor] {owner} /{arity} 没有唯一的 {arity} 元构造（类型 {(MatchUniqueType(owner) is null ? "认不出" : "认得出")}）");
            }

            _trivialConstructors.TryAdd(key, result);
            return result;
        }
        finally
        {
            _verifyingConstructors.Value = verifying;
        }
    }

    /// <inheritdoc cref="IConstructorSignatureLookup.CanCallUniqueConstructorDirectly"/>
    public bool CanCallUniqueConstructorDirectly(TypeKey owner, int argumentCount, TypeKey context)
    {
        if (MatchUniqueType(owner) is not { } type || UniqueConstructorToken(type, argumentCount) is not { } token)
        {
            return false;
        }

        return CanCallDirectly(new MethodKey(DefinitionKey(type), ".ctor", token), context, receiverType: null);
    }

    /// <summary>类型里唯一一个 <paramref name="arity"/> 元实例构造器的 token；没有或有重载给 null。</summary>
    private uint? UniqueConstructorToken(TypeDefinition type, int arity)
    {
        uint? found = null;
        for (var index = type.Methods.Start; index < type.Methods.End; index++)
        {
            if (!_facts.Methods.TryGetValue(index, out var method)
                || method.Value.Name != ".ctor"
                || method.Value.IsStatic == true)
            {
                continue;
            }

            var count = !method.Value.ParameterTypeIndices.IsDefaultOrEmpty
                ? method.Value.ParameterTypeIndices.Length
                : method.Value.Parameters.Count;
            if (count != arity)
            {
                continue;
            }

            if (found is not null || method.Value.Token is not { } token)
            {
                return null;
            }

            found = token;
        }

        return found;
    }

    /// <inheritdoc cref="IInstanceFieldLookup.ValueTypeInstanceFields"/>
    public ImmutableArray<ValueTypeField>? ValueTypeInstanceFields(TypeKey owner, TypeKey? contextDeclaringType = null)
    {
        if (IsValueType(owner, contextDeclaringType) != true)
        {
            return null;
        }

        if (LooksGeneric(owner)
            && GenericValueLayout(owner, allowOpenTypeParameterAsReference: true) is { } genericLayout)
        {
            // GenericValueLayout 已经按未装箱口径（相对 0，含显式非零起点）产出，直接返回。
            var declaringKey = DeclaringTypeKey(genericLayout.Definition);
            return
            [
                .. genericLayout.Fields.Select(field => new ValueTypeField(
                    new FieldKey(declaringKey, field.Field.Name, field.Field.Token),
                    checked((int)field.Offset),
                    field.Type))
            ];
        }

        var fields = LayoutInstanceFields(owner, contextDeclaringType);
        if (fields.Count == 0)
        {
            return null;
        }

        // 绝不能盲目减 fields.Min(Offset)：对首字段从非零偏移开始的 [StructLayout(Explicit)] 结构体
        // （如 [FieldOffset(4)] int x; [FieldOffset(8)] int y;）会把 x/y 整体左移 4 字节！
        // 仅在表项按装箱口径（含 Il2CppObject 头，与 ValueTypeOffsetsAreBoxed 一致）存储时扣除对象头。
        var header = checked((int)ObjectHeaderBytes());
        var declaring = MatchUniqueType(owner)
            ?? (TypesMatching(owner, contextDeclaringType) is [var single] ? single : null)
            ?? (TypeDefinitionFor(owner) is { } nestedIndex && _facts.Types.TryGetValue(nestedIndex, out var nestedFact) ? nestedFact.Value : null);
        var origin = declaring is not null
            ? (ValueTypeOffsetsAreBoxed(declaring, header) ? header : 0)
            : (fields.All(field => field.Offset >= header) ? header : 0);
        return [.. fields.Select(field => new ValueTypeField(field.Binding.Key, field.Offset - origin, field.Binding.Type))];
    }

    /// <summary>
    /// 点分全名（<c>System.Collections.Generic.Dictionary</c>，不带 arity）对应的唯一类型定义自己声明的泛型形参个数，
    /// 即 metadata 名字上的反引号 arity（嵌套类型只记它新增的那几个）。不是类型或对不上唯一定义给 null。
    /// </summary>
    private readonly ConcurrentDictionary<(string Namespace, string Name, int Arguments), int[]?> _ownArityChains = new();

    /// <summary>
    /// 名字上没写元数的类型（<paramref name="ns"/> + <paramref name="name"/>，嵌套类型把外层放在命名空间位或名字里都行）带着 <paramref name="arguments"/> 个类型实参时，
    /// 它是哪个定义、从最外层到它自己每一层各声明了几个类型形参。同名而元数不同的兄弟（<c>UnityEventHandlerAsyncEnumerable</c> 与
    /// <c>UnityEventHandlerAsyncEnumerable`1</c>，各有一个同名的嵌套类型）光看名字分不出来，实参个数说得清：连同外层一共这么多个形参的才是它。
    /// 对不上唯一的定义、或各层加起来不是这个数时为 null。
    /// </summary>
    public int[]? OwnArityChain(string ns, string name, int arguments)
    {
        if (string.IsNullOrEmpty(name) || arguments <= 0)
        {
            return null;
        }

        var key = (ns ?? string.Empty, name, arguments);
        if (_ownArityChains.TryGetValue(key, out var known))
        {
            return known;
        }

        var placeholder = new TypeKey(string.Empty, "System", "Object");
        var owner = new TypeKey(string.Empty, ns ?? string.Empty, name, [.. Enumerable.Repeat(placeholder, arguments)]);
        int[]? chain = null;
        if (TypesMatching(owner, contextDeclaringType: null) is [var definition])
        {
            var levels = new List<int>();
            for (TypeDefinition? level = definition; level is not null && levels.Count < 8;)
            {
                var tick = level.Name.LastIndexOf('`');
                levels.Insert(0, tick >= 0 && int.TryParse(level.Name.AsSpan(tick + 1), out var own) ? own : 0);
                level = level.DeclaringTypeIndex is { } outer && _facts.Types.TryGetValue(outer, out var outerFact) ? outerFact.Value : null;
            }

            chain = levels.Sum() == arguments ? [.. levels] : null;
        }

        _ownArityChains.TryAdd(key, chain);
        return chain;
    }

    public int? OwnGenericArity(string fullName)
    {
        if (string.IsNullOrEmpty(fullName))
        {
            return null;
        }

        var dot = fullName.LastIndexOf('.');
        var owner = new TypeKey(string.Empty, dot < 0 ? string.Empty : fullName[..dot], dot < 0 ? fullName : fullName[(dot + 1)..]);
        var types = TypesMatching(owner, contextDeclaringType: null);
        if (types.Length == 1)
        {
            var name = types[0].Name;
            var tick = name.LastIndexOf('`');
            return tick < 0 ? 0 : int.TryParse(name.AsSpan(tick + 1), out var arity) ? arity : null;
        }

        // 普通类型的名字要带 arity 才对得上（Dictionary 对不上 Dictionary`2）：依次试，唯一对上的那个就是。
        if (types.Length == 0)
        {
            for (var arity = 1; arity <= 16; arity++)
            {
                if (TypesMatching(owner with { Name = owner.Name + "`" + arity }, contextDeclaringType: null).Length == 1)
                {
                    return arity;
                }
            }
        }

        return null;
    }
}
