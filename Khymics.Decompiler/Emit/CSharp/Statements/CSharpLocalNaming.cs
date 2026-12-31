using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 给局部起名字。
///
/// 机器码里没有变量名，只有寄存器，所以直接写出来满屏都是 <c>x21</c>、<c>v0_v509</c>——读者
/// 得先在脑子里维护一张寄存器表才能读懂一段判断。名字恢复不了原名，但**能恢复来源**：
///
/// <list type="bullet">
/// <item>取自属性或字段的值，就用那个成员的名字（<c>_lastUpdateCrit</c> → <c>lastUpdateCrit</c>）；</item>
/// <item>out / ref 实参用被调方法的形参名（<c>GetPos(..., out pos)</c>），盖过按类型兜底的
/// <c>vector3</c>；</item>
/// <item>值来源说不出名字（算术、选择、普通调用）时看去向：存进哪个字段 / 属性就叫那个名字（<c>this.speed = x</c>），
/// 整个交给某个形参就叫形参名（<c>new Vector3(x, y, z)</c>、<c>FillRange(from, to, length)</c>）——形参名来自 metadata，就是源码里那个名字；</item>
/// <item>还没有就按类型起名，沿用反编译器读者早已熟悉的那套（<c>num</c>、<c>flag</c>、<c>text</c>、
/// 具体类型则是小驼峰的类型名）；</item>
/// <item><c>for</c> 的归纳变量就是 <c>i</c>、<c>j</c>、<c>k</c>。</item>
/// </list>
///
/// 名字只是可读性，不参与任何判断，所以起错了也不会改变语义——但起对了，一段代码就从
/// "寄存器流水账"变回"在讲一件事"。
/// </summary>
internal static class CSharpLocalNaming
{
    private static readonly string[] LoopNames = ["i", "j", "k", "l", "m", "n"];

    private sealed class NamingScope(
        HashSet<int> counters,
        Dictionary<int, string> elements,
        Dictionary<int, (bool Low, List<SemanticExpression> Candidates)> extremes,
        Dictionary<int, string> typeNouns,
        HashSet<int> sharedItems)
    {
        public HashSet<int> Counters { get; } = counters;
        public Dictionary<int, string> Elements { get; } = elements;
        public Dictionary<int, (bool Low, List<SemanticExpression> Candidates)> Extremes { get; } = extremes;
        public Dictionary<int, string> TypeNouns { get; } = typeNouns;
        public HashSet<int> SharedItems { get; } = sharedItems;
    }

    private static readonly AsyncLocal<NamingScope?> s_scope = new();

    private static HashSet<int>? counters => s_scope.Value?.Counters;
    private static Dictionary<int, string>? elements => s_scope.Value?.Elements;
    private static Dictionary<int, (bool Low, List<SemanticExpression> Candidates)>? extremes => s_scope.Value?.Extremes;
    private static Dictionary<int, string>? typeNouns => s_scope.Value?.TypeNouns;
    private static HashSet<int>? sharedItems => s_scope.Value?.SharedItems;

    /// <summary>按方法体的书写顺序给出每个局部的建议名，未定名的不出现在结果里。</summary>
    public static Dictionary<int, string> Suggest(
        StructuredStatement.Block body,
        IReadOnlyDictionary<int, TypeConstraint> localTypes,
        IParameterNameLookup? parameterNames = null)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(localTypes);
        var result = new Dictionary<int, string>();
        CollectOutNames(body, result, localTypes, parameterNames);
        var loops = 0;
        var pending = new Dictionary<int, TypeConstraint>();
        var savedScope = s_scope.Value;
        Dictionary<int, string> deferredNouns = [];
        var currentExtremes = Extremes(body);
        s_scope.Value = new NamingScope(
            [],
            [],
            currentExtremes,
            deferredNouns,
            SharedItems(body));
        try
        {
            Walk(body, result, pending, localTypes, ref loops);

            // 找极值的局部按它找的是什么起名（minDistance、minX）：候选的名字要等别的局部都起好。
            foreach (var (id, extreme) in currentExtremes)
            {
                if (!result.ContainsKey(id))
                {
                    result[id] = ExtremeName(extreme.Low, extreme.Candidates, result);
                }
            }
        }
        finally
        {
            s_scope.Value = savedScope;
        }

        // 来源说不出名字的局部：先看去向，都没有再按类型起名。
        var sinkById = new Dictionary<int, string>();
        foreach (var (id, name) in SinkNames(body, parameterNames))
        {
            sinkById.TryAdd(id, name);
            if (pending.ContainsKey(id) && !result.ContainsKey(id))
            {
                result[id] = name;
            }
        }

        // 去向也说不出：按它在体里扮演的角色起惯用名（下标、计数、累加、返回值）。
        foreach (var (id, name) in RoleNames(body, pending.Where(pair => !result.ContainsKey(pair.Key)).ToDictionary(), result))
        {
            result[id] = name;
        }

        foreach (var (id, type) in pending)
        {
            if (!result.ContainsKey(id) && (deferredNouns.TryGetValue(id, out var noun) ? noun : FromType(type, type)) is { } fallback)
            {
                result[id] = fallback;
            }
        }

        // out / ref 实参上就地声明的局部没有赋值语句，进不了上面的按类型兜底；形参名也查不到（同名同参数个数的重载）时
        // 同样按类型起名（`out RaycastHit raycastHit`），不留 `v3693` 这种编号。
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (node is not SemanticExpression.Call call)
            {
                continue;
            }

            for (var index = 0; index < call.Arguments.Length; index++)
            {
                if (UnwrapAddressOf(call.Arguments[index]) is SemanticExpression.Local local
                    && IsByRefSlot(call, index)
                    && !result.ContainsKey(local.Id)
                    && !HasUserName(local)
                    && FromType(Type(local, localTypes), local.Type) is { } fallback)
                {
                    result[local.Id] = fallback;
                }
            }
        }

        // 走到这里还是寄存器名（x8、v1446）的局部：上面每一路都没说出名字，优先用去向形参名，其次按类型起名。
        foreach (var local in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>())
        {
            if (!result.ContainsKey(local.Id)
                && local.PreferredName is { } register
                && !HasUserName(local)
                && IsMachineRegisterName(register))
            {
                result[local.Id] = sinkById.GetValueOrDefault(local.Id)
                    ?? FromType(Type(local, localTypes), local.Type)
                    ?? "obj";
            }
        }

        return result;
    }

    private static bool IsMachineRegisterName(string name) =>
        LooksLikeRegister(name);

    /// <summary>
    /// out / ref 局部优先用被调形参名。栈槽按类型起的 <c>vector3</c> 不是用户名，可以盖；
    /// <c>enter</c> 这种已经对上形参的名字留下。
    /// </summary>
    private static void CollectOutNames(
        StructuredStatement statement,
        Dictionary<int, string> result,
        IReadOnlyDictionary<int, TypeConstraint> localTypes,
        IParameterNameLookup? lookup)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                CollectOutNames(semantic.Statement, result, localTypes, lookup);
                foreach (var nested in NestedLambdaBodies.Of(semantic.Statement))
                {
                    CollectOutNames(nested, result, localTypes, lookup);
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectOutNames(child, result, localTypes, lookup);
                }

                break;
            case StructuredStatement.If conditional:
                CollectOutNames(conditional.Condition, result, localTypes, lookup);
                CollectOutNames(conditional.Then, result, localTypes, lookup);
                if (conditional.Else is { } alternative)
                {
                    CollectOutNames(alternative, result, localTypes, lookup);
                }

                break;
            case StructuredStatement.While loop:
                CollectOutNames(loop.Condition, result, localTypes, lookup);
                CollectOutNames(loop.Body, result, localTypes, lookup);
                break;
            case StructuredStatement.DoWhile loop:
                CollectOutNames(loop.Condition, result, localTypes, lookup);
                CollectOutNames(loop.Body, result, localTypes, lookup);
                break;
            case StructuredStatement.For loop:
                CollectOutNames(loop.Initializer, result, localTypes, lookup);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        CollectOutNames(extra, result, localTypes, lookup);
                    }
                }

                CollectOutNames(loop.Condition, result, localTypes, lookup);
                CollectOutNames(loop.Iterator, result, localTypes, lookup);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        CollectOutNames(extra, result, localTypes, lookup);
                    }
                }

                CollectOutNames(loop.Body, result, localTypes, lookup);
                break;
            case StructuredStatement.ForEach loop:
                CollectOutNames(loop.Collection, result, localTypes, lookup);
                CollectOutNames(loop.Body, result, localTypes, lookup);
                break;
            case StructuredStatement.Using scoped:
                CollectOutNames(scoped.Initializer, result, localTypes, lookup);
                CollectOutNames(scoped.Body, result, localTypes, lookup);
                break;
            case StructuredStatement.Switch selection:
                CollectOutNames(selection.Selector, result, localTypes, lookup);
                foreach (var item in selection.Cases)
                {
                    CollectOutNames(item.Body, result, localTypes, lookup);
                }

                CollectOutNames(selection.Default, result, localTypes, lookup);
                break;
            case StructuredStatement.Try guarded:
                CollectOutNames(guarded.Body, result, localTypes, lookup);
                CollectOutNames(guarded.Handler, result, localTypes, lookup);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Filter is { } filter)
                        {
                            CollectOutNames(filter, result, localTypes, lookup);
                        }

                        CollectOutNames(clause.Body, result, localTypes, lookup);
                    }
                }

                if (guarded.Finally is { } fin)
                {
                    CollectOutNames(fin, result, localTypes, lookup);
                }

                break;
        }
    }

    private static void CollectOutNames(
        SemanticStatement statement,
        Dictionary<int, string> result,
        IReadOnlyDictionary<int, TypeConstraint> localTypes,
        IParameterNameLookup? lookup)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            CollectOutNames(expression, result, localTypes, lookup);
        }
    }

    private static void CollectOutNames(
        SemanticExpression? expression,
        Dictionary<int, string> result,
        IReadOnlyDictionary<int, TypeConstraint> localTypes,
        IParameterNameLookup? lookup)
    {
        if (lookup is null || expression is null)
        {
            return;
        }

        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is not SemanticExpression.Call { Method: { } method } call
                || call.Arguments.IsDefaultOrEmpty
                || !lookup.TryGetNames(method, call.Arguments.Length, out var names))
            {
                continue;
            }

            var count = Math.Min(call.Arguments.Length, names.Length);
            if (!call.ParameterTypes.IsDefaultOrEmpty)
            {
                count = Math.Min(count, call.ParameterTypes.Length);
            }

            for (var index = 0; index < count; index++)
            {
                if (UnwrapAddressOf(call.Arguments[index]) is not SemanticExpression.Local local
                    || !IsByRefSlot(call, index)
                    || result.ContainsKey(local.Id)
                    || IsPlaceholderName(names[index])
                    || HasUserName(local)
                        && !IsTypeDerivedName(local.PreferredName, Type(local, localTypes)))
                {
                    continue;
                }

                if (FromMember(names[index]) is { } name)
                {
                    result[local.Id] = name;
                }
            }
        }
    }

    private static bool IsByRefSlot(SemanticExpression.Call call, int index) =>
        !call.ParameterTypes.IsDefaultOrEmpty
        && index < call.ParameterTypes.Length
        && call.ParameterTypes[index] is TypeConstraint.ManagedByRef byRef
        && byRef.Direction is ByRefDirection.Out or ByRefDirection.Ref;

    private static bool IsPlaceholderName(string? name)
    {
        if (string.IsNullOrWhiteSpace(name))
        {
            return true;
        }

        if (!name.StartsWith("arg", StringComparison.Ordinal) || name.Length < 4)
        {
            return false;
        }

        return name[3..].All(char.IsDigit);
    }

    private static bool IsTypeDerivedName(string? preferred, TypeConstraint type)
    {
        if (string.IsNullOrWhiteSpace(preferred))
        {
            return true;
        }

        if (FromType(type, type) is { } fromType
            && string.Equals(preferred, fromType, StringComparison.Ordinal))
        {
            return true;
        }

        var raw = type switch
        {
            TypeConstraint.ManagedValue { Type.Name: { } name } => name,
            TypeConstraint.ManagedReference { Type.Name: { } name } => name,
            _ => null
        };
        if (string.IsNullOrEmpty(raw))
        {
            // 基元按 BCL 名起的（帧变量按 out 实参类型 System.Double 起成 double）同样是按类型起的名。
            return PrimitiveBclName(type) is { } bcl
                && string.Equals(preferred, char.ToLowerInvariant(bcl[0]) + bcl[1..], StringComparison.Ordinal);
        }

        var camel = char.ToLowerInvariant(raw[0]) + raw[1..];
        return string.Equals(preferred, camel, StringComparison.Ordinal);
    }

    /// <summary>基元约束对应的 BCL 类型名（ECMA-335 内建类型）。</summary>
    private static string? PrimitiveBclName(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Float { Width: 32 } => "Single",
            TypeConstraint.Float { Width: 64 } => "Double",
            TypeConstraint.Integer { IsCharacter: true } => "Char",
            TypeConstraint.Integer { Width: 1 } => "Boolean",
            TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => "SByte",
            TypeConstraint.Integer { Width: 8 } => "Byte",
            TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned } => "UInt16",
            TypeConstraint.Integer { Width: 16 } => "Int16",
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => "UInt32",
            TypeConstraint.Integer { Width: 32 } => "Int32",
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => "UInt64",
            TypeConstraint.Integer { Width: 64 } => "Int64",
            _ => null
        };

    private static void Walk(
        StructuredStatement statement,
        Dictionary<int, string> result,
        Dictionary<int, TypeConstraint> pending,
        IReadOnlyDictionary<int, TypeConstraint> localTypes,
        ref int loops)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                if (semantic.Statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                    && !result.ContainsKey(target.Id)
                    && !HasUserName(target))
                {
                    // 找极值的局部：换进来的候选不是它的名字（`if (d < m) m = d` 的 m 不是 d），Walk 之后按候选起；它的拷贝跟着挂起。
                    if (extremes?.ContainsKey(target.Id) == true)
                    {
                        pending.TryAdd(target.Id, Type(target, localTypes));
                    }
                    else
                    {
                        Name(target, assign.Value, result, pending, localTypes);
                        if (result.TryGetValue(target.Id, out var given) && ElementOf(assign.Value, result) == given)
                        {
                            elements?.TryAdd(target.Id, given);
                        }
                    }
                }
                // 两臂各从一个集合取（`d = a ? upgradeDatas[i] : repeatUpgradeDatas[j]` 的两次赋值）：按其中一个集合起名会误导，作废。
                else if (semantic.Statement is SemanticStatement.Assign { Target: SemanticExpression.Local again, Value: var other }
                    && elements?.TryGetValue(again.Id, out var collected) == true
                    && ElementOf(other, result) != collected)
                {
                    elements.Remove(again.Id);
                    result.Remove(again.Id);
                    pending.TryAdd(again.Id, Type(again, localTypes));
                }

                foreach (var nested in NestedLambdaBodies.Of(semantic.Statement))
                {
                    Walk(nested, result, pending, localTypes, ref loops);
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    Walk(child, result, pending, localTypes, ref loops);
                }

                break;
            case StructuredStatement.If conditional:
                Walk(conditional.Then, result, pending, localTypes, ref loops);
                if (conditional.Else is { } alternative)
                {
                    Walk(alternative, result, pending, localTypes, ref loops);
                }

                break;
            case StructuredStatement.While loop:
                Walk(loop.Body, result, pending, localTypes, ref loops);
                break;
            case StructuredStatement.DoWhile loop:
                Walk(loop.Body, result, pending, localTypes, ref loops);
                break;
            case StructuredStatement.For loop:
                // 归纳变量是整个循环的主角，名字按惯例给，比它的初值来源更好读。
                if (loop.Initializer.Target is SemanticExpression.Local induction
                    && !result.ContainsKey(induction.Id))
                {
                    result[induction.Id] = loops < LoopNames.Length
                        ? LoopNames[loops]
                        : $"i{loops}";
                    counters?.Add(induction.Id);
                    loops++;
                }

                Walk(loop.Body, result, pending, localTypes, ref loops);
                break;
            case StructuredStatement.ForEach loop:
                // foreach 的循环变量：集合名是复数时取单数（`foreach (var ceiling in ceilings)`），否则按元素类型起名（`item` 兜底），寄存器名不算。
                if (loop.Item is { } element
                    && (!result.TryGetValue(element.Id, out var existing) || LooksLikeRegister(existing)))
                {
                    var typed = ElementName(element, localTypes);
                    result[element.Id] = sharedItems?.Contains(element.Id) != true
                        && PluralCollectionElement(loop.Collection, result) is { } single
                        && !CSharpNames.IsKeyword(single)
                        && !Truncates(single, typed)
                            ? single
                            : typed;
                }

                Walk(loop.Body, result, pending, localTypes, ref loops);
                break;
            case StructuredStatement.Using scoped:
                // 资源局部的名字和普通赋值一样从初值 / 类型来（`fileStream = File.OpenWrite(...)`）。
                if (!result.ContainsKey(scoped.Resource.Id)
                    && !HasUserName(scoped.Resource))
                {
                    Name(scoped.Resource, scoped.Initializer, result, pending, localTypes);
                }

                Walk(scoped.Body, result, pending, localTypes, ref loops);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    Walk(item.Body, result, pending, localTypes, ref loops);
                }

                Walk(selection.Default, result, pending, localTypes, ref loops);
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is { } caught)
                {
                    result.TryAdd(caught.Id, CatchName(caught));
                }

                Walk(guarded.Body, result, pending, localTypes, ref loops);
                Walk(guarded.Handler, result, pending, localTypes, ref loops);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is { } clauseEx)
                        {
                            result.TryAdd(clauseEx.Id, CatchName(clauseEx));
                        }

                        Walk(clause.Body, result, pending, localTypes, ref loops);
                    }
                }

                if (guarded.Finally is { } fin)
                {
                    Walk(fin, result, pending, localTypes, ref loops);
                }

                break;
        }
    }

    private static bool LooksLikeRegister(string name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var parts = name.Split('_', StringSplitOptions.RemoveEmptyEntries);
        return parts.Length > 0
            && parts.All(part =>
                part.Length >= 2
                && part[0] is 'x' or 'w' or 'v' or 'd' or 's' or 'q' or 'r'
                && part.Skip(1).All(char.IsDigit));
    }

    /// <summary>元素类型的首字母小写名（<c>Transform</c> → <c>transform</c>）；类型不明就叫 <c>item</c>。</summary>
    private static string ElementName(SemanticExpression.Local element, IReadOnlyDictionary<int, TypeConstraint> localTypes)
    {
        var type = localTypes.TryGetValue(element.Id, out var unified) ? unified : element.Type;
        var key = type switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue managed => managed.Type,
            TypeConstraint.Enum enumeration => enumeration.Type,
            _ => (TypeKey?)null
        };
        if (key is not { Name.Length: > 0 } typed
            || typed.Name is "Object" or "String" or "Int32" or "Single" or "Boolean"
            || typed.Name.Contains('`')
            || typed.Name.Contains('<'))
        {
            return "item";
        }

        return Camel(typed.Name);
    }

    private static string CatchName(SemanticExpression.Local local) =>
        !string.IsNullOrWhiteSpace(local.PreferredName)
        && !IsRegisterLike(local.PreferredName)
            ? local.PreferredName
            : "e";

    /// <summary>
    /// 状态机 / 显示类折回来的局部已经带着用户名（形参名、<c>enumerator</c>）。
    /// 按类型再起 <c>action</c> / <c>num</c> 会把来源盖掉。降层的占位名（<c>load_result</c>、栈槽 <c>stack:sp:-96:8</c>）不是用户名，按用法起。
    /// </summary>
    private static SemanticExpression UnwrapAddressOf(SemanticExpression expression)
    {
        while (expression is SemanticExpression.AddressOf addr)
        {
            expression = addr.Target;
        }

        return expression;
    }

    private static bool HasUserName(SemanticExpression.Local local)
    {
        var name = local.PreferredName;
        if (string.IsNullOrWhiteSpace(name)
            || !(char.IsLetter(name[0]) || name[0] == '_')
            || !name.All(c => char.IsLetterOrDigit(c) || c == '_')
            || IsRegisterLike(name)
            || LooksLikeRegister(name)
            || IdentityCopyFolding.IsPlaceholderName(name)
            || !name.Any(char.IsLetter))
        {
            return false;
        }

        if (name.Length >= 3)
        {
            return true;
        }

        return local.Evidence.Items.Any(item =>
            item.RuleId == "semantic.user-name"
            || (local.SsaIdentity == 0 && item.SourceKind == EvidenceSourceKind.Metadata));
    }

    private static bool IsRegisterLike(string name)
    {
        // nzcv：条件码局部在比较处收成布尔之后带着标志寄存器的名字（ConditionCodeFolding）。
        if (name is "num" or "flag" or "text" or "array" or "sp" or "fp" or "lr" or "wsp" or "nzcv" or "pc" or "xzr" or "wzr")
        {
            return true;
        }

        if (name.Length >= 2
            && name[0] is 'x' or 'w' or 'v' or 'r'
            && name.Skip(1).All(char.IsDigit))
        {
            return true;
        }

        var generated = name.TrimEnd('0', '1', '2', '3', '4', '5', '6', '7', '8', '9');
        return generated is "num" or "flag" or "text";
    }

    private static TypeConstraint Type(
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, TypeConstraint> localTypes) =>
        localTypes.TryGetValue(local.Id, out var unified) ? unified : local.Type;

    /// <summary>
    /// 一个局部该叫什么：先看它的值是从哪儿来的（<see cref="TryName"/>）。来源只说得出类型（算术、选择、普通调用）时先挂起，
    /// 等后面的赋值或去向（<see cref="SinkNames"/>）给名字，都没有再按类型起。
    /// </summary>
    private static void Name(
        SemanticExpression.Local target,
        SemanticExpression value,
        Dictionary<int, string> result,
        Dictionary<int, TypeConstraint> pending,
        IReadOnlyDictionary<int, TypeConstraint> localTypes)
    {
        if (!TryName(value, Type(target, localTypes), result, pending, out var name))
        {
            pending.TryAdd(target.Id, Type(target, localTypes));
            if (TypeOnlyNoun(value, Type(target, localTypes)) is { } noun)
            {
                typeNouns?.TryAdd(target.Id, noun);
            }

            return;
        }

        if (name is not null)
        {
            result[target.Id] = name;
        }
    }

    /// <summary>
    /// 值的来源给出的名字。返回 false：来源只说得出类型（交给去向 / 类型兜底；挂起的局部的拷贝也一样）；返回 true 而名字为 null：
    /// 关于这个值什么都不知道（未解出的值、体里没有定义的局部的拷贝），保留原有的名字。
    /// 数值转换（<c>(int)x</c>、<c>op_Implicit</c>）不改值的来源，看穿它：<c>int maxUpgradeLvl = Instance.maxUpgradeLvl</c>
    /// （ObscuredInt 隐式转成 int）。
    /// </summary>
    private static bool TryName(
        SemanticExpression value,
        TypeConstraint declared,
        Dictionary<int, string> named,
        IReadOnlyDictionary<int, TypeConstraint> pending,
        out string? name)
    {
        switch (value)
        {
            case SemanticExpression.Field field:
                name = FromMember(field.Key.Name);
                return true;
            // 数学函数算出的量（人写 `float sin = Mathf.Sin(a)`、`float dist = Vector3.Distance(…)`、`Quaternion rot = Quaternion.Euler(…)`）。
            case SemanticExpression.Call call when MathQuantity(call, named) is { } quantity:
                name = quantity;
                return true;
            // 数组 / 列表元素的拷贝按集合名取单数（`Vector3 vertex = vertices[i]`、`int floatID = _floatIDs[k]`）。
            case SemanticExpression.ArrayElement element when ElementName(element.Array, named) is { } single:
                name = single;
                return true;
            case SemanticExpression.Call { Method.Name: "get_Item", Receiver: { } list, Arguments: [_] } when ElementName(list, named) is { } single:
                name = single;
                return true;
            case SemanticExpression.Call { Method: { } method } when Property(method.Name) is { } property:
                name = FromMember(property);
                return true;
            case SemanticExpression.Call { Method: { } method, DisplayName: var display, Arguments: [var converted] }
                when IsConversion(method.Name) || IsConversion(display):
                return TryName(converted, declared, named, pending, out name);
            case SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "float_convert" or "truncate" or "zero_extend" or "sign_extend" } unary:
                return TryName(unary.Operand, declared, named, pending, out name);
            // 宾语只是结果的类型（Mirror 的 `ReadVector3(reader)`、`ReadByte()`、`ReadInt()`）：说的和按类型兜底一样，
            // 让去向先起（`boneSyncData.position = x` 的 position），不叫 vector3 / @byte。
            case SemanticExpression.Call { Method: { } method } call
                when CSharpNames.OpenGenericArity(method) == 0
                    && Noun(method.Name) is { } noun
                    && !NamesItsType(noun, call.Type, declared):
                name = noun;
                return true;
            case SemanticExpression.NewObject creation:
                name = FromType(creation.Type, declared);
                return true;
            // 拷贝：这个值是什么，问它的来源。来源还挂着（算术的值，名字要等去向）就跟着挂起；
            // 来源在体里没有定义（关于它什么都不知道）就别硬起一个。
            // 循环计数器的 i / j / k 说的是第几层循环，不是这个值是什么：拷贝不继承（MeshUtility.Area 的 `num = i` 继承了 i，
            // 计数器自己就只好叫 i2），交给去向 / 类型。
            case SemanticExpression.Local source when counters?.Contains(source.Id) == true:
                name = null;
                return false;
            case SemanticExpression.Local source:
                name = named.GetValueOrDefault(source.Id);
                return name is not null || !pending.ContainsKey(source.Id);
            case SemanticExpression.Parameter { Index: >= 0 } parameter:
                name = FromMember(parameter.Name);
                return true;
            // 值本身没解出来时，关于这个局部我们其实什么都不知道，原有的名字（多为寄存器名）
            // 至少还标出了它在机器码里的位置，别用一个凭空的类型名盖掉。
            case SemanticExpression.Unknown:
                name = null;
                return true;
            // 一臂是常数的选择（`c ? 1f / sum : 0f`、`gunData == null ? 0 : gunData.ammoClip`）：常数是退路，值是什么看另一臂
            // （两臂都是常数时看到的还是常数，照样挂起）。两臂都不是常数的说不出是哪个。
            case SemanticExpression.RuntimeIntrinsic { Name: var select, Arguments: [_, var first, var second] }
                when SemanticSubstitution.IsSelect(select) && (first is SemanticExpression.Constant || second is SemanticExpression.Constant):
                return TryName(first is SemanticExpression.Constant ? second : first, declared, named, pending, out name);
            // 夹在界里的值（`Math.Max(3, radialSides)`、`Mathf.Clamp(iterations, 1, n)`）还是被夹的那个量，只是不越界：照它起名。
            // 被夹的是有名字的读时取名字的最后一个词（`int sides = Math.Max(3, radialSides)`，人这样写，也不与那个字段 / 形参同名），
            // 名字只有一个词时说不出别的（`Math.Max(1, segments)` 叫 segments 就与形参撞了），挂起；被夹的是算出来的量时照它的来源起。
            case SemanticExpression.Call call when Bounded(call) is { } bounded:
                if (OperandName(bounded, named) is { } operand)
                {
                    name = LastWord(operand);
                    return name is not null;
                }

                return TryName(bounded, declared, named, pending, out name);
            // 平方和是长度的平方（人写 `float distSq = dx * dx + dy * dy`、`float lenSq = v.x * v.x + …`，Unity 的 sqrMagnitude）：
            // 每项是两点之差的平方时是距离的平方。
            case SemanticExpression.Binary when SumOfSquares(value, named) is { } differences:
                name = SquaredLength(differences);
                return true;
            case SemanticExpression.Binary or SemanticExpression.Call when DerivedName(value, named) is { } derived:
                name = derived;
                return true;
            default:
                name = null;
                return false;
        }
    }

    private static bool IsConversion(string? name) =>
        name is "op_Implicit" or "op_Explicit";

    /// <summary>
    /// 夹住的值：<c>Mathf</c> / <c>Math</c> / <c>MathF</c> 的 <c>Max</c> / <c>Min</c> 一边是常数时的另一边（下 / 上界是常数），<c>Clamp(value, min, max)</c> 的 value。
    /// 不是这样的调用时为 null。
    /// </summary>
    private static SemanticExpression? Bounded(SemanticExpression.Call call) =>
        call switch
        {
            { Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" } or { Namespace: "System", Name: "Math" or "MathF" }, Name: "Max" or "Min" }, Arguments: [var left, var right] }
                when left is SemanticExpression.Constant || right is SemanticExpression.Constant =>
                left is SemanticExpression.Constant ? right : left,
            { Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" } or { Namespace: "System", Name: "Math" or "MathF" }, Name: "Clamp" }, Arguments: [var clamped, _, _] } => clamped,
            _ => null
        };

    /// <summary>小驼峰名字的最后一个词（<c>radialSides</c> → sides、<c>cullingBoundsExtent</c> → extent）；只有一个词或末词不到两个字符时为 null。</summary>
    private static string? LastWord(string name)
    {
        var start = name.Length - 1;
        while (start > 0 && !char.IsUpper(name[start]))
        {
            start--;
        }

        return start > 0 && name.Length - start >= 2 ? Camel(name[start..]) : null;
    }

    /// <summary>
    /// 取值类方法的宾语（<c>GetSmallestTimer()</c> → <c>smallestTimer</c>、<c>CalculateDamage()</c> → <c>damage</c>）。
    /// 泛型方法（<c>GetComponent&lt;Rigidbody&gt;</c>）的宾语是类型实参，不在这里取，交给类型兜底：方法键带元数或已带实参都算
    /// （只有方法表的转储里，按 registration 合成的泛型实例只带实参、元数是 0）。
    /// </summary>
    private static string? Noun(string method)
    {
        foreach (var verb in NounVerbs)
        {
            if (method.Length > verb.Length
                && method.StartsWith(verb, StringComparison.Ordinal)
                && char.IsUpper(method[verb.Length]))
            {
                return FromMember(method[verb.Length..]);
            }
        }

        return null;
    }

    private static readonly string[] NounVerbs = ["Get", "Find", "Create", "Load", "Read", "Calculate", "Calc", "Compute"];

    /// <summary>
    /// 取值方法的宾语就是结果类型的名字：类型名本身（不分大小写：Int / Float / Bool 就是关键字 int / float / bool），
    /// 或关键字类型的 CLR 名（Int32 / Single / Boolean…）。
    /// </summary>
    private static bool NamesItsType(string noun, TypeConstraint type, TypeConstraint declared)
    {
        var rendered = CSharpTypeRenderer.RenderName(type is TypeConstraint.Unknown or TypeConstraint.Conflict ? declared : type);
        return string.Equals(noun, Tail(rendered), StringComparison.OrdinalIgnoreCase)
            || ClrNames.TryGetValue(rendered, out var clr) && string.Equals(noun, clr, StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>值是一次宾语只说出结果类型的取值调用（看穿数值转换）时的那个宾语。</summary>
    private static string? TypeOnlyNoun(SemanticExpression value, TypeConstraint declared)
    {
        while (value is SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "float_convert" or "truncate" or "zero_extend" or "sign_extend" } unary)
        {
            value = unary.Operand;
        }

        return value is SemanticExpression.Call { Method: { } method } call
            && CSharpNames.OpenGenericArity(method) == 0
            && Noun(method.Name) is { } noun
            && NamesItsType(noun, call.Type, declared)
                ? noun
                : null;
    }

    private static readonly Dictionary<string, string> ClrNames = new(StringComparer.Ordinal)
    {
        ["bool"] = "Boolean",
        ["short"] = "Int16",
        ["ushort"] = "UInt16",
        ["int"] = "Int32",
        ["uint"] = "UInt32",
        ["long"] = "Int64",
        ["ulong"] = "UInt64",
        ["float"] = "Single"
    };

    /// <summary>
    /// 把局部整个交出去的去向给的名字（按书写顺序，先认存进字段的）：赋给字段（<c>this.speed = x</c>）、属性 setter、
    /// 调用 / 构造的实参（metadata 里的形参名；局部函数的形参名在同一方法体里它的声明上）、对象初始化器的成员。
    /// 只认整个局部本身，不认它参与运算的那种（<c>Foo(x * 2)</c> 的形参说的是乘积）。
    /// </summary>
    private static IEnumerable<(int Local, string Name)> SinkNames(StructuredStatement.Block body, IParameterNameLookup? lookup)
    {
        var localFunctions = LocalFunctionParameters(body);
        foreach (var statement in StructuredStatements(body))
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Field field, Value: SemanticExpression.Local stored }
                }
                && FromMember(field.Key.Name) is { } member)
            {
                yield return (stored.Id, member);
            }
        }

        foreach (var node in StructuredExpressionWalk.All(body))
        {
            switch (node)
            {
                case SemanticExpression.Call { Method: { } setter, Arguments: [SemanticExpression.Local value] }
                    when setter.Name.StartsWith("set_", StringComparison.Ordinal) && setter.Name.Length > 4:
                    if (FromMember(setter.Name[4..]) is { } property)
                    {
                        yield return (value.Id, property);
                    }

                    break;
                // 三角函数的实参是角（弧度）：形参名只叫 f / d，说不出它是什么（人写 `float angle = …; Mathf.Sin(angle)`）。
                case SemanticExpression.Call
                {
                    Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" } or { Namespace: "System", Name: "Math" or "MathF" }, Name: "Sin" or "Cos" or "Tan" },
                    Arguments: [SemanticExpression.Local angle]
                }:
                    yield return (angle.Id, "angle");
                    break;
                // 运算符的形参（x / y、left / right、a / b）说的是位置，不是实参是什么（`text != null` 是 op_Inequality(x, y)）。
                case SemanticExpression.Call { Method: { } method } call
                    when lookup is not null && !call.Arguments.IsDefaultOrEmpty && !method.Name.StartsWith("op_", StringComparison.Ordinal):
                    foreach (var pair in ArgumentNames(lookup, method, call.Arguments))
                    {
                        yield return pair;
                    }

                    break;
                // 局部函数的调用没有 MethodKey（见 CallDispatch.LocalFunction），按名字对上声明。
                case SemanticExpression.Call { Dispatch: CallDispatch.LocalFunction, DisplayName: var name } call
                    when localFunctions.TryGetValue(name, out var parameters):
                    foreach (var pair in ArgumentNames(parameters, call.Arguments))
                    {
                        yield return pair;
                    }

                    break;
                case SemanticExpression.NewObject { Members.IsDefaultOrEmpty: false } initialized:
                    for (var index = 0; index < initialized.Members.Length && index < initialized.Arguments.Length; index++)
                    {
                        if (initialized.Arguments[index] is SemanticExpression.Local local && FromMember(initialized.Members[index].Name) is { } memberName)
                        {
                            yield return (local.Id, memberName);
                        }
                    }

                    break;
                case SemanticExpression.NewObject created when lookup is not null && !created.Arguments.IsDefaultOrEmpty:
                    foreach (var pair in ArgumentNames(lookup, new MethodKey(created.ObjectType, ".ctor"), created.Arguments))
                    {
                        yield return pair;
                    }

                    break;
            }
        }
    }

    private static IEnumerable<(int Local, string Name)> ArgumentNames(IParameterNameLookup lookup, MethodKey method, ImmutableArray<SemanticExpression> arguments) =>
        lookup.TryGetNames(method, arguments.Length, out var names) ? ArgumentNames(names, arguments) : [];

    private static IEnumerable<(int Local, string Name)> ArgumentNames(ImmutableArray<string> names, ImmutableArray<SemanticExpression> arguments)
    {
        var positional = PositionalSeries(names);
        for (var index = 0; index < arguments.Length && index < names.Length; index++)
        {
            if (UnwrapAddressOf(arguments[index]) is SemanticExpression.Local local
                && !positional.Contains(names[index])
                && IsDescriptiveParameterName(names[index])
                && FromMember(names[index]) is { } name)
            {
                yield return (local.Id, name);
            }
        }
    }

    /// <summary>
    /// 能当局部名的形参名：<c>arg0</c> 一类占位、<c>value</c> / <c>obj</c> 这类通名不算；单字母只认坐标分量（<c>x</c> / <c>y</c> / <c>z</c> / <c>w</c>）
    /// 与插值参数 <c>t</c>（<c>Mathf.Lerp(a, b, t)</c>、<c>SmoothStep(from, to, t)</c> 的惯用名）。
    /// </summary>
    private static bool IsDescriptiveParameterName(string? name) =>
        !IsPlaceholderName(name)
        // lhs / rhs 是运算符与对称函数（Vector3.Cross、Dot、Max）的惯用操作数名，说的是位置不是值。
        && name is not ("value" or "obj" or "o" or "arg" or "args" or "lhs" or "rhs")
        && (name!.Length >= 2 || name is "x" or "y" or "z" or "w" or "t");

    /// <summary>方法体里声明的局部函数（<c>local.function:Name</c> 语句的 lambda）各形参的名字。</summary>
    private static Dictionary<string, ImmutableArray<string>> LocalFunctionParameters(StructuredStatement.Block body)
    {
        var result = new Dictionary<string, ImmutableArray<string>>(StringComparer.Ordinal);
        foreach (var statement in StructuredStatements(body))
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [SemanticExpression.Lambda declared] }
                    }
                }
                && name.StartsWith(CSharpStatementEmitter.LocalFunctionPrefix, StringComparison.Ordinal))
            {
                result.TryAdd(name[CSharpStatementEmitter.LocalFunctionPrefix.Length..], [.. declared.Parameters.Select(parameter => parameter.Name)]);
            }
        }

        return result;
    }

    /// <summary>
    /// 同一个词干加编号的一组形参（<c>Concat(str0, str1, str2)</c>、<c>Combine(value1, value2)</c>）：名字只说第几个，不说实参是什么。
    /// </summary>
    private static HashSet<string> PositionalSeries(ImmutableArray<string> names)
    {
        static string Stem(string? name) => name is null ? string.Empty : name.TrimEnd("0123456789".ToCharArray());
        return names
            .Where(name => !string.IsNullOrEmpty(name) && char.IsDigit(name[^1]) && Stem(name).Length > 0)
            .GroupBy(Stem, StringComparer.Ordinal)
            .Where(group => group.Count() >= 2)
            .SelectMany(group => group)
            .ToHashSet(StringComparer.Ordinal);
    }

    private static IEnumerable<StructuredStatement> StructuredStatements(StructuredStatement statement)
    {
        yield return statement;
        IEnumerable<StructuredStatement> children = statement switch
        {
            StructuredStatement.Block block => block.Statements,
            StructuredStatement.If conditional => conditional.Else is null ? [conditional.Then] : [conditional.Then, conditional.Else],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Using scoped => [scoped.Body],
            StructuredStatement.Switch selection => selection.Cases.Select(item => (StructuredStatement)item.Body).Append(selection.Default),
            StructuredStatement.Try guarded =>
                [guarded.Body, .. guarded.AllCatches().Select(c => c.Body), .. guarded.EffectiveFinally is { } fin ? new[] { fin } : []],
            _ => []
        };
        foreach (var child in children.SelectMany(StructuredStatements))
        {
            yield return child;
        }
    }

    /// <summary>
    /// 数学函数的结果是什么量（只认 <c>Mathf</c> / <c>Math</c> / <c>MathF</c> / 向量 / 四元数这几个声明类型，按公开 API 的语义）：
    /// 正弦、余弦、正切；反三角函数与 <c>Angle</c> / <c>SignedAngle</c> / <c>DeltaAngle</c> 是角；<c>Distance</c>、<c>Dot</c>（与自身点积是长度的平方）、<c>Cross</c>；
    /// <c>Clamp01</c> / <c>InverseLerp</c> 给的是 [0, 1] 里的插值参数 t；<c>PerlinNoise</c>；规范化的向量是方向；
    /// 平方和开方是长度（每项都是差的平方时是距离）；四元数的构造、插值、求逆与相乘是旋转；四元数乘坐标轴（<c>rotation * Vector3.right</c>）是那根轴。
    /// 第一个分量的减法（<c>a - b</c>）是两点之差。别的（Max / Min / Abs / Lerp …）说不出是什么量，交给去向与类型。
    /// </summary>
    private static string? MathQuantity(SemanticExpression.Call call, IReadOnlyDictionary<int, string> named)
    {
        if (call.Method is not { DeclaringType: { Namespace: "UnityEngine" or "System" } owner } method
            || owner.Name is not ("Mathf" or "Math" or "MathF" or "Vector2" or "Vector3" or "Vector4" or "Quaternion"))
        {
            return null;
        }

        return method.Name switch
        {
            "Sin" => "sin",
            "Cos" => "cos",
            "Tan" => "tan",
            "Asin" or "Acos" or "Atan" or "Atan2" or "Angle" or "SignedAngle" or "DeltaAngle" => "angle",
            "Distance" => "distance",
            "Dot" => SumOfSquares(call, named) is { } differences ? SquaredLength(differences) : "dot",
            "Cross" => "cross",
            "Clamp01" or "InverseLerp" => "t",
            "PerlinNoise" => "noise",
            "Normalize" or "get_normalized" => "direction",
            "Sqrt" when call.Arguments is [var squared] && SumOfSquares(squared, named) is { } differences => differences ? "distance" : "length",
            "Euler" or "AngleAxis" or "LookRotation" or "FromToRotation" or "RotateTowards" or "Inverse" or "Slerp" or "SlerpUnclamped"
                or "Lerp" or "LerpUnclamped" when owner.Name == "Quaternion" => "rotation",
            "op_Multiply" when owner.Name == "Quaternion" && call.Arguments is [_, var second] =>
                second.Type is TypeConstraint.ManagedValue { Type.Name: "Quaternion" } ? "rotation" : Axis(second),
            "op_Subtraction" when owner.Name is "Vector2" or "Vector3" => "delta",
            _ => null
        };
    }

    /// <summary>
    /// 平方和（<c>x * x + y * y [+ z * z]</c>，或向量与自身的点积）：是的话返回每项是不是差的平方（<c>(a.x - b.x)²</c>、<c>dx * dx</c>，距离）；不是平方和时为 null。
    /// </summary>
    private static bool? SumOfSquares(SemanticExpression expression, IReadOnlyDictionary<int, string> named)
    {
        var terms = new List<SemanticExpression>();
        void Flatten(SemanticExpression node)
        {
            if (node is SemanticExpression.Binary { Operator: "+f" or "+" } sum)
            {
                Flatten(sum.Left);
                Flatten(sum.Right);
            }
            else
            {
                terms.Add(node);
            }
        }

        if (expression is SemanticExpression.Call { Method.Name: "Dot", Arguments: [var left, var right] }
            && StructuralEquality.Equal(left, right))
        {
            return IsDifference(left, named);
        }

        Flatten(expression);
        if (terms.Count < 2
            || !terms.All(term => term is SemanticExpression.Binary { Operator: "*f" or "*" } product
                && StructuralEquality.Equal(product.Left, product.Right)))
        {
            return null;
        }

        return terms.All(term => IsDifference(((SemanticExpression.Binary)term).Left, named));
    }

    private static string SquaredLength(bool differences) => differences ? "sqrDistance" : "sqrLength";

    /// <summary>两点之差：减法，或已按分量差起名的局部（<see cref="DerivedName"/> 给的 dx / dy / dz / dw）。</summary>
    private static bool IsDifference(SemanticExpression expression, IReadOnlyDictionary<int, string> named) =>
        expression is SemanticExpression.Binary { Operator: "-f" or "-" }
            or SemanticExpression.Call { Method.Name: "op_Subtraction" }
        || expression is SemanticExpression.Local local && named.GetValueOrDefault(local.Id) is "dx" or "dy" or "dz" or "dw";

    /// <summary>静态坐标轴（<c>Vector3.forward</c> 一类）的名字。</summary>
    private static string? Axis(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            Receiver: null,
            Method: { DeclaringType.Name: "Vector3" or "Vector2", Name: "get_forward" or "get_back" or "get_right" or "get_left" or "get_up" or "get_down" } axis
        }
            ? axis.Name[4..]
            : null;

    /// <summary>
    /// 惯用的派生量叫法（按 test_game 四个游戏的源码里人对这些形状起的名字定）：<c>x * 0.5f</c>、<c>x / 2</c> → half + 名（halfWidth）；
    /// <c>1f / x</c> → inv + 名；<c>Abs(x)</c> → abs + 名（<c>Mathf.Abs(p.y)</c> → absY）；同一分量之差 <c>a.x - b.x</c> → dx / dy / dz；
    /// 引用非空 <c>x != null</c>（含 <c>x != null &amp;&amp; x.Count &gt; 0</c>）→ has + 名；<c>xs.Length - 1</c>、<c>xs.Count - 1</c> → last；
    /// 时钟减起点 <c>Time.time - t0</c> → elapsed；单实参的缓动函数 <c>EaseInOutCubic(x)</c> → t。带名字的几条，运算数自己说不出名字（<see cref="OperandName"/>）时不起。
    /// </summary>
    private static string? DerivedName(SemanticExpression value, IReadOnlyDictionary<int, string> named)
    {
        switch (value)
        {
            case SemanticExpression.Binary { Operator: "*f" } product when IsNumber(product.Left, 0.5) || IsNumber(product.Right, 0.5):
                return Prefixed("half", OperandName(IsNumber(product.Right, 0.5) ? product.Left : product.Right, named));
            case SemanticExpression.Binary { Operator: "/f" or "/" } quotient when IsNumber(quotient.Right, 2):
                return Prefixed("half", OperandName(quotient.Left, named));
            case SemanticExpression.Binary { Operator: "/f" } quotient when IsNumber(quotient.Left, 1):
                return Prefixed("inv", OperandName(quotient.Right, named));
            case SemanticExpression.Binary { Operator: "-f" or "-" } difference when Component(difference.Left) is { } axis && Component(difference.Right) == axis:
                return "d" + axis;
            case SemanticExpression.Binary { Operator: "-f" } difference when IsClock(difference.Left):
                return "elapsed";
            case SemanticExpression.Binary { Operator: "-" } difference when IsNumber(difference.Right, 1) && CountOf(difference.Left) is not null:
                return "last";
            // 缓动函数（Penner 一族的惯用名 `EaseInOutCubic(t)`、`EaseOutBack(t)`）把插值参数映射成缓动后的插值参数，人照样叫 t；
            // 三个实参的版本（`EaseOutBack(start, end, value)`）给的是区间里的值，不是 t。
            case SemanticExpression.Call { Method.Name: var easing, Arguments: [_] }
                when easing.StartsWith("EaseIn", StringComparison.Ordinal) || easing.StartsWith("EaseOut", StringComparison.Ordinal):
                return "t";
            case SemanticExpression.Call
            {
                Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" } or { Namespace: "System", Name: "Math" or "MathF" }, Name: "Abs" },
                Arguments: [var magnitude]
            }:
                return Prefixed("abs", OperandName(magnitude, named));
            default:
                return NonNull(value) is { } tested ? Prefixed("has", OperandName(tested, named)) : null;
        }
    }

    /// <summary>
    /// 运算数自己的名字：字段、属性、形参、已起好名字的局部（循环计数器的 i / j 说的是第几层循环，不算），看穿数值转换；
    /// 寄存器式的通名（num、flag）不算。说不出时为 null。
    /// </summary>
    private static string? OperandName(SemanticExpression operand, IReadOnlyDictionary<int, string> named)
    {
        var name = operand switch
        {
            SemanticExpression.Field field => FromMember(field.Key.Name),
            SemanticExpression.Call { Method: { } getter, Arguments.IsDefaultOrEmpty: true } when Property(getter.Name) is { } property => FromMember(property),
            SemanticExpression.Parameter { Index: >= 0 } parameter => FromMember(parameter.Name),
            SemanticExpression.Local local when counters?.Contains(local.Id) != true =>
                named.GetValueOrDefault(local.Id) ?? (HasUserName(local) ? local.PreferredName : null),
            SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "float_convert" or "truncate" or "zero_extend" or "sign_extend" } unary =>
                OperandName(unary.Operand, named),
            _ => null
        };
        return name is null || IsRegisterLike(name) ? null : name;
    }

    private static string? Prefixed(string prefix, string? name) =>
        name is null ? null : prefix + char.ToUpperInvariant(name[0]) + name[1..];

    private static bool IsNumber(SemanticExpression expression, double number) =>
        expression is SemanticExpression.Constant { Value: { } raw }
        && (raw is float single && single == number
            || raw is double wide && wide == number
            || SemanticConstants.TryInt64(raw, out var integer) && integer == number);

    /// <summary>坐标分量的读（<c>p.x</c>、<c>rect.y</c>）是哪一维；不是时为 null。</summary>
    private static string? Component(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Field { Receiver: not null, Key.Name: var axis } when axis is "x" or "y" or "z" or "w" => axis,
        SemanticExpression.Call { Receiver: not null, Method.Name: var getter, Arguments.IsDefaultOrEmpty: true } when getter is "get_x" or "get_y" or "get_z" or "get_w" => getter[4..],
        _ => null
    };

    /// <summary>引擎时钟的读（<c>Time.time</c>、<c>Time.unscaledTime</c>、<c>Time.realtimeSinceStartup</c> …）。</summary>
    private static bool IsClock(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            Receiver: null,
            Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Time" }, Name: "get_time" or "get_unscaledTime" or "get_realtimeSinceStartup" or "get_timeSinceLevelLoad" or "get_fixedTime" }
        };

    /// <summary>集合的元素个数（数组的 <c>Length</c>、<c>Count</c> / <c>Length</c> 属性）读的是哪个集合；不是时为 null。</summary>
    private static SemanticExpression? CountOf(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Field { Key.Name: "Length", Receiver: { } array } => array,
        SemanticExpression.Call { Method.Name: "get_Count" or "get_Length", Receiver: { } collection, Arguments.IsDefaultOrEmpty: true } => collection,
        _ => null
    };

    /// <summary>
    /// 引用的非空测试 <c>x != null</c>（Unity 对象走 <c>op_Inequality(x, null)</c>）测的是谁；<c>x != null &amp;&amp; x.Count &gt; 0</c>（非空且有元素）同样算 x。
    /// 不是时为 null。
    /// </summary>
    private static SemanticExpression? NonNull(SemanticExpression value)
    {
        static bool Null(SemanticExpression expression) =>
            expression is SemanticExpression.Constant { Value: null } || SemanticConstants.TryInt64(expression, out var zero) && zero == 0;

        return value switch
        {
            SemanticExpression.Binary { Operator: "!=", Left: { Type: TypeConstraint.ManagedReference } tested, Right: var other } when Null(other) => tested,
            SemanticExpression.Call { Method.Name: "op_Inequality", Arguments: [{ Type: TypeConstraint.ManagedReference } tested, var other] } when Null(other) => tested,
            SemanticExpression.Binary { Operator: "&&", Left: var first, Right: SemanticExpression.Binary { Operator: ">", Left: var count, Right: var zero } }
                when NonNull(first) is { } tested && CountOf(count) is { } counted && StructuralEquality.Equal(counted, tested) && IsNumber(zero, 0) => tested,
            _ => null
        };
    }

    /// <summary>
    /// 找极值的局部：有一次写的是极值常数（<see cref="Bound"/>：最大值 / 正无穷起是目前最小值，最小值 / 负无穷起是目前最大值），
    /// 别的写都是更新——与自己取 <c>Min</c>（<c>Max</c>），或换成体里与它比较过的候选（<c>if (d &lt; m) { m = d; … }</c>）。
    /// 另有别的写的不算（<c>maxDist = Infinity; if (limited) maxDist = range;</c> 是带默认值的上限）；带用户名的不动。
    /// </summary>
    private static Dictionary<int, (bool Low, List<SemanticExpression> Candidates)> Extremes(StructuredStatement.Block body)
    {
        var assignments = StructuredStatements(body)
            .Select(statement => statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                && !HasUserName(target)
                    ? (target.Id, Value: value)
                    : default((int Id, SemanticExpression Value)?))
            .OfType<(int Id, SemanticExpression Value)>();
        // 绝大多数方法没有极值常数：先看有没有，没有就不建写入表、不扫比较。
        if (!assignments.Any(assignment => Bound(assignment.Value) != 0))
        {
            return new();
        }

        var started = assignments.Where(assignment => Bound(assignment.Value) != 0).Select(assignment => assignment.Id).ToHashSet();

        var writes = assignments
            .Where(assignment => started.Contains(assignment.Id))
            .GroupBy(assignment => assignment.Id, assignment => assignment.Value)
            .ToDictionary(group => group.Key, group => group.ToList());
        var comparisons = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Binary>()
            .Where(binary => binary.Operator is "<" or "<=" or ">" or ">=")
            .ToList();
        var result = new Dictionary<int, (bool Low, List<SemanticExpression> Candidates)>();
        foreach (var (id, values) in writes)
        {
            var low = values.Any(value => Bound(value) > 0);
            if (low == values.Any(value => Bound(value) < 0))
            {
                continue;
            }

            bool Self(SemanticExpression expression) => expression is SemanticExpression.Local { Id: var other } && other == id;
            var candidates = new List<SemanticExpression>();
            foreach (var value in values.Where(value => Bound(value) == 0))
            {
                var reduced = value is SemanticExpression.Call
                {
                    Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" } or { Namespace: "System", Name: "Math" or "MathF" } } method,
                    Arguments: [var first, var second]
                } && method.Name == (low ? "Min" : "Max")
                    ? Self(first) ? second : Self(second) ? first : null
                    : null;
                var candidate = reduced ?? (comparisons.Any(comparison =>
                    Self(comparison.Left) && StructuralEquality.Equal(comparison.Right, value)
                    || Self(comparison.Right) && StructuralEquality.Equal(comparison.Left, value)) ? value : null);
                if (candidate is null)
                {
                    candidates.Clear();
                    break;
                }

                candidates.Add(candidate);
            }

            if (candidates.Count > 0)
            {
                result[id] = (low, candidates);
            }
        }

        return result;
    }

    /// <summary>极值常数（float / double 的最值与无穷、int 的最值）：最大的一端为 1，最小的一端为 -1，别的为 0。</summary>
    private static int Bound(SemanticExpression value) => value is SemanticExpression.Constant { Value: { } raw }
        ? raw switch
        {
            float single when float.IsInfinity(single) || Math.Abs(single) == float.MaxValue => Math.Sign(single),
            double wide when double.IsInfinity(wide) || Math.Abs(wide) == double.MaxValue => Math.Sign(wide),
            _ when SemanticConstants.TryInt64(raw, out var integer) && integer is int.MaxValue or int.MinValue => Math.Sign(integer),
            _ => 0
        }
        : 0;

    /// <summary>找极值的局部的名字：min / max；候选都说同一个东西（同一个名字、同一维分量）时带上它（minDistance、minX）。</summary>
    private static string ExtremeName(bool low, List<SemanticExpression> candidates, IReadOnlyDictionary<int, string> named)
    {
        var prefix = low ? "min" : "max";
        return candidates.Select(candidate => OperandName(candidate, named)).Distinct().ToList() is [{ } subject]
            ? prefix + char.ToUpperInvariant(subject[0]) + subject[1..]
            : prefix;
    }

    /// <summary>值是集合元素的读时，按集合起的名字；不是时为 null。</summary>
    private static string? ElementOf(SemanticExpression value, IReadOnlyDictionary<int, string> named) =>
        value switch
        {
            SemanticExpression.ArrayElement element => ElementName(element.Array, named),
            SemanticExpression.Call { Method.Name: "get_Item", Receiver: { } list, Arguments: [_] } => ElementName(list, named),
            _ => null
        };

    /// <summary>
    /// 集合元素的名字：集合名取单数。名字不是复数（取单数还是它自己）且与集合成员的原名相同时不用——<c>Renderer drawListScratch = drawListScratch[i]</c>
    /// 只会遮住字段；成员名带前缀时（<c>_pos[i]</c> → pos）两个名字本来就不同，照用（源码常这样写）。
    /// </summary>
    private static string? ElementName(SemanticExpression collection, IReadOnlyDictionary<int, string> named)
    {
        var name = CollectionName(collection, named);
        var single = Singular(name);
        var raw = collection switch
        {
            SemanticExpression.Field field => field.Key.Name,
            SemanticExpression.Call { Method: { } getter, Arguments.IsDefaultOrEmpty: true } when Property(getter.Name) is { } property => property,
            SemanticExpression.Parameter { Index: >= 0 } parameter => parameter.Name,
            _ => name
        };
        return single is not null && single == name && raw == name ? null : single;
    }

    /// <summary>
    /// 集合（数组 / 列表）的名字：字段、属性、形参，或已起好名字的局部；按类型起的通名（array / list …，取单数还是它自己）不算。
    /// 带实参的取值器是索引器（<c>list[l]</c> 是 <c>get_Item(l)</c>），不是名叫 Item 的属性。
    /// </summary>
    private static string? CollectionName(SemanticExpression collection, IReadOnlyDictionary<int, string> named)
    {
        var name = collection switch
        {
            SemanticExpression.Field field => FromMember(field.Key.Name),
            SemanticExpression.Call { Method: { } getter, Arguments.IsDefaultOrEmpty: true } when Property(getter.Name) is { } property => FromMember(property),
            SemanticExpression.Parameter { Index: >= 0 } parameter => FromMember(parameter.Name),
            SemanticExpression.Local local => named.GetValueOrDefault(local.Id) ?? (HasUserName(local) ? local.PreferredName : null),
            _ => null
        };
        return name is null || IsRegisterLike(name) || name.TrimEnd('0', '1', '2', '3', '4', '5', '6', '7', '8', '9') is "array" or "list" or "collection" or "dictionary"
            ? null
            : name;
    }

    /// <summary>
    /// 英文复数名的单数（集合元素的名字）：<c>vertices</c> → vertex、<c>indices</c> → index、<c>entries</c> → entry、<c>meshes</c> → mesh、
    /// <c>colliders</c> → collider；不是复数的照原样（<c>_pos[i]</c> 的元素就叫 pos，源码里也这样写；-ss / -us / -is / -os 结尾的不当复数）。
    /// </summary>
    private static string? Singular(string? plural)
    {
        if (plural is null || plural.Length < 2)
        {
            return null;
        }

        string Replace(int drop, string tail) => plural[..^drop] + tail;
        return plural switch
        {
            _ when plural.EndsWith("vertices", StringComparison.Ordinal) || plural.EndsWith("Vertices", StringComparison.Ordinal) => Replace(4, "ex"),
            _ when plural.EndsWith("indices", StringComparison.Ordinal) || plural.EndsWith("Indices", StringComparison.Ordinal) => Replace(4, "ex"),
            _ when plural.EndsWith("matrices", StringComparison.Ordinal) || plural.EndsWith("Matrices", StringComparison.Ordinal) => Replace(4, "ix"),
            _ when plural.Length > 3 && plural.EndsWith("ies", StringComparison.Ordinal) => Replace(3, "y"),
            _ when plural.EndsWith("sses", StringComparison.Ordinal) || plural.EndsWith("shes", StringComparison.Ordinal)
                || plural.EndsWith("ches", StringComparison.Ordinal) || plural.EndsWith("xes", StringComparison.Ordinal) => Replace(2, ""),
            _ when plural.Length > 2 && plural.EndsWith('s') && !plural.EndsWith("ss", StringComparison.Ordinal)
                && !plural.EndsWith("us", StringComparison.Ordinal) && !plural.EndsWith("is", StringComparison.Ordinal)
                && !plural.EndsWith("os", StringComparison.Ordinal) => Replace(1, ""),
            _ => plural
        };
    }

    private enum Role
    {
        Index,
        Bound,
        Return,
        Other
    }

    /// <summary>
    /// 来源、去向都说不出名字的数值局部按它在体里扮演的角色起惯用名：每次读都在下标里（<c>arr[index]</c>、<c>arr[index + 1]</c>、<c>list[index]</c>）→ index；
    /// 整数只当循环条件 <c>i &lt; n</c>（<c>n &gt; i</c>，或另一边是循环下标的 <c>i != n</c>）的上界读 → count；
    /// 从常数起、在循环条件里比较、别的写都是每圈无条件地加一个整数常数（没收成 for 的循环下标：<c>do { …; k++; } while (k != n)</c>）→ 下一个没用过的
    /// 循环变量名（i / j / k …，都用过了就不起）；整数从 0 起、别的写都是有条件的自增 1（<c>if (…) count++</c>）→ count；
    /// 浮点从 0 起、别的写都是在自己上累加 → sum；每次读都是整句 <c>return x;</c> → result。经 ref / out 写过、在 lambda 里出现的不认。
    /// </summary>
    private static IEnumerable<(int Local, string Name)> RoleNames(
        StructuredStatement.Block body,
        IReadOnlyDictionary<int, TypeConstraint> candidates,
        IReadOnlyDictionary<int, string> named)
    {
        if (candidates.Count == 0)
        {
            yield break;
        }

        // 在循环条件里参与比较的局部（计数器与它的界）。
        var compared = new HashSet<int>();

        // 循环条件里两边都是局部的 `k != n`：哪边是界要等知道哪边是计数器（Steps）之后再定。
        var inequalities = new List<(int Left, int Right)>();

        var reads = new Dictionary<int, List<Role>>();
        var writes = new Dictionary<int, List<(SemanticExpression? Value, bool Conditional)>>();
        void Note(int id, Role role)
        {
            if (!reads.TryGetValue(id, out var list))
            {
                reads[id] = list = [];
            }

            list.Add(role);
        }

        void Wrote(int id, SemanticExpression? value, bool conditional)
        {
            if (!writes.TryGetValue(id, out var list))
            {
                writes[id] = list = [];
            }

            list.Add((value, conditional));
        }

        // self：自更新 `x = x + 6` 的值里对 x 自己的读不算用途。
        void Read(SemanticExpression expression, Role role = Role.Other, int self = -1)
        {
            switch (expression)
            {
                case SemanticExpression.Local local:
                    if (local.Id != self)
                    {
                        Note(local.Id, role);
                    }

                    return;
                // 下标里的加减还是在数位置（`tris[index + 1]`）。
                case SemanticExpression.Binary { Operator: "+" or "-" } offset when role == Role.Index:
                    Read(offset.Left, Role.Index, self);
                    Read(offset.Right, Role.Index, self);
                    return;
                case SemanticExpression.ArrayElement element:
                    Read(element.Array, self: self);
                    Read(element.Index, Role.Index, self);
                    if (element.Second is { } second)
                    {
                        Read(second, Role.Index, self);
                    }

                    return;
                case SemanticExpression.Call { Method.Name: "get_Item" or "set_Item", Receiver: { } receiver, Arguments: [var first, .. var rest] }:
                    Read(receiver, self: self);
                    Read(first, Role.Index, self);
                    foreach (var argument in rest)
                    {
                        Read(argument, self: self);
                    }

                    return;
                case SemanticExpression.Lambda lambda:
                    foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        Note(captured.Id, Role.Other);
                        Wrote(captured.Id, null, true);
                    }

                    return;
                case SemanticExpression.Call call:
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (UnwrapAddressOf(call.Arguments[index]) is SemanticExpression.Local passed && IsByRefSlot(call, index))
                        {
                            Wrote(passed.Id, null, true);
                        }
                    }

                    break;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Read(child, role == Role.Index ? Role.Other : role, self);
            }
        }

        void Statement(SemanticStatement statement, bool conditional)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                    Wrote(target.Id, value, conditional);
                    Read(value, self: target.Id);
                    break;
                case SemanticStatement.Return { Value: SemanticExpression.Local returned }:
                    Note(returned.Id, Role.Return);
                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Read(root);
                    }

                    break;
            }
        }

        // 循环条件 `i < n`（`n > i`）里的 n 是上界（源码里这样的局部多叫 count / xxxCount）。`i <= n` 的 n 是末下标，不算。
        void Condition(SemanticExpression condition)
        {
            if (condition is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "!=" } comparison)
            {
                foreach (var side in (ReadOnlySpan<SemanticExpression>)[comparison.Left, comparison.Right])
                {
                    if (side is SemanticExpression.Local local)
                    {
                        compared.Add(local.Id);
                    }
                }
            }

            switch (condition)
            {
                case SemanticExpression.Binary { Operator: "<", Left: SemanticExpression.Local counter, Right: SemanticExpression.Local bound }:
                    Read(counter);
                    Note(bound.Id, Role.Bound);
                    break;
                case SemanticExpression.Binary { Operator: ">", Left: SemanticExpression.Local bound, Right: SemanticExpression.Local counter }:
                    Note(bound.Id, Role.Bound);
                    Read(counter);
                    break;
                case SemanticExpression.Binary { Operator: "!=", Left: SemanticExpression.Local left, Right: SemanticExpression.Local right }:
                    inequalities.Add((left.Id, right.Id));
                    break;
                default:
                    Read(condition);
                    break;
            }
        }

        // conditional：这一句相对最近的循环是不是有条件地执行（在 if / switch 的臂里、catch 里）。
        void Visit(StructuredStatement statement, bool conditional)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    Statement(semantic.Statement, conditional);
                    break;
                case StructuredStatement.Block block:
                    foreach (var item in block.Statements)
                    {
                        Visit(item, conditional);
                    }

                    break;
                case StructuredStatement.If branch:
                    Read(branch.Condition);
                    Visit(branch.Then, true);
                    if (branch.Else is { } otherwise)
                    {
                        Visit(otherwise, true);
                    }

                    break;
                case StructuredStatement.While loop:
                    Condition(loop.Condition);
                    Visit(loop.Body, false);
                    break;
                case StructuredStatement.DoWhile loop:
                    Condition(loop.Condition);
                    Visit(loop.Body, false);
                    break;
                case StructuredStatement.For loop:
                    Statement(loop.Initializer, conditional);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            Statement(extra, conditional);
                        }
                    }

                    Condition(loop.Condition);
                    Statement(loop.Iterator, false);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            Statement(extra, false);
                        }
                    }

                    Visit(loop.Body, false);
                    break;
                case StructuredStatement.ForEach loop:
                    Read(loop.Collection);
                    if (loop.Item is { } element)
                    {
                        Wrote(element.Id, null, false);
                    }

                    Visit(loop.Body, false);
                    break;
                case StructuredStatement.Using scoped:
                    Read(scoped.Initializer);
                    Wrote(scoped.Resource.Id, null, conditional);
                    Visit(scoped.Body, conditional);
                    break;
                case StructuredStatement.Switch selection:
                    Read(selection.Selector);
                    foreach (var item in selection.Cases)
                    {
                        Visit(item.Body, true);
                    }

                    Visit(selection.Default, true);
                    break;
                case StructuredStatement.Try guarded:
                    if (guarded.Exception is { } caught)
                    {
                        Wrote(caught.Id, null, true);
                    }

                    Visit(guarded.Body, conditional);
                    Visit(guarded.Handler, true);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            if (clause.Exception is { } clauseEx)
                            {
                                Wrote(clauseEx.Id, null, true);
                            }

                            if (clause.Filter is { } filter)
                            {
                                Read(filter);
                            }

                            Visit(clause.Body, true);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Visit(fin, conditional);
                    }

                    break;
            }
        }

        Visit(body, false);

        // `k != n`：一边是循环下标（Steps）、另一边不是时，另一边是界（clang 把 `k < n` 改写成了 `k != n`）；别的照常算一次读。
        foreach (var (left, right) in inequalities)
        {
            var leftSteps = Steps(left, writes.GetValueOrDefault(left) ?? []);
            var rightSteps = Steps(right, writes.GetValueOrDefault(right) ?? []);
            Note(left, rightSteps && !leftSteps ? Role.Bound : Role.Other);
            Note(right, leftSteps && !rightSteps ? Role.Bound : Role.Other);
        }

        foreach (var (id, type) in candidates)
        {
            if (!reads.TryGetValue(id, out var roles))
            {
                continue;
            }

            var assigned = writes.GetValueOrDefault(id) ?? [];
            if (type is TypeConstraint.Integer && roles.All(role => role == Role.Index))
            {
                yield return (id, "index");
            }
            else if (type is TypeConstraint.Integer && roles.All(role => role == Role.Bound))
            {
                yield return (id, "count");
            }
            else if (compared.Contains(id)
                && Steps(id, assigned)
                && LoopNames.FirstOrDefault(loop => !named.Values.Contains(loop)) is { } free)
            {
                yield return (id, free);
            }
            else if (type is TypeConstraint.Integer
                && Accumulates(id, assigned, step => step is SemanticExpression.Constant constant
                    && SemanticConstants.TryInt64(constant.Value, out var one) && one == 1, conditionalSteps: true))
            {
                yield return (id, "count");
            }
            else if (type is TypeConstraint.Float
                && Accumulates(id, assigned, step => !SemanticExpressionWalk.All(step).Any(node => node is SemanticExpression.Local { Id: var self } && self == id), conditionalSteps: false))
            {
                yield return (id, "sum");
            }
            else if (roles.All(role => role == Role.Return))
            {
                yield return (id, "result");
            }
        }
    }

    /// <summary>循环下标的写法：别的写都是常数（起点），其余是无条件的 <c>x = x + c</c>（c 是整数常数，至少一次；浮点的加是 <c>+f</c>，不在此列）。</summary>
    private static bool Steps(int id, List<(SemanticExpression? Value, bool Conditional)> writes)
    {
        bool Step((SemanticExpression? Value, bool Conditional) write) =>
            !write.Conditional
            && write.Value is SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local { Id: var self }, Right: var step }
            && self == id
            && SemanticConstants.TryInt64(step, out _);

        return writes.Any(Step)
            && writes.All(write => write.Value is SemanticExpression.Constant || Step(write));
    }

    /// <summary>
    /// 从 0 起（至少一次写常数 0）、别的写都是 <c>x = x + step</c>（至少一次），step 合 <paramref name="isStep"/>；
    /// <paramref name="conditionalSteps"/> 时每次累加都得是有条件执行的。
    /// </summary>
    private static bool Accumulates(
        int id,
        List<(SemanticExpression? Value, bool Conditional)> writes,
        Func<SemanticExpression, bool> isStep,
        bool conditionalSteps)
    {
        bool Zero(SemanticExpression? value) =>
            value is SemanticExpression.Constant { Value: var constant }
            && (SemanticConstants.TryInt64(constant, out var integer) && integer == 0 || constant is float and 0f || constant is double and 0d);

        bool Step(SemanticExpression? value) =>
            value is SemanticExpression.Binary { Operator: "+" or "+f" } sum
            && (sum.Left is SemanticExpression.Local { Id: var left } && left == id && isStep(sum.Right)
                || sum.Right is SemanticExpression.Local { Id: var right } && right == id && isStep(sum.Left));

        return writes.Any(write => Zero(write.Value))
            && writes.Any(write => Step(write.Value))
            && writes.All(write => Zero(write.Value) || Step(write.Value) && (write.Conditional || !conditionalSteps));
    }

    /// <summary>属性访问器背后的属性名；不是取值器时为 null。</summary>
    private static string? Property(string name) =>
        name.StartsWith("get_", StringComparison.Ordinal) && name.Length > 4
            ? name[4..]
            : null;

    /// <summary>
    /// 成员名改写成局部名的写法：去掉 <c>_</c>、<c>m_</c>、<c>k__</c> 这类字段前缀，首字母小写。
    /// </summary>
    private static string? FromMember(string? member)
    {
        if (string.IsNullOrWhiteSpace(member))
        {
            return null;
        }

        var name = member.TrimStart('_');
        if (name.StartsWith("m_", StringComparison.Ordinal) && name.Length > 2)
        {
            name = name[2..];
        }

        // 编译器为自动属性生成的字段名是 `<Prop>k__BackingField`，取中间那段。
        var open = name.IndexOf('<', StringComparison.Ordinal);
        var close = name.IndexOf('>', StringComparison.Ordinal);
        if (open >= 0 && close > open + 1)
        {
            name = name[(open + 1)..close];
        }

        name = name.TrimStart('_');
        return name.Length == 0 ? null : Camel(name);
    }

    /// <summary>
    /// 按类型起名。数值一律 <c>num</c>、布尔 <c>flag</c>、字符串 <c>text</c>——这套写法
    /// 在反编译产物里通行已久，读者一眼就知道它只是个临时值；具体托管类型则用小驼峰的类型名，
    /// 那比任何通名都准确。
    /// </summary>
    private static string? FromType(TypeConstraint type, TypeConstraint declared)
    {
        var rendered = CSharpTypeRenderer.RenderName(
            type is TypeConstraint.Unknown or TypeConstraint.Conflict ? declared : type);
        // C# 指针（`char*`）叫 ptr。
        if (rendered.EndsWith("*", StringComparison.Ordinal))
        {
            return "ptr";
        }

        // `T[]` 与多维的 `T[,]` 一样叫 array。
        if (rendered.EndsWith("]", StringComparison.Ordinal)
            && ManagedArrayType.RankOf(rendered) >= 1)
        {
            return "array";
        }

        return rendered switch
        {
            "bool" => "flag",
            "string" => "text",
            "char" => "character",
            "byte" or "sbyte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong"
                or "nint" or "nuint" or "float" or "double" => "num",
            "object" or "void" or "" => null,
            _ => NotTheType(Camel(Tail(rendered)), Tail(rendered))
        };
    }

    /// <summary>
    /// 类型名本来就是小写开头（<c>ePluralType</c>）：局部和类型同名时，声明之前写的 <c>ePluralType.One</c> 绑到还没声明的局部上（CS0841）。
    /// 只管真正的类型标识符：<c>float?</c> 这类写法本身不是标识符，照旧由后面的清洗得出 <c>float_</c>。
    /// </summary>
    private static string NotTheType(string name, string type) =>
        name == type && Microsoft.CodeAnalysis.CSharp.SyntaxFacts.IsValidIdentifier(type) ? name + "Value" : name;

    /// <summary>
    /// 限定名的最后一段；泛型实参与反引号后缀都去掉，避免 <c>list_oreentity_</c>。实参列表可能夹在中间
    /// （<c>List&lt;T&gt;.Enumerator</c>），要整段剔掉再取最后一段，否则枚举器会叫成 list。
    /// </summary>
    private static string Tail(string name)
    {
        name = CSharpNames.StripSharedGenericSuffix(name) ?? name;
        var stripped = new System.Text.StringBuilder(name.Length);
        var depth = 0;
        foreach (var character in name)
        {
            switch (character)
            {
                case '<':
                    depth++;
                    break;
                case '>' when depth > 0:
                    depth--;
                    break;
                default:
                    if (depth == 0)
                    {
                        stripped.Append(character);
                    }

                    break;
            }
        }

        name = stripped.ToString();
        var dot = name.LastIndexOf('.');
        var tail = dot < 0 ? name : name[(dot + 1)..];
        var tick = tail.IndexOf('`', StringComparison.Ordinal);
        return tick < 0 ? tail : tail[..tick];
    }

    /// <summary>
    /// 类型名的驼峰：开头一串大写是缩写，整串小写；后面跟着小写字母时，最后一个大写是下一个词的开头
    /// （<c>Transform</c> → transform、<c>AB</c> → ab、<c>UIButton</c> → uiButton、<c>URLParser</c> → urlParser）。
    /// 全大写下划线连写的常量名按词拼（<c>UNITY_ANDROID</c> → unityAndroid）。
    /// </summary>
    private static string Camel(string name)
    {
        if (name is [var head, ..] && char.IsUpper(head) && name.Contains('_', StringComparison.Ordinal) && !name.Any(char.IsLower))
        {
            var parts = name.Split('_', StringSplitOptions.RemoveEmptyEntries).Select(part => part.ToLowerInvariant()).ToArray();
            return parts[0] + string.Concat(parts.Skip(1).Select(part => char.ToUpperInvariant(part[0]) + part[1..]));
        }

        var upper = 0;
        while (upper < name.Length && char.IsUpper(name[upper]))
        {
            upper++;
        }

        var lowered = upper > 1 && upper < name.Length && char.IsLower(name[upper]) ? upper - 1 : upper;
        return name[..lowered].ToLowerInvariant() + name[lowered..];
    }

    private static HashSet<int> SharedItems(StructuredStatement.Block body)
    {
        var seen = new HashSet<int>();
        var shared = new HashSet<int>();
        foreach (var item in StructuredStatements(body).OfType<StructuredStatement.ForEach>().Select(loop => loop.Item).OfType<SemanticExpression.Local>())
        {
            if (!seen.Add(item.Id))
            {
                shared.Add(item.Id);
            }
        }

        return shared;
    }

    /// <summary>集合名真是复数（取单数与它不同）时的单数：<c>ceilings</c> → ceiling、<c>bones</c> → bone；别的（<c>absList</c>、<c>_pos</c>）不给。</summary>
    private static string? PluralCollectionElement(SemanticExpression collection, IReadOnlyDictionary<int, string> named) =>
        CollectionName(collection, named) is { } name && Singular(name) is { } single && single != name ? single : null;

    /// <summary>
    /// <paramref name="shortName"/> 是 <paramref name="fullName"/> 截短的写法：各词按顺序是后者某个词的前缀，且至少一个截短了
    /// （集合名 <c>mFilters</c> / <c>particleRends</c> 的单数 mFilter / particleRend，元素类型名 meshFilter / particleSystemRenderer 更好读；
    /// <c>state</c> 之于 baseState 是整词，不算）。
    /// </summary>
    private static bool Truncates(string shortName, string fullName)
    {
        var full = Words(fullName);
        var at = 0;
        var truncated = false;
        foreach (var word in Words(shortName))
        {
            while (at < full.Count && !full[at].StartsWith(word, StringComparison.OrdinalIgnoreCase))
            {
                at++;
            }

            if (at == full.Count)
            {
                return false;
            }

            truncated |= full[at].Length > word.Length;
            at++;
        }

        return truncated;
    }

    /// <summary>驼峰名按词拆开：小写 / 数字后跟大写处断开，下划线也断。</summary>
    private static List<string> Words(string name)
    {
        var words = new List<string>();
        var start = 0;
        for (var index = 1; index <= name.Length; index++)
        {
            if (index == name.Length
                || name[index] == '_'
                || char.IsUpper(name[index]) && (char.IsLower(name[index - 1]) || char.IsDigit(name[index - 1])))
            {
                if (index > start && name[start..index].Trim('_') is { Length: > 0 } word)
                {
                    words.Add(word);
                }

                start = index;
            }
        }

        return words;
    }
}
