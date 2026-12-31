using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record PureGetterCseFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 复用已经算过的无参 getter / 实例字段读——只限出自同一条机器指令的复制。
///
/// 降层与传播会把一次读抄到多处（同一个 <c>bl</c> / <c>ldr</c> 的值内联进几个使用点），那几份是同一个值，
/// 收回前一次的局部。出自不同指令的两次读不是：clang 只会合并调用和访存，不会凭空多出来，机器码里读了两次，
/// 源码也就读了两次（GameManager.GoToNextLevel 每句前都重新调 <c>get_appData</c>；TrackMeshFilter 的
/// <c>mesh.subMeshCount</c> 中间还隔着另一个对象的 setter）。把它们并成一个局部既不忠实，跨着调用和写也不可靠。
/// 中间对该接收者的写入、await 照旧让前一次作废。
/// </summary>
public static class PureGetterCseFolding
{
    public static PureGetterCseFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method);
        var order = ReversePostOrder(method, blocks);
        var availableAtExit = new Dictionary<int, Dictionary<AccessKey, SemanticExpression.Local>>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var id in order)
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            var available = Incoming(id, predecessors, availableAtExit);
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Rewrite(statement, available, ref folded);
                changed |= !ReferenceEquals(next, statement);
                Kill(next, available);
                Record(next, available);
                statements.Add(next);
            }

            availableAtExit[id] = available;
            if (changed)
            {
                rewritten[id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new PureGetterCseFoldingResult(method, 0)
            : new PureGetterCseFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private readonly record struct ReceiverRef(char Kind, int Id);

    /// <summary><paramref name="Site"/>：这次读出自哪几条机器指令（见 <see cref="SiteOf"/>）。</summary>
    private readonly record struct AccessKey(ReceiverRef? Receiver, string Kind, string Name, string Site);

    /// <summary>
    /// 表达式出自哪几条机器指令（证据里的指令地址）。只有出自同一条指令的两次读才是同一个值——那是降层 / 传播
    /// 把一次读复制到了多处。出自不同指令的两次读在机器码里就是两次读（clang 只会合并访存和调用，不会凭空多出来），
    /// 源码也就读了两次：并成一个局部既不忠实，隔着调用 / 写也不可靠（GoToNextLevel 每句前都重新调
    /// <c>get_appData</c>）。没有指令证据的表达式无从判断，不并。
    /// </summary>
    private static string? SiteOf(SemanticExpression expression)
    {
        var sites = expression.Evidence.Items
            .Where(item => item.SourceKind == EvidenceSourceKind.Instruction && item.AddressStart is not null)
            .Select(item => item.AddressStart!.Value)
            .Distinct()
            .Order()
            .ToArray();
        return sites.Length == 0 ? null : string.Join(",", sites);
    }

    private static Dictionary<AccessKey, SemanticExpression.Local> Incoming(
        int block,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        IReadOnlyDictionary<int, Dictionary<AccessKey, SemanticExpression.Local>> exits)
    {
        if (!predecessors.TryGetValue(block, out var incoming) || incoming.Length == 0)
        {
            return [];
        }

        Dictionary<AccessKey, SemanticExpression.Local>? merged = null;
        foreach (var predecessor in incoming)
        {
            if (!exits.TryGetValue(predecessor, out var available))
            {
                return [];
            }

            if (merged is null)
            {
                merged = new Dictionary<AccessKey, SemanticExpression.Local>(available);
                continue;
            }

            foreach (var key in merged.Keys.ToArray())
            {
                if (!available.TryGetValue(key, out var other) || other.Id != merged[key].Id)
                {
                    merged.Remove(key);
                }
            }
        }

        return merged ?? [];
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        Dictionary<AccessKey, SemanticExpression.Local> available,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                // 赋值目标是写入：字段/元素本身不能收成「刚才读出来的局部」，
                // 否则 `x = this.flag; this.flag = false` 会变成 `x = false`。
                // 接收者那一侧仍是读，可以继续 CSE。
                Target = RewriteWriteTarget(assign.Target, available, ref folded),
                Value = Rewrite(assign.Value, available, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, available, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, available, ref folded) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, available, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, available, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, available, ref folded)
            },
            _ => statement
        };

    private static SemanticExpression RewriteWriteTarget(
        SemanticExpression expression,
        Dictionary<AccessKey, SemanticExpression.Local> available,
        ref int folded) =>
        expression switch
        {
            SemanticExpression.Field field => field with
            {
                // 结构体（值类型）字段的写目标 `this.<>2__current.m_Map = v`：接收者本身也是左值，
                // 绝不能替换成先前读出来的值副本局部（C# 写副本会静默丢弃原结构体写入）。
                Receiver = field.Receiver is { } receiver
                    ? receiver.Type is TypeConstraint.ManagedValue
                        ? RewriteWriteTarget(receiver, available, ref folded)
                        : Rewrite(receiver, available, ref folded)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, available, ref folded),
                Index = Rewrite(element.Index, available, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, available, ref folded) : null
            },
            SemanticExpression.Dereference deref => deref with
            {
                Pointer = Rewrite(deref.Pointer, available, ref folded)
            },
            _ => expression
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        Dictionary<AccessKey, SemanticExpression.Local> available,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], available, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        Dictionary<AccessKey, SemanticExpression.Local> available,
        ref int folded)
    {
        var current = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, available, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, available, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, available, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, available, ref folded),
                Right = Rewrite(binary.Right, available, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, available, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(intrinsic.Arguments, available, ref folded)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, available, ref folded),
                Index = Rewrite(element.Index, available, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, available, ref folded) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(created.Arguments, available, ref folded)
            },
            SemanticExpression.NewArray createdArray => createdArray with
            {
                Length = Rewrite(createdArray.Length, available, ref folded),
                ExtraLengths = Rewrite(createdArray.ExtraLengths, available, ref folded),
                Elements = Rewrite(createdArray.Elements, available, ref folded)
            },
            _ => expression
        };

        if (TryKey(current) is { } key
            && available.TryGetValue(key, out var reused))
        {
            folded++;
            return reused with { Type = current.Type, Evidence = current.Evidence.Union(reused.Evidence) };
        }

        switch (current)
        {
            case SemanticExpression.Await:
            case SemanticExpression.NewObject:
            case SemanticExpression.NewArray:
            case SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }:
                available.Clear();
                break;
            case SemanticExpression.Call nestedCall when !IsKnownSideEffectFreeGetter(nestedCall):
                available.Clear();
                break;
        }

        return current;
    }

    private static void Record(
        SemanticStatement statement,
        Dictionary<AccessKey, SemanticExpression.Local> available)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: var value
            }
            || TryKey(value) is not { } key)
        {
            return;
        }

        // `x0 = x0.level` 之后 x0 已经不是原来那个接收者，不能把 x0.level 记成 x0。
        if (key.Receiver is { Kind: 'l', Id: var receiver } && receiver == local.Id)
        {
            return;
        }

        available.TryAdd(key, local);
    }

    private static void Kill(
        SemanticStatement statement,
        Dictionary<AccessKey, SemanticExpression.Local> available)
    {
        // await 是挂起点：挂起期间别的代码照常运行，之前读过的 getter / 字段（连单例 Instance 在内）都可能换了值。
        if (SemanticExpressionWalk.All(statement).Any(expression => expression is SemanticExpression.Await))
        {
            available.Clear();
            return;
        }

        switch (statement)
        {
            case SemanticStatement.Assign assign:
                if (assign.Target is SemanticExpression.Local overwritten)
                {
                    KillLocal(available, overwritten.Id);
                }
                else if (assign.Target is SemanticExpression.Parameter overwrittenParam)
                {
                    KillParameter(available, overwrittenParam.Index);
                }
                else if (assign.Target is SemanticExpression.Field field)
                {
                    if (TryKey(field, written: true) is { } stored)
                    {
                        KillAccess(available, stored);
                    }

                    // 写值类型子字段（如 `this.<>2__current.m_Map = v`）同步改变整颗外层结构体字段，
                    // 沿值类型接收者链一并作废缓存的结构体副本。
                    var parentReceiver = field.Receiver;
                    while (parentReceiver is SemanticExpression.Field { Type: TypeConstraint.ManagedValue } parentField)
                    {
                        if (TryKey(parentField, written: true) is { } parentKey)
                        {
                            KillAccess(available, parentKey);
                        }

                        parentReceiver = parentField.Receiver;
                    }

                    if (parentReceiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } mutatedLocal)
                    {
                        KillLocal(available, mutatedLocal.Id);
                    }
                }

                // 扫描整句（含 Assign.Target 与 Assign.Value）中所有嵌套调用与构造，防止左值子表达式调用逃过失效。
                if (SemanticExpressionWalk.All(assign).Any(n =>
                        n is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }
                        || n is SemanticExpression.NewObject
                        || n is SemanticExpression.NewArray))
                {
                    available.Clear();
                    break;
                }

                foreach (var nestedCall in SemanticExpressionWalk.All(assign).OfType<SemanticExpression.Call>())
                {
                    if (!IsKnownSideEffectFreeGetter(nestedCall))
                    {
                        KillCall(available, nestedCall);
                    }
                }

                if (assign.Target is SemanticExpression.Dereference or SemanticExpression.ArrayElement)
                {
                    available.Clear();
                }

                break;
            case SemanticStatement.MemoryFence:
                available.Clear();
                break;
            case SemanticStatement.StoreIntrinsic:
                // 任意未解析内存写都可能别名任何堆字段，保守清空缓存。
                available.Clear();
                break;
            case SemanticStatement.Expression { Value: SemanticExpression.Call call }
                when !IsKnownSideEffectFreeGetter(call):
                // 内联访问器写就是一次字段写：那把字段键先作废，再按普通调用收一遍。
                if (call is { InlinedAccessor: InlinedAccessorKind.Setter, InlinedField: { } written }
                    && ReceiverOf(call.Receiver) is { } owner)
                {
                    KillAccess(available, new AccessKey(owner, "field", written.Name, string.Empty));
                }

                KillCall(available, call);
                break;
            default:
                if (SemanticExpressionWalk.All(statement).Any(n =>
                        n is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }
                        || n is SemanticExpression.NewObject
                        || n is SemanticExpression.NewArray
                        || n is SemanticExpression.Call c && !IsKnownSideEffectFreeGetter(c)))
                {
                    available.Clear();
                }

                break;
        }
    }

    /// <summary>写一次字段：同一字段名（考虑任意引用别名）以及全部非内联 getter 全部作废。</summary>
    private static void KillAccess(
        Dictionary<AccessKey, SemanticExpression.Local> available,
        AccessKey written)
    {
        foreach (var key in available.Keys.ToArray())
        {
            if ((key.Kind == written.Kind && key.Name == written.Name)
                || key.Kind == "get")
            {
                available.Remove(key);
            }
        }
    }

    private static void KillCall(
        Dictionary<AccessKey, SemanticExpression.Local> available,
        SemanticExpression.Call call)
    {
        // 非纯调用可能经由静态字段、this、参数或任意别名引用修改任意托管堆状态，必须清空全部可用缓存。
        available.Clear();
    }

    private static void KillExpression(
        Dictionary<AccessKey, SemanticExpression.Local> available,
        SemanticExpression expression)
    {
        if (expression is SemanticExpression.Local local)
        {
            KillLocal(available, local.Id);
        }
        else if (expression is SemanticExpression.Parameter parameter)
        {
            KillParameter(available, parameter.Index);
        }
    }

    private static void KillParameter(
        Dictionary<AccessKey, SemanticExpression.Local> available,
        int index)
    {
        foreach (var key in available.Keys.ToArray())
        {
            if (key.Receiver is { Kind: 'p', Id: var receiver } && receiver == index)
            {
                available.Remove(key);
            }
        }
    }

    private static void KillLocal(
        Dictionary<AccessKey, SemanticExpression.Local> available,
        int local)
    {
        foreach (var key in available.Keys.ToArray())
        {
            if (key.Receiver is { Kind: 'l', Id: var receiver } && receiver == local
                || available[key].Id == local)
            {
                available.Remove(key);
            }
        }
    }

    private static void KillStatic(Dictionary<AccessKey, SemanticExpression.Local> available)
    {
        foreach (var key in available.Keys.ToArray())
        {
            if (key.Receiver is null)
            {
                available.Remove(key);
            }
        }
    }

    private static AccessKey? TryKey(SemanticExpression expression, bool written = false)
    {
        // 写入目标只用来作废同名的读，不看出处。
        var site = written ? string.Empty : SiteOf(expression);
        return site is null ? null : TryKey(expression, site);
    }

    private static AccessKey? TryKey(SemanticExpression expression, string site) =>
        expression switch
        {
            // 内联访问器读就是那次字段读：和同一字段的 Field 读共用一把键，字段写也就能把它作废。
            SemanticExpression.Call { InlinedField: { } field } call when InlinedAccessorPurity.IsPureLoad(call) =>
                ReceiverOf(call.Receiver) is { } receiver
                    ? new AccessKey(receiver, "field", field.Name, site)
                    : null,
            SemanticExpression.Call call when IsPureGetter(call) =>
                call.Receiver is null
                    ? StaticGetterAccessKey(call, site)
                    : ReceiverOf(call.Receiver) is { } receiver
                        ? new AccessKey(receiver, "get", GetterName(call), site)
                        : null,
            SemanticExpression.Field { Receiver: { } receiver } field =>
                ReceiverOf(receiver) is { } id
                    ? new AccessKey(id, "field", field.Key.Name, site)
                    : null,
            SemanticExpression.Field { Receiver: null } field =>
                new AccessKey(null, "field", field.Key.DeclaringType.Name + "." + field.Key.Name, site),
            _ => null
        };

    private static bool IsPureGetter(SemanticExpression.Call call) =>
        InlinedAccessorPurity.IsPureLoad(call)
        || (call.Arguments.IsDefaultOrEmpty || call.Arguments.Length == 0)
        && GetterName(call).StartsWith("get_", StringComparison.Ordinal);

    /// <summary>
    /// 已知绝无写入副作用的只读属性（用于 <see cref="Kill"/> 判断该调用是否可能破坏先前缓存）：
    /// 排除任意用户 <c>get_*</c>、延迟实例化属性（<c>MeshFilter.mesh</c>/<c>Renderer.material</c>/<c>Singleton.Instance</c>）
    /// 及非确定性属性（<c>Random.value</c>/<c>DateTime.Now</c>）。
    /// </summary>
    private static bool IsKnownSideEffectFreeGetter(SemanticExpression.Call call)
    {
        if (InlinedAccessorPurity.IsPureLoad(call) || InlinedAccessorPurity.IsPureStaticLoad(call))
        {
            return true;
        }

        if (!call.Arguments.IsDefaultOrEmpty && call.Arguments.Length != 0)
        {
            return false;
        }

        var name = GetterName(call);
        if (!name.StartsWith("get_", StringComparison.Ordinal))
        {
            return false;
        }

        if (call.Method?.DeclaringType is not { } owner)
        {
            return false;
        }

        if (owner.Namespace == "UnityEngine" && owner.Name is "Transform" or "RectTransform" or "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Color" or "Color32" or "Rect" or "Bounds" or "Ray" or "Ray2D" or "Matrix4x4")
        {
            return true;
        }

        if ((owner.Namespace == "System" || owner.Namespace.StartsWith("System.Collections", StringComparison.Ordinal))
            && name is "get_Count" or "get_Length" or "get_Capacity" or "get_IsReadOnly" or "get_HasValue" or "get_Key")
        {
            return true;
        }

        return false;
    }

    private static string GetterName(SemanticExpression.Call call) =>
        call.Method?.Name ?? call.DisplayName;

    /// <summary>
    /// 无接收者的 getter。复用键带着出自哪条机器指令（<see cref="SiteOf"/>）：共享泛型里不同 T 的 <c>get_Instance</c>
    /// 是不同的 <c>bl</c>，本来就并不到一起，不必再按「擦除的单例名字」挡。
    /// </summary>
    private static AccessKey? StaticGetterAccessKey(SemanticExpression.Call call, string site) =>
        new AccessKey(null, "get", StaticGetterKey(call), site);

    /// <summary>
    /// 无接收者的 getter 不能只按名字去重。<c>Singleton&lt;T&gt;.Instance</c>
    /// 在共享泛型里都会变成 <c>get_Instance</c>，T 不同就是不同的对象；
    /// 6000 构造后的声明类型能分开，2022 还停在 object 时至少返回类型要分开。
    /// </summary>
    private static string StaticGetterKey(SemanticExpression.Call call)
    {
        var declaring = call.Method is { } method
            ? TypeIdentity(method.DeclaringType)
            : string.Empty;
        var constructed = call.Method is { Arguments.Length: > 0 } key
            ? string.Join(",", key.Arguments.Select(TypeIdentity))
            : string.Empty;
        return $"{declaring}[{constructed}].{GetterName(call)}:{ResultIdentity(call.Type)}";
    }

    private static string TypeIdentity(TypeKey type) =>
        type.Arguments.Length == 0
            ? type.ToString()
            : $"{type}<{string.Join(",", type.Arguments.Select(TypeIdentity))}>";

    private static string ResultIdentity(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => TypeIdentity(key),
            TypeConstraint.ManagedValue { Type: { } key } => TypeIdentity(key),
            TypeConstraint.Integer integer => $"i{integer.Width}",
            TypeConstraint.Float floating => $"f{floating.Width}",
            _ => type.GetType().Name
        };

    private static ReceiverRef? ReceiverOf(SemanticExpression? receiver) =>
        receiver switch
        {
            SemanticExpression.Local local => new ReceiverRef('l', local.Id),
            SemanticExpression.Parameter parameter => new ReceiverRef('p', parameter.Index),
            _ => null
        };

    private static Dictionary<int, ImmutableArray<int>> Predecessors(SemanticMethod method)
    {
        var predecessors = method.Blocks.ToDictionary(
            block => block.Id,
            _ => ImmutableArray.CreateBuilder<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add(block.Id);
                }
            }
        }

        return predecessors.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutable());
    }

    private static List<int> ReversePostOrder(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var seen = new HashSet<int>();
        var post = new List<int>();
        void Walk(int id)
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                return;
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                Walk(successor);
            }

            post.Add(id);
        }

        Walk(method.EntryBlockId);
        post.Reverse();
        foreach (var block in method.Blocks)
        {
            if (seen.Add(block.Id))
            {
                post.Add(block.Id);
            }
        }

        return post;
    }
}
