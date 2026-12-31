using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 结构体闭包的局部函数。局部函数没有转成委托时，Roslyn 把捕获放进 <c>struct &lt;&gt;c__DisplayClassN_M</c>，按 ref 传给
/// <c>&lt;M&gt;g__Name|N_M(…, ref closure)</c>。外层是帧上的一个值类型局部：字段逐个写（<c>closure.newestWheel = null</c>、
/// <c>closure.&lt;&gt;4__this = this</c>），调用时交出它的地址，调用之后再读字段（局部函数经 ref 写过）。源码只有被捕获的那几个变量：
/// <c>CarWheel newestWheel = null; CarWheel Create(Transform t, int index) { …; newestWheel = w; return w; }</c>（Car.UpdateUpgrades）。
/// <para>
/// 每个字段换成一个外层局部（只写过 this 的 <c>&lt;&gt;4__this</c> 就是 this；外层与体里都没写、名字与外层形参相同的就是那个形参），
/// 体里经 ref 形参的字段读写换成同一个局部（C# 局部函数按引用捕获，与经 ref 改结构体字段同构），去掉那个形参与调用点上的实参；
/// 零值初始化与写屏障是运行期簿记，不留。
/// </para>
/// <para>
/// 判据：这个局部在外层只出现在字段读写、零值初始化、写屏障（与它的预索引地址）、局部函数调用的同一位实参上；用到它的每个局部函数体里，
/// 那个形参也只当字段的接收者或写屏障的地址；这些局部函数全部建得出来。否则原样交给旧路（形参留着）。
/// </para>
/// </summary>
public static partial class DisplayClassLambdaFolding
{
    /// <summary>局部函数的第 <paramref name="Parameter"/> 个实参是外层局部 <paramref name="Local"/> 这个结构体闭包；<paramref name="Fields"/>：字段 → 捕获。</summary>
    private sealed record StructClosure(int Local, int Parameter, IReadOnlyDictionary<string, SemanticExpression> Fields);

    /// <summary>
    /// 迭代器 / async 方法里的结构体闭包要跨 yield 活着，Roslyn 把它提升成状态机的字段（<c>this.&lt;&gt;8__1</c>），调用局部函数时交出这个字段的地址。
    /// 状态机折回宿主之后提升的字段就是局部变量：先把它当成局部，走同一条结构体闭包的路；局部函数没全部建出来时（实例还在），整趟不算，按原样重做。
    /// </summary>
    private static DisplayClassLambdaFoldingResult? ApplyStructClosuresOfStateMachine(SemanticMethod method, IClosureMethodResolver closures)
    {
        if (!IsStateMachineName(method.Method.DeclaringType.Name))
        {
            return null;
        }

        var nextId = NextScalarLocalId(method);
        var fresh = new Dictionary<FieldKey, SemanticExpression.Local>(FieldKey.ByDeclaringAndName);
        var localized = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: SemanticExpression.Parameter { Index: -1 },
                    Type: TypeConstraint.ManagedValue { Type: var type },
                    Key: var key
                } field
                || !IsDisplayClassName(type.Name))
            {
                return expression;
            }

            if (!fresh.TryGetValue(key, out var local))
            {
                local = new SemanticExpression.Local(nextId++, null, field.Type, field.Evidence);
                fresh[key] = local;
            }

            return local;
        });
        if (fresh.Count == 0)
        {
            return null;
        }

        // 这颗值抄进寄存器又没人读（`x1 = this.<>8__1`，按地址传的时候算出来的）：不是用处。
        var ids = fresh.Values.Select(local => local.Id).ToHashSet();
        var read = new Dictionary<int, int>();
        foreach (var statement in localized.Blocks.SelectMany(block => block.Statements))
        {
            SemanticSubstitution.CountUses(statement, read);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in localized.Blocks)
        {
            var kept = block.Statements.Where(statement => statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: SemanticExpression.Local source
            } || !ids.Contains(((SemanticExpression.Local)((SemanticStatement.Assign)statement).Value).Id)
                || read.ContainsKey(((SemanticExpression.Local)((SemanticStatement.Assign)statement).Target).Id)).ToImmutableArray();
            if (kept.Length != block.Statements.Length)
            {
                rewritten[block.Id] = block with { Statements = kept };
            }
        }

        var result = ApplyCore(rewritten.Count == 0 ? localized : SemanticReachability.KeepReachable(localized, rewritten), closures);
        return result.Method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All)
            .Any(expression => expression is SemanticExpression.Local local && ids.Contains(local.Id))
                ? null
                : result;
    }

    /// <summary>
    /// 找出外层里的结构体闭包、先把用到它们的局部函数建好（成功的放进 <paramref name="declarations"/>），返回成功的局部函数键 → 闭包。
    /// 外层本身在 <see cref="RewriteStructClosureHosts"/> 里改。
    /// </summary>
    private static Dictionary<MethodKey, StructClosure> PrepareStructClosures(
        SemanticMethod method,
        TypeKey enclosing,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlySet<int> enclosingLocals,
        IReadOnlyDictionary<string, SemanticExpression> enclosingValues,
        IReadOnlyDictionary<int, Dictionary<string, SemanticExpression>> captures,
        IClosureMethodResolver closures,
        HashSet<int> displayLocals,
        Dictionary<MethodKey, (string Name, SemanticExpression.Lambda Body, TypeConstraint ReturnType)> declarations)
    {
        var accepted = new Dictionary<MethodKey, StructClosure>();
        var statements = method.Blocks.SelectMany(block => block.Statements).ToList();
        var sites = new Dictionary<int, Dictionary<MethodKey, (int Index, SemanticExpression.Call Sample)>>();
        var conflicting = new HashSet<int>();
        foreach (var expression in statements.SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.Call { Method: { } key } call || LocalFunctionName(key.Name) is null)
            {
                continue;
            }

            for (var index = 0; index < call.Arguments.Length; index++)
            {
                if (call.Arguments[index] is not SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var type } } local
                    || !IsDisplayClassName(type.Name))
                {
                    continue;
                }

                if (!sites.TryGetValue(local.Id, out var keys))
                {
                    keys = [];
                    sites[local.Id] = keys;
                }

                if (keys.TryGetValue(key, out var seen) && seen.Index != index)
                {
                    conflicting.Add(local.Id);
                }

                keys[key] = (index, call);
            }
        }

        if (sites.Count == 0)
        {
            return accepted;
        }

        var assignedParameters = new HashSet<int>();
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign assign
                && RootParameter(assign.Target) is { } mutatedParam)
            {
                assignedParameters.Add(mutatedParam);
            }

            foreach (var byRefArg in ByRefArguments(statement))
            {
                if (RootParameter(byRefArg) is { } byRefParam)
                {
                    assignedParameters.Add(byRefParam);
                }
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.AddressOf { Target: var addrTarget }
                    && RootParameter(addrTarget) is { } addrParam)
                {
                    assignedParameters.Add(addrParam);
                }
                else if (expr is SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedValue } recv }
                    && RootParameter(recv) is { } structParam)
                {
                    assignedParameters.Add(structParam);
                }
            }
        }

        foreach (var parameter in method.Parameters)
        {
            if (parameter.Type is TypeConstraint.ManagedByRef)
            {
                assignedParameters.Add(parameter.Index);
            }
        }

        var nextId = NextScalarLocalId(method);
        foreach (var (id, keys) in sites)
        {
            SemanticStatement? blocking = null;
            if (conflicting.Contains(id) || !OnlyStructClosureUses(statements, id, keys, out blocking))
            {
                TraceClosure($"结构体闭包 #{id} 在外层还有别的用处，不展开：{blocking}");
                continue;
            }

            // 字段：外层写进去的值（连同所在块与位置），与外层/每个局部函数体里经该结构体闭包的全部读写与变异。
            var hostWrites = new Dictionary<string, List<(int Block, int Index, SemanticExpression Value)>>(StringComparer.Ordinal);
            var types = new Dictionary<string, SemanticExpression.Field>(StringComparer.Ordinal);
            var bodyWrites = new HashSet<string>(StringComparer.Ordinal);
            foreach (var block in method.Blocks)
            {
                for (var position = 0; position < block.Statements.Length; position++)
                {
                    var statement = block.Statements[position];
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local { Id: var owner } } written, Value: var value }
                        && owner == id)
                    {
                        (hostWrites.TryGetValue(written.Key.Name, out var list) ? list : hostWrites[written.Key.Name] = []).Add((block.Id, position, value));
                    }
                    else if (statement is SemanticStatement.Assign { Target: var nestedTarget }
                        && RootStructClosureField(nestedTarget, localId: id, paramIndex: null) is { } nestedHostField)
                    {
                        // 例如 `closure.vec.x = 1;` 或 `closure.<>4__this.x = 1;`：属于外层对该字段的变异！
                        bodyWrites.Add(nestedHostField);
                    }

                    // 外层将 `closure.x` 以 ref/out、AddressOf 或值类型变异方法接收者传出：不能当 ImmutableCapture 转发！
                    foreach (var byRefArg in ByRefArguments(statement))
                    {
                        if (RootStructClosureField(byRefArg, localId: id, paramIndex: null) is { } byRefField)
                        {
                            bodyWrites.Add(byRefField);
                        }
                    }

                    foreach (var expr in SemanticExpressionWalk.All(statement))
                    {
                        if (expr is SemanticExpression.Field { Receiver: SemanticExpression.Local { Id: var receiver } } field && receiver == id)
                        {
                            types.TryAdd(field.Key.Name, field);
                        }
                        else if (expr is SemanticExpression.AddressOf { Target: var addrTarget }
                            && RootStructClosureField(addrTarget, localId: id, paramIndex: null) is { } addrField)
                        {
                            bodyWrites.Add(addrField);
                        }
                        else if (expr is SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedValue } structRecv }
                            && RootStructClosureField(structRecv, localId: id, paramIndex: null) is { } mutField)
                        {
                            bodyWrites.Add(mutField);
                        }
                    }
                }
            }

            var bodies = new Dictionary<MethodKey, SemanticMethod>();
            var resolved = true;
            foreach (var (key, (index, _)) in keys)
            {
                if (closures.ResolveClosure(MethodUsage(key), enclosing) is not { } closure)
                {
                    resolved = false;
                    break;
                }

                bodies[key] = closure;
                ScanStructClosureBody(closure.Blocks.SelectMany(block => block.Statements), index, bodyWrites, types);
            }

            if (!resolved)
            {
                continue;
            }

            var map = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
            var firstId = nextId;
            foreach (var (name, field) in types)
            {
                var userName = CompilerGeneratedNames.UserCaptureName(name);
                map[name] = !bodyWrites.Contains(name) && ImmutableCapture(hostWrites.GetValueOrDefault(name), assignedParameters) is { } value
                    ? value
                    : new SemanticExpression.Local(nextId++, userName ?? name, field.Type, field.Evidence);
            }

            var built = new Dictionary<MethodKey, (string Name, SemanticExpression.Lambda Body, TypeConstraint ReturnType)>();
            foreach (var (key, (index, sample)) in keys)
            {
                var closure = new StructClosure(id, index, map);
                if (LocalFunctionName(key.Name) is not { } name
                    || !TryBuildLocalFunction(sample, name, enclosing, assignments, enclosingLocals, enclosingValues, captures, closures, displayLocals, out var body, out var returnType, closure))
                {
                    built.Clear();
                    break;
                }

                built[key] = (name, body, returnType);
            }

            if (built.Count != keys.Count)
            {
                nextId = firstId;
                TraceClosure($"结构体闭包 #{id} 的局部函数建不出来，不展开");
                continue;
            }

            foreach (var (key, declaration) in built)
            {
                declarations[key] = declaration;
                accepted[key] = new StructClosure(id, keys[key].Index, map);
            }
        }

        return accepted;
    }

    /// <summary>
    /// 外层里结构体闭包的整份拷贝：<c>copy = closure; …; x = copy.floors;</c>（GameCamera.PushOutOfColliders）。二进制里是调用之后
    /// 从闭包栈槽读出偏移 0 的那个字段放进 callee-saved 寄存器、几块之后才用；访存那边把这次 ldr 定成了读整个结构体，
    /// 用处成了取字段，要到后面的字段前推才收掉——那时闭包早已折过。拷贝只有这一次定义、别处只当字段读的接收者时，
    /// 在拷贝处只读出用到的那几个字段（<c>t = closure.floors</c>），后面的 <c>copy.floors</c> 读 <c>t</c>：值就是拷贝那一刻的字段，
    /// 不用管中间有没有写闭包。
    /// </summary>
    private static SemanticMethod ForwardStructClosureCopies(SemanticMethod method)
    {
        var statements = method.Blocks.SelectMany(block => block.Statements).ToList();
        var closuresPassed = statements
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Call>()
            .Where(call => call.Method is { } key && LocalFunctionName(key.Name) is not null)
            .SelectMany(call => call.Arguments)
            .OfType<SemanticExpression.Local>()
            .Where(local => local.Type is TypeConstraint.ManagedValue { Type: var type } && IsDisplayClassName(type.Name))
            .Select(local => local.Id)
            .ToHashSet();
        if (closuresPassed.Count == 0)
        {
            return method;
        }

        var definitions = new Dictionary<int, List<SemanticStatement.Assign>>();
        var occurrences = new Dictionary<int, int>();
        var asReceiver = new Dictionary<int, int>();
        var fieldWrites = new HashSet<int>();
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                (definitions.TryGetValue(target.Id, out var list) ? list : definitions[target.Id] = []).Add(assign);
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local written } })
            {
                fieldWrites.Add(written.Id);
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local local)
                {
                    occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
                }
                else if (expression is SemanticExpression.Field { Receiver: SemanticExpression.Local receiver })
                {
                    asReceiver[receiver.Id] = asReceiver.GetValueOrDefault(receiver.Id) + 1;
                }
            }
        }

        // 拷贝 → 它被读到的字段（按首次出现的顺序）。
        var copies = new Dictionary<int, (SemanticStatement.Assign Copy, List<SemanticExpression.Field> Fields)>();
        foreach (var (id, defined) in definitions)
        {
            if (defined is not [{ Value: SemanticExpression.Local source } copy]
                || !closuresPassed.Contains(source.Id)
                || source.Id == id
                || fieldWrites.Contains(id)
                || occurrences.GetValueOrDefault(id) != 1 + asReceiver.GetValueOrDefault(id))
            {
                continue;
            }

            var fields = new List<SemanticExpression.Field>();
            foreach (var field in statements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Field>())
            {
                if (field.Receiver is SemanticExpression.Local { Id: var owner } && owner == id
                    && !fields.Any(seen => FieldKey.TokenCompatibleEquals(seen.Key, field.Key)))
                {
                    fields.Add(field);
                }
            }

            if (fields.Count > 0)
            {
                copies[id] = (copy, fields);
            }
        }

        if (copies.Count == 0)
        {
            return method;
        }

        var nextId = NextScalarLocalId(method);
        var scalars = new Dictionary<(int Copy, FieldKey Field), SemanticExpression.Local>(ClosureScalarKeyComparer.Instance);
        foreach (var (id, (_, fields)) in copies)
        {
            foreach (var field in fields)
            {
                scalars[(id, field.Key)] = new SemanticExpression.Local(nextId++, null, field.Type, field.Evidence);
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var next = new List<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local source } assign
                    && copies.TryGetValue(target.Id, out var copy)
                    && ReferenceEquals(copy.Copy, assign))
                {
                    foreach (var field in copy.Fields)
                    {
                        next.Add(new SemanticStatement.Assign(scalars[(target.Id, field.Key)], field with { Receiver = source }, assign.Evidence));
                    }

                    changed = true;
                    continue;
                }

                var mapped = SemanticExpressionMap.Map(statement, expression =>
                    expression is SemanticExpression.Field { Receiver: SemanticExpression.Local { Id: var owner } } field
                    && scalars.TryGetValue((owner, field.Key), out var scalar)
                        ? scalar
                        : expression);
                changed |= !ReferenceEquals(mapped, statement);
                next.Add(mapped);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, [.. next], block.ExceptionSuccessors);
            }
        }

        TraceClosure($"结构体闭包的整份拷贝拆成了 {scalars.Count} 个字段读");
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 单字段结构体闭包（例如 <c>struct __c__DisplayClass0_0 { public Foo x; }</c>）按 ECMA-335 布局只有偏移 0 上一个字段：
    /// 帧恢复遇到从同一栈槽直接读出的 8 字节指针/标量时常直接定成整颗结构体局部，导致把该字段传给普通方法/构造器时写成
    /// <c>new Bar(display)</c> 或 <c>Baz((Foo)(object)display)</c>，进而触发 <see cref="OnlyStructClosureUses"/> 否决标量展开。
    /// 若某个结构体闭包局部在本方法里只访问过唯一一个标量/引用字段 <c>f</c>，则把除局部函数闭包实参位和结构体自身簿记外
    /// 对该局部的值读取统一还原为 <c>display.f</c>。
    /// </summary>
    private static SemanticMethod NormalizeSingleFieldStructClosureReads(SemanticMethod method)
    {
        var statements = method.Blocks.SelectMany(block => block.Statements).ToList();
        var passedSites = new Dictionary<int, HashSet<(MethodKey Method, int ArgIndex)>>();
        foreach (var call in statements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Call>())
        {
            if (call.Method is not { } key || LocalFunctionName(key.Name) is null)
            {
                continue;
            }

            for (var index = 0; index < call.Arguments.Length; index++)
            {
                if (call.Arguments[index] is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var type } } local
                    && IsDisplayClassName(type.Name))
                {
                    (passedSites.TryGetValue(local.Id, out var set) ? set : passedSites[local.Id] = []).Add((key, index));
                }
            }
        }

        if (passedSites.Count == 0)
        {
            return method;
        }

        var singleField = new Dictionary<int, SemanticExpression.Field>();
        foreach (var id in passedSites.Keys)
        {
            SemanticExpression.Field? seenField = null;
            var multiple = false;
            foreach (var field in statements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Field>())
            {
                if (field.Receiver is SemanticExpression.Local { Id: var owner } && owner == id)
                {
                    if (seenField is null)
                    {
                        seenField = field;
                    }
                    else if (!string.Equals(seenField.Key.Name, field.Key.Name, StringComparison.Ordinal))
                    {
                        multiple = true;
                        break;
                    }
                }
            }

            if (!multiple
                && seenField is not null
                && seenField.Type is TypeConstraint.ManagedReference or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
            {
                singleField[id] = seenField;
            }
        }

        if (singleField.Count == 0)
        {
            return method;
        }

        SemanticExpression RewriteExpr(SemanticExpression expr, bool inStructClosureReceiver)
        {
            switch (expr)
            {
                case SemanticExpression.Field field:
                    var isClosureRec = field.Receiver is SemanticExpression.Local { Id: var rid } && singleField.ContainsKey(rid);
                    return field.Receiver is { } rec
                        ? field with { Receiver = RewriteExpr(rec, isClosureRec) }
                        : field;
                case SemanticExpression.Call call:
                {
                    var nextRec = call.Receiver is { } r ? RewriteExpr(r, false) : null;
                    var changedArgs = false;
                    var argBuilder = ImmutableArray.CreateBuilder<SemanticExpression>(call.Arguments.Length);
                    for (var i = 0; i < call.Arguments.Length; i++)
                    {
                        var arg = call.Arguments[i];
                        var isClosureArg = call.Method is { } mkey
                            && arg is SemanticExpression.Local { Id: var aid }
                            && passedSites.TryGetValue(aid, out var siteSet)
                            && siteSet.Contains((mkey, i));
                        var mappedArg = isClosureArg ? arg : RewriteExpr(arg, false);
                        changedArgs |= !ReferenceEquals(mappedArg, arg);
                        argBuilder.Add(mappedArg);
                    }

                    return !changedArgs && ReferenceEquals(nextRec, call.Receiver)
                        ? call
                        : call with { Receiver = nextRec, Arguments = argBuilder.MoveToImmutable() };
                }
                case SemanticExpression.NewObject created:
                {
                    var nextArgs = created.Arguments.Select(a => RewriteExpr(a, false)).ToImmutableArray();
                    return Enumerable.SequenceEqual(nextArgs, created.Arguments, ReferenceEqualityComparer.Instance)
                        ? created
                        : created with { Arguments = nextArgs };
                }
                case SemanticExpression.Unary { Operator: "cast", Operand: var inner } unary:
                {
                    var mappedInner = RewriteExpr(inner, false);
                    if (!ReferenceEquals(mappedInner, inner)
                        && mappedInner is SemanticExpression.Field f
                        && unary.Type.Equals(f.Type))
                    {
                        return f;
                    }

                    return ReferenceEquals(mappedInner, inner) ? unary : unary with { Operand = mappedInner };
                }
                case SemanticExpression.Unary unary:
                {
                    var mappedInner = RewriteExpr(unary.Operand, false);
                    return ReferenceEquals(mappedInner, unary.Operand) ? unary : unary with { Operand = mappedInner };
                }
                case SemanticExpression.Binary binary:
                {
                    var left = RewriteExpr(binary.Left, false);
                    var right = RewriteExpr(binary.Right, false);
                    return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                        ? binary
                        : binary with { Left = left, Right = right };
                }
                case SemanticExpression.ArrayElement element:
                {
                    var arr = RewriteExpr(element.Array, false);
                    var idx = RewriteExpr(element.Index, false);
                    var sec = element.Second is { } s ? RewriteExpr(s, false) : null;
                    var extra = element.ExtraIndices.IsDefaultOrEmpty
                        ? element.ExtraIndices
                        : element.ExtraIndices.Select(e => RewriteExpr(e, false)).ToImmutableArray();
                    return ReferenceEquals(arr, element.Array)
                        && ReferenceEquals(idx, element.Index)
                        && ReferenceEquals(sec, element.Second)
                        && (extra.IsDefaultOrEmpty || Enumerable.SequenceEqual(extra, element.ExtraIndices, ReferenceEqualityComparer.Instance))
                        ? element
                        : element with { Array = arr, Index = idx, Second = sec, ExtraIndices = extra };
                }
                case SemanticExpression.NewArray newArray:
                {
                    var len = RewriteExpr(newArray.Length, false);
                    var extra = newArray.ExtraLengths.IsDefaultOrEmpty
                        ? newArray.ExtraLengths
                        : newArray.ExtraLengths.Select(e => RewriteExpr(e, false)).ToImmutableArray();
                    var elems = newArray.Elements.IsDefaultOrEmpty
                        ? newArray.Elements
                        : newArray.Elements.Select(e => RewriteExpr(e, false)).ToImmutableArray();
                    return ReferenceEquals(len, newArray.Length)
                        && (extra.IsDefaultOrEmpty || Enumerable.SequenceEqual(extra, newArray.ExtraLengths, ReferenceEqualityComparer.Instance))
                        && (elems.IsDefaultOrEmpty || Enumerable.SequenceEqual(elems, newArray.Elements, ReferenceEqualityComparer.Instance))
                        ? newArray
                        : newArray with { Length = len, ExtraLengths = extra, Elements = elems };
                }
                case SemanticExpression.StackAlloc stackAlloc:
                {
                    var count = RewriteExpr(stackAlloc.Count, false);
                    return ReferenceEquals(count, stackAlloc.Count) ? stackAlloc : stackAlloc with { Count = count };
                }
                case SemanticExpression.Dereference deref:
                {
                    var ptr = RewriteExpr(deref.Pointer, false);
                    return ReferenceEquals(ptr, deref.Pointer) ? deref : deref with { Pointer = ptr };
                }
                case SemanticExpression.AddressOf addrOf:
                {
                    var tgt = RewriteExpr(addrOf.Target, false);
                    return ReferenceEquals(tgt, addrOf.Target) ? addrOf : addrOf with { Target = tgt };
                }
                case SemanticExpression.Lambda lambda:
                {
                    var body = lambda.Body.IsDefaultOrEmpty
                        ? lambda.Body
                        : [.. lambda.Body.Select(RewriteStmt)];
                    SemanticMethod? graph = null;
                    if (lambda.Graph is { } g)
                    {
                        var rebuilt = new SemanticMethod(g.Method, g.IsStatic, g.ReturnType, g.Parameters)
                        {
                            EntryBlockId = g.EntryBlockId
                        };
                        var gChanged = false;
                        foreach (var gb in g.Blocks)
                        {
                            var stmts = gb.Statements.Select(RewriteStmt).ToImmutableArray();
                            gChanged |= !Enumerable.SequenceEqual(stmts, gb.Statements, ReferenceEqualityComparer.Instance);
                            rebuilt.AddBlock(new SemanticBlock(gb.Id, stmts, gb.ExceptionSuccessors));
                        }

                        if (gChanged)
                        {
                            foreach (var diag in g.Diagnostics.Items)
                            {
                                rebuilt.Diagnostics.Add(diag);
                            }

                            graph = rebuilt;
                        }
                        else
                        {
                            graph = g;
                        }
                    }

                    var structured = lambda.StructuredBody is { } st
                        ? Structuring.StructuredExpressionMap.Map(
                            st,
                            e => RewriteExpr(e, false),
                            RewriteStmt)
                        : null;
                    return (body.IsDefaultOrEmpty || Enumerable.SequenceEqual(body, lambda.Body, ReferenceEqualityComparer.Instance))
                        && ReferenceEquals(graph, lambda.Graph)
                        && ReferenceEquals(structured, lambda.StructuredBody)
                        ? lambda
                        : lambda with { Body = body, Graph = graph, StructuredBody = structured };
                }
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                {
                    var nextArgs = intrinsic.Arguments.Select(a => RewriteExpr(a, false)).ToImmutableArray();
                    return Enumerable.SequenceEqual(nextArgs, intrinsic.Arguments, ReferenceEqualityComparer.Instance)
                        ? intrinsic
                        : intrinsic with { Arguments = nextArgs };
                }
                case SemanticExpression.Await awaitExpr:
                {
                    var inner = RewriteExpr(awaitExpr.Expression, false);
                    return ReferenceEquals(inner, awaitExpr.Expression) ? awaitExpr : awaitExpr with { Expression = inner };
                }
                case SemanticExpression.Local local when !inStructClosureReceiver && singleField.TryGetValue(local.Id, out var template):
                    return template with { Receiver = local, Evidence = local.Evidence };
                default:
                    return expr;
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var next = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (singleField.Keys.Any(id => IsStructClosureBookkeeping(statement, id)))
                {
                    next.Add(statement);
                    continue;
                }

                SemanticStatement mapped = RewriteStmt(statement);
                changed |= !ReferenceEquals(mapped, statement);
                next.Add(mapped);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, next.MoveToImmutable(), block.ExceptionSuccessors);
            }
        }

        SemanticStatement RewriteStmt(SemanticStatement statement) =>
            statement switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var targetId } } assign when singleField.ContainsKey(targetId) =>
                    assign with { Value = RewriteExpr(assign.Value, false) },
                SemanticStatement.Assign assign =>
                    assign with { Target = RewriteExpr(assign.Target, false), Value = RewriteExpr(assign.Value, false) },
                SemanticStatement.Expression exprStmt =>
                    exprStmt with { Value = RewriteExpr(exprStmt.Value, false) },
                SemanticStatement.Return { Value: { } val } ret =>
                    ret with { Value = RewriteExpr(val, false) },
                SemanticStatement.Throw thrown =>
                    thrown with { Value = RewriteExpr(thrown.Value, false) },
                SemanticStatement.ConditionalBranch branch =>
                    branch with { Condition = RewriteExpr(branch.Condition, false) },
                SemanticStatement.IndirectBranch indirect =>
                    indirect with { Target = RewriteExpr(indirect.Target, false) },
                SemanticStatement.StoreIntrinsic store =>
                    store with { Arguments = [.. store.Arguments.Select(a => RewriteExpr(a, false))] },
                _ => statement
            };

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static void ScanStructClosureBody(
        IEnumerable<SemanticStatement> statements,
        int paramIndex,
        HashSet<string> bodyWrites,
        Dictionary<string, SemanticExpression.Field> types)
    {
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign { Target: var target }
                && RootStructClosureField(target, localId: null, paramIndex: paramIndex) is { } writtenField)
            {
                bodyWrites.Add(writtenField);
            }

            foreach (var byRefArg in ByRefArguments(statement))
            {
                if (RootStructClosureField(byRefArg, localId: null, paramIndex: paramIndex) is { } byRefField)
                {
                    bodyWrites.Add(byRefField);
                }
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Index: var receiver } } field
                        when receiver == paramIndex:
                        types.TryAdd(field.Key.Name, field);
                        break;
                    case SemanticExpression.AddressOf { Target: var addrTarget }
                        when RootStructClosureField(addrTarget, localId: null, paramIndex: paramIndex) is { } addrField:
                        bodyWrites.Add(addrField);
                        break;
                    case SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedValue } structRecv }
                        when RootStructClosureField(structRecv, localId: null, paramIndex: paramIndex) is { } mutField:
                        bodyWrites.Add(mutField);
                        break;
                    case SemanticExpression.Lambda nested:
                        ScanStructClosureBody(nested.BodyStatements, paramIndex, bodyWrites, types);
                        break;
                }
            }
        }
    }

    /// <summary>
    /// 剥离嵌套值类型字段链（如 <c>closure.vec.x</c> / <c>closure.&lt;&gt;4__this.x</c>），返回直接落在结构体闭包上的字段名；
    /// 若经引用类型字段再写其成员（如 <c>closure.obj.prop = v</c>），则闭包字段本身未被变异，返回 null。
    /// </summary>
    private static string? RootStructClosureField(SemanticExpression expression, int? localId, int? paramIndex)
    {
        var chain = new List<SemanticExpression.Field>();
        var current = expression;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } f)
        {
            chain.Add(f);
            current = receiver;
        }

        if (chain.Count == 0)
        {
            return null;
        }

        var rootMatches = (localId is { } lid && current is SemanticExpression.Local loc && loc.Id == lid)
            || (paramIndex is { } pid && current is SemanticExpression.Parameter param && param.Index == pid);
        if (!rootMatches)
        {
            return null;
        }

        var directField = chain[^1];
        if (chain.Count >= 2 && directField.Type is TypeConstraint.ManagedReference)
        {
            return null;
        }

        return directField.Key.Name;
    }

    /// <summary>
    /// 外层写进这个字段的都是同一个不会变的值——<c>this</c>，或从没被改写过的形参（Roslyn 把捕获的形参抄进闭包：
    /// <c>closure.from = from</c>）——时就是那个值本身，捕获不必另开局部。结构体闭包整颗清零，同一块里先于它的清零写
    /// （<c>closure.&lt;&gt;4__this = 0; closure.&lt;&gt;4__this = this</c>）不算另一个值。体里也写过的字段不在此列（调用方判）。
    /// </summary>
    private static SemanticExpression? ImmutableCapture(
        IReadOnlyList<(int Block, int Index, SemanticExpression Value)>? writes,
        IReadOnlySet<int> assignedParameters)
    {
        bool Immutable(SemanticExpression value) =>
            IsThis(value) || value is SemanticExpression.Parameter { Index: >= 0 } parameter && !assignedParameters.Contains(parameter.Index);
        static bool Zero(SemanticExpression value) =>
            value is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var bits) && bits == 0;
        if (writes is null || writes.FirstOrDefault(write => !Zero(write.Value)) is not { Value: { } first } real || !Immutable(first))
        {
            return null;
        }

        foreach (var write in writes)
        {
            var same = IsThis(first) ? IsThis(write.Value) : write.Value is SemanticExpression.Parameter { Index: var index } && index == ((SemanticExpression.Parameter)first).Index;
            var initializes = Zero(write.Value) && write.Block == real.Block && write.Index < real.Index;
            if (!same && !initializes)
            {
                return null;
            }
        }

        return first;
    }

    /// <summary>外层里这个局部只出现在字段读写、零值初始化、写屏障与它的地址、局部函数调用的那一位实参上。</summary>
    private static bool OnlyStructClosureUses(
        IReadOnlyList<SemanticStatement> statements,
        int id,
        IReadOnlyDictionary<MethodKey, (int Index, SemanticExpression.Call Sample)> keys,
        out SemanticStatement? blocking)
    {
        blocking = null;
        foreach (var statement in statements)
        {
            if (IsStructClosureBookkeeping(statement, id))
            {
                continue;
            }

            var masked = SemanticExpressionMap.Map(statement, expression => expression switch
            {
                SemanticExpression.Field { Receiver: SemanticExpression.Local { Id: var owner } } when owner == id =>
                    new SemanticExpression.Constant(0L, expression.Type, expression.Evidence),
                SemanticExpression.Call { Method: { } key } call when keys.TryGetValue(key, out var site)
                    && site.Index < call.Arguments.Length
                    && call.Arguments[site.Index] is SemanticExpression.Local { Id: var passed }
                    && passed == id =>
                    call with { Arguments = call.Arguments.SetItem(site.Index, new SemanticExpression.Constant(0L, call.Arguments[site.Index].Type, call.Evidence)) },
                _ => expression
            });
            if (SemanticExpressionWalk.All(masked).Any(expression => expression is SemanticExpression.Local { Id: var other } && other == id))
            {
                blocking = statement;
                return false;
            }
        }

        return true;
    }

    /// <summary>零值初始化（<c>closure = default</c>）、写屏障（地址是它本身或它的字段地址）、只喂写屏障的预索引地址。</summary>
    private static bool IsStructClosureBookkeeping(SemanticStatement statement, int id) =>
        statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" } } =>
                target == id,
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier", Arguments: [var address, ..] } } =>
                AddressOf(address, root => root is SemanticExpression.Local { Id: var local } && local == id),
            _ => false
        };

    /// <summary>地址是这个值本身，或它加一个常数（<c>ptr.add(closure, 8)</c>：字段的地址）。</summary>
    private static bool AddressOf(SemanticExpression address, Func<SemanticExpression, bool> isRoot) =>
        isRoot(address)
        || address is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var root, SemanticExpression.Constant] } && isRoot(root);

    /// <summary>
    /// 局部函数体里的结构体闭包形参：字段读写换成捕获，写屏障去掉，形参从参数表里拿掉。形参还有别的用处（含没有捕获的字段）就不收；
    /// 体里写过的字段不会捕获成 this / 形参（<see cref="ImmutableCapture"/> 的调用方先排除了）。
    /// </summary>
    private static bool TryScalarizeStructParameter(SemanticExpression.Lambda lambda, StructClosure closure, out SemanticExpression.Lambda scalarized)
    {
        scalarized = lambda;
        if (closure.Parameter >= lambda.Parameters.Length)
        {
            return false;
        }

        var parameter = lambda.Parameters[closure.Parameter].Index;
        bool IsClosure(SemanticExpression expression) => expression is SemanticExpression.Parameter { Index: var index } && index == parameter;
        // 嵌套局部函数转发同一个结构体闭包形参（如 SetupSeparator(..., ref d0) 调 SetupEventIsOver(ref d0)）：
        // 递归先展开嵌套局部函数体里的对应形参，再把所有调它的 LocalFunction 调用点上的该实参去掉。
        if (!TryScalarizeForwardedNestedLocalFunctions(lambda, closure, parameter, out lambda))
        {
            return false;
        }

        bool Bookkeeping(SemanticStatement statement) =>
            statement is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier", Arguments: [var address, ..] } }
            && AddressOf(address, IsClosure);
        var mapped = (SemanticExpression.Lambda)SemanticExpressionMap.Map(
            lambda with
            {
                Body = lambda.Body.IsDefaultOrEmpty ? lambda.Body : [.. lambda.Body.Where(statement => !Bookkeeping(statement))],
                Graph = lambda.Graph is { } graph ? WithoutStatements(graph, Bookkeeping) : null
            },
            expression =>
            {
                if (expression is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.Name: { } name } || !IsClosure(receiver))
                {
                    return expression;
                }

                return TryCapture(closure.Fields, name, out var captured) ? captured : expression;
            });
        var leftover = false;
        SemanticExpressionMap.Map(mapped, expression =>
        {
            leftover |= IsClosure(expression);
            return expression;
        });
        if (leftover)
        {
            TraceClosure("结构体闭包形参收不掉：体里还有别的用处");
            return false;
        }

        scalarized = mapped with { Parameters = mapped.Parameters.RemoveAt(closure.Parameter) };
        return true;
    }

    /// <summary>
    /// 外层局部函数体把结构体闭包形参 <paramref name="parameter"/> 原样转传给声明在体内的嵌套局部函数
    /// （<c>local.function:Inner</c>）：检查每一处对该嵌套局部函数的调用都在同一实参位传了它，
    /// 递归把内层该形参标量替换，并同步裁掉外层各调用点与内层声明上的这一位。
    /// </summary>
    private static bool TryScalarizeForwardedNestedLocalFunctions(
        SemanticExpression.Lambda lambda,
        StructClosure closure,
        int parameter,
        out SemanticExpression.Lambda updated)
    {
        updated = lambda;
        var nestedDeclarations = new Dictionary<string, SemanticExpression.Lambda>(StringComparer.Ordinal);
        foreach (var statement in lambda.BodyStatements)
        {
            if (IsLocalFunctionDeclaration(statement, out var nestedName)
                && statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Arguments: [SemanticExpression.Lambda nestedBody] }
                })
            {
                nestedDeclarations[nestedName] = nestedBody;
            }
        }

        if (nestedDeclarations.Count == 0)
        {
            return true;
        }

        var forwardedSites = new Dictionary<string, int>(StringComparer.Ordinal);
        var conflicted = new HashSet<string>(StringComparer.Ordinal);
        foreach (var statement in lambda.BodyStatements)
        {
            if (IsLocalFunctionDeclaration(statement, out _))
            {
                continue;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is not SemanticExpression.Call { Dispatch: CallDispatch.LocalFunction, DisplayName: { } callName } call
                    || !nestedDeclarations.ContainsKey(callName))
                {
                    continue;
                }

                var matchedIndex = -1;
                for (var index = 0; index < call.Arguments.Length; index++)
                {
                    if (call.Arguments[index] is SemanticExpression.Parameter { Index: var idx } && idx == parameter)
                    {
                        if (matchedIndex >= 0)
                        {
                            conflicted.Add(callName);
                            break;
                        }

                        matchedIndex = index;
                    }
                }

                if (matchedIndex < 0)
                {
                    if (forwardedSites.ContainsKey(callName))
                    {
                        conflicted.Add(callName);
                    }

                    continue;
                }

                if (forwardedSites.TryGetValue(callName, out var existing) && existing != matchedIndex)
                {
                    conflicted.Add(callName);
                }
                else
                {
                    forwardedSites[callName] = matchedIndex;
                }
            }
        }

        foreach (var bad in conflicted)
        {
            forwardedSites.Remove(bad);
        }

        if (forwardedSites.Count == 0)
        {
            return true;
        }

        var scalarizedNested = new Dictionary<string, SemanticExpression.Lambda>(StringComparer.Ordinal);
        foreach (var (nestedName, argIndex) in forwardedSites)
        {
            if (!TryScalarizeStructParameter(
                    nestedDeclarations[nestedName],
                    closure with { Parameter = argIndex },
                    out var scalarizedInner))
            {
                return false;
            }

            scalarizedNested[nestedName] = scalarizedInner;
        }

        SemanticStatement RewriteStatement(SemanticStatement statement)
        {
            if (IsLocalFunctionDeclaration(statement, out var nestedName)
                && scalarizedNested.TryGetValue(nestedName, out var replacement)
                && statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic intrinsic
                } declStmt)
            {
                return declStmt with { Value = intrinsic with { Arguments = [replacement] } };
            }

            return SemanticExpressionMap.Map(statement, expression =>
                expression is SemanticExpression.Call { Dispatch: CallDispatch.LocalFunction, DisplayName: { } callName } call
                && forwardedSites.TryGetValue(callName, out var dropIndex)
                && dropIndex < call.Arguments.Length
                    ? call with
                    {
                        Arguments = call.Arguments.RemoveAt(dropIndex),
                        ParameterTypes = call.ParameterTypes.IsDefaultOrEmpty || dropIndex >= call.ParameterTypes.Length
                            ? call.ParameterTypes
                            : call.ParameterTypes.RemoveAt(dropIndex)
                    }
                    : expression);
        }

        if (lambda.Graph is { } graph)
        {
            var rebuilt = new SemanticMethod(graph.Method, graph.IsStatic, graph.ReturnType, graph.Parameters)
            {
                EntryBlockId = graph.EntryBlockId
            };
            foreach (var block in graph.Blocks)
            {
                rebuilt.AddBlock(new SemanticBlock(block.Id, [.. block.Statements.Select(RewriteStatement)], block.ExceptionSuccessors));
            }

            updated = lambda with { Graph = rebuilt };
        }
        else
        {
            updated = lambda with { Body = [.. lambda.Body.Select(RewriteStatement)] };
        }

        return true;
    }

    private static SemanticMethod WithoutStatements(SemanticMethod graph, Func<SemanticStatement, bool> drop)
    {
        var copy = new SemanticMethod(graph.Method, graph.IsStatic, graph.ReturnType, graph.Parameters)
        {
            EntryBlockId = graph.EntryBlockId
        };
        foreach (var block in graph.Blocks)
        {
            copy.AddBlock(block.Statements.Any(drop)
                ? new SemanticBlock(block.Id, [.. block.Statements.Where(statement => !drop(statement))], block.ExceptionSuccessors)
                : block);
        }

        return copy;
    }

    /// <summary>
    /// 外层：展开了的结构体闭包的字段读写换成捕获，零值初始化、写屏障、往捕获成 this / 形参的字段里写（那就是那个值本身）不留。
    /// 调用点上的实参在 <see cref="FoldLocalFunctions"/> 改写调用时已经去掉。
    /// </summary>
    private static SemanticMethod RewriteStructClosureHosts(SemanticMethod method, IReadOnlyDictionary<MethodKey, StructClosure> closures)
    {
        var maps = closures.Values
            .GroupBy(closure => closure.Local)
            .ToDictionary(group => group.Key, group => group.First().Fields);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var retypedCopies = new Dictionary<int, TypeConstraint>();
        foreach (var block in method.Blocks)
        {
            var statements = new List<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (maps.Keys.Any(id => IsStructClosureBookkeeping(statement, id))
                    || statement is SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local { Id: var owner }, Key.Name: { } name } }
                        && maps.TryGetValue(owner, out var fields)
                        && TryCapture(fields, name, out var forwarded)
                        && forwarded is not SemanticExpression.Local)
                {
                    changed = true;
                    continue;
                }

                var next = SemanticExpressionMap.Map(statement, expression =>
                    expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Id: var receiver }, Key.Name: { } field }
                    && maps.TryGetValue(receiver, out var captures)
                    && TryCapture(captures, field, out var captured)
                        ? captured
                        : expression);
                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local copyTarget, Value: { Type: var rhsType } }
                    && !ReferenceEquals(next, statement)
                    && copyTarget.Type is TypeConstraint.ManagedValue { Type.Name: { } copyTypeName }
                    && copyTypeName.Contains("DisplayClass", StringComparison.Ordinal)
                    && rhsType is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
                    && !(rhsType is TypeConstraint.ManagedValue { Type.Name: { } rhsTypeName }
                        && rhsTypeName.Contains("DisplayClass", StringComparison.Ordinal)))
                {
                    retypedCopies[copyTarget.Id] = rhsType;
                }

                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, [.. statements], block.ExceptionSuccessors);
            }
        }

        var updated = rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        if (retypedCopies.Count > 0)
        {
            updated = SemanticExpressionMap.Map(updated, expression =>
                expression is SemanticExpression.Local local && retypedCopies.TryGetValue(local.Id, out var newType)
                    ? local with { Type = newType }
                    : expression);
        }

        return InitializeUnassignedStructClosureCaptures(updated, method, maps, closures);
    }

    private static SemanticMethod InitializeUnassignedStructClosureCaptures(
        SemanticMethod updated,
        SemanticMethod original,
        IReadOnlyDictionary<int, IReadOnlyDictionary<string, SemanticExpression>> maps,
        IReadOnlyDictionary<MethodKey, StructClosure> closures)
    {
        var scalarLocals = new Dictionary<int, (int Owner, SemanticExpression.Local Local)>();
        foreach (var (owner, fields) in maps)
        {
            foreach (var expr in fields.Values)
            {
                if (expr is SemanticExpression.Local local)
                {
                    scalarLocals.TryAdd(local.Id, (owner, local));
                }
            }
        }

        if (scalarLocals.Count == 0)
        {
            return updated;
        }

        var tracked = scalarLocals.Keys.ToHashSet();
        var unassigned = DefiniteAssignment.UnassignedReads(
            updated,
            tracked,
            expression => expression is SemanticExpression.Call { Method: { } called }
                && closures.TryGetValue(called, out var closure)
                    ? [.. closure.Fields.Values.OfType<SemanticExpression.Local>().Select(l => l.Id)]
                    : []);
        if (unassigned.Count == 0)
        {
            return updated;
        }

        var initsByOwner = new Dictionary<int, List<SemanticStatement>>();
        foreach (var id in unassigned.Order())
        {
            var (owner, local) = scalarLocals[id];
            if (!initsByOwner.TryGetValue(owner, out var list))
            {
                list = [];
                initsByOwner[owner] = list;
            }

            list.Add(new SemanticStatement.Assign(
                local,
                new SemanticExpression.RuntimeIntrinsic("Default", [], local.Type, local.Evidence),
                local.Evidence));
        }

        var placementBlockByOwner = new Dictionary<int, int>();
        foreach (var block in original.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var owner in initsByOwner.Keys)
                {
                    if (!placementBlockByOwner.ContainsKey(owner) && IsStructClosureBookkeeping(stmt, owner))
                    {
                        placementBlockByOwner[owner] = block.Id;
                    }
                }
            }
        }

        var blocksById = updated.Blocks.ToDictionary(b => b.Id);
        var prepends = new Dictionary<int, List<SemanticStatement>>();
        foreach (var (owner, inits) in initsByOwner)
        {
            var targetBlock = placementBlockByOwner.TryGetValue(owner, out var found) && blocksById.ContainsKey(found)
                ? found
                : updated.EntryBlockId;
            if (!prepends.TryGetValue(targetBlock, out var bucket))
            {
                bucket = [];
                prepends[targetBlock] = bucket;
            }

            bucket.AddRange(inits);
        }

        var patched = new Dictionary<int, SemanticBlock>();
        foreach (var (blockId, inits) in prepends)
        {
            var block = blocksById[blockId];
            patched[blockId] = new SemanticBlock(block.Id, [.. inits, .. block.Statements], block.ExceptionSuccessors);
        }

        return patched.Count == 0 ? updated : SemanticReachability.KeepReachable(updated, patched);
    }

    private sealed class ClosureScalarKeyComparer : IEqualityComparer<(int Copy, FieldKey Field)>
    {
        public static readonly ClosureScalarKeyComparer Instance = new();

        public bool Equals((int Copy, FieldKey Field) x, (int Copy, FieldKey Field) y) =>
            x.Copy == y.Copy && FieldKey.ByDeclaringAndName.Equals(x.Field, y.Field);

        public int GetHashCode((int Copy, FieldKey Field) obj) =>
            HashCode.Combine(obj.Copy, FieldKey.ByDeclaringAndName.GetHashCode(obj.Field));
    }
}
