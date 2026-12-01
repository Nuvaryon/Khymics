using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ReferenceLocalRetypingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把已经能定成托管引用的 64 位 GPR 局部写回每一次使用。
///
/// AAPCS64 的类 / 接口 / 数组以外的引用就是一枚 64 位指针，il2cpp
/// （2020–6000）把 <c>Peek()</c> / 字段 / 调用结果抄进 callee-saved 之后，
/// SSA 仍把那格标成整数。发射端只看见 <c>long</c>→<c>T</c>，只能写成
/// <c>FromPointer&lt;T&gt;((long)num)</c>。定义或使用点已经是同一颗引用时，
/// 源码就是那个局部，没有这次重解释。
///
/// 32 位计数、浮点、算术、数组下标都不是指针，不动。数组局部由
/// <see cref="ArrayLocalRetyping"/> 收。不绑脚本、类型名或 Unity 版本。
/// </summary>
public static class ReferenceLocalRetyping
{
    public static ReferenceLocalRetypingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var types = Infer(method, lookup, out var boxed);
        if (types.Count == 0)
        {
            return new ReferenceLocalRetypingResult(method, 0);
        }

        // 已经定成值类型的局部读字段、调实例方法，是在用它自己的字节，同一个类型不能因此改成引用（枚举器的 metadata 查不到时就会这样）。
        foreach (var local in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>())
        {
            if (local.Type is TypeConstraint.ManagedValue { Type: var held }
                && types.TryGetValue(local.Id, out var inferred)
                && inferred is TypeConstraint.ManagedReference { Type: { } referenced }
                && (TypeKey.SameDefinition(held, referenced)
                    || held.Name == referenced.Name
                    // 元数据里就是值类型的局部装的是它自己的字节，哪种引用都不是：交给 object 形参是隐式装箱
                    // （g4 DOTweenAnimation：`Vector3 t` 逐分量写完传给 `ChangeEndValue(object, bool)`，曾成了 `object t = null; t.x = …`）；
                    // 作别的类型的方法的接收者，是「只有一个引用字段的结构体，寄存器里那一格就是这个引用」被写成了整颗值
                    // （g4 AndroidPlatformTool.GetBigoConfig：按引用传给局部函数的 `<>c__DisplayClass6_0 { builder }` 上调 `AndroidJavaObject.Call`，
                    // 整颗局部被改成 AndroidJavaObject，输出 `AndroidJavaObject t = null; t.builder = …`）——接收者由 StructHead 那趟补成首字段。
                    || lookup?.IsValueType(held, method.Method.DeclaringType) == true))
            {
                types.Remove(local.Id);
            }
        }

        if (types.Count == 0)
        {
            return new ReferenceLocalRetypingResult(method, 0);
        }

        return Retype(method, types, boxed);
    }

    /// <summary>
    /// 局部的 byref 类型是 SSA 按当时整张 φ 定的（一条路上 <c>x0 = 按引用形参</c>）：那几路折掉之后，现在赋进来的全是同一种引用，它就是那种引用，
    /// 不然发射端只能写 <c>ToPointer(new int[n])</c> 和 <c>FromPointer&lt;int[]&gt;(x)</c>（MeshUtility.GeneratePlaneTriangles）。
    /// </summary>
    public static SemanticMethod StaleByRefLocals(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var excluded = CollectUnsafeRetypeLocals(method, includeLambdaLocals: true);
        foreach (var (id, symbol) in method.Locals.Symbols)
        {
            if (symbol.IsRefLocal)
            {
                excluded.Add(id);
            }
        }

        // 任何真正按 byref 使用的局部（被解引用、按 byref 形参传递、作为 byref 返回值返回、或曾被赋予非 ManagedReference 值）
        // 都属于真实 ref 局部，绝不能剥离 ManagedByRef。
        var hasByRefOccurrence = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Return { Value: SemanticExpression.Local returned }
                && method.ReturnType is TypeConstraint.ManagedByRef)
            {
                excluded.Add(returned.Id);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } byRefLocal:
                        hasByRefOccurrence.Add(byRefLocal.Id);
                        break;
                    case SemanticExpression.Dereference { Pointer: SemanticExpression.Local ptr }:
                        excluded.Add(ptr.Id);
                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "store.unknown", Arguments.Length: > 0 } mem:
                        var addrArg = mem.Name == "store.unknown" && mem.Arguments.Length >= 2 ? mem.Arguments[1] : mem.Arguments[0];
                        if (addrArg is SemanticExpression.Local memLocal)
                        {
                            excluded.Add(memLocal.Id);
                        }

                        break;
                    case SemanticExpression.Call call:
                        if (!call.ParameterTypes.IsDefaultOrEmpty)
                        {
                            for (var i = 0; i < Math.Min(call.Arguments.Length, call.ParameterTypes.Length); i++)
                            {
                                if (call.Arguments[i] is SemanticExpression.Local arg
                                    && call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                                {
                                    excluded.Add(arg.Id);
                                }
                            }
                        }

                        break;
                }
            }
        }

        for (var round = 0; round < 4; round++)
        {
            var values = method.Blocks
                .SelectMany(block => block.Statements)
                .OfType<SemanticStatement.Assign>()
                .Where(assign => assign.Target is SemanticExpression.Local local
                    && hasByRefOccurrence.Contains(local.Id)
                    && !excluded.Contains(local.Id))
                .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
                .ToDictionary(group => group.Key, group => group.Select(assign => assign.Value.Type).ToArray());
            var chosen = values
                .Where(pair => pair.Value[0] is TypeConstraint.ManagedReference { Type: not null }
                    && pair.Value.All(type => TypeConstraintShape.Same(type, pair.Value[0])))
                .ToDictionary(pair => pair.Key, pair => pair.Value[0]);
            if (chosen.Count == 0)
            {
                break;
            }

            method = SemanticExpressionMap.Map(method, expression =>
                expression is SemanticExpression.Local local && chosen.TryGetValue(local.Id, out var type)
                    ? local with { Type = type }
                    : expression);
        }

        return RetypeFieldValueLocals(method);
    }

    /// <summary>
    /// 地址局部的每次赋值都已收成同一种标量 / 值类型字段读时，把残留的引用 / byref / 原生指针型改回字段类型，
    /// 避免发出 <c>Owner x = obj.intField;</c> 的类型错配。
    /// </summary>
    internal static SemanticMethod RetypeFieldValueLocals(SemanticMethod method)
    {
        var excluded = CollectUnsafeRetypeLocals(method, includeLambdaLocals: true);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Dereference { Pointer: SemanticExpression.Local ptr }:
                        excluded.Add(ptr.Id);
                        break;
                    case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedReference { Type: { } staleOwner } } recv, Key.DeclaringType: var fieldOwner }
                        when TypeKey.SameDefinition(staleOwner, fieldOwner):
                        excluded.Add(recv.Id);
                        break;
                    case SemanticExpression.Call { Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedReference { Type: { } staleOwner } } recv, Method: { DeclaringType: var callOwner } }
                        when !IsObject(callOwner) && TypeKey.SameDefinition(staleOwner, callOwner):
                        excluded.Add(recv.Id);
                        break;
                }
            }
        }

        var types = new Dictionary<int, TypeConstraint?>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                || excluded.Contains(target.Id))
            {
                continue;
            }

            var type = value is SemanticExpression.Field
            {
                Type: TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.ManagedValue
            } field
                ? field.Type
                : null;
            types[target.Id] = !types.TryGetValue(target.Id, out var known)
                ? type
                : known is not null && type is not null && TypeConstraintShape.Same(known, type) ? known : null;
        }

        if (!types.Values.Any(type => type is not null))
        {
            return method;
        }

        var retyped = 0;
        var mapped = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is SemanticExpression.Local
                {
                    Type: TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer
                } local
                && types.GetValueOrDefault(local.Id) is { } type)
            {
                retyped++;
                return local with { Type = type };
            }

            return expression;
        });
        return retyped == 0 ? method : mapped;
    }

    private static HashSet<int> CollectUnsafeRetypeLocals(SemanticMethod method, bool includeLambdaLocals)
    {
        var unsafeLocals = DefinitionCoverage.Uncovered(method);
        unsafeLocals.UnionWith(SemanticDefinitions.ByRefArguments(method));
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed }:
                        unsafeLocals.Add(addressed.Id);
                        break;
                    case SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary
                        when unary.Operator.Contains("addr", StringComparison.OrdinalIgnoreCase)
                            || unary.Operator is "&" or "ref" or "out":
                        unsafeLocals.Add(operand.Id);
                        break;
                    case SemanticExpression.Lambda lambda when includeLambdaLocals:
                        foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                        {
                            unsafeLocals.Add(captured.Id);
                        }

                        break;
                }
            }
        }

        return unsafeLocals;
    }

    private static IEnumerable<SemanticStatement> AllStatements(SemanticMethod method)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            yield return statement;
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.Lambda lambda)
                {
                    foreach (var bodyStmt in lambda.Body)
                    {
                        yield return bodyStmt;
                    }

                    if (lambda.Graph is { } graph)
                    {
                        foreach (var graphStmt in graph.Blocks.SelectMany(b => b.Statements))
                        {
                            yield return graphStmt;
                        }
                    }
                }
            }
        }
    }

    private static ReferenceLocalRetypingResult Retype(
        SemanticMethod method,
        IReadOnlyDictionary<int, TypeConstraint> types,
        IReadOnlySet<int>? boxed)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression =>
                    {
                        if (expression is SemanticExpression.Local local
                            && types.TryGetValue(local.Id, out var type)
                            && !TypeConstraintShape.Same(local.Type, type)
                            && (!CarriesSpecificReference(local.Type) || boxed?.Contains(local.Id) == true))
                        {
                            folded++;
                            return local with { Type = type };
                        }

                        return expression;
                    },
                    descendIntoLambdas: true);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new ReferenceLocalRetypingResult(method, 0)
            : new ReferenceLocalRetypingResult(
                rewritten.Count == 0
                    ? method
                    : SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    internal static Dictionary<int, TypeConstraint> Infer(
        SemanticMethod method,
        IInstanceFieldLookup? lookup) =>
        Infer(method, lookup, out _);

    private static Dictionary<int, TypeConstraint> Infer(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        out HashSet<int> boxedLocals)
    {
        var found = new Dictionary<int, TypeConstraint?>();
        var copies = new List<(int Destination, int Source)>();
        var unsafeLocals = CollectUnsafeRetypeLocals(method, includeLambdaLocals: false);
        var rejected = new HashSet<int>(unsafeLocals);
        var strong = new HashSet<int>();
        var context = method.Method.DeclaringType;
        // 被 return 的局部按方法体的返回类型定：折回的 async 方法 return 的是任务结果 T，不是 Task<T>。
        var returnType = AsyncStateMachineFolding.BodyReturnType(method, lookup);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            Collect(statement, returnType, found, copies, rejected, strong, lookup, context);
        }

        CollectIntegerUses(method, rejected);

        // 装过箱的值（同一栈格分路装过 double / int 的 object 载体）沿复制流到的局部只能是 object：
        // 盒子不实现那些接口，不能和别的定义一起并成 IEnumerable 一类的公共上界
        // （TinyJson 的 ParseAnonymousValue：Dictionary / List / string 与装箱的数汇到同一个返回局部）。
        var boxed = new Dictionary<int, TypeConstraint>();
        foreach (var assign in AllStatements(method).OfType<SemanticStatement.Assign>())
        {
            if (assign is { Target: SemanticExpression.Local target, Value: SemanticExpression.Unary { Operator: "box" } box })
            {
                boxed[target.Id] = box.Type;
            }
        }

        var changed = true;
        for (var round = 0; round < 64 && changed; round++)
        {
            changed = false;
            foreach (var (destination, source) in copies)
            {
                if (rejected.Contains(source))
                {
                    changed |= rejected.Add(destination);
                    if (found.ContainsKey(destination))
                    {
                        found[destination] = null;
                    }

                    continue;
                }

                if (rejected.Contains(destination))
                {
                    continue;
                }

                changed |= PropagateForward(found, strong, rejected, source, destination, lookup, context);
                changed |= PropagateBackwardUntyped(found, strong, destination, source);
            }
        }

        // 盒子流到的局部不看引用定义之间合不合得拢（IEnumerable 和 List 在没有层次信息时会被判冲突）：
        // 只要它没被当成数用过、也没被赋过明摆着不是引用的值，且覆盖/地址安全，就是 object。
        var notReference = new HashSet<int>(unsafeLocals);
        if (boxed.Count > 0)
        {
            CollectIntegerUses(method, notReference);
            foreach (var assign in AllStatements(method).OfType<SemanticStatement.Assign>())
            {
                if (assign is { Target: SemanticExpression.Local target }
                    && assign.Value is not SemanticExpression.Unary { Operator: "box" }
                    && (IsClearlyNotReference(assign.Value)
                        || IsNarrowInteger(target.Type)
                        || ManagedArrayType.IsArray(assign.Value.Type)))
                {
                    notReference.Add(target.Id);
                }
            }

            bool grew;
            do
            {
                grew = false;
                foreach (var (destination, source) in copies)
                {
                    if (!notReference.Contains(destination)
                        && boxed.TryGetValue(source, out var box)
                        && boxed.TryAdd(destination, box))
                    {
                        grew = true;
                    }
                }
            }
            while (grew);
        }

        foreach (var id in rejected)
        {
            found[id] = null;
        }

        boxedLocals = [];
        foreach (var (id, box) in boxed)
        {
            if (!notReference.Contains(id))
            {
                found[id] = box;
                boxedLocals.Add(id);
            }
        }

        return found
            .Where(entry => entry.Value is not null && CanRetypeTo(entry.Value))
            .ToDictionary(entry => entry.Key, entry => entry.Value!);
    }

    private static void Collect(
        SemanticStatement statement,
        TypeConstraint? returnType,
        Dictionary<int, TypeConstraint?> found,
        List<(int Destination, int Source)> copies,
        HashSet<int> rejected,
        HashSet<int> strong,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                if (assign.Target is SemanticExpression.Local destination)
                {
                    if (IsClearlyNotReference(assign.Value) || IsNarrowInteger(destination.Type))
                    {
                        rejected.Add(destination.Id);
                    }
                    else
                    {
                        if (destination.Type is TypeConstraint.ManagedReference { Type: { } destKey } && !IsObject(destKey))
                        {
                            Mark(found, rejected, strong, destination.Id, destination.Type, lookup, context, definite: true);
                        }

                        Mark(found, rejected, strong, destination.Id, ValueType(assign.Value, lookup, context), lookup, context, definite: true);
                    }

                    if (assign.Value is SemanticExpression.Local source)
                    {
                        copies.Add((destination.Id, source.Id));
                    }
                }
                else if (assign.Value is SemanticExpression.Local copied)
                {
                    Mark(found, rejected, strong, copied.Id, assign.Target.Type, lookup, context, definite: !IsObjectType(assign.Target.Type));
                }

                CollectExpression(assign.Target, found, copies, rejected, strong, lookup, context);
                CollectExpression(assign.Value, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticStatement.Return { Value: { } value } when value is SemanticExpression.Local returned:
                if (returnType is not null)
                {
                    Mark(found, rejected, strong, returned.Id, returnType, lookup, context, definite: !IsObjectType(returnType));
                }

                CollectExpression(value, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticStatement.Return { Value: { } returnedValue }:
                CollectExpression(returnedValue, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticStatement.Expression { Value: var expression }:
                CollectExpression(expression, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticStatement.Throw { Value: var thrown }:
                CollectExpression(thrown, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticStatement.ConditionalBranch { Condition: var condition }:
                CollectExpression(condition, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    CollectExpression(argument, found, copies, rejected, strong, lookup, context);
                }

                break;
            case SemanticStatement.IndirectBranch { Target: var target }:
                CollectExpression(target, found, copies, rejected, strong, lookup, context);
                break;
        }
    }

    private static void CollectExpression(
        SemanticExpression expression,
        Dictionary<int, TypeConstraint?> found,
        List<(int Destination, int Source)> copies,
        HashSet<int> rejected,
        HashSet<int> strong,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        switch (expression)
        {
            case SemanticExpression.Call call:
                if (call.Receiver is SemanticExpression.Local receiver)
                {
                    // 值类型（含基元）的实例方法以值本身为接收者（`long tmp = data.UnitUid; tmp.ToString()`）：那颗局部装的是值，
                    // 不是「指向 Int64 的引用」。定成引用，声明就写成了 `long tmp = null`（CS0037）。
                    if (call.Method is { DeclaringType: { } owner }
                        && !ManagedArrayType.IsArray(
                            new TypeConstraint.ManagedReference(owner, call.Evidence))
                        && lookup?.IsValueType(owner, context) != true)
                    {
                        Mark(
                            found,
                            rejected,
                            strong,
                            receiver.Id,
                            new TypeConstraint.ManagedReference(owner, call.Evidence),
                            lookup,
                            context,
                            definite: false);
                    }

                    CollectExpression(call.Receiver, found, copies, rejected, strong, lookup, context);
                }
                else if (call.Receiver is { })
                {
                    CollectExpression(call.Receiver, found, copies, rejected, strong, lookup, context);
                }

                var parameters = call.ParameterTypes.IsDefaultOrEmpty
                    ? ImmutableArray<TypeConstraint>.Empty
                    : call.ParameterTypes;
                for (var index = 0; index < call.Arguments.Length; index++)
                {
                    if (index < parameters.Length
                        && call.Arguments[index] is SemanticExpression.Local argument)
                    {
                        Mark(
                            found,
                            rejected,
                            strong,
                            argument.Id,
                            parameters[index],
                            lookup,
                            context,
                            definite: false);
                    }

                    CollectExpression(call.Arguments[index], found, copies, rejected, strong, lookup, context);
                }

                if (call.StructureReturn is { } sret)
                {
                    CollectExpression(sret, found, copies, rejected, strong, lookup, context);
                }

                if (call.HiddenMethodInfo is { } hidden)
                {
                    CollectExpression(hidden, found, copies, rejected, strong, lookup, context);
                }

                break;
            case SemanticExpression.Field { Receiver: { } fieldReceiver }:
                CollectExpression(fieldReceiver, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticExpression.Binary binary:
                CollectExpression(binary.Left, found, copies, rejected, strong, lookup, context);
                CollectExpression(binary.Right, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticExpression.Unary unary:
                CollectExpression(unary.Operand, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    CollectExpression(argument, found, copies, rejected, strong, lookup, context);
                }

                if (intrinsic.StructureReturn is { } intrSret)
                {
                    CollectExpression(intrSret, found, copies, rejected, strong, lookup, context);
                }

                foreach (var flt in intrinsic.FloatRegisters.IsDefaultOrEmpty ? [] : intrinsic.FloatRegisters)
                {
                    CollectExpression(flt, found, copies, rejected, strong, lookup, context);
                }

                break;
            case SemanticExpression.ArrayElement element:
                CollectExpression(element.Array, found, copies, rejected, strong, lookup, context);
                CollectExpression(element.Index, found, copies, rejected, strong, lookup, context);
                if (element.Second is { } trailing)
                {
                    CollectExpression(trailing, found, copies, rejected, strong, lookup, context);
                }

                foreach (var extra in element.ExtraIndices.IsDefaultOrEmpty ? [] : element.ExtraIndices)
                {
                    CollectExpression(extra, found, copies, rejected, strong, lookup, context);
                }

                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    CollectExpression(argument, found, copies, rejected, strong, lookup, context);
                }

                break;
            case SemanticExpression.NewArray created:
                foreach (var operand in created.Operands)
                {
                    CollectExpression(operand, found, copies, rejected, strong, lookup, context);
                }

                break;
            case SemanticExpression.Dereference deref:
                CollectExpression(deref.Pointer, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticExpression.AddressOf addr:
                CollectExpression(addr.Target, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticExpression.StackAlloc stackAlloc:
                CollectExpression(stackAlloc.Count, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticExpression.Await awaited:
                CollectExpression(awaited.Expression, found, copies, rejected, strong, lookup, context);
                break;
            case SemanticExpression.Lambda lambda:
                foreach (var statement in lambda.Body)
                {
                    Collect(
                        statement,
                        new TypeConstraint.Unknown(lambda.Evidence),
                        found,
                        copies,
                        rejected,
                        strong,
                        lookup,
                        context);
                }

                if (lambda.Graph is { } graph)
                {
                    foreach (var statement in graph.Blocks.SelectMany(b => b.Statements))
                    {
                        Collect(
                            statement,
                            new TypeConstraint.Unknown(lambda.Evidence),
                            found,
                            copies,
                            rejected,
                            strong,
                            lookup,
                            context);
                    }
                }

                break;
        }
    }

    private static void CollectIntegerUses(SemanticMethod method, HashSet<int> rejected)
    {
        foreach (var statement in AllStatements(method))
        {
            if (statement is SemanticStatement.IndirectBranch indirect)
            {
                RejectLocal(indirect.Target, rejected);
            }

            foreach (var expression in SemanticExpressionWalk.Roots(statement))
            {
                RejectIntegerUses(expression, rejected);
            }
        }
    }

    private static void RejectIntegerUses(SemanticExpression expression, HashSet<int> rejected)
    {
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: not ("==" or "!=" or "eq" or "ne" or "ceq" or "cne") } binary:
                RejectLocal(binary.Left, rejected);
                RejectLocal(binary.Right, rejected);
                RejectIntegerUses(binary.Left, rejected);
                RejectIntegerUses(binary.Right, rejected);
                break;
            case SemanticExpression.Unary { Operator: not ("cast" or "int_convert" or "uint_convert") } unary:
                RejectLocal(unary.Operand, rejected);
                RejectIntegerUses(unary.Operand, rejected);
                break;
            case SemanticExpression.ArrayElement element:
                RejectLocal(element.Index, rejected);
                RejectIntegerUses(element.Array, rejected);
                RejectIntegerUses(element.Index, rejected);
                if (element.Second is { } trailing)
                {
                    RejectLocal(trailing, rejected);
                    RejectIntegerUses(trailing, rejected);
                }

                foreach (var extra in element.ExtraIndices.IsDefaultOrEmpty ? [] : element.ExtraIndices)
                {
                    RejectLocal(extra, rejected);
                    RejectIntegerUses(extra, rejected);
                }

                break;
            case SemanticExpression.StackAlloc stackAlloc:
                RejectLocal(stackAlloc.Count, rejected);
                RejectIntegerUses(stackAlloc.Count, rejected);
                break;
            case SemanticExpression.Dereference deref:
                RejectLocal(deref.Pointer, rejected);
                RejectIntegerUses(deref.Pointer, rejected);
                break;
            case SemanticExpression.Call call:
                if (call.Receiver is { } receiver)
                {
                    RejectIntegerUses(receiver, rejected);
                }

                // AAPCS64 的引用比较就是 GPR 对 0 / 另一枚指针。script 形参常是
                // int64_t，不能据此把 ctx 打成计数器。
                var comparison = IsComparisonCall(call);
                var parameters = call.ParameterTypes.IsDefaultOrEmpty
                    ? ImmutableArray<TypeConstraint>.Empty
                    : call.ParameterTypes;
                for (var index = 0; index < call.Arguments.Length; index++)
                {
                    if (!comparison
                        && index < parameters.Length
                        && parameters[index] is TypeConstraint.Integer
                            or TypeConstraint.Float
                            or TypeConstraint.Enum)
                    {
                        RejectLocal(call.Arguments[index], rejected);
                    }

                    RejectIntegerUses(call.Arguments[index], rejected);
                }

                break;
            case SemanticExpression.Field { Receiver: { } fieldReceiver }:
                RejectIntegerUses(fieldReceiver, rejected);
                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    RejectIntegerUses(argument, rejected);
                }

                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    RejectIntegerUses(argument, rejected);
                }

                break;
            case SemanticExpression.NewArray created:
                // 各维长度是整数用途；初始化器的元素是什么类型看数组，只往里走。
                foreach (var length in created.Lengths)
                {
                    RejectLocal(length, rejected);
                    RejectIntegerUses(length, rejected);
                }

                foreach (var element in created.Elements.IsDefaultOrEmpty ? [] : created.Elements)
                {
                    RejectIntegerUses(element, rejected);
                }

                break;
            case SemanticExpression.Unary unary:
                RejectIntegerUses(unary.Operand, rejected);
                break;
            case SemanticExpression.Binary { Operator: "==" or "!=" or "eq" or "ne" or "ceq" or "cne" } compare:
                RejectIntegerUses(compare.Left, rejected);
                RejectIntegerUses(compare.Right, rejected);
                break;
        }
    }

    private static void RejectLocal(SemanticExpression expression, HashSet<int> rejected)
    {
        if (Peel(expression) is SemanticExpression.Local local)
        {
            rejected.Add(local.Id);
        }
    }

    /// <summary>
    /// 比较、加减、取反、非零常量成不了对象指针。ARM64 常把
    /// <c>op_Inequality</c> 的 0/1 写回刚才装着引用的那个寄存器。
    /// 零常量是 <c>null</c>，可以和引用并进同一格。
    /// </summary>
    private static bool IsClearlyNotReference(SemanticExpression value)
    {
        value = Peel(value);
        if (IsReference(value.Type) || IsNullLike(value))
        {
            return false;
        }

        if (value is SemanticExpression.Call call && IsComparisonCall(call))
        {
            return true;
        }

        return value is SemanticExpression.Binary
            or SemanticExpression.NewArray
            || value.Type is TypeConstraint.Integer { Width: <= 32 }
                or TypeConstraint.Float
                or TypeConstraint.Enum
                or TypeConstraint.ManagedValue;
    }

    private static bool IsNullLike(SemanticExpression value) =>
        value is SemanticExpression.Constant constant
        && (constant.Value is null
            || constant.Value is long and 0
            || constant.Value is int and 0
            || constant.Value is ulong and 0
            || constant.Value is uint and 0);

    private static bool IsComparisonCall(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        var mark = name.LastIndexOf('.');
        var simple = mark >= 0 ? name[(mark + 1)..] : name;
        return simple is "op_Equality" or "op_Inequality"
            or "op_GreaterThan" or "op_GreaterThanOrEqual"
            or "op_LessThan" or "op_LessThanOrEqual";
    }

    private static bool IsNarrowInteger(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: <= 32 }
        || type is TypeConstraint.Float
        || type is TypeConstraint.Enum
        || type is TypeConstraint.ManagedValue;

    private static bool CanRetypeTo(TypeConstraint type) =>
        IsReference(type) && !ManagedArrayType.IsArray(type);

    private static bool IsReference(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } };

    private static bool IsObject(TypeKey type) =>
        type.FullName is "System.Object" or "object";

    private static bool IsObjectType(TypeConstraint? type) =>
        type is TypeConstraint.ManagedReference { Type: { } key } && IsObject(key);

    /// <summary>
    /// 赋进来的值的类型。选择（<c>c ? a : b</c>）按两臂取上界（C# 条件表达式的类型）：选择节点自己的类型是造它时随手给的——拆地址选择沿用原来那次读的类型、
    /// 别的趟按第一臂定型。MoreMountains MMPropertyLink 的 `c ? property.TargetComponent : property.TargetScriptableObject` 曾把局部定成 Component，
    /// 另一臂写成 `(Component)((object)property.TargetScriptableObject)`，ScriptableObject 不为空时运行时必抛。一臂是空引用时是另一臂的类型。
    /// </summary>
    private static TypeConstraint ValueType(SemanticExpression value, IInstanceFieldLookup? lookup, TypeKey context)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] })
        {
            return value.Type;
        }

        var left = ValueType(whenTrue, lookup, context);
        var right = ValueType(whenFalse, lookup, context);
        if (IsNullReference(whenTrue))
        {
            return right is TypeConstraint.ManagedReference ? right : value.Type;
        }

        if (IsNullReference(whenFalse))
        {
            return left is TypeConstraint.ManagedReference ? left : value.Type;
        }

        if (left is not TypeConstraint.ManagedReference { Type: { } leftKey } || right is not TypeConstraint.ManagedReference { Type: { } rightKey })
        {
            return value.Type;
        }

        if (TypeConstraintShape.Same(left, right) || lookup?.IsAssignableTo(rightKey, leftKey, context) == true)
        {
            return left;
        }

        if (lookup?.IsAssignableTo(leftKey, rightKey, context) == true)
        {
            return right;
        }

        return !ManagedArrayType.IsArray(leftKey) && !ManagedArrayType.IsArray(rightKey) && lookup?.CommonSupertype([leftKey, rightKey], context) is { } common
            ? new TypeConstraint.ManagedReference(common, value.Evidence)
            : new TypeConstraint.ManagedReference(new TypeKey(leftKey.Assembly, "System", "Object"), value.Evidence);
    }

    private static bool IsNullReference(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || expression is SemanticExpression.Constant { Type: TypeConstraint.ManagedReference } constant && SemanticConstants.TryInt64(constant, out var bits) && bits == 0;

    private static void Mark(
        Dictionary<int, TypeConstraint?> found,
        HashSet<int> rejected,
        HashSet<int> strong,
        int id,
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        bool definite)
    {
        if (rejected.Contains(id))
        {
            return;
        }

        if (!CanRetypeTo(type))
        {
            // 定义就是数组的局部归 ArrayLocalRetyping 管：这里不认它的类型，后面调 System.Array 方法
            // （GetLength……）的接收者上界就会把它放宽成 Array。直接排除。
            if (definite && ManagedArrayType.IsArray(type))
            {
                rejected.Add(id);
            }

            return;
        }

        if (!found.TryGetValue(id, out var existing))
        {
            found[id] = type;
            if (definite)
            {
                strong.Add(id);
            }

            return;
        }

        if (existing is null || TypeConstraintShape.Same(existing, type))
        {
            if (definite)
            {
                strong.Add(id);
            }

            return;
        }

        // 共享泛型里擦除成 System.Object 的局部（如 CreateMemberNameDictionary<object>(object[] members) 的 member = members[i]），
        // 若被未经强转直接传给具体类型形参 / 接收者（如 Attribute.GetCustomAttribute(MemberInfo)），使用点证明它就是该约束类型。
        // （若同时存在其他具体类定义，则 Merge 已将其保持为 System.Object 或拒绝；装箱局部后续由 boxed 覆回 System.Object。）
        if (!definite
            && strong.Contains(id)
            && existing is TypeConstraint.ManagedReference { Type: { } onlyObject }
            && IsObject(onlyObject)
            && type is TypeConstraint.ManagedReference { Type: { } required }
            && !IsObject(required))
        {
            found[id] = type;
            return;
        }

        // 使用点（实参、接收者）给的是上界：值传给 `Object` 形参、调基类方法都不说明变量就是基类。
        // 定义已经定下更派生的类型时不往上放宽，否则 `Transform t = parts[i]` 会因为 `t == null`
        // （UnityEngine.Object 的 op_Equality）变成 Object，后面按类型判接收者就全错了。
        if (!definite
            && strong.Contains(id)
            && existing is TypeConstraint.ManagedReference { Type: { } defined }
            && !IsObject(defined)
            && type is TypeConstraint.ManagedReference { Type: { } bound }
            && (IsObject(bound) || lookup?.IsAssignableTo(defined, bound, context) == true))
        {
            return;
        }

        // 反过来也一样：先碰到的是使用点的上界（`t != null` 的 Object 形参排在定义前面的块里），
        // 后到的定义更派生、又落在那个上界之内，变量就是定义的类型——结果不能取决于语句的先后。
        if (definite
            && !strong.Contains(id)
            && type is TypeConstraint.ManagedReference { Type: { } assigned }
            && !IsObject(assigned)
            && existing is TypeConstraint.ManagedReference { Type: { } upper }
            && (IsObject(upper) || lookup?.IsAssignableTo(assigned, upper, context) == true))
        {
            found[id] = type;
            strong.Add(id);
            return;
        }

        // 两侧均为使用点上界（逆变）：同时满足两个使用点需取更窄的交（如 Object ∧ Foo = Foo）。
        var merged = !definite && !strong.Contains(id)
            ? MergeUseBounds(existing, type, lookup, context)
            : Merge(existing, type, lookup, context);
        if (merged is null)
        {
            // 误绑的形参（ToSingle(ctx) 当 IFormatProvider）不能盖过
            // `JSONNode n = ctx` 这种赋值。只在两边都是赋值/返回时才作废。
            if (!definite || !strong.Contains(id))
            {
                if (definite)
                {
                    found[id] = type;
                    strong.Add(id);
                }

                return;
            }

            rejected.Add(id);
            found[id] = null;
            return;
        }

        found[id] = merged;
        if (definite)
        {
            strong.Add(id);
        }
    }

    private static TypeConstraint? MergeUseBounds(
        TypeConstraint existing,
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (TypeConstraintShape.Same(existing, type))
        {
            return existing;
        }

        if (existing is not TypeConstraint.ManagedReference { Type: { } left }
            || type is not TypeConstraint.ManagedReference { Type: { } right })
        {
            return null;
        }

        if (IsObject(left))
        {
            return type;
        }

        if (IsObject(right))
        {
            return existing;
        }

        // 两侧均为使用点上界（逆变）：先判 left <= right（existing 已更窄），避免等价类型振荡。
        if (lookup?.IsAssignableTo(left, right, context) == true)
        {
            return existing;
        }

        if (lookup?.IsAssignableTo(right, left, context) == true)
        {
            return type;
        }

        return null;
    }

    /// <summary>
    /// 定义类型的最小上界（协变并）：<c>System.Object</c> 是引用格的顶元，绝不可收窄为具体子类；
    /// 不同泛型实参（如 <c>List&lt;int&gt;</c> 与 <c>List&lt;string&gt;</c>）不可擦除实参直接取前者。
    /// </summary>
    private static TypeConstraint? Merge(
        TypeConstraint existing,
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (TypeConstraintShape.Same(existing, type))
        {
            return existing;
        }

        if (existing is not TypeConstraint.ManagedReference { Type: { } left }
            || type is not TypeConstraint.ManagedReference { Type: { } right })
        {
            return null;
        }

        if (IsObject(left))
        {
            return existing;
        }

        if (IsObject(right))
        {
            return type;
        }

        // 先判 right <= left（existing 已能承载 type，包括跨核心库程序集别名的等价类型），避免不动点在等价 TypeKey 间来回振荡。
        if (lookup?.IsAssignableTo(right, left, context) == true)
        {
            return existing;
        }

        if (lookup?.IsAssignableTo(left, right, context) == true)
        {
            return type;
        }

        return null;
    }

    private static bool PropagateForward(
        Dictionary<int, TypeConstraint?> found,
        HashSet<int> strong,
        HashSet<int> rejected,
        int source,
        int destination,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (!found.TryGetValue(source, out var type) || type is null)
        {
            return false;
        }

        if (!found.TryGetValue(destination, out var existing))
        {
            found[destination] = type;
            if (strong.Contains(source))
            {
                strong.Add(destination);
            }

            return true;
        }

        if (existing is null || TypeConstraintShape.Same(existing, type))
        {
            return false;
        }

        var merged = Merge(existing, type, lookup, context);
        if (merged is null)
        {
            if (strong.Contains(source) && strong.Contains(destination))
            {
                rejected.Add(destination);
                found[destination] = null;
                return true;
            }

            return false;
        }

        if (TypeConstraintShape.Same(existing, merged))
        {
            return false;
        }

        found[destination] = merged;
        if (strong.Contains(source))
        {
            strong.Add(destination);
        }

        return true;
    }

    private static bool PropagateBackwardUntyped(
        Dictionary<int, TypeConstraint?> found,
        HashSet<int> strong,
        int destination,
        int source)
    {
        if (found.ContainsKey(source) || strong.Contains(source))
        {
            return false;
        }

        if (!found.TryGetValue(destination, out var destType)
            || destType is null
            || IsObjectType(destType))
        {
            return false;
        }

        found[source] = destType;
        return true;
    }

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary
            {
                Operator: "cast" or "int_convert" or "uint_convert"
            } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    /// <summary>
    /// 这次出现已经带着具体的托管引用类型（不是 object / 类型形参 / 开放泛型）：那是别处证明过的事实
    /// （类型测试的成功边收窄出的 <c>RectTransform</c>），这一趟只给寄存器宽度的整数定型，不拿推断盖掉它。
    /// </summary>
    private static bool CarriesSpecificReference(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
        && !(key.Namespace == "System" && key.Name is "Object" && key.Arguments.Length == 0)
        && !(string.IsNullOrEmpty(key.Assembly) && string.IsNullOrEmpty(key.Namespace) && key.Arguments.IsDefaultOrEmpty && !key.Name.Contains('.'))
        && !(key.Name.Contains('`', StringComparison.Ordinal) && key.Arguments.Length == 0);
}
