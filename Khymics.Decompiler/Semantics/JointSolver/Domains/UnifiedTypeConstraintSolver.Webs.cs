using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;
using Khymics.Decompiler.Semantics.Fgs;
using Khymics.Decompiler.Structuring;
using static Khymics.Decompiler.Semantics.SemanticMethodWalk;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class UnifiedTypeConstraintSolver
{
    private static class WebRetypingSolver
    {
    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null,
        IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
        var types = Infer(method, lookup, out var boxed, pointerSize);
        if (types.Count == 0)
        {
            return (method, 0);
        }

        // 已经定成值类型的局部读字段、调实例方法，是在用它自己的字节，同一个类型不能因此改成引用（枚举器的 metadata 查不到时就会这样）。
        foreach (var local in AllStatements(method)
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
            return (method, 0);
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
        foreach (var (statement, scope) in StatementsWithScope(method))
        {
            if (statement is SemanticStatement.Return { Value: SemanticExpression.Local returned }
                && scope?.ReturnType is TypeConstraint.ManagedByRef)
            {
                excluded.Add(returned.Id);
            }

            if (statement is SemanticStatement.StoreIntrinsic storeStmt)
            {
                foreach (var arg in storeStmt.Arguments)
                {
                    if (arg is SemanticExpression.Local storeLoc)
                    {
                        excluded.Add(storeLoc.Id);
                    }
                }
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
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "store.unknown" or "load.compound" or "store.compound", Arguments.Length: > 0 } mem:
                        var addrArg = mem.Name.StartsWith("store.", StringComparison.Ordinal) && mem.Arguments.Length >= 2 ? mem.Arguments[1] : mem.Arguments[0];
                        if (addrArg is SemanticExpression.Local memLocal)
                        {
                            excluded.Add(memLocal.Id);
                        }

                        break;
                    case SemanticExpression.Call call:
                        if (!call.ParameterTypes.IsDefaultOrEmpty)
                        {
                            for (var i = 0; i < call.Arguments.Length; i++)
                            {
                                if (call.Arguments[i] is SemanticExpression.Local arg
                                    && (i >= call.ParameterTypes.Length || call.ParameterTypes[i] is TypeConstraint.ManagedByRef or TypeConstraint.Unknown))
                                {
                                    excluded.Add(arg.Id);
                                }
                            }
                        }
                        else
                        {
                            foreach (var callArg in call.Arguments)
                            {
                                if (callArg is SemanticExpression.Local argLoc)
                                {
                                    excluded.Add(argLoc.Id);
                                }
                            }
                        }

                        break;
                    case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                        for (var i = 0; i < Math.Min(created.Arguments.Length, created.ParameterTypes.Length); i++)
                        {
                            if (created.Arguments[i] is SemanticExpression.Local arg
                                && created.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                            {
                                excluded.Add(arg.Id);
                            }
                        }

                        break;
                }
            }
        }

        for (var round = 0; round < 4; round++)
        {
            var values = AllStatements(method)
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
        foreach (var statement in AllStatements(method))
        {
            if (statement is SemanticStatement.StoreIntrinsic storeStmt)
            {
                foreach (var arg in storeStmt.Arguments)
                {
                    if (arg is SemanticExpression.Local storeLoc)
                    {
                        excluded.Add(storeLoc.Id);
                    }
                }
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Dereference { Pointer: SemanticExpression.Local ptr }:
                        excluded.Add(ptr.Id);
                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "store.unknown" or "store.compound" } mem:
                        foreach (var arg in mem.Arguments)
                        {
                            if (arg is SemanticExpression.Local memLoc)
                            {
                                excluded.Add(memLoc.Id);
                            }
                        }

                        break;
                    case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedReference { Type: { } staleOwner } } recv, Key.DeclaringType: var fieldOwner }
                        when TypeKey.SameDefinition(staleOwner, fieldOwner):
                        excluded.Add(recv.Id);
                        break;
                    case SemanticExpression.Call { Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedReference { Type: { } staleOwner } } recv, Method: { DeclaringType: var callOwner } }
                        when !IsObject(callOwner) && TypeKey.SameDefinition(staleOwner, callOwner):
                        excluded.Add(recv.Id);
                        break;
                    case SemanticExpression.Call call:
                        if (call.ParameterTypes.IsDefaultOrEmpty)
                        {
                            foreach (var arg in call.Arguments)
                            {
                                if (arg is SemanticExpression.Local argLoc)
                                {
                                    excluded.Add(argLoc.Id);
                                }
                            }
                        }
                        else
                        {
                            foreach (var callArg in call.Arguments)
                            {
                                if (callArg is SemanticExpression.Local argLoc)
                                {
                                    excluded.Add(argLoc.Id);
                                }
                            }
                        }

                        break;
                }
            }
        }

        var types = new Dictionary<int, TypeConstraint?>();
        foreach (var statement in AllStatements(method))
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
        foreach (var statement in AllStatements(method))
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
                    case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                        for (var i = 0; i < Math.Min(created.Arguments.Length, created.ParameterTypes.Length); i++)
                        {
                            if (created.Arguments[i] is SemanticExpression.Local argLoc
                                && created.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                            {
                                unsafeLocals.Add(argLoc.Id);
                            }
                        }

                        break;
                    case SemanticExpression.Lambda lambda when includeLambdaLocals:
                        foreach (var lambdaStmt in lambda.BodyStatements)
                        {
                            foreach (var captured in SemanticExpressionWalk.All(lambdaStmt).OfType<SemanticExpression.Local>())
                            {
                                unsafeLocals.Add(captured.Id);
                            }
                        }

                        break;
                }
            }
        }

        return unsafeLocals;
    }

    private static (SemanticMethod Method, int Folded) Retype(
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
            ? (method, 0)
            : (
                rewritten.Count == 0
                    ? method
                    : SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    internal static Dictionary<int, TypeConstraint> Infer(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        int pointerSize = 8) =>
        Infer(method, lookup, out _, pointerSize);

    private static Dictionary<int, TypeConstraint> Infer(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        out HashSet<int> boxedLocals,
        int pointerSize = 8)
    {
        var pointerWidth = pointerSize * 8;
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup);
        var found = new Dictionary<int, TypeConstraint?>();
        var copies = new List<(int Destination, int Source)>();
        var unsafeLocals = CollectUnsafeRetypeLocals(method, includeLambdaLocals: false);
        var rejected = new HashSet<int>(unsafeLocals);
        var strong = new HashSet<int>();
        var pinnedObject = CollectTypeTestedLocals(method);
        var narrowedFromObject = new HashSet<int>();
        var context = method.Method.DeclaringType;
        // 被 return 的局部按方法体的返回类型定：折回的 async 方法 return 的是任务结果 T，不是 Task<T>。
        var returnType = AsyncStateMachineFolding.BodyReturnType(method, lookup);
        foreach (var (statement, scope) in StatementsWithScope(method))
        {
            var expected = ReferenceEquals(scope, method) ? returnType
                : scope is not null && statement is SemanticStatement.Return { Value: SemanticExpression.Local }
                    ? AsyncStateMachineFolding.BodyReturnType(scope, lookup)
                    : null;
            Collect(statement, expected, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, scope?.Method.DeclaringType ?? context, pointerWidth, coreLib);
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

                changed |= PropagateForward(found, strong, rejected, pinnedObject, source, destination, lookup, context, coreLib);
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
                    && (IsClearlyNotReference(assign.Value, pointerWidth)
                        || IsNarrowInteger(target.Type, pointerWidth)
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

    private static HashSet<int> CollectTypeTestedLocals(SemanticMethod method)
    {
        var tested = new HashSet<int>();
        foreach (var statement in AllStatements(method))
        {
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.Unary { Operator: "is" or "as" or "isinst", Operand: var operand }
                    && Peel(operand) is SemanticExpression.Local local)
                {
                    tested.Add(local.Id);
                }
                else if (expr is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments.Length: > 0 } intr
                    && (name.Contains("isinst", StringComparison.OrdinalIgnoreCase)
                        || name.Contains("check_inst", StringComparison.OrdinalIgnoreCase))
                    && Peel(intr.Arguments[0]) is SemanticExpression.Local intrLocal)
                {
                    tested.Add(intrLocal.Id);
                }
            }
        }

        return tested;
    }

    private static void Collect(
        SemanticStatement statement,
        TypeConstraint? returnType,
        Dictionary<int, TypeConstraint?> found,
        List<(int Destination, int Source)> copies,
        HashSet<int> rejected,
        HashSet<int> strong,
        HashSet<int> pinnedObject,
        HashSet<int> narrowedFromObject,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        int pointerWidth,
        string coreLib)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                if (assign.Target is SemanticExpression.Local destination)
                {
                    var rhsType = ValueType(assign.Value, lookup, context, coreLib);
                    var hasStaleNarrowIntTag = destination.Type is TypeConstraint.Integer && CanRetypeTo(rhsType);
                    if (IsClearlyNotReference(assign.Value, pointerWidth)
                        || (!hasStaleNarrowIntTag && IsNarrowInteger(destination.Type, pointerWidth)))
                    {
                        rejected.Add(destination.Id);
                    }
                    else
                    {
                        if (destination.Type is TypeConstraint.ManagedReference { Type: { } destKey } && !IsObject(destKey))
                        {
                            Mark(found, rejected, strong, pinnedObject, narrowedFromObject, destination.Id, destination.Type, lookup, context, definite: true, coreLib);
                        }

                        Mark(found, rejected, strong, pinnedObject, narrowedFromObject, destination.Id, rhsType, lookup, context, definite: true, coreLib);
                    }

                    if (assign.Value is SemanticExpression.Local source)
                    {
                        copies.Add((destination.Id, source.Id));
                    }
                }
                else if (assign.Value is SemanticExpression.Local copied)
                {
                    Mark(found, rejected, strong, pinnedObject, narrowedFromObject, copied.Id, assign.Target.Type, lookup, context, definite: assign.Target is SemanticExpression.Local && !IsObjectType(assign.Target.Type), coreLib);
                }

                CollectExpression(assign.Target, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                CollectExpression(assign.Value, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticStatement.Return { Value: { } value } when value is SemanticExpression.Local returned:
                if (returnType is not null)
                {
                    Mark(found, rejected, strong, pinnedObject, narrowedFromObject, returned.Id, returnType, lookup, context, definite: !IsObjectType(returnType), coreLib);
                }

                CollectExpression(value, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticStatement.Return { Value: { } returnedValue }:
                CollectExpression(returnedValue, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticStatement.Expression { Value: var expression }:
                CollectExpression(expression, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticStatement.Throw { Value: var thrown }:
                CollectExpression(thrown, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticStatement.ConditionalBranch { Condition: var condition }:
                CollectExpression(condition, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    CollectExpression(argument, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                break;
            case SemanticStatement.IndirectBranch { Target: var target }:
                CollectExpression(target, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
        }
    }

    private static void CollectExpression(
        SemanticExpression expression,
        Dictionary<int, TypeConstraint?> found,
        List<(int Destination, int Source)> copies,
        HashSet<int> rejected,
        HashSet<int> strong,
        HashSet<int> pinnedObject,
        HashSet<int> narrowedFromObject,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        string coreLib)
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
                            pinnedObject,
                            narrowedFromObject,
                            receiver.Id,
                            new TypeConstraint.ManagedReference(owner, call.Evidence),
                            lookup,
                            context,
                            definite: false,
                            coreLib);
                    }

                    CollectExpression(call.Receiver, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }
                else if (call.Receiver is { })
                {
                    CollectExpression(call.Receiver, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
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
                            pinnedObject,
                            narrowedFromObject,
                            argument.Id,
                            parameters[index],
                            lookup,
                            context,
                            definite: false,
                            coreLib);
                    }

                    CollectExpression(call.Arguments[index], found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                if (call.StructureReturn is { } sret)
                {
                    CollectExpression(sret, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                if (call.HiddenMethodInfo is { } hidden)
                {
                    CollectExpression(hidden, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                break;
            case SemanticExpression.Field { Receiver: { } fieldReceiver }:
                CollectExpression(fieldReceiver, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticExpression.Binary binary:
                CollectExpression(binary.Left, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                CollectExpression(binary.Right, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticExpression.Unary unary:
                CollectExpression(unary.Operand, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    CollectExpression(argument, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                if (intrinsic.StructureReturn is { } intrSret)
                {
                    CollectExpression(intrSret, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                foreach (var flt in intrinsic.FloatRegisters.IsDefaultOrEmpty ? [] : intrinsic.FloatRegisters)
                {
                    CollectExpression(flt, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                break;
            case SemanticExpression.ArrayElement element:
                CollectExpression(element.Array, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                CollectExpression(element.Index, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                if (element.Second is { } trailing)
                {
                    CollectExpression(trailing, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                foreach (var extra in element.ExtraIndices.IsDefaultOrEmpty ? [] : element.ExtraIndices)
                {
                    CollectExpression(extra, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    CollectExpression(argument, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                break;
            case SemanticExpression.NewArray created:
                foreach (var operand in created.Operands)
                {
                    CollectExpression(operand, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                }

                break;
            case SemanticExpression.Dereference deref:
                CollectExpression(deref.Pointer, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticExpression.AddressOf addr:
                CollectExpression(addr.Target, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticExpression.StackAlloc stackAlloc:
                CollectExpression(stackAlloc.Count, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
                break;
            case SemanticExpression.Await awaited:
                CollectExpression(awaited.Expression, found, copies, rejected, strong, pinnedObject, narrowedFromObject, lookup, context, coreLib);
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
    private static bool IsClearlyNotReference(SemanticExpression value, int pointerWidth = 64)
    {
        value = Peel(value);
        if (ArrayLocalRetyping.IsNonIdentityPointerOrArithmetic(value))
        {
            return true;
        }

        if (IsReference(value.Type) || IsNullLike(value))
        {
            return false;
        }

        if (value is SemanticExpression.Call call && IsComparisonCall(call))
        {
            return true;
        }

        return value is SemanticExpression.Binary { Operator: not "??" }
            or SemanticExpression.NewArray
            || IsNarrowInteger(value.Type, pointerWidth);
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

    private static bool IsNarrowInteger(TypeConstraint type, int pointerWidth = 64) =>
        type is TypeConstraint.Integer { Width: var w } && w < pointerWidth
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
    private static TypeConstraint ValueType(SemanticExpression value, IInstanceFieldLookup? lookup, TypeKey context, string coreLib)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] })
        {
            return value.Type;
        }

        var left = ValueType(whenTrue, lookup, context, coreLib);
        var right = ValueType(whenFalse, lookup, context, coreLib);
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
            : new TypeConstraint.ManagedReference(new TypeKey(coreLib, "System", "Object"), value.Evidence);
    }

    private static bool IsNullReference(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || expression is SemanticExpression.Constant { Type: TypeConstraint.ManagedReference } constant && SemanticConstants.TryInt64(constant, out var bits) && bits == 0;

    private static void Mark(
        Dictionary<int, TypeConstraint?> found,
        HashSet<int> rejected,
        HashSet<int> strong,
        HashSet<int> pinnedObject,
        HashSet<int> narrowedFromObject,
        int id,
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        bool definite,
        string coreLib)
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
        // 若被未经强转直接传给具体类型形参 / 接收者（如 Attribute.GetCustomAttribute(MemberInfo)），且该局部并未做过 is/as 多态测试
        // 或由不相容兄弟类合并为 Object，使用点证明它就是该约束类型。
        if (!definite
            && strong.Contains(id)
            && !pinnedObject.Contains(id)
            && existing is TypeConstraint.ManagedReference { Type: { } onlyObject }
            && IsObject(onlyObject)
            && type is TypeConstraint.ManagedReference { Type: { } required }
            && !IsObject(required))
        {
            found[id] = type;
            narrowedFromObject.Add(id);
            return;
        }

        // 若此前由 System.Object 按单一使用点收窄过，而后又遇到另一不相容具体使用点（多分支多态使用），退回并锁定为 System.Object。
        if (!definite
            && strong.Contains(id)
            && narrowedFromObject.Contains(id)
            && MergeUseBounds(existing, type, lookup, context) is null)
        {
            found[id] = new TypeConstraint.ManagedReference(new TypeKey(coreLib, "System", "Object"), existing.Evidence);
            narrowedFromObject.Remove(id);
            pinnedObject.Add(id);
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
            // `JSONNode n = ctx` 这种赋值。只在两边都是赋值/返回时才合并公共基类。
            if (!definite || !strong.Contains(id))
            {
                if (definite)
                {
                    found[id] = type;
                    strong.Add(id);
                }

                return;
            }

            if (JoinDefiniteReferences(existing, type, lookup, context, coreLib, out var joinedIsObject) is { } lub)
            {
                found[id] = lub;
                narrowedFromObject.Remove(id);
                if (joinedIsObject)
                {
                    pinnedObject.Add(id);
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

    private static TypeConstraint.ManagedReference? JoinDefiniteReferences(
        TypeConstraint existing,
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        string coreLib,
        out bool joinedIsObject)
    {
        joinedIsObject = false;
        if (existing is not TypeConstraint.ManagedReference { Type: { } leftKey }
            || type is not TypeConstraint.ManagedReference { Type: { } rightKey }
            || ManagedArrayType.IsArray(leftKey)
            || ManagedArrayType.IsArray(rightKey))
        {
            return null;
        }

        var lub = lookup?.CommonSupertype([leftKey, rightKey], context)
            ?? new TypeKey(coreLib, "System", "Object");
        joinedIsObject = IsObject(lub);
        return new TypeConstraint.ManagedReference(lub, existing.Evidence);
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
        HashSet<int> pinnedObject,
        int source,
        int destination,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        string coreLib)
    {
        if (rejected.Contains(destination) || !found.TryGetValue(source, out var type) || type is null)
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

            if (pinnedObject.Contains(source))
            {
                pinnedObject.Add(destination);
            }

            return true;
        }

        if (existing is null || TypeConstraintShape.Same(existing, type))
        {
            if (pinnedObject.Contains(source) && pinnedObject.Add(destination))
            {
                return true;
            }

            return false;
        }

        var merged = Merge(existing, type, lookup, context);
        if (merged is null)
        {
            if (strong.Contains(source) && strong.Contains(destination))
            {
                if (JoinDefiniteReferences(existing, type, lookup, context, coreLib, out var joinedIsObject) is { } lub)
                {
                    if (TypeConstraintShape.Same(existing, lub))
                    {
                        return false;
                    }

                    found[destination] = lub;
                    if (joinedIsObject)
                    {
                        pinnedObject.Add(destination);
                    }

                    return true;
                }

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

        if (pinnedObject.Contains(source) || IsObjectType(merged))
        {
            pinnedObject.Add(destination);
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

    private static class SplitWebNarrowingSolver
    {
    public static SemanticMethod Apply(SemanticMethod before, SemanticMethod after, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(before);
        ArgumentNullException.ThrowIfNull(after);
        if (ReferenceEquals(before, after))
        {
            return after;
        }

        var countsBefore = Assignments(before).ToDictionary(pair => pair.Key, pair => pair.Value.Count);
        var context = after.Method.DeclaringType;
        var narrowed = new Dictionary<int, TypeConstraint>();
        foreach (var (id, values) in Assignments(after))
        {
            if (countsBefore.GetValueOrDefault(id) == values.Count)
            {
                continue;
            }

            if (values[0].Type is TypeConstraint.ManagedValue { Type: { } valueType } whole
                && !IsPrimitive(valueType)
                && values.All(value => value.Type is TypeConstraint.ManagedValue { Type: { } other } && other.Equals(valueType)))
            {
                narrowed[id] = whole;
                continue;
            }

            // 引用收窄要查超类型闭包，没有字段查询就不做。
            if (lookup is null
                || values[0].Type is not TypeConstraint.ManagedReference { Type: { } type } reference
                || values.Any(value => value.Type is not TypeConstraint.ManagedReference { Type: { } other } || !other.Equals(type)))
            {
                continue;
            }

            narrowed[id] = reference;
        }

        // 引用：每次出现都得是能装下 T 的引用类型，换成 T 只是收窄。值类型：每次出现都还是合并出来的标量 / 没定型（或已是 T）。
        foreach (var local in after.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>())
        {
            if (!narrowed.TryGetValue(local.Id, out var type))
            {
                continue;
            }

            var keeps = type switch
            {
                TypeConstraint.ManagedReference { Type: { } wanted } => local.Type is TypeConstraint.ManagedReference { Type: { } held }
                    && (held.Equals(wanted) || lookup?.IsAssignableTo(wanted, held, context) == true),
                // 合并出来的是另一颗非基元值类型（JToken.ToObject 各 case 的 16 字节 op_Explicit 结果都经 x0：并成 BigInteger，拆开后
                // TimeSpan? 那段还挂着 BigInteger，装箱认不出）：值类型之间没有子类型，这段每次定义都是 T，寄存器里就是 T。
                TypeConstraint.ManagedValue { Type: var wanted } => local.Type is TypeConstraint.Float or TypeConstraint.Unknown
                    || local.Type is TypeConstraint.ManagedValue { Type: var held } && (held.Equals(wanted) || !IsPrimitive(held)),
                _ => false
            };
            if (!keeps)
            {
                narrowed.Remove(local.Id);
            }
        }

        return narrowed.Count == 0
            ? after
            : SemanticExpressionMap.Map(after, expression =>
                expression is SemanticExpression.Local local && narrowed.TryGetValue(local.Id, out var type)
                    ? local with { Type = type }
                    : expression);
    }

    /// <summary>基元按标量处理（<c>System.Single</c> 这颗值类型就是 float），不在这里换。</summary>
    private static bool IsPrimitive(TypeKey type) =>
        type.Namespace == "System"
        && type.Name is "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32"
            or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr";

    private static Dictionary<int, List<SemanticExpression>> Assignments(SemanticMethod method)
    {
        var result = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!result.TryGetValue(target.Id, out var values))
                {
                    result[target.Id] = values = [];
                }

                values.Add(value);
            }
        }

        return result;
    }

    }

    private static class ConstantReferenceSolver
    {
    public static (SemanticMethod Method, int Retyped) Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerBits = TargetAbiDescriptor.For(method.Abi).PointerSize * 8;
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        var referenced = new HashSet<int>();
        var escaped = new HashSet<int>(SemanticDefinitions.ByRefArguments(method));
        foreach (var statement in AllStatements(method))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!definitions.TryGetValue(target.Id, out var list))
                {
                    definitions[target.Id] = list = [];
                }

                list.Add(value);
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.Local local && local.Type is TypeConstraint.ManagedReference)
                {
                    referenced.Add(local.Id);
                }
                else if (expr is SemanticExpression.Unary { Operator: "addressof" or "&" or "ref" or "out", Operand: SemanticExpression.Local addrLocal })
                {
                    escaped.Add(addrLocal.Id);
                }
                else if (expr is SemanticExpression.AddressOf { Target: SemanticExpression.Local directAddrLocal })
                {
                    escaped.Add(directAddrLocal.Id);
                }
            }
        }

        var constant = definitions.Keys.Where(id => !escaped.Contains(id)).ToHashSet();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var local in constant.ToList())
            {
                var holds = definitions[local].All(value =>
                    SemanticConstants.TryInt64(value, out var bits) ? bits != 0 : value is SemanticExpression.Local { Id: var source } && constant.Contains(source));
                if (!holds)
                {
                    constant.Remove(local);
                    changed = true;
                }
            }
        }

        // 只有常量 / 整数运算且未逃逸的局部才考虑。
        var integral = definitions.Keys.Where(id => !escaped.Contains(id)).ToHashSet();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var local in integral.ToList())
            {
                if (!definitions[local].All(value => SemanticConstants.TryInt64(value, out _)
                        || value is SemanticExpression.Local { Id: var source } && integral.Contains(source)
                        || IntegerLeaf(value)
                        || IntegerArithmetic(value, integral)
                        || IntegerCall(value)))
                {
                    integral.Remove(local);
                    changed = true;
                }
            }
        }

        // 其中拷贝闭包里真有一次整数运算的（最小不动点）：只有常量与拷贝的那些仍按上面的规矩，赋过 0 的可能是 null。
        var computed = new HashSet<int>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var local in integral)
            {
                if (!computed.Contains(local)
                    && definitions[local].Any(value => IntegerArithmetic(value, integral)
                        || IntegerCall(value)
                        || value is SemanticExpression.Local { Id: var source } && computed.Contains(source)))
                {
                    computed.Add(local);
                    changed = true;
                }
            }
        }

        // 拷贝两头一起算：`x8#1320 = x8#1354`、`x8#1354 = 1 + x8#1320` 里只要一头有整数运算，另一头也是同一个变量。
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var local in integral)
            {
                if (computed.Contains(local)
                    && definitions[local].OfType<SemanticExpression.Local>().FirstOrDefault(source => integral.Contains(source.Id) && !computed.Contains(source.Id)) is { } copied)
                {
                    computed.Add(copied.Id);
                    changed = true;
                }
            }
        }

        constant.UnionWith(computed);
        constant.IntersectWith(referenced);
        if (constant.Count == 0)
        {
            return (method, 0);
        }

        // 推断各待降回局部的整数位宽：若拷贝闭包内所有非待降回定义都是同宽整数（如 4 字节 int 溢出槽在死引用写清理后
        // 仅剩 i32 赋值），保留该位宽，避免 64 位下退回 pointerBits 把 0xFFFFFFFF 错扩成 4294967295L 而非 -1。
        var widthOf = new Dictionary<int, int>(constant.Count);
        foreach (var id in constant)
        {
            var observedWidth = 0;
            var mixed = false;
            var visited = new HashSet<int>();
            var stack = new Stack<int>();
            stack.Push(id);
            while (stack.TryPop(out var cur) && !mixed)
            {
                if (!visited.Add(cur) || !definitions.TryGetValue(cur, out var defs))
                {
                    continue;
                }

                foreach (var def in defs)
                {
                    if (def is SemanticExpression.Local { Id: var src } && constant.Contains(src))
                    {
                        stack.Push(src);
                        continue;
                    }

                    if (def.Type is TypeConstraint.Integer { Width: var w and (8 or 16 or 32 or 64) } && w <= pointerBits)
                    {
                        if (observedWidth == 0)
                        {
                            observedWidth = w;
                        }
                        else if (observedWidth != w)
                        {
                            mixed = true;
                            break;
                        }
                    }
                    else
                    {
                        mixed = true;
                        break;
                    }
                }
            }

            widthOf[id] = !mixed && observedWidth > 0 ? observedWidth : pointerBits;
        }

        // 自底向上：局部先降回整数，接着它们的指针加法（运算数里已没有引用）也是整数加法。
        var result = SemanticExpressionMap.Map(method, expression =>
            expression switch
            {
                SemanticExpression.Local { Type: TypeConstraint.ManagedReference } local when constant.Contains(local.Id) =>
                    local with { Type = new TypeConstraint.Integer(widthOf[local.Id], Signedness.Unknown, local.Type.Evidence) },
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Type: TypeConstraint.ManagedReference, Arguments.Length: 2 } add
                    when add.Arguments.Any(argument => argument is SemanticExpression.Local { Id: var id } && constant.Contains(id))
                        && add.Arguments.SelectMany(SemanticExpressionWalk.All).All(item => item is not { Type: TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef }) =>
                    add with { Type = new TypeConstraint.Integer(pointerBits, Signedness.Unknown, add.Type.Evidence) },
                _ => expression
            });
        return (result, constant.Count);
    }

    private static IEnumerable<SemanticStatement> AllStatements(SemanticMethod method)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                yield return statement;
                foreach (var lambda in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Lambda>())
                {
                    foreach (var inner in lambda.BodyStatements)
                    {
                        yield return inner;
                    }
                }
            }
        }
    }

    /// <summary>
    /// 已解析的调用、元数据说它返回整数：调用出来的就是一个整数（AnyRPG AbilityProperties.GetResourceCost 的 <c>AbilityManager.Level</c>，
    /// 接它的局部与 this 并过 web、拆开后还标着 <c>ref AbilityProperties</c>，写成 <c>(int)ToPointer(level)</c>）。
    /// 调用要等虚分派之后才有名字，所以这一趟在虚分派之后再跑一次。
    /// </summary>
    private static bool IntegerCall(SemanticExpression value) =>
        value is SemanticExpression.Call { Method: not null, Type: TypeConstraint.Integer };

    /// <summary>元数据说是整数的形参、字段读：值就是整数（接收者是引用不要紧，读出来的是那个整数字段）。</summary>
    private static bool IntegerLeaf(SemanticExpression value) =>
        value is SemanticExpression.Parameter { Type: TypeConstraint.Integer } or SemanticExpression.Field { Type: TypeConstraint.Integer };

    /// <summary>
    /// 结果标成整数的一元 / 二元运算，运算数里没有标成引用 / byref 的东西——同样只装整数的候选局部除外（它们的引用标注正是要撤的）。
    /// 引用加上偏移（<c>obj + 16</c>）的运算数是真引用，不算。
    /// 降层的指针加法（<c>ptr.add</c>）结果的标注取自运算数：运算数里没有真引用时它就是整数加法，自己身上沿用的引用标注不算数
    /// （DOTween UlongPlugin.SetFrom 的 `fromValue + t.getter()`，getter 的结果与 this 并过 web）。
    /// </summary>
    private static bool IntegerArithmetic(SemanticExpression value, HashSet<int> integral) =>
        (value is SemanticExpression.Binary { Type: TypeConstraint.Integer } or SemanticExpression.Unary { Type: TypeConstraint.Integer }
            && SemanticExpressionWalk.All(value).All(item => NotReference(item, integral))
            || value is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments.Length: 2 } add
            && add.Arguments.SelectMany(SemanticExpressionWalk.All).All(item => NotReference(item, integral)));

    private static bool NotReference(SemanticExpression item, HashSet<int> integral) =>
        item is not { Type: TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef }
        || item is SemanticExpression.Local { Id: var id } && integral.Contains(id);

    }

    private static class ReachingCallReturnSolver
    {
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is not IMethodReturnTypeLookup returns)
        {
            return method;
        }

        method = RetypeSharedForms(method, returns);
        var origins = CallOrigins(method, returns);
        if (origins.Count == 0)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var offsets = new Dictionary<(string Owner, string Name), long?>();
        var nextId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(-1)
            .Max() + 1;
        var fresh = new Dictionary<SemanticExpression.Call, SemanticExpression.Local>();
        var changed = false;
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var insertions = 0;
            for (var index = 0; index < statements.Count; index++)
            {
                var originIndex = index - insertions;
                var statement = statements[index];
                SemanticExpression Rewrite(SemanticExpression expression)
                {
                    if (expression is not SemanticExpression.Field field
                        || field.Receiver is not SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } owner } }
                        || AccessPathFacts.SameType(field.Key.DeclaringType, owner))
                    {
                        return expression;
                    }

                    var offset = FieldOffset(lookup, field.Key, context, offsets);
                    if (offset is not { } bytes
                        || lookup.FindInstanceField(owner, bytes, context) is not { } binding
                        || binding.Key.Name == field.Key.Name
                            && AccessPathFacts.SameType(binding.Key.DeclaringType, field.Key.DeclaringType))
                    {
                        return expression;
                    }

                    changed = true;
                    return field with { Key = binding.Key, Type = binding.Type };
                }

                SemanticExpression.Local? Fresh(SemanticExpression? origin)
                {
                    if (origin is not SemanticExpression.Call call || !origins.TryGetValue(call, out var type))
                    {
                        return null;
                    }

                    if (!fresh.TryGetValue(call, out var local))
                    {
                        local = new SemanticExpression.Local(nextId++, null, type, call.Evidence);
                        fresh[call] = local;
                    }

                    changed = true;
                    return local;
                }

                if (statement is SemanticStatement.Assign assign)
                {
                    var origin = Origin(assign.Value, method, block, originIndex);
                    var value = SemanticExpressionMap.Map(assign.Value, expression =>
                        expression is SemanticExpression.Local local
                            ? Fresh(Origin(local, method, block, originIndex)) ?? expression
                            : Rewrite(expression));
                    // 左值是这次赋值的定义，不能按它前面的到达定义改掉。
                    // 调用的返回值落进一个新局部 F，原局部保留一份拷贝：只有能唯一解析到达定义的使用才被
                    // 改写去读 F，其余使用（循环里、多条到达定义的汇合处）仍读原局部。直接把定义的目标换成
                    // F 的话，没被改写的使用就读到一个再没人赋值的局部——返回值整个丢失。
                    // 所有使用都改写了的话，这条拷贝没人读，死局部消除会把它删掉。
                    if (assign.Value is SemanticExpression.Call
                        && assign.Target is SemanticExpression.Local
                        && Fresh(origin) is { } replaced)
                    {
                        statements[index] = assign with { Target = replaced, Value = value };
                        statements.Insert(index + 1, new SemanticStatement.Assign(assign.Target, replaced, assign.Evidence));
                        index++;
                        insertions++;
                        continue;
                    }

                    statements[index] = assign with { Value = value };
                    continue;
                }

                statements[index] = SemanticExpressionMap.Map(statement, expression =>
                    expression is SemanticExpression.Local local
                        ? Fresh(Origin(local, method, block, originIndex)) ?? expression
                        : Rewrite(expression));
            }

            blocks[block.Id] = block with { Statements = statements.ToImmutable() };
        }

        if (!changed)
        {
            return method;
        }

        var rewritten = method.Blocks.ToDictionary(block => block.Id, block => blocks[block.Id]);
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 只由一次调用定义的局部还是共享形（<c>KeyValuePair&lt;object, object&gt;</c>），调用已经证出实例：局部跟着换成实例，
    /// 以它为接收者的 <c>get_Value()</c>、<c>GetEnumerator()</c> 才看得见实参。
    /// </summary>
    private static SemanticMethod RetypeSharedForms(SemanticMethod method, IMethodReturnTypeLookup returns)
    {
        var definitions = new Dictionary<int, int>();
        var candidates = new Dictionary<int, TypeConstraint>();
        var partiallyWritten = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            // 还有别的写（字段写、帧写）：这一格被栈着色借给了别的值（sret 槽拷走之后存异常对象），不能整颗换型，下面按到达定义拆。
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local holder } }:
                    partiallyWritten.Add(holder.Id);
                    break;
                case SemanticStatement.StoreIntrinsic store when AsyncAwaitPlan.StoreDestination(store) is { } destination:
                    partiallyWritten.Add(destination);
                    break;
            }

            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            definitions[target.Id] = definitions.GetValueOrDefault(target.Id) + 1;
            if (target.Type is TypeConstraint.ManagedValue { Type: { } localType }
                && value is SemanticExpression.Call { Method: { } key } call
                && returns.MethodReturnType(key) is TypeConstraint.ManagedValue { Type: { } returned }
                && TypeKey.SameDefinition(returned, localType)
                && !AccessPathFacts.SameType(returned, localType)
                && !SharedGenericUseFolding.IsErasedResult(new TypeConstraint.ManagedValue(returned, call.Evidence)))
            {
                candidates[target.Id] = new TypeConstraint.ManagedValue(returned, call.Evidence);
            }
        }

        var chosen = candidates.Where(pair => definitions[pair.Key] == 1 && !partiallyWritten.Contains(pair.Key)).ToDictionary(pair => pair.Key, pair => pair.Value);
        return chosen.Count == 0
            ? method
            : SemanticExpressionMap.Map(method, expression =>
                expression is SemanticExpression.Local local && chosen.TryGetValue(local.Id, out var type)
                    ? local with { Type = type }
                    : expression);
    }

    private static Dictionary<SemanticExpression.Call, TypeConstraint> CallOrigins(
        SemanticMethod method,
        IMethodReturnTypeLookup returns)
    {
        var origins = new Dictionary<SemanticExpression.Call, TypeConstraint>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } localType } },
                    Value: SemanticExpression.Call { Method: { } methodKey } call
                })
            {
                continue;
            }

            if (returns.MethodReturnType(methodKey) is not TypeConstraint.ManagedValue { Type: { } returned }
                || AccessPathFacts.SameType(returned, localType))
            {
                continue;
            }

            origins[call] = new TypeConstraint.ManagedValue(returned, call.Evidence);
        }

        return origins;
    }

    private static SemanticExpression Origin(
        SemanticExpression expression,
        SemanticMethod method,
        SemanticBlock block,
        int statementIndex)
    {
        return expression is SemanticExpression.Local
            ? SemanticDefinitions.Reaching(expression, method, block, statementIndex)
            : expression;
    }

    private static long? FieldOffset(
        IInstanceFieldLookup lookup,
        FieldKey key,
        TypeKey? context,
        Dictionary<(string Owner, string Name), long?> cache)
    {
        var id = (key.DeclaringType.FullName, key.Name);
        if (cache.TryGetValue(id, out var cached))
        {
            return cached;
        }

        long? found = null;
        if (lookup.CompleteUnboxedInstanceFields(key.DeclaringType, context) is { Count: > 0 } allFields)
        {
            foreach (var (offset, binding) in allFields)
            {
                if (binding.Key.Name != key.Name)
                {
                    continue;
                }

                if (found is not null)
                {
                    found = null;
                    break;
                }

                found = offset;
            }
        }
        else
        {
            var limit = lookup.UnboxedInstanceSize(key.DeclaringType, context) ?? 512;
            for (long offset = 0; offset <= limit; offset++)
            {
                if (lookup.FindInstanceField(key.DeclaringType, offset, context) is not { } binding
                    || binding.Key.Name != key.Name)
                {
                    continue;
                }

                if (found is not null)
                {
                    found = null;
                    break;
                }

                found = offset;
            }
        }

        cache[id] = found;
        return found;
    }

    }

    private static partial class ValueContextConstantSolver
    {
    public static (SemanticMethod Method, int Folded) Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;

        var boolFlags = FoldBooleanReturnFlags(method);
        if (boolFlags.Folded > 0)
        {
            method = boolFlags.Method;
            folded += boolFlags.Folded;
        }

        var compoundConsts = FoldConstantCompoundParts(method, fields);
        if (compoundConsts.Folded > 0)
        {
            method = compoundConsts.Method;
            folded += compoundConsts.Folded;
        }

        var floatConsts = FloatBitPatternFolding.TypeFloatContextConstants(method, abi ?? fields as IAbiLayoutClassifier);
        if (floatConsts.Folded > 0)
        {
            method = floatConsts.Method;
            folded += floatConsts.Folded;
        }

        if (fields is null)
        {
            return (method, folded);
        }

        var bodyReturn = AsyncStateMachineFolding.BodyReturnType(method, fields);
        method = TypeRegisterValueLocals(method, fields, bodyReturn, ref folded);
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var rewritten = Rewrite(statement, bodyReturn, fields, ref folded);
                if (!ReferenceEquals(rewritten, statement))
                {
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = rewritten;
                }
            }

            blocks.Add(statements is null ? block : block with { Statements = statements.ToImmutable() });
        }

        return folded == 0
            ? (method, 0)
            : (ReplaceMethodBlocks(method, blocks), folded);
    }

    internal static (SemanticMethod Method, int Folded) FoldConstantCompoundParts(
        SemanticMethod method,
        IInstanceFieldLookup? fields)
    {
        var (inlinedMethod, inlinedCount) = InlineSharedConstantCompoundSinks(method);
        method = inlinedMethod;
        var definitions = SemanticDefinitions.Collect(method);
        var folded = inlinedCount;

        static bool TryExtractRaw64Bits(
            SemanticExpression source,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            out long rawBits)
        {
            rawBits = 0;
            var peeled = SemanticDefinitions.Deref(source, defs);
            while (peeled is SemanticExpression.Unary
                {
                    Operator: "cast" or "bit_cast" or "copy" or "zero_extend",
                    Operand: var inner
                })
            {
                peeled = SemanticDefinitions.Deref(inner, defs);
            }

            if (peeled is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.lane_splat" or "arm64.dup",
                    Arguments: [SemanticExpression.Constant splatElem, ..],
                    AccessWidth: var elemBytes
                })
            {
                if (elemBytes is 1 or 2 or 4 or 8
                    && ValueImageDecoding.SplatElementBits(splatElem, elemBytes) is { } splatBits)
                {
                    rawBits = BitConverter.ToInt64(Repeat(splatBits, elemBytes, 8));
                    return true;
                }

                if (elemBytes == 0 && SemanticConstants.TryInt64(splatElem, out var rawElem))
                {
                    rawBits = ((long)unchecked((uint)rawElem) << 32) | unchecked((uint)rawElem);
                    return true;
                }
            }

            if (peeled is not SemanticExpression.Constant constant)
            {
                return false;
            }

            if (SemanticConstants.TryInt64(constant, out rawBits))
            {
                return true;
            }

            switch (constant.Value)
            {
                case double d:
                    rawBits = BitConverter.DoubleToInt64Bits(d);
                    return true;
                case float f:
                    rawBits = unchecked((uint)BitConverter.SingleToInt32Bits(f));
                    return true;
                default:
                    return false;
            }
        }

        TypeConstraint? TryResolveFourByteTargetType(TypeConstraint candidate, EvidenceSet evidence)
        {
            switch (candidate)
            {
                case TypeConstraint.Integer { Width: 32 }:
                case TypeConstraint.Enum { Underlying.Width: 32 }:
                    return candidate;
                case TypeConstraint.ManagedValue { Type: var vt }:
                    if (fields?.FindInstanceField(vt, 0, method.Method.DeclaringType) is
                        {
                            Key.Name: "value__",
                            Type: TypeConstraint.Integer { Width: 32 } underlyingInt
                        })
                    {
                        return new TypeConstraint.Enum(vt, underlyingInt, evidence);
                    }

                    if (fields?.UnboxedInstanceSize(vt, method.Method.DeclaringType) == 4
                        && fields.ValueTypeInstanceFields(vt, method.Method.DeclaringType) is not { IsDefaultOrEmpty: false })
                    {
                        return candidate;
                    }

                    return null;
                default:
                    return null;
            }
        }

        SemanticExpression RewritePart(SemanticExpression expr, TypeConstraint? contextTargetType)
        {
            if (expr is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var rawSource, SemanticExpression.Constant laneConst, ..]
                } part
                || !TryExtractRaw64Bits(rawSource, definitions, out var rawBits)
                || !SemanticConstants.TryInt64(laneConst, out var lane)
                || lane is not (0 or 1))
            {
                return expr;
            }

            var resolvedType = TryResolveFourByteTargetType(part.Type, part.Evidence)
                ?? (contextTargetType is not null ? TryResolveFourByteTargetType(contextTargetType, part.Evidence) : null);
            if (resolvedType is null)
            {
                return expr;
            }

            var word = unchecked((uint)((ulong)rawBits >> ((int)lane * 32)));
            object val = resolvedType switch
            {
                TypeConstraint.Integer { Signedness: Signedness.Unsigned } => word,
                TypeConstraint.Enum { Underlying.Signedness: Signedness.Unsigned } => word,
                _ => unchecked((int)word)
            };
            folded++;
            return new SemanticExpression.Constant(val, resolvedType, part.Evidence);
        }

        var updatedBlocks = new List<SemanticBlock>(method.Blocks.Count);
        var anyBlockChanged = false;
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                SemanticStatement mappedStmt;
                if (stmt is SemanticStatement.Assign assign
                    && assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" })
                {
                    var newVal = RewritePart(assign.Value, assign.Target.Type);
                    mappedStmt = ReferenceEquals(newVal, assign.Value) ? stmt : assign with { Value = newVal };
                }
                else
                {
                    mappedStmt = SemanticExpressionMap.Map(stmt, e => RewritePart(e, null));
                }

                if (!ReferenceEquals(mappedStmt, stmt))
                {
                    if (builder is null)
                    {
                        builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                        for (var k = 0; k < i; k++)
                        {
                            builder.Add(block.Statements[k]);
                        }
                    }
                }

                builder?.Add(mappedStmt);
            }

            if (builder is not null)
            {
                anyBlockChanged = true;
                updatedBlocks.Add(block with { Statements = builder.MoveToImmutable() });
            }
            else
            {
                updatedBlocks.Add(block);
            }
        }

        return !anyBlockChanged && inlinedCount == 0
            ? (method, 0)
            : !anyBlockChanged
                ? (method, inlinedCount)
                : (ReplaceMethodBlocks(method, updatedBlocks), folded);
    }

    private static (SemanticMethod Method, int Folded) FoldBooleanReturnFlags(SemanticMethod method)
    {
        var assignsByLocal = new Dictionary<int, List<SemanticStatement.Assign>>();
        var rejected = new HashSet<int>();
        var returnCastLocals = new HashSet<int>();

        static bool TryMatchBooleanReturnCast(SemanticExpression? expr, out SemanticExpression.Local flagLocal)
        {
            flagLocal = null!;
            if (expr is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "abi.return_cast",
                    Type: TypeConstraint.Integer { Width: 1 },
                    Arguments: [var inner]
                })
            {
                return false;
            }

            if (inner is SemanticExpression.Local direct)
            {
                flagLocal = direct;
                return true;
            }

            if (inner is SemanticExpression.Binary { Operator: "&", Left: var l, Right: var r })
            {
                if (l is SemanticExpression.Local lLoc && SemanticConstants.TryInt64(r, out var rm) && rm == 1)
                {
                    flagLocal = lLoc;
                    return true;
                }

                if (r is SemanticExpression.Local rLoc && SemanticConstants.TryInt64(l, out var lm) && lm == 1)
                {
                    flagLocal = rLoc;
                    return true;
                }
            }

            return false;
        }

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Return { Value: var retVal } && TryMatchBooleanReturnCast(retVal, out var retLoc))
                {
                    returnCastLocals.Add(retLoc.Id);
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs } assign)
                {
                    if (target.Type is not TypeConstraint.Integer { Width: > 1 })
                    {
                        rejected.Add(target.Id);
                    }
                    else
                    {
                        var validRhs = (rhs is SemanticExpression.Constant c
                                && c.Type is TypeConstraint.Integer
                                && SemanticConstants.TryInt64(c, out var bits)
                                && bits is 0 or 1)
                            || rhs.Type is TypeConstraint.Integer { Width: 1 };
                        if (!validRhs)
                        {
                            rejected.Add(target.Id);
                        }
                        else
                        {
                            if (!assignsByLocal.TryGetValue(target.Id, out var list))
                            {
                                assignsByLocal[target.Id] = list = [];
                            }

                            list.Add(assign);
                        }
                    }

                    foreach (var read in SemanticExpressionWalk.All(rhs).OfType<SemanticExpression.Local>())
                    {
                        rejected.Add(read.Id);
                    }

                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(stmt))
                {
                    foreach (var read in SemanticExpressionWalk.All(root).OfType<SemanticExpression.Local>())
                    {
                        rejected.Add(read.Id);
                    }
                }
            }
        }

        var winners = returnCastLocals
            .Where(id => !rejected.Contains(id) && assignsByLocal.TryGetValue(id, out var defs) && defs.Count > 0)
            .ToHashSet();
        if (winners.Count == 0)
        {
            return (method, 0);
        }

        var folded = 0;
        var updatedBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var st = block.Statements[i];
                var next = st;
                if (st is SemanticStatement.Assign { Target: SemanticExpression.Local tgt, Value: var rhs } assign
                    && winners.Contains(tgt.Id))
                {
                    var boolTargetType = new TypeConstraint.Integer(1, Signedness.Unsigned, tgt.Evidence);
                    var nextRhs = rhs;
                    if (rhs is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var bits))
                    {
                        nextRhs = new SemanticExpression.Constant(bits != 0, new TypeConstraint.Integer(1, Signedness.Unsigned, c.Evidence), c.Evidence);
                    }

                    next = assign with
                    {
                        Target = tgt with { Type = boolTargetType },
                        Value = nextRhs
                    };
                    folded++;
                }
                else if (st is SemanticStatement.Return { Value: var retVal } ret
                    && TryMatchBooleanReturnCast(retVal, out var retLoc)
                    && winners.Contains(retLoc.Id))
                {
                    var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, retLoc.Evidence);
                    next = ret with { Value = retLoc with { Type = boolType } };
                    folded++;
                }

                if (!ReferenceEquals(next, st))
                {
                    builder ??= block.Statements.ToBuilder();
                    builder[i] = next;
                }
            }

            updatedBlocks.Add(builder is null ? block : block with { Statements = builder.ToImmutable() });
        }

        return folded == 0 ? (method, 0) : (ReplaceMethodBlocks(method, updatedBlocks), folded);
    }

    /// <summary>
    /// 寄存器里的小值类型（不超过 8 字节的复合类型经一个通用寄存器传递 / 返回，AAPCS64 C.12）：各路给寄存器一个值
    /// （<c>x8 = 0</c> / <c>x8 = new float?(v)</c>）再汇到一处用，降层按寄存器把这个 φ 定成 64 位整数（<c>long num … return (float?)num</c>、
    /// <c>string.Format("{0}%", num)</c>）。寄存器里就是那颗值：每次赋值要么已是这个类型、要么是全零（default），而且只用在值的位置——
    /// <c>return abi.return_cast(x)</c>（返回类型就是它）或抄进同类型的局部——它就是那颗值本身。定成那个类型，返回不再经寄存器重解释；
    /// 零由下面「值类型局部的赋值」那条按字节像解成 default。用在别处（比较、算术、取 lane）的不动。
    /// </summary>
    private static SemanticMethod TypeRegisterValueLocals(SemanticMethod method, IInstanceFieldLookup fields, TypeConstraint? bodyReturn, ref int folded)
    {
        TypeKey? Small(TypeConstraint type) =>
            type is TypeConstraint.ManagedValue { Type: { } key }
            && ValueImageDecoding.IsAggregate(key, fields)
            && fields.UnboxedInstanceSize(key) is > 0 and <= 8
                ? key
                : null;
        var returnKey = bodyReturn is null ? null : Small(bodyReturn);
        var types = new Dictionary<int, TypeConstraint>();
        var rejected = new HashSet<int>();
        var statements = method.Blocks.SelectMany(block => block.Statements).ToArray();
        foreach (var statement in statements)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            if (target.Type is not (TypeConstraint.Integer or TypeConstraint.Unknown))
            {
                rejected.Add(target.Id);
            }
            else if (value is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var bits) && bits == 0
                || value is SemanticExpression.RuntimeIntrinsic { Name: "Default" })
            {
                continue;
            }
            else if (Small(value.Type) is { } key
                && (!types.TryGetValue(target.Id, out var known) || Small(known) is { } previous && TypeKey.SameDefinition(previous, key)))
            {
                types.TryAdd(target.Id, value.Type);
            }
            else
            {
                rejected.Add(target.Id);
            }
        }

        // 返回寄存器：声明的返回类型就是这颗值的类型（闭合实例以它为准）；只有零赋值的也按它定。
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Return
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Local local] }
                })
            {
                if (returnKey is not { } declared
                    || types.TryGetValue(local.Id, out var known) && !(Small(known) is { } held && TypeKey.SameDefinition(held, declared)))
                {
                    rejected.Add(local.Id);
                }
                else
                {
                    types[local.Id] = method.ReturnType;
                }
            }
        }

        foreach (var statement in statements)
        {
            IEnumerable<SemanticExpression> reads;
            switch (statement)
            {
                case SemanticStatement.Return
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Local] }
                }:
                    continue;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } copyKey } },
                    Value: SemanticExpression.Local copied
                }:
                    if (types.TryGetValue(copied.Id, out var held) && !(Small(held) is { } heldKey && TypeKey.SameDefinition(heldKey, copyKey)))
                    {
                        rejected.Add(copied.Id);
                    }

                    continue;
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }:
                    reads = SemanticExpressionWalk.All(value);
                    break;
                default:
                    reads = SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All);
                    break;
            }

            foreach (var read in reads)
            {
                if (read is SemanticExpression.Local local)
                {
                    rejected.Add(local.Id);
                }
            }
        }

        var candidates = types.Where(entry => !rejected.Contains(entry.Key)).ToDictionary(entry => entry.Key, entry => entry.Value);
        if (candidates.Count == 0)
        {
            return method;
        }

        var retyped = 0;
        SemanticExpression Retype(SemanticExpression expression)
        {
            if (expression is SemanticExpression.Local local && candidates.TryGetValue(local.Id, out var type))
            {
                retyped++;
                return local with { Type = type };
            }

            return expression;
        }

        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement =>
                statement is SemanticStatement.Return
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Local local] }
                } ret
                && candidates.TryGetValue(local.Id, out var type)
                    ? ret with { Value = local with { Type = type } }
                    : SemanticExpressionRewrite.Statement(statement, Retype))]
        }).ToList();
        folded += Math.Max(retyped, 1);
        return ReplaceMethodBlocks(method, blocks);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        TypeConstraint? returnType,
        IInstanceFieldLookup fields,
        ref int folded)
    {
        var count = 0;
        var rewritten = SemanticExpressionRewrite.Statement(statement, expression => Expression(expression, fields, ref count));
        switch (rewritten)
        {
            case SemanticStatement.Assign { Target: SemanticExpression.Local local } assign
                when InContext(assign.Value, local.Type, fields, ref count) is { } value:
                rewritten = assign with { Value = value };
                break;
            // 值类型数组的整格写（`str d0, [uv, i, lsl #3]`，d0 是 `fmov` 出来的 8 字节立即数）：元素类型就是这颗值的类型，常量有定义的字节盖得住整个元素才解。
            // x-racer ImageEffects.Quads.GetMesh 的 `uv[i] = new Vector2(0f, 1f)` 曾写成 `FromPointer<Vector2>((long)0.0078125)`。
            case SemanticStatement.Assign { Target: SemanticExpression.ArrayElement { Second: null } element } assign
                when ElementType(element, fields) is { } slot
                     && InContext(assign.Value, slot, fields, ref count) is { } value:
                rewritten = assign with { Target = element with { Type = slot }, Value = value };
                break;
            case SemanticStatement.Return { Value: { } returned } ret
                when returnType is not null && InContext(returned, returnType, fields, ref count) is { } value:
                rewritten = ret with { Value = value };
                break;
        }

        folded += count;
        return rewritten;
    }

    private static byte[] Repeat(ulong bits, int elementBytes, int size)
    {
        var image = new byte[size];
        for (var offset = 0; offset < size; offset++)
        {
            image[offset] = (byte)(bits >> ((offset % elementBytes) * 8));
        }

        return image;
    }

    /// <summary>
    /// 值类型数组元素的类型：元素节点自己带着就用它，否则按数组的类型取（节点上常是 Unknown；数组类型给的非基元元素先按引用，是不是值类型问 metadata）。
    /// </summary>
    private static TypeConstraint? ElementType(SemanticExpression.ArrayElement element, IInstanceFieldLookup fields) =>
        element.Type is TypeConstraint.ManagedValue
            ? element.Type
            : ManagedArrayType.TryElement(element.Array.Type, out var declared)
              && declared is TypeConstraint.ManagedReference { Type: { } key }
              && fields.IsValueType(key) == true
                ? new TypeConstraint.ManagedValue(key, declared.Evidence)
                : null;

    private static SemanticExpression Expression(SemanticExpression expression, IInstanceFieldLookup fields, ref int folded)
    {
        switch (expression)
        {
            case SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call
                when Arguments(call.Arguments, call.ParameterTypes, fields, ref folded) is { } arguments:
                return call with { Arguments = arguments };

            case SemanticExpression.NewObject
                {
                    ObjectType: var enumKey,
                    Arguments: [SemanticExpression.Constant enumConstArg, .. var enumRest]
                } enumCreated
                when enumRest.All(a => a is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true })
                     && fields.FindInstanceField(enumKey, 0) is { Key.Name: "value__", Type: TypeConstraint.Integer enumUnderlying }
                     && SemanticConstants.TryInt64(enumConstArg, out _):
                folded++;
                return new SemanticExpression.Constant(
                    enumConstArg.Value,
                    new TypeConstraint.Enum(enumKey, enumUnderlying, enumCreated.Evidence),
                    enumCreated.Evidence);

            case SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created
                when Arguments(created.Arguments, created.ParameterTypes, fields, ref folded) is { } arguments:
                return created with { Arguments = arguments };

            default:
                return expression;
        }
    }

    private static ImmutableArray<SemanticExpression>? Arguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameters,
        IInstanceFieldLookup fields,
        ref int folded)
    {
        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length && index < parameters.Length; index++)
        {
            if (InContext(arguments[index], parameters[index], fields, ref folded) is not { } value)
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[index] = value;
        }

        return builder?.ToImmutable();
    }

    /// <summary>
    /// 值类型位置上的值：裸整数常量解成 <c>new T { … }</c>；select 两臂各自按这个位置解。没有可解的返回 null。
    /// 引用位置（类、接口、数组、字符串）上的裸整数 0 是空引用（<c>mov x1, xzr</c>）：尾部复制进两条路之后，
    /// <c>"…" + objectType?.ToString()</c> 的空臂（φ 的那一路 <c>x1 = 0</c>）原来写成 <c>"…" + 0L</c>（XmlNodeConverter.ReadJson）。
    /// </summary>
    private static SemanticExpression? InContext(
        SemanticExpression value,
        TypeConstraint target,
        IInstanceFieldLookup fields,
        ref int folded)
    {
        if (target is TypeConstraint.ManagedReference { Type: { } referenced }
            && fields.IsValueType(referenced) is false)
        {
            return NullInContext(value, target, ref folded);
        }

        if (target is not TypeConstraint.ManagedValue { Type: { } type }
            || !ValueImageDecoding.IsAggregate(type, fields)
            || fields.UnboxedInstanceSize(type) is not int size)
        {
            return null;
        }

        switch (value)
        {
            case SemanticExpression.Constant constant
                when ValueImageDecoding.TryImage(constant, out var image, out var defined)
                     && size <= defined
                     && ValueImageDecoding.Whole(type, image.AsSpan(0, size), fields, null, constant.Evidence) is { } whole:
                folded++;
                return whole;

            // AAPCS64 HFA 多通道浮点值类型（如 Vector2/Vector3/Vector4）：当标量 32 位整数位模式字面量赋给整颗 HFA 槽（其余通道为默认 0）时，
            // 低 4 字节对应第 0 个 float 成员（例如 0xFF800000 -> new Vector3(float.NegativeInfinity, 0f, 0f)）。
            case SemanticExpression.Constant hfaConst
                when ValueImageDecoding.TryImage(hfaConst, out var hfaImg, out var hfaDefined)
                     && hfaDefined is 4 or 8
                     && size > hfaDefined
                     && size <= 16
                     && size % 4 == 0
                     && fields.ValueTypeInstanceFields(type) is { Length: >= 2 } hfaFields
                     && hfaFields.All(f => f.Type is TypeConstraint.Float { Width: 32 }):
            {
                var padded = new byte[size];
                hfaImg.AsSpan(0, hfaDefined).CopyTo(padded);
                if (ValueImageDecoding.Whole(type, padded, fields, null, hfaConst.Evidence) is { } paddedWhole)
                {
                    folded++;
                    return paddedWhole;
                }

                return null;
            }

            // 常量广播（`fmov v0.2s, #1.0` / `movi`）写进不超过 8 字节的值：广播至少两条 lane、8 个字节，前 8 个字节就是元素位型一遍遍铺开，
            // 和几条 lane 无关（x-racer ImageEffects.Quads.GetMesh 的 `uv[i] = new Vector2(1f, 1f)`）。更宽的值要看写的是 d 还是 q，不在这里解。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat", Arguments: [SemanticExpression.Constant element], AccessWidth: var elementBytes } splat
                when size <= 8
                     && elementBytes is 1 or 2 or 4 or 8
                     && size % elementBytes == 0
                     && ValueImageDecoding.SplatElementBits(element, elementBytes) is { } bits
                     && ValueImageDecoding.Whole(type, Repeat(bits, elementBytes, size), fields, null, splat.Evidence) is { } splatted:
                folded++;
                return splatted;

            // 降层把返回寄存器按签名重解释成 abi.return_cast(x0)：解出整颗值之后这层重解释就不需要了。
            case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var register] }
                when InContext(register, target, fields, ref folded) is { } decoded:
                return decoded;

            // 寄存器里超出值体积的那些位没有定义（AAPCS64 C.12）：clang 把 4 字节的 Color32 再返回出去之前
            // `and x0, x0, #0xffffffff` 清掉它们。掩码恰好盖住这颗值的全部字节、另一侧已经是这个类型时，就是这颗值本身。
            case SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right }
                when size < 8
                     && (SemanticConstants.TryInt64(left, out var mask) ? right : SemanticConstants.TryInt64(right, out mask) ? left : null) is { } masked
                     && unchecked((ulong)mask) == (1UL << (size * 8)) - 1
                     && masked.Type is TypeConstraint.ManagedValue { Type: { } maskedType }
                     && TypeKey.SameDefinition(maskedType, type):
                folded++;
                return masked;

            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments.Length: 3 } select:
            {
                var whenTrue = InContext(select.Arguments[1], target, fields, ref folded);
                var whenFalse = InContext(select.Arguments[2], target, fields, ref folded);
                if (whenTrue is null && whenFalse is null)
                {
                    return null;
                }

                var arguments = select.Arguments.ToBuilder();
                arguments[1] = whenTrue ?? select.Arguments[1];
                arguments[2] = whenFalse ?? select.Arguments[2];
                return select with { Arguments = arguments.ToImmutable(), Type = target };
            }

            default:
                return null;
        }
    }

    private static SemanticExpression? NullInContext(SemanticExpression value, TypeConstraint target, ref int folded)
    {
        switch (value)
        {
            case SemanticExpression.Constant { Type: TypeConstraint.Integer or TypeConstraint.Unknown } zero
                when SemanticConstants.TryInt64(zero, out var bits) && bits == 0:
                folded++;
                return zero with { Type = target };

            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments.Length: 3 } select:
            {
                var whenTrue = NullInContext(select.Arguments[1], target, ref folded);
                var whenFalse = NullInContext(select.Arguments[2], target, ref folded);
                if (whenTrue is null && whenFalse is null)
                {
                    return null;
                }

                var arguments = select.Arguments.ToBuilder();
                arguments[1] = whenTrue ?? select.Arguments[1];
                arguments[2] = whenFalse ?? select.Arguments[2];
                return select with { Arguments = arguments.ToImmutable() };
            }

            default:
                return null;
        }
    }

    }

    private static class ReceiverDowncastSolver
    {
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var changed = false;
        SemanticExpression Cast(SemanticExpression receiver, TypeKey declared)
        {
            changed = true;
            return new SemanticExpression.Unary("cast", receiver, new TypeConstraint.ManagedReference(declared, receiver.Evidence), receiver.Evidence);
        }

        bool Narrower(SemanticExpression receiver, TypeKey declared) =>
            receiver is not (SemanticExpression.Parameter { Index: -1 } or SemanticExpression.Unary { Operator: "cast" or "as" })
            && receiver.Type is TypeConstraint.ManagedReference { Type: { } held }
            && !TypeKey.SameDefinition(held, declared)
            && lookup.IsAssignableTo(held, declared, context) != true
            && lookup.IsAssignableTo(declared, held, context) == true;

        var closed = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Select(node => node.Type is TypeConstraint.ManagedReference { Type: { IsConstructed: true } type } ? type : (TypeKey?)null)
            .OfType<TypeKey>()
            .Where(type => !type.Arguments.Any(SharedGenericUseFolding.IsSystemObject))
            .Distinct()
            .ToList();

        // 共享代码里成员键上的声明类型可能是占位（`Registerations<object>`）或未带实参的开放泛型定义（`Serializer`1`）：
        // 方法里已经有写明实参的同一泛型（`Serializer<T>`、`new Registerations<T>()`）就按它转；
        // 若连唯一闭合实例也找不到且声明类型是未闭合的开放泛型定义，绝不插开放转型（发射端会补成 `<object>`，运行期抛 InvalidCastException）。
        static bool IsUnclosedGeneric(TypeKey key) =>
            key.Name.Contains('`', StringComparison.Ordinal) && key.Arguments.IsDefaultOrEmpty;

        TypeKey? Stated(TypeKey declared)
        {
            if (declared.Arguments.Any(SharedGenericUseFolding.IsSystemObject) || IsUnclosedGeneric(declared))
            {
                var matches = closed.Where(type => TypeKey.SameDefinition(type, declared)).ToList();
                if (matches is [var only])
                {
                    return only;
                }

                if (matches.Count > 1 || IsUnclosedGeneric(declared))
                {
                    return null;
                }
            }

            return declared;
        }

        // 值类型在偏移 0 处被提前折成首字段的调用接收者（如完全共享枚举器栈槽上的 `enumerator._list.Dispose()`）：
        // 若首字段类型确定不可赋给被调方法声明类型（List<T> 不实现 IDisposable），而值类型宿主本身正是（或实现）该声明类型，
        // 按 ECMA-335 调用接收者实为该值类型宿主本身。
        bool TryUnwrapZeroOffsetValueFieldReceiver(SemanticExpression receiver, TypeKey declared, out SemanticExpression unwrapped)
        {
            unwrapped = receiver;
            if (receiver is not SemanticExpression.Field { IsStatic: false, Receiver: { } host, Key: var fieldKey, Type: var fieldType }
                || host.Type is not TypeConstraint.ManagedValue { Type: var hostType }
                || lookup.IsValueType(hostType, context) != true
                || lookup.FindInstanceField(hostType, 0, context) is not { Key.Name: var zeroFieldName }
                || !string.Equals(zeroFieldName, fieldKey.Name, StringComparison.Ordinal)
                || ManagedArrayType.KeyOf(fieldType) is not { } fieldTypeKey
                || lookup.IsAssignableTo(fieldTypeKey, declared, context) != false)
            {
                return false;
            }

            if (TypeKey.SameDefinition(hostType, declared)
                || lookup.IsAssignableTo(hostType, declared, context) == true)
            {
                changed = true;
                unwrapped = host;
                return true;
            }

            return false;
        }

        var result = SemanticExpressionMap.Map(method, expression => expression switch
        {
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.DeclaringType: var declared } field
                when Narrower(receiver, declared) && Stated(declared) is { } target =>
                field with { Receiver = Cast(receiver, target) },
            SemanticExpression.Call { Receiver: { } receiver, Method.DeclaringType: var declared } call
                when TryUnwrapZeroOffsetValueFieldReceiver(receiver, declared, out var host) =>
                call with { Receiver = host },
            SemanticExpression.Call { Receiver: { } receiver, Method.DeclaringType: var declared, Dispatch: not CallDispatch.Base } call
                when Narrower(receiver, declared) && Stated(declared) is { } target =>
                call with { Receiver = Cast(receiver, target) },
            _ => expression
        });
        return changed ? result : method;
    }

    }
}
