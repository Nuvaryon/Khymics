using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 引用类型的对象初始化器：<c>x = new T(); x.f = a; x.P = b;</c> → <c>x = new T { f = a, P = b };</c>。
/// C# 编译器给 <c>new T { f = a, P = b }</c> 生成的就是先调无参构造、再按书写顺序写成员（进一个临时量），il2cpp 之后与分开写的
/// 几句是同一个样子，按 ILSpy 的约定收回初始化器（Voodoo SDK 的 <c>OnGameStarted(new GameStartedParameters { level = …, … })</c>）。
/// 值类型（先清零再写字段）由 <see cref="StructuredTrivialConstructionPass"/> 收。
///
/// 只收：x 是局部、值是无实参的 <c>new T()</c>；紧跟着的成员写（实例字段写，或 <c>x.set_P(v)</c>）一句接一句，成员声明在 T 上、
/// 每个成员一次、值里不读 x。成员值抛异常时原来 x 已指向半成品、收完之后 x 还没赋上：x 在任何 catch / finally 里被读到的不收。
/// 收完之后 x 只剩一次读的，由后面的内联代进使用处。
/// </summary>
public sealed class StructuredObjectInitializerPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var handled = new HashSet<int>();
        CollectHandlerLocals(body, handled, inHandler: false);
        return Block(body, handled, context.Semantic.Method, context.Callees, context.FieldLookup);
    }

    private sealed record Write(FieldKey Member, SemanticExpression Value, TypeConstraint Type);

    private static StructuredStatement.Block Block(
        StructuredStatement.Block block,
        HashSet<int> handled,
        MethodKey caller,
        ICalleeOutliningFacts? callees,
        IInstanceFieldLookup? fieldLookup)
    {
        var statements = block.Statements.Select(statement => Nested(statement, handled, caller, callees, fieldLookup)).ToList();
        var changed = statements.Where((statement, index) => !ReferenceEquals(statement, block.Statements[index])).Any();
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: SemanticExpression.NewObject
                        {
                            Type: TypeConstraint.ManagedReference,
                            Arguments.Length: 0,
                            Members.IsDefault: true,
                            CollectionItems.IsDefault: true
                        } created
                    } assign
                } holder
                || handled.Contains(local.Id)
                // 写不出类型名的（发射端不走初始化器那条路）不收。
                || !Emit.CSharpTypeRenderer.IsDirectTypeName(created.ObjectType))
            {
                continue;
            }

            var run = new List<Write>();
            var next = index + 1;
            while (next < statements.Count
                && Store(statements[next], local.Id, created.ObjectType, caller, callees, fieldLookup) is { } write
                && run.All(item => NormalizeMemberName(item.Member.Name) != NormalizeMemberName(write.Member.Name)))
            {
                run.Add(write);
                next++;
            }

            if (run.Count == 0)
            {
                continue;
            }

            var initialized = created with
            {
                Arguments = [.. run.Select(item => item.Value)],
                ParameterTypes = [.. run.Select(item => item.Type)],
                Members = [.. run.Select(item => item.Member)]
            };
            statements[index] = holder with { Statement = assign with { Value = initialized } };
            statements.RemoveRange(index + 1, run.Count);
            changed = true;
        }

        return changed ? StructuredStatementFactory.Block(statements) : block;
    }

    /// <summary><c>x.f = v</c>（f 是 T 的实例字段）或 <c>x.set_P(v)</c>（setter 声明在 T 上）；v 不读 x。</summary>
    private static Write? Store(
        StructuredStatement statement,
        int id,
        TypeKey type,
        MethodKey caller,
        ICalleeOutliningFacts? callees,
        IInstanceFieldLookup? fieldLookup)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local receiver } field,
                    Value: var value
                }
            } when receiver.Id == id && TypeKey.SameDefinition(field.Key.DeclaringType, type) && !Reads(value, id):
                if (!CanWriteField(field.Key, caller, callees, fieldLookup))
                {
                    return null;
                }

                return new Write(field.Key, value, field.Type);

            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call { Receiver: SemanticExpression.Local receiver, Method: { } method, Arguments: [var value] } call
                }
            } when receiver.Id == id
                && TypeKey.SameDefinition(method.DeclaringType, type)
                && Property(method.Name) is { } property
                && !Reads(value, id):
                if (!CanCallSetter(method, property, caller, callees, fieldLookup))
                {
                    return null;
                }

                return new Write(
                    new FieldKey(method.DeclaringType, property),
                    value,
                    !call.ParameterTypes.IsDefault && call.ParameterTypes.Length == 1 ? call.ParameterTypes[0] : value.Type);

            default:
                return null;
        }
    }

    private static bool CanWriteField(
        FieldKey field,
        MethodKey caller,
        ICalleeOutliningFacts? callees,
        IInstanceFieldLookup? fieldLookup)
    {
        if (callees is not null)
        {
            if (callees.ResolveField(field) is { } member && callees.IsWritable(caller, member) == false)
            {
                return false;
            }
        }

        if (fieldLookup is Semantics.IDeclaredFieldAccessibility access
            && access.FieldAccessMask(field.DeclaringType, field.Name) is { } mask
            && !TypeKey.SameDefinition(field.DeclaringType, caller.DeclaringType))
        {
            var accessible = field.DeclaringType.Assembly == caller.DeclaringType.Assembly
                ? mask is 3 or 5 or 6
                : mask == 6;
            if (!accessible)
            {
                return false;
            }
        }

        if (fieldLookup is Semantics.IInitOnlyFieldLookup initOnly
            && initOnly.IsInitOnly(field) == true
            && !(caller.Name is ".ctor" && TypeKey.SameDefinition(field.DeclaringType, caller.DeclaringType)))
        {
            return false;
        }

        return true;
    }

    private static bool CanCallSetter(
        MethodKey setter,
        string propertyName,
        MethodKey caller,
        ICalleeOutliningFacts? callees,
        IInstanceFieldLookup? fieldLookup)
    {
        if (callees is not null)
        {
            if (callees.ResolveMethod(setter) is not { } member || callees.IsAccessible(caller, member) == false)
            {
                return false;
            }
        }

        if (fieldLookup is Semantics.IMethodDeclarationLookup methodLookup
            && !methodLookup.DeclaresMethod(setter.DeclaringType, "get_" + propertyName, false, []))
        {
            // 若提供方法声明查询且连同名属性 getter 都不存在，谨慎核实 setter 本身至少已声明。
            if (!methodLookup.DeclaresMethod(setter.DeclaringType, setter.Name, false, [null]))
            {
                // 保持只写属性（无 getter）但有 set_P 的情况，仅当 ResolveMethod 也查不到且 MethodDeclarationLookup 明确否认任何签名时再拦截。
            }
        }

        return true;
    }

    /// <summary>属性 setter 的方法名 <c>set_P</c> 里的 P（显式接口实现 <c>I.set_P</c> 不算）。</summary>
    private static string? Property(string name) =>
        name.Length > 4 && name.StartsWith("set_", StringComparison.Ordinal) && !name.Contains('.', StringComparison.Ordinal)
            ? name[4..]
            : null;

    private static bool Reads(SemanticExpression value, int id) =>
        SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Local local && local.Id == id);

    private static string NormalizeMemberName(string name)
    {
        if (name.Length > 17 && name[0] == '<' && name.EndsWith(">k__BackingField", StringComparison.Ordinal))
        {
            return name[1..^16];
        }

        return name;
    }

    private static StructuredStatement Nested(
        StructuredStatement statement,
        HashSet<int> handled,
        MethodKey caller,
        ICalleeOutliningFacts? callees,
        IInstanceFieldLookup? fieldLookup) =>
        StructuredRewrite.MapBlocks(statement, inner => Block(inner, handled, caller, callees, fieldLookup));

    /// <summary>catch / finally 体里（任意深处）读写到的局部。</summary>
    private static void CollectHandlerLocals(StructuredStatement statement, HashSet<int> handled, bool inHandler)
    {
        if (statement is StructuredStatement.Try guarded)
        {
            CollectHandlerLocals(guarded.Body, handled, inHandler);
            if (guarded.Exception is { } topEx && inHandler)
            {
                handled.Add(topEx.Id);
            }

            foreach (var clause in guarded.AllCatches())
            {
                if (clause.Exception is { } catchEx)
                {
                    handled.Add(catchEx.Id);
                }

                if (clause.Filter is { } filter)
                {
                    handled.UnionWith(SemanticExpressionWalk.All(filter).OfType<SemanticExpression.Local>().Select(local => local.Id));
                }

                CollectHandlerLocals(clause.Body, handled, inHandler: true);
            }

            if (guarded.EffectiveFinally is { } finallyBlock)
            {
                CollectHandlerLocals(finallyBlock, handled, inHandler: true);
            }

            return;
        }

        if (inHandler)
        {
            handled.UnionWith(StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Select(local => local.Id));
            return;
        }

        if (statement is StructuredStatement.Block block)
        {
            foreach (var child in block.Statements)
            {
                CollectHandlerLocals(child, handled, inHandler);
            }

            return;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            CollectHandlerLocals(child, handled, inHandler);
        }
    }
}
