using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 寄存器里碰巧留着的实参。被调方不读的形参，死实参消除之后调用方就不设它，寄存器里还是别的东西：入口时的形参（<c>Refresh(object[] arg)</c> 里
/// <c>UpdateView(BaseEvent)</c> 的 x1 还是 arg）、别的标量局部，或者刚为类初始化 / 内联的类型转换加载的类型指针（<c>Log(typeof(Logger), info)</c>）。
/// 接到这个引用类型的形参上既不是上行转换，可验证的 IL 又写不出不带 castclass 的下行，所以不可能是源码的实参：写成形参类型的 default（引用就是 null）。
/// 只认这几种一定是寄存器残留的值；字段读、调用结果类型对不上多半是别的问题（相同代码折叠记错的方法），不动。
///
/// 但「不加 castclass 写不出下行」只在没有类型检查的地方成立：<c>if (provider is Type type) return GetAttribute&lt;T&gt;(type);</c>
/// 里 isinst 的结果就是原指针，clang 直接把 provider 传过去。所以沿结构化树带着「此处已证 x 是 T」的事实走
/// （<c>if ((x as T) != null)</c> 的 then、<c>if ((x as T) == null) return …;</c> 之后）：在那里这个实参是 <c>(T)x</c>，不是残留
/// （以前写成 <c>GetAttribute&lt;T&gt;(null)</c>，静默错码）。只对整个方法里不再被赋值的形参 / 局部记事实。
/// </summary>
public sealed class StructuredStaleArgumentPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var walker = new Walker(context.FieldLookup, context.Callees, context.Semantic.Method.DeclaringType, TypeHandleLocals(body), StableVariables(body, context.Semantic));
        return walker.Block(body, ImmutableDictionary<string, TypeKey>.Empty);
    }

    private sealed class Walker(IInstanceFieldLookup? lookup, ICalleeOutliningFacts? callees, TypeKey declaring, IReadOnlySet<int> typeHandles, IReadOnlySet<string> stable)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block, ImmutableDictionary<string, TypeKey> facts)
        {
            var statements = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                // 标签之后可能是从别处跳进来的：前面那些检查不一定走过。
                if (statement is StructuredStatement.Label)
                {
                    facts = ImmutableDictionary<string, TypeKey>.Empty;
                }

                statements.Add(Statement(statement, facts));
                // `if ((x as T) == null) return …;` 之后 x 就是 T；then 一定转移走、else 不转移时同理取 then 的反面。
                if (statement is StructuredStatement.If conditional)
                {
                    var thenExits = StructuredContinuation.EndsWithTransfer(conditional.Then);
                    var elseExits = conditional.Else is { } otherwise && StructuredContinuation.EndsWithTransfer(otherwise);
                    if (thenExits && !elseExits)
                    {
                        facts = With(facts, conditional.Condition, positive: false);
                    }
                    else if (elseExits && !thenExits)
                    {
                        facts = With(facts, conditional.Condition, positive: true);
                    }
                }
            }

            return block with { Statements = statements.ToImmutable() };
        }

        private StructuredStatement Statement(StructuredStatement statement, ImmutableDictionary<string, TypeKey> facts)
        {
            SemanticExpression Map(SemanticExpression expression) => SemanticExpressionMap.Map(expression, node => Expression(node, facts));
            return statement switch
            {
                StructuredStatement.Block block => Block(block, facts),
                StructuredStatement.If conditional => conditional with
                {
                    Condition = Map(conditional.Condition),
                    Then = Block(conditional.Then, With(facts, conditional.Condition, positive: true)),
                    Else = conditional.Else is { } otherwise ? Block(otherwise, With(facts, conditional.Condition, positive: false)) : null
                },
                StructuredStatement.While loop => loop with { Condition = Map(loop.Condition), Body = Block(loop.Body, facts) },
                StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body, facts), Condition = Map(loop.Condition) },
                StructuredStatement.For loop => loop with
                {
                    Initializer = (SemanticStatement.Assign)SemanticExpressionMap.Map(loop.Initializer, node => Expression(node, facts)),
                    ExtraInitializers = loop.ExtraInitializers.IsDefault
                        ? loop.ExtraInitializers
                        : [.. loop.ExtraInitializers.Select(e => (SemanticStatement.Assign)SemanticExpressionMap.Map(e, node => Expression(node, facts)))],
                    Condition = Map(loop.Condition),
                    Iterator = (SemanticStatement.Assign)SemanticExpressionMap.Map(loop.Iterator, node => Expression(node, facts)),
                    ExtraIterators = loop.ExtraIterators.IsDefault
                        ? loop.ExtraIterators
                        : [.. loop.ExtraIterators.Select(e => (SemanticStatement.Assign)SemanticExpressionMap.Map(e, node => Expression(node, facts)))],
                    Body = Block(loop.Body, facts)
                },
                StructuredStatement.ForEach loop => loop with { Collection = Map(loop.Collection), Body = Block(loop.Body, facts) },
                StructuredStatement.Using guarded => guarded with { Initializer = Map(guarded.Initializer), Body = Block(guarded.Body, facts) },
                StructuredStatement.Switch selection => selection with
                {
                    Selector = Map(selection.Selector),
                    Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, facts) })],
                    Default = Block(selection.Default, facts)
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = Block(guarded.Body, facts),
                    Handler = Block(guarded.Handler, facts),
                    Catches = guarded.Catches.IsDefault
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(c => c with
                        {
                            Filter = c.Filter is { } filter ? Map(filter) : null,
                            Body = Block(c.Body, facts)
                        })],
                    Finally = guarded.Finally is { } fin ? Block(fin, facts) : null
                },
                _ => StructuredExpressionMap.Map(statement, node => Expression(node, facts))
            };
        }

        /// <summary>条件成立（<paramref name="positive"/>）或不成立时得出的「x 是 T」；只认 <c>(x as T) != null</c> 及其反面、<c>&amp;&amp;</c> 的各项。</summary>
        private ImmutableDictionary<string, TypeKey> With(ImmutableDictionary<string, TypeKey> facts, SemanticExpression condition, bool positive)
        {
            switch (condition)
            {
                case SemanticExpression.Unary { Operator: "!", Operand: var operand }:
                    return With(facts, operand, !positive);
                case SemanticExpression.Binary { Operator: "&&", Left: var left, Right: var right } when positive:
                    return With(With(facts, left, true), right, true);
                case SemanticExpression.Binary { Operator: "||", Left: var left, Right: var right } when !positive:
                    return With(With(facts, left, false), right, false);
                case SemanticExpression.Binary { Operator: "==" or "!=" } compare
                    when (compare.Left, compare.Right) is (SemanticExpression.Unary { Operator: "as", Operand: var tested, Type: TypeConstraint.ManagedReference { Type: { } type } }, SemanticExpression.Constant { Value: null or 0L or 0 })
                         && (compare.Operator == "!=") == positive
                         && Key(tested) is { } key
                         && stable.Contains(key):
                    return facts.SetItem(key, type);
                default:
                    return facts;
            }
        }

        private SemanticExpression Expression(SemanticExpression expression, ImmutableDictionary<string, TypeKey> facts)
        {
            if (expression is not SemanticExpression.Call { ParameterTypes: { IsDefault: false } types, Arguments: var arguments } call
                || types.Length != arguments.Length)
            {
                return expression;
            }

            var rewritten = arguments;
            for (var index = 0; index < arguments.Length; index++)
            {
                if (!IsStale(arguments[index], types[index], lookup, declaring, typeHandles))
                {
                    continue;
                }

                // 已证是 T（或 T 的子类）的形参 / 局部：它就是源码里那个转型后的值。
                if (Key(arguments[index]) is { } key
                    && facts.TryGetValue(key, out var proven)
                    && types[index] is TypeConstraint.ManagedReference { Type: { } target }
                    && (TypeKey.SameDefinition(proven, target) || lookup?.IsAssignableTo(proven, target, declaring) == true))
                {
                    rewritten = rewritten.SetItem(index, new SemanticExpression.Unary("cast", arguments[index], new TypeConstraint.ManagedReference(proven, arguments[index].Evidence), arguments[index].Evidence));
                    continue;
                }

                // 若能查到被调方方法体且被调方实际读取该形参，则绝不是被 LTO 消掉的死实参——
                // 绝不静默把真实实参替换成 default/null！
                if (IsCalleeKnownToReadParameter(call, index, callees))
                {
                    continue;
                }

                rewritten = rewritten.SetItem(index, new SemanticExpression.RuntimeIntrinsic("Default", [], types[index], arguments[index].Evidence));
            }

            return rewritten == arguments ? expression : call with { Arguments = rewritten };
        }

        private static bool IsCalleeKnownToReadParameter(SemanticExpression.Call call, int parameterIndex, ICalleeOutliningFacts? callees)
        {
            if (callees is null
                || call.Dispatch != CallDispatch.Direct
                || call.Method is not { } method
                || callees.ResolveMethod(method) is not { } member
                || callees.MemberBody(member) is not { } calleeBody)
            {
                return false;
            }

            return calleeBody.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .Any(node => node is SemanticExpression.Parameter p && p.Index == parameterIndex);
        }
    }

    private static string? Key(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Parameter parameter => "p" + parameter.Index,
            SemanticExpression.Local local => "l" + local.Id,
            _ => null
        };

    /// <summary>整个方法里不再被赋值的形参（一次都没有）与只赋值一次的局部：对它们记下的类型事实一路成立。</summary>
    private static HashSet<string> StableVariables(StructuredStatement.Block body, SemanticMethod method)
    {
        var assigned = new Dictionary<string, int>();
        void Count(StructuredStatement statement)
        {
            void Record(SemanticStatement sem)
            {
                var writes = SemanticVariableWrites.Of(sem);
                foreach (var id in writes.Locals)
                {
                    assigned["l" + id] = assigned.GetValueOrDefault("l" + id) + 1;
                }

                foreach (var index in writes.Parameters)
                {
                    assigned["p" + index] = assigned.GetValueOrDefault("p" + index) + 2;
                }
            }

            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    Record(semantic.Statement);
                    break;
                case StructuredStatement.For loop:
                    Record(loop.Initializer);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            Record(extra);
                        }
                    }

                    Record(loop.Iterator);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            Record(extra);
                        }
                    }

                    break;
                case StructuredStatement.ForEach { Item: { } item }:
                    assigned["l" + item.Id] = assigned.GetValueOrDefault("l" + item.Id) + 2;
                    break;
                case StructuredStatement.Using scoped:
                    assigned["l" + scoped.Resource.Id] = assigned.GetValueOrDefault("l" + scoped.Resource.Id) + 2;
                    break;
                case StructuredStatement.Try guarded:
                    if (guarded.Exception is { } ex)
                    {
                        assigned["l" + ex.Id] = assigned.GetValueOrDefault("l" + ex.Id) + 2;
                    }

                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var c in guarded.Catches)
                        {
                            if (c.Exception is { } ce)
                            {
                                assigned["l" + ce.Id] = assigned.GetValueOrDefault("l" + ce.Id) + 2;
                            }
                        }
                    }

                    break;
            }

            foreach (var child in StructuredEntryTestedDoWhilePass.Children(statement))
            {
                Count(child);
            }
        }

        Count(body);
        // lambda 体里写过的局部/形参随时可能被回调修改，不能当稳定变量。
        foreach (var capturedLocal in ExpressionInliningPass.CapturedWrites(body))
        {
            assigned["l" + capturedLocal] = assigned.GetValueOrDefault("l" + capturedLocal) + 2;
        }

        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            var lambdaStmts = lambda.BodyStatements.Concat(
                lambda.StructuredBody is { } sb
                    ? StructuredExpressionWalk.Semantics(sb)
                    : []);
            foreach (var stmt in lambdaStmts)
            {
                foreach (var paramIdx in SemanticVariableWrites.Of(stmt).Parameters)
                {
                    assigned["p" + paramIdx] = assigned.GetValueOrDefault("p" + paramIdx) + 2;
                }
            }
        }
        var stable = new HashSet<string>();
        foreach (var parameter in method.Parameters)
        {
            if (!assigned.ContainsKey("p" + parameter.Index))
            {
                stable.Add("p" + parameter.Index);
            }
        }

        foreach (var (key, count) in assigned)
        {
            if (key[0] == 'l' && count == 1)
            {
                stable.Add(key);
            }
        }

        return stable;
    }

    /// <summary>每次赋值都是类型指针的局部（元数据读出来定型成那个类，发射成 <c>Type t = typeof(T)</c>）。</summary>
    private static HashSet<int> TypeHandleLocals(StructuredStatement body)
    {
        var handles = new HashSet<int>();
        var others = new HashSet<int>();
        void Visit(StructuredStatement statement)
        {
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } })
            {
                (IsTypeHandle(value) ? handles : others).Add(local.Id);
            }

            foreach (var child in StructuredEntryTestedDoWhilePass.Children(statement))
            {
                Visit(child);
            }
        }

        Visit(body);
        handles.ExceptWith(others);
        return handles;
    }

    private static bool IsTypeHandle(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && (name.StartsWith("metadata.type:", StringComparison.Ordinal) || name.StartsWith("typeof:", StringComparison.Ordinal));

    private static bool IsStale(SemanticExpression argument, TypeConstraint declared, IInstanceFieldLookup? lookup, TypeKey declaring, IReadOnlySet<int> typeHandles)
    {
        if (declared is not TypeConstraint.ManagedReference { Type: { } target }
            || string.IsNullOrEmpty(target.Assembly)
            || target is { Namespace: "System", Name: "Object" })
        {
            return false;
        }

        var holdsType = target is { Namespace: "System", Name: "Type" or "MemberInfo" or "RuntimeType" };
        switch (argument)
        {
            case SemanticExpression.RuntimeIntrinsic when IsTypeHandle(argument):
                return !holdsType;
            case SemanticExpression.Local { Id: var id } when typeHandles.Contains(id):
                return !holdsType;
            case SemanticExpression.Local { Type: TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.Integer { Width: <= 32 } }:
                return true;
            case SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum }:
                return true;
            case SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.ManagedReference { Type: { } source } }:
                return !string.IsNullOrEmpty(source.Assembly)
                    && source is not { Namespace: "System", Name: "Object" }
                    && !MentionsTypeParameter(source)
                    && !MentionsTypeParameter(target)
                    && !(TypeKey.SameDefinition(source, target) && MentionsSharedObjectArgument(target))
                    && (ManagedArrayType.IsArray(source)
                        ? !ManagedArrayType.IsArray(target) && target.Name is not ("Array" or "IEnumerable" or "ICollection" or "IList" or "IEnumerable`1" or "ICollection`1" or "IList`1" or "IReadOnlyList`1" or "IReadOnlyCollection`1")
                        : lookup?.IsAssignableTo(source, target, declaring) == false
                            && lookup?.IsAssignableTo(target, source, declaring) != true);
            default:
                return false;
        }
    }

    private static bool MentionsTypeParameter(TypeKey key) =>
        Semantics.SharedGenericUseFolding.IsTypeParameter(key)
        || (!key.Arguments.IsDefaultOrEmpty && key.Arguments.Any(MentionsTypeParameter));

    private static bool MentionsSharedObjectArgument(TypeKey key) =>
        !key.Arguments.IsDefaultOrEmpty
        && key.Arguments.Any(argument =>
            argument is { Namespace: "System", Name: "Object" }
            || MentionsSharedObjectArgument(argument));
}
