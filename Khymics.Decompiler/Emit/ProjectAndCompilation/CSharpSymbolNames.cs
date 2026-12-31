using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Emit;

internal sealed class CSharpSymbolNames
{
    private readonly Dictionary<int, string> _parameters = [];
    private readonly Dictionary<int, TypeConstraint> _parameterTypes = [];
    private readonly Dictionary<int, string> _locals = [];
    private readonly HashSet<int> _definedLocals = [];
    private readonly HashSet<string> _used = new(StringComparer.Ordinal)
    {
        "_",
        "__block"
    };
    private readonly HashSet<string> _scopedParameterNames = new(StringComparer.Ordinal);
    private readonly bool _allowThis;
    private readonly IReadOnlyDictionary<int, string> _suggested;
    private int _syntheticLocalId = -10000;

    public CSharpSymbolNames(
        IEnumerable<SemanticExpression.Parameter> parameters,
        bool allowThis,
        StructuredStatement body,
        IReadOnlyDictionary<int, string>? suggestedLocalNames = null)
    {
        _allowThis = allowThis;
        _suggested = suggestedLocalNames ?? new Dictionary<int, string>();
        CollectDefinitions(body, _definedLocals);
        foreach (var parameter in parameters.OrderBy(item => item.Index))
        {
            if (!_parameters.ContainsKey(parameter.Index))
            {
                _parameters.Add(
                    parameter.Index,
                    Allocate(
                        CSharpNames.Identifier(parameter.Name, $"arg{parameter.Index}"),
                        $"arg{parameter.Index}"));
                _parameterTypes.Add(parameter.Index, parameter.Type);
            }
        }
    }

    /// <summary>方法签名里这个形参声明成的类型（写名字时就是它；使用处的类型可能只是寄存器视图）。</summary>
    public TypeConstraint? DeclaredParameterType(int index) =>
        _parameterTypes.GetValueOrDefault(index);

    public bool AllowThis => _allowThis;

    public bool IsDefined(SemanticExpression.Local local) =>
        _definedLocals.Contains(local.Id);

    /// <summary>
    /// 发射期为临时拆分语句（例如 CS1612 值类型属性返回值修改）分配不与 SSA 局部冲突的合成局部，并登记为已定义。
    /// </summary>
    public SemanticExpression.Local AllocateSyntheticLocal(
        string preferred,
        TypeConstraint type,
        EvidenceSet evidence)
    {
        var id = _syntheticLocalId--;
        var name = Allocate(CSharpNames.Identifier(preferred, "value"), "value", avoidScopedParameters: true);
        _locals[id] = name;
        _definedLocals.Add(id);
        return new SemanticExpression.Local(id, name, type, evidence);
    }

    /// <summary>
    /// 发射时算作有定义的局部（直接赋值、out 实参、foreach / using 头、lambda 体里的赋值）。
    /// 其余局部的读写成「未定义局部值」，不在这里声明。
    /// </summary>
    internal static HashSet<int> DefinedLocals(StructuredStatement body)
    {
        var result = new HashSet<int>();
        CollectDefinitions(body, result);
        return result;
    }

    public bool TryParameter(
        SemanticExpression.Parameter parameter,
        out string name) =>
        _parameters.TryGetValue(parameter.Index, out name!);

    /// <summary>
    /// 发射 lambda 体时临时挂上闭包形参。外层方法的同号形参要让开，否则
    /// <c>(action) =&gt; action.Foo()</c> 会变成 <c>Unknown("未声明参数索引 0")</c>。
    /// </summary>
    public ParameterScope EnterParameters(
        IEnumerable<SemanticExpression.Parameter> parameters)
    {
        var saved = new List<(int Index, string? Name, TypeConstraint? Type)>();
        var allocated = new List<string>();
        foreach (var parameter in parameters.OrderBy(item => item.Index))
        {
            saved.Add((parameter.Index, _parameters.GetValueOrDefault(parameter.Index), _parameterTypes.GetValueOrDefault(parameter.Index)));
            var baseName = CSharpNames.Identifier(parameter.Name, $"arg{parameter.Index}");
            var name = Allocate(baseName, $"arg{parameter.Index}");
            allocated.Add(name);
            _scopedParameterNames.Add(name);
            _parameters[parameter.Index] = name;
            _parameterTypes[parameter.Index] = parameter.Type;
        }

        return new ParameterScope(this, saved, allocated);
    }

    public sealed class ParameterScope : IDisposable
    {
        private readonly CSharpSymbolNames _names;
        private readonly List<(int Index, string? Name, TypeConstraint? Type)> _saved;
        private readonly List<string> _allocated;
        private bool _disposed;

        internal ParameterScope(
            CSharpSymbolNames names,
            List<(int Index, string? Name, TypeConstraint? Type)> saved,
            List<string> allocated)
        {
            _names = names;
            _saved = saved;
            _allocated = allocated;
        }

        public void Dispose()
        {
            if (_disposed)
            {
                return;
            }

            _disposed = true;
            foreach (var (index, name, type) in _saved)
            {
                if (name is null)
                {
                    _names._parameters.Remove(index);
                }
                else
                {
                    _names._parameters[index] = name;
                }

                if (type is null)
                {
                    _names._parameterTypes.Remove(index);
                }
                else
                {
                    _names._parameterTypes[index] = type;
                }
            }

            foreach (var name in _allocated)
            {
                _names._used.Remove(name);
            }
        }
    }

    public string Parameter(SemanticExpression.Parameter parameter)
    {
        if (_parameters.TryGetValue(parameter.Index, out var name))
        {
            return name;
        }

        name = Allocate(
            CSharpNames.Identifier(parameter.Name, $"arg{parameter.Index}"),
            $"arg{parameter.Index}");
        _parameters.Add(parameter.Index, name);
        return name;
    }

    public string Local(SemanticExpression.Local local)
    {
        if (_locals.TryGetValue(local.Id, out var name))
        {
            return name;
        }

        // 按来源起的名字优先于寄存器名：`lastUpdateCrit` 与 `v0_v509` 指的是同一个值，
        // 但只有前者说得出这个值是什么。
        name = Allocate(
            CSharpNames.Identifier(
                _suggested.GetValueOrDefault(local.Id) ?? local.PreferredName,
                $"v{local.Id}"),
            $"v{local.Id}",
            avoidScopedParameters: true);
        _locals.Add(local.Id, name);
        return name;
    }

    /// <summary>
    /// 名字撞了就在后面加序号（<c>num</c>、<c>num2</c>……）。同名的值在一段代码里往往确实是
    /// 同一类东西，编号比拼上寄存器号好读；序号也用完了才退回带来源的后缀。
    /// </summary>
    private string Allocate(string preferred, string suffix, bool avoidScopedParameters = false)
    {
        bool TryReserve(string candidate)
        {
            if (avoidScopedParameters && _scopedParameterNames.Contains(candidate))
            {
                return false;
            }

            return _used.Add(candidate);
        }

        if (TryReserve(preferred))
        {
            return preferred;
        }

        var stem = preferred.TrimStart('@');
        var separator = stem.Length > 0 && char.IsDigit(stem[^1]) ? "_" : "";
        for (var ordinal = 2; ordinal <= 64; ordinal++)
        {
            var numbered = CSharpNames.Identifier($"{stem}{separator}{ordinal}", stem);
            if (TryReserve(numbered))
            {
                return numbered;
            }
        }

        var safeSuffix = CSharpNames.Identifier(suffix, "value").TrimStart('@');
        var candidate = $"{stem}_{safeSuffix}";
        var index = 2;
        while (!TryReserve(CSharpNames.Identifier(candidate, safeSuffix)))
        {
            candidate = $"{stem}_{safeSuffix}_{index++}";
        }

        return CSharpNames.Identifier(candidate, safeSuffix);
    }

    private static void CollectDefinitions(
        StructuredStatement statement,
        ISet<int> result)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                CollectFromStatement(semantic.Statement, result);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectDefinitions(child, result);
                }

                break;
            case StructuredStatement.If conditional:
                CollectFromHeader(conditional.Condition, result);
                CollectDefinitions(conditional.Then, result);
                if (conditional.Else is not null)
                {
                    CollectDefinitions(conditional.Else, result);
                }

                break;
            case StructuredStatement.While loop:
                CollectFromHeader(loop.Condition, result);
                CollectDefinitions(loop.Body, result);
                break;
            case StructuredStatement.DoWhile loop:
                CollectFromHeader(loop.Condition, result);
                CollectDefinitions(loop.Body, result);
                break;
            case StructuredStatement.For loop:
                CollectFromStatement(loop.Initializer, result);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        CollectFromStatement(extra, result);
                    }
                }

                CollectFromHeader(loop.Condition, result);
                CollectFromStatement(loop.Iterator, result);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        CollectFromStatement(extra, result);
                    }
                }

                CollectDefinitions(loop.Body, result);
                break;
            case StructuredStatement.ForEach loop:
                // foreach 的循环变量由语句自己定义。
                if (loop.Item is { } element)
                {
                    result.Add(element.Id);
                }

                CollectFromHeader(loop.Collection, result);
                CollectDefinitions(loop.Body, result);
                break;
            case StructuredStatement.Using scoped:
                // using 的资源局部由语句自己定义。
                result.Add(scoped.Resource.Id);
                CollectFromHeader(scoped.Initializer, result);
                CollectDefinitions(scoped.Body, result);
                break;
            case StructuredStatement.Switch selection:
                CollectFromHeader(selection.Selector, result);
                foreach (var item in selection.Cases)
                {
                    CollectDefinitions(item.Body, result);
                }

                CollectDefinitions(selection.Default, result);
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is { } caught)
                {
                    result.Add(caught.Id);
                }

                CollectDefinitions(guarded.Body, result);
                CollectDefinitions(guarded.Handler, result);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is { } clauseCaught)
                        {
                            result.Add(clauseCaught.Id);
                        }

                        if (clause.Filter is { } filter)
                        {
                            CollectFromHeader(filter, result);
                        }

                        CollectDefinitions(clause.Body, result);
                    }
                }

                if (guarded.Finally is { } fin)
                {
                    CollectDefinitions(fin, result);
                }

                break;
        }
    }

    /// <summary>语句头上的式子（条件、集合、选择子）：out 实参，和式子里 lambda 体的赋值（<c>if (list.Exists((s) =&gt; { var p = s.Owner; … }))</c>）。</summary>
    private static void CollectFromHeader(SemanticExpression header, ISet<int> result)
    {
        CollectOutLocals(header, result);
        foreach (var nested in NestedLambdaBodies.Of(header))
        {
            CollectDefinitions(nested, result);
        }
    }

    private static void CollectFromStatement(SemanticStatement statement, ISet<int> result)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            })
        {
            result.Add(local.Id);
        }

        CollectOutLocals(statement, result);
        foreach (var nested in NestedLambdaBodies.Of(statement))
        {
            CollectDefinitions(nested, result);
        }
    }

    private static void CollectOutLocals(SemanticStatement statement, ISet<int> result)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            CollectOutLocals(expression, result);
        }
    }

    private static void CollectOutLocals(SemanticExpression expression, ISet<int> result)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            ImmutableArray<SemanticExpression> args;
            ImmutableArray<TypeConstraint> paramTypes;
            if (item is SemanticExpression.Call call)
            {
                args = call.Arguments;
                paramTypes = call.ParameterTypes;
            }
            else if (item is SemanticExpression.NewObject created)
            {
                args = created.Arguments;
                paramTypes = created.ParameterTypes;
            }
            else
            {
                continue;
            }

            if (paramTypes.IsDefaultOrEmpty || args.IsDefaultOrEmpty)
            {
                continue;
            }

            var count = Math.Min(args.Length, paramTypes.Length);
            for (var index = 0; index < count; index++)
            {
                if (paramTypes[index] is TypeConstraint.ManagedByRef
                    {
                        Direction: not ByRefDirection.In
                    }
                    && UnwrapAddressOf(args[index]) is SemanticExpression.Local local)
                {
                    result.Add(local.Id);
                }
            }
        }
    }

    private static SemanticExpression UnwrapAddressOf(SemanticExpression expression)
    {
        while (expression is SemanticExpression.AddressOf addr)
        {
            expression = addr.Target;
        }

        return expression;
    }
}
