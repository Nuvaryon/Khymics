using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class LocalTypeSolver
{
    private sealed partial class Solver
    {
        private readonly Dictionary<int, List<TypeKey>> _requiredUseTypes = [];
        private readonly HashSet<int> _opaqueUseLocals = [];

        /// <summary>
        /// 收集每个已解出局部在所有读出现处所需的托管引用类型（调用接收者、带形参表的调用实参、字段接收者、返回值）。
        /// 仅用于判定过期的旧节点类型（如接口 <c>IDictionary`2</c> 对定义解 <c>IEnumerable`1</c>）是否被任何使用点真正需要：
        /// 若全部使用点都能直接接受定义解 <c>solved</c>，则把与定义解不兼容的旧节点类型刷新为 <c>solved</c> 恒成立。
        /// </summary>
        public void IndexUseConstraints(SemanticMethod method)
        {
            void RecordUse(SemanticExpression expr, TypeKey? required)
            {
                if (expr is not SemanticExpression.Local local || !_solved.ContainsKey(local.Id))
                {
                    return;
                }

                if (required is not { } req)
                {
                    return;
                }

                if (IsRoot(req, "System.Object"))
                {
                    return;
                }

                if (!_requiredUseTypes.TryGetValue(local.Id, out var list))
                {
                    _requiredUseTypes[local.Id] = list = [];
                }

                list.Add(req);
            }

            void Walk(SemanticExpression expr, bool safeDirect)
            {
                switch (expr)
                {
                    case SemanticExpression.Local local when !safeDirect && _solved.ContainsKey(local.Id):
                        _opaqueUseLocals.Add(local.Id);
                        return;
                    case SemanticExpression.Call call:
                        if (call.Receiver is { } rec)
                        {
                            if (rec is SemanticExpression.Local && call.Method is { DeclaringType: var decl })
                            {
                                RecordUse(rec, decl);
                            }
                            else
                            {
                                Walk(rec, safeDirect: false);
                            }
                        }

                        for (var i = 0; i < call.Arguments.Length; i++)
                        {
                            var arg = call.Arguments[i];
                            if (arg is SemanticExpression.Local)
                            {
                                if (!call.ParameterTypes.IsDefaultOrEmpty && i < call.ParameterTypes.Length)
                                {
                                    if (call.ParameterTypes[i] is TypeConstraint.ManagedReference { Type: { } paramType })
                                    {
                                        RecordUse(arg, paramType);
                                    }
                                    else if (call.ParameterTypes[i] is not TypeConstraint.Unknown)
                                    {
                                        _opaqueUseLocals.Add(((SemanticExpression.Local)arg).Id);
                                    }
                                }
                                else if (arg is SemanticExpression.Local argLocal && _solved.ContainsKey(argLocal.Id))
                                {
                                    _opaqueUseLocals.Add(argLocal.Id);
                                }
                            }
                            else
                            {
                                Walk(arg, safeDirect: false);
                            }
                        }

                        if (call.StructureReturn is { } sret)
                        {
                            Walk(sret, safeDirect: false);
                        }

                        if (call.HiddenMethodInfo is { } hm)
                        {
                            Walk(hm, safeDirect: false);
                        }

                        return;
                    case SemanticExpression.Field { IsStatic: false, Receiver: { } owner, Key.DeclaringType: var ownerType }:
                        if (owner is SemanticExpression.Local)
                        {
                            RecordUse(owner, ownerType);
                        }
                        else
                        {
                            Walk(owner, safeDirect: false);
                        }

                        return;
                    case SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right }:
                        Walk(left, safeDirect: left is SemanticExpression.Local);
                        Walk(right, safeDirect: right is SemanticExpression.Local);
                        return;
                    case SemanticExpression.Unary { Operator: "cast" or "as" or "is" or "!", Operand: var inner }:
                        Walk(inner, safeDirect: inner is SemanticExpression.Local);
                        return;
                    default:
                        foreach (var child in SemanticExpressionWalk.Children(expr))
                        {
                            Walk(child, safeDirect: false);
                        }

                        return;
                }
            }

            foreach (var statement in AllStatements(method))
            {
                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Local rhs }:
                        Walk(rhs, safeDirect: true);
                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }:
                        Walk(value, safeDirect: false);
                        break;
                    case SemanticStatement.Assign { Target: var target, Value: var value }:
                        Walk(target, safeDirect: false);
                        if (value is SemanticExpression.Local && target.Type is TypeConstraint.ManagedReference { Type: { } dstType })
                        {
                            RecordUse(value, dstType);
                        }
                        else
                        {
                            Walk(value, safeDirect: false);
                        }

                        break;
                    case SemanticStatement.Return { Value: { } returned }:
                        if (returned is SemanticExpression.Local && method.ReturnType is TypeConstraint.ManagedReference { Type: { } retType })
                        {
                            RecordUse(returned, retType);
                        }
                        else
                        {
                            Walk(returned, safeDirect: false);
                        }

                        break;
                    default:
                        foreach (var root in SemanticExpressionWalk.Roots(statement))
                        {
                            Walk(root, safeDirect: false);
                        }

                        break;
                }
            }
        }

        /// <summary>把弱的出现改成解；调用结果按 metadata 返回类型补上（引用、bool）。</summary>
        public SemanticExpression Rewrite(SemanticExpression expression, int[] count)
        {
            switch (expression)
            {
                // 值类型局部：只改完全没有类型的出现（Unknown / 无键 ref），64 位整数可能是指向它的地址，不碰。
                case SemanticExpression.Local local
                    when _valueLocals.Contains(local.Id)
                        && _solved.TryGetValue(local.Id, out var valueType)
                        && local.Type is TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null }:
                    count[0]++;
                    return local with { Type = new TypeConstraint.ManagedValue(valueType, local.Evidence) };
                case SemanticExpression.Local { Id: var valueId } when _valueLocals.Contains(valueId):
                    return expression;
                // 强枚举局部：将 Unknown 或同宽弱整数的出现收拢为具体枚举类型。
                case SemanticExpression.Local local
                    when _solvedEnums.TryGetValue(local.Id, out var solvedEnum)
                        && (local.Type is TypeConstraint.Unknown
                            || local.Type is TypeConstraint.Integer integer && integer.Width == solvedEnum.Underlying.Width):
                    count[0]++;
                    return local with { Type = solvedEnum with { Evidence = local.Evidence } };
                // 带指向类型的原生指针局部（含 void*）：将 Unknown、64 位整数或（当解出 T* 时）无类型指针的出现收拢为精确指针类型。
                case SemanticExpression.Local local
                    when _solvedPointers.TryGetValue(local.Id, out var solvedPtr)
                        && !TypeConstraintShape.Same(local.Type, solvedPtr)
                        && (local.Type is TypeConstraint.Unknown
                            or TypeConstraint.Integer { Width: 64 }
                            || (solvedPtr.Pointee is not null && local.Type is TypeConstraint.NativePointer { Pointee: null })):
                    count[0]++;
                    return local with { Type = solvedPtr with { Evidence = local.Evidence } };
                case SemanticExpression.Local local
                    when _solved.TryGetValue(local.Id, out var solved)
                        && !IsRoot(solved, "System.Object") && !IsRoot(solved, "System.Array")
                        && (IsWeak(local.Type) || IsStrictBaseOf(local.Type, solved) || IsStaleContradiction(local.Id, local.Type, solved)):
                    count[0]++;
                    return local with { Type = new TypeConstraint.ManagedReference(solved, local.Evidence) };
                case SemanticExpression.Call { Method: { } method } call
                    when IsWeak(call.Type)
                        && GenericInterfaceReturn(call) is { } genericReturn:
                    count[0]++;
                    return call with { Type = genericReturn };
                case SemanticExpression.Call { Method: { } method } call
                    when IsWeak(call.Type) && DeclaredReturn(method) is { } declared
                        && (declared is TypeConstraint.Integer { Width: 1 }
                            || declared is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }
                            || declared is TypeConstraint.ManagedReference { Type: { } key } && !IsValueKey(key)):
                    count[0]++;
                    return call with { Type = declared };
                // 条件选择本身两臂均为托管引用、能合并出共同引用类型时，同步修正 select 节点的弱类型（如 i64/Unknown），
                // 避免下游发射层按 i64 对两臂生成 `(long)Il2CppIntrinsics.ToPointer(...)`。
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, _, _] } select
                    when IsWeak(select.Type)
                        && FactOf(select) is { Kind: FactKind.Strong, Type: { } selectType }:
                    count[0]++;
                    return select with { Type = new TypeConstraint.ManagedReference(selectType, select.Evidence) };
                default:
                    return expression;
            }
        }

        /// <summary>
        /// 出现上的类型是定义解的严格基类（定义都是 <c>GetSoundData()</c> 返回的 SoundDataSO，出现却按某次
        /// <c>op_Equality(Object, Object)</c> 的形参定成了 UnityEngine.Object）：换成更派生的解。值确实是那个派生类型，
        /// 接受基类的每一处使用都接受它；只在 metadata 证明可赋值时才换。
        /// </summary>
        private bool IsStrictBaseOf(TypeConstraint current, TypeKey solved) =>
            current is TypeConstraint.ManagedReference { Type: { } key }
            && !AccessPathFacts.SameType(key, solved)
            && !IsValueKey(key)
            && lookup?.IsAssignableTo(solved, key, context) == true
            && lookup.IsAssignableTo(key, solved, context) != true;

        /// <summary>
        /// 所有定义共同证明局部是具体托管引用 <paramref name="solved"/>，但旧节点仍残留着与它互不可赋的引用类型
        /// （例如 φ 拆分 / 间接派发还原前的旧寄存器类型 <c>IDictionary</c> 对 <c>IEnumerable</c>）或已标量替换的值类型显示类：
        /// 该旧类型不可能合法承载任何定义值，必须刷新为定义解，避免发射出运行时必抛的 <c>(Stale)((object)expr)</c>。
        /// </summary>
        private bool IsStaleContradiction(int id, TypeConstraint current, TypeKey solved)
        {
            if (current is TypeConstraint.ManagedValue { Type: var valueKey }
                && !IsValueKey(solved)
                && DisplayClassLambdaFolding.IsDisplayClassName(valueKey.Name))
            {
                return true;
            }

            if (current is not TypeConstraint.ManagedReference { Type: { } key }
                || IsValueKey(key)
                || AccessPathFacts.SameType(key, solved))
            {
                return false;
            }

            var solvedToKey = lookup?.IsAssignableTo(solved, key, context);
            if (solvedToKey == true)
            {
                return false;
            }

            var hasRequired = _requiredUseTypes.TryGetValue(id, out var required) && required.Count > 0;
            var allUsesAcceptSolved = !hasRequired
                || required!.All(req => AccessPathFacts.SameType(solved, req)
                    || lookup?.IsAssignableTo(solved, req, context) == true);
            if (!allUsesAcceptSolved)
            {
                return false;
            }

            var keyToSolved = lookup?.IsAssignableTo(key, solved, context);
            if (solvedToKey == false && keyToSolved == false)
            {
                // 两个具体非接口类互相不可赋值（如 DescriptionAttribute 与 Enum）：
                // 即使存在尚未解开的动态使用点（load.unknown / call.indirect，处于 _opaqueUseLocals），
                // 旧类标注在 CLR 类型系统下绝无可能合法承载 solved，必须刷新为定义解，避免后续虚派发按错类查 vtable（静默错码）。
                if (!_opaqueUseLocals.Contains(id)
                    || (lookup?.IsInterface(key) != true && lookup?.IsInterface(solved) != true))
                {
                    return true;
                }

                return false;
            }

            if (_opaqueUseLocals.Contains(id))
            {
                return false;
            }

            // 接口或更派生的旧寄存器类型（如 IDictionary`2 对 IEnumerable`1、IReadOnlyDictionary`2 对 ICollection）：
            // 定义解 solved 无法赋给旧类型 key，且全部使用点都能直接接受 solved（没有任何使用点依赖 key 的专有成员），
            // 说明 key 是拆分/间接派发前的过期寄存器标注，应刷新为定义解 solved。
            return hasRequired;
        }

        private bool IsWeak(TypeConstraint type) => type switch
        {
            TypeConstraint.Unknown or TypeConstraint.NativePointer => true,
            TypeConstraint.Integer { Width: 64 } => true,
            TypeConstraint.ManagedReference { Type: null } => true,
            TypeConstraint.ManagedReference { Type: { } key } => IsRoot(key, "System.Object")
                || IsRoot(key, "System.Array")
                || key.Name is "T" or "T1" or "T2"
                || FactDbSemanticAdapters.IsBareTypeParameter(key)
                    && lookup?.IsValueType(key, context) is null
                    && lookup?.IsInterface(key) is null
                || key.Name.Contains('`', StringComparison.Ordinal) && key.Arguments.Length == 0,
            _ => false
        };
    }
}
