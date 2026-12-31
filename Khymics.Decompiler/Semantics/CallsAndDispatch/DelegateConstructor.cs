using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>运行时委托构造器中显式传入的 MethodInfo*，与调用约定里的隐藏 method 实参无关。</summary>
internal sealed class DelegateConstructor(
    SemanticExpression.Parameter handle,
    IRuntimeDelegateLookup runtime,
    string coreLib,
    DelegateInvokeFacts? layout,
    IReadOnlyDictionary<int, SemanticExpression> definitions)
{
    public static DelegateConstructor? TryBind(
        SemanticMethod method,
        IRuntimeDelegateLookup runtime,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        DelegateInvokeFacts? layout = null)
    {
        if (method.IsStatic || method.Method.Name != ".ctor"
            || method.Parameters is not [_, { Type: TypeConstraint.Integer { Width: 64 } } pointer]
            || !runtime.IsRuntimeDelegateMethod(method.Method))
        {
            return null;
        }

        foreach (var block in method.Blocks.Where(b => b.Id == method.EntryBlockId))
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false, Key.Name: "method",
                            Receiver: SemanticExpression.Parameter { Index: -1 }
                        }
                    } assignment
                    && SemanticDefinitions.Deref(assignment.Value, definitions) is SemanticExpression.Parameter source
                    && pointer.Index == source.Index)
                {
                    return new DelegateConstructor(pointer, runtime,
                        SemanticLayoutHelper.CoreLibAssembly(method, runtime as IInstanceFieldLookup), layout, definitions);
                }
            }
        }

        return null;
    }

    public SemanticExpression? Rewrite(SemanticExpression expression)
    {
        // classlib 的 method_code 是个 IntPtr，但新版 Il2CppDelegate 在相同位置保存的是
        // Il2CppObject* invoke_impl_this。仅在画像确认两个槽位重合时恢复其真实读写类型。
        if (layout is not null && runtime is IInstanceFieldLookup fields
            && expression is SemanticExpression.Field
            {
                IsStatic: false, Key.Name: "method_code" or "m_target",
                Receiver: SemanticExpression.Parameter { Index: -1 }
            } field
            && fields.InstanceFieldOffset(field.Key) is { } fieldOffset)
        {
            var fieldName = (field.Key.Name, field.Type) switch
            {
                ("method_code", TypeConstraint.Integer { Width: 64 }) when fieldOffset == layout.InvokeImplThis => "invoke_impl_this",
                ("m_target", TypeConstraint.ManagedReference) when fieldOffset == layout.Target => "target",
                _ => null
            };
            return fieldName is null ? null : field with
            {
                Key = new FieldKey(field.Key.DeclaringType, fieldName),
                Type = new TypeConstraint.ManagedReference(new TypeKey(coreLib, "System", "Object"), field.Evidence)
            };
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic
            { Name: "load.unknown", Arguments.Length: 1 or 2, AccessWidth: > 0 } load
            || SemanticDefinitions.Deref(load.Arguments[0], definitions) is not SemanticExpression.Parameter source
            || source.Index != handle.Index)
        {
            return null;
        }

        long offset = 0;
        if (load.Arguments.Length == 2 && !SemanticConstants.TryInt64(load.Arguments[1], out offset)
            || offset is < 0 or > int.MaxValue)
        {
            return null;
        }

        var member = runtime.MethodInfoMember(offset, load.AccessWidth);
        var name = (member, load.AccessWidth) switch
        {
            ("virtualMethodPointer" or "methodPointer", 8) => "ReadInt64",
            ("flags", 2) => "ReadInt16",
            ("parameters_count", 1) => "ReadByte",
            _ => null
        };
        if (name is null)
        {
            return null;
        }

        var evidence = load.Evidence;
        var native = new TypeConstraint.Integer(64, Signedness.Signed, evidence) { IsNativeInteger = true };
        var int32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var result = new TypeConstraint.Integer(load.AccessWidth * 8, load.AccessWidth == 1 ? Signedness.Unsigned : Signedness.Signed, evidence);
        var owner = new TypeKey(coreLib, "System.Runtime.InteropServices", "Marshal");
        var read = new SemanticExpression.Call(new MethodKey(owner, name), name, null,
            [new SemanticExpression.Unary("cast", source, native, evidence), new SemanticExpression.Constant((int)offset, int32, evidence)],
            CallDispatch.Direct, result, evidence, [native, int32]);
        return load.AccessWidth == 2
            ? new SemanticExpression.Unary("cast", read, result with { Signedness = Signedness.Unsigned }, evidence)
            : read;
    }
}
