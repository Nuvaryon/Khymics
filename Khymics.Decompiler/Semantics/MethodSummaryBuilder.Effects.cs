using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

internal sealed partial class SummaryBuildSession
{
    private void MarkParameters(SemanticExpression expression, SummaryParameterUse use)
    {
        switch (expression)
        {
            case SemanticExpression.Parameter parameter:
                MarkParameter(parameter.Index, use);
                break;
            case SemanticExpression.Binary binary:
                MarkParameters(binary.Left, use);
                MarkParameters(binary.Right, use);
                break;
            case SemanticExpression.Unary unary:
                MarkParameters(unary.Operand, use);
                break;
            case SemanticExpression.Field { Receiver: { } receiver }:
                MarkParameters(receiver, use);
                break;
            case SemanticExpression.ArrayElement array:
                MarkParameters(array.Array, use);
                MarkParameters(array.Index, use);
                if (array.Second is { } trailing)
                {
                    MarkParameters(trailing, use);
                }

                break;
            case SemanticExpression.Call call:
                if (call.Receiver is not null)
                {
                    MarkParameters(call.Receiver, use);
                }

                foreach (var argument in call.Arguments)
                {
                    MarkParameters(argument, use);
                }

                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    MarkParameters(argument, use);
                }

                break;
            case SemanticExpression.NewArray created:
                foreach (var operand in created.Operands)
                {
                    MarkParameters(operand, use);
                }

                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    MarkParameters(argument, use);
                }

                break;
        }
    }

    private void MarkParameter(int index, SummaryParameterUse use)
    {
        if (index >= 0 && _parameterUses.ContainsKey(index))
        {
            _parameterUses[index] |= use;
        }
    }

    private void AddRead(SummaryLocation location)
    {
        _reads.Add(new SummaryMemoryEffect(location));
        _ordered.Add(new OrderedMethodEffect(
            _order++,
            MethodEffectKind.Read,
            Location: location,
            MayThrow: location.Kind is SummaryLocationKind.InstanceField
                or SummaryLocationKind.ArrayElement));
    }

    private void AddWrite(SummaryLocation location, SummaryValue? value = null)
    {
        if (value?.Kind == SummaryValueKind.Unknown)
        {
            _exact = false;
        }

        _writes.Add(new SummaryMemoryEffect(location, value));
        _ordered.Add(new OrderedMethodEffect(
            _order++,
            MethodEffectKind.Write,
            Location: location,
            Value: value,
            MayThrow: location.Kind is SummaryLocationKind.InstanceField
                or SummaryLocationKind.ArrayElement));
    }

    private void AddAllocation(
        TypeKey? type,
        string displayName,
        ImmutableArray<SummaryValue> inputs = default)
    {
        if (!inputs.IsDefaultOrEmpty
            && inputs.Any(value => value.Kind == SummaryValueKind.Unknown))
        {
            _exact = false;
        }

        _allocations.Add(new SummaryAllocationEffect(type, displayName, inputs));
        _ordered.Add(new OrderedMethodEffect(
            _order++,
            MethodEffectKind.Allocate,
            Type: type,
            DisplayName: displayName,
            MayThrow: true,
            Inputs: inputs));
    }

    private void AddThrow(
        TypeKey? type,
        string displayName,
        SummaryValue? value = null)
    {
        if (value?.Kind == SummaryValueKind.Unknown)
        {
            _exact = false;
        }

        _throws.Add(new SummaryThrowEffect(type, displayName, value));
        _ordered.Add(new OrderedMethodEffect(
            _order++,
            MethodEffectKind.Throw,
            Value: value,
            Type: type,
            DisplayName: displayName,
            MayThrow: true));
    }

    private void AddUnknown(string displayName)
    {
        _exact = false;
        _ordered.Add(new OrderedMethodEffect(
            _order++,
            MethodEffectKind.Unknown,
            DisplayName: displayName,
            MayThrow: true));
    }

    private static TypeKey? TypeFrom(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference managed => managed.Type,
        TypeConstraint.ManagedByRef managed => managed.Type,
        TypeConstraint.ManagedValue managed => managed.Type,
        TypeConstraint.Enum @enum => @enum.Type,
        _ => null
    };

    private static string ExpressionKey(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Parameter parameter => $"{{p:{parameter.Index}}}",
        SemanticExpression.Local local => $"l:{local.Id}",
        SemanticExpression.Constant constant => $"c:{Literal(constant.Value)}",
        SemanticExpression.Field field => $"f:{field.Key}",
        SemanticExpression.ArrayElement array => $"a:{ExpressionKey(array.Array)}",
        _ => expression.GetType().Name
    };

    private static string Literal(object? value) => SummaryCanonical.Literal(value);
}
