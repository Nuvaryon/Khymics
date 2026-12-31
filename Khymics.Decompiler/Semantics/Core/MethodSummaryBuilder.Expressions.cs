using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

internal sealed partial class SummaryBuildSession
{
    private void VisitExpression(SemanticExpression expression)
    {
        Observe(expression.Evidence);
        switch (expression)
        {
            case SemanticExpression.Constant:
            case SemanticExpression.Local:
                break;
            case SemanticExpression.Parameter parameter:
                MarkParameter(parameter.Index, SummaryParameterUse.Read);
                break;
            case SemanticExpression.Binary binary:
                VisitExpression(binary.Left);
                VisitExpression(binary.Right);
                if (IsPotentiallyThrowingBinary(binary.Operator))
                {
                    AddUnknown($"binary:{binary.Operator}");
                }

                break;
            case SemanticExpression.Unary unary:
                VisitExpression(unary.Operand);
                break;
            case SemanticExpression.Field field:
                if (field.Receiver is not null)
                {
                    VisitExpression(field.Receiver);
                }

                AddRead(LocationFor(field));
                break;
            case SemanticExpression.ArrayElement array:
                VisitExpression(array.Array);
                VisitExpression(array.Index);
                if (array.Second is { } trailing)
                {
                    VisitExpression(trailing);
                }

                if (!array.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in array.ExtraIndices)
                    {
                        VisitExpression(extra);
                    }
                }

                AddRead(LocationFor(array));
                break;
            case SemanticExpression.Dereference deref:
                VisitExpression(deref.Pointer);
                AddUnknown("deref");
                break;
            case SemanticExpression.AddressOf addr:
                VisitExpression(addr.Target);
                MarkParameters(addr.Target, SummaryParameterUse.Escapes);
                break;
            case SemanticExpression.Await awaiting:
                VisitExpression(awaiting.Expression);
                AddUnknown("await");
                break;
            case SemanticExpression.Lambda lambda:
                foreach (var stmt in lambda.Body.IsDefaultOrEmpty ? [] : lambda.Body)
                {
                    foreach (var expr in SemanticExpressionWalk.Roots(stmt))
                    {
                        MarkParameters(expr, SummaryParameterUse.Escapes);
                    }
                }

                if (lambda.Graph is { } graph)
                {
                    foreach (var b in graph.Blocks)
                    {
                        foreach (var stmt in b.Statements)
                        {
                            foreach (var expr in SemanticExpressionWalk.Roots(stmt))
                            {
                                MarkParameters(expr, SummaryParameterUse.Escapes);
                            }
                        }
                    }
                }

                AddAllocation(
                    lambda.DelegateType ?? new TypeKey(string.Empty, "System", "Delegate"),
                    (lambda.DelegateType ?? new TypeKey(string.Empty, "System", "Delegate")).FullName,
                    []);
                break;
            case SemanticExpression.Call call:
                VisitCall(call);
                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    VisitExpression(argument);
                    MarkParameters(argument, SummaryParameterUse.Escapes);
                }

                AddAllocation(
                    created.ObjectType,
                    created.ObjectType.FullName,
                    created.Arguments.Select(DescribeValue).ToImmutableArray());
                break;
            case SemanticExpression.NewArray created:
                foreach (var operand in created.Operands)
                {
                    VisitExpression(operand);
                }

                // 存进初始化器的值跟存进数组元素一样逃出去了。
                foreach (var element in created.Elements.IsDefaultOrEmpty ? [] : created.Elements)
                {
                    MarkParameters(element, SummaryParameterUse.Escapes);
                }

                AddAllocation(
                    created.ElementType,
                    $"{created.ElementType.FullName}[{new string(',', created.Rank - 1)}]",
                    [.. created.Lengths.Select(DescribeValue)]);
                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    VisitExpression(argument);
                }

                VisitRuntimeIntrinsic(intrinsic);
                break;
            case SemanticExpression.Unknown unknown:
                AddUnknown($"unknown:{unknown.Reason}");
                break;
            default:
                AddUnknown($"expression:{expression.GetType().Name}");
                break;
        }
    }

    private void VisitCall(SemanticExpression.Call call)
    {
        if (call.Receiver is not null)
        {
            VisitExpression(call.Receiver);
            MarkParameters(call.Receiver, SummaryParameterUse.PassedToCall);
        }

        foreach (var argument in call.Arguments)
        {
            VisitExpression(argument);
            MarkParameters(
                argument,
                SummaryParameterUse.PassedToCall | SummaryParameterUse.Escapes);
        }

        var receiver = call.Receiver is null ? null : DescribeValue(call.Receiver);
        var arguments = call.Arguments
            .Select(DescribeValue)
            .ToImmutableArray();
        if (receiver?.Kind == SummaryValueKind.Unknown
            || arguments.Any(value => value.Kind == SummaryValueKind.Unknown))
        {
            _exact = false;
        }

        var effect = new SummaryCallEffect(
            call.Method,
            call.DisplayName,
            call.Dispatch,
            true,
            receiver,
            arguments);
        _calls.Add(effect);
        _ordered.Add(new OrderedMethodEffect(
            _order++,
            MethodEffectKind.Call,
            CallTarget: call.Method,
            DisplayName: call.DisplayName,
            Dispatch: call.Dispatch,
            MayThrow: true,
            Receiver: receiver,
            Inputs: arguments));
        if (call.Method is null)
        {
            _exact = false;
        }
    }

    private void VisitRuntimeIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        _exact = false;
        if (!RuntimeOperationNames.TryParseIntrinsic(intrinsic.Name, out var operation))
        {
            AddUnknown($"intrinsic:{intrinsic.Name}");
            return;
        }

        switch (operation)
        {
            case RuntimeOperation.ObjectNew:
            case RuntimeOperation.ArrayNew:
            case RuntimeOperation.Box:
                AddAllocation(
                    TypeFrom(intrinsic.Type),
                    intrinsic.Name,
                    intrinsic.Arguments.Select(DescribeValue).ToImmutableArray());
                break;
            case RuntimeOperation.Throw:
                AddThrow(
                    TypeFrom(intrinsic.Type),
                    intrinsic.Name,
                    intrinsic.Arguments.Length > 0
                        ? DescribeValue(intrinsic.Arguments[0])
                        : null);
                break;
            case RuntimeOperation.WriteBarrier:
                AddWrite(new SummaryLocation(
                    SummaryLocationKind.UnknownHeap,
                    Identity: intrinsic.Name));
                break;
            case RuntimeOperation.Virtual:
            case RuntimeOperation.Interface:
            case RuntimeOperation.Delegate:
                var dispatch = operation switch
                {
                    RuntimeOperation.Virtual => CallDispatch.Virtual,
                    RuntimeOperation.Interface => CallDispatch.Interface,
                    _ => CallDispatch.Delegate
                };
                _calls.Add(new SummaryCallEffect(null, intrinsic.Name, dispatch, true));
                _ordered.Add(new OrderedMethodEffect(
                    _order++,
                    MethodEffectKind.Call,
                    DisplayName: intrinsic.Name,
                    Dispatch: dispatch,
                    MayThrow: true));
                break;
            case RuntimeOperation.ClassInit:
            case RuntimeOperation.TypeInit:
            case RuntimeOperation.MetadataInit:
                AddWrite(new SummaryLocation(
                    SummaryLocationKind.UnknownHeap,
                    Identity: intrinsic.Name));
                break;
            case RuntimeOperation.Rgctx:
            case RuntimeOperation.FieldData:
                AddRead(new SummaryLocation(
                    SummaryLocationKind.UnknownHeap,
                    Identity: intrinsic.Name));
                break;
            default:
                AddUnknown($"runtime:{operation.CanonicalName()}");
                break;
        }
    }

    private SummaryValue DescribeValue(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Parameter parameter => new SummaryValue(
            SummaryValueKind.Parameter,
            parameter.Index),
        SemanticExpression.Local local when _localOrigins.TryGetValue(local.Id, out var origin) =>
            origin,
        SemanticExpression.Constant constant => new SummaryValue(
            SummaryValueKind.Constant,
            Literal: Literal(constant.Value)),
        SemanticExpression.Field field => new SummaryValue(
            SummaryValueKind.Location,
            Location: LocationFor(field)),
        SemanticExpression.ArrayElement array => new SummaryValue(
            SummaryValueKind.Location,
            Location: LocationFor(array)),
        SemanticExpression.Binary binary => DescribeComputed(binary),
        SemanticExpression.Unary unary => DescribeComputed(unary),
        SemanticExpression.NewObject created => new SummaryValue(
            SummaryValueKind.Allocated,
            Type: created.ObjectType),
        SemanticExpression.NewArray created => new SummaryValue(
            SummaryValueKind.Allocated,
            Type: created.ElementType,
            Literal: "array"),
        SemanticExpression.Call call => new SummaryValue(
            SummaryValueKind.CallResult,
            Type: TypeFrom(call.Type),
            Literal: call.Method?.ToString() ?? call.DisplayName),
        _ => new SummaryValue(SummaryValueKind.Unknown)
    };

    private SummaryLocation LocationFor(SemanticExpression.Field field)
    {
        if (field.IsStatic)
        {
            return new SummaryLocation(SummaryLocationKind.StaticField, Field: field.Key);
        }

        return new SummaryLocation(
            SummaryLocationKind.InstanceField,
            RootParameter(field.Receiver),
            field.Key,
            field.Receiver is null ? null : ExpressionKey(field.Receiver));
    }

    private SummaryLocation LocationFor(SemanticExpression.ArrayElement array) =>
        new(
            SummaryLocationKind.ArrayElement,
            RootParameter(array.Array),
            Identity: $"{ExpressionKey(array.Array)}[{ExpressionKey(array.Index)}{(array.Second is { } trailing ? "," + ExpressionKey(trailing) : string.Empty)}]");

    private int? RootParameter(SemanticExpression? expression) => expression switch
    {
        SemanticExpression.Parameter parameter => parameter.Index,
        SemanticExpression.Local local
            when _localOrigins.TryGetValue(local.Id, out var value)
            && value.Kind == SummaryValueKind.Parameter => value.ParameterIndex,
        _ => null
    };

    private static bool IsPotentiallyThrowingBinary(string operation) =>
        operation is "/" or "/u" or "divide" or "remainder";

}
