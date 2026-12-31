using Khymics.Decompiler.Analysis;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 指针算术按线性形归一：一条 64 位加减的结果，来源引擎算出来就是「某一颗指针 ± 常数」，而指令是接着前一条算术往下算的
/// （<c>x9 = obj + 24; x10 = x9 - 16</c>）：直接写成 <c>ptr.add(那颗指针, 净位移)</c>，净位移是零就是那颗指针本身。
/// 照指令一条一条写会得到套着的 <c>ptr.subtract(ptr.add(obj, 24), 16)</c>：中间那颗「指进对象内部」的值带着对象的类型，
/// 后面按「对象 + 位移」解字段的就把它当成了对象起点（解到错的字段）。地址怎么算出来的不重要，重要的是它等于什么。
/// </summary>
internal sealed partial class SemanticLoweringSession
{
    private SemanticExpression? CanonicalPointer(SsaOperation operation)
    {
        if (operation.Outputs.Length != 1
            || operation.Inputs.Length != 2
            || OperationBits(operation) != _abi.PointerBits
            || OriginScope.Current is not { } facts
            || !ReferenceEquals(facts.Method, _source)
            || !facts.FormOf(operation.Outputs[0]).TrySingleRoot(out var root, out var offset)
            || root.Kind is not (OriginRootKind.Entry or OriginRootKind.Memory or OriginRootKind.Call or OriginRootKind.Phi or OriginRootKind.Select)
            // 已经是「那颗指针 ± 一个操作数」：照常写。
            || operation.Inputs.Contains(root.Value)
            || !ReadableAt(root.Value, operation))
        {
            return null;
        }

        var pointer = Value(root.Value);
        if (!IsAddressOperand(pointer.Type))
        {
            return null;
        }

        if (offset == 0)
        {
            return pointer;
        }

        var name = offset > 0 ? "+" : "-";
        var distance = new SemanticExpression.Constant(
            Math.Abs(offset),
            new TypeConstraint.Integer(64, Signedness.Signed, operation.Evidence),
            operation.Evidence);
        return new SemanticExpression.RuntimeIntrinsic(
            offset > 0 ? "ptr.add" : "ptr.subtract",
            [pointer, distance],
            PointerArithmeticType(name, pointer, distance, OutputType(operation)),
            operation.Evidence);
    }

    /// <summary>
    /// 在 <paramref name="use"/> 处按变量读 <paramref name="value"/>，读到的还是这一版：出 SSA 合并之后一个 φ web 的几版共用一个变量，
    /// 另一版的定义若落在它的定义与使用之间，变量里已经是新值（见 <see cref="AddressInputsReadableAt"/>）。只认没有合并过的，或同一块里中间没有别的版本定义的。
    /// </summary>
    private bool ReadableAt(SsaValueId value, SsaOperation use)
    {
        if (_coalesced.Count == 0)
        {
            return true;
        }

        var variable = Representative(value);
        if (WebSize(variable) <= 1)
        {
            return true;
        }

        var positions = OperationPositions();
        if (Definition(value) is not { } definition
            || !positions.TryGetValue(definition, out var start)
            || !positions.TryGetValue(use, out var end)
            || start.Block != end.Block
            || start.Index >= end.Index)
        {
            return false;
        }

        var operations = _source.Blocks[start.Block].Operations;
        for (var index = start.Index + 1; index < end.Index; index++)
        {
            foreach (var output in operations[index].Outputs)
            {
                if (output != value && Representative(output) == variable)
                {
                    return false;
                }
            }
        }

        return true;
    }
}
