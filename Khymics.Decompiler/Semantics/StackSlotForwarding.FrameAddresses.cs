using System.Runtime.CompilerServices;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

public sealed partial class StackSlotForwarding
{
    /// <summary>
    /// <c>IL2CPP_NO_LINEAR_FRAME_ALLOCATION=1</c>：帧分配局部只按定义链头几步的写法认（<see cref="IsFrameAllocationShape"/>），不问地址的线性形。
    /// </summary>
    private static readonly bool DisabledLinearFrameAllocation =
        Environment.GetEnvironmentVariable("IL2CPP_NO_LINEAR_FRAME_ALLOCATION") == "1";

    private static readonly ConditionalWeakTable<IReadOnlyDictionary<int, SemanticExpression>, LinearFrameAddresses> LinearFrameAddressTables = new();

    /// <summary>
    /// 一张定义表上哪些局部是入口 <c>sp</c> 线性派生出来的地址：顺着单赋值定义把地址化成线性形（<see cref="AddressForm"/>），化到底带着系数为 1 的入口 <c>sp</c>。
    /// 定义链多长都一样——运行时定长的块一块接一块往下开（<c>x24 = ((sp - 16) - 16) - 16; x23 = (x24 - 16) - 16</c>）时，
    /// 越靠后的块离 <c>sp</c> 越远，按「往回看几步」认就会前几块算帧、后几块不算。
    /// 每张定义表各记各的，同一张表上每条定义链只展开一次。
    /// </summary>
    private sealed class LinearFrameAddresses
    {
        private readonly IReadOnlyDictionary<int, SemanticExpression> _definitions;
        private readonly Dictionary<int, AddressForm> _forms = [];
        private readonly Dictionary<int, bool> _derived = [];

        private LinearFrameAddresses(IReadOnlyDictionary<int, SemanticExpression> definitions) => _definitions = definitions;

        public static LinearFrameAddresses Of(IReadOnlyDictionary<int, SemanticExpression> definitions) =>
            LinearFrameAddressTables.GetValue(definitions, static table => new LinearFrameAddresses(table));

        public bool IsFrameDerived(SemanticExpression.Local local)
        {
            lock (_derived)
            {
                if (!_derived.TryGetValue(local.Id, out var derived))
                {
                    _derived[local.Id] = derived =
                        AddressForm.Of(local, _definitions, _forms).Terms.TryGetValue(AddressForm.FrameAtom, out var scale)
                        && scale == 1;
                }

                return derived;
            }
        }
    }
}
