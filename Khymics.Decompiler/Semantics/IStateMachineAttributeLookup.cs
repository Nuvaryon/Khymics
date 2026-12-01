using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public enum StateMachineAttributeKind : byte
{
    Async = 1,
    Iterator = 2,
    AsyncIterator = 3
}

/// <summary>
/// 元数据驱动的状态机宿主↔状态机类型绑定契约（读取 <c>[AsyncStateMachine]</c>、
/// <c>[IteratorStateMachine]</c> 与 <c>[AsyncIteratorStateMachine]</c> 特性中的 <c>typeof(StateMachine)</c>），
/// 彻底消除启动方法启发式猜错闭包或被 Unity 6 <c>FakeBoxBuffer</c> / UniTask 内联阻断的问题。
/// </summary>
public interface IStateMachineAttributeLookup
{
    bool TryGetStateMachine(
        MethodKey hostMethod,
        out StateMachineAttributeKind kind,
        out TypeKey stateMachineType);
}
