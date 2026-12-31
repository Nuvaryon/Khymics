using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 按公开 API 契约没有副作用、结果只取决于实参值的库函数（BCL 与 UnityEngine 的数学类型，2020–6000 的契约一致）：
/// <list type="bullet">
/// <item><c>System.Math</c> / <c>System.MathF</c> / <c>UnityEngine.Mathf</c> 的静态方法；</item>
/// <item>Unity 数学值类型（<c>Vector2</c> / <c>Vector3</c> / <c>Vector4</c> / <c>Quaternion</c> / <c>Color</c>）的运算符、
/// 静态方法与静态取值（<c>Vector3.up</c>、<c>Quaternion.FromToRotation</c>、<c>a * b</c>）。</item>
/// </list>
/// 带 ref / out 形参的（<c>Mathf.SmoothDamp</c>、<c>Vector3.OrthoNormalize</c>、<c>Math.DivRem</c>）会写调用方的变量，不算；
/// in 形参是只读引用，被调方改不了实参，与按值传一样（Unity 6 把这批类型的静态方法多半改成了 in：<c>Vector3.Dot(in a, in b)</c>、
/// <c>Vector2.Normalize(in v)</c>、<c>Quaternion.Internal_FromToRotation(in from, in to)</c>）；
/// 实例方法不算（值类型的实例方法按引用拿 this，可能改接收者）。
/// 这些调用的本体多半在引擎侧（icall），二进制里看不到，只能按契约认；名单只认声明类型，不认游戏代码。
/// 求值它既不写、也不读任何可变状态：代入可以越过它，它也可以越过别的读写（只要实参不变）。
/// </summary>
public static class KnownPureCalls
{
    public static bool IsPure(SemanticExpression.Call call) =>
        call.Receiver is null
        && call.Method is { DeclaringType: var owner } method
        && (IsPureOwner(owner.Namespace, owner.Name)
            || IsPureFloatPredicate(owner.Namespace, owner.Name, method.Name)
            || IsKnownPureOperator(owner.Namespace, owner.Name, method.Name)
            || IsRuntimeHelpersCompileTimeQuery(owner.Namespace, owner.Name, method.Name, call.Arguments.Length))
        && !PassesByReference(call);

    private static bool IsRuntimeHelpersCompileTimeQuery(string? ns, string? typeName, string? methodName, int argCount) =>
        argCount == 0
        && ns == "System.Runtime.CompilerServices"
        && typeName == "RuntimeHelpers"
        && methodName == "IsReferenceOrContainsReferences";

    /// <summary>已知无副作用的 BCL / Unity 运算符（<c>UnityEngine.Object.op_Implicit/op_Equality</c>、<c>string.op_Equality</c> 等）。</summary>
    private static bool IsKnownPureOperator(string? ns, string? typeName, string methodName) =>
        methodName.StartsWith("op_", StringComparison.Ordinal)
        && (ns == "UnityEngine" && typeName == "Object" && methodName is "op_Implicit" or "op_Equality" or "op_Inequality"
            || ns == "System" && typeName is "String" or "Type" or "Guid" or "DateTime" or "DateTimeOffset" or "TimeSpan" or "Decimal" or "IntPtr" or "UIntPtr"
                && methodName is "op_Equality" or "op_Inequality" or "op_LessThan" or "op_LessThanOrEqual" or "op_GreaterThan" or "op_GreaterThanOrEqual" or "op_Implicit" or "op_Explicit");

    /// <summary>
    /// 同一批值类型自己的取值器（<c>v.magnitude</c>、<c>v.sqrMagnitude</c>、<c>v.normalized</c>）及 <c>Nullable&lt;T&gt;.HasValue</c> / 无参 <c>GetValueOrDefault()</c>：
    /// 只从接收者这颗值算，没有副作用、不抛。
    /// </summary>
    public static bool IsPureValueGetter(SemanticExpression.Call call) =>
        call is { Receiver: { Type: TypeConstraint.ManagedValue { Type: var owner } }, Arguments.IsDefaultOrEmpty: true, Method.Name: var name }
        && (name.StartsWith("get_", StringComparison.Ordinal)
                && owner.Namespace == "UnityEngine"
                && owner.Name is "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Color" or "Color32"
                    or "Vector2Int" or "Vector3Int" or "Rect" or "RectInt" or "Bounds" or "BoundsInt"
            || owner.Namespace == "System"
                && owner.Name == "Nullable`1"
                && name is "get_HasValue" or "GetValueOrDefault");

    /// <summary>含带默认值实参的 <c>Nullable&lt;T&gt;.GetValueOrDefault(defaultValue)</c> 在内的纯值类型只读查询（无副作用、永不抛）。</summary>
    public static bool IsPureValueQuery(SemanticExpression.Call call) =>
        IsPureValueGetter(call)
        || call is { Receiver: { Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Nullable`1" } } }, Arguments.Length: 1, Method.Name: "GetValueOrDefault" };

    /// <summary>
    /// 只读的引擎调用：原生引擎模块（<c>UnityEngine.dll</c>、<c>UnityEngine.*Module.dll</c>）里类型的属性取值（<c>Time.deltaTime</c>、
    /// <c>transform.position</c>、<c>rb.velocity</c>、<c>Camera.main</c>）、<c>Transform</c> 的坐标变换、<c>GetComponent</c>——求值不写任何托管对象、
    /// 不回调用户代码（读的是引擎一侧的状态；对象为空 / 已销毁时会抛）。托管实现的包（<c>UnityEngine.UI</c> 一类：取值器会写缓存字段）
    /// 与会实例化的取值器（<c>Renderer.material(s)</c>、<c>MeshFilter.mesh</c>、<c>Collider.material</c>）不算；<c>Random</c> 的取值器（<c>Random.value</c>、
    /// <c>insideUnitSphere</c> …）每取一次就推进一次随机数发生器、<c>Time.realtimeSinceStartup</c> 是实时时钟，两次之间换了先后取到的值就变了，也不算。
    /// 托管字段的读可以越过它（它改不了托管字段），它自己读的引擎状态只有别的调用（setter、方法）改得了。
    /// </summary>
    public static bool IsReadOnly(SemanticExpression.Call call) =>
        call.Method is { DeclaringType: var owner, Name: var name }
        && (IsListAccessor(call, owner, name)
            || (owner.Assembly == "UnityEngine.dll"
                || owner.Assembly.StartsWith("UnityEngine.", StringComparison.Ordinal)
                    && owner.Assembly.EndsWith("Module.dll", StringComparison.Ordinal)
                    && owner.Assembly is not ("UnityEngine.UIElementsModule.dll" or "UnityEngine.IMGUIModule.dll"))
            && owner.Namespace.StartsWith("UnityEngine", StringComparison.Ordinal)
        && (name.StartsWith("get_", StringComparison.Ordinal)
                && name is not ("get_material" or "get_materials" or "get_materialTemplate" or "get_mesh"
                    or "get_mainAsset" or "get_realtimeSinceStartup" or "get_realtimeSinceStartupAsDouble"
                    or "get_unscaledTime" or "get_unscaledTimeAsDouble" or "get_frameCount" or "get_renderedFrameCount"
                    or "get_asset" or "get_allAssets" or "get_data" or "get_text")
                && owner.Name is not ("Random" or "Input" or "AssetBundleRequest" or "ResourceRequest"
                    or "UnityWebRequest" or "DownloadHandler" or "WWW" or "AsyncOperation")
            || owner.Name == "Transform" && name is "TransformPoint" or "InverseTransformPoint" or "TransformDirection" or "InverseTransformDirection"
                or "TransformVector" or "InverseTransformVector"
            || name == "GetComponent" && (call.Arguments.IsDefault || call.Arguments.Length <= 1)));

    /// <summary>
    /// BCL 的 <c>List&lt;T&gt;</c> 的下标取值与 <c>Count</c>（非虚，类型不可替换实现）：只读列表自己的私有存储（越界时抛），不写任何托管对象、
    /// 不回调用户代码（不比较元素）；它读到的东西只有列表的方法（Add / 下标赋值 / Clear …）改得了。g3 MenuArtifacts.RefreshArtifacts 的
    /// <c>sortEquipOrders[i] = (artifacts[i].iconTypeID == 0) ? … : …</c> 里，回边上重读的 <c>this.sortEquipOrders</c> 曾被 <c>artifacts[i]</c> 挡住、收不回去。
    /// </summary>
    private static bool IsListAccessor(SemanticExpression.Call call, Model.TypeKey owner, string name) =>
        IsListType(owner)
        && call.Dispatch != CallDispatch.Interface
        && (name == "get_Item" && call.Arguments.Length == 1 || name == "get_Count" && call.Arguments.IsDefaultOrEmpty);

    /// <summary>
    /// 只读调用读的是托管内存（<see cref="IsListAccessor"/>：列表的 <c>_size</c> / <c>_items</c>）：引擎取值读的是原生一侧的状态，托管字段写改不到；
    /// 列表的私有存储却会被内联进来的 Add / 下标赋值直接写（折不回调用时就是对 <c>_size</c>、<c>_items[k]</c> 的写），别名判断要当它读了认不出的内存。
    /// </summary>
    public static bool ReadsManagedMemory(SemanticExpression.Call call) =>
        call.Method is { DeclaringType: var owner, Name: var name } && IsListAccessor(call, owner, name);

    private static bool IsListType(Model.TypeKey owner) =>
        owner is { Namespace: "System.Collections.Generic", Name: "List`1" }
        && Model.TypeKey.IsCoreLibAssembly(owner.Assembly);

    /// <summary>
    /// 求值不会抛的纯调用：UnityEngine 的数学类型（<c>Mathf</c> / 向量 / 四元数 / <c>Color</c>）的静态方法都在浮点上算、不抛——
    /// 只有整数版的 <c>Mathf.Abs(int)</c> 转给 <c>Math.Abs</c>，对 <c>int.MinValue</c> 抛 OverflowException；实参是数组（<c>Mathf.Max(params float[])</c>）的也不认。
    /// <c>System.Math</c> / <c>MathF</c> 认实参全是浮点的那些，除去 <c>Sign</c>（NaN 抛 ArithmeticException）与 <c>Clamp</c>（min &gt; max 抛 ArgumentException）；
    /// <c>Max</c> / <c>Min</c> 的各个重载都只比较、不抛（整数的 <c>Abs</c> 对 MinValue 溢出、<c>DivRem</c> 除零，不认）。
    /// 有条件地算（代进 <c>?:</c> 的一臂、挪进分支）、每圈重算都看不出差别。
    /// </summary>
    public static bool CannotThrow(SemanticExpression.Call call) =>
        IsPure(call)
        && call.Method is { } method
        && (IsPureFloatPredicate(method.DeclaringType.Namespace, method.DeclaringType.Name, method.Name)
            || IsRuntimeHelpersCompileTimeQuery(method.DeclaringType.Namespace, method.DeclaringType.Name, method.Name, call.Arguments.Length)
            || (IsKnownPureOperator(method.DeclaringType.Namespace, method.DeclaringType.Name, method.Name)
                && method.Name != "op_Explicit")
            || (method.DeclaringType.Namespace == "UnityEngine"
                ? call.Arguments.All(argument => argument.Type is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.ManagedValue)
                    && !(method.Name == "Abs" && call.Arguments.Any(argument => argument.Type is TypeConstraint.Integer))
                : method.Name is not ("Sign" or "Clamp" or "DivRem" or "Abs" or "BigMul")
                    && (call.Arguments.All(argument => argument.Type is TypeConstraint.Float)
                        || (call.Arguments.Any(argument => argument.Type is TypeConstraint.Float)
                            && call.Arguments.All(argument => argument.Type is TypeConstraint.Float or TypeConstraint.Integer))
                        || method.Name is "Max" or "Min")));

    /// <summary>IEEE 754 浮点分类谓词（<c>float.IsNaN</c> / <c>double.IsInfinity</c> 等）：只读实参位型，纯且永不抛。</summary>
    private static bool IsPureFloatPredicate(string? ns, string? typeName, string? methodName) =>
        ns == "System"
        && typeName is "Single" or "Double"
        && methodName is "IsNaN" or "IsInfinity" or "IsFinite" or "IsPositiveInfinity" or "IsNegativeInfinity"
            or "IsNormal" or "IsSubnormal" or "IsNegative";

    /// <summary>
    /// 按契约不变的静态字段：上面这批类型（<c>Mathf</c> / 向量 / 四元数 / <c>Color</c>、<c>Math</c> / <c>MathF</c>）的静态字段只有 static readonly 的常量
    /// （<c>Vector3.zeroVector</c> / <c>upVector</c>、<c>Quaternion.identityQuaternion</c>、<c>Mathf.Epsilon</c>，访问名收成 <c>Vector3.zero</c> / <c>Vector3.up</c>）
    /// 与 const（UnityCsReference 2020–6000、BCL 一致）：类型初始化之后没有谁写得到，读到的值与在哪儿读无关。
    /// </summary>
    public static bool IsConstantField(SemanticExpression.Field field) =>
        field.IsStatic && IsPureOwner(field.Key.DeclaringType.Namespace, field.Key.DeclaringType.Name);

    /// <summary>
    /// 同一批值类型的构造（<c>new Vector3(x, y, z)</c>、<c>new Color(r, g, b, a)</c>，含对象初始化器形式）：值类型就地构造、不分配，
    /// 构造器只给这颗新值的字段赋值（UnityCsReference 2020–6000 一致），结果只取决于实参值。这几个类型不是集合、构造器没有按引用的形参。
    /// </summary>
    public static bool IsPureConstructor(SemanticExpression.NewObject created) =>
        created.ObjectType.Namespace == "UnityEngine"
            && created.ObjectType.Name is "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Color"
        || created.ObjectType.Namespace == "System"
            && created.ObjectType.Name is "ValueTuple`1" or "ValueTuple`2" or "ValueTuple`3" or "ValueTuple`4"
                or "ValueTuple`5" or "ValueTuple`6" or "ValueTuple`7" or "ValueTuple`8"
        || created.ObjectType.Namespace == "System.Collections.Generic"
            && created.ObjectType.Name == "KeyValuePair`2"
        || created.Type is TypeConstraint.ManagedValue
            && !created.Members.IsDefaultOrEmpty
            && created.CollectionItems.IsDefaultOrEmpty;

    public static bool IsPure(SemanticExpression.NewObject created) =>
        IsPureConstructor(created) && ArgumentsArePure(created);

    private static bool ArgumentsArePure(SemanticExpression.NewObject created)
    {
        foreach (var node in SemanticExpressionWalk.All(created))
        {
            if (ReferenceEquals(node, created))
            {
                continue;
            }

            switch (node)
            {
                case SemanticExpression.Await or SemanticExpression.NewArray or SemanticExpression.Lambda:
                    return false;
                case SemanticExpression.Call innerCall when !IsPure(innerCall) && !IsPureValueQuery(innerCall):
                    return false;
                case SemanticExpression.NewObject innerNew when !IsPure(innerNew):
                    return false;
                case SemanticExpression.RuntimeIntrinsic intrinsic when intrinsic.Name.StartsWith("call", StringComparison.Ordinal) || intrinsic.Name.StartsWith("store", StringComparison.Ordinal):
                    return false;
            }
        }

        return true;
    }

    private static bool IsPureOwner(string? ns, string? name) =>
        ns == "System" && name is "Math" or "MathF"
        || ns == "UnityEngine" && name is "Mathf" or "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Color";

    /// <summary>
    /// 知道签名时任一形参是 ref / out 就不认（in 不算：只读引用）。不知道签名时（按名字解析的调用、折叠合成的 <c>MathF.Sin(x)</c> / <c>Mathf.Pow(2f, x)</c>）按这批类型的
    /// 公开 API 认：静态方法里带 ref / out 形参的只有 <c>Math.DivRem</c> / <c>Math.BigMul</c>、<c>SmoothDamp</c> / <c>SmoothDampAngle</c>、
    /// <c>Vector3.OrthoNormalize</c>、<c>Color.RGBToHSV</c>（BCL 与 UnityCsReference 2020–6000 一致），同名的一律当按引用。
    /// 以前签名不明的一律不认，折叠合成的数学调用因此全被当成有副作用，挡住了越过它们的代入。
    /// </summary>
    private static bool PassesByReference(SemanticExpression.Call call) =>
        call.ParameterTypes.IsDefaultOrEmpty
            ? !call.Arguments.IsDefaultOrEmpty
                && call.Method?.Name is "DivRem" or "BigMul" or "SmoothDamp" or "SmoothDampAngle" or "OrthoNormalize" or "RGBToHSV"
            : call.ParameterTypes.Any(type => type is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In });
}
