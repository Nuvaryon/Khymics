using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using System.Collections.Immutable;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class UnifiedTypeConstraintSolver
{
    public static (SemanticMethod Method, int Typed) SolveLateReceiverTypes(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        long? objectHeaderSize = null,
        long? staticFields = null,
        IStaticFieldLookup? staticLookup = null)
    {
        var effectiveStatic = staticLookup ?? lookup as IStaticFieldLookup;
        var effectiveHeader = objectHeaderSize ?? effectiveStatic?.ObjectHeaderSize ?? 0;
        var effectiveStaticDisp = staticFields ?? effectiveStatic?.StaticFieldsDisplacement;
        return ReachingReceiverTypeSolver.Apply(method, lookup, effectiveHeader, effectiveStaticDisp, effectiveStatic);
    }





    /// <summary>
    /// 晚一拍的**宿主类型恢复**：`load.unknown/load.compound/store.*` 这些残留的接收者
    /// 在降层时"没有托管类型"（实测全是 `owner=?Integer`），但语义 IR 完整之后，
    /// 顺着**到达定义**往回走往往能走到一个有类型的来源（形参 / 调用结果 / 已解析的字段 / 数组元素），
    /// 沿途把常量位移累加起来，就能用字段表把这条访存取成真正的成员访问。
    ///
    /// 与 lane 折叠同一个道理（§25）：**判据不变，只是放到信息最全的时刻再跑一次**。
    /// 判据只有"接收者的类型 + 位移 + 字段表"，与脚本、类型名、Unity 版本无关。
    /// </summary>
    private static class ReachingReceiverTypeSolver
    {
        /// <summary>读绝对/相对地址、且第一个实参是基址的族。</summary>
        private static readonly ImmutableHashSet<string> LoadNames =
            ["load.unknown", "load.compound", "load.compound_part"];

        /// <summary>第一个实参是**值**、第二个才是基址的族。</summary>
        private static readonly ImmutableHashSet<string> StoreNames =
            ["store.unknown", "store.compound", "store.compound_part"];

        /// <summary>诊断计数（`IL2CPP_TRACE_RESIDUE=1` 时打印）：候选 / 走到有类型来源 / 字段表未命中。</summary>

        private static (SemanticMethod Method, int Typed) ApplyOnce(
            SemanticMethod method,
            IInstanceFieldLookup? lookup,
            long objectHeaderSize,
            long? staticFields,
            IStaticFieldLookup? staticLookup,
            int pointerSize)
        {
            ArgumentNullException.ThrowIfNull(method);
            if (lookup is null)
            {
                return (method, 0);
            }

            var definitions = SemanticDefinitions.CollectSeeingThroughCopies(method);
            var containerElements = lookup as IContainerElementSink;
            var elementTypes = CollectContainerElementTypes(method, containerElements);
            var carried = CarryAddressTypes(method, lookup);
            var memoryBases = MemoryBaseLocals(method);
            var typed = 0;

            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
                var changed = false;
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var context = new ReceiverContext(
                        method,
                        block,
                        index,
                        definitions,
                        lookup,
                        objectHeaderSize,
                        elementTypes,
                        containerElements,
                        staticFields,
                        staticLookup,
                        carried,
                        memoryBases,
                        pointerSize);
                    var next = RewriteStatement(statement, context, ref typed);
                    statements.Add(next);
                    changed |= !Equals(next, statement);
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        statements.ToImmutable(),
                        block.ExceptionSuccessors);
                }
            }

            return rewritten.Count == 0
                ? (method, 0)
                : (
                    SemanticReachability.KeepReachable(method, rewritten),
                    typed);
        }

        public static (SemanticMethod Method, int Typed) Apply(
            SemanticMethod method,
            IInstanceFieldLookup? lookup,
            long objectHeaderSize,
            long? staticFields = null,
            IStaticFieldLookup? staticLookup = null,
            IAbiLayoutClassifier? abi = null)
        {
            ArgumentNullException.ThrowIfNull(method);
            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
            var resolvedHeader = objectHeaderSize > 0
                ? objectHeaderSize
                : SemanticLayoutHelper.ResolveObjectHeaderSize(method, lookup, abi, pointerSize);
            var current = method;
            var total = 0;
            // 命名一次就把字段类型交回被加载的值，下一跳才能查自己的字段表。
            // 类型只增不减，轮数有上限。
            for (var round = 0; round < 8; round++)
            {
                var once = ApplyOnce(current, lookup, resolvedHeader, staticFields, staticLookup, pointerSize);
                total += once.Typed;
                if (ReferenceEquals(once.Method, current))
                {
                    break;
                }

                current = once.Method;
            }

            return (current, total);
        }

        private readonly record struct ReceiverContext(
            SemanticMethod Method,
            SemanticBlock Block,
            int StatementIndex,
            IReadOnlyDictionary<int, SemanticExpression> Definitions,
            IInstanceFieldLookup Lookup,
            long ObjectHeaderSize,
            IReadOnlyDictionary<int, TypeConstraint> ElementTypes,
            IContainerElementSink? ContainerElements,
            long? StaticFields,
            IStaticFieldLookup? StaticLookup,
            IReadOnlyDictionary<int, TypeConstraint> Carried,
            IReadOnlySet<int> MemoryBases,
            int PointerSize);

        /// <summary>
        /// 同方法内、对同一个容器变量的所有写入（`Add` / `set_Item` / `Enqueue` / `Push`）
        /// 的实参类型；只有一个类型时给出它，出现分歧或没有写入就不给（不许猜）。
        ///
        /// 解决的是"元素声明是 `object`"那类容器（装箱元素）：读的时候元数据给不出具体类型，
        /// 但**写的地方就在同一个方法里**，实参类型是事实。
        /// </summary>
        private static Dictionary<int, TypeConstraint> CollectContainerElementTypes(
            SemanticMethod method,
            IContainerElementSink? sink)
        {
            var written = new Dictionary<int, TypeConstraint?>();
            foreach (var block in method.Blocks)
            {
                foreach (var statement in block.Statements)
                {
                    // ① **数组元素赋值**：codegen 常把 `List<T>.Add` 内联成 `_items[_size] = x`，
                    // 语义 IR 里看到的就是一次元素写——写入值的类型就是元素类型的事实。
                    if (statement is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.ArrayElement { Array: var arrayTarget },
                            Value: var storedValue
                        }
                        && storedValue.Type is TypeConstraint.ManagedReference { Type: not null } storedElement)
                    {
                        if (arrayTarget is SemanticExpression.Field arrayField
                            && sink is not null)
                        {
                            sink.ObserveContainerElement(arrayField.Key, storedElement);

                        }

                        if (arrayTarget is SemanticExpression.Local arrayLocal)
                        {
                            RecordElement(written, arrayLocal.Id, storedElement);
                        }

                        continue;
                    }

                    // 同一颗数组里写进过别的东西（`new object[] { move, rate, …, url }` 里装箱的 bool / int）：
                    // 元素不全是那一种引用，`url` 那一次写说明不了别的格是 string。null 放得进任何引用元素，不算。
                    if (statement is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.ArrayElement { Array: SemanticExpression.Local mixedLocal },
                            Value: var otherValue
                        }
                        && !IsNullConstant(otherValue))
                    {
                        written[mixedLocal.Id] = null;
                        continue;
                    }

                    if (statement is not SemanticStatement.Expression
                        {
                            Value: SemanticExpression.Call call
                        }
                        || call.Receiver is not SemanticExpression.Local receiver
                        || call.DisplayName is not ("Add" or "set_Item" or "Enqueue" or "Push")
                        || call.Arguments.Length == 0)
                    {
                        continue;
                    }

                    // `set_Item(key, value)` 取最后一个实参；`Add(value)` 取唯一实参。
                    // 写进去的不是有类型的引用（装箱的值、整数）：这个容器里不只一种元素，别的那几次写说明不了它（null 放得进任何引用元素）。
                    if (call.Arguments[^1].Type is not TypeConstraint.ManagedReference
                        {
                            Type: not null
                        } stored)
                    {
                        if (!IsNullConstant(call.Arguments[^1]))
                        {
                            written[receiver.Id] = null;
                        }

                        continue;
                    }

                    RecordElement(written, receiver.Id, stored);
                }
            }

            // 只有本方法自己分配、又没交给别的调用的容器，里面装的才全是这里写进去的：形参 / 字段 / 调用结果里的容器在别处已经装过东西
            // （iTween.ColorFrom 的 args 是调用方给的 Hashtable：这里只写过字符串 "method"，读出来的 "color"、"r" 却是装箱的 Color / float，
            // 按这里的写定成 string 之后成了 `(float)(string)args["r"]`，编不过，也说错了值）。
            var created = CreatedLocalContainers(method);
            var agreed = new Dictionary<int, TypeConstraint>();
            foreach (var (id, type) in written)
            {
                if (type is not null && created.Contains(id))
                {
                    agreed[id] = type;
                }
            }

            return agreed;
        }

        /// <summary>
        /// 只赋值一次、定义是本方法里的分配（<c>new T(…)</c> / <c>new T[n]</c>），而且除了读写元素的那几个成员之外没被交给任何调用（接收者也算）的局部容器。
        /// </summary>
        private static HashSet<int> CreatedLocalContainers(SemanticMethod method)
        {
            var definitions = SemanticDefinitions.Collect(method);
            var created = definitions
                .Where(pair => pair.Value is SemanticExpression.NewObject or SemanticExpression.NewArray)
                .Select(pair => pair.Key)
                .ToHashSet();
            foreach (var call in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Call>())
            {
                foreach (var argument in call.Arguments)
                {
                    if (argument is SemanticExpression.Local escaped)
                    {
                        created.Remove(escaped.Id);
                    }
                }

                if (call.Receiver is SemanticExpression.Local { Id: var receiverId }
                    && call.DisplayName is not ("Add" or "set_Item" or "get_Item" or "Enqueue" or "Push" or "Dequeue" or "Pop" or "Peek" or "Contains"
                        or "ContainsKey" or "Remove" or "get_Count" or "Clear" or "TryGetValue" or "IndexOf" or "Insert" or "RemoveAt" or "ToArray"))
                {
                    created.Remove(receiverId);
                }
            }

            return created;
        }

        /// <summary>空引用：常量 null，或引用类型上的常量 0（il2cpp 的 null 就是零指针）。</summary>
        private static bool IsNullConstant(SemanticExpression expression) =>
            expression is SemanticExpression.Constant { Value: null }
            || expression is SemanticExpression.Constant { Type: TypeConstraint.ManagedReference } zero
                && SemanticConstants.TryInt64(zero, out var bits)
                && bits == 0;

        /// <summary>一致就记，出现第二种类型就作废。</summary>
        private static void RecordElement(
            Dictionary<int, TypeConstraint?> written,
            int id,
            TypeConstraint stored)
        {
            if (written.TryGetValue(id, out var existing))
            {
                if (existing is null || !TypeConstraintShape.Same(existing, stored))
                {
                    written[id] = null;
                }

                return;
            }

            written[id] = stored;
        }

        private static SemanticStatement RewriteStatement(
            SemanticStatement statement,
            ReceiverContext context,
            ref int typed)
        {
            switch (statement)
            {
                case SemanticStatement.Assign assign:
                    return assign with
                    {
                        Target = Rewrite(assign.Target, context, ref typed),
                        Value = Rewrite(assign.Value, context, ref typed)
                    };
                case SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: var storeName } store
                } storeStatement when StoreNames.Contains(storeName):
                    // 写：目标是内存，必须**在语句层**换成赋值（在表达式层换会把这次写弄丢）。
                    if (TrySplit(
                            storeName,
                            store,
                            out var storeBase,
                            out var storeOffset,
                            out var storeValueIndex)
                        && storeValueIndex >= 0
                        && storeValueIndex < store.Arguments.Length
                        && TryMemoryAccess(storeBase, storeOffset, context, AccessBytes(store, store.Arguments[storeValueIndex], context.PointerSize), accessType: store.Arguments[storeValueIndex].Type) is { } target)
                    {
                        typed++;
                        return new SemanticStatement.Assign(
                            target,
                            Rewrite(store.Arguments[storeValueIndex], context, ref typed),
                            statement.Evidence);
                    }

                    return storeStatement with
                    {
                        Value = Rewrite(store, context, ref typed)
                    };

                case SemanticStatement.Expression expression:
                    return expression with { Value = Rewrite(expression.Value, context, ref typed) };
                case SemanticStatement.Return { Value: { } returned } ret:
                    return ret with { Value = Rewrite(returned, context, ref typed) };
                case SemanticStatement.Throw { Value: { } thrown } throwing:
                    return throwing with { Value = Rewrite(thrown, context, ref typed) };
                // 分支条件里的读（`while (maxima.X < e.Curr.X)`）和别处一样：以前这一种语句不走，循环条件里的残留留到最后。
                case SemanticStatement.ConditionalBranch branch:
                    return branch with { Condition = Rewrite(branch.Condition, context, ref typed) };
                default:
                    return statement;
            }
        }

        private static SemanticExpression Rewrite(
            SemanticExpression expression,
            ReceiverContext context,
            ref int typed)
        {
            if (expression is SemanticExpression.Local local
                && context.Carried.TryGetValue(local.Id, out var carriedType)
                && local.Type is TypeConstraint.Integer or TypeConstraint.Unknown)
            {
                expression = local with { Type = carriedType };
            }

            var rebuilt = expression;
            switch (expression)
            {
                case SemanticExpression.Binary binary:
                    // 地址运算里加上非零位移的 `klass->static_fields` 是静态存储的地址（k 号静态字段的地址：`Interlocked.Increment(ref T.f)` 交的就是它），
                    // 不当 0 号静态字段的值收（收了就成 `ReadWrite.userdataPath + 40`，game_10 ReadWrite.InvalidateAIRankData）。
                    rebuilt = binary with
                    {
                        Left = binary.Operator is "+" or "-" && TryConstant(binary.Right, out var rightDisplacement) && rightDisplacement != 0
                            && ReadsStaticStorageBase(binary.Left, context)
                                ? binary.Left
                                : Rewrite(binary.Left, context, ref typed),
                        Right = binary.Operator == "+" && TryConstant(binary.Left, out var leftDisplacement) && leftDisplacement != 0
                            && ReadsStaticStorageBase(binary.Right, context)
                                ? binary.Right
                                : Rewrite(binary.Right, context, ref typed)
                    };
                    break;
                case SemanticExpression.Unary unary:
                    var operand = Rewrite(unary.Operand, context, ref typed);
                    // 外面已是同型的强转时不再套第二层（容器读的强转，见下；这一趟按轮迭代到不动点，每轮都会再包一次）。
                    rebuilt = unary.Operator == "cast"
                        && operand is SemanticExpression.Unary { Operator: "cast", Operand: var wrapped } inner
                        && TypeConstraintShape.Same(inner.Type, unary.Type)
                            ? unary with { Operand = wrapped }
                            : unary with { Operand = operand };
                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic when !intrinsic.Arguments.IsEmpty:
                    var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(
                        intrinsic.Arguments.Length);
                    for (var index = 0; index < intrinsic.Arguments.Length; index++)
                    {
                        var argument = intrinsic.Arguments[index];
                        // 读的基址正好是代进来的 `klass->static_fields`：那是静态存储的地址，和先存进局部再当基址用的是一回事（DefinesAMemoryBase），
                        // 不当 0 号静态字段的值收（收了就成 `load(C.<>9, 8)`：从别的对象上读）。
                        arguments.Add((index == 0 && LoadNames.Contains(intrinsic.Name)
                                || intrinsic.Name is "ptr.add" && intrinsic.Arguments.Length == 2
                                    && TryConstant(intrinsic.Arguments[1 - Math.Min(index, 1)], out var pointerDisplacement) && pointerDisplacement != 0)
                            && ReadsStaticStorageBase(argument, context)
                            ? argument
                            : Rewrite(argument, context, ref typed));
                    }

                    rebuilt = intrinsic with { Arguments = arguments.ToImmutable() };
                    break;
                case SemanticExpression.Call call:
                    var callArguments = ImmutableArray.CreateBuilder<SemanticExpression>(
                        call.Arguments.Length);
                    foreach (var argument in call.Arguments)
                    {
                        callArguments.Add(Rewrite(argument, context, ref typed));
                    }

                    rebuilt = call with
                    {
                        Receiver = call.Receiver is { } callReceiver
                            ? Rewrite(callReceiver, context, ref typed)
                            : null,
                        Arguments = callArguments.ToImmutable(),
                        StructureReturn = call.StructureReturn is { } structureReturn
                            ? Rewrite(structureReturn, context, ref typed)
                            : null
                    };
                    break;
                case SemanticExpression.Field { Receiver: { } fieldReceiver } field:
                    rebuilt = field with
                    {
                        Receiver = Rewrite(fieldReceiver, context, ref typed)
                    };
                    break;
                case SemanticExpression.ArrayElement element:
                    rebuilt = element with
                    {
                        Array = Rewrite(element.Array, context, ref typed),
                        Index = Rewrite(element.Index, context, ref typed),
                        Second = element.Second is { } second
                            ? Rewrite(second, context, ref typed)
                            : null
                    };
                    break;
                case SemanticExpression.NewArray array:
                {
                    var count = typed;
                    rebuilt = array.MapOperands(operand => Rewrite(operand, context, ref count));
                    typed = count;
                    break;
                }

                case SemanticExpression.NewObject created:
                    var createdArguments = ImmutableArray.CreateBuilder<SemanticExpression>(
                        created.Arguments.Length);
                    foreach (var argument in created.Arguments)
                    {
                        createdArguments.Add(Rewrite(argument, context, ref typed));
                    }

                    rebuilt = created with { Arguments = createdArguments.ToImmutable() };
                    break;
            }

            // 数组元素读：`arr[i]` 的元素类型按同方法的写入点定型（`object[]` 这类容器）。
            if (rebuilt is SemanticExpression.ArrayElement
                {
                    Array: SemanticExpression.Local arrayReadLocal,
                    Type: var arrayReadType
                } arrayRead
                && context.ElementTypes.TryGetValue(arrayReadLocal.Id, out var arrayElementType)
                && !TypeConstraintShape.Same(arrayReadType, arrayElementType))
            {
                typed++;
                return arrayRead with { Type = arrayElementType };
            }

            // **容器元素类型（镜像级）**：容器是字段时，用全镜像的写入实参类型定型
            //（写方在别的方法也能对上——这正是"写在不同方法、读在不同方法"那一批的解法）。
            if (rebuilt is SemanticExpression.Call
                {
                    DisplayName: "get_Item",
                    Receiver: SemanticExpression.Field containerField
                } fieldRead
                && context.ContainerElements?.ContainerElementTypeOf(containerField.Key)
                    is { } fieldElementType
                && !TypeConstraintShape.Same(fieldRead.Type, fieldElementType))
            {
                typed++;

                return fieldRead.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } }
                    ? new SemanticExpression.Unary("cast", fieldRead, fieldElementType, fieldRead.Evidence)
                    : fieldRead with { Type = fieldElementType };
            }

            // **容器元素类型**：`container[i]`（`get_Item`）的元素类型按同方法的写入点定型，
            // 元素声明是 `object` 的那类（装箱元素）由此拿到具体类型，后面的字段访问才解得开。
            if (rebuilt is SemanticExpression.Call
                {
                    DisplayName: "get_Item",
                    Receiver: SemanticExpression.Local containerLocal
                } containerRead
                && context.ElementTypes.TryGetValue(containerLocal.Id, out var elementType)
                && !TypeConstraintShape.Same(containerRead.Type, elementType))
            {
                typed++;
                // 声明返回是 object 的容器（Hashtable、ArrayList 的索引器）：C# 里读出来仍要强转。类型落在外面一层显式转换上，
                // 不改调用本身——改了，发射端就当 `(BoneInfo)hashtable[key]` 的强转多余删掉，编不过（sanandreas RagdollBuilder）。
                return containerRead.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } }
                    ? new SemanticExpression.Unary("cast", containerRead, elementType, containerRead.Evidence)
                    : containerRead with { Type = elementType };
            }

            // **只处理读**：写的目标是内存，改写它必须发生在语句层（另开一趟），
            // 在表达式层把 `store.*` 换成成员表达式会把这次写直接弄丢。
            if (rebuilt is not SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic2
                || !LoadNames.Contains(name)
                || !TrySplit(
                    name,
                    intrinsic2,
                    out var baseExpression,
                    out var offset,
                    out _))
            {
                return rebuilt;
            }


            var loadWidth = name == "load.compound"
                ? Math.Max(AccessBytes(intrinsic2, intrinsic2, context.PointerSize), 16)
                : AccessBytes(intrinsic2, intrinsic2, context.PointerSize);
            if (TryMemoryAccess(baseExpression, offset, context, loadWidth, rejectNarrowScalar: name == "load.compound", accessType: intrinsic2.Type) is not { } access)
            {
                return rebuilt;
            }

            // 读：直接换成成员访问；写：把值那一侧接上（目标 = 成员）。
            typed++;
            return access;
        }

        /// <summary>
        /// 把 intrinsic 拆成"基址 + 位移 + 值实参下标"。位移取不到就按 0 处理；
        /// 基址取不到就放弃（两个实参都没有明确含义时不许猜）。
        /// </summary>
        private static SemanticExpression RegisterOffsetAddress(
            SemanticExpression baseAddress,
            SemanticExpression offset,
            EvidenceSet evidence) =>
            new SemanticExpression.Binary("+", baseAddress, offset, baseAddress.Type, evidence);

        private static bool TrySplit(
            string name,
            SemanticExpression.RuntimeIntrinsic intrinsic,
            out SemanticExpression baseExpression,
            out long offset,
            out int valueIndex)
        {
            baseExpression = default!;
            offset = 0;
            valueIndex = -1;

            var arguments = intrinsic.Arguments;
            if (LoadNames.Contains(name) && arguments.Length >= 1)
            {
                baseExpression = arguments[0];
                if (arguments.Length >= 2 && TryConstant(arguments[^1], out var delta))
                {
                    offset = delta;
                }
                else if (arguments.Length == 2)
                {
                    // 寄存器位移（`ldr q1, [x10, x11, lsl #4]`）：地址是两者之和，不是位移 0——
                    // 按 0 算就把下标丢了，`colors[x11]` 成了 `colors[0]`。
                    baseExpression = RegisterOffsetAddress(arguments[0], arguments[1], intrinsic.Evidence);
                }

                return true;
            }

            if (StoreNames.Contains(name) && arguments.Length >= 2)
            {
                valueIndex = 0;
                baseExpression = arguments[1];
                if (arguments.Length >= 3 && TryConstant(arguments[2], out var delta))
                {
                    offset = delta;
                }
                else if (name == "store.unknown" && arguments.Length == 3)
                {
                    // 只有单值写的第三个实参一定是位移；store.compound 的三实参形也可能是一对值加底座。
                    baseExpression = RegisterOffsetAddress(arguments[1], arguments[2], intrinsic.Evidence);
                }

                return true;
            }

            return false;
        }

        /// <summary>
        /// 顺到达定义往回走，把常量位移累加，直到撞上一个**有托管类型**的来源
        /// 基址加下标的结果在降层时往往还是 64 位整数。类型补上之后，把这个结果
        /// 收回地址类型，后面的字段和数组元素才认得出基址。两侧都是地址时不传。
        /// </summary>
        private static Dictionary<int, TypeConstraint> CarryAddressTypes(SemanticMethod method, IInstanceFieldLookup? lookup = null)
        {
            var carried = new Dictionary<int, TypeConstraint>();
            var changed = true;
            for (var round = 0; changed && round < 8; round++)
            {
                changed = false;
                foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
                {
                    if (statement is not SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local local,
                            Value: var value
                        }
                        || local.Type is not (TypeConstraint.Integer or TypeConstraint.Unknown)
                        || AddressCarriedBy(value, carried, 0) is not { } address
                        || carried.TryGetValue(local.Id, out var existing)
                            && TypeConstraintShape.Same(existing, address))
                    {
                        continue;
                    }

                    carried[local.Id] = address;
                    changed = true;
                }
            }

            // 一个局部有好几处赋值时，它的类型是所有赋值的公共类型：上面只要有一处带出地址类型就记下（乐观），这里逐处验证，
            // 有一处带不出、或带出的不是同一个类型就撤销（撤销会让读它的赋值也带不出，所以迭代到不动点）。
            // 以前只看带得出的那处：循环里 `e = start.Next; … e = e.X` 的 e 被定成 Edge，后一处读出的 long 也当成了 Edge。
            // 带不出类型的那处若是从假设已定型的局部按常量位移读出来的（链表游标 `prev = prev.Next`：`x29 = prev + 72; x8 = load(x29); prev = x8`，
            // 那次读正因为 prev 没类型才没解），在假设的类型上那一格是可赋给假设类型的引用字段也算一致（与 PointerWebOwner 同一条：对执行步数归纳）。
            var all = method.Blocks
                .SelectMany(block => block.Statements)
                .OfType<SemanticStatement.Assign>()
                .Where(assign => assign.Target is SemanticExpression.Local)
                .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
                .ToDictionary(group => group.Key, group => group.Select(assign => assign.Value).ToArray());
            var assignments = all.Where(pair => pair.Value.Length > 1).ToDictionary(pair => pair.Key, pair => pair.Value);
            var contextType = method.Method.DeclaringType;

            // 地址式解回「已定型的局部 + 常量位移」：沿只赋值一次的局部、加常数、带回写的基址往回走。
            (int Root, long Offset)? AddressRoot(SemanticExpression address, int depth)
            {
                if (depth > 8)
                {
                    return null;
                }

                switch (address)
                {
                    case SemanticExpression.Binary { Operator: "+" or "add" } sum when TryConstant(sum.Right, out var right):
                        return AddressRoot(sum.Left, depth + 1) is var (leftRoot, leftOffset) ? (leftRoot, leftOffset + right) : null;
                    case SemanticExpression.Binary { Operator: "+" or "add" } sum when TryConstant(sum.Left, out var left):
                        return AddressRoot(sum.Right, depth + 1) is var (rightRoot, rightOffset) ? (rightRoot, rightOffset + left) : null;
                    case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or WritebackFolding.AddressWriteback, Arguments: [var basis, var step] }
                        when TryConstant(step, out var advanced):
                        return AddressRoot(basis, depth + 1) is var (basisRoot, basisOffset) ? (basisRoot, basisOffset + advanced) : null;
                    case SemanticExpression.Local local when assignments.ContainsKey(local.Id) && carried.ContainsKey(local.Id):
                        return (local.Id, 0);
                    case SemanticExpression.Local local when all.TryGetValue(local.Id, out var single) && single.Length == 1:
                        return AddressRoot(single[0], depth + 1);
                    default:
                        return null;
                }
            }

            bool ReadsAWebField(SemanticExpression value, TypeConstraint assumed, int depth)
            {
                if (depth > 4 || lookup is null || OwnerType(new SemanticExpression.Unknown(string.Empty, null, assumed, value.Evidence)) is not { } wanted)
                {
                    return false;
                }

                switch (value)
                {
                    case SemanticExpression.Local local when all.TryGetValue(local.Id, out var single) && single.Length == 1:
                        return ReadsAWebField(single[0], assumed, depth + 1);
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: var arguments } read:
                        var root = arguments switch
                        {
                            [var address] => AddressRoot(address, 0),
                            [var basis, var displacement] when TryConstant(displacement, out var at) => AddressRoot(basis, 0) is var (r, o) ? (r, o + at) : null,
                            _ => null
                        };
                        return root is var (rootId, offset)
                            && carried.TryGetValue(rootId, out var rootType)
                            && OwnerType(new SemanticExpression.Unknown(string.Empty, null, rootType, read.Evidence)) is { } owner
                            && lookup.FindInstanceField(owner, offset, contextType) is { Type: TypeConstraint.ManagedReference { Type: { } fieldType } }
                            && (TypeKey.SameDefinition(fieldType, wanted) || lookup.IsAssignableTo(fieldType, wanted, contextType) == true);
                    default:
                        return false;
                }
            }

            for (var removed = true; removed;)
            {
                removed = false;
                foreach (var (id, values) in assignments)
                {
                    if (carried.TryGetValue(id, out var assumed)
                        && values.Any(value => AddressCarriedBy(value, carried, 0) is { } address
                            ? !TypeConstraintShape.Same(address, assumed)
                            : !ReadsAWebField(value, assumed, 0)))
                    {
                        carried.Remove(id);
                        removed = true;
                    }
                }
            }

            return carried;
        }

        private static TypeConstraint? AddressCarriedBy(
            SemanticExpression expression,
            IReadOnlyDictionary<int, TypeConstraint> carried,
            int depth)
        {
            if (depth > 8)
            {
                return null;
            }

            switch (expression)
            {
                case SemanticExpression.Local local when carried.TryGetValue(local.Id, out var known):
                    return known;
                case SemanticExpression.Local or SemanticExpression.Parameter
                    or SemanticExpression.Field or SemanticExpression.ArrayElement
                    when expression.Type is TypeConstraint.ManagedReference { Type: not null }
                        or TypeConstraint.ManagedByRef { Type: not null }:
                    return expression.Type;
                case SemanticExpression.Binary { Operator: "+" or "add" } add:
                    return CarryAdditive(add.Left, add.Right, carried, depth + 1);
                case SemanticExpression.Binary { Operator: "-" or "sub" } sub:
                    var minuend = AddressCarriedBy(sub.Left, carried, depth + 1);
                    return minuend is not null && AddressCarriedBy(sub.Right, carried, depth + 1) is null
                        ? CarryWithOffset(minuend, sub.Right)
                        : null;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments: [var left, var right]
                }:
                    return CarryAdditive(left, right, carried, depth + 1);
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.subtract" or "arm64.sub",
                    Arguments: [var baseAddress, var displacement]
                }:
                    var address = AddressCarriedBy(baseAddress, carried, depth + 1);
                    return address is not null && AddressCarriedBy(displacement, carried, depth + 1) is null
                        ? CarryWithOffset(address, displacement)
                        : null;
                default:
                    return null;
            }
        }

        private static TypeConstraint? CarryAdditive(
            SemanticExpression left,
            SemanticExpression right,
            IReadOnlyDictionary<int, TypeConstraint> carried,
            int depth)
        {
            var leftAddr = AddressCarriedBy(left, carried, depth);
            var rightAddr = AddressCarriedBy(right, carried, depth);
            if (leftAddr is not null && rightAddr is null)
            {
                return CarryWithOffset(leftAddr, right);
            }

            if (rightAddr is not null && leftAddr is null)
            {
                return CarryWithOffset(rightAddr, left);
            }

            return null;
        }

        /// <summary>
        /// 给任何托管引用（类实例、<c>System.String</c> 或数组 <c>T[]</c>）加上非零或变量字节偏移得到的是对象内部指针
        /// （如 <c>fixed (byte* p = buf)</c> 的 <c>buf + 32</c> 或 <c>fixed (char* p = s)</c> 的 <c>s + OffsetToStringData</c>），
        /// 绝不是指向对象头起点（位移 0）的托管引用；把 <c>arr + 32</c> 仍标成 <c>T[]</c> 会让下游 <c>ResolveArray</c>
        /// 再次减 32，造成 <c>ptr[idx - 32]</c> 静默错码。只有零偏移才允许保留原引用类型。
        /// </summary>
        private static TypeConstraint? CarryWithOffset(TypeConstraint address, SemanticExpression offset)
        {
            if (TryConstant(offset, out var delta) && delta == 0)
            {
                return address;
            }

            if (address is TypeConstraint.ManagedReference)
            {
                return null;
            }

            return address;
        }

        /// <summary>
        /// 字段表认的是对象起点加常量位移。数组元素是 <c>arr + index * stride + 32</c>，
        /// 下标不是常量，字段表走不到。元素槽在类型补齐之后再认一次。
        /// </summary>
        private static SemanticExpression? TryMemoryAccess(
            SemanticExpression address,
            long offset,
            ReceiverContext context,
            int width = 0,
            bool rejectNarrowScalar = false,
            TypeConstraint? accessType = null)
        {
            if (TryResolveOwner(address, offset, context, width, rejectNarrowScalar) is { } owner)
            {
                return owner;
            }

            var declaring = context.Method.Method.DeclaringType;
            if (!ArrayAddressing.TrySlot(
                    address,
                    offset,
                    context.Definitions,
                    context.Lookup,
                    declaring,
                    out var array,
                    out var index,
                    out var fieldOffset,
                    out var elementType))
            {
                return null;
            }

            var slot = new SemanticExpression.ArrayElement(
                array,
                index,
                elementType,
                address.Evidence);
            if (fieldOffset == 0)
            {
                if (rejectNarrowScalar
                    && width > 0
                    && RuntimeStructureQueries.ValueByteSize(elementType, context.Lookup, declaring) is > 0 and var elemBytes
                    && elemBytes < width)
                {
                    return null;
                }

                if (array.Type is TypeConstraint.NativePointer && !PointerScalarCategoryAgrees(elementType, accessType))
                {
                    return null;
                }

                return slot;
            }

            if (ArrayAddressing.ElementKey(elementType) is { } elementKey
                && InstanceOffsetFields.Resolve(
                    elementKey,
                    fieldOffset,
                    slot,
                    context.Lookup,
                    declaring,
                    address.Evidence) is { } field)
            {
                if (rejectNarrowScalar
                    && width > 0
                    && RuntimeStructureQueries.ValueByteSize(field.Type, context.Lookup, declaring) is > 0 and var fieldBytes
                    && fieldBytes < width)
                {
                    return null;
                }

                if (array.Type is TypeConstraint.NativePointer && !PointerScalarCategoryAgrees(field.Type, accessType))
                {
                    return null;
                }

                return field;
            }

            return null;
        }

        private static bool PointerScalarCategoryAgrees(TypeConstraint elementType, TypeConstraint? accessType) =>
            (elementType, accessType) switch
            {
                (TypeConstraint.Integer or TypeConstraint.Enum, TypeConstraint.Float) => false,
                (TypeConstraint.Float, TypeConstraint.Integer or TypeConstraint.Enum) => false,
                (TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Float, TypeConstraint.ManagedValue) => false,
                _ => true
            };

        /// <summary>
        /// （形参 / 调用结果 / 已解析的字段 / 数组元素）；再按字段表把访存取成成员访问。
        /// </summary>
        private static SemanticExpression? TryResolveOwner(
            SemanticExpression expression,
            long offset,
            ReceiverContext context,
            int width = 0,
            bool rejectNarrowScalar = false)
        {
            var current = expression;
            var total = offset;
            var visited = new HashSet<int>();
            SemanticExpression? holder = null;
            SemanticExpression? holdsCurrent = null;
            for (var depth = 0; depth < 6; depth++)
            {
                // 位移：`base + const` / `ptr.add(base, const)`
                if (current is SemanticExpression.Binary { Operator: "+" or "add" } binary
                    && TryConstant(binary.Right, out var delta))
                {
                    total += delta;
                    current = binary.Left;
                    continue;
                }

                if (current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" } add
                    && add.Arguments.Length >= 2
                    && TryConstant(add.Arguments[1], out var added))
                {
                    total += added;
                    current = add.Arguments[0];
                    continue;
                }

                // 减法 / 换边的 ptr.add / 写回形态：同样把位移累加进来
                //（`str x,[x19,#0x28]!` 之后 `x19 = 原基址 + 0x28`，再 `-4` 才是真字段）。
                if (current is SemanticExpression.Binary { Operator: "-" or "sub" } subtracted
                    && TryConstant(subtracted.Right, out var minus))
                {
                    total -= minus;
                    current = subtracted.Left;
                    continue;
                }

                if (current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" } swapped
                    && swapped.Arguments.Length >= 2
                    && TryConstant(swapped.Arguments[0], out var swappedDelta))
                {
                    total += swappedDelta;
                    current = swapped.Arguments[1];
                    continue;
                }

                if (current is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback,
                        Arguments.Length: >= 2
                    } writeback
                    && TryConstant(writeback.Arguments[1], out var writebackDelta))
                {
                    total += writebackDelta;
                    current = writeback.Arguments[0];
                    continue;
                }

                if (current is not SemanticExpression.Local local || !visited.Add(local.Id))
                {
                    break;
                }

                var reaching = SemanticDefinitions.Reaching(
                    local,
                    context.Method,
                    context.Block,
                    context.StatementIndex)
                    ?? SemanticDefinitions.Deref(local, context.Definitions);
                if (ReferenceEquals(reaching, local))
                {
                    // 汇合局部仅提取公共宿主类型用于解析字段，绝不能把接收者替换成第一条分支的 RHS（否则静默丢弃 else 分支！）。
                    if (UniformPhiOwner(context, local) is { } phiOwner)
                    {
                        holder = local;
                        holdsCurrent = current = local with { Type = new TypeConstraint.ManagedReference(phiOwner, local.Evidence) };
                        break;
                    }

                    var webOwner = PointerWebOwner(context, local.Id);
                    if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESIDUE") == "1")
                    {
                        Console.Error.WriteLine($"[late-owner] 指针网 #{local.Id} → {(webOwner is { } shown ? shown.ToString() : "无")} off={total}");
                    }

                    if (webOwner is { } found)
                    {
                        holder = local;
                        holdsCurrent = current = local with { Type = new TypeConstraint.ManagedReference(found, local.Evidence) };
                    }

                    break;
                }

                holder = local;
                holdsCurrent = reaching;
                current = reaching;
                // 两臂同型的选择（`e = flag ? a.NextInAEL : a.PrevInAEL`）：降层按寄存器宽度给它定了整数，宿主是两臂的公共类型。
                if (reaching is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" } select
                    && OwnerType(select) is null
                    && SelectOwner(select, context) is { } selected)
                {
                    holdsCurrent = current = local with { Type = new TypeConstraint.ManagedReference(selected, local.Evidence) };
                    break;
                }
            }

            // **静态字段读**：`adrp/add` 拿到 `TypeInfo` 之后按 `static_fields + k` 读的形态，
            // 在语义层就是"基址是 usage 解析出来的**类型**（`metadata.type:T`）+ 偏移 ≥ static_fields"。
            // il2cpp 的静态存储与实例字段同一张字段表，只是起点在 `klass->static_fields`
            //（画像量出，2020–6000 同一套）。判据只有"类型 + 偏移 − static_fields + 字段表"。
            // 宿主按 TypeInfo 的名字取（`metadata.type:Assembly:T` 就是 T）：这颗表达式本身的类型常是 typeof 的 System.Type，
            // 按它查会读成 System.Type 的静态字段（Type.s_defaultBinder）。
            if (current is SemanticExpression.RuntimeIntrinsic { Name: var typeInfoName }
                && typeInfoName.StartsWith("metadata.type:", StringComparison.Ordinal)
                && RuntimeStructureQueries.TypeInfoOwner(current, context.Definitions) is { } staticOwner
                && context.StaticFields is { } staticFields
                && total - staticFields is var staticOffset
                && staticOffset >= 0
                // 正好读在 static_fields 上、读出来的值又当别的访存基址：这是 `x = klass->static_fields`，是静态存储的地址，
                // 不是 0 号静态字段的值（UnknownLoadFolding 的静态存储基址同一条）。以前 LeanTween.options 里 `i = startSearch`
                // 那次写的基址被收成了 0 号静态字段。
                && !(staticOffset == 0 && DefinesAMemoryBase(expression, offset, context))
                && context.StaticLookup?.FindStaticField(staticOwner, staticOffset)
                    is { } staticBinding)
            {
                return new SemanticExpression.Field(
                    staticBinding.Key,
                    null,
                    true,
                    staticBinding.Type,
                    expression.Evidence);
            }

            // 走到一个有类型的来源才有意义：形参 / 调用 / 已解析字段 / 数组元素 / 值类型局部。
            // **语料经验**：宿主类型在方法内不存在（运行期类型 / 装箱元素）时，
            // 用同一镜像里别的方法已经解析过的"这个偏移上是哪种类型"来给读出来的值定型。
            // 三笔以上观测且一致才认；有分歧就不猜。判据不含任何脚本/类型名。
            var owner = OwnerType(current) ?? CallReturnOwner(current, context);
            if (owner is null)
            {
                return null;
            }

            var ownerKey = owner.Value;

            var contextType = context.Method.Method.DeclaringType;
            // 来源是一次调用（`x = e.Current; x.f`）：接收者是接住它的局部。没有接收者的实例字段写出来就成了 this 的字段。
            var receiver = ExtractReceiver(current)
                ?? (ReferenceEquals(current, holdsCurrent) ? holder : null)
                ?? (ReferenceEquals(current, expression) ? current : null);
            // 落在值类型字段里面（Clipper TEdge.Curr 是 IntPoint，`[e, #0x28]` 是 Curr.Y）：按同一套实例布局往里钻。
            if (receiver is not null
                && context.Lookup.FindInstanceField(ownerKey, total, contextType) is null
                && InstanceOffsetFields.Resolve(ownerKey, total, receiver, context.Lookup, contextType, expression.Evidence) is { } nestedField)
            {
                return NarrowToAccess(nestedField, width, context, expression.Evidence);
            }

            if (context.Lookup.FindInstanceField(ownerKey, total, contextType) is not { } field)
            {
                // **偏移口径**：IR 里的基址有时是"对象起点"（字段表口径，含 16 字节对象头），
                // 有时是"字段区起点"（0 起算，来自 `&obj.fields[0]` 这类内部指针）。
                // 直接查不到时按对象头宽度试一次；命中就认（宿主 + 偏移 + 字段表三重约束，
                // 不是靠猜）。口径常量来自画像的 ObjectHeaderSize，与脚本、Unity 版本无关。
                var header = context.ObjectHeaderSize;
                // 位移 0..header-1 是对象头（klass、monitor），不是字段区起点的内部指针：
                // `ldr x8, [obj]` 读的是 klass，按头宽挪到 header 处会把它改名成第一个字段（m_CachedPtr）。
                // 托管引用形参（`this` / `arg`）始终指向 Il2CppObject 对象头，绝非 `&obj.fields[0]` 内部指针；
                // 若偏移落在未展开的嵌套值类型字段内部，按 +header 挪移会静默错读后续无关字段。
                // 托管引用（无论是 Parameter、Local、Field、Call 还是 ArrayElement）始终指向 Il2CppObject 对象头，
                // 绝非 `&obj.fields[0]` 内部指针；只有未知/原生指针/byref 才允许按 +header 试探，防止静默错读偏移 +16 的无关字段。
                if (header > 0
                    && total >= header
                    && current.Type is not TypeConstraint.ManagedReference
                    && context.Lookup.FindInstanceField(ownerKey, total + header, contextType)
                        is { } shiftedField)
                {

                    field = shiftedField;
                }
                else
                {

                // 诊断：宿主有类型但偏移查不到——试一下**相邻偏移空间**（对象头 16 字节的
                // 装箱/未装箱差），看是不是偏移口径问题而不是字段不存在。
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESIDUE") == "1")
                {
                    foreach (var shift in new[] { 16L, -16L })
                    {
                        if (total + shift >= 0
                            && context.Lookup.FindInstanceField(
                                ownerKey,
                                total + shift,
                                context.Method.Method.DeclaringType) is { } shiftedProbe)
                        {
                            Console.Error.WriteLine(
                                $"[late-owner] 偏移口径命中 owner={owner} off={total}"
                                + $" ⇒ {total + shift}（{shift:+#;-#;0}）字段={shiftedProbe.Key.Name}");
                            break;
                        }
                    }
                }
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESIDUE") == "1")
                {
                    Console.Error.WriteLine(
                        $"[late-owner] 字段表未命中 owner={owner} off={total}");
                }

                return null;
                }
            }

            if (receiver is null)
            {
                return null;
            }

            // 宽 SIMD 复合读（load.compound，16/32 字节）不得被降格成更窄的标量字段（如 4 字节 _stringLength），否则静默丢弃高位字节。
            if (rejectNarrowScalar && width > 0 && ScalarFieldBytes(field.Type) is > 0 and var scalarBytes && scalarBytes < width)
            {
                return null;
            }

            return NarrowToAccess(
                new SemanticExpression.Field(
                    field.Key,
                    receiver,
                    false,
                    field.Type,
                    expression.Evidence),
                width,
                context,
                expression.Evidence);
        }

        private static int ScalarFieldBytes(TypeConstraint type) => type switch
        {
            TypeConstraint.Integer { Width: var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Float { Width: var bits } => bits / 8,
            TypeConstraint.Enum { Underlying.Width: var bits } => Math.Max(1, bits / 8),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            _ => 0
        };

        /// <summary>
        /// 读写的宽度比解出来的值类型字段窄（8 字节读落在 16 字节的 IntPoint 字段起点）：读写的是它位移 0、同宽的那个叶子字段（逐层往下钻）。
        /// 宽度说不清、或字段本身就是这么宽时原样。
        /// </summary>
        private static SemanticExpression.Field NarrowToAccess(SemanticExpression.Field field, int width, ReceiverContext context, EvidenceSet evidence)
        {
            var current = field;
            var contextType = context.Method.Method.DeclaringType;
            for (var depth = 0; width > 0 && depth < 6; depth++)
            {
                if (current.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                    || context.Lookup.IsValueType(valueType, contextType) != true
                    || context.Lookup.UnboxedInstanceSize(valueType, contextType) is not { } size
                    || size <= width
                    || InstanceOffsetFields.Resolve(valueType, 0, current, context.Lookup, contextType, evidence) is not { } leaf
                    || leaf.Key.Name == "value__")
                {
                    break;
                }

                var leafBytes = ScalarFieldBytes(leaf.Type) is > 0 and var sb
                    ? sb
                    : leaf.Type is TypeConstraint.ManagedValue { Type: { } leafVt }
                        ? context.Lookup.UnboxedInstanceSize(leafVt, contextType) ?? 0
                        : 0;
                if (leafBytes > 0 && leafBytes < width)
                {
                    break;
                }

                current = leaf;
            }

            return current;
        }

        /// <summary>一次读写的字节数：指令记下的访问宽度，否则按值的类型（整数 / 浮点按位宽，引用按指针宽）；说不清为 0。</summary>
        private static int AccessBytes(SemanticExpression.RuntimeIntrinsic access, SemanticExpression value, int pointerSize = 8) =>
            access.AccessWidth > 0
                ? access.AccessWidth
                : value.Type switch
                {
                    TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
                    TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
                    TypeConstraint.ManagedReference or TypeConstraint.NativePointer => pointerSize,
                    _ => 0
                };

        /// <summary>对象内部某个非零偏移的地址（<c>p + k</c> / <c>ptr.add(p, k)</c>）。</summary>
        private static bool IsInteriorAddress(SemanticExpression expression) =>
            expression is SemanticExpression.Binary { Operator: "+" or "-" } binary
                && (TryConstant(binary.Left, out var left) && left != 0 || TryConstant(binary.Right, out var right) && right != 0)
            || expression is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub" or "ptr.subtract" or "arm64.add" or "arm64.sub" or "arm64.address_writeback" } intrinsic
                && intrinsic.Arguments.Any(argument => TryConstant(argument, out var offset) && offset != 0);

        /// <summary>
        /// 汇合的各前驱宿主类型相同，或沿继承收成同一个更基的类型。
        /// 仅返回公共 <see cref="TypeKey"/>，绝不返回某一条前驱的表达式样本（避免静默丢弃其他分支）。
        /// </summary>
        private static TypeKey? UniformPhiOwner(ReceiverContext context, SemanticExpression.Local local)
        {
            SemanticExpression? sample = null;
            TypeKey? joined = null;
            var saw = false;
            foreach (var statement in context.Method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var value
                    }
                    || target.Id != local.Id)
                {
                    continue;
                }

                var owner = OwnerType(SemanticDefinitions.Deref(value, context.Definitions))
                    ?? CallReturnOwner(SemanticDefinitions.Deref(value, context.Definitions), context);
                if (owner is null)
                {
                    return null;
                }

                // 各路是同一对象里不同偏移的地址（&this.a / &this.b 汇进一个寄存器）：类型相同，值不同。只有各路地址完全相同才合并。
                if (sample is not null
                    && (IsInteriorAddress(SemanticDefinitions.Deref(value, context.Definitions))
                        || IsInteriorAddress(SemanticDefinitions.Deref(sample, context.Definitions)))
                    && !Structuring.StructuralEquality.Equal(
                        SemanticDefinitions.Deref(value, context.Definitions),
                        SemanticDefinitions.Deref(sample, context.Definitions)))
                {
                    return null;
                }

                saw = true;
                if (joined is not { } soFar)
                {
                    joined = owner;
                    sample = value;
                    continue;
                }

                if (soFar == owner.Value)
                {
                    continue;
                }

                if (context.Lookup.IsAssignableTo(owner.Value, soFar) == true)
                {
                    continue;
                }

                if (context.Lookup.IsAssignableTo(soFar, owner.Value) == true)
                {
                    joined = owner;
                    sample = value;
                    continue;
                }

                return null;
            }

            return saw ? joined : null;
        }

        /// <summary>选择的两臂都有宿主类型（臂是没类型的局部时按它的指针网算，见 <see cref="PointerWebOwner"/>）且可以收成同一个：那就是选择的宿主。</summary>
        private static TypeKey? SelectOwner(SemanticExpression.RuntimeIntrinsic select, ReceiverContext context)
        {
            if (select.Arguments is not [_, var whenTrue, var whenFalse])
            {
                return null;
            }

            TypeKey? Arm(SemanticExpression arm)
            {
                var source = SemanticDefinitions.Deref(arm, context.Definitions);
                return OwnerType(source)
                    ?? CallReturnOwner(source, context)
                    ?? (arm is SemanticExpression.Local local ? PointerWebOwner(context, local.Id) : null);
            }

            if (Arm(whenTrue) is not { } left || Arm(whenFalse) is not { } right)
            {
                return null;
            }

            return TypeKey.SameDefinition(left, right) || context.Lookup.IsAssignableTo(right, left) == true
                ? left
                : context.Lookup.IsAssignableTo(left, right) == true
                    ? right
                    : null;
        }

        /// <summary>
        /// 循环里的指针追逐（Clipper ProcessHorizontal：<c>e = flag ? horzEdge.NextInAEL : horzEdge.PrevInAEL; … e = flag ? e.NextInAEL : e.PrevInAEL</c>）：
        /// 局部有好几处赋值，一处是带类型的来源，另几处是从这个局部（或同一张网里的局部）按常量位移读出来的值——那些读本身正因为接收者没类型才没解出来，
        /// 逐路要类型（<see cref="UniformPhiValue"/>）永远起不了头。乐观地解：网外来的路（形参 / 调用 / 已解析字段 / 两臂同型的选择）求公共宿主 T，
        /// 再验证网里每一次读在 T 上都正好是一个引用字段、字段类型可赋给 T。对执行步数归纳，网里每个局部任何时刻装的都是 T（或其子类）的对象，
        /// 这些读也就真是那些字段。网太大、有路说不清类型、读不是引用字段时不认。
        /// </summary>
        private static TypeKey? PointerWebOwner(ReceiverContext context, int root)
        {
            var assignments = new Dictionary<int, List<SemanticExpression>>();
            foreach (var statement in context.Method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!assignments.TryGetValue(target.Id, out var values))
                    {
                        assignments[target.Id] = values = [];
                    }

                    values.Add(value);
                }
            }

            var web = new HashSet<int>();
            var pending = new Stack<int>();
            pending.Push(root);
            var external = new List<TypeKey>();
            var selfLoads = new List<long>();
            while (pending.Count != 0)
            {
                var id = pending.Pop();
                if (!web.Add(id))
                {
                    continue;
                }

                if (web.Count > 16 || !assignments.TryGetValue(id, out var values))
                {
                    return null;
                }

                foreach (var value in values)
                {
                    if (!Classify(value, 0))
                    {
                        return null;
                    }
                }
            }

            bool Classify(SemanticExpression value, int depth)
            {
                if (depth > 4)
                {
                    return false;
                }

                switch (value)
                {
                    case SemanticExpression.Local other when assignments.ContainsKey(other.Id) && OwnerType(other) is null:
                        pending.Push(other.Id);
                        return true;
                    case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }:
                        return Classify(whenTrue, depth + 1) && Classify(whenFalse, depth + 1);
                }

                if (WebLoad(value) is var (basis, at))
                {
                    pending.Push(basis);
                    selfLoads.Add(at);
                    return true;
                }

                var source = SemanticDefinitions.Deref(value, context.Definitions);
                if ((OwnerType(source) ?? CallReturnOwner(source, context)) is not { } owner)
                {
                    return false;
                }

                external.Add(owner);
                return true;
            }

            // 读的基址是一个没有类型的局部：它在这张网里。
            (int Basis, long Offset)? WebLoad(SemanticExpression value) =>
                value switch
                {
                    SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local basis, var displacement] }
                        when OwnerType(basis) is null && assignments.ContainsKey(basis.Id) && TryConstant(displacement, out var offset) => (basis.Id, offset),
                    SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local basis, var zeroArg, var displacement] }
                        when OwnerType(basis) is null && assignments.ContainsKey(basis.Id) && TryConstant(zeroArg, out var zero) && zero == 0 && TryConstant(displacement, out var offset3) => (basis.Id, offset3),
                    SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Binary { Operator: "+" } sum] }
                        when (sum.Left, sum.Right) switch
                        {
                            (SemanticExpression.Local left, var right) when TryConstant(right, out _) => OwnerType(left) is null && assignments.ContainsKey(left.Id),
                            (var left, SemanticExpression.Local right) when TryConstant(left, out _) => OwnerType(right) is null && assignments.ContainsKey(right.Id),
                            _ => false
                        } => sum.Left is SemanticExpression.Local leftBasis && TryConstant(sum.Right, out var rightOffset)
                            ? (leftBasis.Id, rightOffset)
                            : sum.Right is SemanticExpression.Local rightBasis && TryConstant(sum.Left, out var leftOffset)
                                ? (rightBasis.Id, leftOffset)
                                : null,
                    SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a, var b] }] } =>
                        a is SemanticExpression.Local lb && OwnerType(lb) is null && assignments.ContainsKey(lb.Id) && TryConstant(b, out var rbOff)
                            ? (lb.Id, rbOff)
                            : b is SemanticExpression.Local rb && OwnerType(rb) is null && assignments.ContainsKey(rb.Id) && TryConstant(a, out var lbOff)
                                ? (rb.Id, lbOff)
                                : null,
                    _ => null
                };

            if (external.Count == 0)
            {
                return null;
            }

            var joined = external[0];
            foreach (var owner in external.Skip(1))
            {
                if (TypeKey.SameDefinition(joined, owner) || context.Lookup.IsAssignableTo(owner, joined) == true)
                {
                    continue;
                }

                if (context.Lookup.IsAssignableTo(joined, owner) == true)
                {
                    joined = owner;
                    continue;
                }

                return null;
            }

            var contextType = context.Method.Method.DeclaringType;
            foreach (var offset in selfLoads)
            {
                if (context.Lookup.FindInstanceField(joined, offset, contextType) is not { Type: TypeConstraint.ManagedReference { Type: { } fieldType } }
                    || !TypeKey.SameDefinition(fieldType, joined) && context.Lookup.IsAssignableTo(fieldType, joined) != true)
                {
                    return null;
                }
            }

            return joined;
        }

        private static TypeKey? CallReturnOwner(SemanticExpression expression, ReceiverContext context)
        {
            if (expression is not SemanticExpression.Call { Method: { } method }
                || context.Lookup is not IMethodReturnTypeLookup returns
                || returns.MethodReturnType(method) is not TypeConstraint.ManagedReference { Type: { } key })
            {
                return null;
            }

            return key;
        }

        private static bool SameBase(SemanticExpression left, SemanticExpression right) => (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            _ => false
        };

        /// <summary>只有"携带对象"的表达式才能当成员访问的接收者。</summary>
        private static SemanticExpression? ExtractReceiver(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Parameter => expression,
                SemanticExpression.Field => expression,
                SemanticExpression.Local => expression,
                SemanticExpression.ArrayElement => expression,
                _ => null
            };

        /// <summary>表达式本身携带的托管类型（只看事实级来源，不猜）。</summary>
        /// <summary>这次读（基址 <paramref name="address"/>、位移 <paramref name="offset"/>）就是当前语句给某个局部的定义，而那个局部当过别的访存的基址。</summary>
        private static bool DefinesAMemoryBase(SemanticExpression address, long offset, ReceiverContext context) =>
            context.Block.Statements[context.StatementIndex] is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local pointer,
                Value: SemanticExpression.RuntimeIntrinsic { Arguments: [var defined, var displacement, ..] }
            }
            && context.MemoryBases.Contains(pointer.Id)
            && ReferenceEquals(defined, address)
            && TryConstant(displacement, out var at)
            && at == offset;

        /// <summary>读的是 <c>klass-&gt;static_fields</c>：基址是类型 usage（或只装着它的局部），位移正好是 static_fields。</summary>
        private static bool ReadsStaticStorageBase(SemanticExpression expression, ReceiverContext context) =>
            expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var klass, var at] }
            && TryConstant(at, out var displacement)
            && displacement == context.StaticFields
            && RuntimeStructureQueries.TypeInfoOwner(SemanticDefinitions.Deref(klass, context.Definitions), context.Definitions) is not null;

        /// <summary>当过某次读 / 写的基址的局部（读的第 0 个实参、写的地址实参）。</summary>
        private static HashSet<int> MemoryBaseLocals(SemanticMethod method)
        {
            var bases = new HashSet<int>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && UnifiedMemoryFacts.StoreBaseIndex(store) is { } basisIndex
                    && store.Arguments[basisIndex] is SemanticExpression.Local storeBase)
                {
                    bases.Add(storeBase.Id);
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: var right })
                    {
                        if (left is SemanticExpression.Local leftBase && TryConstant(right, out var rightOff) && rightOff != 0)
                        {
                            bases.Add(leftBase.Id);
                        }
                        else if (right is SemanticExpression.Local rightBase && TryConstant(left, out var leftOff) && leftOff != 0)
                        {
                            bases.Add(rightBase.Id);
                        }

                        continue;
                    }

                    if (expression is not SemanticExpression.RuntimeIntrinsic { Name: var name } access)
                    {
                        continue;
                    }

                    if (name.StartsWith("load.", StringComparison.Ordinal)
                        && access.Arguments is [SemanticExpression.Local loadBase, ..])
                    {
                        bases.Add(loadBase.Id);
                    }
                    else if (StoreNames.Contains(name)
                        && TrySplit(name, access, out var written, out _, out _)
                        && written is SemanticExpression.Local writtenBase)
                    {
                        bases.Add(writtenBase.Id);
                    }
                    else if (name is "ptr.add" or "arm64.add" or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback
                        && access.Arguments is [SemanticExpression.Local addrBase, var disp, ..]
                        && TryConstant(disp, out var addrOff) && addrOff != 0)
                    {
                        bases.Add(addrBase.Id);
                    }
                    else if (name is "ptr.add" or "arm64.add"
                        && access.Arguments is [var swappedDisp, SemanticExpression.Local swappedBase, ..]
                        && TryConstant(swappedDisp, out var swappedOff) && swappedOff != 0)
                    {
                        bases.Add(swappedBase.Id);
                    }
                }
            }

            return bases;
        }

        private static TypeKey? OwnerType(SemanticExpression expression) =>
            expression.Type switch
            {
                TypeConstraint.ManagedReference { Type: { } reference } => reference,
                TypeConstraint.ManagedByRef { Type: { } byRef } => byRef,
                _ => null
            };

        private static bool TryConstant(SemanticExpression expression, out long value)
        {
            if (expression is SemanticExpression.Constant { Value: var constant })
            {
                switch (constant)
                {
                    case long signed:
                        value = signed;
                        return true;
                    case ulong unsigned:
                        value = unchecked((long)unsigned);
                        return true;
                    case int int32:
                        value = int32;
                        return true;
                    case uint uint32:
                        value = uint32;
                        return true;
                }
            }

            value = 0;
            return false;
        }
    }
}
