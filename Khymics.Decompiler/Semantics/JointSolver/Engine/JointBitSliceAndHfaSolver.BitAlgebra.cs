using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using System.Collections.Immutable;

namespace Khymics.Decompiler.Semantics.JointSolver;

internal static partial class JointBitSliceAndHfaSolver
{
    public static (SemanticMethod Method, int Folded) ReduceBitAndModularAlgebra(
        SemanticMethod method,
        IMethodDeclarationLookup? declarations = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var current = method;
        var folded = 0;

        var afterFloatView = FloatBitViewReducer.Apply(current, declarations);
        if (!ReferenceEquals(afterFloatView, current))
        {
            current = afterFloatView;
            folded++;
        }

        var afterIntBits = IntegerBitAlgebra.Apply(current);
        if (!ReferenceEquals(afterIntBits, current))
        {
            current = afterIntBits;
            folded++;
        }

        var afterRot = BitRotationAlgebra.Apply(current);
        if (!ReferenceEquals(afterRot, current))
        {
            current = afterRot;
            folded++;
        }

        var afterBswap = ByteOrderAlgebra.Apply(current);
        if (!ReferenceEquals(afterBswap, current))
        {
            current = afterBswap;
            folded++;
        }

        var div = ModularDivisibilityAlgebra.Apply(current);
        if (div.Folded > 0)
        {
            current = div.Method;
            folded += div.Folded;
        }

        return (current, folded);
    }

    public static SemanticMethod FoldFloatBitViews(
        SemanticMethod method,
        IMethodDeclarationLookup? declarations = null) =>
        FloatBitViewReducer.Apply(method, declarations);

    public static SemanticMethod FoldIntegerBits(SemanticMethod method) =>
        IntegerBitAlgebra.Apply(method);

    public static SemanticMethod FoldBitRotations(SemanticMethod method) =>
        BitRotationAlgebra.Apply(method);

    public static SemanticMethod FoldByteOrder(SemanticMethod method) =>
        ByteOrderAlgebra.Apply(method);

    public static (SemanticMethod Method, int Folded) FoldDivisibilityTests(SemanticMethod method) =>
        ModularDivisibilityAlgebra.Apply(method);

    public static (SemanticMethod Method, int Folded) ReassemblePerFieldStructPhis(
        SemanticMethod method,
        IInstanceFieldLookup? lookup) =>
        StructFieldPhiReassembler.Apply(method, lookup);

    /// <summary>
    /// 按位读浮点：<c>ldr x8, [x0, #0x10]</c> 把 double 字段读进通用寄存器，接着做整数运算（内联的 <c>Double.GetHashCode</c>：<c>neg x9, x8; and x10, x8, #0x7ff0…</c>）。
    /// 局部按字段定成了 f64，发射出来是 <c>(long)m_Data &amp; …</c>，C# 里那是数值转换，不是按位读（错码）。
    /// 通用寄存器里的浮点局部只要当整数运算的操作数，它就是位模式：局部改成同宽的整数，定义处写成 <c>BitConverter.DoubleToInt64Bits</c>。
    /// 还有浮点方式的读（当实参、参加浮点运算、赋给浮点目标）的不动：那是普通的值搬运。
    /// </summary>
    private static class FloatBitViewReducer
    {
        private static readonly TypeKey BitConverter = new("mscorlib.dll", "System", "BitConverter");

        public static SemanticMethod Apply(SemanticMethod method, IMethodDeclarationLookup? methodLookup = null)
        {
            ArgumentNullException.ThrowIfNull(method);
            var coreLib = SemanticLayoutHelper.CoreLibAssembly(method);
            var bitConverter = new TypeKey(coreLib, "System", "BitConverter");
            var views = new HashSet<int>();
            var floatDefinedGprs = new Dictionary<int, int>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var rhs
                    }
                    && !IsSimdRegisterName(target.PreferredName)
                    && rhs.Type is TypeConstraint.Float { Width: (32 or 64) and var floatWidth }
                    && (WideAccessEvidence.Read(rhs.Evidence) is not { Width: var wideBytes } || wideBytes * 8 <= floatWidth)
                    && (target.Type is TypeConstraint.Float { Width: var targetFloat } && targetFloat == floatWidth
                        || target.Type is TypeConstraint.Integer { Width: var targetInt } && targetInt == floatWidth))
                {
                    floatDefinedGprs[target.Id] = floatWidth;
                }
            }

            var all = method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).ToArray();
            foreach (var expr in all)
            {
                if (expr is SemanticExpression.Binary { Operator: "&" or "|" or "^" or "<<" or ">>" or ">>u" or "+" or "-", Type: TypeConstraint.Integer } binary)
                {
                    Seed(binary.Left);
                    Seed(binary.Right);
                }
                else if (expr is SemanticExpression.Unary { Operator: "~" } complement)
                {
                    Seed(complement.Operand);
                }
                else if (expr is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" } compare)
                {
                    // 仅当另一侧是明确的位掩码整数常数（如 0x7FFFFFFF / 0x7F800000 / 0x80000000）或同款位视图时，
                    // 才把浮点局部视作整数位模式，避免把普通 `f == 0` 误判成位比较。
                    if (IsBitPatternIntegerConstant(compare.Right))
                    {
                        Seed(compare.Left);
                    }

                    if (IsBitPatternIntegerConstant(compare.Left))
                    {
                        Seed(compare.Right);
                    }
                }
            }

            if (views.Count == 0)
            {
                return method;
            }

            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var yes, var no] }
                    }
                    && views.Contains(target.Id))
                {
                    Seed(yes);
                    Seed(no);
                }
            }

            // 向量 lane 搬进通用寄存器（`fmov w9, s2`）：浮点定型只是按寄存器名猜的，lane 上常是比较掩码（`fcmle` / `mvn`），交给折掩码的那几层。
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local lane, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" } })
                {
                    views.Remove(lane.Id);
                }
            }

            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Return { Value: SemanticExpression.Local retLocal }
                    && method.ReturnType is not TypeConstraint.Integer)
                {
                    views.Remove(retLocal.Id);
                }
                else if (statement is SemanticStatement.ConditionalBranch { Condition: SemanticExpression.Local condLocal })
                {
                    views.Remove(condLocal.Id);
                }
                else if (statement is SemanticStatement.IndirectBranch { Target: SemanticExpression.Local targetLocal })
                {
                    views.Remove(targetLocal.Id);
                }
                else if (statement is SemanticStatement.Throw { IsRethrow: false, Value: SemanticExpression.Local thrownLocal })
                {
                    views.Remove(thrownLocal.Id);
                }
                else if (statement is SemanticStatement.StoreIntrinsic { Arguments: [SemanticExpression.Local stored, ..] }
                    && stored.Type is TypeConstraint.Float)
                {
                    views.Remove(stored.Id);
                }
            }

            foreach (var expression in all)
            {
                if (expression is SemanticExpression.Lambda lambda)
                {
                    foreach (var captured in lambda.BodyStatements
                        .SelectMany(SemanticExpressionWalk.All)
                        .OfType<SemanticExpression.Local>())
                    {
                        views.Remove(captured.Id);
                    }

                    continue;
                }

                IEnumerable<SemanticExpression> read = expression switch
                {
                    SemanticExpression.Call call =>
                    [
                        .. call.Arguments,
                        .. (call.Receiver is null ? [] : (SemanticExpression[])[call.Receiver]),
                        .. (call.StructureReturn is null ? [] : (SemanticExpression[])[call.StructureReturn])
                    ],
                    SemanticExpression.NewObject created => created.Arguments,
                    SemanticExpression.NewArray array =>
                    [
                        .. array.Lengths,
                        .. (array.Elements.IsDefault ? [] : array.Elements)
                    ],
                    SemanticExpression.Unary
                    {
                        Operator: "-" or "-f" or "float_convert" or "int_convert" or "uint_convert" or "cast" or "truncate" or "sign_extend" or "zero_extend"
                    } unary => [unary.Operand],
                    SemanticExpression.Binary { Type: TypeConstraint.Float } binary => [binary.Left, binary.Right],
                    SemanticExpression.Binary
                    {
                        Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u"
                    } compare when (compare.Left.Type is TypeConstraint.Float && !IsBitPatternIntegerConstant(compare.Right))
                        || (compare.Right.Type is TypeConstraint.Float && !IsBitPatternIntegerConstant(compare.Left))
                        => [compare.Left, compare.Right],
                    SemanticExpression.Field field => field.Receiver is null ? [] : [field.Receiver],
                    SemanticExpression.ArrayElement element =>
                    [
                        element.Array,
                        element.Index,
                        .. (element.Second is null ? [] : (SemanticExpression[])[element.Second]),
                        .. (element.ExtraIndices.IsDefault ? [] : element.ExtraIndices)
                    ],
                    SemanticExpression.Dereference deref => [deref.Pointer],
                    SemanticExpression.AddressOf addr => [addr.Target],
                    SemanticExpression.RuntimeIntrinsic { Name: not ("ssa.select" or "cselect") } intrinsic => intrinsic.Arguments,
                    _ => []
                };
                foreach (var operand in read)
                {
                    if (operand is SemanticExpression.Local local)
                    {
                        views.Remove(local.Id);
                    }
                }
            }

            for (var changedViews = true; changedViews;)
            {
                changedViews = false;
                foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
                {
                    if (statement is SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Local copied } && !IsView(target))
                    {
                        changedViews |= views.Remove(copied.Id);
                    }
                }
            }

            if (views.Count == 0)
            {
                return method;
            }

            var updatedBlocks = new List<SemanticBlock>(method.Blocks.Count);
            var changed = false;
            foreach (var block in method.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                foreach (var statement in block.Statements)
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign && views.Contains(target.Id))
                    {
                        var converted = Bits(assign.Value);
                        if (!ReferenceEquals(converted, assign.Value))
                        {
                            changed = true;
                            statements.Add(assign with { Value = converted });
                            continue;
                        }
                    }

                    statements.Add(statement);
                }

                updatedBlocks.Add(block with { Statements = statements.ToImmutable() });
            }

            var rewritten = changed ? SemanticReachability.WithBlocks(method, updatedBlocks) : method;
            return SemanticExpressionMap.Map(rewritten, expression => expression is SemanticExpression.Local { Type: TypeConstraint.Float { Width: var width } } local && views.Contains(local.Id)
                ? local with { Type = new TypeConstraint.Integer(width, Signedness.Signed, local.Evidence) }
                : expression);

            void Seed(SemanticExpression operand)
            {
                if (operand is SemanticExpression.Local local
                    && !IsSimdRegisterName(local.PreferredName)
                    && (floatDefinedGprs.ContainsKey(local.Id)
                        || (IsGprRegisterName(local.PreferredName) && local.Type is TypeConstraint.Float { Width: 32 or 64 })))
                {
                    views.Add(local.Id);
                }
            }

            bool IsView(SemanticExpression target) => target is SemanticExpression.Local { Id: var id } && views.Contains(id);

            SemanticExpression Bits(SemanticExpression value) => value switch
            {
                SemanticExpression.Local { Id: var id } when views.Contains(id) => value,
                SemanticExpression.RuntimeIntrinsic { Name: ("ssa.select" or "cselect") and var selectName, Arguments: [var condition, var yes, var no] } select => select with
                {
                    Arguments = [condition, Bits(yes), Bits(no)],
                    Type = new TypeConstraint.Integer(WidthOf(yes, no), Signedness.Signed, select.Evidence)
                },
                { Type: TypeConstraint.Float { Width: 64 } } => EmitDoubleToInt64Bits(value, bitConverter, coreLib, methodLookup),
                { Type: TypeConstraint.Float { Width: 32 } } => EmitSingleToInt32Bits(value, bitConverter, coreLib, methodLookup),
                _ => value
            };
        }

        private static SemanticExpression EmitDoubleToInt64Bits(
            SemanticExpression value,
            TypeKey bitConverter,
            string coreLib,
            IMethodDeclarationLookup? methodLookup)
        {
            var ev = value.Evidence;
            var int64 = new TypeConstraint.Integer(64, Signedness.Signed, ev);
            var float64 = new TypeConstraint.Float(64, ev);
            if (methodLookup is null || methodLookup.DeclaresMethod(bitConverter, "DoubleToInt64Bits", isStatic: true, [float64]))
            {
                return new SemanticExpression.Call(
                    new MethodKey(bitConverter, "DoubleToInt64Bits"),
                    "DoubleToInt64Bits",
                    null,
                    [value],
                    CallDispatch.Direct,
                    int64,
                    ev,
                    [float64]);
            }

            var int32 = new TypeConstraint.Integer(32, Signedness.Signed, ev);
            var byteArray = new TypeConstraint.ManagedReference(new TypeKey(coreLib, "System", "Byte[]"), ev);
            var bytesCall = new SemanticExpression.Call(
                new MethodKey(bitConverter, "GetBytes"),
                "GetBytes",
                null,
                [value],
                CallDispatch.Direct,
                byteArray,
                ev,
                [float64]);
            return new SemanticExpression.Call(
                new MethodKey(bitConverter, "ToInt64"),
                "ToInt64",
                null,
                [bytesCall, new SemanticExpression.Constant(0, int32, ev)],
                CallDispatch.Direct,
                int64,
                ev,
                [byteArray, int32]);
        }

        private static SemanticExpression EmitSingleToInt32Bits(
            SemanticExpression value,
            TypeKey bitConverter,
            string coreLib,
            IMethodDeclarationLookup? methodLookup)
        {
            var ev = value.Evidence;
            var int32 = new TypeConstraint.Integer(32, Signedness.Signed, ev);
            var float32 = new TypeConstraint.Float(32, ev);
            if (methodLookup is null || methodLookup.DeclaresMethod(bitConverter, "SingleToInt32Bits", isStatic: true, [float32]))
            {
                return new SemanticExpression.Call(
                    new MethodKey(bitConverter, "SingleToInt32Bits"),
                    "SingleToInt32Bits",
                    null,
                    [value],
                    CallDispatch.Direct,
                    int32,
                    ev,
                    [float32]);
            }

            // Unity .NET Standard 2.0 / .NET 4.x 缺少 BitConverter.SingleToInt32Bits，回退到全版本通用的 BitConverter.ToInt32(BitConverter.GetBytes(value), 0)。
            var byteArray = new TypeConstraint.ManagedReference(new TypeKey(coreLib, "System", "Byte[]"), ev);
            var bytesCall = new SemanticExpression.Call(
                new MethodKey(bitConverter, "GetBytes"),
                "GetBytes",
                null,
                [value],
                CallDispatch.Direct,
                byteArray,
                ev,
                [float32]);
            return new SemanticExpression.Call(
                new MethodKey(bitConverter, "ToInt32"),
                "ToInt32",
                null,
                [bytesCall, new SemanticExpression.Constant(0, int32, ev)],
                CallDispatch.Direct,
                int32,
                ev,
                [byteArray, int32]);
        }

        private static bool IsSimdRegisterName(string? name) =>
            name is { Length: >= 2 }
            && name[0] is 'v' or 'q' or 'd' or 's' or 'h' or 'b'
            && name.Skip(1).All(char.IsDigit);

        private static bool IsGprRegisterName(string? name) =>
            name is { Length: >= 2 }
            && name[0] is 'x' or 'w'
            && name.Skip(1).All(char.IsDigit);

        private static bool IsBitPatternIntegerConstant(SemanticExpression expression) =>
            expression is SemanticExpression.Constant { Type: TypeConstraint.Integer } constant
            && SemanticConstants.TryInt64(constant, out var bits)
            && (bits >= 0x0080_0000L || bits <= -0x0080_0000L || bits == 0x007F_FFFFL);

        private static int WidthOf(SemanticExpression yes, SemanticExpression no) =>
            yes.Type is TypeConstraint.Float { Width: var first } ? first
            : no.Type is TypeConstraint.Float { Width: var second } ? second
            : yes.Type is TypeConstraint.Integer { Width: var integer } ? integer
            : 64;
    }

    /// <summary>
    /// 按位算出来的空操作掩码。LLVM InstCombine 按「已知为 0 的位」和「用得到的位」增删掩码、合并移位，
    /// 留下的 <c>(int)(b &amp; -65281L | c &lt;&lt; 8)</c>（<c>bfi</c>，b 是 byte）、<c>(x &amp; 0xFFFFFFFFFFFFFFL) &lt;&lt; 8</c>、
    /// <c>(uint)(x &amp; ~(1L &lt;&lt; 32))</c> 源码里都没有那个掩码。掩码清掉的每一位，要么操作数上本来就是 0，要么后面用不到，掩码就可以去掉。
    /// <para>
    /// 已知为 0 的位：常量；无符号窄类型的高位（有符号窄值的高位是符号扩展，不算）；<c>&amp;</c> / <c>|</c> / 移位 / 选择在它们之上按位算。
    /// 局部的类型在降层后常还是寄存器宽，只赋值一次的局部按它那次赋的值的类型算（<c>num3 = reader.ReadBlittable&lt;byte&gt;()</c> 的高位是 0：
    /// 掩 <c>&amp; 0xFF</c> 那一步因为值本来就是 byte 已经剥掉了，Mirror Compression.DecompressVarUInt 的 <c>bfi</c> 才写成 <c>num3 | (num2 &lt;&lt; 8)</c>）。
    /// 用得到的位：从根往下传。根按自己的类型宽度；窄转换只要低位；<c>x &lt;&lt; k</c> 只要 x 的低 64-k 位；<c>x &gt;&gt;&gt; k</c> 只要 x 的高位；<c>x &amp; m</c> 只要 m 上的位。
    /// </para>
    /// 操作数比这一层窄时，去掉掩码之后 C# 按窄类型算：所有用得到的位都落在它的宽度里，或者清掉的位都已知为 0（值不变）才去。bool、枚举、结构体的字不动。
    /// </summary>
    private static class IntegerBitAlgebra
    {
        private const int MaximumDepth = 12;

        public static SemanticMethod Apply(SemanticMethod method)
        {
            ArgumentNullException.ThrowIfNull(method);
            var definitions = SemanticDefinitions.Collect(method);
            return SemanticExpressionMap.Map(method, expression => Rewrite(expression, definitions));
        }

        public static SemanticExpression Rewrite(SemanticExpression expression) => Rewrite(expression, null);

        /// <param name="definitions">只赋值一次的局部 → 那次赋的值；只用它的类型判已知为 0 的高位。</param>
        public static SemanticExpression Rewrite(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression>? definitions) =>
            expression is SemanticExpression.Binary { Operator: "&" or "|" or "^" or "<<" or ">>u" or ">>" }
                or SemanticExpression.Unary { Operator: "cast" or "truncate" or "int_convert" or "uint_convert" }
                or SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" }
                ? new Folder(definitions).Simplify(expression, RootDemand(expression.Type), 0)
                : expression;

        private static ulong RootDemand(TypeConstraint type) =>
            Width(type) is { } width and >= 8 ? Low(width) : ulong.MaxValue;

        /// <summary>一次化简：带着只赋值一次的局部的定义（可以为空）。</summary>
        private readonly record struct Folder(IReadOnlyDictionary<int, SemanticExpression>? Definitions)
        {
            public SemanticExpression Simplify(SemanticExpression expression, ulong demanded, int depth)
            {
                if (depth > MaximumDepth)
                {
                    return expression;
                }

                switch (expression)
                {
                    case SemanticExpression.Binary { Operator: "&" } masked:
                        return SimplifyMask(masked, demanded, depth);
                    case SemanticExpression.Binary { Operator: "|" or "^" } either:
                    {
                        var left = Simplify(either.Left, demanded, depth + 1);
                        var right = Simplify(either.Right, demanded, depth + 1);
                        // 一侧在用得到的位上全是已知 0：那一侧对结果没有贡献，按位或 / 异或就是另一侧（TextCore 的
                        // `(byte)(((c & 0xFFFFFF) | (a << 24)) >> 8)` 只要第 8–15 位，`a << 24` 在那里全是 0）。另一侧要和这一层一样宽（或用得到的位都落在另一侧宽度里），C# 才按同样的宽度算。
                        if ((demanded & ~KnownZero(right, 0)) == 0
                            && Width(left.Type) is { } leftWidth
                            && (leftWidth >= (Width(either.Type) ?? 64) || (demanded & ~Low(leftWidth)) == 0))
                        {
                            return left;
                        }

                        if ((demanded & ~KnownZero(left, 0)) == 0
                            && Width(right.Type) is { } rightWidth
                            && (rightWidth >= (Width(either.Type) ?? 64) || (demanded & ~Low(rightWidth)) == 0))
                        {
                            return right;
                        }

                        return ReferenceEquals(left, either.Left) && ReferenceEquals(right, either.Right)
                            ? either
                            : either with { Left = left, Right = right };
                    }
                    case SemanticExpression.Binary { Operator: "<<" } shifted when ShiftAmount(shifted) is { } amount:
                    {
                        var left = Simplify(shifted.Left, demanded >> amount, depth + 1);
                        // 窄操作数的左移在 C# 里按它自己的宽度算，移出去的位就没了：操作数要和这一层一样宽。
                        return ReferenceEquals(left, shifted.Left) || Width(left.Type) < Width(shifted.Type) && Width(shifted.Left.Type) >= Width(shifted.Type)
                            ? shifted
                            : shifted with { Left = left };
                    }
                    case SemanticExpression.Binary { Operator: ">>u" } shifted when ShiftAmount(shifted) is { } amount:
                    {
                        var left = Simplify(shifted.Left, demanded << amount, depth + 1);
                        return Unshifted(left, shifted, amount, demanded)
                            ?? (ReferenceEquals(left, shifted.Left) ? shifted : shifted with { Left = left });
                    }
                    // 算术右移用不到被符号位填上的高 k 位时，和逻辑右移一样只要 x 的第 k 位往上。
                    case SemanticExpression.Binary { Operator: ">>" } signed
                        when ShiftAmount(signed) is { } amount && WidthOf(signed) is { } signedWidth && amount < signedWidth && (demanded & ~Low(signedWidth - amount)) == 0:
                    {
                        var left = Simplify(signed.Left, demanded << amount, depth + 1);
                        return Unshifted(left, signed, amount, demanded)
                            ?? (ReferenceEquals(left, signed.Left) ? signed : signed with { Left = left });
                    }
                    // 位域插入 bfi(d, x, lsb, w)（ARM ARM：只写第 lsb 到 lsb+w-1 位，别的位原样是 d 的）：用得到的位都在插入段外就是 d，都在段内就是 x 左移 lsb。
                    // TextCore TextGenerator.SaveSpriteVertexInfo 的 `spriteColor.a = …` 编成 `bfi w21, w8, #24, #8`，随后按字节拆开写顶点颜色：
                    // 第 0–23 位只能来自 spriteColor（再按小端布局认成 r / g / b），第 24–31 位就是插进去的值。
                    case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi", Arguments: [var destination, var source, _, _] } inserted
                        when InsertedField(inserted) is var (lsb, register, _, field) && (demanded & ~Low(register)) == 0:
                    {
                        if ((demanded & field) == 0 && (Width(destination.Type) is not { } destinationWidth || destinationWidth <= register))
                        {
                            return Simplify(destination, demanded, depth + 1);
                        }

                        if ((demanded & ~field) == 0 && WidthOf(source) is { } sourceWidth && sourceWidth <= register)
                        {
                            var value = Simplify(source, demanded >> lsb, depth + 1);
                            if (lsb == 0)
                            {
                                return value;
                            }

                            var shiftType = new TypeConstraint.Integer(register, Signedness.Signed, inserted.Evidence);
                            var shiftOperand = register == 64 && WidthOf(value) is { } valWidth && valWidth < 64
                                ? new SemanticExpression.Unary("cast", value, shiftType, inserted.Evidence)
                                : value;
                            return new SemanticExpression.Binary(
                                "<<",
                                shiftOperand,
                                new SemanticExpression.Constant(lsb, new TypeConstraint.Integer(32, Signedness.Signed, inserted.Evidence), inserted.Evidence),
                                shiftType,
                                inserted.Evidence);
                        }

                        return expression;
                    }
                    case SemanticExpression.Unary { Operator: "cast" or "truncate" or "sign_extend" or "zero_extend" or "int_convert" or "uint_convert", Type: TypeConstraint.Integer constTargetInt, Operand: SemanticExpression.Constant constOp }
                        when constTargetInt.Width is >= 8 and <= 64:
                    {
                        var signedConv = expression is SemanticExpression.Unary { Operator: var op }
                            && op switch
                            {
                                "zero_extend" or "uint_convert" => false,
                                "sign_extend" or "int_convert" => true,
                                _ => constTargetInt.Signedness != Signedness.Unsigned
                            };
                        if (SemanticConstants.TryInt64(constOp, out var rawConst))
                        {
                            return new SemanticExpression.Constant(
                                SemanticConstants.LowBits(rawConst, constTargetInt.Width, signedConv),
                                constTargetInt,
                                constOp.Evidence);
                        }

                        double? finiteFloat = constOp.Value switch
                        {
                            float f when float.IsFinite(f) => f,
                            double d when double.IsFinite(d) => d,
                            _ => null
                        };
                        if (finiteFloat is { } fVal)
                        {
                            var truncated = signedConv
                                ? fVal >= long.MaxValue ? long.MaxValue : fVal <= long.MinValue ? long.MinValue : (long)fVal
                                : fVal <= 0d ? 0L : fVal >= ulong.MaxValue ? unchecked((long)ulong.MaxValue) : unchecked((long)(ulong)fVal);
                            return new SemanticExpression.Constant(
                                SemanticConstants.LowBits(truncated, constTargetInt.Width, signedConv),
                                constTargetInt,
                                constOp.Evidence);
                        }

                        return expression;
                    }
                    case SemanticExpression.Unary { Operator: "cast" or "truncate" or "int_convert" or "uint_convert", Type: var type } converted
                        when Width(type) is { } width and >= 8 && WidthOf(converted.Operand) is not null:
                    {
                        var mask = demanded & Low(width);
                        if (mask != 0
                            && (mask & ~KnownZero(converted.Operand, 0)) == 0
                            && type is TypeConstraint.Integer zeroCastInt
                            && IsPure(converted.Operand))
                        {
                            return ZeroConstant(zeroCastInt, converted.Evidence);
                        }

                        var operand = Simplify(converted.Operand, mask, depth + 1);
                        if (ReferenceEquals(operand, converted.Operand))
                        {
                            return converted;
                        }

                        // 窄转换里的操作数已收成同宽同号值（如 `(int)((ulong)((uint)s.Length << 32) >> 32)` 收成 `s.Length`）：无需再套 cast。
                        if (Width(operand.Type) == width
                            && operand.Type is TypeConstraint.Integer opInt
                            && type is TypeConstraint.Integer tgtInt
                            && opInt.Signedness == tgtInt.Signedness
                            && opInt.IsCharacter == tgtInt.IsCharacter)
                        {
                            return operand;
                        }

                        return converted with { Operand = operand };
                    }
                    case SemanticExpression.Local local
                        when demanded != ulong.MaxValue
                             && Definitions?.TryGetValue(local.Id, out var localDef) == true
                             && IsBitwisePackDefinition(localDef)
                             && IsPure(localDef):
                    {
                        if ((demanded & ~KnownZero(localDef, 0)) == 0 && local.Type is TypeConstraint.Integer zeroLocalInt)
                        {
                            return ZeroConstant(zeroLocalInt, local.Evidence);
                        }

                        var simplified = Simplify(localDef, demanded, depth + 1);
                        return !IsBitwisePackDefinition(simplified)
                            ? simplified
                            : expression;
                    }
                    case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] } selected:
                    {
                        var yes = Simplify(whenTrue, demanded, depth + 1);
                        var no = Simplify(whenFalse, demanded, depth + 1);
                        return ReferenceEquals(yes, whenTrue) && ReferenceEquals(no, whenFalse)
                            ? selected
                            : selected with { Arguments = [condition, yes, no] };
                    }
                    default:
                        return expression;
                }
            }

            private SemanticExpression SimplifyMask(SemanticExpression.Binary masked, ulong demanded, int depth)
            {
                var (value, constant, valueOnLeft) = SemanticConstants.TryInt64(masked.Right, out var rightBits)
                    ? (masked.Left, rightBits, true)
                    : SemanticConstants.TryInt64(masked.Left, out var leftBits)
                        ? (masked.Right, leftBits, false)
                        : (null, 0L, false);
                if (value is null)
                {
                    var left = Simplify(masked.Left, demanded, depth + 1);
                    var right = Simplify(masked.Right, demanded, depth + 1);
                    return ReferenceEquals(left, masked.Left) && ReferenceEquals(right, masked.Right)
                        ? masked
                        : masked with { Left = left, Right = right };
                }

                var bits = unchecked((ulong)constant);
                var inner = Simplify(value, demanded & bits, depth + 1);
                var cleared = ~bits;
                if ((cleared & demanded & ~KnownZero(inner, 0)) == 0
                    && Width(inner.Type) is { } width and >= 8
                    // 比这一层窄：C# 按窄类型算，用得到的位都要在它的宽度里；清掉的位全部已知为 0 时值不变，也可以。
                    && (width >= (Width(masked.Type) ?? 64) || (demanded & ~Low(width)) == 0 || (cleared & ~KnownZero(inner, 0)) == 0))
                {
                    return inner;
                }

                if (ReferenceEquals(inner, value))
                {
                    return masked;
                }

                return valueOnLeft ? masked with { Left = inner } : masked with { Right = inner };
            }

            /// <summary>64 位寄存器视图上已知为 0 的位。</summary>
            private ulong KnownZero(SemanticExpression expression, int depth)
            {
                if (depth > MaximumDepth)
                {
                    return 0;
                }

                switch (expression)
                {
                    case SemanticExpression.Constant when SemanticConstants.TryInt64(expression, out var constant):
                        return ~unchecked((ulong)constant);
                    case SemanticExpression.Binary { Operator: "&" } both:
                        return KnownZero(both.Left, depth + 1) | KnownZero(both.Right, depth + 1);
                    case SemanticExpression.Binary { Operator: "|" or "^" } either:
                        return KnownZero(either.Left, depth + 1) & KnownZero(either.Right, depth + 1);
                    case SemanticExpression.Binary { Operator: "<<" } shifted when ShiftAmount(shifted) is { } amount:
                        return (KnownZero(shifted.Left, depth + 1) << amount) | Low(amount);
                    case SemanticExpression.Binary { Operator: ">>u" } shifted when ShiftAmount(shifted) is { } amount:
                        return (KnownZero(shifted.Left, depth + 1) >> amount) | ~(ulong.MaxValue >> amount);
                    case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }:
                        return KnownZero(whenTrue, depth + 1) & KnownZero(whenFalse, depth + 1);
                    case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi", Arguments: [var destination, var source, _, _] } inserted
                        when InsertedField(inserted) is var (lsb, register, known, field):
                        return (KnownZero(destination, depth + 1) & ~field) | ((KnownZero(source, depth + 1) << lsb) & field) | (known ? ~Low(register) : 0);
                    case SemanticExpression.Local local when Definitions?.TryGetValue(local.Id, out var definition) == true:
                    {
                        var zero = IsUnsignedNarrow(local.Type, out var localWidth) ? ~Low(localWidth) : 0UL;
                        if (IsUnsignedNarrow(definition.Type, out var defined))
                        {
                            zero |= ~Low(defined);
                        }

                        if (definition is SemanticExpression.Binary { Operator: "&" or "|" or "^" or "<<" or ">>u" } or SemanticExpression.Constant or SemanticExpression.Unary)
                        {
                            zero |= KnownZero(definition, depth + 1);
                        }

                        return zero;
                    }
                    case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "uint_convert" or "truncate" or "int_convert", Operand: var inner } unary:
                    {
                        var zero = IsUnsignedNarrow(unary.Type, out var unaryWidth) ? ~Low(unaryWidth) : 0UL;
                        if (Width(unary.Type) is { } toWidth && Width(inner.Type) is { } fromWidth && toWidth <= fromWidth)
                        {
                            zero |= KnownZero(inner, depth + 1) & Low(toWidth);
                        }
                        else if (unary.Operator is "zero_extend" or "uint_convert"
                            || (unary.Operator == "cast" && IsUnsignedNarrow(inner.Type, out _)))
                        {
                            zero |= KnownZero(inner, depth + 1);
                        }

                        return zero;
                    }
                    case SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call or SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Unary:
                        return IsUnsignedNarrow(expression.Type, out var width) ? ~Low(width) : 0;
                    default:
                        return 0;
                }
            }

            private SemanticExpression? Unshifted(SemanticExpression left, SemanticExpression.Binary shift, int amount, ulong demanded)
            {
                var current = PeelForUnshift(left);
                if (shift.Operator == ">>u"
                    && current is SemanticExpression.Binary { Operator: ">>u" } innerRight
                    && ShiftAmount(innerRight) is { } innerAmt)
                {
                    var total = innerAmt + amount;
                    if (WidthOf(innerRight.Left) is { } sw && total >= sw
                        && shift.Type is TypeConstraint.Integer zInt
                        && IsPure(innerRight.Left))
                    {
                        return ZeroConstant(zInt, shift.Evidence);
                    }

                    if (total is > 0 and < 64)
                    {
                        return new SemanticExpression.Binary(
                            ">>u",
                            innerRight.Left,
                            new SemanticExpression.Constant(total, new TypeConstraint.Integer(32, Signedness.Signed, shift.Evidence), shift.Evidence),
                            shift.Type,
                            shift.Evidence);
                    }
                }

                if (current is not SemanticExpression.Binary { Operator: "<<" } pair
                    || ShiftAmount(pair) is not { } leftAmt
                    || WidthOf(shift) is not { } width
                    || WidthOf(pair) != width
                    || amount >= width
                    || (demanded & ~Low(width - amount)) != 0)
                {
                    return null;
                }

                if (shift.Operator == ">>u" && leftAmt > 0 && leftAmt < amount)
                {
                    var remShift = amount - leftAmt;
                    var partialInner = pair.Left;
                    while (partialInner is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "uint_convert" or "int_convert", Operand: var unwrappedPartial }
                           && WidthOf(unwrappedPartial) is { } uPartialWidth
                           && uPartialWidth <= width
                           && (uPartialWidth <= remShift || (demanded & ~Low(uPartialWidth - remShift)) == 0))
                    {
                        partialInner = unwrappedPartial;
                    }

                    if (WidthOf(partialInner) is { } pWidth && pWidth <= width)
                    {
                        if (pWidth <= remShift && shift.Type is TypeConstraint.Integer pZeroInt && IsPure(partialInner))
                        {
                            return ZeroConstant(pZeroInt, shift.Evidence);
                        }

                        var reducedShift = new SemanticExpression.Binary(
                            ">>u",
                            partialInner,
                            new SemanticExpression.Constant(remShift, new TypeConstraint.Integer(32, Signedness.Signed, shift.Evidence), shift.Evidence),
                            shift.Type,
                            shift.Evidence);
                        return Simplify(reducedShift, demanded, 0);
                    }

                    return null;
                }

                if (leftAmt != amount)
                {
                    return null;
                }

                var inner = pair.Left;
                while (inner is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "uint_convert" or "int_convert", Operand: var unwrapped }
                       && WidthOf(unwrapped) is { } uWidth
                       && uWidth <= width
                       && (demanded & ~Low(uWidth)) == 0)
                {
                    inner = unwrapped;
                }

                return WidthOf(inner) is { } innerWidth && innerWidth <= width ? inner : null;
            }

            private int? WidthOf(SemanticExpression expr, int depth = 0)
            {
                if (depth > 6)
                {
                    return null;
                }

                if (expr is SemanticExpression.Field wf && WideAccessEvidence.Read(wf.Evidence) is { Width: > 0 and var wfBytes })
                {
                    return wfBytes * 8;
                }

                if (expr is SemanticExpression.Local wLoc
                    && Definitions?.TryGetValue(wLoc.Id, out var wDef) == true
                    && wDef is SemanticExpression.Field wfDef
                    && WideAccessEvidence.Read(wfDef.Evidence) is { Width: > 0 and var wfDefBytes })
                {
                    return wfDefBytes * 8;
                }

                if (Width(expr.Type) is { } direct)
                {
                    return direct;
                }

                return expr switch
                {
                    SemanticExpression.Local local when Definitions?.TryGetValue(local.Id, out var def) == true => WidthOf(def, depth + 1),
                    SemanticExpression.Binary { Operator: ">>" or ">>u" or "<<" or "&" or "|" or "^" } bin => WidthOf(bin.Left, depth + 1) ?? WidthOf(bin.Right, depth + 1),
                    SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "truncate", Operand: var op } => WidthOf(op, depth + 1),
                    SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" } inserted when InsertedField(inserted) is { } field => field.Register,
                    SemanticExpression.RuntimeIntrinsic { Name: "load.register_lane" or "load.compound_part", Type: var laneType } => Width(laneType) ?? 64,
                    _ => null
                };
            }

            private SemanticExpression PeelForUnshift(SemanticExpression expr)
            {
                var current = expr;
                for (var step = 0; step < 6; step++)
                {
                    if (current is SemanticExpression.Local local
                        && Definitions?.TryGetValue(local.Id, out var def) == true
                        && IsPure(def))
                    {
                        current = def;
                        continue;
                    }

                    if (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert", Operand: var inner }
                        && Width(current.Type) is { } outerW
                        && Width(inner.Type) is { } innerW
                        && outerW == innerW)
                    {
                        current = inner;
                        continue;
                    }

                    break;
                }

                return current;
            }

            private static bool IsBitwisePackDefinition(SemanticExpression expr)
            {
                var current = expr;
                while (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "truncate", Operand: var inner })
                {
                    current = inner;
                }

                return current is SemanticExpression.Binary { Operator: "&" or "|" or "^" or "<<" or ">>u" or ">>" }
                    or SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" };
            }

            private bool IsPure(SemanticExpression expr, int depth = 0)
            {
                if (depth > MaximumDepth)
                {
                    return false;
                }

                switch (expr)
                {
                    // 读取已求值局部本身无副作用（切忌递归展开它的定义——否则定义是 Call 时会误判为不纯）。
                    case SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local:
                        return true;
                    case SemanticExpression.Unary unary:
                        return IsPure(unary.Operand, depth + 1);
                    case SemanticExpression.Binary binary:
                        return IsPure(binary.Left, depth + 1) && IsPure(binary.Right, depth + 1);
                    case SemanticExpression.Field { Receiver: var recv }:
                        return recv is null || IsPure(recv, depth + 1);
                    case SemanticExpression.Call { Receiver: var callRecv, Arguments.IsEmpty: true, Method.Name: "get_Length" or "get_Count" }:
                        return callRecv is null || IsPure(callRecv, depth + 1);
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.register_lane" or "load.compound_part" or "arm64.bfi", Arguments: var args }:
                        foreach (var arg in args)
                        {
                            if (!IsPure(arg, depth + 1))
                            {
                                return false;
                            }
                        }

                        return true;
                    default:
                        return false;
                }
            }
        }

        private static int? ShiftAmount(SemanticExpression.Binary shift) =>
            SemanticConstants.TryInt64(shift.Right, out var amount) && amount is > 0 and < 64 ? (int)amount : null;

        /// <summary>
        /// bfi 的插入段：起始位、寄存器宽度、宽度是否由结果类型定下、段上的位。结果不是 32 / 64 位整数时宽度说不准：段在低 32 位里就按 32 算
        /// （W 和 X 两种指令在低 32 位上一样，只在低 32 位里折），段过了 32 位就是 X 寄存器的指令（同 <see cref="Arm64BitfieldSemantics"/>）。立即数读不出为空。
        /// </summary>
        private static (int Lsb, int Register, bool Known, ulong Field)? InsertedField(SemanticExpression.RuntimeIntrinsic inserted) =>
            inserted.Arguments is [_, _, var lsbArgument, var widthArgument]
            && SemanticConstants.TryInt64(lsbArgument, out var lsb)
            && SemanticConstants.TryInt64(widthArgument, out var bits)
            && lsb >= 0 && bits >= 1 && lsb + bits <= 64
                ? ((int)lsb,
                    lsb + bits > 32 ? 64 : inserted.Type is TypeConstraint.Integer { Width: 64 } ? 64 : 32,
                    lsb + bits > 32 || inserted.Type is TypeConstraint.Integer { Width: 32 or 64 },
                    Low((int)bits) << (int)lsb)
                : null;

        private static SemanticExpression ZeroConstant(TypeConstraint.Integer type, Evidence.EvidenceSet evidence)
        {
            object zero = (type.Width, type.Signedness) switch
            {
                ( <= 32, Signedness.Unsigned) => 0U,
                ( <= 32, _) => 0,
                (_, Signedness.Unsigned) => 0UL,
                _ => 0L
            };
            return new SemanticExpression.Constant(zero, type, evidence);
        }

        private static ulong Low(int bits) => bits >= 64 ? ulong.MaxValue : (1UL << bits) - 1;

        /// <summary>值是几位的整数；不是普通整数（枚举、结构体、引用）为空。</summary>
        private static int? Width(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.Integer { Width: var width } => width,
                TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: var name } } => name switch
                {
                    "Byte" or "SByte" => 8,
                    "Int16" or "UInt16" or "Char" => 16,
                    "Int32" or "UInt32" => 32,
                    "Int64" or "UInt64" => 64,
                    _ => null
                },
                _ => null
            };

        private static bool IsUnsignedNarrow(TypeConstraint type, out int width)
        {
            switch (type)
            {
                case TypeConstraint.Integer { Width: < 64 and >= 8, Signedness: Signedness.Unsigned } integer:
                    width = integer.Width;
                    return true;
                case TypeConstraint.Integer { IsCharacter: true, Width: < 64 and >= 8 } character:
                    width = character.Width;
                    return true;
                case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Byte" } }:
                    width = 8;
                    return true;
                case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt16" or "Char" } }:
                    width = 16;
                    return true;
                case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt32" } }:
                    width = 32;
                    return true;
                default:
                    width = 0;
                    return false;
            }
        }
    }

    /// <summary>
    /// <c>ror</c> 是循环右移：源码里是 <c>(x &gt;&gt; n) | (x &lt;&lt; (32 - n))</c> 一类的旋转（哈希 / 加密里的 RotateLeft / RotateRight 小方法内联之后，
    /// xxHash、MD4、AesTransform），clang 认成了一条 <c>ror</c>。按指令宽度 w 写回 <c>(x &gt;&gt;&gt; n) | (x &lt;&lt; (w - n))</c>：C# 的移位数按 w 取模，
    /// n = 0 时左移 w 位就是不移，两半或起来还是 x，与 <c>ror #0</c> 一样，所以对任何 n 都精确。操作数带内存读或调用、在当前语句里必然求值时
    /// 先落进一颗临时局部只求值一次，避免重复求值。宽度不是 32 / 64 的不动。
    /// </summary>
    private static class BitRotationAlgebra
    {
        public static SemanticMethod Apply(SemanticMethod method)
        {
            ArgumentNullException.ThrowIfNull(method);
            var nextLocalId = SemanticMethodWalk.AllExpressions(method)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .DefaultIfEmpty(0)
                .Max() + 1;
            var rewritten = RewriteBlocks(method.Blocks, ref nextLocalId);

            return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        }

        private static Dictionary<int, SemanticBlock> RewriteBlocks(
            IReadOnlyList<SemanticBlock> blocks,
            ref int nextLocalId)
        {
            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in blocks)
            {
                var (statements, changed) = RewriteStatements(block.Statements, ref nextLocalId);
                if (changed)
                {
                    rewritten[block.Id] = block with { Statements = statements };
                }
            }

            return rewritten;
        }

        private static (ImmutableArray<SemanticStatement> Statements, bool Changed) RewriteStatements(
            ImmutableArray<SemanticStatement> source,
            ref int nextLocalId)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(source.Length);
            foreach (var statement in source)
            {
                var hoisted = new List<SemanticStatement>();
                var next = RewriteStatement(statement, hoisted, ref nextLocalId);
                if (hoisted.Count > 0 || !ReferenceEquals(next, statement))
                {
                    statements.AddRange(hoisted);
                    statements.Add(next);
                    changed = true;
                }
                else
                {
                    statements.Add(statement);
                }
            }

            return (changed ? statements.ToImmutable() : source, changed);
        }

        private static SemanticStatement RewriteStatement(
            SemanticStatement statement,
            List<SemanticStatement> hoisted,
            ref int nextLocalId)
        {
            var id = nextLocalId;
            SemanticExpression Rewrite(SemanticExpression node, bool unconditional)
            {
                var updated = RewriteChildren(node, unconditional);
                return RotateRight(updated, unconditional, hoisted, ref id)
                    ?? ZeroIntoDefaultLane(updated)
                    ?? updated;
            }

            SemanticExpression RewriteChildren(SemanticExpression node, bool unconditional) => node switch
            {
                SemanticExpression.Binary binary => RebuildBinary(binary, unconditional),
                SemanticExpression.Unary unary =>
                    Rewrite(unary.Operand, unconditional) is var op && ReferenceEquals(op, unary.Operand)
                        ? unary
                        : unary with { Operand = op },
                SemanticExpression.RuntimeIntrinsic intrinsic => RebuildIntrinsic(intrinsic, unconditional),
                SemanticExpression.Call call => RebuildCall(call, unconditional),
                SemanticExpression.NewObject created => RebuildNewObject(created, unconditional),
                SemanticExpression.Field field =>
                    field.Receiver is { } recv && Rewrite(recv, unconditional) is var nextRecv && !ReferenceEquals(nextRecv, recv)
                        ? field with { Receiver = nextRecv }
                        : field,
                SemanticExpression.ArrayElement element => RebuildArrayElement(element, unconditional),
                SemanticExpression.NewArray array => RebuildNewArray(array, unconditional),
                SemanticExpression.Await awaited =>
                    Rewrite(awaited.Expression, unconditional) is var expr && ReferenceEquals(expr, awaited.Expression)
                        ? awaited
                        : awaited with { Expression = expr },
                SemanticExpression.Lambda lambda => RebuildLambda(lambda),
                _ => node
            };

            SemanticExpression RebuildLambda(SemanticExpression.Lambda lambda)
            {
                var nextLambda = lambda;
                if (!lambda.Body.IsDefaultOrEmpty)
                {
                    var (nextBody, bodyChanged) = RewriteStatements(lambda.Body, ref id);
                    if (bodyChanged)
                    {
                        nextLambda = nextLambda with { Body = nextBody };
                    }
                }

                if (nextLambda.Graph is { } graph)
                {
                    var graphRewritten = RewriteBlocks(graph.Blocks, ref id);
                    if (graphRewritten.Count > 0)
                    {
                        nextLambda = nextLambda with { Graph = SemanticReachability.KeepReachable(graph, graphRewritten) };
                    }
                }

                return nextLambda;
            }

            SemanticExpression RebuildBinary(SemanticExpression.Binary binary, bool unconditional)
            {
                var left = Rewrite(binary.Left, unconditional);
                var rightUnconditional = unconditional && binary.Operator is not ("&&" or "||");
                var right = Rewrite(binary.Right, rightUnconditional);
                return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                    ? binary
                    : binary with { Left = left, Right = right };
            }

            SemanticExpression RebuildIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic, bool unconditional)
            {
                if (intrinsic.Arguments.IsDefaultOrEmpty)
                {
                    return intrinsic;
                }

                var isSelect = intrinsic.Name is "cselect" or "ssa.select";
                var changed = false;
                var builder = intrinsic.Arguments.ToBuilder();
                for (var i = 0; i < builder.Count; i++)
                {
                    var argUnconditional = unconditional && (!isSelect || i == 0);
                    var next = Rewrite(builder[i], argUnconditional);
                    if (!ReferenceEquals(next, builder[i]))
                    {
                        builder[i] = next;
                        changed = true;
                    }
                }

                return changed ? intrinsic with { Arguments = builder.ToImmutable() } : intrinsic;
            }

            SemanticExpression RebuildCall(SemanticExpression.Call call, bool unconditional)
            {
                var receiver = call.Receiver is { } recv ? Rewrite(recv, unconditional) : null;
                var args = call.Arguments;
                var argsChanged = false;
                if (!args.IsDefaultOrEmpty)
                {
                    var builder = args.ToBuilder();
                    for (var i = 0; i < builder.Count; i++)
                    {
                        var next = Rewrite(builder[i], unconditional);
                        if (!ReferenceEquals(next, builder[i]))
                        {
                            builder[i] = next;
                            argsChanged = true;
                        }
                    }

                    if (argsChanged)
                    {
                        args = builder.ToImmutable();
                    }
                }

                return ReferenceEquals(receiver, call.Receiver) && !argsChanged
                    ? call
                    : call with { Receiver = receiver, Arguments = args };
            }

            SemanticExpression RebuildNewObject(SemanticExpression.NewObject created, bool unconditional)
            {
                if (created.Arguments.IsDefaultOrEmpty)
                {
                    return created;
                }

                var changed = false;
                var builder = created.Arguments.ToBuilder();
                for (var i = 0; i < builder.Count; i++)
                {
                    var next = Rewrite(builder[i], unconditional);
                    if (!ReferenceEquals(next, builder[i]))
                    {
                        builder[i] = next;
                        changed = true;
                    }
                }

                return changed ? created with { Arguments = builder.ToImmutable() } : created;
            }

            SemanticExpression RebuildArrayElement(SemanticExpression.ArrayElement element, bool unconditional)
            {
                var arr = Rewrite(element.Array, unconditional);
                var idx = Rewrite(element.Index, unconditional);
                var second = element.Second is { } s ? Rewrite(s, unconditional) : null;
                return ReferenceEquals(arr, element.Array) && ReferenceEquals(idx, element.Index) && ReferenceEquals(second, element.Second)
                    ? element
                    : element with { Array = arr, Index = idx, Second = second };
            }

            SemanticExpression RebuildNewArray(SemanticExpression.NewArray array, bool unconditional)
            {
                var len = Rewrite(array.Length, unconditional);
                var extraLengths = array.ExtraLengths;
                var extraChanged = false;
                if (!extraLengths.IsDefaultOrEmpty)
                {
                    var builder = extraLengths.ToBuilder();
                    for (var i = 0; i < builder.Count; i++)
                    {
                        var next = Rewrite(builder[i], unconditional);
                        if (!ReferenceEquals(next, builder[i]))
                        {
                            builder[i] = next;
                            extraChanged = true;
                        }
                    }

                    if (extraChanged)
                    {
                        extraLengths = builder.ToImmutable();
                    }
                }

                var elements = array.Elements;
                var elementsChanged = false;
                if (!elements.IsDefaultOrEmpty)
                {
                    var builder = elements.ToBuilder();
                    for (var i = 0; i < builder.Count; i++)
                    {
                        var next = Rewrite(builder[i], unconditional);
                        if (!ReferenceEquals(next, builder[i]))
                        {
                            builder[i] = next;
                            elementsChanged = true;
                        }
                    }

                    if (elementsChanged)
                    {
                        elements = builder.ToImmutable();
                    }
                }

                return ReferenceEquals(len, array.Length) && !extraChanged && !elementsChanged
                    ? array
                    : array with { Length = len, ExtraLengths = extraLengths, Elements = elements };
            }

            SemanticStatement result = statement switch
            {
                SemanticStatement.Assign assign =>
                    (Rewrite(assign.Target, true), Rewrite(assign.Value, true)) is var (t, v)
                    && ReferenceEquals(t, assign.Target) && ReferenceEquals(v, assign.Value)
                        ? assign
                        : assign with { Target = t, Value = v },
                SemanticStatement.Expression expr =>
                    Rewrite(expr.Value, true) is var v && ReferenceEquals(v, expr.Value)
                        ? expr
                        : expr with { Value = v },
                SemanticStatement.Return { Value: { } val } ret =>
                    Rewrite(val, true) is var v && ReferenceEquals(v, val)
                        ? ret
                        : ret with { Value = v },
                SemanticStatement.Throw thrown =>
                    Rewrite(thrown.Value, true) is var v && ReferenceEquals(v, thrown.Value)
                        ? thrown
                        : thrown with { Value = v },
                SemanticStatement.ConditionalBranch branch =>
                    Rewrite(branch.Condition, true) is var c && ReferenceEquals(c, branch.Condition)
                        ? branch
                        : branch with { Condition = c },
                SemanticStatement.StoreIntrinsic store => RewriteStore(store),
                _ => statement
            };
            nextLocalId = id;
            return result;

            SemanticStatement RewriteStore(SemanticStatement.StoreIntrinsic store)
            {
                if (store.Arguments.IsDefaultOrEmpty)
                {
                    return store;
                }

                var changed = false;
                var builder = store.Arguments.ToBuilder();
                for (var i = 0; i < builder.Count; i++)
                {
                    var next = Rewrite(builder[i], true);
                    if (!ReferenceEquals(next, builder[i]))
                    {
                        builder[i] = next;
                        changed = true;
                    }
                }

                return changed ? store with { Arguments = builder.ToImmutable() } : store;
            }
        }

        /// <summary>
        /// 往全零的值（<c>default(T)</c>）的一格寄存器 lane 里写 0：值不变，还是那个 default（<c>Span&lt;jvalue&gt;</c> 的 (指针, 长度) 两格都是 0 的那一路：
        /// AndroidJavaObject._Call 在实参为空时 <c>insert.register_lane(insert.register_lane(default(Span&lt;jvalue&gt;), 0, 0), 1, 0)</c>）。
        /// </summary>
        private static SemanticExpression? ZeroIntoDefaultLane(SemanticExpression node) =>
            node is SemanticExpression.RuntimeIntrinsic { Name: "insert.register_lane", Arguments: [var aggregate, _, var value] }
            && aggregate is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
            && SemanticConstants.TryInt64(value, out var zero)
            && zero == 0
                ? aggregate
                : null;

        private static SemanticExpression? RotateRight(
            SemanticExpression node,
            bool unconditional,
            List<SemanticStatement> hoisted,
            ref int nextLocalId)
        {
            if (node is not SemanticExpression.RuntimeIntrinsic { Name: "arm64.ror", Arguments: [var value, var amount], Type: TypeConstraint.Integer { Width: 32 or 64 } type } rotate)
            {
                return null;
            }

            var valuePure = IsPureWithoutMemoryRead(value);
            var amountPure = IsPureWithoutMemoryRead(amount);
            if ((!valuePure || !amountPure)
                && (!unconditional || HasCallOrAllocation(value) || HasCallOrAllocation(amount)))
            {
                return null;
            }

            var evidence = rotate.Evidence;
            if (!valuePure)
            {
                var temp = new SemanticExpression.Local(nextLocalId++, null, value.Type is TypeConstraint.Unknown ? type : value.Type, evidence);
                hoisted.Add(new SemanticStatement.Assign(temp, value, evidence));
                value = temp;
            }

            var countType = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
            if (!amountPure)
            {
                var temp = new SemanticExpression.Local(nextLocalId++, null, amount.Type is TypeConstraint.Unknown ? countType : amount.Type, evidence);
                hoisted.Add(new SemanticStatement.Assign(temp, amount, evidence));
                amount = temp;
            }

            var complement = SemanticConstants.TryInt64(amount, out var constant)
                ? new SemanticExpression.Constant((long)((type.Width - constant % type.Width) % type.Width), countType, evidence)
                : (SemanticExpression)new SemanticExpression.Binary("-", new SemanticExpression.Constant((long)type.Width, countType, evidence), amount, countType, evidence);
            return new SemanticExpression.Binary(
                "|",
                new SemanticExpression.Binary(">>u", value, amount, type, evidence),
                new SemanticExpression.Binary("<<", value, complement, type, evidence),
                type,
                evidence);
        }

        private static bool IsPureWithoutMemoryRead(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Unary unary => IsPureWithoutMemoryRead(unary.Operand),
            SemanticExpression.Binary binary => IsPureWithoutMemoryRead(binary.Left) && IsPureWithoutMemoryRead(binary.Right),
            _ => false
        };

        /// <summary>含调用 / 分配 / await / lambda 的操作数不提升，避免改变可见调用次序或破坏不复制调用结果的契约。</summary>
        private static bool HasCallOrAllocation(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(node =>
                node is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.None }
                    or SemanticExpression.NewObject { Type: not TypeConstraint.ManagedValue }
                    or SemanticExpression.NewArray
                    or SemanticExpression.Await
                    or SemanticExpression.Lambda
                    or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] });
    }

    /// <summary>
    /// <c>rev</c> / <c>rev16</c> / <c>rev32</c> 是纯粹的字节换位。源码里基本是按字节拼的大端读：<c>(b[i] &lt;&lt; 8) | b[i + 1]</c> 被 clang 并成
    /// <c>ldrh w8, [p]; lsl w8, w8, #16; rev w8, w8</c>（blockdefenders ChapterCompletionList.Deserialize）。
    /// 操作数每个字节的来源都看得出时，按换位后的位置把字节重新拼起来；看不出时写成同义的 <c>BinaryPrimitives.ReverseEndianness</c>（rev）或掩码移位（rev16）。
    /// 只沿本块里单赋值的局部往回看，中间隔着调用或写就不再往回（数组元素可能变了）。
    /// </summary>
    private static class ByteOrderAlgebra
    {
        public static SemanticMethod Apply(SemanticMethod method, IMethodDeclarationLookup? methodLookup = null)
        {
            ArgumentNullException.ThrowIfNull(method);
            var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, methodLookup as IInstanceFieldLookup);
            var binaryPrimitives = new TypeKey(coreLib, "System.Buffers.Binary", "BinaryPrimitives");
            var supportsBinaryPrimitives = methodLookup?.DeclaresMethod(binaryPrimitives, "ReverseEndianness", isStatic: true, [null]) ?? true;
            return ApplyCore(method, binaryPrimitives, supportsBinaryPrimitives);
        }

        private static SemanticMethod ApplyCore(SemanticMethod method, TypeKey binaryPrimitives, bool supportsBinaryPrimitives)
        {
            var blocks = method.Blocks;
            if (!blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).Any(node => IsReversal(node) || node is SemanticExpression.Lambda))
            {
                return method;
            }

            var writes = new Dictionary<int, int>();
            foreach (var statement in blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    writes[target.Id] = writes.GetValueOrDefault(target.Id) + 1;
                }
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in blocks)
            {
                var known = new Dictionary<int, SemanticExpression>();
                var changed = false;
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                foreach (var statement in block.Statements)
                {
                    var next = SemanticExpressionMap.Map(
                        statement,
                        node => node switch
                        {
                            SemanticExpression.Lambda lambda => RewriteLambda(lambda, binaryPrimitives, supportsBinaryPrimitives),
                            _ when IsReversal(node) => Fold((SemanticExpression.RuntimeIntrinsic)node, known, binaryPrimitives, supportsBinaryPrimitives) ?? node,
                            _ => node
                        },
                        descendIntoLambdas: false);
                    changed |= !ReferenceEquals(next, statement);
                    statements.Add(next);
                    if (next is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                        && writes.GetValueOrDefault(local.Id) == 1
                        && IsPureOverBytes(value))
                    {
                        known[local.Id] = value;
                    }
                    else if (next is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var pure } || !AsyncStateMachineGraph.IsSideEffectFree(pure))
                    {
                        known.Clear();
                    }
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        }

        private static SemanticExpression.Lambda RewriteLambda(
            SemanticExpression.Lambda lambda,
            TypeKey binaryPrimitives,
            bool supportsBinaryPrimitives)
        {
            if (lambda.Graph is { } graph)
            {
                var nextGraph = ApplyCore(graph, binaryPrimitives, supportsBinaryPrimitives);
                return ReferenceEquals(nextGraph, graph) ? lambda : lambda with { Graph = nextGraph };
            }

            if (lambda.Body.IsDefaultOrEmpty)
            {
                return lambda;
            }

            var emptyKnown = new Dictionary<int, SemanticExpression>();
            var builder = lambda.Body.ToBuilder();
            var changed = false;
            for (var i = 0; i < builder.Count; i++)
            {
                var next = SemanticExpressionMap.Map(
                    builder[i],
                    node => node switch
                    {
                        SemanticExpression.Lambda inner => RewriteLambda(inner, binaryPrimitives, supportsBinaryPrimitives),
                        _ when IsReversal(node) => Fold((SemanticExpression.RuntimeIntrinsic)node, emptyKnown, binaryPrimitives, supportsBinaryPrimitives) ?? node,
                        _ => node
                    },
                    descendIntoLambdas: false);
                changed |= !ReferenceEquals(next, builder[i]);
                builder[i] = next;
            }

            return changed ? lambda with { Body = builder.ToImmutable() } : lambda;
        }

        private static bool IsReversal(SemanticExpression expression) =>
            expression is SemanticExpression.RuntimeIntrinsic { Name: "arm64.rev" or "arm64.rev16" or "arm64.rev32", Arguments: [{ Type: TypeConstraint.Integer { Width: 32 or 64 } }] };

        private static bool IsPureOverBytes(SemanticExpression value) =>
            value is SemanticExpression.ArrayElement
                or SemanticExpression.Binary { Operator: "<<" or "|" or "&" or ">>u" }
                or SemanticExpression.Local
                or SemanticExpression.Constant;

        private static SemanticExpression? Fold(
            SemanticExpression.RuntimeIntrinsic reversal,
            Dictionary<int, SemanticExpression> known,
            TypeKey binaryPrimitives,
            bool supportsBinaryPrimitives)
        {
            var operand = reversal.Arguments[0];
            var width = ((TypeConstraint.Integer)operand.Type).Width / 8;
            var result = new TypeConstraint.Integer(width * 8, Signedness.Signed, reversal.Evidence);
            if (Bytes(operand, width, known, 0) is { } bytes)
            {
                var reversed = new SemanticExpression?[width];
                var group = reversal.Name switch { "arm64.rev16" => 2, "arm64.rev32" => 4, _ => width };
                for (var at = 0; at < width; at++)
                {
                    reversed[at / group * group + group - 1 - at % group] = bytes[at];
                }

                return Assemble(reversed, result, reversal.Evidence);
            }

            if (reversal.Name != "arm64.rev")
            {
                return null;
            }

            if (supportsBinaryPrimitives)
            {
                return new SemanticExpression.Call(
                    new MethodKey(binaryPrimitives, "ReverseEndianness"),
                    "ReverseEndianness",
                    null,
                    [operand],
                    CallDispatch.Direct,
                    result,
                    reversal.Evidence);
            }

            return ReverseBytesFallback(operand, width, result, reversal.Evidence);
        }

        private static SemanticExpression? ReverseBytesFallback(
            SemanticExpression operand,
            int width,
            TypeConstraint.Integer result,
            Evidence.EvidenceSet evidence)
        {
            var unsignedType = new TypeConstraint.Integer(width * 8, Signedness.Unsigned, evidence);
            var unsignedOperand = operand.Type is TypeConstraint.Integer { Width: var opWidth, Signedness: Signedness.Unsigned } && opWidth == width * 8
                ? operand
                : new SemanticExpression.Unary("cast", operand, unsignedType, evidence);
            SemanticExpression? combined = null;
            var int32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
            for (var i = 0; i < width; i++)
            {
                var destShift = (width - 1 - i) * 8;
                SemanticExpression shifted = i == 0
                    ? unsignedOperand
                    : new SemanticExpression.Binary(">>u", unsignedOperand, new SemanticExpression.Constant(i * 8, int32, evidence), unsignedType, evidence);
                object byteMask = width == 8 ? 0xFFUL : 0xFFU;
                var isolated = i == width - 1
                    ? shifted
                    : new SemanticExpression.Binary("&", shifted, new SemanticExpression.Constant(byteMask, unsignedType, evidence), unsignedType, evidence);
                var placed = destShift == 0
                    ? isolated
                    : new SemanticExpression.Binary("<<", isolated, new SemanticExpression.Constant(destShift, int32, evidence), unsignedType, evidence);
                combined = combined is null
                    ? placed
                    : new SemanticExpression.Binary("|", combined, placed, unsignedType, evidence);
            }

            return combined is null
                ? null
                : new SemanticExpression.Unary("cast", combined, result, evidence);
        }

        /// <summary>值从低到高每个字节的来源：null 是 0。来源不是字节（元素宽于一字节、常量非零）就认不出。</summary>
        private static SemanticExpression?[]? Bytes(SemanticExpression value, int width, Dictionary<int, SemanticExpression> known, int depth)
        {
            if (depth > 16)
            {
                return null;
            }

            switch (value)
            {
                case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var raw) && raw == 0:
                    return new SemanticExpression?[width];
                case SemanticExpression.Unary { Operator: "zero_extend" or "cast" or "uint_convert", Operand: var inner }
                    when value.Type is TypeConstraint.Integer
                    && inner.Type is TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned }:
                    return Bytes(inner, width, known, depth + 1);
                case SemanticExpression.ArrayElement { Type: TypeConstraint.Integer { Width: 8 } } element:
                    var single = new SemanticExpression?[width];
                    single[0] = element;
                    return single;
                case SemanticExpression.Local local when known.TryGetValue(local.Id, out var defined):
                    return Bytes(defined, width, known, depth + 1);
                case SemanticExpression.Binary { Operator: "<<", Left: var left, Right: var count }
                    when SemanticConstants.TryInt64(count, out var bits) && bits >= 0 && bits % 8 == 0 && Bytes(left, width, known, depth + 1) is { } shifted:
                    var moved = new SemanticExpression?[width];
                    for (var at = 0; at + bits / 8 < width; at++)
                    {
                        moved[at + bits / 8] = shifted[at];
                    }

                    return moved;
                case SemanticExpression.Binary { Operator: "|", Left: var first, Right: var second }
                    when Bytes(first, width, known, depth + 1) is { } low && Bytes(second, width, known, depth + 1) is { } high:
                    var merged = new SemanticExpression?[width];
                    for (var at = 0; at < width; at++)
                    {
                        if (low[at] is not null && high[at] is not null)
                        {
                            return null;
                        }

                        merged[at] = low[at] ?? high[at];
                    }

                    return merged;
                default:
                    return null;
            }
        }

        private static SemanticExpression? Assemble(SemanticExpression?[] bytes, TypeConstraint.Integer type, Evidence.EvidenceSet evidence)
        {
            SemanticExpression? assembled = null;
            for (var at = bytes.Length - 1; at >= 0; at--)
            {
                if (bytes[at] is not { } piece)
                {
                    continue;
                }

                var positioned = at == 0
                    ? piece
                    : new SemanticExpression.Binary("<<", piece, new SemanticExpression.Constant((long)(at * 8), new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence), type, evidence);
                assembled = assembled is null
                    ? positioned
                    : new SemanticExpression.Binary("|", assembled, positioned, type, evidence);
            }

            return assembled;
        }
    }



    /// <summary>
    /// 编译器把「能否被常数 d 整除」降成乘逆元再循环右移的一次无符号比较（Granlund–Montgomery；Hacker's Delight 10-17）：
    /// <c>ror(n·inv + c, k) ≤ L</c>。d = 2^k·d₀，inv 是奇数 d₀ 在模 2^W 下的逆元。
    /// 例：<c>ror(n·0xCCCCCCCD + 429496728, 1) ≤ 429496728</c> 就是 <c>n % 10 == 0</c>（il2cpp 的 C++ 经 clang -O2）。
    ///
    /// 只靠模算术判，不认常数表：令 a = c·d₀（模 2^W），则 n·inv + c ≡ (n + a)·inv，被这次比较接受的 n 恰好是
    /// {(q·d − a) mod 2^W : 0 ≤ q ≤ L}。
    /// <list type="bullet">
    /// <item>有符号 n：a 是 d 的倍数，−a 是 ≥ −2^(W−1) 的最小倍数，L·d − a 是 ≤ 2^(W−1)−1 的最大倍数
    /// ——这个集合正好是全部 d 的倍数，写成 <c>n % d == 0</c>；</item>
    /// <item>无符号 n：a = 0，L = ⌊(2^W−1)/d⌋，写成 <c>(uint)n % d == 0</c>。</item>
    /// <item>a 偏离上面的规范值 k：接受的是 n + k 的那组倍数，写成 <c>(n + k) % d == 0</c>（ChainOffersManager 的 <c>(id + 1) % 5 != 0</c>）。</item>
    /// </list>
    /// 奇数 d 不需要循环右移（k = 0），乘加直接和 L 比，比较的无符号由比较对象 / 常数界的类型或一层同宽转换带着。
    /// 任一条对不上就不动。比较必须是无符号的（条件码 lo/ls/hi/hs 已把两侧标成无符号整数）。
    /// </summary>
    private static class ModularDivisibilityAlgebra
    {
        public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method)
        {
            ArgumentNullException.ThrowIfNull(method);
            var folded = 0;
            var result = SemanticExpressionMap.Map(method, expression =>
            {
                if (TryFold(expression) is { } replaced)
                {
                    folded++;
                    return replaced;
                }

                return expression;
            });
            return (folded == 0 ? method : result, folded);
        }

        private static SemanticExpression? TryFold(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } compare)
            {
                return null;
            }

            // 统一成 ror(…) 在左、常数在右。
            var (rotated, bound, op) = SemanticConstants.TryInt64(compare.Right, out var right)
                ? (compare.Left, right, compare.Operator)
                : SemanticConstants.TryInt64(compare.Left, out var left)
                    ? (compare.Right, left, Mirror(compare.Operator))
                    : (null, 0L, compare.Operator);
            SemanticExpression product;
            long rotation;
            TypeConstraint.Integer unsigned;
            if (rotated is not null
                && SameWidth(rotated) is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ror", Arguments: [var rotatedProduct, var amount] })
            {
                // 比较的无符号由比较带着：循环右移的结果自己只按寄存器定了宽（w / x），符号要看另一侧的常数界（条件码 lo / ls / hi / hs）。
                // 以前只认 ror 自己标成无符号，ror 按寄存器宽定型之后（计划 298）`n % 10 == 0` 一族全认不出来了（game_4 ViewMain.CheckTaskDot）。
                if (UnsignedOperand(rotated, compare) is not { } rotatedUnsigned
                    || !SemanticConstants.TryInt64(amount, out rotation)
                    || rotation <= 0)
                {
                    return null;
                }

                (product, unsigned) = (rotatedProduct, rotatedUnsigned.Type);
            }
            else if (rotated is not null && UnsignedOperand(rotated, compare) is { } plain)
            {
                // 奇数 d 不用循环右移（k = 0）：n·inv + c 直接和 L 比。
                (product, unsigned, rotation) = (plain.Value, plain.Type, 0);
            }
            else
            {
                return null;
            }

            var width = unsigned.Width;
            var modulus = (UInt128)1 << width;
            var mask = modulus - 1;
            var limit = (UInt128)(ulong)bound & mask;
            // ≤ L 是「能整除」；< L 等于 ≤ L−1；> L / ≥ L 是它的否定。
            bool divisible;
            switch (op)
            {
                case "<=":
                    divisible = true;
                    break;
                case "<":
                    if (limit == 0)
                    {
                        return null;
                    }

                    limit--;
                    divisible = true;
                    break;
                case ">":
                    divisible = false;
                    break;
                default:
                    if (limit == 0)
                    {
                        return null;
                    }

                    limit--;
                    divisible = false;
                    break;
            }

            if (rotation >= width
                || !TryProduct(product, out var operand, out var inverse, out var addend))
            {
                return null;
            }

            var inv = (UInt128)(ulong)inverse & mask;
            var c = (UInt128)(ulong)addend & mask;
            if ((inv & 1) == 0 || Inverse(inv, width) is not { } odd || odd == 1)
            {
                return null;
            }

            var d = odd << (int)rotation;
            if (d >= modulus || limit * d >= modulus)
            {
                return null;
            }

            var a = c * odd & mask;
            var half = modulus >> 1;
            // 有符号：接受的恰是 [−2^(W−1), 2^(W−1)−1] 里 d 的全部倍数，a 是 ≤ 2^(W−1) 的最大倍数、L·d − a 是 ≤ 2^(W−1)−1 的最大倍数；
            // a 偏离这个规范值 k（模 2^W）时比较的是 n + k：源码写的就是 (id + 1) % 5 != 0（n + k 照 2^W 回绕，与机器上的乘加是同一个集合）。
            // 无符号：a = 0、L = ⌊(2^W−1)/d⌋。无符号的界配上任意加数都对应某个 (n + a) % d == 0，偏移不能从界上得到佐证，只认 a = 0。
            // 两种界碰巧相同（d = 7）时先认无符号的零偏移。
            var canonical = half / d * d;
            var unsignedBound = limit == (modulus - 1) / d;
            var signedBound = limit * d == canonical + (half - 1) / d * d;
            bool signed;
            UInt128 shift;
            if (unsignedBound && a == 0)
            {
                (signed, shift) = (false, 0);
            }
            else if (signedBound)
            {
                (signed, shift) = (true, (a + modulus - canonical) & mask);
            }
            else
            {
                return null;
            }

            var evidence = compare.Evidence;
            var type = new TypeConstraint.Integer(width, signed ? Signedness.Signed : Signedness.Unsigned, evidence);
            // 无符号取模绝不能只改写操作数出现点 .Type（发射层查声明类型会擦除它，把 `int % uint` 静默提升为有符号 `long % long`！）。
            SemanticExpression typed = operand.Type is TypeConstraint.Integer existing
                && existing.Width == width
                && existing.Signedness == type.Signedness
                    ? operand
                    : operand is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var rawVal)
                        ? new SemanticExpression.Constant(
                            (signed, width) switch
                            {
                                (true, 32) => unchecked((int)rawVal),
                                (true, _) => rawVal,
                                (false, 32) => unchecked((uint)rawVal),
                                _ => unchecked((ulong)rawVal)
                            },
                            type,
                            constant.Evidence)
                        : new SemanticExpression.Unary("cast", operand, type, evidence);
            if (shift != 0)
            {
                var negative = shift >= half;
                var magnitude = negative ? modulus - shift : shift;
                object shiftLiteral = (signed, width) switch
                {
                    (true, 32) => unchecked((int)(uint)magnitude),
                    (true, _) => unchecked((long)(ulong)magnitude),
                    (false, 32) => (uint)magnitude,
                    _ => (ulong)magnitude
                };
                typed = new SemanticExpression.Binary(
                    negative ? "-" : "+",
                    typed,
                    new SemanticExpression.Constant(shiftLiteral, type, evidence),
                    type,
                    evidence);
            }

            object divisorLiteral = (signed, width) switch
            {
                (true, 32) => unchecked((int)(uint)d),
                (true, _) => unchecked((long)(ulong)d),
                (false, 32) => (uint)d,
                _ => (ulong)d
            };
            object zeroLiteral = (signed, width) switch
            {
                (true, 32) => 0,
                (true, _) => 0L,
                (false, 32) => 0U,
                _ => 0UL
            };
            var remainder = new SemanticExpression.Binary(
                "%",
                typed,
                new SemanticExpression.Constant(divisorLiteral, type, evidence),
                type,
                evidence);
            return new SemanticExpression.Binary(
                divisible ? "==" : "!=",
                remainder,
                new SemanticExpression.Constant(zeroLiteral, type, evidence),
                compare.Type,
                evidence);
        }

        /// <summary>
        /// 不带循环右移时比较对象本身：无符号比较（条件码 lo/ls/hi/hs 把比较对象或常数界标成无符号整数，或者外面包着一层同宽的无符号转换）
        /// 才是这个降法，有符号比较不收。
        /// </summary>
        private static (SemanticExpression Value, TypeConstraint.Integer Type)? UnsignedOperand(SemanticExpression value, SemanticExpression.Binary compare)
        {
            var bound = ReferenceEquals(value, compare.Left) ? compare.Right : compare.Left;
            var peeled = SameWidth(value);
            return value.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: 32 or 64 } own
                ? (peeled, own)
                : bound.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: 32 or 64 } other
                    && peeled.Type is TypeConstraint.Integer { Width: var width } && width == other.Width
                        ? (peeled, other)
                        : null;
        }

        /// <summary>剥掉不改宽度的转换（<c>(uint)(n * inv)</c>）：模 2^W 的乘加不受它影响。</summary>
        private static SemanticExpression SameWidth(SemanticExpression value)
        {
            while (value is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert", Operand: var inner }
                && inner.Type is TypeConstraint.Integer { Width: var from }
                && value.Type is TypeConstraint.Integer { Width: var to }
                && from == to)
            {
                value = inner;
            }

            return value;
        }

        /// <summary><c>n·inv + c</c>（加 0 时没有加法；乘、加两侧顺序不限；同宽转换透明）。</summary>
        private static bool TryProduct(SemanticExpression value, out SemanticExpression operand, out long inverse, out long addend)
        {
            operand = value;
            inverse = 0;
            addend = 0;
            value = SameWidth(value);
            var product = value;
            if (value is SemanticExpression.Binary { Operator: "+" } sum)
            {
                if (SemanticConstants.TryInt64(sum.Right, out addend))
                {
                    product = sum.Left;
                }
                else if (SemanticConstants.TryInt64(sum.Left, out addend))
                {
                    product = sum.Right;
                }
                else
                {
                    return false;
                }
            }

            if (SameWidth(product) is not SemanticExpression.Binary { Operator: "*" } multiply)
            {
                return false;
            }

            if (SemanticConstants.TryInt64(multiply.Right, out inverse))
            {
                operand = multiply.Left;
                return true;
            }

            if (SemanticConstants.TryInt64(multiply.Left, out inverse))
            {
                operand = multiply.Right;
                return true;
            }

            return false;
        }

        /// <summary>奇数在模 2^width 下的逆元（牛顿迭代，每步正确位数翻倍）。</summary>
        private static UInt128? Inverse(UInt128 value, int width)
        {
            var mask = ((UInt128)1 << width) - 1;
            var x = value;
            for (var step = 0; step < 7; step++)
            {
                x = x * (2 - value * x) & mask;
            }

            return (value * x & mask) == 1 ? x : null;
        }

        private static string Mirror(string op) => op switch
        {
            "<" => ">",
            "<=" => ">=",
            ">" => "<",
            _ => "<="
        };
    }



    /// <summary>
    /// 编译器的标量替换（SROA）把一颗值类型的 φ 拆成每个叶子字段一个 φ：每条来路给一组标量局部赋值——要么都取自同一颗值的叶子，要么全是 0——
    /// 汇合之后再一个叶子一个叶子地写满一颗同类型的值类型局部（Newtonsoft JsonWriter.WriteValue：`value == null ? (Guid?)null : (Guid)value`
    /// 拆成 hasValue、_a…_k 十二个 φ，输出成十二句私有字段读和 `hasValue ? (Guid?)new Guid(a, …, k) : default`）。
    /// 这里做它的逆变换：每条来路上补一句整值局部 <c>w = 那颗值</c> / <c>w = default</c>，汇合处那串逐叶子写换成 <c>目标 = w</c>；
    /// 只为这串写服务的分量局部随后没人读，由死局部消除删掉。
    /// <para>
    /// 判据只用定义—使用与 metadata 布局：逐叶子写正好写满目标类型的全部叶子（值类型字段往下展开，基元 / 枚举 / 引用是叶子）；
    /// 每个叶子的值经只赋值一次、只用一次的拷贝回到一个在同几块里各赋值一次的局部；那几块里各叶子的值要么都是 0，要么是同一颗值上读的同一条叶子路径
    /// （被收成取值器的读按它读的字段算，<see cref="SemanticExpression.Call.InlinedField"/>）。
    /// </para>
    /// </summary>
    private static class StructFieldPhiReassembler
    {
        private const int MaximumDepth = 4;

        public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
        {
            ArgumentNullException.ThrowIfNull(method);
            if (lookup is null)
            {
                return (method, 0);
            }

            var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
            var definitions = new Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>>();
            var uses = new Dictionary<int, int>();
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var target = statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign ? local : null;
                    if (target is not null)
                    {
                        if (!definitions.TryGetValue(target.Id, out var list))
                        {
                            definitions[target.Id] = list = [];
                        }

                        list.Add((block.Id, index, ((SemanticStatement.Assign)statement).Value));
                    }

                    foreach (var node in SemanticExpressionWalk.All(statement))
                    {
                        if (node is SemanticExpression.Local used && !ReferenceEquals(used, target))
                        {
                            uses[used.Id] = uses.GetValueOrDefault(used.Id) + 1;
                        }
                    }
                }
            }

            var constructors = lookup as ITrivialConstructorLookup;
            var assignedParameters = new HashSet<int>();
            foreach (var block in method.Blocks)
            {
                foreach (var stmt in block.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Parameter assignedParam })
                    {
                        assignedParameters.Add(assignedParam.Index);
                    }
                }
            }

            var context = method.Method.DeclaringType;
            var inserts = new Dictionary<int, List<(int Before, SemanticStatement Statement)>>();
            var replaced = new Dictionary<int, List<(int Start, int Count, SemanticStatement Statement)>>();
            var claimed = new HashSet<int>();
            var packed = new Dictionary<SemanticExpression, SemanticExpression.Local>(ReferenceEqualityComparer.Instance);
            // 两格本来就是同一颗局部的两格（见 CarriedWhole）：直接换成那颗局部，不必每臂补整值赋值。
            var packedCarried = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
            var nextLocal = -1;
            var folded = 0;

            // 计划成了：每条来路补一句整值赋值，返回那颗整值局部。
            SemanticExpression.Local? Reassemble(TypeConstraint wholeType, List<(ImmutableArray<string> Path, SemanticExpression Value)> writes, EvidenceSet evidence)
            {
                if (wholeType is not TypeConstraint.ManagedValue { Type: { } type }
                    || !Covers(type, [.. writes.Select(write => write.Path)], lookup, context, 0)
                    || Plan(type, writes, definitions, uses, claimed, assignedParameters, lookup, context, pointerSize) is not { } plan)
                {
                    return null;
                }

                if (nextLocal < 0)
                {
                    nextLocal = method.Blocks
                        .SelectMany(item => item.Statements)
                        .SelectMany(SemanticExpressionWalk.All)
                        .OfType<SemanticExpression.Local>()
                        .Select(local => local.Id)
                        .DefaultIfEmpty(0)
                        .Max() + 1;
                }

                var whole = new SemanticExpression.Local(nextLocal++, null, wholeType, evidence);
                foreach (var (arm, before, source) in plan)
                {
                    if (!inserts.TryGetValue(arm, out var list))
                    {
                        inserts[arm] = list = [];
                    }

                    list.Add((before, new SemanticStatement.Assign(
                        whole,
                        source ?? new SemanticExpression.RuntimeIntrinsic("Default", [], wholeType, evidence),
                        evidence)));
                }

                folded++;
                return whole;
            }

            foreach (var block in method.Blocks)
            {
                for (var start = 0; start < block.Statements.Length; start++)
                {
                    // 汇合处逐叶子写满一颗值类型局部。
                    if (Run(block.Statements, start, constructors, lookup, context) is var (root, statementCount, writes)
                        && Reassemble(root.Type, writes, block.Statements[start].Evidence) is { } whole)
                    {
                        if (!replaced.TryGetValue(block.Id, out var runs))
                        {
                            replaced[block.Id] = runs = [];
                        }

                        runs.Add((start, statementCount, new SemanticStatement.Assign(root, whole, block.Statements[start].Evidence)));
                        start += statementCount - 1;
                        continue;
                    }

                    // 9–16 字节的 Nullable 经两个通用寄存器汇合，汇合处按两寄存器打包：`hasValue ? new T?(value) : default`。
                    foreach (var node in SemanticExpressionWalk.All(block.Statements[start]))
                    {
                        if (PackedNullable(node) is not var (hasValue, value))
                        {
                            continue;
                        }

                        if (CarriedWhole(hasValue, value, definitions, lookup, context) is { } carried)
                        {
                            packedCarried[node] = carried;
                            folded++;
                        }
                        else if (Reassemble(node.Type, [([NullableHasValue], hasValue), ([NullableValue], value)], node.Evidence) is { } packedWhole)
                        {
                            packed[node] = packedWhole;
                        }
                    }
                }
            }

            if (folded == 0)
            {
                return (method, 0);
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                if (!inserts.ContainsKey(block.Id) && !replaced.ContainsKey(block.Id)
                    && (packed.Count + packedCarried.Count == 0
                        || !block.Statements.SelectMany(SemanticExpressionWalk.All).Any(node => packed.ContainsKey(node) || packedCarried.ContainsKey(node))))
                {
                    continue;
                }

                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 2);
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    foreach (var (_, statement) in inserts.GetValueOrDefault(block.Id)?.Where(item => item.Before == index) ?? [])
                    {
                        statements.Add(statement);
                    }

                    if (replaced.GetValueOrDefault(block.Id)?.FirstOrDefault(run => run.Start == index) is { Statement: { } single } run)
                    {
                        statements.Add(single);
                        index += run.Count - 1;
                        continue;
                    }

                    statements.Add(packed.Count + packedCarried.Count == 0
                        ? block.Statements[index]
                        : SemanticExpressionRewrite.Statement(
                            block.Statements[index],
                            node => packed.TryGetValue(node, out var whole) ? whole : packedCarried.TryGetValue(node, out var carried) ? carried : node));
                }

                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }

            return (
                DeadLocalElimination.Apply(SemanticReachability.KeepReachable(method, rewritten)).Method,
                folded);
        }

        /// <summary>
        /// 从 <paramref name="start"/> 起连着几句写同一颗值类型局部的字段（含已折回的平凡内联 setter，如 <c>t.set_mode(v)</c>）：
        /// 返回那颗局部、消费的语句条数，以及展开后的叶子路径与右值（右值为平凡值类型构造如 <c>new Color(r, g, b, a)</c> 时按构造字段展开成叶子）。
        /// </summary>
        private static (SemanticExpression.Local Root, int StatementCount, List<(ImmutableArray<string> Path, SemanticExpression Value)> Writes)? Run(
            ImmutableArray<SemanticStatement> statements,
            int start,
            ITrivialConstructorLookup? constructors,
            IInstanceFieldLookup lookup,
            TypeKey context)
        {
            SemanticExpression.Local? root = null;
            var writes = new List<(ImmutableArray<string> Path, SemanticExpression Value)>();
            var statementCount = 0;
            for (var index = start; index < statements.Length; index++)
            {
                if (!TryFieldWrite(statements[index], out var owner, out var path, out var value)
                    || owner is not SemanticExpression.Local local
                    || root is not null && local.Id != root.Id)
                {
                    break;
                }

                root ??= local;
                statementCount++;
                ExpandWriteValue(path, value, writes, constructors, lookup, context, depth: 0);
            }

            return root is null || statementCount < 2 ? null : (root, statementCount, writes);
        }

        private static bool TryFieldWrite(
            SemanticStatement statement,
            out SemanticExpression owner,
            out ImmutableArray<string> path,
            out SemanticExpression value)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var assigned }
                && FieldPath(target) is var (fieldOwner, fieldPath))
            {
                owner = fieldOwner;
                path = fieldPath;
                value = assigned;
                return true;
            }

            if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        InlinedAccessor: InlinedAccessorKind.Setter,
                        InlinedField: { Name: var setterField },
                        Receiver: { } receiver,
                        Arguments: [var setterValue]
                    }
                })
            {
                if (FieldPath(receiver) is var (nestedOwner, nestedPath))
                {
                    owner = nestedOwner;
                    path = nestedPath.Add(setterField);
                    value = setterValue;
                    return true;
                }

                owner = receiver;
                path = [setterField];
                value = setterValue;
                return true;
            }

            owner = null!;
            path = default;
            value = null!;
            return false;
        }

        private static void ExpandWriteValue(
            ImmutableArray<string> path,
            SemanticExpression value,
            List<(ImmutableArray<string> Path, SemanticExpression Value)> writes,
            ITrivialConstructorLookup? constructors,
            IInstanceFieldLookup lookup,
            TypeKey context,
            int depth)
        {
            if (depth < 2
                && value is SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue { Type: var createdType }, Arguments: { IsDefaultOrEmpty: false } args, Members.IsDefaultOrEmpty: true }
                && constructors?.TrivialConstructorFields(createdType, args.Length) is { IsDefaultOrEmpty: false } ctorFields
                && ctorFields.Length == args.Length)
            {
                for (var i = 0; i < args.Length; i++)
                {
                    ExpandWriteValue(path.Add(ctorFields[i].Name), args[i], writes, constructors, lookup, context, depth + 1);
                }

                return;
            }

            writes.Add((path, value));
        }

        /// <summary>字段访问链：最里面的接收者和由外到内排好的字段名。被收成取值器的读（<c>s.GetValueOrDefault()</c>）按它读的字段算。</summary>
        private static (SemanticExpression Owner, ImmutableArray<string> Path)? FieldPath(SemanticExpression expression)
        {
            var names = new List<string>();
            var current = expression;
            for (var depth = 0; depth <= MaximumDepth; depth++)
            {
                switch (current)
                {
                    case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.Name: var name }:
                        names.Add(name);
                        current = receiver;
                        continue;
                    case SemanticExpression.Call
                    {
                        InlinedAccessor: InlinedAccessorKind.Getter,
                        InlinedField: { Name: var read },
                        Receiver: { } owner,
                        Arguments.IsDefaultOrEmpty: true
                    }:
                        names.Add(read);
                        current = owner;
                        continue;
                }

                break;
            }

            if (names.Count == 0)
            {
                return null;
            }

            names.Reverse();
            return (current, [.. names]);
        }

        /// <summary>
        /// 寄存器对里的一条 lane（<c>load.compound_part(v, k)</c>，lane 宽取它自己的整数宽度）正好是 v 的类型在 [k·宽, (k+1)·宽) 上的一个同宽字段：
        /// 按那个字段读（Nullable&lt;double&gt; 在 x0:x1 里，lane 1 就是 value）。字节对不上一个字段就不认。
        /// </summary>
        private static (SemanticExpression Owner, ImmutableArray<string> Path)? LanePath(SemanticExpression expression, IInstanceFieldLookup lookup, TypeKey context, int pointerSize = 8)
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [{ Type: TypeConstraint.ManagedValue { Type: { } owner } } value, var lane],
                    Type: TypeConstraint.Integer { Width: 64 }
                }
                || !SemanticConstants.TryInt64(lane, out var index)
                || index is < 0 or > 1
                || lookup.ValueTypeInstanceFields(owner, context) is not { IsDefaultOrEmpty: false } fields
                || fields.FirstOrDefault(field => field.Offset == index * (long)pointerSize) is not { } field
                || fields.Any(other => !ReferenceEquals(other, field) && other.Offset == field.Offset)
                || FieldWidth(field.Type, lookup, context) != pointerSize)
            {
                return null;
            }

            return (value, [field.Key.Name]);
        }

        /// <summary>
        /// 这几条访问路径正好盖住这个值类型的全部字段、互不重叠：每个字段要么整颗写（路径到它为止），要么它是结构体、子字段被这几条路径同样盖满。
        /// 量不到布局（字段表不全、枚举）不算。
        /// </summary>
        private static bool Covers(TypeKey type, List<ImmutableArray<string>> paths, IInstanceFieldLookup lookup, TypeKey context, int depth)
        {
            if (depth > MaximumDepth
                || paths.Count == 0
                || paths.Any(path => path.IsEmpty)
                || lookup.ValueTypeInstanceFields(type, context) is not { IsDefaultOrEmpty: false } fields
                || fields.Any(field => field.Key.Name == "value__")
                || paths.Any(path => !fields.Any(field => field.Key.Name == path[0])))
            {
                return false;
            }

            // 显式布局的联合：叠在别的字段上的成员（Decimal 的 ulomidLE 叠在 lo、mid 上）没人写不要紧，它的字节都被写到的字段盖住就行。
            var coveredBytes = new List<(long Start, long End)>();
            var unwritten = new List<ValueTypeField>();
            foreach (var field in fields)
            {
                var group = paths.Where(path => path[0] == field.Key.Name).ToList();
                if (group.Count == 0)
                {
                    unwritten.Add(field);
                    continue;
                }

                if (group is not [{ Length: 1 }]
                    && (group.Any(path => path.Length == 1)
                        || field.Type is not TypeConstraint.ManagedValue { Type: { } nested } managed
                        || IndirectResultAbi.IsPrimitive(managed)
                        || !Covers(nested, [.. group.Select(path => path[1..])], lookup, context, depth + 1)))
                {
                    return false;
                }

                if (FieldWidth(field.Type, lookup, context) is not { } width)
                {
                    return false;
                }

                coveredBytes.Add((field.Offset, field.Offset + width));
            }

            return unwritten.All(field =>
                FieldWidth(field.Type, lookup, context) is { } width
                && Enumerable.Range(field.Offset, (int)width).All(at => coveredBytes.Exists(range => range.Start <= at && at < range.End)));
        }

        private static long? FieldWidth(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) =>
            type is TypeConstraint.ManagedValue { Type: var key }
                ? lookup.UnboxedInstanceSize(key, context)
                : UnifiedMemoryFacts.Width(type);

        /// <summary>
        /// 每个叶子写的值回到一个 φ 局部（直接是分量 φ，或经字段/内联取值器读自一个承载整颗结构体的 φ，允许同个结构体 φ 被本串的多个叶子共享）；
        /// 这些 φ 局部在同几块里各赋值一次，每块里的值要么全是 0，要么是同一颗稳定源值（单赋值局部或未被重赋值的形参）上的这条叶子路径。
        /// 给出每块的插入位置（第一处 φ 赋值之前）和那颗值（全 0 时为 null）。
        /// </summary>
        private static List<(int Block, int Before, SemanticExpression? Source)>? Plan(
            TypeKey type,
            List<(ImmutableArray<string> Path, SemanticExpression Value)> writes,
            Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> definitions,
            Dictionary<int, int> uses,
            HashSet<int> claimed,
            HashSet<int> assignedParameters,
            IInstanceFieldLookup lookup,
            TypeKey context,
            int pointerSize = 8)
        {
            var bindings = new List<(int PhiId, ImmutableArray<string> SuffixPath)>(writes.Count);
            var phiUsesInRun = new Dictionary<int, int>();
            foreach (var (_, value) in writes)
            {
                if (Phi(value, definitions, uses, allowMultiUse: false) is { } directPhi
                    && !claimed.Contains(directPhi))
                {
                    bindings.Add((directPhi, []));
                    phiUsesInRun[directPhi] = phiUsesInRun.GetValueOrDefault(directPhi) + 1;
                    continue;
                }

                if (FieldPath(value) is var (ownerExpr, suffixPath)
                    && Phi(ownerExpr, definitions, uses, allowMultiUse: true) is { } carrierPhi
                    && !claimed.Contains(carrierPhi))
                {
                    bindings.Add((carrierPhi, suffixPath));
                    phiUsesInRun[carrierPhi] = phiUsesInRun.GetValueOrDefault(carrierPhi) + 1;
                    continue;
                }

                return null;
            }

            // 每个非共享分量 φ 不能同时给两个不同字段用；共享的结构体承载 φ 必须所有使用都在当前这串重组里（或者至少能被安全替换）。
            var distinctPhis = bindings.Select(item => item.PhiId).Distinct().ToList();
            foreach (var (phiId, suffix) in bindings)
            {
                if (suffix.IsEmpty && phiUsesInRun[phiId] != 1)
                {
                    return null;
                }
            }

            var arms = definitions[distinctPhis[0]].Select(definition => definition.Block).ToList();
            if (arms.Distinct().Count() != arms.Count
                || distinctPhis.Any(phi => !definitions[phi].Select(definition => definition.Block).OrderBy(id => id).SequenceEqual(arms.OrderBy(id => id))))
            {
                return null;
            }

            var plan = new List<(int Block, int Before, SemanticExpression? Source)>();
            foreach (var arm in arms)
            {
                SemanticExpression? source = null;
                var zero = 0;
                var first = int.MaxValue;
                for (var index = 0; index < writes.Count; index++)
                {
                    var (phiId, suffixPath) = bindings[index];
                    var definition = definitions[phiId].Single(item => item.Block == arm);
                    first = Math.Min(first, definition.Index);
                    var value = Through(definition.Value, definitions, uses);
                    if (IsZero(value))
                    {
                        zero++;
                        continue;
                    }

                    SemanticExpression owner;
                    ImmutableArray<string> path;
                    if (suffixPath.IsEmpty)
                    {
                        if ((FieldPath(value) ?? LanePath(value, lookup, context, pointerSize)) is not var (directOwner, directPath))
                        {
                            return null;
                        }

                        owner = directOwner;
                        path = directPath;
                    }
                    else
                    {
                        if (FieldPath(value) is var (innerOwner, innerPath))
                        {
                            owner = innerOwner;
                            path = innerPath.AddRange(suffixPath);
                        }
                        else
                        {
                            owner = value;
                            path = suffixPath;
                        }
                    }

                    if (!SoleFieldTrimmed(type, path, lookup, context).SequenceEqual(SoleFieldTrimmed(type, writes[index].Path, lookup, context))
                        || !IsStable(owner, definitions, assignedParameters)
                        || source is not null && !StructuralEquality.Equal(owner, source))
                    {
                        return null;
                    }

                    source = owner;
                }

                if (zero != 0 && zero != writes.Count)
                {
                    return null;
                }

                plan.Add((arm, first, zero == writes.Count ? null : source));
            }

            // 至少一路是那颗值本身：全 0 的几路合不成「哪一颗值」。
            if (plan.All(item => item.Source is null))
            {
                return null;
            }

            claimed.UnionWith(distinctPhis);
            return plan;
        }

        private const string NullableHasValue = "hasValue";

        private const string NullableValue = "value";

        /// <summary>
        /// 两寄存器打包的 Nullable：<c>cselect(truncate x1, new T?(truncate x2), default)</c>（9–16 字节的 Nullable 按 AAPCS64 走 x0:x1，低寄存器最低字节是 hasValue、
        /// 高寄存器整格是 value，见 IntegerAggregateArgumentPacking）。给出 hasValue、value 两个分量（窄化去掉：两臂写进寄存器的就是那个字段的值）。
        /// </summary>
        private static (SemanticExpression HasValue, SemanticExpression Value)? PackedNullable(SemanticExpression node) =>
            node is SemanticExpression.RuntimeIntrinsic
            {
                Name: "cselect",
                Arguments: [var present, SemanticExpression.NewObject { Arguments: [var wrapped], Members.IsDefaultOrEmpty: true } created, SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true }],
                Type: TypeConstraint.ManagedValue { Type: { } nullable }
            }
            && TypeKey.SameDefinition(created.ObjectType, nullable)
                ? (Narrowed(present), Narrowed(wrapped))
                : null;

        /// <summary>
        /// 打包的两格本来就是同一颗 Nullable 局部 W 的两格：hasValue 那格是 <c>W.hasValue</c>，值那格是一个汇合局部，它的每处赋值要么是 <c>W</c> 的值字段
        /// （<c>W.GetValueOrDefault().Ticks</c>，独占整颗的唯一字段可以多读一层），要么是 0、且同一块里在它之前 W 被赋成 default。W 自己的每处赋值都与值那格的某处赋值
        /// 同块、在它之前（之后到汇合不再改 W）。那每条路上值那格都等于 W 的值字段，<c>hasValue ? new T?(value) : default</c> 就是 W
        /// （Newtonsoft JValue.WriteToAsync：`(_value != null) ? (TimeSpan?)_value : null` 留成 `value2.HasValue ? truncate(ticks) : default`）。
        /// </summary>
        private static SemanticExpression? CarriedWhole(
            SemanticExpression hasValue,
            SemanticExpression value,
            Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> definitions,
            IInstanceFieldLookup lookup,
            TypeKey context)
        {
            if (FieldPath(hasValue) is not (SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } nullable } } whole, [NullableHasValue])
                || value is not SemanticExpression.Local carrier
                || !definitions.TryGetValue(whole.Id, out var wholeDefinitions)
                || !definitions.TryGetValue(carrier.Id, out var carrierDefinitions)
                || wholeDefinitions.Count != carrierDefinitions.Count)
            {
                return null;
            }

            foreach (var (block, index, assigned) in carrierDefinitions)
            {
                // W 在这一块里、这次赋值之前的最后一处赋值；块里这次赋值之后不能再改 W。
                var before = wholeDefinitions.Where(item => item.Block == block && item.Index < index).OrderBy(item => item.Index).LastOrDefault();
                if (before.Value is null || wholeDefinitions.Any(item => item.Block == block && item.Index > index))
                {
                    return null;
                }

                if (SemanticConstants.TryInt64(assigned, out var bits) && bits == 0)
                {
                    if (!IsZero(before.Value))
                    {
                        return null;
                    }

                    continue;
                }

                if (FieldPath(assigned) is not (SemanticExpression.Local { Id: var owner }, var path)
                    || owner != whole.Id
                    || path.IsEmpty
                    || path[0] != NullableValue
                    || SoleFieldTrimmed(nullable, path, lookup, context) is not [NullableValue])
                {
                    return null;
                }
            }

            return whole;
        }

        private static SemanticExpression Narrowed(SemanticExpression value) =>
            value is SemanticExpression.Unary { Operator: "truncate", Operand: var operand } ? operand : value;

        /// <summary>
        /// 去掉路径末尾「独占整颗值的唯一字段」那几步：TimeSpan 只有 _ticks、DateTime 只有 _dateData，它们的字节就是整颗值的字节，
        /// <c>value._ticks</c> 与 <c>value</c> 是同一段。
        /// </summary>
        private static ImmutableArray<string> SoleFieldTrimmed(TypeKey root, ImmutableArray<string> path, IInstanceFieldLookup lookup, TypeKey context)
        {
            var owners = new List<TypeKey?> { root };
            var current = (TypeKey?)root;
            foreach (var name in path)
            {
                current = current is { } owner
                    && lookup.ValueTypeInstanceFields(owner, context) is { IsDefaultOrEmpty: false } fields
                    && fields.FirstOrDefault(field => field.Key.Name == name) is { Type: TypeConstraint.ManagedValue { Type: var next } }
                        ? next
                        : null;
                owners.Add(current);
            }

            var length = path.Length;
            while (length > 1
                && owners[length - 1] is { } parent
                && lookup.ValueTypeInstanceFields(parent, context) is [{ Offset: 0 } only]
                && only.Key.Name == path[length - 1]
                && FieldWidth(only.Type, lookup, context) is { } width
                && lookup.UnboxedInstanceSize(parent, context) == width)
            {
                length--;
            }

            return path[..length];
        }

        /// <summary>经只赋值一次的局部拷贝往回走，到在好几块里各赋值一次的那个 φ 局部。</summary>
        private static int? Phi(
            SemanticExpression value,
            Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> definitions,
            Dictionary<int, int> uses,
            bool allowMultiUse = false)
        {
            for (var depth = 0; depth <= MaximumDepth; depth++)
            {
                if (value is not SemanticExpression.Local { Id: var id }
                    || !definitions.TryGetValue(id, out var assigned))
                {
                    return null;
                }

                if (assigned.Count > 1)
                {
                    if (!allowMultiUse && uses.GetValueOrDefault(id) != 1)
                    {
                        return null;
                    }

                    return id;
                }

                if (uses.GetValueOrDefault(id) != 1)
                {
                    return null;
                }

                value = assigned[0].Value;
            }

            return null;
        }

        /// <summary>φ 局部在一块里赋的值：经只赋值一次、只用一次的局部往回看穿（分量先读进一个局部再抄进 φ）。</summary>
        private static SemanticExpression Through(
            SemanticExpression value,
            Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> definitions,
            Dictionary<int, int> uses)
        {
            for (var depth = 0; depth <= MaximumDepth
                && value is SemanticExpression.Local { Id: var id }
                && uses.GetValueOrDefault(id) == 1
                && definitions.TryGetValue(id, out var assigned)
                && assigned.Count == 1; depth++)
            {
                value = assigned[0].Value;
            }

            return value;
        }

        /// <summary>那颗值在补的那句整值赋值处还是读叶子时的值：只赋值一次的局部，或方法体内未被重赋值的形参。</summary>
        private static bool IsStable(
            SemanticExpression owner,
            Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> definitions,
            HashSet<int> assignedParameters) =>
            owner is SemanticExpression.Local { Id: var id } && definitions.TryGetValue(id, out var assigned) && assigned.Count == 1
            || owner is SemanticExpression.Parameter { Index: >= 0 } parameter && !assignedParameters.Contains(parameter.Index);

        private static bool IsZero(SemanticExpression value) =>
            SemanticConstants.TryInt64(value, out var number) && number == 0
            || value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true };
    }
}
