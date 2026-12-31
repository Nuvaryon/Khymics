using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using System.Collections.Immutable;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class FrameAndByteIntervalLattice
{
    public static SemanticMethod LowerSinCosOutPointers(SemanticMethod method) =>
        SinCosOutPointerLowerer.Apply(method);

    public static (SemanticMethod Method, int Folded) FoldSinCosOutCalls(
        SemanticMethod method,
        bool dropResolvedCalls = true) =>
        SinCosOutCallReducer.Apply(method, dropResolvedCalls);

    /// <summary>
    /// libc 的 <c>sincosf(x, &amp;s, &amp;c)</c> 就是两次写：往第一个指针写 sin(x)，往第二个写 cos(x)（clang 把相邻的 Mathf.Sin / Mathf.Cos 合成了这一次调用）。
    /// 趁地址还是地址，把调用换成这两次写，之后就和源码里的 <c>c = Mathf.Cos(x); s = Mathf.Sin(x);</c> 没有区别：
    /// 帧恢复给两格定型，宽读按字段拆，字段折叠认字段，指针指向哪里（帧上的标量、结构体字段、数组元素）都不用再逐个形状去认。
    /// </summary>
    private static class SinCosOutPointerLowerer
    {
        private static readonly TypeKey Math = new("mscorlib.dll", "System", "Math");
        private static readonly TypeKey MathF = new("mscorlib.dll", "System", "MathF");

        public static SemanticMethod Apply(SemanticMethod method)
        {
            ArgumentNullException.ThrowIfNull(method);
            if (!method.Blocks.Any(block => block.Statements.Any(statement => IsSinCos(statement) is not null)))
            {
                return method;
            }

            var coreLib = SemanticLayoutHelper.CoreLibAssembly(method);
            var pointerBits = SemanticLayoutHelper.ResolvePointerSize(method) * 8;
            var mathKey = new TypeKey(coreLib, "System", "Math");
            var mathFKey = new TypeKey(coreLib, "System", "MathF");
            var definitions = SemanticDefinitions.Collect(method);
            var mentions = method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .GroupBy(local => local.Id)
                .ToDictionary(group => group.Key, group => group.Count());
            var next = mentions.Keys.DefaultIfEmpty(0).Max() + 1;
            var changed = false;
            var blocks = method.Blocks.Select(block =>
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                foreach (var statement in block.Statements)
                {
                    // 结果还有人用就不是这个函数（它没有返回值）：target 在 All 里也算一次。
                    if (IsSinCos(statement) is { } call
                        && (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } || mentions.GetValueOrDefault(target.Id) == 1)
                        && Operands(call, definitions) is var (sine, cosine, angle))
                    {
                        var isDouble = call.Name == "call.sincos";
                        var bits = isDouble ? 64 : 32;
                        var width = isDouble ? 8 : 4;
                        var mathType = isDouble ? mathKey : mathFKey;
                        var evidence = statement.Evidence;
                        if (angle is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant))
                        {
                            var bound = new SemanticExpression.Local(next++, null, new TypeConstraint.Float(bits, evidence), evidence);
                            statements.Add(new SemanticStatement.Assign(bound, angle, evidence));
                            angle = bound;
                        }

                        foreach (var (name, pointer) in new[] { ("Cos", cosine), ("Sin", sine) })
                        {
                            var value = new SemanticExpression.Local(next++, null, new TypeConstraint.Float(bits, evidence), evidence);
                            statements.Add(new SemanticStatement.Assign(
                                value,
                                new SemanticExpression.Call(new MethodKey(mathType, name), name, null, [angle], CallDispatch.Direct, value.Type, evidence),
                                evidence));
                            // 把指针规整为 (帧基局部, 常量位移)，与常规 store.unknown(v, sp, off) 同形，
                            // 让 StackSlotForwarding / FrameVariableRecovery 直接看见相邻的两个槽。
                            ImmutableArray<SemanticExpression> storeArgs =
                                FrameAddresses.TryFlatten(pointer, definitions, null, chaseLoads: false, out var ptrRoot, out var ptrOffset)
                                    ? ptrOffset == 0
                                        ? [value, ptrRoot]
                                        : [value, ptrRoot, new SemanticExpression.Constant(ptrOffset, new TypeConstraint.Integer(pointerBits, Signedness.Signed, evidence), evidence)]
                                    : [value, pointer];
                            statements.Add(new SemanticStatement.StoreIntrinsic("store.unknown", storeArgs, evidence) { AccessWidth = width });
                        }

                        changed = true;
                        continue;
                    }

                    statements.Add(statement);
                }

                return block with { Statements = statements.ToImmutable() };
            }).ToList();
            return changed ? SemanticReachability.WithBlocks(method, blocks) : method;
        }

        private static SemanticExpression.RuntimeIntrinsic? IsSinCos(SemanticStatement statement) =>
            statement switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.sincos" or "call.sincosf" } call } => call,
                SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.sincos" or "call.sincosf" } call } => call,
                _ => null
            };

        /// <summary>实参表按调用约定列着活的寄存器：整数类的前两个是 x0、x1，浮点类的第一个是 s0。</summary>
        private static (SemanticExpression Sine, SemanticExpression Cosine, SemanticExpression Angle)? Operands(
            SemanticExpression.RuntimeIntrinsic call,
            IReadOnlyDictionary<int, SemanticExpression> definitions)
        {
            var angle = call.Arguments.FirstOrDefault(argument => IsFloat(argument, definitions));
            var pointers = call.Arguments.Where(argument => !IsFloat(argument, definitions)).ToList();
            return angle is null || pointers.Count < 2 ? null : (pointers[0], pointers[1], angle);
        }

        private static bool IsFloat(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
            expression.Type is TypeConstraint.Float
            || expression is SemanticExpression.Local { PreferredName: ['v', >= '0' and <= '9', ..] }
            || SemanticDefinitions.Deref(expression, definitions).Type is TypeConstraint.Float;
    }



    /// <summary>
    /// 把 libc <c>sincosf</c> 收成 <c>MathF.Cos</c> / <c>MathF.Sin</c>。
    ///
    /// il2cpp / Unity 的 <c>Mathf.Cos</c>+<c>Sin</c> 常编成一次
    /// <c>sincosf(x, &amp;sin, &amp;cos)</c>。helper 对上时是 <c>call.sincosf</c>，
    /// 对不上时是 <c>call.unknown(sp+12, sp+8, angle)</c>，随后
    /// <c>load.compound(sp, 8)</c> 两路就是 cos、sin。整段被当成标量用时低 32 位是 cos。
    /// 源码里没有这次调用。
    /// 低地址是 cos、高地址是 sin——和 ARM64 上 <c>x0=sin, x1=cos</c> 的实参顺序一致。
    /// </summary>
    private static class SinCosOutCallReducer
    {
        public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method, bool dropResolvedCalls = true)
        {
            ArgumentNullException.ThrowIfNull(method);
            var coreLib = SemanticLayoutHelper.CoreLibAssembly(method);
            var mathF = new TypeKey(coreLib, "System", "MathF");
            var unityAssembly = method.Blocks
                .SelectMany(b => b.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .Any(e => e is SemanticExpression.Call { Method.DeclaringType.Assembly: "UnityEngine.dll" }
                    or SemanticExpression.Field { Key.DeclaringType.Assembly: "UnityEngine.dll" })
                ? "UnityEngine.dll"
                : "UnityEngine.CoreModule.dll";
            return ApplyCore(method, dropResolvedCalls, mathF, unityAssembly);
        }

        private static (SemanticMethod Method, int Folded) ApplyCore(
            SemanticMethod method,
            bool dropResolvedCalls,
            TypeKey mathF,
            string unityAssembly)
        {
            var definitions = SemanticDefinitions.Collect(method);
            var frame = FramePointer(method);
            var sites = FindSites(method, definitions, frame);
            // 角度若是 `step * i` 这种表达式，cos/sin 分落在 `i++` 两侧时会各算一次。
            // 先在 sincos 调用前收成局部，两边用同一个值。2020–6000 的 sincosf 都是一次算角度。
            method = BindAngles(method, sites);
            var rewritten = new Dictionary<int, SemanticBlock>();
            var folded = 0;
            foreach (var block in method.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
                var changed = false;
                foreach (var statement in block.Statements)
                {
                    if (IsSinCosCall(statement, method, definitions, sites, frame, out var site)
                        && site.Vector is { } vector)
                    {
                        statements.Add(
                            new SemanticStatement.Assign(
                                vector,
                                Vector2(site, mathF, unityAssembly),
                                site.Evidence));
                        folded++;
                        changed = true;
                        continue;
                    }

                    if (IsSinCosCall(statement, method, definitions, sites, frame, out _))
                    {
                        statements.Add(statement);
                        continue;
                    }

                    if (IsUnusedScratch(statement, definitions, sites, frame))
                    {
                        folded++;
                        changed = true;
                        continue;
                    }

                    var next = Rewrite(statement, definitions, sites, frame, mathF, ref folded);
                    if (IsUnusedTrig(statement, next))
                    {
                        folded++;
                        changed = true;
                        continue;
                    }

                    changed |= !ReferenceEquals(next, statement);
                    statements.Add(next);
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        statements.ToImmutable(),
                        block.ExceptionSuccessors);
                }
            }

            var current = rewritten.Count == 0
                ? method
                : SemanticReachability.KeepReachable(method, rewritten);
            var dropped = dropResolvedCalls
                ? DropResolvedCalls(current, sites, frame, ref folded)
                : current;
            var paired = FoldMissingTrigStores(dropped, sites, mathF, ref folded);
            return folded == 0
                ? (method, 0)
                : (paired, folded);
        }

        private sealed record Site(
            SemanticExpression Base,
            long CosOffset,
            long SinOffset,
            SemanticExpression Angle,
            EvidenceSet Evidence,
            SemanticExpression.Field? Vector = null);

        /// <summary>
        /// 非局部角度在调用点收成一颗 float。后面的 <c>Cos</c>/<c>Sin</c> 不再重读
        /// 循环下标，<c>i++</c> 夹在两次使用中间时角度仍是调用前那一次。
        /// </summary>
        private static SemanticMethod BindAngles(SemanticMethod method, List<Site> sites)
        {
            var next = 0;
            foreach (var local in method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>())
            {
                next = Math.Max(next, local.Id + 1);
            }

            var bindings = new Dictionary<SemanticExpression, SemanticExpression.Local>(
                ReferenceEqualityComparer.Instance);
            for (var index = 0; index < sites.Count; index++)
            {
                var site = sites[index];
                if (site.Angle is SemanticExpression.Local
                    or SemanticExpression.Parameter
                    or SemanticExpression.Constant)
                {
                    continue;
                }

                if (!bindings.TryGetValue(site.Angle, out var local))
                {
                    var angleBits = site.Angle.Type is TypeConstraint.Float { Width: 64 } ? 64 : 32;
                    local = new SemanticExpression.Local(
                        next++,
                        null,
                        new TypeConstraint.Float(angleBits, site.Evidence),
                        site.Evidence);
                    bindings.Add(site.Angle, local);
                }

                sites[index] = site with { Angle = local };
            }

            if (bindings.Count == 0)
            {
                return method;
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var changed = false;
                foreach (var statement in block.Statements)
                {
                    if (IsUnknownCall(statement, out var call))
                    {
                        foreach (var (angle, local) in bindings)
                        {
                            if (!call.Arguments.Contains(angle))
                            {
                                continue;
                            }

                            statements.Add(new SemanticStatement.Assign(local, angle, local.Evidence));
                            changed = true;
                            break;
                        }
                    }

                    statements.Add(statement);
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
                ? method
                : SemanticReachability.KeepReachable(method, rewritten);
        }

        private static List<Site> FindSites(
            SemanticMethod method,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame)
        {
            var sites = new List<Site>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (!IsUnknownCall(statement, out var call)
                    || !TrySinCosArguments(
                        call.Arguments,
                        method,
                        definitions,
                        frame,
                        out var basis,
                        out var first,
                        out var second,
                        out var angle,
                        out var vector))
                {
                    continue;
                }

                if (vector is not null)
                {
                    sites.Add(new Site(basis, 0, 4, angle, call.Evidence, vector));
                    continue;
                }

                var cos = Math.Min(first, second);
                var sin = Math.Max(first, second);
                if (sin - cos != 4)
                {
                    continue;
                }

                sites.Add(new Site(basis, cos, sin, angle, call.Evidence));
            }

            return sites;
        }

        /// <summary>
        /// 栈上的 load 还没收成 Cos/Sin 时先留着 sincos 调用。提前删掉，后面代入
        /// 长出的 <c>load.compound_part(load.compound(sp, 8), 0)</c> 就对不上站点。
        /// </summary>
        private static SemanticMethod DropResolvedCalls(
            SemanticMethod method,
            List<Site> sites,
            SemanticExpression? frame,
            ref int folded)
        {
            var definitions = SemanticDefinitions.Collect(method);
            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
                var changed = false;
                foreach (var statement in block.Statements)
                {
                    if (IsUnknownCall(statement, out var call)
                        && TrySinCosArguments(
                            call.Arguments,
                            method,
                            definitions,
                            frame,
                            out var basis,
                            out _,
                            out _,
                            out _,
                            out var vector)
                        && vector is null
                        && SiteOnBase(sites, basis, definitions, frame) is { } site
                        && !HasRemainingLoad(method, site, definitions, frame))
                    {
                        folded++;
                        changed = true;
                        continue;
                    }

                    statements.Add(statement);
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
                ? method
                : SemanticReachability.KeepReachable(method, rewritten);
        }

        private static bool HasRemainingLoad(
            SemanticMethod method,
            Site site,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame)
        {
            foreach (var expression in method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All))
            {
                if (expression is not SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound" or "load.compound_part"
                    }
                    || IsWholePairLoad(expression))
                {
                    continue;
                }

                if (TryLoadPart(expression, definitions, frame, out var basis, out var offset)
                    && MatchesLoad(site, basis, offset, definitions, frame))
                {
                    return true;
                }

                // 嵌套 `load.compound_part(load.compound(sp, 8), 0)` 在 TryLoadPart
                // 对不上时也要留着 sincos：整段 pair 的 load.compound 本身不是 Cos。
                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part"
                    }
                    && IsStackLoadAt(expression, site, definitions, frame))
                {
                    return true;
                }
            }

            return false;
        }

        private static bool IsStackLoadAt(
            SemanticExpression expression,
            Site site,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame,
            int depth = 0)
        {
            if (depth > 8)
            {
                return false;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 2
                } load
                && SameBase(site.Base, load.Arguments[0], frame, definitions)
                && SemanticConstants.TryInt64(load.Arguments[1], out var extra)
                && (extra == site.CosOffset || extra == site.SinOffset))
            {
                return true;
            }

            // 位移 0 的 `load.compound(fp)` 没有第二实参。cos 槽就在帧基址上时仍是这次 sincos。
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 1
                } bare
                && site.CosOffset == 0
                && SameBase(site.Base, bare.Arguments[0], frame, definitions))
            {
                return true;
            }

            return expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments.Length: >= 1
                } part
                && IsStackLoadAt(
                    SemanticDefinitions.Deref(part.Arguments[0], definitions),
                    site,
                    definitions,
                    frame,
                    depth + 1);
        }

        private static bool IsSinCosCall(
            SemanticStatement statement,
            SemanticMethod method,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            List<Site> sites,
            SemanticExpression? frame,
            out Site site)
        {
            site = null!;
            if (!IsUnknownCall(statement, out var call)
                || !TrySinCosArguments(
                    call.Arguments,
                    method,
                    definitions,
                    frame,
                    out var basis,
                    out var first,
                    out var second,
                    out _,
                    out var vector))
            {
                return false;
            }

            foreach (var candidate in sites)
            {
                if (vector is not null
                    && candidate.Vector is { } field
                    && SameVector(field, vector))
                {
                    site = candidate;
                    return true;
                }

                if (vector is null
                    && SameBase(candidate.Base, basis, frame, definitions)
                    && MatchesPair(candidate, first, second))
                {
                    site = candidate;
                    return true;
                }
            }

            return false;
        }

        /// <summary>
        /// 栈上那对 sincos 输出只被当成 scratch 读了一下，没有变成 Cos/Sin 使用。
        /// 源码里没有这次 load。
        /// </summary>
        private static bool IsUnusedScratch(
            SemanticStatement statement,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            List<Site> sites,
            SemanticExpression? frame)
        {
            if (statement is not SemanticStatement.Expression { Value: { } value })
            {
                return false;
            }

            foreach (var site in sites)
            {
                if (IsStackLoadAt(value, site, definitions, frame)
                    || TryLoadPart(value, definitions, frame, out var basis, out var offset)
                        && MatchesLoad(site, basis, offset, definitions, frame))
                {
                    return true;
                }
            }

            return false;
        }

        /// <summary>
        /// sincos 输出槽上的裸 load 会被收成 <c>Sin</c>/<c>Cos</c>。若它只是语句而不是赋值，
        /// 源码里没有这次调用，丢掉即可。上一趟已经收成 <c>MathF.Sin(x);</c> 的同样丢掉。
        /// </summary>
        private static bool IsUnusedTrig(SemanticStatement original, SemanticStatement rewritten)
        {
            if (original is not SemanticStatement.Expression
                || rewritten is not SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call { DisplayName: "Sin" or "Cos" }
                })
            {
                return false;
            }

            return true;
        }

        private static SemanticStatement Rewrite(
            SemanticStatement statement,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            List<Site> sites,
            SemanticExpression? frame,
            TypeKey mathF,
            ref int folded) =>
            statement switch
            {
                SemanticStatement.Assign assign => assign with
                {
                    Value = Rewrite(assign.Value, definitions, sites, frame, mathF, ref folded)
                },
                SemanticStatement.Expression expression => expression with
                {
                    Value = Rewrite(expression.Value, definitions, sites, frame, mathF, ref folded)
                },
                SemanticStatement.Return { Value: { } value } returned =>
                    returned with { Value = Rewrite(value, definitions, sites, frame, mathF, ref folded) },
                SemanticStatement.StoreIntrinsic store => store with
                {
                    Arguments = Rewrite(store.Arguments, definitions, sites, frame, mathF, ref folded)
                },
                _ => statement
            };

        private static SemanticExpression Rewrite(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            List<Site> sites,
            SemanticExpression? frame,
            TypeKey mathF,
            ref int folded)
        {
            if (TryLoadPart(expression, definitions, frame, out var basis, out var offset)
                && Match(sites, basis, offset, definitions, frame) is { } site
                && (!IsWholePairLoad(expression)
                    || (offset == site.CosOffset && !IsVectorValue(expression.Type))))
            {
                // ldp 一次读出 cos、sin。类型不是向量时，整段的低 32 位就是 cos。
                folded++;
                return Trig(offset == site.CosOffset ? "Cos" : "Sin", site, mathF);
            }

            return expression switch
            {
                SemanticExpression.Call call => call with
                {
                    Receiver = call.Receiver is { } receiver
                        ? Rewrite(receiver, definitions, sites, frame, mathF, ref folded)
                        : null,
                    Arguments = Rewrite(call.Arguments, definitions, sites, frame, mathF, ref folded)
                },
                SemanticExpression.NewObject created =>
                    created with { Arguments = Rewrite(created.Arguments, definitions, sites, frame, mathF, ref folded) },
                SemanticExpression.RuntimeIntrinsic intrinsic =>
                    intrinsic with { Arguments = Rewrite(intrinsic.Arguments, definitions, sites, frame, mathF, ref folded) },
                SemanticExpression.Binary binary => binary with
                {
                    Left = Rewrite(binary.Left, definitions, sites, frame, mathF, ref folded),
                    Right = Rewrite(binary.Right, definitions, sites, frame, mathF, ref folded)
                },
                _ => expression
            };
        }

        private static ImmutableArray<SemanticExpression> Rewrite(
            ImmutableArray<SemanticExpression> expressions,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            List<Site> sites,
            SemanticExpression? frame,
            TypeKey mathF,
            ref int folded)
        {
            if (expressions.IsDefaultOrEmpty)
            {
                return expressions;
            }

            var builder = expressions.ToBuilder();
            for (var index = 0; index < builder.Count; index++)
            {
                builder[index] = Rewrite(builder[index], definitions, sites, frame, mathF, ref folded);
            }

            return builder.ToImmutable();
        }

        private static bool TryLoadPart(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame,
            out SemanticExpression basis,
            out long offset) =>
            TryLoadPart(expression, definitions, frame, 0, out basis, out offset);

        private static bool TryLoadPart(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame,
            int depth,
            out SemanticExpression basis,
            out long offset)
        {
            basis = expression;
            offset = 0;
            // `x = load.compound_part(x, 0)` 会写进 Collect；Deref 之后还是同一棵
            // compound_part，再递归就把栈涨死。互指的两个局部一样。
            if (depth > 8)
            {
                return false;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments.Length: 2
                } part
                && SemanticConstants.TryInt64(part.Arguments[1], out var lane))
            {
                var inner = SemanticDefinitions.Deref(part.Arguments[0], definitions);
                if (inner is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound" or "load.compound_part"
                    }
                    && TryLoadPart(inner, definitions, frame, depth + 1, out basis, out var fromLoad)
                    && fromLoad % 4 == 0)
                {
                    offset = fromLoad + lane * 4;
                    return true;
                }

                if (TryPointer(inner, definitions, frame, out basis, out var fromPointer)
                    && fromPointer % 4 == 0)
                {
                    offset = fromPointer + lane * 4;
                    return true;
                }
            }

            // load.compound(sp, 8) 整段是 cos/sin 那一对。地址仍要能对上站点，
            // 但 Rewrite 不能把整段 pair 收成 Cos；标量 Cos 只来自 float 格或
            // compound_part 的某一个 lane。
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 2
                } load
                && TryPointer(load.Arguments[0], definitions, frame, out basis, out var baseOffset)
                && SemanticConstants.TryInt64(load.Arguments[1], out var extra))
            {
                offset = baseOffset + extra;
                return true;
            }

            // `ldr d0, [fp]`：位移是 0 时降层不带立即数。低 32 位仍是 cos 槽。
            // 2020–6000 的 sincosf 输出对都是这样装进 d 寄存器的。
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 1
                } bare
                && TryPointer(bare.Arguments[0], definitions, frame, out basis, out var bareOffset)
                && bareOffset % 4 == 0)
            {
                offset = bareOffset;
                return true;
            }

            return false;
        }

        private static bool IsWholePairLoad(SemanticExpression expression) =>
            expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound",
                Type: not TypeConstraint.Float
            };

        private static bool IsVectorValue(TypeConstraint type) =>
            type is TypeConstraint.ManagedValue { Type.Name: "Vector2" or "Vector3" or "Vector4" };

        private static Site? Match(
            List<Site> sites,
            SemanticExpression basis,
            long offset,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame)
        {
            foreach (var site in sites)
            {
                if (MatchesLoad(site, basis, offset, definitions, frame))
                {
                    return site;
                }
            }

            return null;
        }

        /// <summary>
        /// 站点的基址可能是 <c>sp+8</c> 那个槽局部，load 却写在 <c>load.compound(sp, 8)</c>
        /// 上。两边都折成「帧 + 绝对位移」再比。
        /// </summary>
        private static bool MatchesLoad(
            Site site,
            SemanticExpression basis,
            long offset,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame)
        {
            if (SameBase(site.Base, basis, frame, definitions)
                && (offset == site.CosOffset || offset == site.SinOffset))
            {
                return true;
            }

            if (!TryPointer(site.Base, definitions, frame, out var siteOwner, out var siteOff))
            {
                siteOwner = site.Base;
                siteOff = 0;
            }

            if (!TryPointer(basis, definitions, frame, out var loadOwner, out var loadOff))
            {
                loadOwner = basis;
                loadOff = 0;
            }

            if (!SameBase(siteOwner, loadOwner, frame, definitions))
            {
                return false;
            }

            var absolute = loadOff + offset;
            return absolute == siteOff + site.CosOffset
                || absolute == siteOff + site.SinOffset;
        }

        private static bool MatchesPair(Site site, long first, long second) =>
            Math.Min(first, second) == site.CosOffset && Math.Max(first, second) == site.SinOffset;

        private static bool TrySinCosArguments(
            ImmutableArray<SemanticExpression> arguments,
            SemanticMethod method,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame,
            out SemanticExpression basis,
            out long first,
            out long second,
            out SemanticExpression angle,
            out SemanticExpression.Field? vector)
        {
            basis = null!;
            first = 0;
            second = 0;
            angle = null!;
            vector = null;
            if (arguments.IsDefaultOrEmpty || arguments.Length < 3)
            {
                return false;
            }

            basis = arguments[0];
            angle = arguments[0];

            if (TryVector2Pair(arguments, definitions, out vector, out angle))
            {
                basis = vector.Receiver ?? vector;
                return true;
            }

            SemanticExpression? foundAngle = null;
            SemanticExpression? foundBase = null;
            var offsets = new List<long>();
            foreach (var argument in arguments)
            {
                if (IsFloat(argument, definitions))
                {
                    foundAngle ??= argument;
                    continue;
                }

                if (!TryStackPointer(argument, definitions, frame, out var owner, out var offset))
                {
                    continue;
                }

                if (foundBase is null)
                {
                    foundBase = owner;
                }
                else if (!SameBase(foundBase, owner, frame, definitions))
                {
                    continue;
                }

                offsets.Add(offset);
            }

            if (foundAngle is null || foundBase is null || offsets.Count < 2)
            {
                return false;
            }

            var loaded = LoadedOffsets(method, foundBase, definitions, frame);
            if (!TrySinCosPair(offsets, loaded, out first, out second))
            {
                return false;
            }

            // 调用实参上的 4 字节对经常是结构体字段残值（更高地址）。
            // 真正的 cos/sin 在帧上更低处，已经被 load.compound 读走。
            // 只在调用那对没人读、且加载对的地址更低时才改口，避免把
            // 另一颗栈槽的 load 收成 Cos。
            if (PairScore(first, loaded) == 0
                && TryLowestLoadedPair(loaded, out var loadedFirst, out var loadedSecond)
                && loadedFirst < first)
            {
                first = loadedFirst;
                second = loadedSecond;
            }

            basis = foundBase;
            angle = foundAngle;
            return true;
        }

        /// <summary>
        /// sincosf 的两个 out 指针相隔 4 字节。现场寄存器里的其它栈地址不是输出槽。
        /// 调用实参经常还挂着结构体字段地址（也是相隔 4 字节）；真正被 load 的
        /// 那对才是 cos/sin。多对时优先选后面真正被 load 的那对；都没人读时才
        /// 退回最低地址（那是这次调用在帧上刚开的 scratch）。
        /// </summary>
        private static bool TrySinCosPair(
            List<long> offsets,
            IReadOnlySet<long> loaded,
            out long first,
            out long second)
        {
            first = 0;
            second = 0;
            var ordered = offsets.Distinct().OrderBy(offset => offset).ToArray();
            long? best = null;
            var bestScore = -1;
            for (var index = 0; index < ordered.Length - 1; index++)
            {
                if (ordered[index + 1] - ordered[index] != 4)
                {
                    continue;
                }

                var score = (loaded.Contains(ordered[index]) ? 1 : 0)
                    + (loaded.Contains(ordered[index + 1]) ? 1 : 0);
                if (score < bestScore)
                {
                    continue;
                }

                if (score == bestScore && best is { } current && current < ordered[index])
                {
                    continue;
                }

                bestScore = score;
                best = ordered[index];
                first = ordered[index];
                second = ordered[index + 1];
            }

            return best is not null;
        }

        private static int PairScore(long first, IReadOnlySet<long> loaded) =>
            (loaded.Contains(first) ? 1 : 0) + (loaded.Contains(first + 4) ? 1 : 0);

        private static bool TryLowestLoadedPair(
            IReadOnlySet<long> loaded,
            out long first,
            out long second)
        {
            first = 0;
            second = 0;
            long? best = null;
            foreach (var offset in loaded.OrderBy(value => value))
            {
                if (!loaded.Contains(offset + 4))
                {
                    continue;
                }

                best = offset;
                break;
            }

            if (best is null)
            {
                return false;
            }

            first = best.Value;
            second = first + 4;
            return true;
        }

        private static HashSet<long> LoadedOffsets(
            SemanticMethod method,
            SemanticExpression basis,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame)
        {
            var found = new HashSet<long>();
            foreach (var expression in method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All))
            {
                if (expression is not SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound" or "load.compound_part"
                    }
                    || !TryLoadPart(expression, definitions, frame, out var owner, out var offset)
                    || !SameBase(basis, owner, frame, definitions))
                {
                    continue;
                }

                found.Add(offset);
                if (IsWholePairLoad(expression))
                {
                    found.Add(offset + 4);
                }
            }

            return found;
        }

        /// <summary>
        /// <c>sincosf</c> 直接打进 <c>Vector2</c> 字段：一个实参是那颗字段，另一个是
        /// 同一对象上相邻字段的地址（<c>transform+12</c> 就是后面的 <c>orbitDir.y</c>）。
        /// 源码是 <c>new Vector2(Cos, Sin)</c>。
        /// </summary>
        private static bool TryVector2Pair(
            ImmutableArray<SemanticExpression> arguments,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            out SemanticExpression.Field vector,
            out SemanticExpression angle)
        {
            vector = null!;
            angle = null!;
            if (arguments.IsDefaultOrEmpty)
            {
                return false;
            }

            angle = arguments[0];
            SemanticExpression? foundAngle = null;
            SemanticExpression.Field? foundVector = null;
            SemanticExpression? other = null;
            foreach (var argument in arguments)
            {
                if (IsFloat(argument, definitions))
                {
                    foundAngle ??= argument;
                    continue;
                }

                var peeled = Peel(SemanticDefinitions.Deref(argument, definitions));
                if (IsVector2Field(peeled, out var field))
                {
                    if (foundVector is not null)
                    {
                        return false;
                    }

                    foundVector = field;
                    continue;
                }

                if (other is not null)
                {
                    return false;
                }

                other = peeled;
            }

            if (foundAngle is null
                || foundVector is not { Receiver: { } receiver }
                || other is null)
            {
                return false;
            }

            var peeledOther = Peel(SemanticDefinitions.Deref(other, definitions));
            if (TryField(peeledOther, out var sibling)
                && sibling.Receiver is { } siblingReceiver
                && SameBase(receiver, siblingReceiver))
            {
                vector = foundVector;
                angle = foundAngle;
                return true;
            }

            // `12 + transform` / `ptr.add(orbitDir, 4)` / `asteroidData + 12`：
            // 另一实参是同一接收者上的地址，不必已经收成字段。
            if (TryPointer(peeledOther, definitions, frame: null, out var owner, out _)
                && (SameBase(owner, receiver)
                    || TryField(owner, out var basis)
                        && basis.Receiver is { } basisReceiver
                        && SameBase(receiver, basisReceiver)))
            {
                vector = foundVector;
                angle = foundAngle;
                return true;
            }

            return false;
        }

        private static bool IsVector2Field(
            SemanticExpression expression,
            out SemanticExpression.Field field)
        {
            field = null!;
            if (expression is not SemanticExpression.Field candidate)
            {
                return false;
            }

            // 降层时 Vector2 经常还是 Unknown；sincosf 打进「一颗字段 + 同对象上
            // 相邻 4 字节地址」就是 new Vector2(Cos, Sin)。引用 / 已定成别的
            // 值类型不当 Vector2。
            if (candidate.Type is not TypeConstraint.ManagedValue { Type.Name: "Vector2" }
                && candidate.Type is not TypeConstraint.Unknown)
            {
                return false;
            }

            field = candidate;
            return true;
        }

        private static bool TryField(
            SemanticExpression expression,
            out SemanticExpression.Field field)
        {
            field = null!;
            expression = Peel(expression);
            switch (expression)
            {
                case SemanticExpression.Field candidate:
                    field = candidate;
                    return true;
                case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
                    when binary.Left is SemanticExpression.Field left:
                    field = left;
                    return true;
                case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
                    when binary.Right is SemanticExpression.Field right:
                    field = right;
                    return true;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub",
                    Arguments.Length: >= 2
                } add when add.Arguments[0] is SemanticExpression.Field first:
                    field = first;
                    return true;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub",
                    Arguments.Length: >= 2
                } add when add.Arguments[1] is SemanticExpression.Field second:
                    field = second;
                    return true;
                default:
                    return false;
            }
        }

        private static bool SameVector(
            SemanticExpression.Field left,
            SemanticExpression.Field right) =>
            left.Key.Name == right.Key.Name
            && left.IsStatic == right.IsStatic
            && ((left.Receiver is null && right.Receiver is null)
                || (left.Receiver is { } first
                    && right.Receiver is { } second
                    && SameBase(first, second)));

        private static bool TryPointer(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame,
            out SemanticExpression owner,
            out long offset) =>
            TryPointer(expression, definitions, allowField: true, out owner, out offset, frame: frame);

        /// <summary>
        /// sincosf 的输出槽是栈地址。字段 / 四元数实参是没清掉的现场寄存器，不算输出指针。
        /// </summary>
        private static bool TryStackPointer(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame,
            out SemanticExpression owner,
            out long offset) =>
            TryPointer(expression, definitions, allowField: false, out owner, out offset, frame: frame);

        private static bool TryPointer(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            bool allowField,
            out SemanticExpression owner,
            out long offset,
            int depth = 0,
            SemanticExpression? frame = null)
        {
            owner = expression;
            offset = 0;
            if (depth > 8)
            {
                return false;
            }

            var raw = Peel(expression);
            if (raw is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined)
                && IsFrameDerivation(defined))
            {
                owner = raw;
                BindFrame(ref owner, frame);
                return true;
            }

            if (raw is SemanticExpression.Parameter)
            {
                owner = raw;
                BindFrame(ref owner, frame);
                return true;
            }

            expression = Peel(SemanticDefinitions.Deref(expression, definitions));
            var matched = false;
            switch (expression)
            {
                case SemanticExpression.Binary { Operator: "+" or "add" } binary
                    when SemanticConstants.TryInt64(binary.Right, out offset):
                    owner = Peel(binary.Left);
                    FlattenPointer(definitions, allowField, ref owner, ref offset, depth, frame);
                    matched = true;
                    break;
                case SemanticExpression.Binary { Operator: "+" or "add" } binary
                    when SemanticConstants.TryInt64(binary.Left, out offset):
                    owner = Peel(binary.Right);
                    FlattenPointer(definitions, allowField, ref owner, ref offset, depth, frame);
                    matched = true;
                    break;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments.Length: >= 2
                } add when SemanticConstants.TryInt64(add.Arguments[1], out offset):
                    owner = Peel(add.Arguments[0]);
                    FlattenPointer(definitions, allowField, ref owner, ref offset, depth, frame);
                    matched = true;
                    break;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments.Length: >= 2
                } swapped when SemanticConstants.TryInt64(swapped.Arguments[0], out offset):
                    owner = Peel(swapped.Arguments[1]);
                    FlattenPointer(definitions, allowField, ref owner, ref offset, depth, frame);
                    matched = true;
                    break;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback,
                    Arguments.Length: >= 2
                } writeback when SemanticConstants.TryInt64(writeback.Arguments[1], out var displacement)
                    && TryPointer(
                        writeback.Arguments[0],
                        definitions,
                        allowField,
                        out owner,
                        out var inner,
                        depth + 1,
                        frame):
                    offset = inner + displacement;
                    matched = true;
                    break;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback,
                    Arguments.Length: >= 2
                } writeback when SemanticConstants.TryInt64(writeback.Arguments[1], out offset):
                    owner = Peel(SemanticDefinitions.Deref(writeback.Arguments[0], definitions));
                    matched = true;
                    break;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound" or "load.unknown",
                    Arguments.Length: >= 2
                } load when SemanticConstants.TryInt64(load.Arguments[1], out var extra)
                    && TryPointer(
                        load.Arguments[0],
                        definitions,
                        allowField,
                        out owner,
                        out var nested,
                        depth + 1,
                        frame):
                    offset = nested + extra;
                    matched = true;
                    break;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound" or "load.unknown",
                    Arguments.Length: >= 2
                } load when SemanticConstants.TryInt64(load.Arguments[1], out offset)
                    && Peel(SemanticDefinitions.Deref(load.Arguments[0], definitions))
                        is SemanticExpression.Local or SemanticExpression.Parameter:
                    owner = Peel(SemanticDefinitions.Deref(load.Arguments[0], definitions));
                    matched = true;
                    break;
                case SemanticExpression.Field field when allowField && field.Receiver is not null:
                    owner = field.Receiver;
                    offset = 0;
                    matched = true;
                    break;
                case SemanticExpression.Local:
                case SemanticExpression.Parameter:
                    owner = expression;
                    matched = true;
                    break;
            }

            if (matched)
            {
                BindFrame(ref owner, frame);
            }

            return matched;
        }

        private static void FlattenPointer(
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            bool allowField,
            ref SemanticExpression owner,
            ref long offset,
            int depth,
            SemanticExpression? frame)
        {
            if (!TryPointer(
                    owner,
                    definitions,
                    allowField,
                    out var inner,
                    out var extra,
                    depth + 1,
                    frame)
                || extra == 0 && SameBase(inner, owner))
            {
                return;
            }

            owner = inner;
            offset += extra;
        }

        private static SemanticExpression Peel(SemanticExpression expression)
        {
            for (var depth = 0; depth < 4 && expression is SemanticExpression.Unary unary; depth++)
            {
                expression = unary.Operand;
            }

            return expression;
        }

        private static SemanticExpression? FramePointer(SemanticMethod method)
        {
            SemanticExpression.Local? named = null;
            SemanticExpression.Local? derived = null;
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign)
                {
                    continue;
                }

                if ((string.Equals(local.PreferredName, "sp", StringComparison.Ordinal)
                        || string.Equals(local.PreferredName, "wsp", StringComparison.Ordinal))
                    && local.Type is not TypeConstraint.ManagedValue
                    && local.Type is not TypeConstraint.ManagedReference)
                {
                    named = local;
                }

                if (IsFrameDerivation(assign.Value))
                {
                    derived ??= local;
                }
            }

            return named ?? derived;
        }

        private static bool IsFrameDerivation(SemanticExpression expression) =>
            FramePointerAddressFolding.IsLostStackAllocation(expression)
            || expression switch
            {
                SemanticExpression.Unknown unknown =>
                    unknown.Reason.StartsWith("未绑定的 SSA live-in ", StringComparison.Ordinal)
                    && (unknown.Reason.Contains("sp#", StringComparison.Ordinal)
                        || unknown.Reason.Contains("wsp#", StringComparison.Ordinal)
                        || unknown.Reason.EndsWith(" sp", StringComparison.Ordinal)
                        || unknown.Reason.EndsWith(" wsp", StringComparison.Ordinal)),
                SemanticExpression.Binary { Operator: "+" or "-" } binary =>
                    (IsFrameDerivation(binary.Left) && binary.Right is SemanticExpression.Constant)
                    || (IsFrameDerivation(binary.Right) && binary.Left is SemanticExpression.Constant),
                _ => false
            };

        private static void BindFrame(ref SemanticExpression owner, SemanticExpression? frame)
        {
            if (frame is null)
            {
                return;
            }

            if (IsFramePointerExpression(owner)
                || owner.Type is TypeConstraint.Float
                    && owner is SemanticExpression.Local or SemanticExpression.Parameter)
            {
                owner = frame;
            }
        }

        private static SemanticExpression AliasFrame(
            SemanticExpression expression,
            SemanticExpression? frame)
        {
            if (frame is null)
            {
                return expression;
            }

            if (IsFramePointerExpression(expression)
                || expression.Type is TypeConstraint.Float
                    && expression is SemanticExpression.Local or SemanticExpression.Parameter)
            {
                return frame;
            }

            return expression;
        }

        private static bool IsFramePointerExpression(SemanticExpression expression) =>
            IsFrameDerivation(expression)
            || expression is SemanticExpression.Local local
                && local.Type is not TypeConstraint.ManagedValue
                && local.Type is not TypeConstraint.ManagedReference
                && (string.Equals(local.PreferredName, "sp", StringComparison.Ordinal)
                    || string.Equals(local.PreferredName, "wsp", StringComparison.Ordinal));

        private static bool SameBase(
            SemanticExpression left,
            SemanticExpression right,
            SemanticExpression? frame = null,
            IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
        {
            left = AliasFrame(left, frame);
            right = AliasFrame(right, frame);
            if ((left, right) is (SemanticExpression.Local first, SemanticExpression.Local second)
                && first.Id == second.Id)
            {
                return true;
            }

            if ((left, right) is (SemanticExpression.Parameter a, SemanticExpression.Parameter b)
                && a.Index == b.Index)
            {
                return true;
            }

            if (definitions is not null
                && IsFrameLike(left, definitions)
                && IsFrameLike(right, definitions))
            {
                return true;
            }

            return left.Equals(right);
        }

        private static bool IsFrameLike(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions)
        {
            if (IsFramePointerExpression(expression) || IsFrameDerivation(expression))
            {
                return true;
            }

            return expression is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var defined)
                && IsFrameDerivation(defined);
        }

        private static bool IsFloat(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions)
        {
            var current = SemanticDefinitions.Deref(expression, definitions);
            return current.Type is TypeConstraint.Float
                || current is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" or "fadd" or "fsub" or "fmul" or "fdiv" }
                || current is SemanticExpression.Call { Type: TypeConstraint.Float };
        }

        private static bool IsUnknownCall(
            SemanticStatement statement,
            out SemanticExpression.RuntimeIntrinsic call)
        {
            call = null!;
            SemanticExpression? value = statement switch
            {
                SemanticStatement.Expression expression => expression.Value,
                SemanticStatement.Assign assign => assign.Value,
                _ => null
            };
            if (value is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect" or "call.sincosf"
                } candidate)
            {
                call = candidate;
                return true;
            }

            return false;
        }

        private static Site? SiteOnBase(
            List<Site> sites,
            SemanticExpression basis,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            SemanticExpression? frame)
        {
            foreach (var site in sites)
            {
                if (site.Vector is null && SameBase(site.Base, basis, frame, definitions))
                {
                    return site;
                }
            }

            return null;
        }

        /// <summary>
        /// sincos 两个 out 会写进同一接收者上相邻的两个 float 字段。Cos 那路已经
        /// 收成 <c>MathF.Cos</c> 时，另一路常还停在算角度用的那个寄存器（速度、弧度）上。
        /// 源码是 <c>Sin</c>。只在唯一候选时才改，避免把 ident 写回收成三角函数。
        /// </summary>
        private static SemanticMethod FoldMissingTrigStores(
            SemanticMethod method,
            List<Site> sites,
            TypeKey mathF,
            ref int folded)
        {
            if (sites.Count == 0)
            {
                return method;
            }

            var definitions = SemanticDefinitions.Collect(method);
            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                var pairs = MissingTrigStores(block, sites, definitions, mathF);
                if (pairs.Count == 0)
                {
                    continue;
                }

                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var changed = false;
                foreach (var statement in block.Statements)
                {
                    if (statement is SemanticStatement.Assign assign
                        && pairs.TryGetValue(assign, out var replacement))
                    {
                        statements.Add(assign with { Value = replacement });
                        folded++;
                        changed = true;
                        continue;
                    }

                    statements.Add(statement);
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
                ? method
                : SemanticReachability.KeepReachable(method, rewritten);
        }

        private static Dictionary<SemanticStatement.Assign, SemanticExpression> MissingTrigStores(
            SemanticBlock block,
            List<Site> sites,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            TypeKey mathF)
        {
            var found = new Dictionary<SemanticStatement.Assign, SemanticExpression>();
            foreach (var site in sites)
            {
                SemanticExpression.Field? cosField = null;
                SemanticExpression.Field? sinField = null;
                var identityWrites = new List<(int LocalId, SemanticExpression? Receiver, string FieldName)>();
                var leftovers = new List<SemanticStatement.Assign>();
                foreach (var statement in block.Statements)
                {
                    if (statement is not SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field field,
                            Value: { } value
                        } assign
                        || field.Type is not TypeConstraint.Float)
                    {
                        continue;
                    }

                    if (IsTrig(value, "Cos", site.Angle, definitions))
                    {
                        cosField = field;
                        continue;
                    }

                    if (IsTrig(value, "Sin", site.Angle, definitions))
                    {
                        sinField = field;
                        continue;
                    }

                    if (IsIdentityFieldWrite(field, value, definitions))
                    {
                        if (value is SemanticExpression.Local idLocal)
                        {
                            identityWrites.Add((idLocal.Id, field.Receiver, field.Key.Name));
                        }

                        continue;
                    }

                    // 仅当右值局部源自同接收者的另一字段、且本块内已将该局部按原字段写回（寄存器复用残留），
                    // 同时又是 site.Angle 的祖先时才视作缺失的另一路三角存储；绝不覆盖无关的 rLocal/t 字段写入。
                    if (value is not SemanticExpression.Local local
                        || SameBase(value, site.Angle)
                        || !IsAncestor(value, site.Angle, definitions)
                        || !definitions.TryGetValue(local.Id, out var sourceDef)
                        || sourceDef is not SemanticExpression.Field sourceField
                        || !SameReceiverLoose(sourceField.Receiver, field.Receiver)
                        || sourceField.Key.Name == field.Key.Name)
                    {
                        continue;
                    }

                    leftovers.Add(assign);
                }

                if (leftovers.Count != 1)
                {
                    continue;
                }

                var leftover = leftovers[0];
                var leftoverField = (SemanticExpression.Field)leftover.Target;
                var leftoverLocal = (SemanticExpression.Local)leftover.Value;
                if (!identityWrites.Any(id =>
                        id.LocalId == leftoverLocal.Id
                        && SameReceiverLoose(id.Receiver, leftoverField.Receiver)
                        && id.FieldName != leftoverField.Key.Name))
                {
                    continue;
                }

                if (cosField is { } cos
                    && sinField is null
                    && SameReceiverLoose(leftoverField.Receiver, cos.Receiver)
                    && leftoverField.Key.Name != cos.Key.Name)
                {
                    found[leftover] = Trig("Sin", site, mathF);
                }
                else if (sinField is { } sin
                    && cosField is null
                    && SameReceiverLoose(leftoverField.Receiver, sin.Receiver)
                    && leftoverField.Key.Name != sin.Key.Name)
                {
                    found[leftover] = Trig("Cos", site, mathF);
                }
            }

            return found;
        }

        private static bool IsTrig(
            SemanticExpression expression,
            string name,
            SemanticExpression angle,
            IReadOnlyDictionary<int, SemanticExpression> definitions) =>
            SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.Call
            {
                DisplayName: { } display,
                Arguments.Length: 1
            } call
            && display == name
            && SameBase(call.Arguments[0], angle);

        private static bool IsIdentityFieldWrite(
            SemanticExpression.Field target,
            SemanticExpression value,
            IReadOnlyDictionary<int, SemanticExpression> definitions) =>
            SemanticDefinitions.Deref(value, definitions) is SemanticExpression.Field source
            && source.Key.Name == target.Key.Name
            && source.Key.DeclaringType.Name == target.Key.DeclaringType.Name
            && SameReceiverLoose(target.Receiver, source.Receiver);

        private static bool IsAncestor(
            SemanticExpression value,
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression> definitions,
            int depth = 0)
        {
            if (depth > 8)
            {
                return false;
            }

            if (SameBase(value, expression)
                || SameBase(value, SemanticDefinitions.Deref(expression, definitions)))
            {
                return true;
            }

            return SemanticDefinitions.Deref(expression, definitions) switch
            {
                SemanticExpression.Binary binary =>
                    IsAncestor(value, binary.Left, definitions, depth + 1)
                    || IsAncestor(value, binary.Right, definitions, depth + 1),
                SemanticExpression.Call call =>
                    call.Arguments.Any(argument =>
                        IsAncestor(value, argument, definitions, depth + 1)),
                SemanticExpression.RuntimeIntrinsic intrinsic =>
                    intrinsic.Arguments.Any(argument =>
                        IsAncestor(value, argument, definitions, depth + 1)),
                _ => false
            };
        }

        private static bool SameReceiverLoose(
            SemanticExpression? left,
            SemanticExpression? right)
        {
            if (left is null || right is null)
            {
                return left is null && right is null;
            }

            if (left is SemanticExpression.Local first
                && right is SemanticExpression.Local second)
            {
                return first.Id == second.Id;
            }

            if (left is SemanticExpression.ArrayElement leftElement
                && right is SemanticExpression.ArrayElement rightElement)
            {
                return SameReceiverLoose(leftElement.Array, rightElement.Array)
                    && SameReceiverLoose(leftElement.Index, rightElement.Index)
                    && SameReceiverLoose(leftElement.Second, rightElement.Second)
                    && SameExpressionSequence(leftElement.ExtraIndices, rightElement.ExtraIndices);
            }

            return left.Equals(right);
        }

        private static bool SameExpressionSequence(
            ImmutableArray<SemanticExpression> left,
            ImmutableArray<SemanticExpression> right)
        {
            if (left.IsDefaultOrEmpty || right.IsDefaultOrEmpty)
            {
                return left.IsDefaultOrEmpty && right.IsDefaultOrEmpty;
            }

            if (left.Length != right.Length)
            {
                return false;
            }

            for (var i = 0; i < left.Length; i++)
            {
                if (!SameReceiverLoose(left[i], right[i]))
                {
                    return false;
                }
            }

            return true;
        }

        private static SemanticExpression Vector2(Site site, TypeKey mathF, string unityAssembly)
        {
            var type = site.Vector!.Type is TypeConstraint.ManagedValue managed
                ? managed.Type
                : new TypeKey(unityAssembly, "UnityEngine", "Vector2");
            return new SemanticExpression.NewObject(
                type,
                [Trig("Cos", site, mathF), Trig("Sin", site, mathF)],
                site.Vector.Type,
                site.Evidence);
        }

        private static SemanticExpression Trig(string name, Site site, TypeKey mathF) =>
            new SemanticExpression.Call(
                new MethodKey(mathF, name),
                name,
                null,
                [site.Angle],
                CallDispatch.Direct,
                new TypeConstraint.Float(32, site.Evidence),
                site.Evidence);
    }
}
