using Khymics.Decompiler.Benchmarking;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Compatibility;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Dynamic;
using Khymics.Decompiler.Dynamic.Unicorn;
using System.Buffers.Binary;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Pipeline;
using Khymics.Decompiler.Profiles;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using Khymics.Decompiler.Verification;
using System.Globalization;
using System.Text;
using System.Text.Json;
using System.Text.Json.Serialization;

namespace Khymics.Decompiler.Cli;

internal static class Program
{
    private static readonly JsonSerializerOptions IndentedJsonOptions =
        new() { WriteIndented = true };

    private static readonly JsonSerializerOptions CaseInsensitiveJsonOptions =
        new() { PropertyNameCaseInsensitive = true };

    private static readonly JsonSerializerOptions RuntimeFactsJsonOptions = new()
    {
        WriteIndented = true,
        Converters = { new JsonStringEnumConverter() }
    };

    /// <summary>导出时单个方法的时间预算；到期按"该方法失败"记账，不拖垮整个镜像。</summary>
    private static readonly TimeSpan ExportMethodTimeBudget = TimeSpan.FromMinutes(5);

    public static int Main(string[] args)
    {
        try
        {
            return Run(args);
        }
        catch (Exception exception)
        {
            Console.Error.WriteLine(exception);
            return 1;
        }
    }

    private static int Run(string[] args)
    {
        if (args.Length == 0 || args[0] is "-h" or "--help")
        {
            PrintHelp();
            return 0;
        }

        return args[0] switch
        {
            "legacy-emit" => LegacyEmit(args),
            "syntax-audit" => SyntaxAudit(args),
            "compilation-audit" => CompilationAudit(args),
            "metadata-method" => MetadataMethod(args),
            "source-profile" => SourceProfile(args),
            "disasm" => Disassemble(args),
            "fields" => Fields(args),
            "eh-audit" => ExceptionAudit(args),
            "usage-probe" => UsageProbe(args),
            "resolve-audit" => ResolveAudit(args),
            "native-decompile" => NativeDecompile(args),
            "export" => ExportProject(args),
            "widen" => WidenExport(args),
            "selfaudit" => SelfAudit(args),
            "export-project" => ExportProject(args),
            "metadata-members" => MetadataMembers(args),
            "decompile" => Decompile(args),
            "baseline" => PrintBaseline(),
            "benchmark" => RunBenchmark(args),
            "cutover" => Cutover(args),
            "core-status" => CoreStatus(args),
            "unicorn-status" => UnicornStatus(),
            "probe-helpers" => ProbeHelpers(args),
            _ => throw new ArgumentException($"未知命令：{args[0]}")
        };
    }

    private static int LegacyEmit(string[] args)
    {
        if (args.Length != 3)
        {
            throw new ArgumentException("用法：legacy-emit <LiftedMethod.json> <输出目录>");
        }

        var imported = LegacyIrImporter.ImportFile(args[1]);
        var emitted = new CSharpEmitter().Emit(imported.Structured);
        var output = Path.GetFullPath(args[2]);
        Directory.CreateDirectory(output);

        var stem = SafeName(
            $"{imported.Structured.Method.DeclaringType.Name}_{imported.Structured.Method.Name}");
        File.WriteAllText(Path.Combine(output, $"{stem}.cs"), emitted.Source);
        File.WriteAllText(
            Path.Combine(output, "Il2CppIntrinsics.g.cs"),
            emitted.IntrinsicSupport);
        File.WriteAllText(Path.Combine(output, $"{stem}.facts.json"), emitted.FactsJson);
        File.WriteAllText(
            Path.Combine(output, $"{stem}.diagnostics.json"),
            emitted.DiagnosticsJson);
        Console.WriteLine(Path.Combine(output, $"{stem}.cs"));
        return 0;
    }

    private static int SyntaxAudit(string[] args)
    {
        if (args.Length != 2)
        {
            throw new ArgumentException("用法：syntax-audit <C# 文件>");
        }

        var issues = CSharpSyntaxAudit.Analyze(File.ReadAllText(args[1]));
        foreach (var issue in issues)
        {
            Console.WriteLine(
                $"{issue.Id} {issue.Line}:{issue.Column} {issue.Message}");
        }

        return issues.Count == 0 ? 0 : 2;
    }

    private static int CompilationAudit(string[] args)
    {
        if (args.Length != 3)
        {
            throw new ArgumentException(
                "用法：compilation-audit <C# 文件|目录> <Il2CppIntrinsics.g.cs>");
        }

        var intrinsics = File.ReadAllText(args[2]);
        if (!Directory.Exists(args[1]))
        {
            return Report(
                CSharpCompilationAudit.Analyze(File.ReadAllText(args[1]), intrinsics));
        }

        // 逐文件审计：发射器给每个方法生成 partial 类，单独编译即可暴露该方法自身的
        // 发射错误；整树一起编译只会被跨文件的重复符号淹没。排除 Il2CppIntrinsics.g.cs 避免重复传参报 CS0101。
        var intrinsicsFullPath = Path.GetFullPath(args[2]);
        var files = Directory
            .EnumerateFiles(args[1], "*.cs", SearchOption.AllDirectories)
            .Where(file => !string.Equals(Path.GetFullPath(file), intrinsicsFullPath, StringComparison.OrdinalIgnoreCase)
                && !string.Equals(Path.GetFileName(file), "Il2CppIntrinsics.g.cs", StringComparison.OrdinalIgnoreCase))
            .Order(StringComparer.Ordinal)
            .ToArray();
        var clean = 0;
        var internalFailures = new SortedDictionary<string, int>(StringComparer.Ordinal);
        var offenders = new List<string>();
        foreach (var file in files)
        {
            var issues = CSharpCompilationAudit.Analyze(
                File.ReadAllText(file),
                intrinsics);
            var internals = issues.Where(issue => !issue.IsExternalDependency).ToArray();
            if (internals.Length == 0)
            {
                clean++;
                continue;
            }

            foreach (var issue in internals)
            {
                internalFailures[issue.Id] = internalFailures.GetValueOrDefault(issue.Id) + 1;
            }

            offenders.Add($"{Path.GetFileName(file)}: {internals[0].Id} {internals[0].Message}");
        }

        Console.WriteLine(
            $"{clean}/{files.Length} 个文件无内部发射错误"
            + $"（{(files.Length == 0 ? 0 : (double)clean / files.Length):P2}）");
        foreach (var (id, count) in internalFailures.OrderByDescending(item => item.Value))
        {
            Console.WriteLine($"  {id}: {count}");
        }

        foreach (var offender in offenders)
        {
            Console.WriteLine($"    {offender}");
        }

        return clean == files.Length ? 0 : 2;

        static int Report(IReadOnlyList<CSharpCompilationIssue> issues)
        {
            foreach (var issue in issues)
            {
                Console.WriteLine(
                    $"{issue.Id} {issue.Line}:{issue.Column} "
                    + $"{(issue.IsExternalDependency ? "external" : "internal")} "
                    + issue.Message);
            }

            return issues.All(issue => issue.IsExternalDependency) ? 0 : 2;
        }
    }

    private static int MetadataMethod(string[] args)
    {
        if (args.Length != 4)
        {
            throw new ArgumentException(
                "用法：metadata-method <global-metadata.dat> <token> <方法名>");
        }

        var metadata = GlobalMetadata.Load(args[1]);
        var facts = new FactDb();
        MetadataCodecFactory.Create(metadata).PopulateFactDb(facts);
        var token = checked((uint)ParseUnsigned(args[2]));
        var matches = facts.Methods.Values
            .Where(method =>
                method.Value.Token == token
                && string.Equals(
                    method.Value.Name,
                    args[3],
                    StringComparison.Ordinal))
            .OrderBy(method => method.Value.Index)
            .ToArray();
        foreach (var method in matches)
        {
            var owner = facts.Types[method.Value.DeclaringTypeIndex].Value;
            Console.WriteLine(
                $"{method.Value.Index} {owner.Namespace}.{owner.Name} "
                + $"assembly={owner.AssemblyName} confidence={method.Confidence} "
                + $"return={method.Value.ReturnTypeIndex?.ToString() ?? "?"}");
            var names = method.Value.ParameterNames;
            var types = method.Value.ParameterTypeIndices;
            for (var index = 0; !names.IsDefault && index < names.Length; index++)
            {
                var typeIndex = !types.IsDefault && index < types.Length ? types[index] : -1;
                Console.WriteLine($"  参数 {index} {names[index]} 类型索引={typeIndex}");
            }
        }

        return matches.Length == 0 ? 2 : 0;
    }

    /// <summary>
    /// 打印一个类型在**引擎里**能按偏移查到的实例字段（诊断用）。
    ///
    /// 用途：残留族里"宿主有类型但两种偏移口径都查不到"的那批，靠这条命令区分
    /// "字段表缺项 / 布局重建算错"（可修）与"宿主类型根本不对"（声明类型 ≠ 运行期类型，静态修不了）。
    /// metadata 本身不带字段偏移（运行时 `FieldLayout` 才算），所以这里打的是**引擎重建**的结果。
    ///
    /// 用法：fields &lt;ELF&gt; &lt;global-metadata.dat&gt; &lt;script.json&gt; &lt;类型全名&gt; [profile.json|none]
    /// </summary>
    /// <summary>
    /// 从 il2cpp 源码树生成某版本的可移植画像（`artifacts/profiles/<版本>.profile.json`）。
    ///
    /// 画像的 `layout` 一节本来就是**源码派生**的（`il2cpp-class-internals.h` 等），
    /// 所以只要有那个版本的源码，就能生成对应画像——跨版本（2020–6000）验证不必等真机二进制。
    ///
    /// 用法：source-profile &lt;il2cpp 源码根&gt; &lt;Unity 版本&gt; &lt;输出 profile.json&gt;
    /// </summary>
    private static int SourceProfile(string[] args)
    {
        if (args.Length == 4
            && (string.Equals(args[1], "--all", StringComparison.OrdinalIgnoreCase)
                || string.Equals(args[1], "--epochs", StringComparison.OrdinalIgnoreCase)))
        {
            var deduplicateEpochs = string.Equals(args[1], "--epochs", StringComparison.OrdinalIgnoreCase);
            var sourceRoot = args[2];
            var outDir = Path.GetFullPath(args[3]);
            Directory.CreateDirectory(outDir);
            var scan = new SourceProfileGenerator().Scan(sourceRoot);
            IReadOnlyList<SourceProfileBundle> selected = scan.Profiles;
            if (deduplicateEpochs)
            {
                selected = scan.Profiles
                    .GroupBy(ProfileEpochFingerprint, StringComparer.Ordinal)
                    .Select(group => group
                        .OrderByDescending(item => UnityVersionComparer.IsStableRelease(item.UnityVersion))
                        .ThenByDescending(item => item.UnityVersion, UnityVersionComparer.Instance)
                        .First())
                    .OrderBy(item => item.MetadataVersion)
                    .ThenBy(item => item.UnityVersion, UnityVersionComparer.Instance)
                    .ToList();
            }

            foreach (var profile in selected)
            {
                var filePath = Path.Combine(outDir, $"{profile.UnityVersion}.profile.json");
                File.WriteAllText(filePath, SourceProfileJson.Serialize(profile));
                var cctor = Il2CppRuntimeLayout.FromProfile(profile)?.ClassCctorFinished;
                Console.WriteLine(
                    $"已生成 {Path.GetFileName(filePath)}：unity={profile.UnityVersion} "
                    + $"md={profile.MetadataVersion} cctor={(cctor is { } off ? $"0x{off:X}" : "?")} "
                    + $"结构体={profile.Layout.Structs.Count}");
            }

            Console.WriteLine(
                deduplicateEpochs
                    ? $"共扫描 {scan.Profiles.Count} 个版本，去重后生成 {selected.Count} 份规范代际画像到 {outDir}"
                    : $"共生成 {selected.Count} 份 Unity 源码画像到 {outDir}");
            return 0;
        }

        if (args.Length != 4)
        {
            throw new ArgumentException(
                "用法：source-profile <il2cpp 源码根> <Unity 版本> <输出 profile.json>\n"
                + "  或：source-profile --all <il2cpp 源码根> <输出目录>\n"
                + "  或：source-profile --epochs <il2cpp 源码根> <输出目录>");
        }

        var bundle = new SourceProfileGenerator().Generate(args[1], args[2]);
        var json = SourceProfileJson.Serialize(bundle);
        var directory = Path.GetDirectoryName(Path.GetFullPath(args[3]));
        if (!string.IsNullOrEmpty(directory))
        {
            Directory.CreateDirectory(directory);
        }

        File.WriteAllText(args[3], json);
        Console.WriteLine(
            $"已生成 {args[3]}：unity={bundle.UnityVersion} "
            + $"metadata={bundle.MetadataVersion} 结构体={bundle.Layout.Structs.Count}");
        return 0;
    }

    private static string ProfileEpochFingerprint(SourceProfileBundle profile)
    {
        string[] trackedStructs =
        [
            "Il2CppCodeRegistration",
            "Il2CppMetadataRegistration",
            "Il2CppCodeGenModule",
            "Il2CppTokenRangePair",
            "Il2CppRGCTXDefinition",
            "Il2CppFieldRef",
            "Il2CppClass",
            "MethodInfo",
            "Il2CppObject",
            "Il2CppDelegate",
            "Il2CppMulticastDelegate",
            "Il2CppArray",
            "Il2CppString",
            "FieldInfo",
            "Il2CppDefaults",
            "Il2CppType",
            "Il2CppRuntimeInterfaceOffsetPair"
        ];
        var sb = new StringBuilder();
        sb.Append("md=").Append(profile.MetadataVersion)
            .Append("|epoch=").Append(profile.Helper.CodegenEpoch);
        foreach (var name in trackedStructs)
        {
            var layout = CompiledLayoutLookup.Find(profile.CompiledLayouts, name);
            sb.Append('|').Append(name).Append('=');
            if (layout is null)
            {
                sb.Append("null");
                continue;
            }

            sb.Append(layout.Size).Append('{');
            foreach (var (field, offset) in layout.Fields.OrderBy(pair => pair.Key, StringComparer.Ordinal))
            {
                sb.Append(field).Append(':').Append(offset).Append(',');
            }

            sb.Append('}');
        }

        return sb.ToString();
    }

    /// <summary>
    /// 反汇编一段字节（诊断用）：`disasm &lt;ELF&gt; &lt;起始地址&gt; &lt;指令条数&gt;`。
    ///
    /// 查"产物里的语义错误是机器码本来如此，还是引擎弄丢的"时，这是最后一步定性手段——
    /// 例如 latch 上的循环条件判定：字节里有 `cbz/cbnz/cmp+b.cond` 而 IR 里没有 ⇒ 引擎缺陷。
    /// </summary>
    private static int Disassemble(string[] args)
    {
        if (args.Length != 4)
        {
            throw new ArgumentException("用法：disasm <二进制镜像> <起始地址(0x…)> <指令条数>");
        }

        var image = BinaryImageLoader.Load(args[1]);
        using var target = BinaryTargetFactory.Create(image);
        if (target.Decoder is null)
        {
            Console.Error.WriteLine(target.UnsupportedIsaReason ?? $"暂不支持架构 {image.Architecture} 的反汇编。");
            return 2;
        }

        var start = ParseUnsigned(args[2]);
        var count = checked((int)ParseUnsigned(args[3]));
        var stride = image.Architecture is BinaryArchitecture.X64 or BinaryArchitecture.X86
            ? 15
            : Math.Max(target.AbiSpec.InstructionAlignment, 4);
        var requestedBytes = checked(count * stride);
        var readStart = image.Architecture == BinaryArchitecture.Arm32 ? (start & ~1UL) : start;
        var availableBytes = image.ReadableMemoryRanges
            .Where(range => range.ContainsFileAddress(readStart))
            .Select(range => range.FileSize - (readStart - range.VirtualAddress))
            .DefaultIfEmpty((ulong)requestedBytes)
            .Max();
        var readBytes = (int)Math.Min((ulong)requestedBytes, availableBytes);
        var code = image.ReadBytes(readStart, Math.Max(readBytes, 1));
        var decoded = target.Decoder.Decode(code.Span, start, count);
        foreach (var instruction in decoded.Instructions)
        {
            Console.WriteLine(
                $"0x{instruction.Address:X}  {instruction.Mnemonic,-10} {instruction.OperandText}");
        }

        return 0;
    }

    private static int Fields(string[] args)
    {
        if (args.Length is < 5 or > 6)
        {
            throw new ArgumentException(
                "用法：fields <ELF> <global-metadata.dat> <script.json> <类型全名> [profile.json|none]");
        }

        using var session = new NativeDecompilerSession(
            args[1],
            args[2],
            args[3],
            "Assembly-CSharp.dll",
            sourceProfilePath: args.Length > 5 && args[5] != "none" ? args[5] : null);
        var facts = session.Facts;
        IInstanceFieldLookup lookup = session.Adapters;
        var wanted = args[4];
        foreach (var entry in facts.Types.OrderBy(item => item.Key))
        {
            var type = entry.Value.Value;
            var fullName = string.IsNullOrEmpty(type.Namespace)
                ? type.Name
                : $"{type.Namespace}.{type.Name}";
            if (!string.Equals(fullName, wanted, StringComparison.Ordinal))
            {
                continue;
            }

            var key = new Khymics.Decompiler.Model.TypeKey(
                type.AssemblyName,
                type.Namespace,
                type.Name);
            Console.WriteLine($"类型 {fullName}（偏移 0..512 里能查到的）:");
            var found = 0;
            for (var offset = 0; offset <= 512; offset++)
            {
                if (lookup.FindInstanceField(key, offset, null) is { } binding)
                {
                    Console.WriteLine($"  off={offset} → {binding.Key.Name} ({binding.Key.DeclaringType.Name}) {binding.Type}");
                    found++;
                }
            }

            Console.WriteLine($"  合计 {found} 个偏移命中");
            return 0;
        }

        Console.Error.WriteLine($"找不到类型 {wanted}");
        return 2;
    }

    private static int NativeDecompile(string[] args)
    {
        if (args.Length is < 6 or > 11)
        {
            throw new ArgumentException(
                "用法：native-decompile <ELF> <global-metadata.dat> <script.json> "
                + "<地址|token:值> <输出.cs> [镜像名] "
                + "[source-profile.json CodeRegistration|auto MetadataRegistration|auto "
                + "runtime-facts.json]");
        }

        using var session = new NativeDecompilerSession(
            args[1],
            args[2],
            args[3],
            args.Length >= 7 ? args[6] : "Assembly-CSharp.dll",
            sourceProfilePath: args.Length >= 8 ? args[7] : null,
            codeRegistrationAddress: args.Length >= 9
                ? ParseOptionalUnsigned(args[8])
                : null,
            metadataRegistrationAddress: args.Length >= 10
                ? ParseOptionalUnsigned(args[9])
                : null,
            runtimeFactEvidencePath: args.Length >= 11 ? args[10] : null);
        Console.Error.WriteLine(
            $"registration code=0x{session.Facts.CodeRegistration?.Value.Address:X} "
            + $"metadata=0x{session.Facts.MetadataRegistration?.Value.Address:X} "
            + $"usages={session.Facts.MetadataUsages.Count} "
            + $"modules={session.Facts.CodeGenModules.Count}");
        foreach (var item in session.Facts.Diagnostics.Items)
        {
            Console.Error.WriteLine($"{item.Code}: {item.Message}");
        }

        // 诊断（默认关）：IL2CPP_WARMUP=0xADDR[,0xADDR...] 先把这些地址解一遍再解目标，
        // 用来判定"同一进程里先前解过的方法是否影响后者结果"（顺序相关状态泄漏）。
        if (Environment.GetEnvironmentVariable("IL2CPP_WARMUP") is { Length: > 0 } warmup)
        {
            // IL2CPP_WARMUP_FRESH=1：预热走**另一个 session**——用来判定泄漏是"会话内的实例状态"
            // 还是"进程级静态状态"。
            if (Environment.GetEnvironmentVariable("IL2CPP_WARMUP_FRESH") == "1")
            {
                using var warmupSession = new NativeDecompilerSession(
                    args[1],
                    args[2],
                    args[3],
                    args.Length >= 7 ? args[6] : "Assembly-CSharp.dll",
                    sourceProfilePath: args.Length >= 8 ? args[7] : null);
                foreach (var item in warmup.Split(',', StringSplitOptions.RemoveEmptyEntries))
                {
                    try
                    {
                        _ = warmupSession.AnalyzeAddress(ParseUnsigned(item.Trim()));
                    }
                    catch (Exception warmupException)
                    {
                        Console.Error.WriteLine($"[warmup] {item} 失败：{warmupException.GetType().Name}");
                    }
                }
            }
            else
            {
                foreach (var item in warmup.Split(',', StringSplitOptions.RemoveEmptyEntries))
                {
                    try
                    {
                        _ = session.AnalyzeAddress(ParseUnsigned(item.Trim()));
                    }
                    catch (Exception warmupException)
                    {
                        Console.Error.WriteLine($"[warmup] {item} 失败：{warmupException.GetType().Name}");
                    }
                }
            }
        }

        var selector = args[4];
        var result = selector.StartsWith("token:", StringComparison.OrdinalIgnoreCase)
            ? session.AnalyzeToken(checked((uint)ParseUnsigned(selector[6..])))
            : session.AnalyzeAddress(ParseUnsigned(selector));
        var output = Path.GetFullPath(args[5]);
        Directory.CreateDirectory(Path.GetDirectoryName(output)!);
        File.WriteAllText(output, result.Emission.Source);
        File.WriteAllText(
            Path.Combine(Path.GetDirectoryName(output)!, "Il2CppIntrinsics.g.cs"),
            result.Emission.IntrinsicSupport);
        File.WriteAllText(
            Path.ChangeExtension(output, ".facts.json"),
            result.Emission.FactsJson);
        File.WriteAllText(
            Path.ChangeExtension(output, ".diagnostics.json"),
            result.Emission.DiagnosticsJson);
        if (result.Unit.Semantic is { } semantic)
        {
            File.WriteAllText(
                Path.ChangeExtension(output, ".semantic.txt"),
                DumpSemantic(semantic));
        }

        if (result.Unit.Ssa is { } ssa)
        {
            File.WriteAllText(
                Path.ChangeExtension(output, ".ssa.txt"),
                DumpSsa(ssa));
        }

        if (result.Unit.Structured is { } structured)
        {
            File.WriteAllText(
                Path.ChangeExtension(output, ".structured.txt"),
                DumpStructured(structured.Body, 0));
        }

        Console.WriteLine(output);
        return 0;
    }

    private static string DumpStructured(StructuredStatement statement, int indent)
    {
        var pad = new string(' ', indent);
        return statement switch
        {
            StructuredStatement.Block block =>
                string.Concat(block.Statements.Select(item => DumpStructured(item, indent))),
            StructuredStatement.If conditional =>
                pad + "if (" + FormatExpression(conditional.Condition) + ")\n"
                + DumpStructured(conditional.Then, indent + 2)
                + (conditional.Else is { } otherwise
                    ? pad + "else\n" + DumpStructured(otherwise, indent + 2)
                    : ""),
            StructuredStatement.Semantic semantic =>
                pad + FormatStatement(semantic.Statement) + "\n",
            StructuredStatement.Break => pad + "break\n",
            StructuredStatement.Continue => pad + "continue\n",
            StructuredStatement.Goto jump => pad + "goto " + jump.TargetLabel + "\n",
            StructuredStatement.Label label => pad + label.Name + ":\n",
            StructuredStatement.While loop =>
                pad + "while (" + FormatExpression(loop.Condition) + ")\n"
                + DumpStructured(loop.Body, indent + 2),
            StructuredStatement.DoWhile loop =>
                pad + "do\n"
                + DumpStructured(loop.Body, indent + 2)
                + pad + "while (" + FormatExpression(loop.Condition) + ")\n",
            StructuredStatement.For loop =>
                pad + "for (" + FormatStatement(loop.Initializer) + "; " + FormatExpression(loop.Condition) + "; " + FormatStatement(loop.Iterator) + ")\n"
                + DumpStructured(loop.Body, indent + 2),
            StructuredStatement.Switch selection =>
                pad + "switch (" + FormatExpression(selection.Selector) + ")\n"
                + string.Concat(selection.Cases.Select(item =>
                    pad + "  case " + string.Join(", ", item.Matches.Select(FormatExpression)) + "\n"
                    + DumpStructured(item.Body, indent + 4)))
                + (selection.Default.Statements.Length == 0
                    ? ""
                    : pad + "  default\n" + DumpStructured(selection.Default, indent + 4)),
            _ => pad + statement.GetType().Name + "\n"
        };
    }

    /// <summary>SSA 层每条操作的输入/输出值及其类型，用来排查类型推断把寄存器定错型的问题。</summary>
    private static string DumpSsa(SsaMethod method)
    {
        var builder = new StringBuilder();
        string Value(SsaValueId id) =>
            method.Values.TryGetValue(id, out var value)
                ? $"{value.Variable}#{value.Version}:{value.Type.GetType().Name}"
                  + (value.Type is TypeConstraint.Integer integer ? $"{integer.Width}" : "")
                  + (value.Type is TypeConstraint.Float real ? $"{real.Width}" : "")
                  + (value.Constant is { } constant ? $"={constant}" : "")
                : id.ToString();
        foreach (var block in method.Blocks.Values.OrderBy(item => item.Id.Id))
        {
            builder.Append(CultureInfo.InvariantCulture, $"B{block.Id.Id}:\n");
            foreach (var operation in block.Operations)
            {
                var outputs = string.Join(", ", operation.Outputs.Select(Value));
                var inputs = string.Join(
                    ", ",
                    operation.Inputs.Select(Value)
                        .Concat(operation.PhiInputs.Select(input =>
                            $"{Value(input.Value)}@b{input.Predecessor.Id}")));
                var mnemonic = operation.Attributes?.GetValueOrDefault("mnemonic") ?? "";
                var kills = operation.Kills.IsDefaultOrEmpty
                    ? ""
                    : " kills=" + string.Join(",", operation.Kills.Select(Value));
                builder.Append(
                    CultureInfo.InvariantCulture,
                    $"  {operation.SourceOperation} {operation.Opcode} {mnemonic}: [{outputs}] <- [{inputs}]{kills}\n");
            }
        }

        return builder.ToString();
    }

    private static string DumpSemantic(SemanticMethod method) => SemanticDump.Render(method);

    private static string FormatStatement(SemanticStatement statement) => SemanticDump.Statement(statement);

    private static string FormatExpression(SemanticExpression? expression) => SemanticDump.Expression(expression);

    /// <summary>
    /// 全语料统计调用打给了谁，按目标所在节分组。
    ///
    /// 产物里 `call.unknown` 成千上万，但它们不是一类东西：落在托管代码节的是没查到的托管
    /// 方法（script.json 里本该有），落在 <c>.text</c> 的是 libil2cpp 自己的运行时 helper
    /// （编译器插的，源码里根本没有，该整块消掉）。混在一起数就分不清哪边值得动手。
    /// </summary>
    private static int ResolveAudit(string[] args)
    {
        if (args.Length is < 4 or > 7)
        {
            throw new ArgumentException(
                "用法：resolve-audit <ELF> <global-metadata.dat> <script.json> "
                + "[镜像名] [source-profile.json] [方法数上限]");
        }

        using var session = new NativeDecompilerSession(
            args[1],
            args[2],
            args[3],
            args.Length >= 5 ? args[4] : "Assembly-CSharp.dll",
            sourceProfilePath: args.Length >= 6 && !string.Equals(
                args[5],
                "none",
                StringComparison.OrdinalIgnoreCase)
                ? args[5]
                : null);
        var limit = args.Length >= 7
            ? int.Parse(args[6], CultureInfo.InvariantCulture)
            : int.MaxValue;
        var sections = session.Image.Sections
            .Where(section => section.Address != 0 && section.Size != 0)
            .OrderBy(section => section.Address)
            .ToArray();
        var managed = session.Methods.Select(record => record.Address).ToHashSet();
        var byTarget = new Dictionary<ulong, int>();
        var indirect = 0;
        var direct = 0;
        var analyzed = 0;
        foreach (var record in session.Methods
            .OrderBy(record => record.Address)
            .Take(limit))
        {
            SsaMethod? ssa;
            try
            {
                ssa = session.AnalyzeAddress(record.Address).Unit.Ssa;
            }
            catch (Exception exception) when (exception is not OutOfMemoryException)
            {
                continue;
            }

            if (ssa is null)
            {
                continue;
            }

            analyzed++;
            foreach (var operation in ssa.Blocks
                .SelectMany(block => block.Value.Operations)
                .Where(operation => operation.Opcode
                    is MachineOpcode.Call or MachineOpcode.TailCall))
            {
                if (operation.Attributes is not null
                    && operation.Attributes.TryGetValue("target", out var text)
                    && ulong.TryParse(
                        text.AsSpan(text.StartsWith("0x", StringComparison.Ordinal) ? 2 : 0),
                        NumberStyles.HexNumber,
                        CultureInfo.InvariantCulture,
                        out var target))
                {
                    direct++;
                    byTarget[target] = byTarget.GetValueOrDefault(target) + 1;
                }
                else
                {
                    indirect++;
                }
            }
        }

        Console.WriteLine(
            $"分析 {analyzed} 个方法：直接调用 {direct} 处（{byTarget.Count} 个不同目标）、"
            + $"间接调用 {indirect} 处");
        var bySection = byTarget
            .GroupBy(pair => SectionOf(pair.Key))
            .Select(group => (
                Section: group.Key,
                Sites: group.Sum(pair => pair.Value),
                Targets: group.Count(),
                Managed: group.Count(pair => managed.Contains(pair.Key))))
            .OrderByDescending(item => item.Sites);
        Console.WriteLine("\n=== 按目标所在节 ===");
        foreach (var item in bySection)
        {
            Console.WriteLine(
                $"{item.Section,-16} 调用点 {item.Sites,-7} 不同目标 {item.Targets,-6}"
                + $" 其中本镜像托管方法 {item.Managed}");
        }

        Console.WriteLine("\n=== 打得最多的非托管目标 ===");
        foreach (var pair in byTarget
            .Where(pair => !managed.Contains(pair.Key))
            .OrderByDescending(pair => pair.Value)
            .Take(25))
        {
            Console.WriteLine(
                $"0x{pair.Key:X}  {pair.Value,-6} {SectionOf(pair.Key)}");
        }

        return 0;

        string SectionOf(ulong address) => sections
            .LastOrDefault(section => section.Address <= address
                && address < section.Address + section.Size)
            ?.Name ?? "(节外)";
    }

    /// <summary>
    /// 查一个方法里每一处访存到底落在哪个地址上，以及那个地址算不算已认下的 usage 槽。
    ///
    /// 产物里满屏 <c>load.unknown</c> 时，光看 C# 分不清是三种原因里的哪一种：槽没被扫出来、
    /// 有效地址算错了、还是 GOT 那层间接没跟下去。这里把三者分开列出来。
    /// </summary>
    private static int UsageProbe(string[] args)
    {
        if (args.Length is < 5 or > 7)
        {
            throw new ArgumentException(
                "用法：usage-probe <ELF> <global-metadata.dat> <script.json> <地址> "
                + "[镜像名] [source-profile.json]");
        }

        using var session = new NativeDecompilerSession(
            args[1],
            args[2],
            args[3],
            args.Length >= 6 ? args[5] : "Assembly-CSharp.dll",
            sourceProfilePath: args.Length >= 7 ? args[6] : null);
        var usages = session.Facts.MetadataUsages;
        Console.WriteLine($"已认下的 usage 槽：{usages.Count} 个");

        var ssa = session.AnalyzeAddress(ParseUnsigned(args[4])).Unit.Ssa
            ?? throw new InvalidOperationException("该方法没有 SSA。");
        var resolvedByEffective = 0;
        var resolvedByBase = 0;
        var unresolved = 0;
        foreach (var operation in ssa.Blocks
            .SelectMany(block => block.Value.Operations)
            .Where(operation => operation.Opcode
                is MachineOpcode.Load or MachineOpcode.Store or MachineOpcode.Address))
        {
            var displacement = operation.Attributes is not null
                && operation.Attributes.TryGetValue("displacement", out var text)
                && long.TryParse(text, CultureInfo.InvariantCulture, out var value)
                    ? value
                    : 0L;
            var bases = operation.Inputs
                .Select(input => ssa.Values.GetValueOrDefault(input)?.Constant)
                .Where(constant => constant is not null)
                .Select(constant => constant!.Value)
                .Distinct()
                .ToArray();
            if (bases.Length == 0)
            {
                continue;
            }

            var effective = bases
                .Select(origin => unchecked(origin + (ulong)displacement))
                .ToArray();
            var hitEffective = effective.Where(address => Describe(address) is not null)
                .ToArray();
            var hitBase = bases.Where(address => Describe(address) is not null).ToArray();
            if (hitEffective.Length > 0)
            {
                resolvedByEffective++;
            }
            else if (hitBase.Length > 0)
            {
                resolvedByBase++;
            }
            else
            {
                unresolved++;
            }

            Console.WriteLine(
                $"{operation.Opcode} 输入["
                + string.Join(
                    " ",
                    operation.Inputs.Select(input =>
                        ssa.Values.GetValueOrDefault(input) is { } value
                            ? $"{value.Variable}#{value.Version}"
                                + (value.Constant is { } c ? $"=0x{c:X}" : "=?")
                            : "?"))
                + $"] 出["
                + string.Join(
                    " ",
                    operation.Outputs.Select(output =>
                        ssa.Values.GetValueOrDefault(output) is { } value
                            ? $"{value.Variable}#{value.Version}"
                                + (value.Constant is { } c ? $"=0x{c:X}" : "=?")
                            : "?"))
                + $"] 位移 {displacement}"
                + $" → 有效 {string.Join(",", effective.Select(v => $"0x{v:X}"))}"
                + $" 有效命中[{string.Join(",", hitEffective.Select(Describe))}]"
                + $" 裸基址命中[{string.Join(",", hitBase.Select(Describe))}]");
        }

        Console.WriteLine(
            $"合计：有效地址命中 {resolvedByEffective}、只有裸基址命中 {resolvedByBase}、"
            + $"都不命中 {unresolved}");
        return 0;

        string? Describe(ulong address)
        {
            if (usages.TryGetValue(address, out var direct))
            {
                return $"槽:{direct.Value.Kind}#{direct.Value.Index}";
            }

            if (session.Image.TryGetRelocationTarget(address, out var target)
                && usages.TryGetValue(target, out var indirect))
            {
                return $"GOT→0x{target:X}:{indirect.Value.Kind}#{indirect.Value.Index}";
            }

            return null;
        }
    }

    /// <summary>
    /// 对账镜像里的异常事实：<c>.eh_frame</c> 的 FDE 带出 LSDA 指针，LSDA 给出调用点区间、
    /// 落地点与动作链。这些都是目标自带的，不含推断。
    ///
    /// 报告刻意把"没有 LSDA"与"有 LSDA 但解码不自证"分开列：前者是方法真的不含异常处理，
    /// 后者是我们读不动，混在一起会把缺口伪装成没有缺口。合并数按落地点分组——源码级的一个
    /// try 会被编译成若干条相邻调用点，落地点相同的那些本属同一个 try。
    /// </summary>
    private static int ExceptionAudit(string[] args)
    {
        if (args.Length is < 3 or > 5)
        {
            throw new ArgumentException(
                "用法：eh-audit <二进制镜像> <script.json> [镜像名] [方法地址]");
        }

        var image = BinaryImageLoader.Load(args[1]);
        var imageName = args.Length >= 4 ? args[3] : "Assembly-CSharp.dll";
        if (args.Length >= 5)
        {
            return ExceptionAuditDetail(image, args[2], imageName, args[4]);
        }

        var methods = ScriptMethodCatalog.ReadInFileOrder(args[2])
            .Where(record => string.Equals(
                record.ImageName,
                imageName,
                StringComparison.OrdinalIgnoreCase))
            .ToArray();
        var fdes = EhFrameReader.Parse(image).Fdes
            .GroupBy(fde => fde.StartAddress)
            .ToDictionary(group => group.Key, group => group.First());

        var withoutFde = 0;
        var withoutLsda = 0;
        var undecodable = 0;
        var withRegions = 0;
        var callSites = 0L;
        var callSitesWithoutCall = 0L;
        var rawPads = 0L;
        var merged = 0L;
        var cleanupRegions = 0L;
        var catchRegions = 0L;
        var catchAnyRegions = 0L;
        var typedCatchRegions = 0L;
        var unresolvedCatchRegions = 0L;
        var mostRegions = 0;
        var mostRegionsMethod = string.Empty;
        var mergeHistogram = new SortedDictionary<int, int>();
        foreach (var record in methods)
        {
            if (!fdes.TryGetValue(record.Address, out var fde))
            {
                withoutFde++;
                continue;
            }

            if (fde.LsdaAddress is not { } lsdaAddress)
            {
                withoutLsda++;
                continue;
            }

            var table = EhFrameReader.TryReadLsda(
                image,
                lsdaAddress,
                fde.StartAddress,
                checked(fde.StartAddress + fde.AddressRange));
            if (table is null)
            {
                undecodable++;
                continue;
            }

            var pads = table.CallSites.Where(site => site.LandingPad != 0).ToArray();
            if (pads.Length == 0)
            {
                withoutLsda++;
                continue;
            }

            withRegions++;
            callSites += pads.Length;
            callSitesWithoutCall += pads.Count(site => !ContainsCall(image, site));
            rawPads += pads.Select(site => site.LandingPad).Distinct().Count();

            // 编译器给每个 invoke 各发一个 4 字节落地点，内容只是一条跳往真正处理器的分支。
            // 按原始落地点分组会把一个源码级 try 拆成几十个，所以先把蹦床链折叠掉。
            var groups = pads
                .GroupBy(site => FoldLandingPad(
                    image,
                    site.LandingPad,
                    fde.StartAddress,
                    fde.EndAddress))
                .ToArray();
            merged += groups.Length;
            mergeHistogram[groups.Length] = mergeHistogram.GetValueOrDefault(groups.Length) + 1;
            if (groups.Length > mostRegions)
            {
                mostRegions = groups.Length;
                mostRegionsMethod = record.Method.ToString();
            }

            foreach (var group in groups)
            {
                if (group.All(site => site.IsCleanupOnly))
                {
                    cleanupRegions++;
                    continue;
                }

                catchRegions++;
                if (group.Any(site => site.CatchesAnything))
                {
                    catchAnyRegions++;
                }
                else if (group.Any(site => site.HasUnresolvedCatchType))
                {
                    unresolvedCatchRegions++;
                }
                else
                {
                    typedCatchRegions++;
                }
            }
        }

        Console.WriteLine($"镜像 {imageName}：方法 {methods.Length}");
        Console.WriteLine($"  .eh_frame 无 FDE：{withoutFde}");
        Console.WriteLine($"  无异常处理（FDE 不带 LSDA 或无落地点）：{withoutLsda}");
        Console.WriteLine($"  有 LSDA 但解码不自证：{undecodable}");
        Console.WriteLine($"  带异常区域：{withRegions}");
        Console.WriteLine($"  调用点区间：{callSites}"
            + $"，其中区间内不含任何调用指令：{callSitesWithoutCall}");
        Console.WriteLine($"  原始落地点：{rawPads}（编译器逐 invoke 发的蹦床）");
        Console.WriteLine($"  折叠蹦床后的处理器：{merged}"
            + $"（每个处理器平均 {(merged == 0 ? 0 : (double)callSites / merged):F1} 条调用点）");
        Console.WriteLine($"    仅清理（finally）：{cleanupRegions}");
        Console.WriteLine($"    捕获（catch）：{catchRegions}"
            + $"，其中确证不带类型过滤 {catchAnyRegions}"
            + $"、类型已解析 {typedCatchRegions}"
            + $"、类型槽待动态重定位 {unresolvedCatchRegions}");
        Console.WriteLine($"  单方法最多区域：{mostRegions}（{mostRegionsMethod}）");
        Console.WriteLine("  每方法处理器数分布：");
        foreach (var (count, methodCount) in mergeHistogram)
        {
            Console.WriteLine($"    {count} 个处理器：{methodCount} 个方法");
        }

        return 0;
    }

    /// <summary>
    /// 这个受保护区间里有没有调用指令。C++ 异常只由调用发起，所以不含调用的区间不可能抛；
    /// 用它核对"只给以调用收尾的块连异常边"这条收紧是否会漏掉真实的落地点。
    /// </summary>
    private static bool ContainsCall(IBinaryImage image, LsdaCallSite site)
    {
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return false;
        }

        for (var address = site.Start; address + sizeof(uint) <= site.End; address += sizeof(uint))
        {
            uint word;
            try
            {
                word = BinaryPrimitives.ReadUInt32LittleEndian(
                    image.ReadBytes(address, sizeof(uint)).Span);
            }
            catch (InvalidDataException)
            {
                return false;
            }

            if (RawArm64Decoder.DecodeWord(word, address).NormalizedMnemonic is "bl" or "blr")
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 把落地点沿无条件直接分支链折叠到真正的处理器入口。
    ///
    /// clang 给每个 <c>invoke</c> 发一个独立落地点，内容常常只有一条跳往公共处理器的
    /// <c>b</c>。不折叠就会把源码里的一个 <c>try</c> 认成几十个。只跟直接分支、只在函数
    /// 体内跟，遇到别的指令立刻停下——多跟一步都是猜。
    /// </summary>
    private static ulong FoldLandingPad(
        IBinaryImage image,
        ulong landingPad,
        ulong functionStart,
        ulong functionEnd)
    {
        if (image.Architecture != BinaryArchitecture.AArch64)
        {
            return landingPad;
        }

        var visited = new HashSet<ulong>();
        var current = landingPad;
        while (visited.Add(current))
        {
            if (current < functionStart || functionEnd - current < sizeof(uint))
            {
                break;
            }

            uint word;
            try
            {
                word = BinaryPrimitives.ReadUInt32LittleEndian(
                    image.ReadBytes(current, sizeof(uint)).Span);
            }
            catch (InvalidDataException)
            {
                break;
            }

            var decoded = RawArm64Decoder.DecodeWord(word, current);
            if (decoded.NormalizedMnemonic != "b"
                || decoded.BranchTarget is not { } target
                || target < functionStart
                || target >= functionEnd)
            {
                break;
            }

            current = target;
        }

        return current;
    }

    /// <summary>
    /// 单方法的原始异常表，用来判断"落地点相同即同一个 try"这个假设成不成立：
    /// 落地点各不相同、但相隔很近又都汇合到同一处，说明是编译器逐 invoke 发的中转块，
    /// 那就得按汇合点而不是按落地点来归并。
    /// </summary>
    private static int ExceptionAuditDetail(
        IBinaryImage image,
        string scriptPath,
        string imageName,
        string addressText)
    {
        var address = Convert.ToUInt64(
            addressText.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
                ? addressText[2..]
                : addressText,
            16);
        var record = ScriptMethodCatalog.ReadInFileOrder(scriptPath)
            .FirstOrDefault(item => item.Address == address
                && string.Equals(item.ImageName, imageName, StringComparison.OrdinalIgnoreCase))
            ?? throw new ArgumentException($"script.json 里没有 0x{address:X} 这个方法。");
        var fde = EhFrameReader.Parse(image).Fdes
            .FirstOrDefault(item => item.StartAddress == address)
            ?? throw new ArgumentException($"0x{address:X} 没有 FDE。");
        if (fde.LsdaAddress is not { } lsdaAddress)
        {
            Console.WriteLine($"{record.Method}：FDE 不带 LSDA，方法内没有异常处理。");
            return 0;
        }

        var table = EhFrameReader.TryReadLsda(
            image,
            lsdaAddress,
            fde.StartAddress,
            fde.EndAddress);
        if (table is null)
        {
            Console.WriteLine($"{record.Method}：LSDA 0x{lsdaAddress:X} 解码不自证。");
            return 2;
        }

        Console.WriteLine(
            $"{record.Method}  函数 [0x{fde.StartAddress:X}, 0x{fde.EndAddress:X})  "
            + $"LSDA 0x{lsdaAddress:X}  落地点基址 0x{table.LandingPadBase:X}");
        Console.WriteLine(
            $"类型表编码 0x{table.TypeEncoding:X2}  类型表基址 "
            + (table.TypeTableBase == 0 ? "无" : $"0x{table.TypeTableBase:X}"));
        if (table.TypeTableBase != 0)
        {
            // 逐项打出原始字节与解出的地址，用来核对基址与下标方向算得对不对：
            // 全零很可能是真的 catch(...)，也可能是基址算错落到了空白处。
            var width = (table.TypeEncoding & 0x0F) switch
            {
                0x00 => image.PointerSize,
                0x02 or 0x0A => 2,
                0x03 or 0x0B => 4,
                0x04 or 0x0C => 8,
                _ => 0
            };
            for (var index = 1; index <= 4 && width > 0; index++)
            {
                var slot = table.TypeTableBase - (ulong)(index * width);
                string raw;
                try
                {
                    raw = Convert.ToHexString(image.ReadBytes(slot, width).Span);
                }
                catch (InvalidDataException)
                {
                    break;
                }

                Console.WriteLine($"  类型表[{index}] @0x{slot:X} 原始字节 {raw}");
            }
        }

        Console.WriteLine($"调用点 {table.CallSites.Length} 条，落地点 {table.LandingPads.Length} 个");
        foreach (var site in table.CallSites)
        {
            var actions = site.Actions.IsEmpty
                ? "cleanup"
                : string.Join(
                    " | ",
                    site.Actions.Select(action => action switch
                    {
                        { IsCleanup: true } => "cleanup",
                        { CatchesAnything: true } => $"catch(任意) filter={action.Filter}",
                        { TypeInfoResolved: false } =>
                            $"catch(类型槽 0x{action.TypeInfoAddress:X} 待重定位) "
                            + $"filter={action.Filter}",
                        _ => $"catch(0x{action.TypeInfoAddress:X}) filter={action.Filter}"
                    }));
            Console.WriteLine(
                $"  [0x{site.Start:X}, 0x{site.End:X}) -> "
                + (site.LandingPad == 0 ? "传播" : $"0x{site.LandingPad:X}")
                + $"  {actions}");
        }

        return 0;
    }

    /// <summary>
    /// 把整个镜像的方法全部导出。发射器为每个方法生成 <c>partial</c> 类，所以一方法一文件
    /// 落在同一命名空间下可以合并编译。报告如实分列：出了代码、结构化到什么程度、
    /// 以及哪些方法整个失败——失败不许静默跳过。
    /// </summary>
    /// <summary>成员表读得对不对，得能直接看：打印表统计与某个类型的成员原始下标。</summary>
    private static int MetadataMembers(string[] args)
    {
        if (args.Length is < 2 or > 4)
        {
            throw new ArgumentException(
                "用法：metadata-members <global-metadata.dat> [类型全名] [ELF] ");
        }

        var metadata = GlobalMetadata.Load(args[1]);
        if (!MetadataMemberReader.TryRead(metadata, out var model, out var reason)
            || model is null)
        {
            Console.Error.WriteLine($"读不出完整成员表：{reason}");
            return 3;
        }

        Console.WriteLine($"metadata version {model.Version}");
        Console.WriteLine(
            $"types={model.Types.Length} methods={model.Methods.Length} "
            + $"fields={model.Fields.Length} parameters={model.Parameters.Length} "
            + $"properties={model.Properties.Length} events={model.Events.Length} "
            + $"images={model.Images.Length} nested={model.NestedTypeIndices.Length} "
            + $"interfaces={model.InterfaceTypeIndices.Length} "
            + $"genericContainers={model.GenericContainers.Length} "
            + $"genericParameters={model.GenericParameters.Length}");
        foreach (var image in model.Images)
        {
            Console.WriteLine(
                $"  image {image.Index}: {image.Name} types=[{image.TypeStart},"
                + $"{image.TypeStart + image.TypeCount})");
        }

        if (args.Length < 3)
        {
            return 0;
        }

        var target = model.Types.FirstOrDefault(type =>
            string.Equals(type.FullName, args[2], StringComparison.Ordinal));
        if (target is null)
        {
            Console.Error.WriteLine($"没有类型 {args[2]}");
            return 4;
        }

        Console.WriteLine(
            $"{target.FullName} #{target.Index} flags=0x{target.Flags:X} "
            + $"bitfield=0x{target.Bitfield:X} parent(typeIndex)={target.ParentTypeIndex} "
            + $"generic={target.GenericContainerIndex}");
        foreach (var field in Enumerable
            .Range(target.Fields.Start, target.Fields.Count)
            .Where(index => index < model.Fields.Length)
            .Select(index => model.Fields[index]))
        {
            Console.WriteLine($"  field {field.Index} {field.Name} typeIndex={field.TypeIndex}");
        }

        foreach (var method in Enumerable
            .Range(target.Methods.Start, target.Methods.Count)
            .Where(index => index < model.Methods.Length)
            .Select(index => model.Methods[index]))
        {
            Console.WriteLine(
                $"  method {method.Index} {method.Name} flags=0x{method.Flags:X} "
                + $"return={method.ReturnTypeIndex} params={method.ParameterStart}"
                + $"+{method.ParameterCount} token=0x{method.Token:X}");
            for (var slot = 0; slot < method.ParameterCount; slot++)
            {
                var index = method.ParameterStart + slot;
                if (index >= 0 && index < model.Parameters.Length)
                {
                    var parameter = model.Parameters[index];
                    Console.WriteLine(
                        $"    param {index} '{parameter.Name}' typeIndex={parameter.TypeIndex} "
                        + $"token=0x{parameter.Token:X}");
                }
            }
        }

        return 0;
    }

    /// <summary>
    /// 按类型导出：一个类型一个 <c>.cs</c>，成员表由 global-metadata 定，方法体由反编译填。
    /// 像游戏源码那样一类一份脚本，不要一个函数一个文件。
    ///
    /// 成员表先由 metadata 定下来，反编译只决定方法体是真代码还是一句抛出——一个方法
    /// 反编译失败不等于它从类型里消失。
    /// </summary>
    /// <summary>selfaudit &lt;ELF&gt; &lt;metadata&gt; &lt;script.json&gt; &lt;导出目录&gt; &lt;镜像名&gt; &lt;profile&gt; [fix]：只用这个游戏自己的元数据（其余程序集发射成桩）编译已有的导出目录，错误写到 &lt;导出目录&gt;.selfaudit；带 fix 时先跑导出的收尾。</summary>
    private static int SelfAudit(string[] args)
    {
        var runFix = false;
        var allowLossyFixes = false;
        var blockScopedNamespaces = false;
        var positional = new List<string>(args.Length);
        for (var i = 0; i < args.Length; i++)
        {
            var arg = args[i];
            if (i >= 7 && string.Equals(arg, "fix", StringComparison.OrdinalIgnoreCase))
            {
                runFix = true;
            }
            else if (string.Equals(arg, "--fix", StringComparison.OrdinalIgnoreCase))
            {
                runFix = true;
            }
            else if (string.Equals(arg, "--allow-lossy-fixes", StringComparison.OrdinalIgnoreCase))
            {
                allowLossyFixes = true;
            }
            else if (string.Equals(arg, "--block-scoped-namespaces", StringComparison.OrdinalIgnoreCase))
            {
                blockScopedNamespaces = true;
            }
            else if (arg.StartsWith("--", StringComparison.Ordinal))
            {
                throw new ArgumentException($"selfaudit 未知选项：{arg}");
            }
            else
            {
                positional.Add(arg);
            }
        }

        if (positional.Count < 7)
        {
            Console.Error.WriteLine("用法：selfaudit <ELF> <metadata> <script.json|none> <导出目录> <镜像名> <profile|auto|none> [fix|--fix] [--allow-lossy-fixes] [--block-scoped-namespaces]");
            return 1;
        }

        var output = Path.GetFullPath(positional[4]);
        var imageName = positional[5];
        var scriptPath = string.Equals(positional[3], "none", StringComparison.OrdinalIgnoreCase) ? null : positional[3];
        using var session = new NativeDecompilerSession(positional[1], positional[2], scriptPath, imageName, sourceProfilePath: ParseProfileArg(positional[6]), allowEmptyImage: true);
        var model = session.MetadataMembers;
        if (model is null || session.Facts.MetadataRegistration?.Value.Types is not { Count: > 0 } types)
        {
            Console.Error.WriteLine("读不出完整成员表或 MetadataRegistration.types。");
            return 3;
        }

        var graph = new Il2CppTypeGraph(session.Image, types, model.Types.Length);
        var naming = new MetadataTypeNaming(model, graph);
        var attributes = session.CustomAttributes ?? CustomAttributeCatalog.Read(session.Metadata, model, graph);
        var friendMap = session.FriendAssemblyMap ?? attributes.GetInternalsVisibleTo();
        var clock = System.Diagnostics.Stopwatch.StartNew();
        var references = Khymics.Decompiler.Emit.ExportStubReferences.Build(
            model,
            new CSharpTypeShellEmitter(model, naming, attributes, blockScopedNamespaces),
            type => Owns(model, type, imageName),
            out var companions,
            friendMap,
            Path.GetFileNameWithoutExtension(imageName));
        Console.WriteLine($"桩 {clock.Elapsed.TotalSeconds:F1} 秒");

        var parseOptions = new Microsoft.CodeAnalysis.CSharp.CSharpParseOptions(Microsoft.CodeAnalysis.CSharp.LanguageVersion.Latest);
        var trees = BuildExportWorkTrees(output, companions, parseOptions, out _, out _);

        if (runFix)
        {
            var fixMode = allowLossyFixes
                ? ExportCompileFixMode.AllowLossy
                : ExportCompileFixMode.SafeOnly;
            var modifiedPaths = new HashSet<string>(StringComparer.Ordinal);
            Console.WriteLine($"访问性放宽：{Khymics.Decompiler.Emit.ExportAccessWidening.Apply(trees, references, tree => { if (IsEditableExportTree(tree)) { modifiedPaths.Add(tree.FilePath); } })} 处声明");
            Console.WriteLine($"按编译诊断补写（{fixMode}）：{Khymics.Decompiler.Emit.ExportCompileFixes.Apply(trees, references, tree => { if (IsEditableExportTree(tree)) { modifiedPaths.Add(tree.FilePath); } }, fixMode)} 处（{clock.Elapsed.TotalSeconds:F1} 秒）");
            foreach (var tree in trees)
            {
                if (IsEditableExportTree(tree) && modifiedPaths.Contains(tree.FilePath))
                {
                    File.WriteAllText(tree.FilePath, tree.GetRoot().ToFullString());
                }
            }
        }

        var errors = Khymics.Decompiler.Emit.ExportCompileFixes.Errors(trees, output, references);
        Console.WriteLine($"编译 {clock.Elapsed.TotalSeconds:F1} 秒，错误 {errors.Count}");
        File.WriteAllLines(output.TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar) + ".selfaudit", errors);
        return errors.Count == 0 ? 0 : 2;
    }

    /// <summary>widen &lt;导出目录&gt;：单独跑导出的最后一步（已有的导出目录上试放宽访问性）。</summary>
    private static int WidenExport(string[] args)
    {
        if (args.Length < 2 || string.IsNullOrWhiteSpace(args[1]))
        {
            Console.Error.WriteLine("用法：widen <导出目录>");
            return 1;
        }

        Console.WriteLine($"访问性放宽：{Khymics.Decompiler.Emit.ExportAccessWidening.Apply(args[1])} 处声明");
        return 0;
    }

    private static int ExportProject(string[] args)
    {
        var allowLossyFixes = false;
        var blockScopedNamespaces = false;
        var emitProjectFiles = true;
        var strictCompile = false;
        var methodBudget = ExportMethodTimeBudget;
        var positional = new List<string>(args.Length);
        for (var i = 0; i < args.Length; i++)
        {
            var arg = args[i];
            if (string.Equals(arg, "--allow-lossy-fixes", StringComparison.OrdinalIgnoreCase))
            {
                allowLossyFixes = true;
            }
            else if (string.Equals(arg, "--block-scoped-namespaces", StringComparison.OrdinalIgnoreCase))
            {
                blockScopedNamespaces = true;
            }
            else if (string.Equals(arg, "--no-project-files", StringComparison.OrdinalIgnoreCase))
            {
                emitProjectFiles = false;
            }
            else if (string.Equals(arg, "--strict-compile", StringComparison.OrdinalIgnoreCase))
            {
                strictCompile = true;
            }
            else if (string.Equals(arg, "--method-budget", StringComparison.OrdinalIgnoreCase))
            {
                if (i + 1 >= args.Length
                    || !double.TryParse(args[i + 1], NumberStyles.Float, CultureInfo.InvariantCulture, out var seconds)
                    || seconds <= 0)
                {
                    throw new ArgumentException("--method-budget 需要正数秒值（例如 --method-budget 30）。");
                }

                methodBudget = TimeSpan.FromSeconds(seconds);
                i++;
            }
            else if (arg.StartsWith("--method-budget=", StringComparison.OrdinalIgnoreCase))
            {
                var raw = arg["--method-budget=".Length..];
                if (!double.TryParse(raw, NumberStyles.Float, CultureInfo.InvariantCulture, out var seconds) || seconds <= 0)
                {
                    throw new ArgumentException("--method-budget 需要正数秒值（例如 --method-budget=30）。");
                }

                methodBudget = TimeSpan.FromSeconds(seconds);
            }
            else if (arg.StartsWith("--", StringComparison.Ordinal))
            {
                throw new ArgumentException($"未知选项：{arg}（支持 --allow-lossy-fixes、--block-scoped-namespaces、--no-project-files、--strict-compile、--method-budget <秒>）");
            }
            else
            {
                positional.Add(arg);
            }
        }

        if (positional.Count < 3)
        {
            throw new ArgumentException(
                "用法：\n"
                + "  1) 一键模式：export [选项] <game.apk|game.aab|game.xapk|游戏目录> <输出目录> [镜像名|all] [source-profile.json|auto|none] [过滤]\n"
                + "  2) 无转储模式：export [选项] <ELF> <global-metadata.dat> <输出目录> [镜像名|all] [source-profile.json|auto|none] [过滤]\n"
                + "  3) 经典模式：export [选项] <ELF> <global-metadata.dat> <script.json|none> <输出目录> [镜像名|all] [source-profile.json|auto|none] [过滤]\n"
                + "  选项：--allow-lossy-fixes --block-scoped-namespaces --no-project-files --strict-compile --method-budget <秒>");
        }

        ResolvedGameInput? ownedContainer = null;
        try
        {
            string elfPath;
            string metadataPath;
            string? scriptJsonPath;
            string outputRoot;
            string imageSpec;
            string? profilePath;
            string? filterSpec;
            string solutionName;

            if (ResolvedGameInput.IsSingleContainerInput(positional[1]))
            {
                if (positional.Count > 6)
                {
                    throw new ArgumentException("一键模式最多接受 5 个位置参数：<容器或目录> <输出目录> [镜像名|all] [profile|auto|none] [过滤]");
                }

                ownedContainer = ResolvedGameInput.ResolveContainer(positional[1]);
                elfPath = ownedContainer.BinaryPath;
                metadataPath = ownedContainer.MetadataPath;
                scriptJsonPath = ownedContainer.ScriptJsonPath;
                outputRoot = Path.GetFullPath(positional[2]);
                imageSpec = positional.Count >= 4 ? positional[3] : "auto";
                profilePath = ParseProfileArg(positional.Count >= 5 ? positional[4] : "auto");
                filterSpec = positional.Count >= 6 ? positional[5] : null;
                solutionName = ownedContainer.DisplayName;
                Console.WriteLine($"一键解析输入：{ownedContainer.DisplayName} -> Binary={Path.GetFileName(elfPath)}, metadata={Path.GetFileName(metadataPath)}"
                    + (scriptJsonPath is not null ? $", script={Path.GetFileName(scriptJsonPath)}" : "（无 script.json，独立发现方法表）"));
                if (BinaryImageLoader.TrySniffFile(elfPath, out var sniffed)
                    && (sniffed.Format != BinaryFormat.Elf || sniffed.Architecture != BinaryArchitecture.AArch64))
                {
                    throw new NotSupportedException(
                        $"已识别输入二进制 {Path.GetFileName(elfPath)}（{sniffed.Format}/{sniffed.Architecture}），"
                        + "完整原生反编译导出将于 M2/M6 支持；当前仅支持 AArch64 ELF 反编译导出。");
                }
            }
            else if (positional.Count >= 4 && !IsScriptJsonArg(positional[3]))
            {
                if (positional.Count > 7)
                {
                    throw new ArgumentException("无转储模式最多接受 6 个位置参数：<ELF> <global-metadata.dat> <输出目录> [镜像名|all] [profile|auto|none] [过滤]");
                }

                elfPath = positional[1];
                metadataPath = positional[2];
                scriptJsonPath = null;
                outputRoot = Path.GetFullPath(positional[3]);
                imageSpec = positional.Count >= 5 ? positional[4] : "Assembly-CSharp.dll";
                profilePath = ParseProfileArg(positional.Count >= 6 ? positional[5] : "auto");
                filterSpec = positional.Count >= 7 ? positional[6] : null;
                solutionName = Path.GetFileName(outputRoot.TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar));
            }
            else
            {
                if (positional.Count is < 5 or > 8)
                {
                    throw new ArgumentException(
                        "用法：export|export-project [--allow-lossy-fixes] [--block-scoped-namespaces] [--no-project-files] [--strict-compile] [--method-budget <秒>] "
                        + "<ELF> <global-metadata.dat> <script.json|none> <输出目录> "
                        + "[镜像名|all] [source-profile.json|auto|none] [类型数上限|类型名,类型名|skip:类型名,类型名]");
                }

                elfPath = positional[1];
                metadataPath = positional[2];
                scriptJsonPath = string.Equals(positional[3], "none", StringComparison.OrdinalIgnoreCase) ? null : positional[3];
                outputRoot = Path.GetFullPath(positional[4]);
                imageSpec = positional.Count >= 6 ? positional[5] : "Assembly-CSharp.dll";
                profilePath = ParseProfileArg(positional.Count >= 7 ? positional[6] : "auto");
                filterSpec = positional.Count >= 8 ? positional[7] : null;
                solutionName = Path.GetFileName(outputRoot.TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar));
            }

            Directory.CreateDirectory(outputRoot);
            if (string.Equals(imageSpec, "auto", StringComparison.OrdinalIgnoreCase))
            {
                imageSpec = SelectDefaultImageSpec(metadataPath);
            }

            if (string.Equals(imageSpec, "all", StringComparison.OrdinalIgnoreCase)
                || imageSpec.Contains(',', StringComparison.Ordinal))
            {
                return ExportMultipleAssemblies(
                    elfPath,
                    metadataPath,
                    scriptJsonPath,
                    outputRoot,
                    solutionName,
                    imageSpec,
                    profilePath,
                    filterSpec,
                    allowLossyFixes,
                    blockScopedNamespaces,
                    emitProjectFiles,
                    strictCompile,
                    methodBudget);
            }

            return ExportSingleAssembly(
                elfPath,
                metadataPath,
                scriptJsonPath,
                outputRoot,
                imageSpec,
                profilePath,
                filterSpec,
                allowLossyFixes,
                blockScopedNamespaces,
                emitProjectFiles,
                strictCompile,
                methodBudget,
                projectReferences: null);
        }
        finally
        {
            ownedContainer?.Dispose();
        }
    }

    private static string? ParseProfileArg(string? value)
    {
        if (string.IsNullOrWhiteSpace(value)
            || string.Equals(value, "auto", StringComparison.OrdinalIgnoreCase))
        {
            return "auto";
        }

        if (string.Equals(value, "none", StringComparison.OrdinalIgnoreCase))
        {
            return null;
        }

        return value;
    }

    private static bool IsScriptJsonArg(string arg) =>
        string.Equals(arg, "none", StringComparison.OrdinalIgnoreCase)
        || arg.EndsWith(".json", StringComparison.OrdinalIgnoreCase);

    private static int ExportMultipleAssemblies(
        string elfPath,
        string metadataPath,
        string? scriptJsonPath,
        string outputRoot,
        string solutionName,
        string imageSpec,
        string? profilePath,
        string? filterSpec,
        bool allowLossyFixes,
        bool blockScopedNamespaces,
        bool emitProjectFiles,
        bool strictCompile,
        TimeSpan methodBudget)
    {
        // 只构造一次 NativeDecompilerSession，整套 ELF / metadata / FactDb / HelperBindings / CustomAttributes / Stubs 全部复用，
        // 彻底消除原先多程序集 N 倍重复冷启动与 N 份冗余 Refs/Il2CppStubs.dll 编译。
        using var session = new NativeDecompilerSession(
            elfPath,
            metadataPath,
            scriptJsonPath,
            imageName: "Assembly-CSharp.dll",
            sourceProfilePath: profilePath,
            allowEmptyImage: true);
        var metadata = session.Metadata;
        var model = session.MetadataMembers;
        if (model is null)
        {
            Console.Error.WriteLine("读不出完整成员表。");
            return 3;
        }

        var types = session.Facts.MetadataRegistration?.Value.Types;
        if (types is not { Count: > 0 })
        {
            Console.Error.WriteLine(
                "没有 MetadataRegistration.types（多半是缺 source profile 或版本画像不匹配）："
                + "签名会全部退成 object，先修这个再导出。");
            return 3;
        }

        var graph = new Il2CppTypeGraph(session.Image, types.Value, model.Types.Length);
        Console.WriteLine($"Il2CppType 表：{graph.Count} 项 @0x{types.Value.Address:X}");
        var naming = new MetadataTypeNaming(model, graph);
        var attributes = session.CustomAttributes ?? CustomAttributeCatalog.Read(metadata, model, graph);
        var friendMap = session.FriendAssemblyMap ?? attributes.GetInternalsVisibleTo();
        var emitter = new CSharpTypeShellEmitter(model, naming, attributes, blockScopedNamespaces);

        List<string> images;
        if (string.Equals(imageSpec, "all", StringComparison.OrdinalIgnoreCase))
        {
            images = model.Images
                .Select(img => img.Name)
                .Where(IsUserAssemblyName)
                .Distinct(StringComparer.OrdinalIgnoreCase)
                .ToList();
            if (images.Count == 0 && model.Images.Any(i => string.Equals(i.Name, "Assembly-CSharp.dll", StringComparison.OrdinalIgnoreCase)))
            {
                images.Add("Assembly-CSharp.dll");
            }
        }
        else
        {
            images = imageSpec
                .Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries)
                .Distinct(StringComparer.OrdinalIgnoreCase)
                .ToList();
        }

        // 若启用了 filterSpec，预先筛除零匹配程序集，避免写出空目录与空 .csproj。
        if (!string.IsNullOrWhiteSpace(filterSpec))
        {
            images = images.Where(img => FilterRoots(model, img, filterSpec).Length > 0).ToList();
            if (images.Count == 0)
            {
                Console.WriteLine($"没有任何程序集匹配过滤条件：{filterSpec}");
                return 0;
            }
        }

        // 基于真实元数据依赖图 + 类型图做 Kahn 拓扑排序（被依赖者在前，保证无环且不把真实依赖颠倒）。
        var plan = ExportProjectWriter.ComputeAssemblyDependencies(metadata, model, graph, images);
        var orderedImages = plan.OrderedImages;
        Console.WriteLine($"多程序集拓扑导出（{orderedImages.Count} 个）：{string.Join(", ", orderedImages)}");

        // 构建全解决方案共享的一份外部依赖桩（排除全部同级导出程序集类型，杜绝 CS0433；支持方案 A 精确存根可见性放宽）。
        var sharedStubDllPath = emitProjectFiles ? Path.Combine(outputRoot, "Refs", "Il2CppStubs.dll") : null;
        var sharedStubSession = ExportStubReferences.BuildSharedStubSession(
            model,
            emitter,
            orderedImages,
            friendMap,
            sharedStubDllPath);
        var sharedStubEmitted = sharedStubSession.EmittedToDisk;
        if (sharedStubEmitted)
        {
            Console.WriteLine("写出共享外部依赖桩：Refs/Il2CppStubs.dll");
        }

        var projectEntries = new List<(string Name, string RelativeCsprojPath)>();
        var peerCompilations = new Dictionary<string, Microsoft.CodeAnalysis.MetadataReference>(StringComparer.OrdinalIgnoreCase);
        var exitCode = 0;
        var projectNames = orderedImages
            .ToDictionary(
                img => img,
                ExportProjectWriter.ProjectAssemblyName,
                StringComparer.OrdinalIgnoreCase);

        foreach (var imageName in orderedImages)
        {
            var projName = projectNames[imageName];
            var subDir = Path.Combine(outputRoot, projName);
            var transitivePeers = plan.TransitivePeers(imageName);
            var peerCsprojRefs = transitivePeers
                .Select(other => Path.Combine("..", projectNames[other], $"{projectNames[other]}.csproj"))
                .ToList();
            var asmdefRefs = transitivePeers
                .Select(other => projectNames[other])
                .ToList();

            var peerRefs = new List<Microsoft.CodeAnalysis.MetadataReference>(transitivePeers.Count);
            foreach (var peer in transitivePeers)
            {
                if (peerCompilations.TryGetValue(peer, out var peerRef))
                {
                    peerRefs.Add(peerRef);
                }
            }

            session.SelectImage(imageName);
            var rc = ExportSingleAssemblyCore(
                session,
                metadata,
                model,
                graph,
                naming,
                attributes,
                friendMap,
                emitter,
                subDir,
                imageName,
                filterSpec,
                allowLossyFixes,
                blockScopedNamespaces,
                emitProjectFiles,
                strictCompile,
                methodBudget,
                peerCsprojRefs,
                asmdefRefs,
                sharedStubSession: sharedStubSession,
                peerReferences: peerRefs,
                sharedStubRelativeHintPath: sharedStubEmitted ? Path.Combine("..", "Refs", "Il2CppStubs.dll") : null,
                out var compiledAssemblyReference);

            if (compiledAssemblyReference is not null)
            {
                peerCompilations[imageName] = compiledAssemblyReference;
            }

            if (rc != 0 && exitCode == 0)
            {
                exitCode = rc;
            }

            if (emitProjectFiles && File.Exists(Path.Combine(subDir, $"{projName}.csproj")))
            {
                projectEntries.Add((projName, Path.Combine(projName, $"{projName}.csproj")));
            }
        }

        if (emitProjectFiles && projectEntries.Count > 0)
        {
            var slnPath = ExportProjectWriter.WriteSolution(outputRoot, solutionName, projectEntries);
            Console.WriteLine($"写出多程序集解决方案：{Path.GetFileName(slnPath)}（{projectEntries.Count} 个工程）");
        }

        return exitCode;
    }

    internal static bool IsUserAssemblyName(string name)
    {
        if (string.IsNullOrWhiteSpace(name))
        {
            return false;
        }

        var stem = name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) || name.EndsWith(".exe", StringComparison.OrdinalIgnoreCase)
            ? name[..^4]
            : name;

        if (stem.Equals("__Generated", StringComparison.OrdinalIgnoreCase))
        {
            return false;
        }

        if (stem.Equals("Assembly-CSharp", StringComparison.OrdinalIgnoreCase)
            || stem.StartsWith("Assembly-CSharp-", StringComparison.OrdinalIgnoreCase)
            || stem.StartsWith("Assembly-CSharp.", StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }

        string[] exactOrChildNamespaceStems =
        [
            "mscorlib", "netstandard", "System", "I18N", "Accessibility",
            "UnityEngine", "UnityEditor", "Addressables",
            "DOTween", "DOTweenPro", "DG.Tweening", "PrimeTween", "LitMotion",
            "TMPro", "TextMeshPro", "Cinemachine", "UniTask", "ZString", "R3", "UniRx",
            "Odin", "OdinSerializer", "Spine", "FMOD", "FMODUnity", "Mirror", "Photon", "PlayFab", "Sentry",
            "Protobuf", "MessagePack", "MemoryPack", "FlatBuffers", "LitJson",
            "Zenject", "VContainer", "HybridCLR", "XLua", "Puerts", "BestHTTP",
            "AppsFlyer", "Adjust", "IronSource", "MaxSdk", "AppLovin", "OneSignal",
            "InAppPurchasing", "NaughtyAttributes",
            "EasySave", "ES3", "AstarPathfinding", "Rewired", "InControl",
            "LeanTouch", "Localization"
        ];
        if (exactOrChildNamespaceStems.Any(entry =>
            stem.Equals(entry, StringComparison.OrdinalIgnoreCase)
            || stem.StartsWith(entry + ".", StringComparison.OrdinalIgnoreCase)))
        {
            return false;
        }

        string[] namespacePrefixes =
        [
            "Mono.", "Microsoft.", "Unity.", "Burst.",
            "Newtonsoft.", "Firebase.", "Google.", "Cysharp.",
            "Sirenix.", "Facebook.", "ByteDance.",
            "Purchasing.", "Analytics.", "MoreMountains.", "Feel.",
            "Pathfinding.", "I2."
        ];
        return !namespacePrefixes.Any(prefix =>
            stem.StartsWith(prefix, StringComparison.OrdinalIgnoreCase)
            || stem.Equals(prefix[..^1], StringComparison.OrdinalIgnoreCase));
    }

    /// <summary>
    /// 智能默认程序集识别：识别所有非空用户程序集（含 <c>Assembly-CSharp.dll</c> 与现代 Unity 拆分出的 <c>.asmdef</c> 程序集）。
    /// 若存在多个非空用户程序集（不再因 Assembly-CSharp.dll 有 3 个遗留脚本就跳过整个 .asmdef 游戏！），自动切换导出全部用户程序集（<c>all</c>）。
    /// </summary>
    internal static string SelectDefaultImageSpec(MetadataMemberModel model)
    {
        var userImages = model.Images
            .Where(i => IsUserAssemblyName(i.Name) && i.TypeCount > 2)
            .ToList();
        if (userImages.Count > 1)
        {
            return "all";
        }

        if (userImages.Count == 1)
        {
            return userImages[0].Name;
        }

        var anyUser = model.Images.FirstOrDefault(i => IsUserAssemblyName(i.Name) && i.TypeCount > 0);
        return anyUser?.Name ?? "Assembly-CSharp.dll";
    }

    private static string SelectDefaultImageSpec(string metadataPath)
    {
        try
        {
            var metadata = GlobalMetadata.Load(metadataPath);
            if (!MetadataMemberReader.TryRead(metadata, out var model, out _) || model is null)
            {
                return "Assembly-CSharp.dll";
            }

            return SelectDefaultImageSpec(model);
        }
        catch
        {
            return "Assembly-CSharp.dll";
        }
    }

    private static List<Microsoft.CodeAnalysis.MetadataReference> EmitStubRefsMemory(
        MetadataMemberModel model,
        CSharpTypeShellEmitter emitter,
        Func<MetadataTypeMembers, bool> exported,
        out List<Microsoft.CodeAnalysis.SyntaxTree> companions,
        IReadOnlyDictionary<int, System.Collections.Immutable.ImmutableHashSet<string>> friendMap,
        string assemblyStem,
        out bool stubEmitted)
    {
        stubEmitted = false;
        return Khymics.Decompiler.Emit.ExportStubReferences.Build(model, emitter, exported, out companions, friendMap, assemblyStem);
    }

    private static MetadataTypeMembers[] FilterRoots(MetadataMemberModel model, string imageName, string? filterSpec)
    {
        var limit = int.MaxValue;
        HashSet<string>? typeFilter = null;
        HashSet<string>? typeSkip = null;
        if (!string.IsNullOrWhiteSpace(filterSpec))
        {
            if (int.TryParse(filterSpec, NumberStyles.Integer, CultureInfo.InvariantCulture, out var parsed))
            {
                limit = parsed;
            }
            else if (filterSpec.StartsWith("skip:", StringComparison.OrdinalIgnoreCase))
            {
                typeSkip = filterSpec[5..]
                    .Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries)
                    .ToHashSet(StringComparer.OrdinalIgnoreCase);
            }
            else
            {
                typeFilter = filterSpec
                    .Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries)
                    .ToHashSet(StringComparer.OrdinalIgnoreCase);
            }
        }

        return model.Types
            .Where(type => Owns(model, type, imageName) && !model.DeclaringTypes.ContainsKey(type.Index))
            .Where(type => typeFilter is null || MatchesTypeFilter(type, typeFilter))
            .Where(type => typeSkip is null || !MatchesTypeFilter(type, typeSkip))
            .Take(limit)
            .ToArray();
    }

    private static int ExportSingleAssembly(
        string elfPath,
        string metadataPath,
        string? scriptJsonPath,
        string output,
        string imageName,
        string? profilePath,
        string? filterSpec,
        bool allowLossyFixes,
        bool blockScopedNamespaces,
        bool emitProjectFiles,
        bool strictCompile,
        TimeSpan methodBudget,
        IReadOnlyList<string>? projectReferences,
        IReadOnlyList<string>? asmdefReferences = null)
    {
        using var session = new NativeDecompilerSession(
            elfPath,
            metadataPath,
            scriptJsonPath,
            imageName,
            sourceProfilePath: profilePath,
            allowEmptyImage: true);
        var metadata = session.Metadata;
        var model = session.MetadataMembers;
        if (model is null)
        {
            Console.Error.WriteLine("读不出完整成员表。");
            return 3;
        }

        var types = session.Facts.MetadataRegistration?.Value.Types;
        // 类型名全靠二进制里的 Il2CppType 表：拿不到它，每个签名都会退成 object，那样的外壳
        // 虽然完整却没有意义，必须当场说清楚。
        if (types is not { Count: > 0 })
        {
            Console.Error.WriteLine(
                "没有 MetadataRegistration.types（多半是缺 source profile 或版本画像不匹配）："
                + "签名会全部退成 object，先修这个再导出。");
            return 3;
        }

        var graph = new Il2CppTypeGraph(session.Image, types.Value, model.Types.Length);
        Console.WriteLine($"Il2CppType 表：{graph.Count} 项 @0x{types.Value.Address:X}");
        var naming = new MetadataTypeNaming(model, graph);
        var attributes = session.CustomAttributes ?? CustomAttributeCatalog.Read(metadata, model, graph);
        var friendMap = session.FriendAssemblyMap ?? attributes.GetInternalsVisibleTo();
        var emitter = new CSharpTypeShellEmitter(model, naming, attributes, blockScopedNamespaces);
        return ExportSingleAssemblyCore(
            session,
            metadata,
            model,
            graph,
            naming,
            attributes,
            friendMap,
            emitter,
            output,
            imageName,
            filterSpec,
            allowLossyFixes,
            blockScopedNamespaces,
            emitProjectFiles,
            strictCompile,
            methodBudget,
            projectReferences,
            asmdefReferences,
            sharedStubSession: null,
            peerReferences: null,
            sharedStubRelativeHintPath: null,
            out _);
    }

    private static int ExportSingleAssemblyCore(
        NativeDecompilerSession session,
        GlobalMetadata metadata,
        MetadataMemberModel model,
        Il2CppTypeGraph graph,
        MetadataTypeNaming naming,
        CustomAttributeCatalog attributes,
        System.Collections.Immutable.ImmutableDictionary<int, System.Collections.Immutable.ImmutableHashSet<string>> friendMap,
        CSharpTypeShellEmitter emitter,
        string output,
        string imageName,
        string? filterSpec,
        bool allowLossyFixes,
        bool blockScopedNamespaces,
        bool emitProjectFiles,
        bool strictCompile,
        TimeSpan methodBudget,
        IReadOnlyList<string>? projectReferences,
        IReadOnlyList<string>? asmdefReferences,
        ExportStubReferences.StubAssemblySession? sharedStubSession,
        List<Microsoft.CodeAnalysis.MetadataReference>? peerReferences,
        string? sharedStubRelativeHintPath,
        out Microsoft.CodeAnalysis.MetadataReference? compiledAssemblyReference)
    {
        compiledAssemblyReference = null;
        var assemblyStem = ExportProjectWriter.ProjectAssemblyName(imageName);
        Directory.CreateDirectory(output);
        session.SpecializationWithdrawals.Clear();
        var addresses = session.MethodBodyAddresses(model, naming);
        var roots = FilterRoots(model, imageName, filterSpec);
        Console.WriteLine($"[{imageName}] 按类型过滤后 {roots.Length} 个根类型");
        Console.Out.Flush();
        // 诊断：只列每个方法定义取哪一份机器码当方法体（泛型定义取的是哪个实例、还有哪些实例可选），不反编译。
        if (Environment.GetEnvironmentVariable("IL2CPP_LIST_BODIES") == "1")
        {
            var inventory = roots.SelectMany(type => Reachable(model, type))
                .Select(method => new { index = method.Index, token = method.Token,
                    address = addresses.GetValueOrDefault(method.Index) }).ToArray();
            File.WriteAllText(Path.Combine(output, "inventory.json"), JsonSerializer.Serialize(new
            {
                imageName, filterSpec, roots = roots.Length, methods = inventory
            }));
            var byToken = session.Methods
                .Where(record => record.Token is not null)
                .GroupBy(record => (record.ImageName, record.Token!.Value))
                .ToDictionary(group => group.Key, group => group.OrderBy(record => record.Address).ToArray());
            foreach (var type in roots)
            {
                foreach (var method in Reachable(model, type))
                {
                    if (!addresses.TryGetValue(method.Index, out var bodyAddress) || bodyAddress == 0)
                    {
                        continue;
                    }

                    var chosen = session.RecordForBody(bodyAddress, method);
                    var alternatives = chosen is not null && byToken.TryGetValue((chosen.ImageName, method.Token), out var all)
                        ? all
                        : [];
                    Console.WriteLine(
                        $"[body] idx={method.Index} token=0x{method.Token:X8} gm={(method.GenericContainerIndex >= 0 ? 1 : 0)}"
                        + $" type={naming.DefinitionName(method.DeclaringTypeIndex, withNamespace: true, withGenerics: true)} method={method.Name}"
                        + $" addr=0x{bodyAddress:X} n={alternatives.Length} rec={chosen?.Name}"
                        + $" root={type.FullName}"
                        + $" alts={string.Join(" || ", alternatives.Where(record => record.Address != bodyAddress).Take(24).Select(record => $"0x{record.Address:X} {record.Name}"))}");
                }
            }

            return 0;
        }

        var files = 0;
        var members = 0;
        var decompiled = 0;
        // 不可达块按性质分开数（UnreachableBlockCensus）：(方法数, 块数)。
        // 隐藏状态机（MoveNext 体从不单独发出）的真丢块单列。
        var droppedVisible = (Methods: 0, Blocks: 0);
        var droppedHidden = (Methods: 0, Blocks: 0);
        var emittedLanding = (Methods: 0, Blocks: 0);
        var orphanDead = (Methods: 0, Blocks: 0);
        var indirectDead = (Methods: 0, Blocks: 0);
        var otherDead = (Methods: 0, Blocks: 0);
        static (int Methods, int Blocks) Tally((int Methods, int Blocks) total, int blocks) =>
            blocks == 0 ? total : (total.Methods + 1, total.Blocks + blocks);
        var unresolvedSwitches = 0;
        var characters = 0L;
        var failures = new List<string>();
        var taken = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        var shapes = new Dictionary<string, int>(StringComparer.Ordinal);
        var domTreeSkips = new Dictionary<string, int>(StringComparer.Ordinal);
        // 控制流等价性闸门：区域归约被拒的方法数、被撤回的 resugaring（按趟名）、最终产物仍不等价的方法。
        var flowRejected = 0;
        var flowMismatch = 0;
        var passReverts = new Dictionary<string, int>(StringComparer.Ordinal);
        // 没认出名字的直接调用目标按地址普查，导出结束写 unknown-calls.txt：helper 识别要按整个镜像看。
        var census = new UnknownCallCensus();
        var previousCensus = UnknownCallCensus.Current;
        UnknownCallCensus.Current = census;
        try
        {
        var reductions = new Dictionary<string, int>(StringComparer.Ordinal);
        var leftovers = new Dictionary<string, int>(StringComparer.Ordinal);
        // 预先按确定性顺序分配每个根类型的输出文件路径，确保并行导出与单线程导出的文件名与冲突消解 100% 一致。
        var plannedPaths = new string[roots.Length];
        for (var i = 0; i < roots.Length; i++)
        {
            plannedPaths[i] = ScriptPath(output, roots[i], taken);
        }

        var workerCount = ResolveExportWorkers(roots.Length);
        if (workerCount > 1)
        {
            session.WarmupSharedIndexes();
            Console.WriteLine($"[{imageName}] 启用 {workerCount} 线程并行导出（{roots.Length} 个根类型）");
            Console.Out.Flush();
        }

        var outcomes = new RootExportOutcome[roots.Length];
        var completedRoots = 0;

        void ProcessRoot(int rootIndex, NativeDecompilerSession worker)
        {
            var type = roots[rootIndex];
            var outcome = new RootExportOutcome(type, plannedPaths[rootIndex]);
            var bodies = new Dictionary<int, CSharpMethodBody>();
            var reasons = new Dictionary<int, string>();
            // 只在没有机器码时区分纯声明。即使最终折叠进事件或委托声明，也要分析所有可用方法体。
            var eventAccessors = EventAccessorIndices(model, type);
            eventAccessors.UnionWith(DelegateMemberIndices(model, type));
            var hiddenMethods = StateMachineMethodIndices(model, type);
            if (workerCount == 1)
            {
                var pendingCount = Reachable(model, type)
                    .Count(method => addresses.TryGetValue(method.Index, out var address) && address != 0);
                Console.WriteLine($"  分析 {type.FullName}（{pendingCount} 个方法）");
                Console.Out.Flush();
            }

            foreach (var method in Reachable(model, type))
            {
                outcome.Members++;
                if (!addresses.TryGetValue(method.Index, out var address) || address == 0)
                {
                    var declaration = eventAccessors.Contains(method.Index)
                        || (method.Flags & (int)(System.Reflection.MethodAttributes.Abstract
                            | System.Reflection.MethodAttributes.PinvokeImpl)) != 0
                        || (method.ImplementationFlags & (int)System.Reflection.MethodImplAttributes.InternalCall) != 0
                        || (method.ImplementationFlags & (int)System.Reflection.MethodImplAttributes.CodeTypeMask)
                            == (int)System.Reflection.MethodImplAttributes.Runtime;
                    if (declaration) outcome.DeclarationOnly++;
                    else outcome.Unbound++;
                    outcome.Methods.Add(new(method.Index, method.Token, 0, declaration ? "declaration" : "unbound",
                        [], type.FullName, method.Name, null));
                    continue;
                }

                if (workerCount == 1)
                {
                    Console.WriteLine($"    {type.Name}::{method.Name} 0x{address:X}");
                }

                using var budget = new CancellationTokenSource(methodBudget);
                string[] problems = [];
                Dictionary<string, int>? residuals = null;
                try
                {
                    using (DecompilerCancellation.Enter(budget.Token))
                    {
                        var record = worker.RecordForBody(address, method)
                            ?? throw new InvalidDataException($"无法绑定方法定义 {method.Index} (0x{method.Token:X8})");
                        var result = worker.AnalyzeRecord(record, budget.Token);
                        problems = result.Unit.Diagnostics.Items
                            .Concat(result.Unit.Semantic?.Diagnostics.Items ?? [])
                            .Where(d => d.Code.StartsWith("SEM_JOINT_", StringComparison.Ordinal)
                                || d.Severity == Khymics.Decompiler.Model.DiagnosticSeverity.Error)
                            .Select(d => d.Code).Distinct().Order().ToArray();
                        if (result.Unit.Structured is { } structured)
                        {
                            bodies[method.Index] = CSharpEmitter.EmitBody(
                                structured,
                                worker.EnumMembers,
                                worker.ParameterDefaults);
                            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_RECORDS") == "1")
                            {
                                var bodyText = bodies[method.Index].Body.ToFullString();
                                Console.Error.WriteLine(
                                    $"[rec] idx={method.Index} name={method.Name} addr=0x{address:X}"
                                    + $" invoke={CountToken(bodyText, "Il2CppIntrinsics.Invoke")}"
                                    + $" residue={CountToken(bodyText, "Il2CppIntrinsics.")}"
                                    + $" len={bodyText.Length}"
                                    + $" type={type.FullName} rec={record.Name}");
                            }

                            residuals = new(StringComparer.Ordinal);
                            ExportResiduals.Count(bodies[method.Index].Body, residuals);
                            census.RecordBody(bodies[method.Index].Body);
                            if (RuntimeDelegateDeclaration.Recover(structured, worker.Adapters) is { } recovered)
                                outcome.RuntimeDelegates.Add(recovered);
                            outcome.Decompiled++;
                            var fallbackName = structured.Fallback.ToString();
                            outcome.Shapes[fallbackName] = outcome.Shapes.GetValueOrDefault(fallbackName) + 1;
                            var unreachable = UnreachableBlockCensus.Of(structured);
                            if (hiddenMethods.Contains(method.Index))
                            {
                                outcome.DroppedHidden = Tally(outcome.DroppedHidden, unreachable.DroppedLanding);
                            }
                            else
                            {
                                outcome.DroppedVisible = Tally(outcome.DroppedVisible, unreachable.DroppedLanding);
                            }

                            outcome.EmittedLanding = Tally(outcome.EmittedLanding, unreachable.EmittedLanding);
                            outcome.OrphanDead = Tally(outcome.OrphanDead, unreachable.OrphanInExceptionMethod);
                            outcome.IndirectDead = Tally(outcome.IndirectDead, unreachable.BehindUnresolvedIndirect);
                            outcome.OtherDead = Tally(outcome.OtherDead, unreachable.OtherDead);

                            if (structured.Diagnostics.Any(item => item.Code == "STR_CFG_INDIRECT_UNRESOLVED"))
                            {
                                outcome.UnresolvedSwitches++;
                            }

                            if (structured.Fallback == StructuringFallback.Goto)
                            {
                                outcome.DiagnosticLogs.Add($"    Goto {type.FullName}::{method.Name} token:0x{method.Token:X8}");
                            }
                            else if (structured.Fallback == StructuringFallback.DominatorTree)
                            {
                                outcome.DiagnosticLogs.Add($"    DomTree {type.FullName}::{method.Name} token:0x{method.Token:X8}");
                            }

                            foreach (var diagnostic in structured.Diagnostics)
                            {
                                if (diagnostic.Code == "STR_REGION_FLOW_REJECTED")
                                {
                                    outcome.FlowRejected++;
                                    outcome.DiagnosticLogs.Add($"    FlowRejected {type.FullName}::{method.Name} token:0x{method.Token:X8}");
                                }
                                else if (diagnostic.Code == "STR_FLOW_MISMATCH")
                                {
                                    outcome.FlowMismatch++;
                                    outcome.DiagnosticLogs.Add($"    FlowMismatch {type.FullName}::{method.Name} token:0x{method.Token:X8} {diagnostic.Message}");
                                }
                                else if (diagnostic.Code == "STR_PASS_REVERTED")
                                {
                                    var sp = diagnostic.Message.IndexOf(' ');
                                    var pass = sp > 0 ? diagnostic.Message[..sp] : diagnostic.Message;
                                    outcome.PassReverts[pass] = outcome.PassReverts.GetValueOrDefault(pass) + 1;
                                    outcome.DiagnosticLogs.Add($"    PassReverted {type.FullName}::{method.Name} token:0x{method.Token:X8} {diagnostic.Message}");
                                }

                                if (diagnostic.Code is "STR_IRREDUCIBLE_CFG")
                                {
                                    outcome.DiagnosticLogs.Add($"    Irreducible {type.FullName}::{method.Name} token:0x{method.Token:X8}");
                                }

                                if (diagnostic.Code is "STR_DOMTREE_SKIPPED")
                                {
                                    outcome.DomTreeSkips[diagnostic.Message] =
                                        outcome.DomTreeSkips.GetValueOrDefault(diagnostic.Message) + 1;
                                }

                                if (diagnostic.Code is "STR_REGION_REDUCTION_FAILED")
                                {
                                    var shape = System.Text.RegularExpressions.Regex.Replace(diagnostic.Message, "\\d+", "N");
                                    outcome.Reductions[shape] = outcome.Reductions.GetValueOrDefault(shape) + 1;
                                }
                            }
                        }
                        else
                        {
                            reasons[method.Index] = "控制流未能结构化";
                            outcome.Failures.Add($"0x{address:X} {type.FullName}::{method.Name}：控制流未能结构化");
                        }
                    }
                }
                catch (OperationCanceledException exception) when (budget.IsCancellationRequested || exception.CancellationToken == budget.Token)
                {
                    var budgetReason = $"超过单方法时间预算 {methodBudget.TotalSeconds:0.#} 秒";
                    reasons[method.Index] = budgetReason;
                    outcome.Failures.Add($"0x{address:X} {type.FullName}::{method.Name}：{budgetReason}");
                }
                catch (Exception exception) when (exception is not OutOfMemoryException and not OperationCanceledException)
                {
                    var origin = exception.StackTrace?
                        .Split('\n', StringSplitOptions.RemoveEmptyEntries)
                        .FirstOrDefault()?.Trim();
                    var failureReason = origin is null ? exception.Message : $"{exception.Message}（{origin}）";
                    reasons[method.Index] = failureReason;
                    outcome.Failures.Add($"0x{address:X} {type.FullName}::{method.Name}：{failureReason}");
                }
                finally
                {
                    outcome.Methods.Add(new(method.Index, method.Token, address,
                        bodies.ContainsKey(method.Index) && !reasons.ContainsKey(method.Index) ? "decompiled" : "failed",
                        problems, type.FullName, method.Name, residuals));
                }
            }

            try
            {
                var source = emitter.Emit(
                    type.Index,
                    new CSharpTypeShellEmitter.Bodies(bodies, addresses, reasons));
                Directory.CreateDirectory(Path.GetDirectoryName(outcome.OutputPath)!);
                File.WriteAllText(outcome.OutputPath, source);
                outcome.Written = true;
                outcome.Characters = source.Length;
            }
            catch (Exception exception)
            {
                var origin = exception.StackTrace?
                    .Split('\n', StringSplitOptions.RemoveEmptyEntries)
                    .FirstOrDefault()?.Trim();
                var shellFailure = origin is null ? exception.Message : $"{exception.Message}（{origin}）";
                outcome.Failures.Add($"[shell] {type.FullName}：{shellFailure}");
                outcome.ShellError = $"  外壳发射失败 {type.FullName}：{shellFailure}";
            }

            outcomes[rootIndex] = outcome;
            var done = Interlocked.Increment(ref completedRoots);
            if (workerCount == 1)
            {
                foreach (var log in outcome.DiagnosticLogs)
                {
                    Console.WriteLine(log);
                }

                if (outcome.ShellError is not null)
                {
                    Console.Error.WriteLine(outcome.ShellError);
                }
                else if (outcome.Written)
                {
                    Console.WriteLine($"  写出 {Path.GetFileName(outcome.OutputPath)}");
                }

                Console.Out.Flush();
            }
            else if (done % 50 == 0 || done == roots.Length)
            {
                Console.WriteLine($"  [{imageName}] 进度 {done}/{roots.Length}");
                Console.Out.Flush();
            }
        }

        if (workerCount <= 1)
        {
            for (var i = 0; i < roots.Length; i++)
            {
                ProcessRoot(i, session);
            }
        }
        else
        {
            var parallelOptions = new ParallelOptions { MaxDegreeOfParallelism = workerCount };
            Parallel.For(
                0,
                roots.Length,
                parallelOptions,
                localInit: () =>
                {
                    var worker = session.CreateParallelWorker();
                    var scope = worker.EnterEmitHooksScope();
                    return (Worker: worker, Scope: scope);
                },
                body: (index, _, local) =>
                {
                    ProcessRoot(index, local.Worker);
                    return local;
                },
                localFinally: local =>
                {
                    local.Scope.Dispose();
                    local.Worker.Dispose();
                });
        }

        // 按确定性顺序汇总全部统计与诊断输出。
        foreach (var outcome in outcomes)
        {
            if (outcome is null)
            {
                continue;
            }

            if (workerCount > 1)
            {
                if (outcome.ShellError is not null)
                {
                    Console.Error.WriteLine(outcome.ShellError);
                }
            }

            members += outcome.Members;
            decompiled += outcome.Decompiled;
            characters += outcome.Characters;
            if (outcome.Written)
            {
                files++;
            }

            droppedVisible = (droppedVisible.Methods + outcome.DroppedVisible.Methods, droppedVisible.Blocks + outcome.DroppedVisible.Blocks);
            droppedHidden = (droppedHidden.Methods + outcome.DroppedHidden.Methods, droppedHidden.Blocks + outcome.DroppedHidden.Blocks);
            emittedLanding = (emittedLanding.Methods + outcome.EmittedLanding.Methods, emittedLanding.Blocks + outcome.EmittedLanding.Blocks);
            orphanDead = (orphanDead.Methods + outcome.OrphanDead.Methods, orphanDead.Blocks + outcome.OrphanDead.Blocks);
            indirectDead = (indirectDead.Methods + outcome.IndirectDead.Methods, indirectDead.Blocks + outcome.IndirectDead.Blocks);
            otherDead = (otherDead.Methods + outcome.OtherDead.Methods, otherDead.Blocks + outcome.OtherDead.Blocks);
            unresolvedSwitches += outcome.UnresolvedSwitches;
            flowRejected += outcome.FlowRejected;
            flowMismatch += outcome.FlowMismatch;
            failures.AddRange(outcome.Failures);
            MergeCounts(shapes, outcome.Shapes);
            foreach (var audit in outcome.Methods)
            {
                if (audit.Residuals is { Count: > 0 } residuals)
                {
                    MergeCounts(leftovers, residuals);
                }
            }
            MergeCounts(passReverts, outcome.PassReverts);
            MergeCounts(domTreeSkips, outcome.DomTreeSkips);
            MergeCounts(reductions, outcome.Reductions);
        }

        Console.WriteLine(
            $"{files} 个类型（{members} 个方法，其中 {decompiled} 个有反编译体）已导出到 {output}");
        foreach (var shape in shapes.OrderByDescending(item => item.Value))
        {
            Console.WriteLine($"  控制流 {shape.Key}：{shape.Value}");
        }

        foreach (var leftover in leftovers.OrderByDescending(item => item.Value))
        {
            Console.WriteLine($"  残留 {leftover.Key}：{leftover.Value}");
        }

        // 特化后残留反而更多、改按不特化出的方法：机器层特化还没覆盖到的运行时协议，这个数要做到 0。
        var withdrawals = session.SpecializationWithdrawals.ToArray();
        if (withdrawals.Length > 0)
        {
            Console.WriteLine($"  特化撤回：{withdrawals.Length} 个方法（特化版残留更多，按不特化的出）");
            foreach (var (method, specialized, plain) in withdrawals)
            {
                Console.WriteLine($"    SpecWithdrawn {method} 特化 {specialized} 处 / 不特化 {plain} 处");
            }
        }

        foreach (var reduction in reductions.OrderByDescending(item => item.Value).Take(12))
        {
            Console.WriteLine($"  {reduction.Value,5} × {reduction.Key}");
        }

        var report = new StringBuilder()
            .AppendLine("# 导出覆盖")
            .AppendLine()
            .AppendLine($"- 根类型：{files}")
            .AppendLine($"- 方法总数：{members}")
            .AppendLine($"- 出了代码：{decompiled}")
            .AppendLine($"- 整体失败：{failures.Count}")
            .AppendLine(
                $"- **逻辑不完整**（经 LSDA 异常边可达、却没进输出的块）：{droppedVisible.Methods} 个方法 / {droppedVisible.Blocks} 块"
                + $"（另有隐藏状态机 MoveNext {droppedHidden.Methods} 个 / {droppedHidden.Blocks} 块，其体不单独发出）")
            .AppendLine(
                $"- 已发出的异常落地点（只经异常边可达，已在 try/catch 或显式控制流里）：{emittedLanding.Methods} 个方法 / {emittedLanding.Blocks} 块")
            .AppendLine(
                $"- 异常方法里的孤儿死块（正常、异常边都到不了）：{orphanDead.Methods} 个方法 / {orphanDead.Blocks} 块")
            .AppendLine(
                $"- 间接分支未解析导致的不可达块：{indirectDead.Methods} 个方法 / {indirectDead.Blocks} 块")
            .AppendLine(
                $"- 其它不可达死块（已解析跳转表留下的孤儿等）：{otherDead.Methods} 个方法 / {otherDead.Blocks} 块")
            .AppendLine($"- 间接分支未解析（jump table）：{unresolvedSwitches}")
            .AppendLine($"- 输出字符：{characters}")
            .AppendLine()
            .AppendLine("## 控制流形态")
            .AppendLine();
        foreach (var (kind, count) in shapes.OrderByDescending(item => item.Value))
        {
            report.AppendLine(
                $"- {kind}：{count}"
                + $"（{(decompiled == 0 ? 0 : (double)count / decompiled):P1}）");
        }

        if (leftovers.Count > 0)
        {
            report.AppendLine().AppendLine("## 未消费残留").AppendLine();
            foreach (var (kind, count) in leftovers.OrderByDescending(item => item.Value))
            {
                report.AppendLine($"- {kind}：{count} 处");
            }
        }

        report.AppendLine().AppendLine("## 控制流等价性闸门").AppendLine()
            .AppendLine($"- 区域归约产物被丢弃的方法：{flowRejected}")
            .AppendLine($"- 显式控制流产物仍与 CFG 不等价的方法：{flowMismatch}");
        foreach (var (pass, count) in passReverts.OrderByDescending(item => item.Value))
        {
            report.AppendLine($"- 撤回 {pass}：{count} 次");
        }

        if (domTreeSkips.Count > 0)
        {
            report.AppendLine().AppendLine("## 支配树结构化跳过原因").AppendLine();
            foreach (var (why, count) in domTreeSkips.OrderByDescending(item => item.Value))
            {
                report.AppendLine($"- {count} × {why}");
            }
        }

        if (reductions.Count > 0)
        {
            report.AppendLine().AppendLine("## 归约失败形状").AppendLine();
            foreach (var (shape, count) in reductions.OrderByDescending(item => item.Value).Take(24))
            {
                report.AppendLine($"- {count} × {shape}");
            }
        }

        if (failures.Count != 0)
        {
            File.WriteAllLines(Path.Combine(output, "failures.txt"), failures);
            Console.WriteLine($"  {failures.Count} 个方法反编译失败，见 failures.txt");
            report.AppendLine().AppendLine("## 失败方法").AppendLine();
            foreach (var failure in failures.Take(200))
            {
                report.AppendLine($"- {failure}");
            }
        }

        File.WriteAllText(Path.Combine(output, "coverage.md"), report.ToString());
        if (emitProjectFiles)
        {
            ExportCompanionSources.RemovePrevious(output);
        }

        if (ExportProjectWriter.WriteIntrinsicsIfNeeded(output))
        {
            Console.WriteLine("写出 Il2CppIntrinsics.g.cs（检测到导出代码引用了 Il2CppIntrinsics）");
        }

        var written = roots.ToHashSet();
        ExportStubReferences.StubAssemblySession activeStubSession;
        List<Microsoft.CodeAnalysis.SyntaxTree> companions;
        bool stubEmitted;
        string? stubHintPath;
        if (sharedStubSession is not null)
        {
            // 多程序集导出：复用全解决方案共享桩会话 + 已导出同级程序集引用，仅按需为过滤导出生成 companion。
            activeStubSession = sharedStubSession;
            companions = string.IsNullOrWhiteSpace(filterSpec)
                ? []
                : ExportStubReferences.BuildCompanionsForImage(model, emitter, imageName, written.Contains);
            stubEmitted = !string.IsNullOrEmpty(sharedStubRelativeHintPath);
            stubHintPath = sharedStubRelativeHintPath;
        }
        else
        {
            var refsDir = Path.Combine(output, "Refs");
            var stubDllPath = emitProjectFiles ? Path.Combine(refsDir, "Il2CppStubs.dll") : null;
            activeStubSession = Khymics.Decompiler.Emit.ExportStubReferences.BuildStubSession(
                model,
                emitter,
                written.Contains,
                out companions,
                friendMap,
                assemblyStem,
                stubDllPath);
            stubEmitted = activeStubSession.EmittedToDisk;
            stubHintPath = stubEmitted ? Path.Combine("Refs", "Il2CppStubs.dll") : null;
        }

        var exportedImage = model.Images.FirstOrDefault(i => string.Equals(i.Name, imageName, StringComparison.OrdinalIgnoreCase));
        if (exportedImage is not null
            && friendMap.TryGetValue(exportedImage.Index, out var outgoingFriends)
            && outgoingFriends.Count > 0)
        {
            ExportProjectWriter.WriteAssemblyInfoIfNeeded(output, outgoingFriends);
        }

        // 单次读盘解析所有 .cs 文件（含 Properties/AssemblyInfo.g.cs 中的 InternalsVisibleTo 声明，确保同级程序集编译引用可见 internal 成员与 Il2CppIntrinsics），
        // 在同一组内存语法树上串联完成方案 A 精确桩可见性放宽、同程序集访问性放宽、编译诊断补写、语义模型名称简化与错误审计。
        var compileFixMode = allowLossyFixes ? ExportCompileFixMode.AllowLossy : ExportCompileFixMode.SafeOnly;
        var parseOptions = new Microsoft.CodeAnalysis.CSharp.CSharpParseOptions(Microsoft.CodeAnalysis.CSharp.LanguageVersion.Latest);
        var workTrees = BuildExportWorkTrees(output, companions, parseOptions, out _, out _);

        if (workTrees.Count > 0)
        {
            try
            {
                var stubWidened = activeStubSession.ApplySelectiveVisibilityWidening(workTrees, peerReferences, assemblyStem);
                if (stubWidened > 0)
                {
                    Console.WriteLine($"存根可见性精确放宽（方案 A）：{stubWidened} 处跨程序集内联成员");
                }
            }
            catch (Exception exception) when (exception is not OutOfMemoryException)
            {
                Console.Error.WriteLine($"  [警告] 存根可见性放宽阶段异常（已跳过）：{exception.GetType().Name}: {exception.Message}");
            }

            if (sharedStubSession is null)
            {
                stubEmitted = activeStubSession.EmittedToDisk;
                stubHintPath = stubEmitted ? Path.Combine("Refs", "Il2CppStubs.dll") : null;
            }
        }

        var references = activeStubSession.References;
        if (peerReferences is { Count: > 0 })
        {
            references.AddRange(peerReferences);
        }

        if (emitProjectFiles)
        {
            var assemblyRefs = !string.IsNullOrEmpty(stubHintPath) ? new[] { stubHintPath } : null;
            var projectOptions = new ExportProjectOptions(
                TargetFramework: stubEmitted ? Khymics.Decompiler.Emit.ExportStubReferences.DiskStubTargetFramework : "netstandard2.1",
                LangVersion: "latest",
                AssemblyReferences: assemblyRefs,
                ProjectReferences: projectReferences);
            var csprojPath = ExportProjectWriter.WriteCsproj(output, imageName, projectOptions);
            var asmdefPath = ExportProjectWriter.WriteAsmdef(output, imageName, allowUnsafeCode: true, references: asmdefReferences);
            Console.WriteLine($"写出工程文件：{Path.GetFileName(csprojPath)}、{Path.GetFileName(asmdefPath)}"
                + (!string.IsNullOrEmpty(stubHintPath) ? $"、{stubHintPath}" : string.Empty));
        }

        var modifiedPaths = new HashSet<string>(StringComparer.Ordinal);
        if (workTrees.Count > 0)
        {
            try
            {
                Console.WriteLine($"访问性放宽：{Khymics.Decompiler.Emit.ExportAccessWidening.Apply(workTrees, references, tree => { if (IsEditableExportTree(tree)) { modifiedPaths.Add(tree.FilePath); } }, assemblyStem)} 处声明");
            }
            catch (Exception exception) when (exception is not OutOfMemoryException)
            {
                Console.Error.WriteLine($"  [警告] 访问性放宽阶段异常（已保留前置产物）：{exception.GetType().Name}: {exception.Message}");
            }

            try
            {
                Console.WriteLine($"按编译诊断补写（{compileFixMode}）：{Khymics.Decompiler.Emit.ExportCompileFixes.Apply(workTrees, references, tree => { if (IsEditableExportTree(tree)) { modifiedPaths.Add(tree.FilePath); } }, compileFixMode, assemblyStem)} 处");
            }
            catch (Exception exception) when (exception is not OutOfMemoryException)
            {
                Console.Error.WriteLine($"  [警告] 编译诊断补写阶段异常（已保留前置产物）：{exception.GetType().Name}: {exception.Message}");
            }

            try
            {
                var simplified = Khymics.Decompiler.Emit.SemanticNameSimplifier.Simplify(workTrees, references, tree => { if (IsEditableExportTree(tree)) { modifiedPaths.Add(tree.FilePath); } }, assemblyStem);
                if (simplified > 0)
                {
                    Console.WriteLine($"语义模型名称简化：{simplified} 处");
                }
            }
            catch (Exception exception) when (exception is not OutOfMemoryException)
            {
                Console.Error.WriteLine($"  [警告] 语义名称简化阶段异常（已保留前置产物）：{exception.GetType().Name}: {exception.Message}");
            }

            foreach (var tree in workTrees)
            {
                if (IsEditableExportTree(tree) && modifiedPaths.Contains(tree.FilePath))
                {
                    File.WriteAllText(tree.FilePath, tree.GetRoot().ToFullString());
                }
            }
        }

        if (emitProjectFiles && companions.Count > 0)
        {
            var count = ExportCompanionSources.WriteReferenced(output, workTrees, references, assemblyStem);
            Console.WriteLine($"筛选导出的同程序集依赖声明：{count} 个类型");
        }

        IReadOnlyList<string> compileErrors = [];
        if (workTrees.Count > 0)
        {
            try
            {
                compileErrors = Khymics.Decompiler.Emit.ExportCompileFixes.Errors(workTrees, output, references, assemblyName: assemblyStem);
            }
            catch (Exception exception) when (exception is not OutOfMemoryException)
            {
                compileErrors = [$"编译诊断统计失败：{exception.GetType().Name}: {exception.Message}"];
                Console.Error.WriteLine(compileErrors[0]);
            }
        }

        if (sharedStubSession is not null && workTrees.Count > 0)
        {
            try
            {
                var peerCompilation = IntrinsicSupportSource.BindTarget(
                    Microsoft.CodeAnalysis.CSharp.CSharpCompilation.Create(
                        assemblyStem,
                        workTrees,
                        references,
                        new Microsoft.CodeAnalysis.CSharp.CSharpCompilationOptions(Microsoft.CodeAnalysis.OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, concurrentBuild: true)));
                compiledAssemblyReference = peerCompilation.ToMetadataReference();
            }
            catch (Exception exception) when (exception is not OutOfMemoryException)
            {
                Console.Error.WriteLine($"  [警告] 跨程序集元数据引用构建异常：{exception.GetType().Name}: {exception.Message}");
            }
        }

        Console.WriteLine($"编译错误：{compileErrors.Count}");
        File.WriteAllLines(Path.Combine(output, "compile-errors.txt"), compileErrors);
        var finalResiduals = new SortedDictionary<string, int>(StringComparer.Ordinal);
        foreach (var tree in workTrees.Where(IsEditableExportTree))
        {
            ExportResiduals.Count(tree.GetRoot(), finalResiduals);
        }
        var methodAudit = outcomes.SelectMany(row => row.Methods).ToArray();
        var asyncDeclarations = outcomes.SelectMany(row => row.RuntimeDelegates).ToArray();
        var delegateCompilation = asyncDeclarations.Length > 0 && compileErrors.Count == 0
            ? IntrinsicSupportSource.BindTarget(
                Microsoft.CodeAnalysis.CSharp.CSharpCompilation.Create(assemblyStem, workTrees, references,
                    new Microsoft.CodeAnalysis.CSharp.CSharpCompilationOptions(
                        Microsoft.CodeAnalysis.OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true)))
            : null;
        var verifiedDelegates = RuntimeDelegateDeclaration.VerifiedPairs(asyncDeclarations, delegateCompilation);
        File.WriteAllText(Path.Combine(output, "methods.json"), JsonSerializer.Serialize(methodAudit,
            new JsonSerializerOptions { PropertyNamingPolicy = JsonNamingPolicy.CamelCase }));
        File.WriteAllText(Path.Combine(output, "audit.json"), JsonSerializer.Serialize(new
        {
            imageName, filterSpec, roots = roots.Length, files, members, decompiled,
            declarationOnly = outcomes.Sum(row => row.DeclarationOnly),
            unbound = outcomes.Sum(row => row.Unbound),
            failures = failures.Count, compileErrors = compileErrors.Count,
            compileChecked = workTrees.Any(IsEditableExportTree),
            checkedFiles = workTrees.Count(IsEditableExportTree),
            analysisProblems = methodAudit.Count(row => row.Problems.Length != 0),
            orphanDead = orphanDead.Blocks, otherDead = otherDead.Blocks,
            unknownTargets = census.Entries.Count, unresolvedSwitches, flowMismatch, flowRejected,
            droppedVisible = droppedVisible.Blocks, droppedHidden = droppedHidden.Blocks,
            indirectDead = indirectDead.Blocks, shapes,
            methodResiduals = leftovers, finalResiduals,
            runtimeDelegates = new
            {
                provenMembers = asyncDeclarations.Length,
                verifiedPairs = verifiedDelegates.Length,
                declarations = verifiedDelegates,
                proofs = asyncDeclarations.Select(x => x.Proof)
            }
        }, new JsonSerializerOptions { WriteIndented = true }));
        if (census.Entries.Count > 0)
        {
            File.WriteAllText(Path.Combine(output, "unknown-calls.txt"), census.Render(int.MaxValue)
                + $"\n所有方法体 call.unknown {leftovers.GetValueOrDefault("call.unknown")} 处，最终源码 {finalResiduals.GetValueOrDefault("call.unknown")} 处\n");
            Console.WriteLine($"  未识别直接调用目标 {census.Entries.Count} 个地址，见 unknown-calls.txt");
        }

        if (failures.Count != 0)
        {
            return 2;
        }

        return strictCompile && compileErrors.Count != 0 ? 4 : 0;
        }
        finally
        {
            UnknownCallCensus.Current = previousCensus;
        }
    }

    internal static bool IsGeneratedSupportPath(string? path) =>
        !string.IsNullOrEmpty(path) && path.EndsWith(".g.cs", StringComparison.OrdinalIgnoreCase);

    internal static bool IsEditableExportTree(Microsoft.CodeAnalysis.SyntaxTree tree) =>
        !ExportStubReferences.IsCompanion(tree) && !IsGeneratedSupportPath(tree.FilePath);

    internal static List<Microsoft.CodeAnalysis.SyntaxTree> BuildExportWorkTrees(
        string output,
        IReadOnlyList<Microsoft.CodeAnalysis.SyntaxTree> companions,
        Microsoft.CodeAnalysis.CSharp.CSharpParseOptions parseOptions,
        out List<Microsoft.CodeAnalysis.SyntaxTree> parsedTrees,
        out List<Microsoft.CodeAnalysis.SyntaxTree> supportTrees)
    {
        // 和 SDK 默认编译项保持一致，避免重复导出把上次构建生成的程序集特性当成源码。
        var allCs = Directory.EnumerateFiles(output, "*.cs", SearchOption.AllDirectories)
            .Where(file =>
            {
                var path = Path.GetRelativePath(output, file);
                return !path.StartsWith("obj" + Path.DirectorySeparatorChar, StringComparison.OrdinalIgnoreCase)
                    && !path.StartsWith("bin" + Path.DirectorySeparatorChar, StringComparison.OrdinalIgnoreCase);
            }).ToList();
        parsedTrees = allCs
            .Where(file => !IsGeneratedSupportPath(file))
            .AsParallel()
            .Select(file => Microsoft.CodeAnalysis.CSharp.CSharpSyntaxTree.ParseText(File.ReadAllText(file), parseOptions, file))
            .ToList();
        supportTrees = allCs
            .Where(IsGeneratedSupportPath)
            .AsParallel()
            .Select(file => Microsoft.CodeAnalysis.CSharp.CSharpSyntaxTree.ParseText(File.ReadAllText(file), parseOptions, file))
            .ToList();
        var workTrees = new List<Microsoft.CodeAnalysis.SyntaxTree>(parsedTrees.Count + supportTrees.Count + companions.Count);
        workTrees.AddRange(parsedTrees);
        workTrees.AddRange(supportTrees);
        workTrees.AddRange(companions);
        return workTrees;
    }

    /// <summary>
    /// 类型对应的文件路径：命名空间按层建目录、类型名去掉泛型 arity 后缀（<c>List`1</c> 写成
    /// <c>List.cs</c>），路径里的非法字符换成下划线。去掉 arity 后可能撞名（<c>Foo`1</c> 与
    /// <c>Foo`2</c>），这时把 arity 加回文件名——少一个文件就等于少一个类型。
    /// 若嵌套命名空间或根路径造成总路径逼近 Windows MAX_PATH（260），自动折叠目录并截短文件名。
    /// </summary>
    internal static string ScriptPath(
        string root,
        MetadataTypeMembers type,
        HashSet<string> taken)
    {
        const int maxFullPath = 240;
        var directory = string.IsNullOrEmpty(type.Namespace)
            ? root
            : Path.Combine(
                [root, .. type.Namespace.Split('.').Select(SafeName)]);
        var baseName = SafeName(MetadataTypeNaming.Simple(type.Name));
        if (baseName.Length > 120)
        {
            var longHash = Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(Encoding.UTF8.GetBytes(type.Name)))[..12];
            baseName = $"{baseName[..107]}_{longHash}";
        }

        var rawIdentity = string.IsNullOrEmpty(type.Namespace)
            ? type.Name
            : $"{type.Namespace}.{type.Name}";
        var nameHash8 = Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(Encoding.UTF8.GetBytes(rawIdentity)))[..8];

        void CollapseNamespaceDirectory()
        {
            if (string.IsNullOrEmpty(type.Namespace))
            {
                return;
            }

            var nsHash = Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(Encoding.UTF8.GetBytes(type.Namespace)))[..12];
            var firstSeg = SafeName(type.Namespace.Split('.')[0]);
            if (firstSeg.Length > 32)
            {
                firstSeg = firstSeg[..32];
            }

            directory = Path.Combine(root, $"{firstSeg}_{nsHash}");
            if (Path.Combine(directory, ".cs").Length + 12 > maxFullPath)
            {
                directory = Path.Combine(root, nsHash);
                if (Path.Combine(directory, ".cs").Length + 12 > maxFullPath)
                {
                    directory = root;
                }
            }
        }

        string FitForSuffix(string suffixText)
        {
            var dirAndExtLen = Path.Combine(directory, ".cs").Length;
            var allowedBaseLen = Math.Max(1, maxFullPath - dirAndExtLen - suffixText.Length);
            if (baseName.Length <= allowedBaseLen)
            {
                return baseName;
            }

            if (allowedBaseLen >= 10)
            {
                return $"{baseName[..(allowedBaseLen - 9)]}_{nameHash8}";
            }

            if (allowedBaseLen >= 6)
            {
                return $"{baseName[..(allowedBaseLen - 5)]}_{nameHash8[..4]}";
            }

            return nameHash8[..allowedBaseLen];
        }

        var initial = Path.Combine(directory, $"{baseName}.cs");
        if (initial.Length <= maxFullPath && taken.Add(initial))
        {
            return initial;
        }

        if (initial.Length > maxFullPath || Path.Combine(directory, ".cs").Length + 12 > maxFullPath)
        {
            var prevDir = directory;
            CollapseNamespaceDirectory();
            var fitted = FitForSuffix(string.Empty);
            var candidate = Path.Combine(directory, $"{fitted}.cs");
            if ((initial.Length > maxFullPath || !string.Equals(prevDir, directory, StringComparison.Ordinal))
                && taken.Add(candidate))
            {
                return candidate;
            }
        }

        for (var suffix = 2; ; suffix++)
        {
            var suffixText = $"_{suffix}";
            var fitted = FitForSuffix(suffixText);
            var candidate = Path.Combine(directory, $"{fitted}{suffixText}.cs");
            if (taken.Add(candidate))
            {
                return candidate;
            }
        }
    }

    private static int CountToken(string source, string token)
    {
        var count = 0;
        for (var index = 0; (index = source.IndexOf(token, index, StringComparison.Ordinal)) >= 0; )
        {
            count++;
            index += token.Length;
        }

        return count;
    }

    private static bool MatchesTypeFilter(MetadataTypeMembers type, HashSet<string> filter)
    {
        var simple = MetadataTypeNaming.Simple(type.Name);
        return filter.Contains(simple)
            || filter.Contains(type.Name)
            || filter.Contains(type.FullName);
    }

    /// <summary>这个类型是不是属于目标镜像。镜像按 typeStart/typeCount 划定自己的类型区间。</summary>
    private static bool Owns(MetadataMemberModel model, MetadataTypeMembers type, string imageName)
    {
        foreach (var image in model.Images)
        {
            if (string.Equals(image.Name, imageName, StringComparison.OrdinalIgnoreCase))
            {
                return type.Index >= image.TypeStart
                    && type.Index < image.TypeStart + image.TypeCount;
            }
        }

        return false;
    }

    /// <summary>一个类型连同它所有嵌套类型的方法——嵌套类型是跟着外层写在同一个文件里的。</summary>
    /// <summary>该类型及其嵌套类型里所有字段式/接口/抽象事件的 add / remove 访问器方法下标；自定义事件（无同名后备字段）保留供反编译。</summary>
    private static HashSet<int> EventAccessorIndices(MetadataMemberModel model, MetadataTypeMembers type)
    {
        const int TypeInterface = 0x20;
        const int MethodAbstract = 0x400;
        var indices = new HashSet<int>();
        void Collect(MetadataTypeMembers current)
        {
            var isInterface = (current.Flags & TypeInterface) != 0;
            var fieldNames = new HashSet<string>(StringComparer.Ordinal);
            for (var f = current.Fields.Start; f < current.Fields.End && f < model.Fields.Length; f++)
            {
                if (f >= 0)
                {
                    fieldNames.Add(model.Fields[f].Name);
                }
            }

            for (var slot = current.Events.Start; slot < current.Events.End; slot++)
            {
                if (slot < 0 || slot >= model.Events.Length)
                {
                    continue;
                }

                var @event = model.Events[slot];
                var addIndex = current.Methods.Start + @event.Add;
                var isAbstract = @event.Add >= 0
                    && addIndex < current.Methods.End
                    && addIndex < model.Methods.Length
                    && (model.Methods[addIndex].Flags & MethodAbstract) != 0;
                // 仅跳过字段式事件（有同名后备字段）或接口/抽象事件；无后备字段的自定义事件需要反编译其 add/remove 实现体。
                if (!isInterface && !isAbstract && !fieldNames.Contains(@event.Name))
                {
                    continue;
                }

                foreach (var relative in new[] { @event.Add, @event.Remove })
                {
                    var index = current.Methods.Start + relative;
                    if (relative >= 0 && index < current.Methods.End && index < model.Methods.Length)
                    {
                        indices.Add(index);
                    }
                }
            }

            for (var slot = current.NestedTypes.Start; slot < current.NestedTypes.End; slot++)
            {
                if (slot >= 0 && slot < model.NestedTypeIndices.Length
                    && model.TypeAt(model.NestedTypeIndices[slot]) is { } nested
                    && nested.Index != current.Index)
                {
                    Collect(nested);
                }
            }
        }

        Collect(type);
        return indices;
    }

    /// <summary>
    /// 根类型及其嵌套类型里所有委托类型（父类是 <c>System.MulticastDelegate</c> / <c>System.Delegate</c>）的方法。
    /// 类型壳把它们写成 <c>delegate</c> 声明，方法体不会出现在产物里。
    /// </summary>
    internal static HashSet<int> DelegateMemberIndices(
        MetadataMemberModel model,
        MetadataTypeMembers type)
    {
        var indices = new HashSet<int>();
        void Collect(MetadataTypeMembers current)
        {
            if (current.ParentTypeIndex >= 0
                && model.TypeAt(current.ParentTypeIndex) is { Namespace: "System", Name: "MulticastDelegate" or "Delegate" })
            {
                for (var index = current.Methods.Start; index < current.Methods.End && index < model.Methods.Length; index++)
                {
                    if (index >= 0)
                    {
                        indices.Add(index);
                    }
                }
            }

            for (var slot = current.NestedTypes.Start; slot < current.NestedTypes.End; slot++)
            {
                if (slot >= 0 && slot < model.NestedTypeIndices.Length
                    && model.TypeAt(model.NestedTypeIndices[slot]) is { } nested
                    && nested.Index != current.Index)
                {
                    Collect(nested);
                }
            }
        }

        Collect(type);
        return indices;
    }

    /// <summary>
    /// 编译器生成的状态机（<c>&lt;Foo&gt;d__N</c>，元数据里不可言说的名字）里的方法。类型壳不发出这些嵌套类型，
    /// 它们的 MoveNext 体只在折回宿主时出现，丢块单独记账。
    /// </summary>
    private static HashSet<int> StateMachineMethodIndices(
        MetadataMemberModel model,
        MetadataTypeMembers type)
    {
        var indices = new HashSet<int>();
        void Visit(MetadataTypeMembers current, bool hidden)
        {
            hidden |= DisplayClassLambdaFolding.IsStateMachineName(current.Name);
            if (hidden)
            {
                for (var index = current.Methods.Start; index < current.Methods.End; index++)
                {
                    if (index >= 0 && index < model.Methods.Length)
                    {
                        indices.Add(model.Methods[index].Index);
                    }
                }
            }

            for (var slot = current.NestedTypes.Start; slot < current.NestedTypes.End; slot++)
            {
                if (slot >= 0
                    && slot < model.NestedTypeIndices.Length
                    && model.TypeAt(model.NestedTypeIndices[slot]) is { } nested
                    && nested.Index != current.Index)
                {
                    Visit(nested, hidden);
                }
            }
        }

        Visit(type, hidden: false);
        return indices;
    }

    private static IEnumerable<MetadataMethodMember> Reachable(
        MetadataMemberModel model,
        MetadataTypeMembers type)
    {
        for (var index = type.Methods.Start; index < type.Methods.End; index++)
        {
            if (index >= 0 && index < model.Methods.Length)
            {
                yield return model.Methods[index];
            }
        }

        for (var slot = type.NestedTypes.Start; slot < type.NestedTypes.End; slot++)
        {
            if (slot < 0 || slot >= model.NestedTypeIndices.Length)
            {
                continue;
            }

            if (model.TypeAt(model.NestedTypeIndices[slot]) is { } nested
                && nested.Index != type.Index)
            {
                foreach (var method in Reachable(model, nested))
                {
                    yield return method;
                }
            }
        }
    }

    private static int Decompile(string[] args)
    {
        if (args.Length < 10)
        {
            throw new ArgumentException(
                "用法：decompile <benchmark.json> <cutover.json> "
                + "<ELF> <global-metadata.dat> <script.json> "
                + "<地址|token:值> <输出.cs> <镜像名> <source-profile.json> "
                + "[CodeRegistration|auto MetadataRegistration|auto runtime-facts.json]");
        }

        if (CoreCutover.Resolve(args[1], args[2]) != DecompilerCore.CSharp)
        {
            Console.Error.WriteLine(
                "冻结门禁尚未接受 C# 核心；默认核心保持 python-oracle。");
            return 3;
        }

        var benchmark = BenchmarkArtifacts.ReadBenchmark(args[1]);
        var profile = PortableRegistrationLayout.Attach(
            SourceProfileJson.Deserialize<SourceProfileBundle>(
                File.ReadAllText(args[9])));
        var acceptedProfile = benchmark.Profiles.Values.Any(item =>
            item.AcceptedProfiles == 1
            && item.SelectedProfile.EndsWith(
                $"@{profile.ContentHash}",
                StringComparison.OrdinalIgnoreCase));
        if (!acceptedProfile)
        {
            throw new InvalidDataException(
                "生产 source profile 与通过门禁的 profile 哈希不一致。");
        }

        var runtimeEvidence = benchmark.Semantics.Values
            .Where(item => item.HelperPredictions > 0)
            .Select(item => item.RuntimeEvidenceFingerprint)
            .Distinct(StringComparer.OrdinalIgnoreCase)
            .ToArray();
        if (runtimeEvidence.Length > 0 && args.Length < 13)
        {
            throw new InvalidDataException(
                "基准使用了动态 helper Fact；生产入口必须提供同 profile 的 runtime-facts.json。");
        }
        if (runtimeEvidence.Length > 0)
        {
            var fingerprint = BenchmarkArtifacts.ComputeInputFingerprint([args[12]]);
            if (!runtimeEvidence.Contains(
                    fingerprint,
                    StringComparer.OrdinalIgnoreCase))
            {
                throw new InvalidDataException(
                    "生产 runtime-facts.json 与通过门禁的运行时证据指纹不一致。");
            }
        }

        return NativeDecompile(
            ["native-decompile", .. args.Skip(3)]);
    }

    private static int PrintBaseline()
    {
        Console.WriteLine(
            JsonSerializer.Serialize(
                CutoverGate.FrozenBaseline(),
                IndentedJsonOptions));
        return 0;
    }

    private static int RunBenchmark(string[] args)
    {
        if (args.Length != 3)
        {
            throw new ArgumentException("用法：benchmark <配置.json> <结果.json>");
        }

        var configurations = JsonSerializer.Deserialize<BenchmarkGameConfiguration[]>(
            File.ReadAllText(args[1]),
            CaseInsensitiveJsonOptions)
            ?? throw new InvalidDataException("基准配置为空。");
        var result = new LayeredBenchmarkRunner().Run(configurations);
        BenchmarkArtifacts.WriteBenchmark(args[2], result);
        var decision = CutoverGate.EvaluateLayered(
            CutoverGate.FrozenBaseline(),
            result);
        BenchmarkReportWriter.Write(
            Path.ChangeExtension(args[2], ".md"),
            result,
            decision);
        Console.WriteLine(Path.GetFullPath(args[2]));
        Console.WriteLine(decision.Accepted ? "验收通过" : "验收未通过");
        foreach (var failure in decision.Failures)
        {
            Console.WriteLine($"- {failure}");
        }

        return decision.Accepted ? 0 : 3;
    }

    private static int Cutover(string[] args)
    {
        if (args.Length != 3)
        {
            throw new ArgumentException("用法：cutover <结果.json> <切换清单.json>");
        }

        var decision = CoreCutover.EvaluateAndWrite(args[1], args[2]);
        Console.WriteLine(Path.GetFullPath(args[2]));
        Console.WriteLine(decision.Accepted
            ? "默认核心可切换为 C#。"
            : "门槛未满足，继续使用 Python 回归 oracle。");
        foreach (var failure in decision.Failures)
        {
            Console.WriteLine($"- {failure}");
        }

        return decision.Accepted ? 0 : 3;
    }

    private static int CoreStatus(string[] args)
    {
        if (args.Length != 3)
        {
            throw new ArgumentException("用法：core-status <结果.json> <切换清单.json>");
        }

        var core = CoreCutover.Resolve(args[1], args[2]);
        Console.WriteLine(core == DecompilerCore.CSharp ? "csharp" : "python-oracle");
        return core == DecompilerCore.CSharp ? 0 : 3;
    }

    private static int UnicornStatus()
    {
        var executor = new UnicornProbeExecutor();
        Console.WriteLine($"executor={executor.Name}");
        Console.WriteLine($"available={executor.Availability.IsAvailable}");
        if (!string.IsNullOrWhiteSpace(executor.Availability.Reason))
        {
            Console.WriteLine($"reason={executor.Availability.Reason}");
        }

        return executor.Availability.IsAvailable ? 0 : 2;
    }

    private static int ProbeHelpers(string[] args)
    {
        if (args.Length < 4)
        {
            throw new ArgumentException(
                "用法：probe-helpers <二进制镜像> <source-profile.json> <输出 runtime-facts.json> [--cache <目录>] [--allow-unavailable]");
        }

        var binaryPath = args[1];
        var profilePath = args[2];
        var outputPath = Path.GetFullPath(args[3]);
        string? cacheDir = null;
        var allowUnavailable = false;
        for (var i = 4; i < args.Length; i++)
        {
            if (string.Equals(args[i], "--cache", StringComparison.Ordinal) && i + 1 < args.Length)
            {
                cacheDir = args[++i];
            }
            else if (string.Equals(args[i], "--allow-unavailable", StringComparison.Ordinal))
            {
                allowUnavailable = true;
            }
            else
            {
                throw new ArgumentException($"未知选项：{args[i]}");
            }
        }

        var executor = new UnicornProbeExecutor();
        if (!executor.Availability.IsAvailable)
        {
            Console.Error.WriteLine(
                $"Unicorn 后端不可用（{executor.Name}）：{executor.Availability.Reason}");
            return allowUnavailable ? 0 : 2;
        }

        var image = BinaryImageLoader.Load(binaryPath);
        var profile = SourceProfileJson.Deserialize<SourceProfileBundle>(File.ReadAllText(profilePath));
        IProbeCache? cache = string.IsNullOrWhiteSpace(cacheDir) ? null : new FileProbeCache(cacheDir);
        var prober = new DynamicHelperProber(executor, cache);
        var candidates = DynamicHelperProber.DiscoverCandidatesFromSymbols(image, profile);
        var report = prober.ProbeAsync(image, profile, candidates).AsTask().GetAwaiter().GetResult();

        var dir = Path.GetDirectoryName(outputPath);
        if (!string.IsNullOrEmpty(dir))
        {
            Directory.CreateDirectory(dir);
        }

        File.WriteAllText(outputPath, JsonSerializer.Serialize(report.Evidence, RuntimeFactsJsonOptions));
        Console.WriteLine(
            $"已探针 {candidates.Length} 个候选 helper：升格 Fact {report.Facts.Length} 个，候选 {report.Candidates.Length} 个 -> {outputPath}");
        return 0;
    }

    /// <summary>
    /// 文件名消毒。<see cref="Path.GetInvalidFileNameChars"/> 在 Unix 上只挡 <c>/</c> 与 <c>NUL</c>，
    /// 而编译器生成的类型名里满是 <c>&lt;&gt;|`,[]</c>——在 macOS 上导得出来的目录，拷到 Windows
    /// 上就打不开了。所以按两个平台的并集来挡，与 AssetRipper 的做法一致。
    /// </summary>
    private static string SafeName(string value) =>
        ExportProjectWriter.SafeFileName(value);

    private static ulong ParseUnsigned(string text)
    {
        var normalized = text.Trim();
        return normalized.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? ulong.Parse(
                normalized[2..],
                NumberStyles.AllowHexSpecifier,
                CultureInfo.InvariantCulture)
            : ulong.Parse(
                normalized,
                NumberStyles.None,
                CultureInfo.InvariantCulture);
    }

    private sealed record MethodAudit(int Index, uint Token, ulong Address, string Status, string[] Problems,
        string DeclaringType, string Name, Dictionary<string, int>? Residuals);

    private sealed class RootExportOutcome(MetadataTypeMembers type, string outputPath)
    {
        public MetadataTypeMembers Type { get; } = type;
        public string OutputPath { get; } = outputPath;
        public int Members { get; set; }
        public List<MethodAudit> Methods { get; } = [];
        public List<RuntimeDelegateDeclaration> RuntimeDelegates { get; } = [];
        public int DeclarationOnly { get; set; }
        public int Unbound { get; set; }
        public int Decompiled { get; set; }
        public long Characters { get; set; }
        public bool Written { get; set; }
        public string? ShellError { get; set; }
        public (int Methods, int Blocks) DroppedVisible { get; set; }
        public (int Methods, int Blocks) DroppedHidden { get; set; }
        public (int Methods, int Blocks) EmittedLanding { get; set; }
        public (int Methods, int Blocks) OrphanDead { get; set; }
        public (int Methods, int Blocks) IndirectDead { get; set; }
        public (int Methods, int Blocks) OtherDead { get; set; }
        public int UnresolvedSwitches { get; set; }
        public int FlowRejected { get; set; }
        public int FlowMismatch { get; set; }
        public List<string> Failures { get; } = [];
        public List<string> DiagnosticLogs { get; } = [];
        public Dictionary<string, int> Shapes { get; } = new(StringComparer.Ordinal);
        public Dictionary<string, int> PassReverts { get; } = new(StringComparer.Ordinal);
        public Dictionary<string, int> DomTreeSkips { get; } = new(StringComparer.Ordinal);
        public Dictionary<string, int> Reductions { get; } = new(StringComparer.Ordinal);
    }

    private static int ResolveExportWorkers(int rootCount)
    {
        if (rootCount <= 1)
        {
            return 1;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_EXPORT_JOBS") is { Length: > 0 } raw
            && int.TryParse(raw, NumberStyles.Integer, CultureInfo.InvariantCulture, out var parsed))
        {
            return Math.Clamp(parsed, 1, Math.Min(rootCount, 16));
        }

        // 默认开启多核并行（上限 8，避免高并发内存峰值），大工程导出提速 4–7×。
        return Math.Clamp(Environment.ProcessorCount, 1, Math.Min(rootCount, 8));
    }

    private static void MergeCounts(Dictionary<string, int> target, Dictionary<string, int> source)
    {
        foreach (var (key, value) in source)
        {
            target[key] = target.GetValueOrDefault(key) + value;
        }
    }

    private static ulong? ParseOptionalUnsigned(string text) =>
        string.Equals(text, "auto", StringComparison.OrdinalIgnoreCase)
            ? null
            : ParseUnsigned(text);

    private static void PrintHelp()
    {
        Console.WriteLine(
            """
            Khymics.Decompiler (ARM64 ELF / Unity 2020–6000)

              export | export-project [选项] <输入> ...
                  三种调用方式：
                  1) 一键模式：export [选项] <game.apk|game.aab|game.xapk|game.apks|game.zip|游戏目录> <输出目录> [镜像名|all|auto] [profile|auto|none] [过滤]
                  2) 无转储模式：export [选项] <libil2cpp.so> <global-metadata.dat> <输出目录> [镜像名|all] [profile|auto|none] [过滤]
                  3) 经典模式：export [选项] <libil2cpp.so> <global-metadata.dat> <script.json|none> <输出目录> [镜像名|all] [profile|auto|none] [过滤]
                  选项：
                    --allow-lossy-fixes        允许有损启发式编译兜底（默认 SafeOnly 严格保语义）
                    --block-scoped-namespaces  生成传统块级 namespace（兼容 Unity 2020–2021 / C# 9）
                    --no-project-files         仅导出 .cs 源码，不生成 .csproj / .asmdef / .sln / Refs/Il2CppStubs.dll
                    --strict-compile           存在任何 Roslyn 编译错误时返回退出码 4
                    --method-budget <秒>       单方法反编译时间预算（默认 300 秒）

              selfaudit <ELF> <metadata> <script.json|none> <导出目录> <镜像名> <profile|auto|none> [fix|--fix] [--allow-lossy-fixes] [--block-scoped-namespaces]
                  使用与 export 对齐的目标 SDK 引用与外部桩审计已导出目录的编译错误，并可选就地执行放宽与修复。

              widen <导出目录>
                  单独对已导出目录执行访问性放宽。

              native-decompile <ELF> <global-metadata.dat> <script.json|none> <地址|token:值> <输出.cs> [镜像名] [profile codeReg|auto metadataReg|auto runtimeFacts]
                  从 ARM64 二进制与 metadata 反编译单个方法并输出 C# 与 sidecar。

              source-profile | metadata-members | metadata-method | fields | disasm | eh-audit | usage-probe | resolve-audit
                  元数据、二进制、反汇编、异常处理表与运行时用法诊断子命令。

              syntax-audit <C# 文件>
                  检查 Roslyn 语法诊断。

              compilation-audit <C# 文件|目录> <Il2CppIntrinsics.g.cs>
                  输出 Roslyn 编译错误，并区分外部依赖与内部发射错误。

              legacy-emit <LiftedMethod.json> <输出目录>
                  导入 Python IR schema v1，并输出 C#、事实和诊断 sidecar。

              decompile | baseline | benchmark | cutover | core-status
                  基准回归与核心切换门禁子命令。

              unicorn-status | probe-helpers <二进制> <profile.json> <runtime-facts.json> [--cache <目录>] [--allow-unavailable]
                  检查 Unicorn v2 本地库可用性并执行动态 helper 探针。
            """);
    }
}
