using System.Collections.Immutable;
using System.Text.Json;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Compatibility;

public static class LegacyIrImporter
{
    public static LegacyIrImportResult ImportFile(string path)
    {
        using var stream = File.OpenRead(path);
        using var document = JsonDocument.Parse(stream);
        return Import(document.RootElement);
    }

    public static LegacyIrImportResult Import(JsonElement root)
    {
        var version = root.TryGetProperty("schema_version", out var schema)
            ? schema.GetInt32()
            : 0;
        if (version is not 0 and not 1)
        {
            throw new InvalidDataException($"不支持旧 IR schema {version}。");
        }

        if (!root.TryGetProperty("statements", out var statements)
            || statements.ValueKind != JsonValueKind.Array)
        {
            throw new InvalidDataException("输入不是 LiftedMethod IR：缺少 statements。");
        }

        var address = LegacyJson.OptionalUInt64(root, "address") ?? 0;
        var fullName = LegacyJson.RequiredString(root, "name");
        var declaringName = LegacyJson.OptionalString(root, "declaring_type")
            ?? OwnerFrom(fullName);
        var declaringType = ManagedTypeParser.ParseTypeKey(declaringName, assembly: null);
        var methodName = MethodFrom(fullName);
        var method = new MethodKey(declaringType, methodName);
        var isStatic = root.TryGetProperty("is_static", out var staticFlag)
            && staticFlag.GetBoolean();
        var methodEvidence = new EvidenceSet(
            [EvidenceRef.Instruction(address, 0, "legacy.method", "由旧 Python IR 导入")]);

        var parameterTypes = ReadStrings(root, "parameter_types");
        var parameterNames = ReadStrings(root, "parameter_names");
        var argumentCount = LegacyJson.OptionalInt32(root, "argument_count")
            ?? Math.Max(parameterTypes.Length, parameterNames.Length);
        var parameters = Enumerable.Range(0, argumentCount)
            .Select(index =>
            {
                var typeName = index < parameterTypes.Length ? parameterTypes[index] : null;
                var name = index < parameterNames.Length && !string.IsNullOrWhiteSpace(parameterNames[index])
                    ? parameterNames[index]
                    : $"arg{index}";
                return new SemanticExpression.Parameter(
                    index,
                    name,
                    ManagedTypeParser.Parse(typeName, methodEvidence),
                    methodEvidence);
            })
            .ToImmutableArray();

        var diagnostics = new DiagnosticBag();
        var valueReader = new LegacyValueReader(declaringType, parameters);
        var statementReader = new LegacyStatementReader(declaringType, valueReader, diagnostics);
        var body = statementReader.ReadBlock(statements);
        var returnType = ManagedTypeParser.Parse(
            LegacyJson.OptionalString(root, "return_type") ?? "void",
            methodEvidence);

        var semantic = new SemanticMethod(method, isStatic, returnType, parameters)
        {
            EntryBlockId = 0
        };
        PopulateSemanticBlocks(semantic, body);
        foreach (var diagnostic in diagnostics.Items)
        {
            semantic.Diagnostics.Add(diagnostic);
        }

        var fallback = body.Statements.Any(ContainsGoto)
            ? StructuringFallback.Goto
            : StructuringFallback.Structured;
        var structured = new StructuredMethod(
            method,
            isStatic,
            returnType,
            parameters,
            body,
            fallback,
            diagnostics.Items.ToImmutableArray());
        return new LegacyIrImportResult(semantic, structured);
    }

    private static void PopulateSemanticBlocks(SemanticMethod semantic, StructuredStatement.Block root)
    {
        if (!HasControlFlow(root))
        {
            var flat = ImmutableArray.CreateBuilder<SemanticStatement>();
            CollectFlatSemantics(root, flat);
            semantic.AddBlock(new SemanticBlock(0, flat.ToImmutable()));
            return;
        }

        var builder = new LegacyCfgBuilder();
        var labelBlocks = new Dictionary<string, int>(StringComparer.Ordinal);
        var definedLabels = new HashSet<string>(StringComparer.Ordinal);
        PreallocateLabels(root, builder, labelBlocks);
        var entry = builder.NewBlock();
        semantic.EntryBlockId = entry;
        var end = LowerBlock(root, entry, builder, labelBlocks, definedLabels, breakTarget: null, continueTarget: null);
        _ = end;
        foreach (var block in builder.Finish())
        {
            semantic.AddBlock(block);
        }
    }

    private static bool HasControlFlow(StructuredStatement statement) => statement switch
    {
        StructuredStatement.Block block => block.Statements.Any(HasControlFlow),
        StructuredStatement.Semantic => false,
        _ => true
    };

    private static void CollectFlatSemantics(StructuredStatement statement, ImmutableArray<SemanticStatement>.Builder flat)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic leaf:
                flat.Add(leaf.Statement);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectFlatSemantics(child, flat);
                }

                break;
        }
    }

    private static void PreallocateLabels(
        StructuredStatement statement,
        LegacyCfgBuilder builder,
        Dictionary<string, int> labelBlocks)
    {
        switch (statement)
        {
            case StructuredStatement.Label label:
                if (!labelBlocks.ContainsKey(label.Name))
                {
                    labelBlocks[label.Name] = builder.NewBlock();
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    PreallocateLabels(child, builder, labelBlocks);
                }

                break;
            case StructuredStatement.If conditional:
                PreallocateLabels(conditional.Then, builder, labelBlocks);
                if (conditional.Else is not null)
                {
                    PreallocateLabels(conditional.Else, builder, labelBlocks);
                }

                break;
            case StructuredStatement.While loop:
                PreallocateLabels(loop.Body, builder, labelBlocks);
                break;
            case StructuredStatement.DoWhile loop:
                PreallocateLabels(loop.Body, builder, labelBlocks);
                break;
        }
    }

    private static int? LowerBlock(
        StructuredStatement.Block block,
        int? current,
        LegacyCfgBuilder builder,
        Dictionary<string, int> labelBlocks,
        HashSet<string> definedLabels,
        int? breakTarget,
        int? continueTarget)
    {
        foreach (var statement in block.Statements)
        {
            current = LowerStatement(statement, current, builder, labelBlocks, definedLabels, breakTarget, continueTarget);
        }

        return current;
    }

    private static int? LowerStatement(
        StructuredStatement statement,
        int? current,
        LegacyCfgBuilder builder,
        Dictionary<string, int> labelBlocks,
        HashSet<string> definedLabels,
        int? breakTarget,
        int? continueTarget)
    {
        switch (statement)
        {
            case StructuredStatement.Label label:
            {
                if (!definedLabels.Add(label.Name))
                {
                    throw new InvalidDataException($"旧 IR 存在重复标签定义：{label.Name}");
                }

                var target = labelBlocks[label.Name];
                if (builder.IsTerminated(target) || builder.StatementCount(target) > 0)
                {
                    var continuation = builder.NewBlock();
                    if (current is { } openFrom && !builder.IsTerminated(openFrom))
                    {
                        builder.Terminate(openFrom, new SemanticStatement.Branch(continuation, label.Evidence));
                    }

                    return continuation;
                }

                if (current is { } open && !builder.IsTerminated(open))
                {
                    builder.Terminate(open, new SemanticStatement.Branch(target, label.Evidence));
                }

                return target;
            }

            case StructuredStatement.Semantic leaf:
            {
                if (current is not { } open || builder.IsTerminated(open))
                {
                    return null;
                }

                builder.Add(open, leaf.Statement);
                if (leaf.Statement is SemanticStatement.Return or SemanticStatement.Throw)
                {
                    builder.MarkTerminated(open);
                    return null;
                }

                return open;
            }

            case StructuredStatement.Block nested:
                return LowerBlock(nested, current, builder, labelBlocks, definedLabels, breakTarget, continueTarget);

            case StructuredStatement.Goto jump:
            {
                if (current is not { } open || builder.IsTerminated(open))
                {
                    return null;
                }

                if (!labelBlocks.TryGetValue(jump.TargetLabel, out var target))
                {
                    target = builder.NewBlock();
                    labelBlocks[jump.TargetLabel] = target;
                }

                builder.Terminate(open, new SemanticStatement.Branch(target, jump.Evidence));
                return null;
            }

            case StructuredStatement.Break brk:
            {
                if (current is { } open && !builder.IsTerminated(open) && breakTarget is { } target)
                {
                    builder.Terminate(open, new SemanticStatement.Branch(target, brk.Evidence));
                }

                return null;
            }

            case StructuredStatement.Continue cont:
            {
                if (current is { } open && !builder.IsTerminated(open) && continueTarget is { } target)
                {
                    builder.Terminate(open, new SemanticStatement.Branch(target, cont.Evidence));
                }

                return null;
            }

            case StructuredStatement.If conditional:
            {
                if (current is not { } open || builder.IsTerminated(open))
                {
                    return null;
                }

                var thenEntry = builder.NewBlock();
                var mergeBlock = builder.NewBlock();
                var elseEntry = conditional.Else is not null ? builder.NewBlock() : mergeBlock;
                builder.Terminate(open, new SemanticStatement.ConditionalBranch(conditional.Condition, thenEntry, elseEntry, conditional.Evidence));

                var thenEnd = LowerBlock(conditional.Then, thenEntry, builder, labelBlocks, definedLabels, breakTarget, continueTarget);
                if (thenEnd is { } openThen && !builder.IsTerminated(openThen))
                {
                    builder.Terminate(openThen, new SemanticStatement.Branch(mergeBlock, conditional.Evidence));
                }

                if (conditional.Else is not null)
                {
                    var elseEnd = LowerBlock(conditional.Else, elseEntry, builder, labelBlocks, definedLabels, breakTarget, continueTarget);
                    if (elseEnd is { } openElse && !builder.IsTerminated(openElse))
                    {
                        builder.Terminate(openElse, new SemanticStatement.Branch(mergeBlock, conditional.Evidence));
                    }
                }

                return mergeBlock;
            }

            case StructuredStatement.While loop:
            {
                if (current is not { } open || builder.IsTerminated(open))
                {
                    return null;
                }

                var header = builder.NewBlock();
                var bodyEntry = builder.NewBlock();
                var exit = builder.NewBlock();
                builder.Terminate(open, new SemanticStatement.Branch(header, loop.Evidence));
                builder.Terminate(header, new SemanticStatement.ConditionalBranch(loop.Condition, bodyEntry, exit, loop.Evidence));

                var bodyEnd = LowerBlock(loop.Body, bodyEntry, builder, labelBlocks, definedLabels, breakTarget: exit, continueTarget: header);
                if (bodyEnd is { } openBody && !builder.IsTerminated(openBody))
                {
                    builder.Terminate(openBody, new SemanticStatement.Branch(header, loop.Evidence));
                }

                return exit;
            }

            case StructuredStatement.DoWhile loop:
            {
                if (current is not { } open || builder.IsTerminated(open))
                {
                    return null;
                }

                var bodyEntry = builder.NewBlock();
                var latch = builder.NewBlock();
                var exit = builder.NewBlock();
                builder.Terminate(open, new SemanticStatement.Branch(bodyEntry, loop.Evidence));

                var bodyEnd = LowerBlock(loop.Body, bodyEntry, builder, labelBlocks, definedLabels, breakTarget: exit, continueTarget: latch);
                if (bodyEnd is { } openBody && !builder.IsTerminated(openBody))
                {
                    builder.Terminate(openBody, new SemanticStatement.Branch(latch, loop.Evidence));
                }

                builder.Terminate(latch, new SemanticStatement.ConditionalBranch(loop.Condition, bodyEntry, exit, loop.Evidence));
                return exit;
            }

            default:
                return current;
        }
    }

    private sealed class LegacyCfgBuilder
    {
        private readonly List<List<SemanticStatement>> _blocks = [];
        private readonly List<bool> _terminated = [];

        public int NewBlock()
        {
            var id = _blocks.Count;
            _blocks.Add([]);
            _terminated.Add(false);
            return id;
        }

        public bool IsTerminated(int blockId) => _terminated[blockId];

        public int StatementCount(int blockId) => _blocks[blockId].Count;

        public void MarkTerminated(int blockId) => _terminated[blockId] = true;

        public void Add(int blockId, SemanticStatement statement)
        {
            if (_terminated[blockId])
            {
                throw new InvalidDataException($"旧 IR 向已终结基本块 B{blockId} 追加了语句。");
            }

            _blocks[blockId].Add(statement);
        }

        public void Terminate(int blockId, SemanticStatement terminator)
        {
            if (_terminated[blockId])
            {
                throw new InvalidDataException($"旧 IR 基本块 B{blockId} 重复终结。");
            }

            _blocks[blockId].Add(terminator);
            _terminated[blockId] = true;
        }

        public IEnumerable<SemanticBlock> Finish() =>
            _blocks.Select((statements, id) => new SemanticBlock(id, statements.ToImmutableArray()));
    }

    private static bool ContainsGoto(StructuredStatement statement) => statement switch
    {
        StructuredStatement.Goto => true,
        StructuredStatement.Block block => block.Statements.Any(ContainsGoto),
        StructuredStatement.If conditional =>
            ContainsGoto(conditional.Then)
            || conditional.Else is not null && ContainsGoto(conditional.Else),
        StructuredStatement.While loop => ContainsGoto(loop.Body),
        StructuredStatement.DoWhile loop => ContainsGoto(loop.Body),
        _ => false
    };

    private static string[] ReadStrings(JsonElement root, string name) =>
        root.TryGetProperty(name, out var array) && array.ValueKind == JsonValueKind.Array
            ? array.EnumerateArray().Select(item => item.GetString() ?? string.Empty).ToArray()
            : [];

    private static string OwnerFrom(string name)
    {
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        return separator < 0 ? "UnknownType" : name[..separator];
    }

    private static string MethodFrom(string name)
    {
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        return separator < 0 ? name : name[(separator + 2)..];
    }
}
