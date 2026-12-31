using System.Collections.Concurrent;
using System.Collections.Immutable;
using System.Globalization;
using System.Security.Cryptography;
using System.Text;
using System.Threading.Channels;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Pipeline;
using Khymics.Host.Models;

namespace Khymics.Host.Services;

/// <summary>
/// Khymics 实时流式反编译服务（直接复用 Khymics.Decompiler 核心接口）：
/// 1) 打开 APK/XAPK 后解析全部程序集列表；
/// 2) 勾选程序集后仅反编译勾选的程序集，反编译完成一个脚本即推送给前端显示（一开始列表为空，边反编译边出现）；
/// 3) 每个脚本直接产出 C# 源码与核心解码的 ARM64 汇编；
/// 4) 所有反编译任务全部完成后解锁「输出代码」到指定目录。
/// </summary>
public sealed class KhymicsDecompileService : IDisposable
{
    private const int TypeInterface = 0x20;
    private const int MethodAbstract = 0x400;

    private readonly SemaphoreSlim _lifecycleGate = new(1, 1);
    private readonly string _cacheRoot = Path.Combine(Path.GetTempPath(), "Khymics", "sessions");

    private LoadedPackageSession? _loaded;
    private ActiveDecompileJob? _activeJob;

    private sealed class LoadedPackageSession : IDisposable
    {
        public required string SessionId { get; init; }
        public required string PackagePath { get; init; }
        public required string CacheDirectory { get; init; }
        public required PackageExtractionResult Package { get; init; }
        public required NativeDecompilerSession BaseSession { get; init; }
        public required MetadataMemberModel Model { get; init; }
        public required Il2CppTypeGraph Graph { get; init; }
        public required MetadataTypeNaming Naming { get; init; }
        public required CustomAttributeCatalog Attributes { get; init; }
        public required ImmutableDictionary<int, ImmutableHashSet<string>> FriendMap { get; init; }
        public required Dictionary<string, List<MetadataTypeMembers>> AssemblyRoots { get; init; }
        public required List<AssemblySummaryDto> Assemblies { get; init; }
        public required string ProfileSummary { get; init; }

        public void Dispose() => BaseSession.Dispose();
    }

    private sealed class ScriptEntry
    {
        public required string Key { get; init; }
        public required string AssemblyName { get; init; }
        public required string RelativePath { get; init; }
        public required string FileName { get; init; }
        public required string FolderPath { get; init; }
        public required MetadataTypeMembers Type { get; init; }
        public required string CsPath { get; init; }
        public required string AsmPath { get; init; }

        /// <summary>0 = pending, 1 = running, 2 = ready</summary>
        public int State;
        public TaskCompletionSource Completion { get; } = new(TaskCreationOptions.RunContinuationsAsynchronously);

        public ScriptFileItemDto ToDto() => new(
            Key,
            AssemblyName,
            RelativePath,
            FileName,
            FolderPath,
            Type.Index,
            Type.FullName);
    }

    private sealed class AssemblyRunContext : IDisposable
    {
        public required string AssemblyName { get; init; }
        public required string OutDir { get; init; }
        public required NativeDecompilerSession Session { get; init; }
        public required IReadOnlyDictionary<int, ulong> Addresses { get; init; }
        public required List<ScriptEntry> Entries { get; init; }

        public void Dispose() => Session.Dispose();
    }

    private sealed class ActiveDecompileJob : IDisposable
    {
        public required string JobId { get; init; }
        public required LoadedPackageSession PackageSession { get; init; }
        public required string WorkRoot { get; init; }
        public required IReadOnlyList<string> SelectedAssemblies { get; init; }
        public required List<ScriptEntry> AllEntries { get; init; }
        public required Dictionary<string, ScriptEntry> EntryByKey { get; init; }
        public required ConcurrentDictionary<string, AssemblyRunContext> AssemblyContexts { get; init; }
        public required CSharpTypeShellEmitter Emitter { get; init; }
        public required CancellationTokenSource Cts { get; init; }
        public ManualResetEventSlim PauseGate { get; } = new(initialState: true);
        public int CompletedFiles;
        public volatile bool IsRunning = true;
        public volatile bool IsPaused;
        public volatile bool IsAllDone;
        public Task? BackgroundTask { get; set; }

        private readonly object _subLock = new();
        private readonly List<Channel<DecompileStreamEvent>> _subscribers = [];
        private bool _streamCompleted;

        public ChannelReader<DecompileStreamEvent> Subscribe()
        {
            var channel = Channel.CreateUnbounded<DecompileStreamEvent>();
            lock (_subLock)
            {
                if (_streamCompleted)
                {
                    channel.Writer.TryComplete();
                }
                else
                {
                    _subscribers.Add(channel);
                }
            }

            return channel.Reader;
        }

        public void Unsubscribe(ChannelReader<DecompileStreamEvent> reader)
        {
            lock (_subLock)
            {
                _subscribers.RemoveAll(ch => ReferenceEquals(ch.Reader, reader));
            }
        }

        public void Broadcast(DecompileStreamEvent ev)
        {
            lock (_subLock)
            {
                foreach (var ch in _subscribers)
                {
                    ch.Writer.TryWrite(ev);
                }
            }
        }

        public void CompleteStream()
        {
            lock (_subLock)
            {
                _streamCompleted = true;
                foreach (var ch in _subscribers)
                {
                    ch.Writer.TryComplete();
                }

                _subscribers.Clear();
            }
        }

        public void Dispose()
        {
            try { Cts.Cancel(); } catch { }
            try { PauseGate.Set(); } catch { }
            IsRunning = false;
            IsPaused = false;
            CompleteStream();
            foreach (var ctx in AssemblyContexts.Values)
            {
                try { ctx.Dispose(); } catch { }
            }

            AssemblyContexts.Clear();
            PauseGate.Dispose();
            Cts.Dispose();
        }
    }

    public WorkspaceStatusDto GetStatus()
    {
        var loaded = _loaded;
        if (loaded is null)
        {
            return new WorkspaceStatusDto(false, null, null, null, 0, 0, 0, 0, null, [], null, [], false, false, false, 0, 0);
        }

        var job = _activeJob;
        return new WorkspaceStatusDto(
            Loaded: true,
            SessionId: loaded.SessionId,
            PackagePath: loaded.PackagePath,
            Package: loaded.Package,
            MetadataVersion: loaded.Model.Version,
            AssemblyCount: loaded.Assemblies.Count,
            TypeCount: loaded.Model.Types.Length,
            MethodCount: loaded.Model.Methods.Length,
            ProfileSummary: loaded.ProfileSummary,
            Assemblies: loaded.Assemblies,
            ActiveJobId: job?.JobId,
            SelectedAssemblies: job?.SelectedAssemblies ?? [],
            IsDecompiling: job?.IsRunning ?? false,
            IsPaused: job?.IsPaused ?? false,
            AllDone: job?.IsAllDone ?? false,
            CompletedFiles: job is null ? 0 : Volatile.Read(ref job.CompletedFiles),
            TotalFiles: job?.AllEntries.Count ?? 0);
    }

    public async Task<(PackageExtractionResult Extraction, WorkspaceStatusDto? Status, string? InitError)> OpenPackageAsync(
        string packagePath,
        CancellationToken ct)
    {
        var normalizedPath = Path.GetFullPath(packagePath);

        // 若请求的正是当前已加载的安装包，直接复用当前会话（不打断正在进行的反编译）
        if (_loaded is { } existing && string.Equals(existing.PackagePath, normalizedPath, StringComparison.OrdinalIgnoreCase))
        {
            return (existing.Package, GetStatus(), null);
        }

        var sessionId = DateTime.UtcNow.ToString("yyyyMMdd_HHmmss_", CultureInfo.InvariantCulture)
            + Guid.NewGuid().ToString("N")[..8];
        var sessionDir = Path.Combine(_cacheRoot, sessionId);

        var extraction = await Task.Run(() => ApkPackageExtractor.Extract(normalizedPath, sessionDir), ct);
        if (!extraction.Success || extraction.LibIl2CppPath is null || extraction.MetadataPath is null)
        {
            TryDeleteDirectory(sessionDir);
            return (extraction, null, extraction.ErrorMessage);
        }

        try
        {
            var loaded = await Task.Run(() => InitializePackage(sessionId, normalizedPath, sessionDir, extraction), ct);

            LoadedPackageSession? oldLoaded;
            ActiveDecompileJob? oldJob;
            await _lifecycleGate.WaitAsync(ct);
            try
            {
                oldJob = _activeJob;
                _activeJob = null;
                oldLoaded = _loaded;
                _loaded = loaded;
            }
            finally
            {
                _lifecycleGate.Release();
            }

            await DisposeJobSafeAsync(oldJob);
            if (oldLoaded is not null)
            {
                oldLoaded.Dispose();
                TryDeleteDirectory(oldLoaded.CacheDirectory);
            }

            return (extraction, GetStatus(), null);
        }
        catch (Exception ex)
        {
            TryDeleteDirectory(sessionDir);
            return (extraction, null, $"反编译器核心初始化失败：{ex.Message}");
        }
    }

    public async Task<StartDecompileResponse> StartDecompileAsync(
        IReadOnlyList<string> requestedAssemblies,
        CancellationToken ct)
    {
        var loaded = _loaded ?? throw new InvalidOperationException("请先加载 Android ARM64 APK / XAPK。");
        var selected = requestedAssemblies
            .Where(name => loaded.AssemblyRoots.ContainsKey(name))
            .Distinct(StringComparer.OrdinalIgnoreCase)
            .ToList();

        if (selected.Count == 0)
        {
            throw new ArgumentException("请至少勾选一个需要反编译的程序集。");
        }

        ActiveDecompileJob? previousJob;
        ActiveDecompileJob newJob;

        await _lifecycleGate.WaitAsync(ct);
        try
        {
            previousJob = _activeJob;
            _activeJob = null;
            newJob = CreateJob(loaded, selected);
            _activeJob = newJob;
        }
        finally
        {
            _lifecycleGate.Release();
        }

        await DisposeJobSafeAsync(previousJob);

        newJob.BackgroundTask = Task.Run(() => RunJobBackgroundAsync(newJob));

        return new StartDecompileResponse(
            JobId: newJob.JobId,
            Assemblies: newJob.SelectedAssemblies,
            TotalFiles: newJob.AllEntries.Count);
    }

    /// <summary>只返回已经反编译落盘的文件（反编译出哪个就显示哪个）。</summary>
    public IReadOnlyList<ScriptFileItemDto> GetReadyFiles() =>
        _activeJob?.AllEntries
            .Where(e => Volatile.Read(ref e.State) == 2)
            .Select(e => e.ToDto())
            .ToList() ?? [];

    public (ChannelReader<DecompileStreamEvent>? Reader, Action? Cleanup) SubscribeJob(string jobId)
    {
        var job = _activeJob;
        if (job is null || !string.Equals(job.JobId, jobId, StringComparison.Ordinal))
        {
            return (null, null);
        }

        var reader = job.Subscribe();
        return (reader, () => job.Unsubscribe(reader));
    }

    public bool PauseActiveJob()
    {
        var job = _activeJob;
        if (job is null || !job.IsRunning || job.IsAllDone)
        {
            return false;
        }

        job.IsPaused = true;
        job.PauseGate.Reset();
        job.Broadcast(new DecompileStreamEvent(
            "paused",
            job.JobId,
            null, null, null, null, null, null, null,
            Volatile.Read(ref job.CompletedFiles),
            job.AllEntries.Count,
            "已暂停反编译"));
        return true;
    }

    public bool ResumeActiveJob()
    {
        var job = _activeJob;
        if (job is null || !job.IsRunning || job.IsAllDone)
        {
            return false;
        }

        job.IsPaused = false;
        job.PauseGate.Set();
        job.Broadcast(new DecompileStreamEvent(
            "resumed",
            job.JobId,
            null, null, null, null, null, null, null,
            Volatile.Read(ref job.CompletedFiles),
            job.AllEntries.Count,
            "已继续反编译"));
        return true;
    }

    public async Task CancelActiveJobAsync()
    {
        var job = _activeJob;
        if (job is null) return;
        try { job.Cts.Cancel(); } catch { }
        try { job.PauseGate.Set(); } catch { }
        job.IsRunning = false;
        job.IsPaused = false;
        if (job.BackgroundTask is { } task)
        {
            try { await task.WaitAsync(TimeSpan.FromSeconds(5)); } catch { }
        }
    }

    public async Task<ScriptContentDto> GetScriptContentAsync(string key, CancellationToken ct)
    {
        var job = _activeJob ?? throw new InvalidOperationException("当前没有进行中的反编译会话。");
        if (!job.EntryByKey.TryGetValue(key, out var entry))
        {
            throw new KeyNotFoundException($"找不到脚本文件：{key}");
        }

        if (Volatile.Read(ref entry.State) != 2)
        {
            await entry.Completion.Task.WaitAsync(ct);
        }

        var csharp = File.Exists(entry.CsPath) ? await File.ReadAllTextAsync(entry.CsPath, ct) : "// 源码尚未生成";
        var arm64 = File.Exists(entry.AsmPath) ? await File.ReadAllTextAsync(entry.AsmPath, ct) : "; 该脚本不包含原生 ARM64 方法体";

        return new ScriptContentDto(
            Key: entry.Key,
            AssemblyName: entry.AssemblyName,
            RelativePath: entry.RelativePath,
            FileName: entry.FileName,
            FullName: entry.Type.FullName,
            CSharp: csharp,
            Arm64: arm64);
    }

    /// <summary>
    /// 将当前程序集反编译出的代码输出到指定目录（严格要求所有反编译任务完成后才能执行）。
    /// </summary>
    public async Task<SaveAssemblyCodeResponse> SaveAssemblyCodeAsync(
        string assemblyName,
        string outputDirectory,
        CancellationToken ct)
    {
        var job = _activeJob ?? throw new InvalidOperationException("请先勾选并反编译程序集。");
        if (!job.IsAllDone)
        {
            throw new InvalidOperationException("反编译任务尚未全部完成，请等待所有任务结束后再输出代码。");
        }

        if (string.IsNullOrWhiteSpace(outputDirectory))
        {
            throw new ArgumentException("请选择有效的输出目录。");
        }

        var hasAsm = job.SelectedAssemblies.Any(a => string.Equals(a, assemblyName, StringComparison.OrdinalIgnoreCase));
        if (!hasAsm)
        {
            throw new KeyNotFoundException($"当前会话不包含程序集：{assemblyName}");
        }

        var targetRoot = Path.GetFullPath(outputDirectory);
        Directory.CreateDirectory(targetRoot);

        var copied = await Task.Run(() =>
        {
            var count = 0;
            var asmOutDir = Path.Combine(job.WorkRoot, "out", SafeFileName(Path.GetFileNameWithoutExtension(assemblyName)));
            if (Directory.Exists(asmOutDir))
            {
                foreach (var srcFile in Directory.EnumerateFiles(asmOutDir, "*.cs", SearchOption.AllDirectories))
                {
                    ct.ThrowIfCancellationRequested();
                    var rel = Path.GetRelativePath(asmOutDir, srcFile);
                    var dest = Path.Combine(targetRoot, rel);
                    Directory.CreateDirectory(Path.GetDirectoryName(dest)!);
                    File.Copy(srcFile, dest, overwrite: true);
                    count++;
                }
            }

            return count;
        }, ct);

        return new SaveAssemblyCodeResponse(assemblyName, targetRoot, copied);
    }

    private static LoadedPackageSession InitializePackage(
        string sessionId,
        string packagePath,
        string sessionDir,
        PackageExtractionResult extraction)
    {
        var session = new NativeDecompilerSession(
            extraction.LibIl2CppPath!,
            extraction.MetadataPath!,
            scriptJsonPath: null,
            imageName: "Assembly-CSharp.dll",
            sourceProfilePath: "auto",
            allowEmptyImage: true);

        var model = session.MetadataMembers
            ?? throw new InvalidDataException("无法从 global-metadata.dat 解析完整元数据成员表。");
        var regTypes = session.Facts.MetadataRegistration?.Value.Types;
        if (regTypes is not { Count: > 0 })
        {
            session.Dispose();
            throw new InvalidDataException("未能在 libil2cpp.so 中定位 MetadataRegistration.types。");
        }

        var graph = new Il2CppTypeGraph(session.Image, regTypes.Value, model.Types.Length);
        var naming = new MetadataTypeNaming(model, graph);
        var attributes = session.CustomAttributes ?? CustomAttributeCatalog.Read(session.Metadata, model, graph);
        var friendMap = session.FriendAssemblyMap ?? attributes.GetInternalsVisibleTo();

        var assemblyRoots = new Dictionary<string, List<MetadataTypeMembers>>(StringComparer.OrdinalIgnoreCase);
        var assemblies = new List<AssemblySummaryDto>(model.Images.Length);

        foreach (var image in model.Images)
        {
            var roots = new List<MetadataTypeMembers>();
            var methods = 0;
            var end = Math.Min(model.Types.Length, image.TypeStart + image.TypeCount);
            for (var typeIdx = Math.Max(0, image.TypeStart); typeIdx < end; typeIdx++)
            {
                var type = model.Types[typeIdx];
                methods += Math.Max(0, type.Methods.Count);
                if (!model.DeclaringTypes.ContainsKey(type.Index)
                    && !string.Equals(type.Name, "<Module>", StringComparison.Ordinal))
                {
                    roots.Add(type);
                }
            }

            if (roots.Count == 0)
            {
                continue;
            }

            assemblyRoots[image.Name] = roots;
            assemblies.Add(new AssemblySummaryDto(
                image.Index,
                image.Name,
                roots.Count,
                methods,
                IsRecommendedAssembly(image.Name)));
        }

        assemblies = assemblies
            .OrderByDescending(a => string.Equals(a.Name, "Assembly-CSharp.dll", StringComparison.OrdinalIgnoreCase))
            .ThenByDescending(a => a.IsRecommended)
            .ThenBy(a => a.Name, StringComparer.OrdinalIgnoreCase)
            .ToList();

        var profileSummary = !string.IsNullOrEmpty(extraction.UnityVersion)
            ? $"Unity {extraction.UnityVersion} · Metadata v{model.Version}"
            : $"Metadata v{model.Version}";

        return new LoadedPackageSession
        {
            SessionId = sessionId,
            PackagePath = packagePath,
            CacheDirectory = sessionDir,
            Package = extraction,
            BaseSession = session,
            Model = model,
            Graph = graph,
            Naming = naming,
            Attributes = attributes,
            FriendMap = friendMap,
            AssemblyRoots = assemblyRoots,
            Assemblies = assemblies,
            ProfileSummary = profileSummary
        };
    }

    private static ActiveDecompileJob CreateJob(LoadedPackageSession loaded, List<string> selectedAssemblies)
    {
        var jobId = Guid.NewGuid().ToString("N")[..12];
        var workRoot = Path.Combine(loaded.CacheDirectory, $"job_{jobId}");
        Directory.CreateDirectory(workRoot);

        var allEntries = new List<ScriptEntry>();
        var entryByKey = new Dictionary<string, ScriptEntry>(StringComparer.Ordinal);

        foreach (var asmName in selectedAssemblies)
        {
            var roots = loaded.AssemblyRoots[asmName];
            var asmStem = SafeFileName(Path.GetFileNameWithoutExtension(asmName));
            var outDir = Path.Combine(workRoot, "out", asmStem);
            var asmDir = Path.Combine(workRoot, "asm", asmStem);
            Directory.CreateDirectory(outDir);
            Directory.CreateDirectory(asmDir);

            // 按相对路径规划真实命名空间目录与 .cs 文件名（避免临时目录前缀长度误触发短哈希折叠）
            var taken = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
            foreach (var type in roots)
            {
                var relPath = PlanRelativeScriptPath(type, taken);
                var fullCsPath = Path.Combine(outDir, relPath.Replace('/', Path.DirectorySeparatorChar));
                var folder = Path.GetDirectoryName(relPath)?.Replace('\\', '/') ?? "";
                var fileName = Path.GetFileName(relPath);
                var key = $"{asmName}::{relPath}";
                var entry = new ScriptEntry
                {
                    Key = key,
                    AssemblyName = asmName,
                    RelativePath = relPath,
                    FileName = fileName,
                    FolderPath = folder,
                    Type = type,
                    CsPath = fullCsPath,
                    AsmPath = Path.Combine(asmDir, relPath.Replace('/', Path.DirectorySeparatorChar) + ".asm")
                };
                allEntries.Add(entry);
                entryByKey[key] = entry;
            }
        }

        return new ActiveDecompileJob
        {
            JobId = jobId,
            PackageSession = loaded,
            WorkRoot = workRoot,
            SelectedAssemblies = selectedAssemblies,
            AllEntries = allEntries,
            EntryByKey = entryByKey,
            AssemblyContexts = new ConcurrentDictionary<string, AssemblyRunContext>(StringComparer.OrdinalIgnoreCase),
            Emitter = new CSharpTypeShellEmitter(loaded.Model, loaded.Naming, loaded.Attributes, blockScopedNamespaces: true),
            Cts = new CancellationTokenSource()
        };
    }

    private static AssemblyRunContext GetOrCreateAssemblyContext(ActiveDecompileJob job, string assemblyName)
    {
        return job.AssemblyContexts.GetOrAdd(assemblyName, name =>
        {
            var loaded = job.PackageSession;
            var asmStem = SafeFileName(Path.GetFileNameWithoutExtension(name));
            var outDir = Path.Combine(job.WorkRoot, "out", asmStem);
            var session = new NativeDecompilerSession(
                loaded.Package.LibIl2CppPath!,
                loaded.Package.MetadataPath!,
                scriptJsonPath: null,
                imageName: name,
                sourceProfilePath: "auto",
                allowEmptyImage: true);
            session.WarmupSharedIndexes();
            var addresses = session.MethodBodyAddresses(loaded.Model, loaded.Naming);
            var entries = job.AllEntries
                .Where(e => string.Equals(e.AssemblyName, name, StringComparison.OrdinalIgnoreCase))
                .ToList();

            return new AssemblyRunContext
            {
                AssemblyName = name,
                OutDir = outDir,
                Session = session,
                Addresses = addresses,
                Entries = entries
            };
        });
    }

    private static async Task RunJobBackgroundAsync(ActiveDecompileJob job)
    {
        var ct = job.Cts.Token;
        var workerCount = Math.Clamp(Environment.ProcessorCount / 2, 2, 6);

        try
        {
            foreach (var asmName in job.SelectedAssemblies)
            {
                ct.ThrowIfCancellationRequested();
                var ctx = GetOrCreateAssemblyContext(job, asmName);
                var entries = ctx.Entries;
                var cursor = -1;

                var workers = new NativeDecompilerSession[workerCount];
                for (var w = 0; w < workerCount; w++)
                {
                    workers[w] = ctx.Session.CreateParallelWorker();
                }

                try
                {
                    var tasks = Enumerable.Range(0, workerCount).Select(workerIdx => Task.Run(() =>
                    {
                        var worker = workers[workerIdx];
                        while (true)
                        {
                            job.PauseGate.Wait(ct);
                            ct.ThrowIfCancellationRequested();
                            var i = Interlocked.Increment(ref cursor);
                            if (i >= entries.Count) break;

                            var entry = entries[i];
                            if (Interlocked.CompareExchange(ref entry.State, 1, 0) != 0)
                            {
                                continue;
                            }

                            DecompileSingleEntry(job, ctx, worker, entry, ct);
                        }
                    }, ct)).ToArray();

                    await Task.WhenAll(tasks);
                }
                finally
                {
                    foreach (var w in workers)
                    {
                        try { w.Dispose(); } catch { }
                    }
                }

                job.PauseGate.Wait(ct);
                ct.ThrowIfCancellationRequested();
                job.Broadcast(new DecompileStreamEvent(
                    "assembly_polishing",
                    job.JobId,
                    asmName,
                    null, null, null, null, null, null,
                    Volatile.Read(ref job.CompletedFiles),
                    job.AllEntries.Count,
                    $"正在完成 {asmName} 语义整理…"));

                PolishAssemblyInPlace(job, ctx);

                job.Broadcast(new DecompileStreamEvent(
                    "assembly_done",
                    job.JobId,
                    asmName,
                    null, null, null, null, null, null,
                    Volatile.Read(ref job.CompletedFiles),
                    job.AllEntries.Count,
                    $"{asmName} 反编译完成"));
            }

            job.IsAllDone = true;
            job.IsRunning = false;
            job.Broadcast(new DecompileStreamEvent(
                "all_done",
                job.JobId,
                null, null, null, null, null, null, null,
                Volatile.Read(ref job.CompletedFiles),
                job.AllEntries.Count,
                "全部反编译任务已完成"));
        }
        catch (OperationCanceledException)
        {
            job.IsRunning = false;
            job.Broadcast(new DecompileStreamEvent(
                "cancelled",
                job.JobId,
                null, null, null, null, null, null, null,
                Volatile.Read(ref job.CompletedFiles),
                job.AllEntries.Count,
                "已停止反编译"));
        }
        catch (Exception ex)
        {
            job.IsRunning = false;
            job.Broadcast(new DecompileStreamEvent(
                "error",
                job.JobId,
                null, null, null, null, null, null, null,
                Volatile.Read(ref job.CompletedFiles),
                job.AllEntries.Count,
                ex.Message));
        }
        finally
        {
            job.IsRunning = false;
            job.CompleteStream();
        }
    }

    private static void DecompileSingleEntry(
        ActiveDecompileJob job,
        AssemblyRunContext ctx,
        NativeDecompilerSession worker,
        ScriptEntry entry,
        CancellationToken ct)
    {
        var loaded = job.PackageSession;
        var model = loaded.Model;
        var naming = loaded.Naming;
        var bodies = new Dictionary<int, CSharpMethodBody>();
        var reasons = new Dictionary<int, string>();
        var asmBuilder = new StringBuilder();
        var skipped = CollectSkippedMembers(model, naming, entry.Type);
        var methodBudget = TimeSpan.FromSeconds(20);

        using var emitHooks = worker.EnterEmitHooksScope();
        using var decoder = new CapstoneArm64Decoder();

        try
        {
            foreach (var method in ReachableMethods(model, entry.Type))
            {
                ct.ThrowIfCancellationRequested();
                if (!ctx.Addresses.TryGetValue(method.Index, out var addr) || addr == 0 || skipped.Contains(method.Index))
                {
                    continue;
                }

                var ownerName = naming.DefinitionName(method.DeclaringTypeIndex, withNamespace: false, withGenerics: true);
                var csharpSig = FormatCSharpMethodSignature(model, naming, method);

                try
                {
                    using var linked = CancellationTokenSource.CreateLinkedTokenSource(ct);
                    linked.CancelAfter(methodBudget);
                    var record = worker.RecordForBody(addr, method)
                        ?? throw new InvalidDataException($"无法绑定方法定义 {method.Index} (0x{method.Token:X8})");
                    var result = worker.AnalyzeRecord(record, linked.Token);

                    if (result.Unit.Structured is { } structured)
                    {
                        bodies[method.Index] = CSharpEmitter.EmitBody(
                            structured,
                            worker.EnumMembers,
                            worker.ParameterDefaults);
                    }
                    else
                    {
                        reasons[method.Index] = "控制流未能结构化";
                    }

                    // 直接按核心 MachineMethod 提升的真实基本块与指令地址，调用核心 CapstoneArm64Decoder 解码
                    asmBuilder.AppendLine(CultureInfo.InvariantCulture, $"; ============================================================");
                    asmBuilder.AppendLine(CultureInfo.InvariantCulture, $"; {ownerName}.{csharpSig}  @ 0x{addr:X}");
                    asmBuilder.AppendLine(CultureInfo.InvariantCulture, $"; ============================================================");
                    AppendBlockExactArm64(asmBuilder, ctx.Session, decoder, result.Unit.Machine, addr);
                    asmBuilder.AppendLine();
                }
                catch (OperationCanceledException) when (!ct.IsCancellationRequested)
                {
                    reasons[method.Index] = $"超过单方法预算 {methodBudget.TotalSeconds:0} 秒";
                }
                catch (Exception ex) when (ex is not OperationCanceledException)
                {
                    reasons[method.Index] = ex.Message;
                }
            }

            string source;
            try
            {
                source = job.Emitter.Emit(
                    entry.Type.Index,
                    new CSharpTypeShellEmitter.Bodies(bodies, ctx.Addresses, reasons));
            }
            catch (Exception ex)
            {
                source = $"// 类型 {entry.Type.FullName} 发射失败：{ex.Message}\n";
            }

            Directory.CreateDirectory(Path.GetDirectoryName(entry.CsPath)!);
            Directory.CreateDirectory(Path.GetDirectoryName(entry.AsmPath)!);

            File.WriteAllText(entry.CsPath, source);
            File.WriteAllText(
                entry.AsmPath,
                asmBuilder.Length > 0
                    ? asmBuilder.ToString()
                    : $"; {entry.Type.FullName} 不包含原生 ARM64 方法体\n");

            Volatile.Write(ref entry.State, 2);
            entry.Completion.TrySetResult();
            var done = Interlocked.Increment(ref job.CompletedFiles);

            job.Broadcast(new DecompileStreamEvent(
                "file_ready",
                job.JobId,
                entry.AssemblyName,
                entry.Key,
                entry.RelativePath,
                entry.FileName,
                entry.FolderPath,
                entry.Type.Index,
                entry.Type.FullName,
                done,
                job.AllEntries.Count,
                null));
        }
        catch (OperationCanceledException)
        {
            Volatile.Write(ref entry.State, 0);
            entry.Completion.TrySetCanceled(ct);
            throw;
        }
        catch (Exception ex)
        {
            Volatile.Write(ref entry.State, 2);
            entry.Completion.TrySetException(ex);
        }
    }

    /// <summary>
    /// 按核心 MachineMethod 实际提升的每个基本块指令地址段，直接通过核心 ElfImage + CapstoneArm64Decoder 反汇编，
    /// 保证与反编译器核心提升的 ARM64 指令 100% 一致，绝不误把块间跳转表或填充字节解成假指令。
    /// </summary>
    private static void AppendBlockExactArm64(
        StringBuilder sb,
        NativeDecompilerSession session,
        CapstoneArm64Decoder decoder,
        MachineMethod? machine,
        ulong entryAddress)
    {
        try
        {
            if (machine is null || machine.Blocks.Count == 0)
            {
                var fallbackBytes = session.Image.ReadBytes(entryAddress, 64);
                var fallbackDecoded = decoder.Decode(fallbackBytes.Span, entryAddress, 16);
                foreach (var inst in fallbackDecoded.Instructions)
                {
                    sb.AppendLine(CultureInfo.InvariantCulture, $"  0x{inst.Address:X8}   {inst.Mnemonic,-10} {inst.OperandText}");
                }

                return;
            }

            var blockByStart = machine.Blocks.Values
                .GroupBy(b => b.StartAddress)
                .ToDictionary(g => g.Key, g => g.First().Id.Id);

            foreach (var block in machine.Blocks.Values.OrderBy(b => b.StartAddress))
            {
                var addrs = block.Operations
                    .Select(op => op.Address)
                    .Where(a => a != 0)
                    .Distinct()
                    .Order()
                    .ToList();
                if (addrs.Count == 0)
                {
                    continue;
                }

                sb.AppendLine(CultureInfo.InvariantCulture, $"loc_B{block.Id.Id}:");

                // 将该块内的指令地址合并为连续区间批量送交核心 CapstoneArm64Decoder
                var runIndex = 0;
                while (runIndex < addrs.Count)
                {
                    var runStart = addrs[runIndex];
                    var runCount = 1;
                    while (runIndex + runCount < addrs.Count
                        && addrs[runIndex + runCount] == runStart + (ulong)(runCount * 4))
                    {
                        runCount++;
                    }

                    var raw = session.Image.ReadBytes(runStart, runCount * 4);
                    var decoded = decoder.Decode(raw.Span, runStart, runCount);
                    foreach (var inst in decoded.Instructions)
                    {
                        sb.Append(CultureInfo.InvariantCulture, $"  0x{inst.Address:X8}   {inst.Mnemonic,-10} {inst.OperandText}");
                        if (inst.BranchTarget is { } target)
                        {
                            if (session.RecordAt(target) is { } rec)
                            {
                                sb.Append(CultureInfo.InvariantCulture, $"   ; -> {rec.Name}");
                            }
                            else if (blockByStart.TryGetValue(target, out var tbid))
                            {
                                sb.Append(CultureInfo.InvariantCulture, $"   ; -> loc_B{tbid}");
                            }
                        }

                        sb.AppendLine();
                    }

                    runIndex += runCount;
                }
            }
        }
        catch (Exception ex)
        {
            sb.AppendLine(CultureInfo.InvariantCulture, $"; 反汇编不可用：{ex.Message}");
        }
    }

    private static void PolishAssemblyInPlace(ActiveDecompileJob job, AssemblyRunContext ctx)
    {
        try
        {
            var loaded = job.PackageSession;
            var written = ctx.Entries.Select(e => e.Type).ToHashSet();
            var asmStem = Path.GetFileNameWithoutExtension(ctx.AssemblyName);
            ExportProjectWriter.WriteIntrinsicsIfNeeded(ctx.OutDir);

            var stubSession = ExportStubReferences.BuildStubSession(
                loaded.Model,
                job.Emitter,
                written.Contains,
                out var companions,
                loaded.FriendMap,
                asmStem,
                null);

            var parseOptions = new Microsoft.CodeAnalysis.CSharp.CSharpParseOptions(
                Microsoft.CodeAnalysis.CSharp.LanguageVersion.Latest);
            var parsedTrees = Directory.EnumerateFiles(ctx.OutDir, "*.cs", SearchOption.AllDirectories)
                .AsParallel()
                .Select(file => Microsoft.CodeAnalysis.CSharp.CSharpSyntaxTree.ParseText(File.ReadAllText(file), parseOptions, file))
                .ToList();

            if (parsedTrees.Count == 0)
            {
                return;
            }

            var workTrees = new List<Microsoft.CodeAnalysis.SyntaxTree>(parsedTrees.Count + companions.Count);
            workTrees.AddRange(parsedTrees);
            workTrees.AddRange(companions);

            var refs = stubSession.References;
            var modified = new HashSet<string>(StringComparer.Ordinal);
            try { stubSession.ApplySelectiveVisibilityWidening(workTrees, null); } catch { }
            try { ExportAccessWidening.Apply(workTrees, refs, tree => { if (!ExportStubReferences.IsCompanion(tree)) { modified.Add(tree.FilePath); } }); } catch { }
            try { ExportCompileFixes.Apply(workTrees, refs, tree => { if (!ExportStubReferences.IsCompanion(tree)) { modified.Add(tree.FilePath); } }, ExportCompileFixMode.SafeOnly); } catch { }
            try { SemanticNameSimplifier.Simplify(workTrees, refs, tree => { if (!ExportStubReferences.IsCompanion(tree)) { modified.Add(tree.FilePath); } }); } catch { }

            foreach (var tree in workTrees)
            {
                if (!ExportStubReferences.IsCompanion(tree) && modified.Contains(tree.FilePath))
                {
                    File.WriteAllText(tree.FilePath, tree.GetRoot().ToFullString());
                }
            }
        }
        catch
        {
            // 后处理异常不影响已经生成的有效 C# 源码
        }
    }

    private static string FormatCSharpMethodSignature(
        MetadataMemberModel model,
        MetadataTypeNaming naming,
        MetadataMethodMember method)
    {
        var sb = new StringBuilder();
        sb.Append(naming.Render(method.ReturnTypeIndex)).Append(' ').Append(method.Name).Append('(');
        for (var i = 0; i < method.ParameterCount; i++)
        {
            var pi = method.ParameterStart + i;
            if (pi < 0 || pi >= model.Parameters.Length) break;
            if (i > 0) sb.Append(", ");
            var p = model.Parameters[pi];
            sb.Append(naming.Render(p.TypeIndex));
            if (!string.IsNullOrEmpty(p.Name))
            {
                sb.Append(' ').Append(p.Name);
            }
        }

        sb.Append(')');
        return sb.ToString();
    }

    /// <summary>
    /// 按相对路径规划真实的命名空间目录结构与 .cs 文件名，
    /// 仅当相对路径本身超长（> 180 字符）时才折叠，避免临时缓存前缀导致正常命名空间被误哈希。
    /// </summary>
    private static string PlanRelativeScriptPath(MetadataTypeMembers type, HashSet<string> taken)
    {
        var dirParts = string.IsNullOrEmpty(type.Namespace)
            ? Array.Empty<string>()
            : type.Namespace.Split('.', StringSplitOptions.RemoveEmptyEntries).Select(SafeFileName).ToArray();
        var name = SafeFileName(MetadataTypeNaming.Simple(type.Name));
        if (name.Length > 100)
        {
            var nameHash = Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(type.Name)))[..10];
            name = $"{name[..88]}_{nameHash}";
        }

        var relDir = dirParts.Length == 0 ? "" : string.Join('/', dirParts);
        var candidate = relDir.Length == 0 ? $"{name}.cs" : $"{relDir}/{name}.cs";

        if (candidate.Length > 180 && dirParts.Length > 1)
        {
            var nsHash = Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(type.Namespace)))[..8];
            var firstSeg = dirParts[0].Length > 32 ? dirParts[0][..32] : dirParts[0];
            relDir = $"{firstSeg}_{nsHash}";
            candidate = $"{relDir}/{name}.cs";
        }

        if (taken.Add(candidate))
        {
            return candidate;
        }

        for (var suffix = 2; ; suffix++)
        {
            var numbered = relDir.Length == 0 ? $"{name}_{suffix}.cs" : $"{relDir}/{name}_{suffix}.cs";
            if (taken.Add(numbered))
            {
                return numbered;
            }
        }
    }

    private static string SafeFileName(string raw)
    {
        if (string.IsNullOrWhiteSpace(raw)) return "Unnamed";
        var invalid = Path.GetInvalidFileNameChars();
        var sb = new StringBuilder(raw.Length);
        foreach (var ch in raw)
        {
            sb.Append(Array.IndexOf(invalid, ch) >= 0 || ch is '<' or '>' or ':' or '"' or '/' or '\\' or '|' or '?' or '*' ? '_' : ch);
        }

        var cleaned = sb.ToString().Trim(' ', '.');
        return cleaned.Length == 0 ? "Unnamed" : cleaned;
    }

    private static IEnumerable<MetadataMethodMember> ReachableMethods(MetadataMemberModel model, MetadataTypeMembers root)
    {
        var stack = new Stack<MetadataTypeMembers>();
        var visited = new HashSet<int>();
        stack.Push(root);
        while (stack.TryPop(out var current))
        {
            if (!visited.Add(current.Index)) continue;
            for (var mi = current.Methods.Start; mi < current.Methods.End && mi < model.Methods.Length; mi++)
            {
                if (mi >= 0) yield return model.Methods[mi];
            }

            for (var ni = current.NestedTypes.Start; ni < current.NestedTypes.End && ni < model.NestedTypeIndices.Length; ni++)
            {
                if (ni >= 0 && model.TypeAt(model.NestedTypeIndices[ni]) is { } child)
                {
                    stack.Push(child);
                }
            }
        }
    }

    private static HashSet<int> CollectSkippedMembers(
        MetadataMemberModel model,
        MetadataTypeNaming naming,
        MetadataTypeMembers root)
    {
        var skipped = new HashSet<int>();
        var stack = new Stack<MetadataTypeMembers>();
        var visited = new HashSet<int>();
        stack.Push(root);
        while (stack.TryPop(out var current))
        {
            if (!visited.Add(current.Index)) continue;

            var isInterface = (current.Flags & TypeInterface) != 0;
            var fieldNames = new HashSet<string>(StringComparer.Ordinal);
            for (var f = current.Fields.Start; f < current.Fields.End && f < model.Fields.Length; f++)
            {
                if (f >= 0) fieldNames.Add(model.Fields[f].Name);
            }

            for (var slot = current.Events.Start; slot < current.Events.End && slot < model.Events.Length; slot++)
            {
                if (slot < 0) continue;
                var ev = model.Events[slot];
                var isFieldLike = isInterface || fieldNames.Contains(ev.Name);
                if (!isFieldLike && ev.Add >= 0 && current.Methods.Start + ev.Add < model.Methods.Length)
                {
                    var addMethod = model.Methods[current.Methods.Start + ev.Add];
                    isFieldLike = (addMethod.Flags & MethodAbstract) != 0;
                }

                if (isFieldLike)
                {
                    if (ev.Add >= 0) skipped.Add(current.Methods.Start + ev.Add);
                    if (ev.Remove >= 0) skipped.Add(current.Methods.Start + ev.Remove);
                }
            }

            var parentName = current.ParentTypeIndex >= 0 ? naming.Render(current.ParentTypeIndex) : "";
            if (parentName is "System.MulticastDelegate" or "System.Delegate" or "MulticastDelegate" or "Delegate")
            {
                for (var mi = current.Methods.Start; mi < current.Methods.End && mi < model.Methods.Length; mi++)
                {
                    if (mi >= 0) skipped.Add(mi);
                }
            }

            for (var ni = current.NestedTypes.Start; ni < current.NestedTypes.End && ni < model.NestedTypeIndices.Length; ni++)
            {
                if (ni >= 0 && model.TypeAt(model.NestedTypeIndices[ni]) is { } child)
                {
                    stack.Push(child);
                }
            }
        }

        return skipped;
    }

    private static bool IsRecommendedAssembly(string name)
    {
        if (string.Equals(name, "Assembly-CSharp.dll", StringComparison.OrdinalIgnoreCase)
            || string.Equals(name, "Assembly-CSharp-firstpass.dll", StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }

        return !name.StartsWith("System.", StringComparison.OrdinalIgnoreCase)
            && !name.StartsWith("UnityEngine.", StringComparison.OrdinalIgnoreCase)
            && !name.StartsWith("Unity.", StringComparison.OrdinalIgnoreCase)
            && !name.Equals("mscorlib.dll", StringComparison.OrdinalIgnoreCase)
            && !name.Equals("netstandard.dll", StringComparison.OrdinalIgnoreCase)
            && !name.StartsWith("Mono.", StringComparison.OrdinalIgnoreCase);
    }

    private static async Task DisposeJobSafeAsync(ActiveDecompileJob? job)
    {
        if (job is null) return;
        try { job.Cts.Cancel(); } catch { }
        if (job.BackgroundTask is { } task)
        {
            try { await task.WaitAsync(TimeSpan.FromSeconds(5)); } catch { }
        }

        job.Dispose();
    }

    private static void TryDeleteDirectory(string path)
    {
        try
        {
            if (Directory.Exists(path))
            {
                Directory.Delete(path, recursive: true);
            }
        }
        catch { }
    }

    public void Dispose()
    {
        _activeJob?.Dispose();
        _loaded?.Dispose();
        _lifecycleGate.Dispose();
    }
}
