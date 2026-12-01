using System.Net;
using System.Net.Sockets;
using System.Text.Json;
using Khymics.Host.Models;
using Khymics.Host.Services;

var builder = WebApplication.CreateBuilder(args);

var port = ResolvePort(args);
builder.WebHost.ConfigureKestrel(options =>
{
    options.Limits.MaxRequestBodySize = 4L * 1024 * 1024 * 1024;
    options.Listen(IPAddress.Loopback, port);
});

builder.Services.AddCors(options =>
{
    options.AddDefaultPolicy(policy =>
        policy.AllowAnyOrigin().AllowAnyHeader().AllowAnyMethod());
});

builder.Services.ConfigureHttpJsonOptions(options =>
{
    options.SerializerOptions.PropertyNamingPolicy = JsonNamingPolicy.CamelCase;
});

builder.Services.AddSingleton<KhymicsDecompileService>();

var app = builder.Build();
app.UseCors();

var staticDist = FindUiDistDirectory(args);
if (staticDist is not null)
{
    var fileProvider = new Microsoft.Extensions.FileProviders.PhysicalFileProvider(staticDist);
    app.UseDefaultFiles(new DefaultFilesOptions { FileProvider = fileProvider });
    app.UseStaticFiles(new StaticFileOptions { FileProvider = fileProvider });
}

var jsonOptions = new JsonSerializerOptions { PropertyNamingPolicy = JsonNamingPolicy.CamelCase };
var prefsLock = new object();

app.MapGet("/api/health", () => Results.Ok(new { name = "Khymics", status = "ready" }));

app.MapGet("/api/preferences", () =>
{
    lock (prefsLock)
    {
        return Results.Ok(LoadUserPreferences());
    }
});

app.MapPost("/api/preferences", (UpdatePreferencesRequest request) =>
{
    var normalized = NormalizeLocale(request.Locale);
    lock (prefsLock)
    {
        var saved = SaveUserPreferences(normalized);
        return Results.Ok(saved);
    }
});

app.MapGet("/api/workspace/status", (KhymicsDecompileService svc) =>
    Results.Ok(svc.GetStatus()));

app.MapPost("/api/workspace/open-package", async (
    OpenPackageRequest request,
    KhymicsDecompileService svc,
    CancellationToken ct) =>
{
    if (string.IsNullOrWhiteSpace(request.FilePath))
    {
        return Results.BadRequest(new { errorCode = "EMPTY_PATH", errorMessage = "请先选择 Android ARM64 的 APK 或 XAPK 文件。" });
    }

    var (extraction, status, initError) = await svc.OpenPackageAsync(request.FilePath, ct);
    if (!extraction.Success || status is null)
    {
        return Results.UnprocessableEntity(new
        {
            errorCode = extraction.ErrorCode ?? "LOAD_FAILED",
            errorMessage = initError ?? extraction.ErrorMessage ?? "加载失败",
            extraction
        });
    }

    return Results.Ok(new { extraction, status });
});

app.MapPost("/api/workspace/upload-package", async (
    HttpRequest httpRequest,
    KhymicsDecompileService svc,
    CancellationToken ct) =>
{
    if (!httpRequest.HasFormContentType)
    {
        return Results.BadRequest(new { errorCode = "INVALID_FORM", errorMessage = "请上传 APK 或 XAPK 文件。" });
    }

    var form = await httpRequest.ReadFormAsync(ct);
    var file = form.Files.Count > 0 ? form.Files[0] : null;
    if (file is null || file.Length == 0)
    {
        return Results.BadRequest(new { errorCode = "EMPTY_FILE", errorMessage = "上传文件为空。" });
    }

    var ext = Path.GetExtension(file.FileName);
    var uploadDir = Path.Combine(Path.GetTempPath(), "Khymics", "uploads");
    Directory.CreateDirectory(uploadDir);
    var tempPath = Path.Combine(uploadDir, $"{Guid.NewGuid():N}{ext}");

    try
    {
        await using (var fs = File.Create(tempPath))
        {
            await file.CopyToAsync(fs, ct);
        }

        var (extraction, status, initError) = await svc.OpenPackageAsync(tempPath, ct);
        if (!extraction.Success || status is null)
        {
            return Results.UnprocessableEntity(new
            {
                errorCode = extraction.ErrorCode ?? "LOAD_FAILED",
                errorMessage = initError ?? extraction.ErrorMessage ?? "加载失败",
                extraction
            });
        }

        return Results.Ok(new { extraction, status });
    }
    finally
    {
        try { if (File.Exists(tempPath)) { File.Delete(tempPath); } } catch { }
    }
});

// 勾选程序集后立刻开始流式反编译
app.MapPost("/api/decompile/start", async (
    StartDecompileRequest request,
    KhymicsDecompileService svc,
    CancellationToken ct) =>
{
    try
    {
        var resp = await svc.StartDecompileAsync(request.Assemblies, ct);
        return Results.Ok(resp);
    }
    catch (Exception ex)
    {
        return Results.BadRequest(new { errorMessage = ex.Message });
    }
});

app.MapPost("/api/decompile/pause", (KhymicsDecompileService svc) =>
    Results.Ok(new { paused = svc.PauseActiveJob() }));

app.MapPost("/api/decompile/resume", (KhymicsDecompileService svc) =>
    Results.Ok(new { resumed = svc.ResumeActiveJob() }));

app.MapPost("/api/decompile/cancel", async (KhymicsDecompileService svc) =>
{
    await svc.CancelActiveJobAsync();
    return Results.Ok(new { cancelled = true });
});

app.MapGet("/api/decompile/files", (KhymicsDecompileService svc) =>
    Results.Ok(svc.GetReadyFiles()));

app.MapGet("/api/decompile/file", async (
    string key,
    KhymicsDecompileService svc,
    CancellationToken ct) =>
{
    try
    {
        var content = await svc.GetScriptContentAsync(key, ct);
        return Results.Ok(content);
    }
    catch (Exception ex) when (ex is not OperationCanceledException)
    {
        return Results.NotFound(new { errorMessage = ex.Message });
    }
});

app.MapGet("/api/decompile/{jobId}/events", async (
    string jobId,
    KhymicsDecompileService svc,
    HttpResponse response,
    CancellationToken ct) =>
{
    var (reader, cleanup) = svc.SubscribeJob(jobId);
    if (reader is null)
    {
        response.StatusCode = 404;
        return;
    }

    response.Headers.ContentType = "text/event-stream; charset=utf-8";
    response.Headers.CacheControl = "no-cache";
    response.Headers.Connection = "keep-alive";

    try
    {
        await foreach (var ev in reader.ReadAllAsync(ct))
        {
            var payload = JsonSerializer.Serialize(ev, jsonOptions);
            await response.WriteAsync($"data: {payload}\n\n", ct);
            await response.Body.FlushAsync(ct);
        }
    }
    finally
    {
        cleanup?.Invoke();
    }
});

// 一键输出当前程序集代码到指定目录
app.MapPost("/api/decompile/save-assembly", async (
    SaveAssemblyCodeRequest request,
    KhymicsDecompileService svc,
    CancellationToken ct) =>
{
    try
    {
        var res = await svc.SaveAssemblyCodeAsync(request.AssemblyName, request.OutputDirectory, ct);
        return Results.Ok(res);
    }
    catch (Exception ex)
    {
        return Results.BadRequest(new { errorMessage = ex.Message });
    }
});

app.Lifetime.ApplicationStarted.Register(() =>
{
    Console.WriteLine($"KHYMICS_READY:http://127.0.0.1:{port}");
    Console.Out.Flush();
});

await app.RunAsync();

static int ResolvePort(string[] cliArgs)
{
    for (var i = 0; i < cliArgs.Length - 1; i++)
    {
        if (cliArgs[i] is "--port" or "-p" && int.TryParse(cliArgs[i + 1], out var p) && p is > 0 and < 65536)
        {
            return p;
        }
    }

    if (int.TryParse(Environment.GetEnvironmentVariable("KHYMICS_PORT"), out var envPort) && envPort is > 0 and < 65536)
    {
        return envPort;
    }

    using var listener = new TcpListener(IPAddress.Loopback, 0);
    listener.Start();
    return ((IPEndPoint)listener.LocalEndpoint).Port;
}

static string? FindUiDistDirectory(string[] cliArgs)
{
    for (var i = 0; i < cliArgs.Length - 1; i++)
    {
        if (cliArgs[i] == "--ui-dist" && Directory.Exists(cliArgs[i + 1]))
        {
            return Path.GetFullPath(cliArgs[i + 1]);
        }
    }

    var current = new DirectoryInfo(AppContext.BaseDirectory);
    for (var depth = 0; depth < 8 && current is not null; depth++, current = current.Parent)
    {
        var candidates = new[]
        {
            Path.Combine(current.FullName, "khymics-ui", "dist"),
            Path.Combine(current.FullName, "src", "khymics-ui", "dist"),
            Path.Combine(current.FullName, "dotnet", "src", "khymics-ui", "dist"),
        };
        foreach (var candidate in candidates)
        {
            if (Directory.Exists(candidate))
            {
                return candidate;
            }
        }
    }

    return null;
}

static string GetPreferencesFilePath()
{
    var appData = Environment.GetFolderPath(Environment.SpecialFolder.ApplicationData);
    if (string.IsNullOrWhiteSpace(appData))
    {
        appData = Path.GetTempPath();
    }
    return Path.Combine(appData, "Khymics", "preferences.json");
}

static string NormalizeLocale(string? value)
{
    return string.Equals(value?.Trim(), "en", StringComparison.OrdinalIgnoreCase) ? "en" : "zh";
}

static UserPreferencesDto LoadUserPreferences()
{
    try
    {
        var path = GetPreferencesFilePath();
        if (File.Exists(path))
        {
            using var doc = JsonDocument.Parse(File.ReadAllText(path));
            if (doc.RootElement.ValueKind == JsonValueKind.Object &&
                doc.RootElement.TryGetProperty("locale", out var locProp) &&
                locProp.ValueKind == JsonValueKind.String)
            {
                return new UserPreferencesDto(NormalizeLocale(locProp.GetString()));
            }
        }
    }
    catch
    {
        // ignore corrupted/unreadable preferences file and fall back to default
    }

    return new UserPreferencesDto("zh");
}

static UserPreferencesDto SaveUserPreferences(string locale)
{
    var normalized = NormalizeLocale(locale);
    try
    {
        var path = GetPreferencesFilePath();
        var dir = Path.GetDirectoryName(path);
        if (!string.IsNullOrEmpty(dir))
        {
            Directory.CreateDirectory(dir);
        }

        System.Text.Json.Nodes.JsonObject root;
        if (File.Exists(path))
        {
            try
            {
                root = System.Text.Json.Nodes.JsonNode.Parse(File.ReadAllText(path)) as System.Text.Json.Nodes.JsonObject
                    ?? new System.Text.Json.Nodes.JsonObject();
            }
            catch
            {
                root = new System.Text.Json.Nodes.JsonObject();
            }
        }
        else
        {
            root = new System.Text.Json.Nodes.JsonObject();
        }

        root["locale"] = normalized;
        var tmp = $"{path}.{Guid.NewGuid():N}.tmp";
        File.WriteAllText(tmp, root.ToJsonString(new JsonSerializerOptions { WriteIndented = true }));
        File.Move(tmp, path, overwrite: true);
    }
    catch
    {
        // ignore write failure so UI never breaks
    }

    return new UserPreferencesDto(normalized);
}
