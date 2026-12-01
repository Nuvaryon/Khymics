namespace Khymics.Host.Models;

public sealed record OpenPackageRequest(string FilePath);

public sealed record PackageExtractionResult(
    bool Success,
    string? ErrorCode,
    string? ErrorMessage,
    string PackageFileName,
    string PackageFormat,
    string? AppName,
    string? PackageId,
    string? AppVersion,
    string? UnityVersion,
    IReadOnlyList<string> DetectedAbis,
    string? SelectedAbi,
    IReadOnlyList<string> IgnoredAbis,
    string? LibIl2CppPath,
    long LibIl2CppSize,
    string? MetadataPath,
    long MetadataSize,
    int? MetadataVersion,
    string? ElfMachine,
    long ElapsedMs,
    string? WarningMessage = null);

public sealed record AssemblySummaryDto(
    int Index,
    string Name,
    int ScriptCount,
    int MethodCount,
    bool IsRecommended);

public sealed record WorkspaceStatusDto(
    bool Loaded,
    string? SessionId,
    string? PackagePath,
    PackageExtractionResult? Package,
    int MetadataVersion,
    int AssemblyCount,
    int TypeCount,
    int MethodCount,
    string? ProfileSummary,
    IReadOnlyList<AssemblySummaryDto> Assemblies,
    string? ActiveJobId,
    IReadOnlyList<string> SelectedAssemblies,
    bool IsDecompiling,
    bool IsPaused,
    bool AllDone,
    int CompletedFiles,
    int TotalFiles);

public sealed record StartDecompileRequest(IReadOnlyList<string> Assemblies);

public sealed record ScriptFileItemDto(
    string Key,
    string AssemblyName,
    string RelativePath,
    string FileName,
    string FolderPath,
    int TypeIndex,
    string FullName);

public sealed record StartDecompileResponse(
    string JobId,
    IReadOnlyList<string> Assemblies,
    int TotalFiles);

public sealed record ScriptContentDto(
    string Key,
    string AssemblyName,
    string RelativePath,
    string FileName,
    string FullName,
    string CSharp,
    string Arm64);

public sealed record DecompileStreamEvent(
    string Type,
    string JobId,
    string? AssemblyName,
    string? Key,
    string? RelativePath,
    string? FileName,
    string? FolderPath,
    int? TypeIndex,
    string? FullName,
    int CompletedFiles,
    int TotalFiles,
    string? Message);

public sealed record SaveAssemblyCodeRequest(
    string AssemblyName,
    string OutputDirectory);

public sealed record SaveAssemblyCodeResponse(
    string AssemblyName,
    string OutputDirectory,
    int CopiedFiles);

public sealed record UserPreferencesDto(string Locale);

public sealed record UpdatePreferencesRequest(string? Locale);
