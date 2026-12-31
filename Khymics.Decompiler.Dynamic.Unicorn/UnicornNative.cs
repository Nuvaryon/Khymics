using System.Buffers.Binary;
using System.Reflection;
using System.Runtime.InteropServices;
using Microsoft.Win32.SafeHandles;

namespace Khymics.Decompiler.Dynamic.Unicorn;

internal static class UnicornNative
{
    private const string Library = "__il2cpp_unicorn__";
    private static readonly object LoadLock = new();
    private static IntPtr _libraryHandle;

    static UnicornNative()
    {
        NativeLibrary.SetDllImportResolver(
            typeof(UnicornNative).Assembly,
            ResolveLibrary);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    internal delegate void CodeHook(
        IntPtr engine,
        ulong address,
        uint size,
        IntPtr userData);

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    internal delegate void MemoryHook(
        IntPtr engine,
        UcMemoryType type,
        ulong address,
        int size,
        long value,
        IntPtr userData);

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    [return: MarshalAs(UnmanagedType.I1)]
    internal delegate bool InvalidMemoryHook(
        IntPtr engine,
        UcMemoryType type,
        ulong address,
        int size,
        long value,
        IntPtr userData);

    internal static bool IsSupportedVersion(uint major, uint minor) =>
        major == 2;

    internal static bool TryGetVersion(out string version, out string? reason)
    {
        try
        {
            var packed = Version(out var major, out var minor);
            version = $"{major}.{minor}";
            if (!IsSupportedVersion(major, minor))
            {
                reason = $"需要 Unicorn v2.x C API（当前检测到 {version} / 0x{packed:x}）。";
                return false;
            }

            reason = null;
            return true;
        }
        catch (Exception exception) when (
            exception is DllNotFoundException
                or EntryPointNotFoundException
                or BadImageFormatException)
        {
            version = "unavailable";
            reason = $"无法加载 libunicorn C API：{exception.Message}";
            return false;
        }
    }

    internal static SafeUnicornHandle Open(UcArchitecture architecture, UcMode mode)
    {
        ThrowIfError(OpenRaw(architecture, mode, out var pointer), "uc_open");
        return new(pointer);
    }

    internal static void ThrowIfError(UcError error, string operation)
    {
        if (error == UcError.Ok)
        {
            return;
        }

        var pointer = ErrorText(error);
        var detail = pointer == IntPtr.Zero
            ? error.ToString()
            : Marshal.PtrToStringAnsi(pointer) ?? error.ToString();
        throw new UnicornException(error, $"{operation} 失败：{detail}");
    }

    [DllImport(Library, EntryPoint = "uc_version", CallingConvention = CallingConvention.Cdecl)]
    private static extern uint Version(out uint major, out uint minor);

    [DllImport(Library, EntryPoint = "uc_open", CallingConvention = CallingConvention.Cdecl)]
    private static extern UcError OpenRaw(
        UcArchitecture architecture,
        UcMode mode,
        out IntPtr engine);

    [DllImport(Library, EntryPoint = "uc_close", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError CloseRaw(IntPtr engine);

    [DllImport(Library, EntryPoint = "uc_strerror", CallingConvention = CallingConvention.Cdecl)]
    private static extern IntPtr ErrorText(UcError error);

    [DllImport(Library, EntryPoint = "uc_mem_map", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError MemoryMap(
        SafeUnicornHandle engine,
        ulong address,
        nuint size,
        uint permissions);

    [DllImport(Library, EntryPoint = "uc_mem_write", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError MemoryWrite(
        SafeUnicornHandle engine,
        ulong address,
        byte[] bytes,
        nuint size);

    [DllImport(Library, EntryPoint = "uc_mem_read", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError MemoryRead(
        SafeUnicornHandle engine,
        ulong address,
        [Out] byte[] bytes,
        nuint size);

    [DllImport(Library, EntryPoint = "uc_mem_read", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError MemoryReadRef(
        SafeUnicornHandle engine,
        ulong address,
        ref byte bytes,
        nuint size);

    [DllImport(Library, EntryPoint = "uc_reg_write", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError RegisterWrite(
        SafeUnicornHandle engine,
        int register,
        ref ulong value);

    [DllImport(Library, EntryPoint = "uc_reg_read", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError RegisterRead(
        SafeUnicornHandle engine,
        int register,
        out ulong value);

    [DllImport(Library, EntryPoint = "uc_reg_write", CallingConvention = CallingConvention.Cdecl)]
    private static extern UcError RegisterWriteRef(
        SafeUnicornHandle engine,
        int register,
        ref byte value);

    [DllImport(Library, EntryPoint = "uc_reg_read", CallingConvention = CallingConvention.Cdecl)]
    private static extern UcError RegisterReadRef(
        SafeUnicornHandle engine,
        int register,
        ref byte value);

    internal static UcError RegisterWrite128(
        SafeUnicornHandle engine,
        int register,
        UInt128 value)
    {
        Span<byte> buffer = stackalloc byte[16];
        BinaryPrimitives.WriteUInt128LittleEndian(buffer, value);
        return RegisterWriteRef(engine, register, ref MemoryMarshal.GetReference(buffer));
    }

    internal static UcError RegisterRead128(
        SafeUnicornHandle engine,
        int register,
        out UInt128 value)
    {
        Span<byte> buffer = stackalloc byte[16];
        var error = RegisterReadRef(engine, register, ref MemoryMarshal.GetReference(buffer));
        value = error == UcError.Ok
            ? BinaryPrimitives.ReadUInt128LittleEndian(buffer)
            : default;
        return error;
    }

    [DllImport(Library, EntryPoint = "uc_emu_start", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError Emulate(
        SafeUnicornHandle engine,
        ulong begin,
        ulong until,
        ulong timeoutMicroseconds,
        nuint instructionCount);

    [DllImport(Library, EntryPoint = "uc_emu_stop", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError Stop(IntPtr engine);

    [DllImport(Library, EntryPoint = "uc_query", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError Query(
        SafeUnicornHandle engine,
        UcQuery query,
        out nuint result);

    [DllImport(Library, EntryPoint = "uc_hook_add", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError AddCodeHook(
        SafeUnicornHandle engine,
        out nuint hook,
        UcHookType type,
        CodeHook callback,
        IntPtr userData,
        ulong begin,
        ulong end);

    [DllImport(Library, EntryPoint = "uc_hook_add", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError AddMemoryHook(
        SafeUnicornHandle engine,
        out nuint hook,
        UcHookType type,
        MemoryHook callback,
        IntPtr userData,
        ulong begin,
        ulong end);

    [DllImport(Library, EntryPoint = "uc_hook_add", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError AddInvalidMemoryHook(
        SafeUnicornHandle engine,
        out nuint hook,
        UcHookType type,
        InvalidMemoryHook callback,
        IntPtr userData,
        ulong begin,
        ulong end);

    [DllImport(Library, EntryPoint = "uc_hook_del", CallingConvention = CallingConvention.Cdecl)]
    internal static extern UcError DeleteHook(SafeUnicornHandle engine, nuint hook);

    private static IntPtr ResolveLibrary(
        string libraryName,
        Assembly assembly,
        DllImportSearchPath? searchPath)
    {
        if (!string.Equals(libraryName, Library, StringComparison.Ordinal))
        {
            return IntPtr.Zero;
        }

        lock (LoadLock)
        {
            if (_libraryHandle != IntPtr.Zero)
            {
                return _libraryHandle;
            }

            foreach (var candidate in GetCandidatePaths(
                         Environment.GetEnvironmentVariable("IL2CPP_UNICORN_PATH"),
                         AppContext.BaseDirectory,
                         Path.GetDirectoryName(assembly.Location),
                         RuntimeInformation.RuntimeIdentifier))
            {
                if (NativeLibrary.TryLoad(candidate, assembly, searchPath, out _libraryHandle))
                {
                    return _libraryHandle;
                }
            }
        }

        return IntPtr.Zero;
    }

    internal static IReadOnlyList<string> GetCandidatePaths(
        string? envOverride = null,
        string? baseDirectory = null,
        string? assemblyDirectory = null,
        string? runtimeIdentifier = null)
    {
        var results = new List<string>();
        var platformCandidates = PlatformLibraryNames();
        if (!string.IsNullOrWhiteSpace(envOverride))
        {
            var trimmed = envOverride.Trim();
            results.Add(trimmed);
            if (Directory.Exists(trimmed) || (!Path.HasExtension(trimmed) && !File.Exists(trimmed)))
            {
                foreach (var name in platformCandidates)
                {
                    results.Add(Path.Combine(trimmed, name));
                }
            }
        }

        var searchRoots = new List<string>();
        if (!string.IsNullOrWhiteSpace(baseDirectory))
        {
            searchRoots.Add(baseDirectory);
        }

        if (!string.IsNullOrWhiteSpace(assemblyDirectory)
            && !string.Equals(assemblyDirectory, baseDirectory, StringComparison.OrdinalIgnoreCase))
        {
            searchRoots.Add(assemblyDirectory);
        }

        foreach (var root in searchRoots)
        {
            if (!string.IsNullOrWhiteSpace(runtimeIdentifier))
            {
                foreach (var name in platformCandidates)
                {
                    results.Add(Path.Combine(root, "Native", runtimeIdentifier, name));
                }
            }

            foreach (var name in platformCandidates)
            {
                results.Add(Path.Combine(root, "Native", name));
            }
        }

        results.AddRange(platformCandidates);
        if (OperatingSystem.IsMacOS())
        {
            results.Add("/opt/homebrew/lib/libunicorn.2.dylib");
            results.Add("/opt/homebrew/lib/libunicorn.dylib");
            results.Add("/usr/local/lib/libunicorn.2.dylib");
            results.Add("/usr/local/lib/libunicorn.dylib");
        }
        else if (OperatingSystem.IsLinux())
        {
            results.Add("/usr/local/lib/libunicorn.so.2");
            results.Add("/usr/local/lib/libunicorn.so");
        }

        return results.Distinct(StringComparer.Ordinal).ToArray();
    }

    private static string[] PlatformLibraryNames()
    {
        if (OperatingSystem.IsWindows())
        {
            return ["unicorn.dll", "libunicorn.dll"];
        }

        if (OperatingSystem.IsMacOS())
        {
            return ["libunicorn.2.dylib", "libunicorn.dylib", "unicorn"];
        }

        return ["libunicorn.so.2", "libunicorn.so", "unicorn"];
    }
}

internal sealed class SafeUnicornHandle
    : SafeHandleZeroOrMinusOneIsInvalid
{
    public SafeUnicornHandle(IntPtr pointer)
        : base(ownsHandle: true)
    {
        SetHandle(pointer);
    }

    protected override bool ReleaseHandle() =>
        UnicornNative.CloseRaw(handle) == UcError.Ok;
}

internal sealed class UnicornException(UcError error, string message)
    : Exception(message)
{
    public UcError Error { get; } = error;
}
