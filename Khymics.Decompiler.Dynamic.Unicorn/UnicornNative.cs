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

    internal static bool TryGetVersion(out string version, out string? reason)
    {
        try
        {
            _ = Version(out var major, out var minor);
            version = $"{major}.{minor}";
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

            foreach (var candidate in Candidates())
            {
                if (NativeLibrary.TryLoad(candidate, assembly, searchPath, out _libraryHandle))
                {
                    return _libraryHandle;
                }
            }
        }

        return IntPtr.Zero;
    }

    private static IEnumerable<string> Candidates()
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
