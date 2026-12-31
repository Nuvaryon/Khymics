using System.Reflection;
using System.Runtime.InteropServices;

namespace Khymics.Decompiler.Disassembly;

internal enum CapstoneArchitecture
{
    Arm = 0,
    Arm64 = 1,
    X86 = 3
}

[Flags]
internal enum CapstoneMode
{
    LittleEndian = 0,
    Arm = 0,
    Mode16 = 1 << 1,
    Mode32 = 1 << 2,
    Mode64 = 1 << 3,
    Thumb = 1 << 4,
    V8 = 1 << 6,
    BigEndian = unchecked((int)(1u << 31))
}

internal enum CapstoneOption
{
    Detail = 2,
    SkipData = 5
}

internal enum CapstoneOptionValue
{
    Off = 0,
    On = 3
}

internal enum CapstoneError
{
    Ok = 0
}

internal sealed record CapstoneNativeInstructionView(
    uint Id,
    ulong Address,
    ushort Size,
    byte[] Bytes,
    string Mnemonic,
    string OperandText);

internal static class CapstoneNative
{
    [StructLayout(LayoutKind.Sequential, CharSet = CharSet.Ansi)]
    private struct NativeInstructionV4
    {
        public uint Id;
        public ulong Address;
        public ushort Size;

        [MarshalAs(UnmanagedType.ByValArray, SizeConst = 16)]
        public byte[] Bytes;

        [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 32)]
        public string Mnemonic;

        [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 160)]
        public string OperandText;

        public IntPtr Detail;
    }

    [StructLayout(LayoutKind.Sequential, CharSet = CharSet.Ansi)]
    private struct NativeInstructionV5
    {
        public const int MaximumBytes = 24;

        public uint Id;
        public ulong Address;
        public ushort Size;

        [MarshalAs(UnmanagedType.ByValArray, SizeConst = MaximumBytes)]
        public byte[] Bytes;

        [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 32)]
        public string Mnemonic;

        [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 160)]
        public string OperandText;

        public IntPtr Detail;
    }

    [StructLayout(LayoutKind.Sequential, CharSet = CharSet.Ansi)]
    private struct NativeInstructionV6
    {
        public uint Id;
        public ulong AliasId;
        public ulong Address;
        public ushort Size;

        [MarshalAs(UnmanagedType.ByValArray, SizeConst = NativeInstructionV5.MaximumBytes)]
        public byte[] Bytes;

        [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 32)]
        public string Mnemonic;

        [MarshalAs(UnmanagedType.ByValTStr, SizeConst = 160)]
        public string OperandText;

        [MarshalAs(UnmanagedType.I1)]
        public bool IsAlias;

        [MarshalAs(UnmanagedType.I1)]
        public bool UsesAliasDetails;

        [MarshalAs(UnmanagedType.I1)]
        public bool IsIllegal;

        public IntPtr Detail;
    }

    internal static int NativeInstructionSize(int apiMajor) =>
        apiMajor >= 6
            ? Marshal.SizeOf<NativeInstructionV6>()
            : apiMajor == 5
                ? Marshal.SizeOf<NativeInstructionV5>()
                : Marshal.SizeOf<NativeInstructionV4>();

    internal static CapstoneNativeInstructionView ReadNativeInstruction(
        IntPtr pointer,
        int apiMajor)
    {
        if (apiMajor >= 6)
        {
            var native = Marshal.PtrToStructure<NativeInstructionV6>(pointer);
            return new CapstoneNativeInstructionView(
                native.Id,
                native.Address,
                native.Size,
                native.Bytes,
                native.Mnemonic,
                native.OperandText);
        }

        if (apiMajor == 5)
        {
            var native = Marshal.PtrToStructure<NativeInstructionV5>(pointer);
            return new CapstoneNativeInstructionView(
                native.Id,
                native.Address,
                native.Size,
                native.Bytes,
                native.Mnemonic,
                native.OperandText);
        }

        var legacy = Marshal.PtrToStructure<NativeInstructionV4>(pointer);
        return new CapstoneNativeInstructionView(
            legacy.Id,
            legacy.Address,
            legacy.Size,
            legacy.Bytes,
            legacy.Mnemonic,
            legacy.OperandText);
    }

    internal static class NativeMethods
    {
        private const string Library = "capstone";

        static NativeMethods()
        {
            NativeLibrary.SetDllImportResolver(
                typeof(NativeMethods).Assembly,
                ResolveLibrary);
        }

        [DllImport(Library, CallingConvention = CallingConvention.Cdecl, EntryPoint = "cs_version")]
        public static extern uint Version(out int major, out int minor);

        [DllImport(Library, CallingConvention = CallingConvention.Cdecl, EntryPoint = "cs_open")]
        public static extern CapstoneError Open(
            CapstoneArchitecture architecture,
            CapstoneMode mode,
            out nuint handle);

        [DllImport(Library, CallingConvention = CallingConvention.Cdecl, EntryPoint = "cs_close")]
        public static extern CapstoneError Close(ref nuint handle);

        [DllImport(Library, CallingConvention = CallingConvention.Cdecl, EntryPoint = "cs_option")]
        public static extern CapstoneError Option(
            CapstoneSafeHandle handle,
            CapstoneOption option,
            nuint value);

        [DllImport(Library, CallingConvention = CallingConvention.Cdecl, EntryPoint = "cs_disasm")]
        public static extern nuint Disassemble(
            CapstoneSafeHandle handle,
            byte[] code,
            nuint codeSize,
            ulong address,
            nuint count,
            out IntPtr instructions);

        [DllImport(Library, CallingConvention = CallingConvention.Cdecl, EntryPoint = "cs_free")]
        public static extern void Free(IntPtr instructions, nuint count);

        [DllImport(Library, CallingConvention = CallingConvention.Cdecl, EntryPoint = "cs_errno")]
        public static extern CapstoneError ErrorNumber(CapstoneSafeHandle handle);

        [DllImport(Library, CallingConvention = CallingConvention.Cdecl, EntryPoint = "cs_strerror")]
        public static extern IntPtr ErrorText(CapstoneError error);

        private static IntPtr ResolveLibrary(
            string libraryName,
            Assembly assembly,
            DllImportSearchPath? searchPath)
        {
            _ = assembly;
            _ = searchPath;
            if (!string.Equals(libraryName, Library, StringComparison.Ordinal))
            {
                return IntPtr.Zero;
            }

            foreach (var path in NativeLibraryCandidates())
            {
                if (File.Exists(path)
                    && NativeLibrary.TryLoad(path, out var handle))
                {
                    return handle;
                }
            }

            return IntPtr.Zero;
        }

        private static IEnumerable<string> NativeLibraryCandidates()
        {
            var configured = Environment.GetEnvironmentVariable(
                "IL2CPP_CAPSTONE_LIBRARY");
            if (!string.IsNullOrWhiteSpace(configured))
            {
                yield return Path.GetFullPath(configured);
            }

            var fileNames = OperatingSystem.IsMacOS()
                ? new[] { "libcapstone.dylib" }
                : OperatingSystem.IsWindows()
                    ? new[] { "capstone.dll", "libcapstone.dll" }
                    : new[] { "libcapstone.so", "libcapstone.so.5" };
            var roots = new List<string>
            {
                AppContext.BaseDirectory
            };
            AddRoot(roots, Environment.GetEnvironmentVariable("VIRTUAL_ENV"));
            AddRoot(roots, "/opt/homebrew/lib");
            AddRoot(roots, "/usr/local/lib");

            foreach (var root in roots.Distinct(StringComparer.Ordinal))
            {
                foreach (var fileName in fileNames)
                {
                    yield return Path.Combine(root, fileName);
                    yield return Path.Combine(root, "capstone", "lib", fileName);
                }

                if (!Directory.Exists(root))
                {
                    continue;
                }

                IEnumerable<string> pythonDirectories;
                try
                {
                    pythonDirectories = Directory.EnumerateDirectories(
                        root,
                        "python*",
                        SearchOption.TopDirectoryOnly);
                }
                catch (IOException)
                {
                    continue;
                }
                catch (UnauthorizedAccessException)
                {
                    continue;
                }

                foreach (var python in pythonDirectories)
                {
                    foreach (var fileName in fileNames)
                    {
                        yield return Path.Combine(
                            python,
                            "site-packages",
                            "capstone",
                            "lib",
                            fileName);
                    }
                }
            }
        }

        private static void AddRoot(ICollection<string> roots, string? root)
        {
            if (!string.IsNullOrWhiteSpace(root))
            {
                roots.Add(Path.GetFullPath(root));
            }
        }
    }
}

public sealed class CapstoneSafeHandle : SafeHandle
{
    public CapstoneSafeHandle()
        : base(IntPtr.Zero, true)
    {
    }

    internal CapstoneSafeHandle(nuint handle)
        : this()
    {
        SetHandle(unchecked((IntPtr)handle));
    }

    public override bool IsInvalid => handle == IntPtr.Zero;

    protected override bool ReleaseHandle()
    {
        var nativeHandle = unchecked((nuint)handle);
        var error = CapstoneNative.NativeMethods.Close(ref nativeHandle);
        handle = IntPtr.Zero;
        return error == CapstoneError.Ok;
    }
}
