using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Khymics.Decompiler.Emit;

public static class IntrinsicSupportSource
{
    // 旧目标仍可使用普通泛型。只有支持 by-ref-like 泛型的目标才能把 Span 等类型作为返回值。
    private const string RefStructConstraint = """
        #if NET9_0_OR_GREATER
                where T : allows ref struct
        #endif
        """;

    public const string Source =
        $$"""
        using System;

        internal static class Il2CppIntrinsics
        {
            public static T Unknown<T>(string reason, ulong address = 0)
        {{RefStructConstraint}}
                => throw new NotSupportedException($"未知 IL2CPP 语义 @0x{address:X}: {reason}");

            public static T Invoke<T>(string name, params object[] arguments)
        {{RefStructConstraint}}
                => throw new NotSupportedException($"尚未实现 IL2CPP intrinsic: {name}");

            public static void InvokeVoid(string name, params object[] arguments) =>
                throw new NotSupportedException($"尚未实现 IL2CPP intrinsic: {name}");

            public static T CallUnknown<T>(string name, params object[] arguments)
        {{RefStructConstraint}}
                => throw new NotSupportedException($"未知原生调用: {name}");

            public static T Binary<T>(string operation, object left, object right)
        {{RefStructConstraint}}
                => throw new NotSupportedException($"未知二元运算: {operation}");

            public static T Unary<T>(string operation, object operand)
        {{RefStructConstraint}}
                => throw new NotSupportedException($"未知一元运算: {operation}");

            // il2cpp 里对象引用就是一个原生指针，而 C# 没有"把整数重新解释成引用"的
            // 写法。用这两个函数显式标出这一步，比 (T)(object)somePtr 那种装箱假象诚实：
            // 那种写法编得过，一跑就炸，还会让人以为类型已经恢复。
            public static T FromPointer<T>(nint pointer)
        {{RefStructConstraint}}
                => throw new NotSupportedException(
                    $"需要把原生指针 0x{(long)pointer:X} 重新解释为 {typeof(T)}；类型未在反编译中恢复。");

            public static T FromPointer<T>(long pointer)
        {{RefStructConstraint}}
                => FromPointer<T>((nint)pointer);

            public static nint ToPointer(object reference) =>
                throw new NotSupportedException("需要把托管引用重新解释为原生指针；类型未在反编译中恢复。");

            public static nint ToPointer<T>(System.Span<T> span) =>
                throw new NotSupportedException("需要把 Span<T> 转换为原生指针；类型未在反编译中恢复。");

            public static nint ToPointer<T>(System.ReadOnlySpan<T> span) =>
                throw new NotSupportedException("需要把 ReadOnlySpan<T> 转换为原生指针；类型未在反编译中恢复。");
        }
        """;

    // 内存编译不经过 SDK，须根据实际引用集选取与磁盘工程一致的条件分支；
    // 当同级友元程序集通过 [InternalsVisibleTo] 暴露各自的 internal Il2CppIntrinsics 时，
    // C# 规范保证当前编译单元的源码声明始终优先绑定到本程序集定义，同步抑制 CS0436 即可彻底杜绝在用户源码头部注入哈希命名空间别名。
    public static CSharpCompilation BindTarget(CSharpCompilation compilation, IList<SyntaxTree>? syncedTrees = null)
    {
        const string symbol = "NET9_0_OR_GREATER";
        var hasSupportTree = false;
        foreach (var tree in compilation.SyntaxTrees)
        {
            if (!string.Equals(Path.GetFileName(tree.FilePath), "Il2CppIntrinsics.g.cs", StringComparison.OrdinalIgnoreCase)
                || tree.Options is not CSharpParseOptions options)
            {
                continue;
            }

            hasSupportTree = true;
            var text = tree.GetText().ToString().TrimEnd();
            if (text != Source)
            {
                continue;
            }

            var supported = compilation.SupportsRuntimeCapability(RuntimeCapability.ByRefLikeGenerics)
                && options.LanguageVersion >= LanguageVersion.CSharp13;
            var symbols = options.PreprocessorSymbolNames;
            if (supported != symbols.Contains(symbol, StringComparer.Ordinal))
            {
                var targetOptions = options.WithPreprocessorSymbols(
                    supported ? symbols.Append(symbol) : symbols.Where(s => s != symbol));
                var replaced = CSharpSyntaxTree.ParseText(tree.GetText(), targetOptions, tree.FilePath);
                compilation = compilation.ReplaceSyntaxTree(tree, replaced);
                if (syncedTrees is not null)
                {
                    var idx = syncedTrees.IndexOf(tree);
                    if (idx >= 0)
                    {
                        syncedTrees[idx] = replaced;
                    }
                }
            }
        }

        if (hasSupportTree
            && (!compilation.Options.SpecificDiagnosticOptions.TryGetValue("CS0436", out var report)
                || report != ReportDiagnostic.Suppress))
        {
            var specific = compilation.Options.SpecificDiagnosticOptions.SetItem("CS0436", ReportDiagnostic.Suppress);
            compilation = compilation.WithOptions(compilation.Options.WithSpecificDiagnosticOptions(specific));
        }

        return compilation;
    }
}
