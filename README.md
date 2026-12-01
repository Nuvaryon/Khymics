# Khymics

[English](#english) | [简体中文](#简体中文)

---

<a id="english"></a>

## English

**Khymics** is a real **Unity IL2CPP decompiler** that reconstructs readable, structured C# source code (including full method bodies, not just dummy headers) directly from native binaries and `global-metadata.dat`. It currently supports **Android ARM64 (`arm64-v8a` / AArch64)** builds (Unity 2020.1 – 6000.6) and ships with both a cross-platform Desktop UI (macOS & Windows) and a Command-Line Interface (CLI).

### Prebuilt Releases

End users can download ready-to-run installers directly from [Releases](https://github.com/ryanda2011-png/Khymics/releases) (runtime bundled, no SDK setup required):

- **macOS (Apple Silicon / arm64)**: `Khymics-1.0.0-mac-arm64.dmg`
- **Windows (x64)**: `Khymics-1.0.0-win-x64-Setup.exe`

### Developer Build & Usage Guide

#### Prerequisites

- [.NET 10 SDK](https://dotnet.microsoft.com/download)
- [Node.js 20+](https://nodejs.org/) (required for building/running the Desktop UI)
- **Capstone** native library (disassembly dependency):
  - **macOS**: `brew install capstone`
  - **Linux**: `sudo apt install libcapstone-dev` (or the equivalent package for your distribution)
  - **Windows**: place `capstone.dll` next to the built executable, or set the `IL2CPP_CAPSTONE_LIBRARY` environment variable to the path of `capstone.dll`

#### 1. Desktop UI

Install frontend dependencies once after cloning the repository:

```bash
cd khymics-ui
npm install
```

Build the backend host and launch the Electron desktop application:

```bash
cd khymics-ui
npm run build:host && npm start
```

> On the first launch, if the frontend bundle (`dist/`) has not been built yet, `npm start` automatically runs `npm run build:web` first. Whenever you modify the core decompiler (`Khymics.Decompiler`), simply run `npm run build:host && npm start` to pick up your changes.

#### 2. Command-Line Interface (CLI)

##### Build

Run from the repository root:

```bash
dotnet build Khymics.sln -c Release
```

The compiled CLI assembly is output to:
`Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll`

##### Usage

Print all available subcommands and options:

```bash
dotnet run --project Khymics.Decompiler.Cli/Khymics.Decompiler.Cli.csproj -c Release -- --help
```

**One-click export (supports `.apk`, `.xapk`, `.aab`, `.apks`, `.zip`, or an extracted directory):**

```bash
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll export <game.apk|game.xapk|dir> <output-dir> [assembly|all|auto] [profile|auto|none] [type-filter]
```

Examples:

```bash
# Auto-discover assemblies and export a full C# project (.csproj / .sln / external stubs)
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll export game.apk ./out

# Export C# source files only for Assembly-CSharp.dll
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll export --no-project-files game.xapk ./out Assembly-CSharp.dll auto

# Export specific root types (comma-separated)
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll export --no-project-files game.apk ./out Assembly-CSharp.dll auto PlayerController,GameManager
```

**Export directly from `libil2cpp.so` and `global-metadata.dat`:**

```bash
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll export <libil2cpp.so> <global-metadata.dat> <output-dir> [assembly|all] [profile|auto|none] [type-filter]
```

**Decompile a single method (by virtual address or metadata token):**

```bash
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll native-decompile <libil2cpp.so> <global-metadata.dat> none <0xAddress|token:0x06xxxxxx> <output.cs> [assembly]
```

Common `export` options:

| Option | Description |
|---|---|
| `--no-project-files` | Export `.cs` source files only without generating `.csproj`, `.sln`, or external stub DLLs |
| `--block-scoped-namespaces` | Emit traditional block-scoped namespaces (for Unity 2020–2021 / C# 9 compatibility) |
| `--method-budget <seconds>` | Per-method decompilation time budget in seconds (default: `300`) |
| `--strict-compile` | Exit with code `4` if Roslyn compilation verification reports any errors |
| `--allow-lossy-fixes` | Allow heuristic compile-fix fallbacks (default is strict semantics-preserving mode) |

### Project Layout

- `Khymics.Decompiler` — Core decompiler library
- `Khymics.Decompiler.Cli` — Command-line interface
- `Khymics.Host` — Local HTTP / streaming backend host for the Desktop UI
- `khymics-ui` — Electron + React + Monaco desktop workbench
- `Khymics.Decompiler.Dynamic.Unicorn` — Optional Unicorn dynamic probing extension
- `Khymics.SourceProfiles` — Unity runtime profile tooling
- `profiles` — Built-in Unity 2020.1 – 6000.6 runtime profiles (auto-detected)
- `Khymics.sln` — Standalone .NET solution file

### License & Legal Notice

This software is licensed under the **[GNU General Public License v3.0 (GPL-3.0)](LICENSE)**.

- This program is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. Any modified or derivative works distributed must also be licensed under GPL-3.0.
- **No Affiliation**: Khymics is an independent open-source project and is not sponsored by, endorsed by, or affiliated with Unity Technologies.
- **Lawful Use**: Users are solely responsible for ensuring their use of Khymics complies with all applicable laws and copyright regulations. Only analyze or decompile binaries that you own or have explicit legal authorization to inspect (such as recovering your own lost source code, security auditing, compatibility analysis, or authorized research). Do not use this tool to infringe intellectual property rights or redistribute copyrighted third-party code or assets without permission.

---

<a id="简体中文"></a>

## 简体中文

**Khymics** 是一个真正的 **Unity IL2CPP 反编译器**（直接从原生机器码与 `global-metadata.dat` 还原可读、结构化的 C# 源码方法体，而非仅生成空壳声明），目前支持 **Android ARM64 (`arm64-v8a` / AArch64)** 平台（覆盖 Unity 2020.1 – 6000.6），提供跨平台桌面客户端（macOS / Windows）与命令行工具（CLI）。

### 预编译版本

普通用户可直接前往 [Releases](https://github.com/ryanda2011-png/Khymics/releases) 下载 v1.0 预编译安装包（已内置运行环境，开箱即用）：

- **macOS (Apple Silicon / arm64)**：`Khymics-1.0.0-mac-arm64.dmg`
- **Windows (x64)**：`Khymics-1.0.0-win-x64-Setup.exe`

### 开发者编译与使用说明

#### 环境要求

- [.NET 10 SDK](https://dotnet.microsoft.com/download)
- [Node.js 20+](https://nodejs.org/)（仅编译/运行桌面 UI 版本需要）
- **Capstone** 原生库（反汇编依赖）：
  - **macOS**：`brew install capstone`
  - **Linux**：`sudo apt install libcapstone-dev`（或对应发行版包管理器）
  - **Windows**：将 `capstone.dll` 放置于可执行文件同级目录，或设置环境变量 `IL2CPP_CAPSTONE_LIBRARY` 指向 `capstone.dll`

#### 1. 桌面 UI 版本

首次拉取仓库后先安装一次前端依赖：

```bash
cd khymics-ui
npm install
```

编译后端核心并启动桌面客户端：

```bash
cd khymics-ui
npm run build:host && npm start
```

> 首次启动时若前端产物（`dist/`）尚未构建，`npm start` 会自动先执行 `npm run build:web`。后续修改核心反编译器代码（`Khymics.Decompiler`）后，直接运行 `npm run build:host && npm start` 即可接入最新核心。

#### 2. 命令行版本（CLI）

##### 编译

在仓库根目录执行：

```bash
dotnet build Khymics.sln -c Release
```

编译完成后，CLI 可执行文件位于：
`Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll`

##### 使用方法

查看全部命令与选项：

```bash
dotnet run --project Khymics.Decompiler.Cli/Khymics.Decompiler.Cli.csproj -c Release -- --help
```

**一键导出（支持 `.apk` / `.xapk` / `.aab` / `.apks` / `.zip` 或已解压目录）：**

```bash
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll export <game.apk|game.xapk|目录> <输出目录> [镜像名|all|auto] [profile|auto|none] [类型过滤]
```

示例：

```bash
# 自动发现程序集并导出完整 C# 项目（含 .csproj / .sln / 外部引用桩）
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll export game.apk ./out

# 仅导出 Assembly-CSharp.dll 的 .cs 源码
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll export --no-project-files game.xapk ./out Assembly-CSharp.dll auto

# 指定单个或多个根类型名导出（逗号分隔）
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll export --no-project-files game.apk ./out Assembly-CSharp.dll auto PlayerController,GameManager
```

**直接指定 `libil2cpp.so` 与 `global-metadata.dat` 导出：**

```bash
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll export <libil2cpp.so> <global-metadata.dat> <输出目录> [镜像名|all] [profile|auto|none] [类型过滤]
```

**反编译单个方法（按虚拟地址或 metadata token）：**

```bash
dotnet Khymics.Decompiler.Cli/bin/Release/net10.0/Khymics.Decompiler.Cli.dll native-decompile <libil2cpp.so> <global-metadata.dat> none <0x方法地址|token:0x06xxxxxx> <输出.cs> [镜像名]
```

常用 `export` 选项：

| 选项 | 说明 |
|---|---|
| `--no-project-files` | 仅导出 `.cs` 源码，不生成 `.csproj` / `.sln` / 外部引用桩 |
| `--block-scoped-namespaces` | 生成传统块级 `namespace`（兼容 Unity 2020–2021 / C# 9） |
| `--method-budget <秒>` | 单方法反编译时间预算（默认 `300` 秒） |
| `--strict-compile` | 若 Roslyn 编译校验存在任何错误则返回退出码 `4` |
| `--allow-lossy-fixes` | 允许有损启发式编译兜底（默认严格保持语义） |

### 仓库目录结构

- `Khymics.Decompiler` — 核心反编译引擎库
- `Khymics.Decompiler.Cli` — 命令行工具
- `Khymics.Host` — 桌面端本地 HTTP / 流式反编译服务后端
- `khymics-ui` — Electron + React + Monaco 桌面工作台
- `Khymics.Decompiler.Dynamic.Unicorn` — 可选 Unicorn 动态探测扩展
- `Khymics.SourceProfiles` — Unity 运行时画像工具
- `profiles` — 内置 Unity 2020.1 – 6000.6 运行时画像（自动匹配）
- `Khymics.sln` — 独立 .NET 解决方案文件

### 许可协议与版权声明

本项目采用 **[GNU General Public License v3.0 (GPL-3.0)](LICENSE)** 开源许可协议发布。

- 本软件按“原样”（"AS IS"）提供，不附带任何明示或暗示的担保。任何基于本项目的修改或衍生作品在分发时均须遵循 GPL-3.0 协议开放源代码。
- **独立声明**：Khymics 是一个独立开发的开源工具，与 Unity Technologies 没有任何关联，亦未获得 Unity Technologies 的赞助或认可。
- **合法使用声明**：请仅在您拥有合法权利、获得明确授权或符合当地适用法律的前提下使用本工具（例如恢复自有项目源码、安全审计、兼容性分析与授权研究）。请勿将本工具用于侵犯他人知识产权、非法提取或未经授权再分发受版权保护的第三方代码与资源。使用者须自行承担全部法律责任。
