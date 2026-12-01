# Khymics Desktop UI

跨平台桌面客户端（支持 **macOS** 与 **Windows**），与同级 `Khymics.Host` 及 `Khymics.Decompiler` 完整自包含。

## 运行前提

- `.NET 10 SDK`
- `Node.js 20+`
- `Capstone` 原生库（macOS 可通过 `brew install capstone` 安装，Windows 可将 `capstone.dll` 放在程序同级目录或通过 `IL2CPP_CAPSTONE_LIBRARY` 指定）
- 当前支持 **Android ARM64 (`arm64-v8a` / AArch64)** 架构的 `.apk` / `.xapk` 安装包

## 快速启动（macOS & Windows 通用）

```bash
cd khymics-ui
npm install                # 首次运行安装前端依赖
npm run build:host && npm start
```

> 首次执行 `npm start` 时会自动检测并构建前端静态资源（`dist/`）；后续修改 `Khymics.Decompiler` 核心代码后，直接运行 `npm run build:host && npm start` 即可使用最新核心。
