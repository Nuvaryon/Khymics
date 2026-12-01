export type Locale = 'zh' | 'en';

export const LOCALE_STORAGE_KEY = 'khymics.locale.v1';

export function normalizeLocale(val: unknown): Locale {
  return typeof val === 'string' && val.trim().toLowerCase() === 'en' ? 'en' : 'zh';
}

export function getInitialLocale(): Locale {
  try {
    if (window.khymicsDesktop?.getLocaleSync) {
      const fromDesktop = normalizeLocale(window.khymicsDesktop.getLocaleSync());
      try {
        localStorage.setItem(LOCALE_STORAGE_KEY, fromDesktop);
      } catch {
        // ignore
      }
      return fromDesktop;
    }
  } catch {
    // ignore
  }
  try {
    const stored = localStorage.getItem(LOCALE_STORAGE_KEY);
    if (stored) {
      return normalizeLocale(stored);
    }
  } catch {
    // ignore
  }
  return 'zh';
}

export function saveLocaleToStorage(locale: Locale): void {
  try {
    localStorage.setItem(LOCALE_STORAGE_KEY, locale);
  } catch {
    // ignore
  }
}

export interface Messages {
  docTitle: string;
  // Topbar
  backToHome: string;
  switchLanguage: string;
  switchToLight: string;
  switchToDark: string;
  pausedProgress: (done: number, total: number, pct: number) => string;
  decompilingProgress: (done: number, total: number, pct: number) => string;
  polishingAssembly: (asm: string | null) => string;
  pauseDecompile: string;
  resumeDecompile: string;
  allDoneCount: (count: number) => string;
  readyCount: (done: number, total: number) => string;
  codeColumnsAria: string;
  colCSharp: string;
  colAsmShort: string;
  exportCode: string;
  exportingCode: string;
  exportEnabledTitle: (asm: string) => string;
  exportDisabledTitle: string;
  assembliesBtn: string;
  assembliesTitle: string;
  switchPackageBtn: string;
  switchPackageTitle: string;
  // Toasts & Modal
  allDoneToast: string;
  exportedToast: (asm: string, count: number, dir: string) => string;
  scriptLoadError: (msg: string) => string;
  openFolder: string;
  exportModalTitle: (asm: string) => string;
  exportModalDesc: string;
  cancel: string;
  confirmExport: string;
  // Home / Picker
  pickerSubtitlePrefix: string;
  pickerSubtitleMid: string;
  pickerSubtitleOr: string;
  pickerSubtitleSuffix: string;
  dropzonePrimary: string;
  dropzoneSecondary: string;
  selectPackageBtn: string;
  enterLocalPathBtn: string;
  hideLocalPathBtn: string;
  localPathPlaceholder: string;
  openBtn: string;
  unpackingMessage: (name: string) => string;
  unsupportedArchHeading: string;
  loadFailedHeading: string;
  detectedAbisLabel: (abis: string[]) => string;
  recentSectionTitle: string;
  recentPaused: (done: number, total: number) => string;
  recentDecompiling: (done: number, total: number) => string;
  recentDone: string;
  recentResume: string;
  recentLoaded: string;
  // Assembly select
  selectAssembliesTitle: string;
  selectAssembliesMeta: (name: string, profile: string, count: number) => string;
  backToEditor: string;
  backToEditorPaused: (done: number, total: number) => string;
  changePackageBtn: string;
  filterAssembliesPlaceholder: string;
  quickGameLogic: string;
  quickSelectAll: string;
  quickClear: string;
  gameCodeTag: string;
  scriptCountLabel: (count: number) => string;
  selectedSummaryPrefix: string;
  selectedSummaryMid: (scripts: number) => string;
  preparingBtn: string;
  restartDecompileBtn: string;
  startDecompileBtn: string;
  // Sidebar
  sidebarFileCount: (count: number) => string;
  sidebarWaiting: string;
  sidebarEmpty: string;
  // Editor
  loadingScript: (name: string) => string;
  defaultScriptName: string;
  waitingFirstScript: string;
  refreshingScript: string;
  paneCSharp: string;
  paneArm64: string;
  copyPane: (label: string) => string;
}

const zhMessages: Messages = {
  docTitle: 'Khymics — IL2CPP ARM64 反编译工作台',
  backToHome: '返回主界面',
  switchLanguage: '切换语言',
  switchToLight: '切换浅色外观',
  switchToDark: '切换深色外观',
  pausedProgress: (done, total, pct) => `已暂停 ${done} / ${total} (${pct}%)`,
  decompilingProgress: (done, total, pct) => `正在反编译 ${done} / ${total} (${pct}%)`,
  polishingAssembly: (asm) => (asm ? `正在整理 ${asm} 的语义命名…` : '正在整理语义命名…'),
  pauseDecompile: '暂停反编译',
  resumeDecompile: '继续反编译',
  allDoneCount: (count) => `全部完成 · ${count} 个脚本`,
  readyCount: (done, total) => `已就绪 (${done} / ${total})`,
  codeColumnsAria: '代码列显示',
  colCSharp: 'C#',
  colAsmShort: '汇编',
  exportCode: '输出代码',
  exportingCode: '输出中…',
  exportEnabledTitle: (asm) => `输出 ${asm} 全部已反编译的代码到指定目录`,
  exportDisabledTitle: '请等待所有反编译任务完成后再输出代码',
  assembliesBtn: '程序集',
  assembliesTitle: '查看或重新勾选程序集',
  switchPackageBtn: '换包',
  switchPackageTitle: '返回主界面或更换 APK / XAPK',
  allDoneToast: '全部反编译任务已完成，现在可以输出代码',
  exportedToast: (asm, count, dir) => `已输出 ${asm} 的 ${count} 个代码文件到 ${dir}`,
  scriptLoadError: (msg) => `读取脚本失败：${msg}`,
  openFolder: '打开目录',
  exportModalTitle: (asm) => `输出 ${asm} 代码`,
  exportModalDesc: '请输入目标目录绝对路径，将按原有目录结构输出全部反编译好的 .cs 源码：',
  cancel: '取消',
  confirmExport: '确认输出',
  pickerSubtitlePrefix: '请上传 Android ARM64 (',
  pickerSubtitleMid: ') 的 ',
  pickerSubtitleOr: ' 或 ',
  pickerSubtitleSuffix: ' 安装包',
  dropzonePrimary: '拖放 APK / XAPK 到这里，或点击下方选择文件',
  dropzoneSecondary: '自动提取 arm64-v8a/libil2cpp.so 与 global-metadata.dat · 暂不支持 armeabi-v7a / x86 / x86_64',
  selectPackageBtn: '选择 APK / XAPK',
  enterLocalPathBtn: '输入本地路径',
  hideLocalPathBtn: '收起路径输入',
  localPathPlaceholder: '输入 .apk 或 .xapk 文件的本地路径…',
  openBtn: '打开',
  unpackingMessage: (name) => `正在解包 ${name} 并分析程序集…`,
  unsupportedArchHeading: '架构暂不支持（仅支持 Android ARM64）',
  loadFailedHeading: '无法加载安装包',
  detectedAbisLabel: (abis) => `检测到的架构：${abis.join('、')}`,
  recentSectionTitle: '最近打开',
  recentPaused: (done, total) => `已暂停 ${done}/${total}`,
  recentDecompiling: (done, total) => `反编译中 ${done}/${total}`,
  recentDone: '已完成 · 点击进入',
  recentResume: '点击回到项目',
  recentLoaded: '已载入',
  selectAssembliesTitle: '选择要反编译的程序集',
  selectAssembliesMeta: (name, profile, count) =>
    `${name} · arm64-v8a${profile ? ` · ${profile}` : ''} · 共 ${count} 个程序集`,
  backToEditor: '返回代码区',
  backToEditorPaused: (done, total) => ` (已暂停 ${done}/${total})`,
  changePackageBtn: '更换安装包',
  filterAssembliesPlaceholder: '筛选程序集名称…',
  quickGameLogic: '游戏逻辑',
  quickSelectAll: '全选',
  quickClear: '清空',
  gameCodeTag: '游戏代码',
  scriptCountLabel: (count) => `${count} 个脚本`,
  selectedSummaryPrefix: '已勾选 ',
  selectedSummaryMid: (scripts) => ` 个程序集（${scripts.toLocaleString()} 个脚本，未勾选不显示）`,
  preparingBtn: '准备中…',
  restartDecompileBtn: '重新开始反编译',
  startDecompileBtn: '开始反编译',
  sidebarFileCount: (count) => `${count} 个文件`,
  sidebarWaiting: '等待文件反编译输出…',
  sidebarEmpty: '暂无已生成的脚本文件',
  loadingScript: (name) => `正在加载 ${name}…`,
  defaultScriptName: '脚本',
  waitingFirstScript: '正在反编译，首个脚本完成后将自动显示源码…',
  refreshingScript: '正在刷新…',
  paneCSharp: 'C# 源码',
  paneArm64: 'ARM64 汇编',
  copyPane: (label) => `复制 ${label}`,
};

const enMessages: Messages = {
  docTitle: 'Khymics — IL2CPP ARM64 Decompiler',
  backToHome: 'Back to Home',
  switchLanguage: 'Language',
  switchToLight: 'Switch to Light Theme',
  switchToDark: 'Switch to Dark Theme',
  pausedProgress: (done, total, pct) => `Paused ${done} / ${total} (${pct}%)`,
  decompilingProgress: (done, total, pct) => `Decompiling ${done} / ${total} (${pct}%)`,
  polishingAssembly: (asm) => (asm ? `Polishing semantic names for ${asm}…` : 'Polishing semantic names…'),
  pauseDecompile: 'Pause Decompilation',
  resumeDecompile: 'Resume Decompilation',
  allDoneCount: (count) => `Completed · ${count} ${count === 1 ? 'script' : 'scripts'}`,
  readyCount: (done, total) => `Ready (${done} / ${total})`,
  codeColumnsAria: 'Visible code columns',
  colCSharp: 'C#',
  colAsmShort: 'ASM',
  exportCode: 'Export Code',
  exportingCode: 'Exporting…',
  exportEnabledTitle: (asm) => `Export all decompiled scripts from ${asm} to a folder`,
  exportDisabledTitle: 'Wait until all decompilation tasks complete before exporting',
  assembliesBtn: 'Assemblies',
  assembliesTitle: 'View or change selected assemblies',
  switchPackageBtn: 'Switch Package',
  switchPackageTitle: 'Return home or open another APK / XAPK',
  allDoneToast: 'All decompilation tasks completed. You can now export code.',
  exportedToast: (asm, count, dir) => `Exported ${count} files from ${asm} to ${dir}`,
  scriptLoadError: (msg) => `Failed to load script: ${msg}`,
  openFolder: 'Open Folder',
  exportModalTitle: (asm) => `Export ${asm} Code`,
  exportModalDesc: 'Enter an absolute destination directory path. All decompiled .cs scripts will be written preserving folder structure:',
  cancel: 'Cancel',
  confirmExport: 'Export',
  pickerSubtitlePrefix: 'Upload an Android ARM64 (',
  pickerSubtitleMid: ') ',
  pickerSubtitleOr: ' or ',
  pickerSubtitleSuffix: ' package',
  dropzonePrimary: 'Drag & drop an APK / XAPK here, or select a file below',
  dropzoneSecondary: 'Extracts arm64-v8a/libil2cpp.so & global-metadata.dat · armeabi-v7a / x86 / x86_64 not supported',
  selectPackageBtn: 'Select APK / XAPK',
  enterLocalPathBtn: 'Enter Local Path',
  hideLocalPathBtn: 'Hide Path Input',
  localPathPlaceholder: 'Enter local path to .apk or .xapk file…',
  openBtn: 'Open',
  unpackingMessage: (name) => `Extracting ${name} and analyzing assemblies…`,
  unsupportedArchHeading: 'Unsupported Architecture (Android ARM64 Only)',
  loadFailedHeading: 'Unable to Load Package',
  detectedAbisLabel: (abis) => `Detected ABIs: ${abis.join(', ')}`,
  recentSectionTitle: 'Recent',
  recentPaused: (done, total) => `Paused ${done}/${total}`,
  recentDecompiling: (done, total) => `Decompiling ${done}/${total}`,
  recentDone: 'Completed · Open',
  recentResume: 'Resume Project',
  recentLoaded: 'Loaded',
  selectAssembliesTitle: 'Select Assemblies to Decompile',
  selectAssembliesMeta: (name, profile, count) =>
    `${name} · arm64-v8a${profile ? ` · ${profile}` : ''} · ${count} ${count === 1 ? 'assembly' : 'assemblies'}`,
  backToEditor: 'Back to Editor',
  backToEditorPaused: (done, total) => ` (Paused ${done}/${total})`,
  changePackageBtn: 'Change Package',
  filterAssembliesPlaceholder: 'Filter assemblies…',
  quickGameLogic: 'Game Logic',
  quickSelectAll: 'Select All',
  quickClear: 'Clear',
  gameCodeTag: 'Game',
  scriptCountLabel: (count) => `${count} ${count === 1 ? 'script' : 'scripts'}`,
  selectedSummaryPrefix: '',
  selectedSummaryMid: (scripts) =>
    ` selected (${scripts.toLocaleString()} ${scripts === 1 ? 'script' : 'scripts'}; unselected hidden)`,
  preparingBtn: 'Preparing…',
  restartDecompileBtn: 'Restart Decompilation',
  startDecompileBtn: 'Start Decompiling',
  sidebarFileCount: (count) => `${count} ${count === 1 ? 'file' : 'files'}`,
  sidebarWaiting: 'Waiting for decompiled scripts…',
  sidebarEmpty: 'No scripts generated yet',
  loadingScript: (name) => `Loading ${name}…`,
  defaultScriptName: 'script',
  waitingFirstScript: 'Decompiling… Source code will appear as soon as the first script finishes.',
  refreshingScript: 'Refreshing…',
  paneCSharp: 'C# Source',
  paneArm64: 'ARM64 Assembly',
  copyPane: (label) => `Copy ${label}`,
};

export function getMessages(locale: Locale): Messages {
  return locale === 'en' ? enMessages : zhMessages;
}

export function localizeExtractionError(
  locale: Locale,
  code: string,
  rawMessage: string,
  detectedAbis: string[]
): string {
  if (locale === 'zh') {
    return rawMessage;
  }

  switch (code) {
    case 'UNSUPPORTED_ARCH':
      return detectedAbis.length > 0
        ? `Only [${detectedAbis.join(', ')}] native libraries were found. Khymics currently supports Android ARM64 (arm64-v8a) only. Please choose a package containing arm64-v8a.`
        : 'The extracted libil2cpp.so is not a valid 64-bit ARM64 (AArch64) ELF binary. Khymics currently supports Android ARM64 (arm64-v8a) only.';
    case 'MONO_BACKEND':
      return 'This package uses the Unity Mono scripting backend instead of IL2CPP (libil2cpp.so not found). Khymics only decompiles Android ARM64 Unity IL2CPP packages.';
    case 'NOT_IL2CPP_APK':
      return 'No libil2cpp.so was found inside this package. It may not be a Unity IL2CPP Android package, or native libraries were stripped/externalized.';
    case 'MISSING_METADATA':
      return 'Found arm64-v8a/libil2cpp.so, but global-metadata.dat could not be located inside the package (it may be externalized, encrypted, or renamed).';
    case 'FILE_NOT_FOUND':
      return 'The selected package file could not be found on disk.';
    case 'UNSUPPORTED_PACKAGE_FORMAT':
      return 'Unsupported file format. Please select an Android ARM64 .apk or .xapk package.';
    case 'INVALID_ARCHIVE':
      return 'Unable to read this package. The archive appears corrupted or is not a valid APK / XAPK file.';
    case 'EMPTY_PATH':
      return 'Please select an Android ARM64 .apk or .xapk package first.';
    default:
      return rawMessage;
  }
}
