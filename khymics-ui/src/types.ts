export interface PackageExtractionResult {
  success: boolean;
  errorCode: string | null;
  errorMessage: string | null;
  packageFileName: string;
  packageFormat: string;
  appName: string | null;
  packageId: string | null;
  appVersion: string | null;
  unityVersion: string | null;
  detectedAbis: string[];
  selectedAbi: string | null;
  ignoredAbis: string[];
  libIl2CppPath: string | null;
  libIl2CppSize: number;
  metadataPath: string | null;
  metadataSize: number;
  metadataVersion: number | null;
  elfMachine: string | null;
  elapsedMs: number;
  warningMessage: string | null;
}

export interface AssemblySummary {
  index: number;
  name: string;
  scriptCount: number;
  methodCount: number;
  isRecommended: boolean;
}

export interface WorkspaceStatus {
  loaded: boolean;
  sessionId: string | null;
  packagePath: string | null;
  package: PackageExtractionResult | null;
  metadataVersion: number;
  assemblyCount: number;
  typeCount: number;
  methodCount: number;
  profileSummary: string | null;
  assemblies: AssemblySummary[];
  activeJobId: string | null;
  selectedAssemblies: string[];
  isDecompiling: boolean;
  isPaused: boolean;
  allDone: boolean;
  completedFiles: number;
  totalFiles: number;
}

export interface ScriptFileItem {
  key: string;
  assemblyName: string;
  relativePath: string;
  fileName: string;
  folderPath: string;
  typeIndex: number;
  fullName: string;
}

export interface StartDecompileResponse {
  jobId: string;
  assemblies: string[];
  totalFiles: number;
}

export interface ScriptContent {
  key: string;
  assemblyName: string;
  relativePath: string;
  fileName: string;
  fullName: string;
  cSharp: string;
  arm64: string;
}

export interface DecompileStreamEvent {
  type:
    | 'file_ready'
    | 'paused'
    | 'resumed'
    | 'assembly_polishing'
    | 'assembly_done'
    | 'all_done'
    | 'cancelled'
    | 'error';
  jobId: string;
  assemblyName: string | null;
  key: string | null;
  relativePath: string | null;
  fileName: string | null;
  folderPath: string | null;
  typeIndex: number | null;
  fullName: string | null;
  completedFiles: number;
  totalFiles: number;
  message: string | null;
}

export interface SaveAssemblyCodeResponse {
  assemblyName: string;
  outputDirectory: string;
  copiedFiles: number;
}

export interface DesktopBridge {
  getConfig: () => Promise<{ apiBaseUrl: string; platform: string; isDesktop: boolean; locale?: string }>;
  getLocaleSync?: () => string;
  setLocale?: (locale: string) => Promise<string>;
  pickPackage: () => Promise<string | null>;
  pickOutputDir: () => Promise<string | null>;
  saveFile: (defaultName: string, content: string) => Promise<string | null>;
  openPath: (targetPath: string) => Promise<boolean>;
  getDroppedFilePath: (file: File) => string;
}

declare global {
  interface Window {
    khymicsDesktop?: DesktopBridge;
  }
}

export interface RecentPackageEntry {
  filePath: string;
  fileName: string;
  appName: string;
  unityVersion: string | null;
}
