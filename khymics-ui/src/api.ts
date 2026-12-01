import type {
  DecompileStreamEvent,
  PackageExtractionResult,
  SaveAssemblyCodeResponse,
  ScriptContent,
  ScriptFileItem,
  StartDecompileResponse,
  WorkspaceStatus,
} from './types';

let apiBase = '';
let desktopPlatform = 'darwin';
let isDesktopApp = false;

export async function initApiClient(): Promise<{
  apiBase: string;
  platform: string;
  isDesktop: boolean;
}> {
  if (window.khymicsDesktop) {
    const cfg = await window.khymicsDesktop.getConfig();
    apiBase = cfg.apiBaseUrl.replace(/\/$/, '');
    desktopPlatform = cfg.platform;
    isDesktopApp = cfg.isDesktop;
  } else {
    const params = new URLSearchParams(window.location.search);
    apiBase = (params.get('api') || '').replace(/\/$/, '');
    desktopPlatform = navigator.platform.toLowerCase().includes('win') ? 'win32' : 'darwin';
    isDesktopApp = false;
  }
  return { apiBase, platform: desktopPlatform, isDesktop: isDesktopApp };
}

export class ApiError extends Error {
  code: string;
  extraction?: PackageExtractionResult;

  constructor(message: string, code = 'API_ERROR', extraction?: PackageExtractionResult) {
    super(message);
    this.code = code;
    this.extraction = extraction;
  }
}

async function requestJson<T>(path: string, init?: RequestInit): Promise<T> {
  const res = await fetch(`${apiBase}${path}`, init);
  const text = await res.text();
  let data: unknown = null;
  if (text) {
    try {
      data = JSON.parse(text);
    } catch {
      data = { errorMessage: text };
    }
  }
  if (!res.ok) {
    const errObj = (data ?? {}) as {
      errorMessage?: string;
      detail?: string;
      title?: string;
      errorCode?: string;
      extraction?: PackageExtractionResult;
    };
    throw new ApiError(
      errObj.errorMessage || errObj.detail || errObj.title || `HTTP ${res.status}`,
      errObj.errorCode || `HTTP_${res.status}`,
      errObj.extraction
    );
  }
  return data as T;
}

export function getWorkspaceStatus(): Promise<WorkspaceStatus> {
  return requestJson<WorkspaceStatus>('/api/workspace/status');
}

export function getUserPreferences(): Promise<{ locale: string }> {
  return requestJson<{ locale: string }>('/api/preferences');
}

export function saveUserPreferences(locale: string): Promise<{ locale: string }> {
  return requestJson<{ locale: string }>('/api/preferences', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ locale }),
  });
}

export function openPackageByPath(
  filePath: string
): Promise<{ extraction: PackageExtractionResult; status: WorkspaceStatus }> {
  return requestJson('/api/workspace/open-package', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ filePath }),
  });
}

export function uploadPackageFile(
  file: File
): Promise<{ extraction: PackageExtractionResult; status: WorkspaceStatus }> {
  const form = new FormData();
  form.append('file', file, file.name);
  return requestJson('/api/workspace/upload-package', {
    method: 'POST',
    body: form,
  });
}

export function startDecompile(assemblies: string[]): Promise<StartDecompileResponse> {
  return requestJson<StartDecompileResponse>('/api/decompile/start', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ assemblies }),
  });
}

export function pauseDecompile(): Promise<{ paused: boolean }> {
  return requestJson('/api/decompile/pause', { method: 'POST' });
}

export function resumeDecompile(): Promise<{ resumed: boolean }> {
  return requestJson('/api/decompile/resume', { method: 'POST' });
}

export function cancelDecompile(): Promise<{ cancelled: boolean }> {
  return requestJson('/api/decompile/cancel', { method: 'POST' });
}

export function listActiveFiles(): Promise<ScriptFileItem[]> {
  return requestJson<ScriptFileItem[]>('/api/decompile/files');
}

export function fetchScriptContent(key: string): Promise<ScriptContent> {
  return requestJson<ScriptContent>(`/api/decompile/file?key=${encodeURIComponent(key)}`);
}

export function saveAssemblyCode(
  assemblyName: string,
  outputDirectory: string
): Promise<SaveAssemblyCodeResponse> {
  return requestJson<SaveAssemblyCodeResponse>('/api/decompile/save-assembly', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ assemblyName, outputDirectory }),
  });
}

export function subscribeDecompileEvents(
  jobId: string,
  onEvent: (ev: DecompileStreamEvent) => void,
  onClosed?: () => void
): EventSource {
  const source = new EventSource(`${apiBase}/api/decompile/${encodeURIComponent(jobId)}/events`);
  source.onmessage = (ev) => {
    try {
      const parsed = JSON.parse(ev.data) as DecompileStreamEvent;
      onEvent(parsed);
      if (parsed.type === 'all_done' || parsed.type === 'cancelled' || parsed.type === 'error') {
        source.close();
        onClosed?.();
      }
    } catch {
      // ignore
    }
  };
  source.onerror = () => {
    source.close();
    onClosed?.();
  };
  return source;
}
