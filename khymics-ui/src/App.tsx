import React, { useCallback, useEffect, useRef, useState } from 'react';
import {
  Check,
  FolderDown,
  FolderOpen,
  Globe,
  Layers,
  Moon,
  Pause,
  Play,
  Sun,
} from 'lucide-react';
import {
  fetchScriptContent,
  getUserPreferences,
  getWorkspaceStatus,
  initApiClient,
  listActiveFiles,
  pauseDecompile,
  resumeDecompile,
  saveAssemblyCode,
  saveUserPreferences,
  startDecompile,
  subscribeDecompileEvents,
} from './api';
import {
  getInitialLocale,
  getMessages,
  normalizeLocale,
  saveLocaleToStorage,
  type Locale,
} from './i18n';
import { ensureKhymicsMonacoSetup } from './monacoSetup';
import type {
  DecompileStreamEvent,
  PackageExtractionResult,
  RecentPackageEntry,
  ScriptContent,
  ScriptFileItem,
  WorkspaceStatus,
} from './types';
import { PackagePickerView } from './components/PackagePickerView';
import { AssemblySelectView } from './components/AssemblySelectView';
import { FileTreeSidebar } from './components/FileTreeSidebar';
import { CodeSplitEditor } from './components/CodeSplitEditor';

type AppStage = 'picker' | 'select' | 'editor';

const RECENT_KEY = 'khymics.recentPackages.v2';
const THEME_KEY = 'khymics.theme.v1';

function loadRecent(): RecentPackageEntry[] {
  try {
    const raw = localStorage.getItem(RECENT_KEY);
    return raw ? (JSON.parse(raw) as RecentPackageEntry[]) : [];
  } catch {
    return [];
  }
}

function saveRecent(items: RecentPackageEntry[]): void {
  try {
    localStorage.setItem(RECENT_KEY, JSON.stringify(items.slice(0, 5)));
  } catch {
    // ignore
  }
}

export const App: React.FC = () => {
  const [booted, setBooted] = useState(false);
  const [platform, setPlatform] = useState('darwin');
  const [isDesktop, setIsDesktop] = useState(false);
  const [theme, setTheme] = useState<'dark' | 'light'>(() => {
    const stored = localStorage.getItem(THEME_KEY);
    return stored === 'light' ? 'light' : 'dark';
  });
  const [locale, setLocale] = useState<Locale>(() => getInitialLocale());
  const [langMenuOpen, setLangMenuOpen] = useState(false);
  const langMenuRef = useRef<HTMLDivElement | null>(null);
  const localeRef = useRef<Locale>(locale);

  const [stage, setStage] = useState<AppStage>('picker');
  const [status, setStatus] = useState<WorkspaceStatus | null>(null);
  const [recentPackages, setRecentPackages] = useState<RecentPackageEntry[]>(() => loadRecent());

  // 流式反编译状态（切换页面不中断，列表初始为空、反编译出哪个文件就显示哪个）
  const [starting, setStarting] = useState(false);
  const [activeJobId, setActiveJobId] = useState<string | null>(null);
  const [selectedAssemblies, setSelectedAssemblies] = useState<string[]>([]);
  const [activeAssembly, setActiveAssembly] = useState('');
  const [readyFiles, setReadyFiles] = useState<ScriptFileItem[]>([]);
  const [isDecompiling, setIsDecompiling] = useState(false);
  const [isPaused, setIsPaused] = useState(false);
  const [allDone, setAllDone] = useState(false);
  const [completedCount, setCompletedCount] = useState(0);
  const [totalCount, setTotalCount] = useState(0);
  const [polishingAssembly, setPolishingAssembly] = useState<string | null>(null);

  // 当前打开的脚本内容
  const [activeFileKey, setActiveFileKey] = useState<string | null>(null);
  const [activeFileName, setActiveFileName] = useState<string>('');
  const [activeScript, setActiveScript] = useState<ScriptContent | null>(null);
  const [loadingScript, setLoadingScript] = useState(false);

  // 默认只显示 C#；汇编默认关闭、按需点击打开
  const [showCSharp, setShowCSharp] = useState(true);
  const [showAsm, setShowAsm] = useState(false);

  // 输出当前程序集代码
  const [savingCode, setSavingCode] = useState(false);
  const [browserSaveOpen, setBrowserSaveOpen] = useState(false);
  const [browserSaveDir, setBrowserSaveDir] = useState('');

  // 侧栏宽度拖拽
  const [sidebarWidth, setSidebarWidth] = useState(268);
  const resizingRef = useRef(false);

  const [toast, setToast] = useState<{ message: string; openPath?: string } | null>(null);

  const eventSourceRef = useRef<EventSource | null>(null);
  const activeKeyRef = useRef<string | null>(null);
  const autoOpenedRef = useRef(false);

  const t = getMessages(locale);

  useEffect(() => {
    activeKeyRef.current = activeFileKey;
  }, [activeFileKey]);

  useEffect(() => {
    localeRef.current = locale;
    document.documentElement.lang = locale === 'en' ? 'en' : 'zh-CN';
    document.title = getMessages(locale).docTitle;
    saveLocaleToStorage(locale);
  }, [locale]);

  useEffect(() => {
    document.documentElement.setAttribute('data-theme', theme);
    localStorage.setItem(THEME_KEY, theme);
  }, [theme]);

  useEffect(() => {
    if (!langMenuOpen) return;
    const onPointerDown = (e: MouseEvent) => {
      if (langMenuRef.current && !langMenuRef.current.contains(e.target as Node)) {
        setLangMenuOpen(false);
      }
    };
    const onKeyDown = (e: KeyboardEvent) => {
      if (e.key === 'Escape') setLangMenuOpen(false);
    };
    window.addEventListener('mousedown', onPointerDown);
    window.addEventListener('keydown', onKeyDown);
    return () => {
      window.removeEventListener('mousedown', onPointerDown);
      window.removeEventListener('keydown', onKeyDown);
    };
  }, [langMenuOpen]);

  const handleSelectLocale = useCallback((next: Locale) => {
    setLocale(next);
    setLangMenuOpen(false);
    saveLocaleToStorage(next);
    if (window.khymicsDesktop?.setLocale) {
      void window.khymicsDesktop.setLocale(next).catch(() => {});
    }
    void saveUserPreferences(next).catch(() => {});
  }, []);

  const notify = useCallback((message: string, openPath?: string) => {
    setToast({ message, openPath });
    window.setTimeout(() => {
      setToast((cur) => (cur?.message === message ? null : cur));
    }, openPath ? 5000 : 2800);
  }, []);

  const loadScript = useCallback(
    async (key: string, fileName?: string, silent = false) => {
      setActiveFileKey(key);
      if (fileName) setActiveFileName(fileName);
      if (!silent) setLoadingScript(true);
      try {
        const content = await fetchScriptContent(key);
        if (activeKeyRef.current === key || !activeKeyRef.current) {
          setActiveScript(content);
          setActiveFileName(content.fileName);
        }
      } catch (err) {
        if (!silent) {
          const msgs = getMessages(localeRef.current);
          notify(msgs.scriptLoadError(err instanceof Error ? err.message : String(err)));
        }
      } finally {
        if (!silent) setLoadingScript(false);
      }
    },
    [notify]
  );

  const attachJobStream = useCallback(
    (jobId: string) => {
      eventSourceRef.current?.close();
      eventSourceRef.current = subscribeDecompileEvents(
        jobId,
        (ev: DecompileStreamEvent) => {
          setCompletedCount(ev.completedFiles);
          if (ev.totalFiles > 0) setTotalCount(ev.totalFiles);

          if (ev.type === 'file_ready' && ev.key && ev.assemblyName && ev.relativePath && ev.fileName) {
            const newItem: ScriptFileItem = {
              key: ev.key,
              assemblyName: ev.assemblyName,
              relativePath: ev.relativePath,
              fileName: ev.fileName,
              folderPath: ev.folderPath ?? '',
              typeIndex: ev.typeIndex ?? 0,
              fullName: ev.fullName ?? ev.fileName,
            };
            setReadyFiles((prev) =>
              prev.some((f) => f.key === newItem.key) ? prev : [...prev, newItem]
            );

            // 首个脚本一反编译完成，立刻自动展示 C# 代码
            if (!autoOpenedRef.current && !activeKeyRef.current) {
              autoOpenedRef.current = true;
              void loadScript(newItem.key, newItem.fileName);
            }
          } else if (ev.type === 'paused') {
            setIsPaused(true);
          } else if (ev.type === 'resumed') {
            setIsPaused(false);
          } else if (ev.type === 'assembly_polishing') {
            setPolishingAssembly(ev.assemblyName || '');
          } else if (ev.type === 'assembly_done') {
            setPolishingAssembly(null);
            if (activeKeyRef.current) {
              void loadScript(activeKeyRef.current, undefined, true);
            }
          } else if (ev.type === 'all_done') {
            setIsDecompiling(false);
            setIsPaused(false);
            setAllDone(true);
            setPolishingAssembly(null);
            notify(getMessages(localeRef.current).allDoneToast);
          } else if (ev.type === 'cancelled') {
            setIsDecompiling(false);
            setIsPaused(false);
            setAllDone(false);
            setPolishingAssembly(null);
          } else if (ev.type === 'error') {
            setIsDecompiling(false);
            setIsPaused(false);
            setAllDone(false);
            setPolishingAssembly(null);
            if (ev.message) notify(ev.message);
          }
        },
        () => {
          setIsDecompiling(false);
        }
      );
    },
    [loadScript, notify]
  );

  useEffect(() => {
    ensureKhymicsMonacoSetup();
    void (async () => {
      const cfg = await initApiClient();
      setPlatform(cfg.platform);
      setIsDesktop(cfg.isDesktop);
      // 同步磁盘持久化语言设置（兼容桌面端与浏览器动态端口模式）
      try {
        const prefs = await getUserPreferences();
        if (prefs?.locale) {
          const persisted = normalizeLocale(prefs.locale);
          setLocale(persisted);
          saveLocaleToStorage(persisted);
        }
      } catch {
        // ignore
      }
      try {
        const ws = await getWorkspaceStatus();
        if (ws.loaded) {
          setStatus(ws);
          if (ws.activeJobId && ws.selectedAssemblies.length > 0) {
            const files = await listActiveFiles();
            setActiveJobId(ws.activeJobId);
            setSelectedAssemblies(ws.selectedAssemblies);
            setActiveAssembly(ws.selectedAssemblies[0]);
            setReadyFiles(files);
            setCompletedCount(ws.completedFiles);
            setTotalCount(ws.totalFiles);
            setIsDecompiling(ws.isDecompiling);
            setIsPaused(ws.isPaused);
            setAllDone(ws.allDone);
            setStage('editor');
            if (ws.isDecompiling) {
              attachJobStream(ws.activeJobId);
            }
            if (files.length > 0) {
              autoOpenedRef.current = true;
              void loadScript(files[0].key, files[0].fileName);
            }
          } else {
            setStage('select');
          }
        }
      } catch {
        // 初次启动未加载包
      } finally {
        setBooted(true);
      }
    })();

    return () => {
      eventSourceRef.current?.close();
    };
  }, [attachJobStream, loadScript]);

  useEffect(() => {
    const onMove = (e: MouseEvent) => {
      if (!resizingRef.current) return;
      setSidebarWidth(Math.max(210, Math.min(440, e.clientX)));
    };
    const onUp = () => {
      resizingRef.current = false;
      document.body.style.cursor = '';
    };
    window.addEventListener('mousemove', onMove);
    window.addEventListener('mouseup', onUp);
    return () => {
      window.removeEventListener('mousemove', onMove);
      window.removeEventListener('mouseup', onUp);
    };
  }, []);

  const handlePackageLoaded = (
    extraction: PackageExtractionResult,
    ws: WorkspaceStatus,
    filePath?: string
  ) => {
    eventSourceRef.current?.close();
    setStatus(ws);
    setActiveJobId(ws.activeJobId);
    setIsDecompiling(ws.isDecompiling);
    setIsPaused(ws.isPaused);
    setAllDone(ws.allDone);
    setSelectedAssemblies(ws.selectedAssemblies);
    setReadyFiles([]);
    setActiveFileKey(null);
    setActiveScript(null);
    setCompletedCount(ws.completedFiles);
    setTotalCount(ws.totalFiles);
    autoOpenedRef.current = false;

    if (filePath) {
      const entry: RecentPackageEntry = {
        filePath,
        fileName: extraction.packageFileName,
        appName: extraction.appName || extraction.packageFileName,
        unityVersion: extraction.unityVersion,
      };
      const next = [entry, ...recentPackages.filter((r) => r.filePath !== filePath)].slice(0, 5);
      setRecentPackages(next);
      saveRecent(next);
    }

    setStage('select');
  };

  const handleResumeCurrentProject = () => {
    if (!status?.loaded) return;
    if (activeJobId && selectedAssemblies.length > 0) {
      setStage('editor');
    } else {
      setStage('select');
    }
  };

  const handleStartDecompile = async (assemblies: string[]) => {
    setStarting(true);
    try {
      const resp = await startDecompile(assemblies);
      setActiveJobId(resp.jobId);
      setSelectedAssemblies(resp.assemblies);
      setActiveAssembly(resp.assemblies[0] || '');
      // 列表初始为空，反编译出哪个文件就动态显示哪个
      setReadyFiles([]);
      setCompletedCount(0);
      setTotalCount(resp.totalFiles);
      setActiveFileKey(null);
      setActiveScript(null);
      setPolishingAssembly(null);
      setAllDone(false);
      setIsPaused(false);
      setIsDecompiling(true);
      autoOpenedRef.current = false;
      setStage('editor');
      attachJobStream(resp.jobId);
    } catch (err) {
      notify(err instanceof Error ? err.message : String(err));
    } finally {
      setStarting(false);
    }
  };

  const handleTogglePause = async () => {
    if (!isDecompiling || allDone) return;
    if (isPaused) {
      await resumeDecompile();
      setIsPaused(false);
    } else {
      await pauseDecompile();
      setIsPaused(true);
    }
  };

  const toggleColumn = (which: 'csharp' | 'asm') => {
    const nextC = which === 'csharp' ? !showCSharp : showCSharp;
    const nextA = which === 'asm' ? !showAsm : showAsm;
    if (!nextC && !nextA) return;
    setShowCSharp(nextC);
    setShowAsm(nextA);
  };

  const doSaveAssemblyToDir = async (dir: string) => {
    if (!activeAssembly || !dir.trim()) return;
    setSavingCode(true);
    try {
      const res = await saveAssemblyCode(activeAssembly, dir.trim());
      notify(
        getMessages(localeRef.current).exportedToast(
          res.assemblyName,
          res.copiedFiles,
          res.outputDirectory
        ),
        res.outputDirectory
      );
      setBrowserSaveOpen(false);
    } catch (err) {
      notify(err instanceof Error ? err.message : String(err));
    } finally {
      setSavingCode(false);
    }
  };

  const handleExportCurrentAssembly = async () => {
    if (!activeAssembly || !allDone || isDecompiling) return;
    if (window.khymicsDesktop) {
      const picked = await window.khymicsDesktop.pickOutputDir();
      if (picked) {
        await doSaveAssemblyToDir(picked);
      }
      return;
    }
    setBrowserSaveOpen(true);
  };

  const hasActiveJob = Boolean(activeJobId && selectedAssemblies.length > 0);
  const canExportCode = allDone && !isDecompiling && !savingCode && completedCount > 0;
  const isMacDesktop = isDesktop && platform === 'darwin';
  const progressPercent =
    totalCount > 0 ? Math.min(100, Math.round((completedCount / totalCount) * 100)) : 0;

  if (!booted) {
    return (
      <div className="boot-view">
        <span className="quiet-spinner" />
      </div>
    );
  }

  return (
    <div className={`app-shell ${isMacDesktop ? 'is-mac-desktop' : ''}`}>
      <header className="topbar">
        <div className="topbar-left">
          {/* 点击图标返回主界面，但不中断当前正在运行的反编译任务 */}
          <div className="brand-mark" onClick={() => setStage('picker')} title={t.backToHome}>
            <img src="./khymics-icon.png" alt="Khymics" className="brand-icon" />
            <span className="brand-name">Khymics</span>
          </div>

          {stage === 'editor' && status?.package && (
            <span className="topbar-meta">
              {status.package.appName || status.package.packageFileName}
            </span>
          )}

          {stage === 'editor' && (
            <div className="progress-inline">
              {isDecompiling ? (
                <>
                  {!isPaused && <span className="quiet-spinner tiny" />}
                  <span>
                    {isPaused
                      ? t.pausedProgress(completedCount, totalCount, progressPercent)
                      : polishingAssembly !== null
                      ? t.polishingAssembly(polishingAssembly || null)
                      : t.decompilingProgress(completedCount, totalCount, progressPercent)}
                  </span>
                  <button
                    className={`inline-pause-btn ${isPaused ? 'is-paused' : ''}`}
                    onClick={handleTogglePause}
                    title={isPaused ? t.resumeDecompile : t.pauseDecompile}
                  >
                    {isPaused ? <Play size={11} /> : <Pause size={11} />}
                  </button>
                </>
              ) : allDone ? (
                <span className="progress-done-label">{t.allDoneCount(completedCount)}</span>
              ) : (
                <span className="progress-done-label">
                  {t.readyCount(completedCount, totalCount)}
                </span>
              )}
            </div>
          )}
        </div>

        <div className="topbar-right">
          {stage === 'editor' && (
            <>
              <div className="column-toggle-group" role="group" aria-label={t.codeColumnsAria}>
                <button
                  className={showCSharp ? 'is-on' : ''}
                  onClick={() => toggleColumn('csharp')}
                >
                  {t.colCSharp}
                </button>
                <button
                  className={showAsm ? 'is-on' : ''}
                  onClick={() => toggleColumn('asm')}
                >
                  {t.colAsmShort}
                </button>
              </div>

              <button
                className="btn-topbar-accent"
                disabled={!canExportCode}
                onClick={handleExportCurrentAssembly}
                title={
                  canExportCode ? t.exportEnabledTitle(activeAssembly) : t.exportDisabledTitle
                }
              >
                <FolderDown size={14} />
                <span>{savingCode ? t.exportingCode : t.exportCode}</span>
              </button>

              {/* 切换到程序集页时不再终止后台反编译，可随时返回 */}
              <button
                className="btn-topbar-ghost"
                onClick={() => setStage('select')}
                title={t.assembliesTitle}
              >
                <Layers size={14} />
                <span>{t.assembliesBtn}</span>
              </button>

              <button
                className="btn-topbar-ghost"
                onClick={() => setStage('picker')}
                title={t.switchPackageTitle}
              >
                <FolderOpen size={14} />
                <span>{t.switchPackageBtn}</span>
              </button>
            </>
          )}

          <div className="lang-switcher" ref={langMenuRef}>
            <button
              className={`btn-icon-quiet ${langMenuOpen ? 'is-active' : ''}`}
              onClick={() => setLangMenuOpen((v) => !v)}
              title={t.switchLanguage}
              aria-label={t.switchLanguage}
              aria-expanded={langMenuOpen}
              aria-haspopup="menu"
            >
              <Globe size={15} strokeWidth={1.75} />
            </button>

            {langMenuOpen && (
              <div className="lang-popover" role="menu">
                <button
                  type="button"
                  role="menuitemradio"
                  aria-checked={locale === 'zh'}
                  className={`lang-option ${locale === 'zh' ? 'is-selected' : ''}`}
                  onClick={() => handleSelectLocale('zh')}
                >
                  <span>中文</span>
                  {locale === 'zh' && <Check size={13} className="lang-check" />}
                </button>
                <button
                  type="button"
                  role="menuitemradio"
                  aria-checked={locale === 'en'}
                  className={`lang-option ${locale === 'en' ? 'is-selected' : ''}`}
                  onClick={() => handleSelectLocale('en')}
                >
                  <span>English</span>
                  {locale === 'en' && <Check size={13} className="lang-check" />}
                </button>
              </div>
            )}
          </div>

          <button
            className="btn-icon-quiet"
            onClick={() => setTheme((cur) => (cur === 'dark' ? 'light' : 'dark'))}
            title={theme === 'dark' ? t.switchToLight : t.switchToDark}
          >
            {theme === 'dark' ? <Sun size={15} /> : <Moon size={15} />}
          </button>
        </div>
      </header>

      {stage === 'editor' && isDecompiling && (
        <div className="hairline-progress">
          <div className="hairline-progress-fill" style={{ width: `${Math.max(4, progressPercent)}%` }} />
        </div>
      )}

      {stage === 'picker' && (
        <PackagePickerView
          locale={locale}
          recentPackages={recentPackages}
          activePackagePath={status?.packagePath ?? null}
          hasActiveJob={hasActiveJob}
          isDecompiling={isDecompiling}
          isPaused={isPaused}
          allDone={allDone}
          completedCount={completedCount}
          totalCount={totalCount}
          onResumeCurrentProject={handleResumeCurrentProject}
          onLoaded={handlePackageLoaded}
        />
      )}

      {stage === 'select' && status && (
        <AssemblySelectView
          locale={locale}
          status={status}
          starting={starting}
          hasActiveJob={hasActiveJob}
          isDecompiling={isDecompiling}
          isPaused={isPaused}
          completedCount={completedCount}
          totalCount={totalCount}
          currentSelectedAssemblies={selectedAssemblies}
          onStart={(asms) => void handleStartDecompile(asms)}
          onBackToEditor={() => setStage('editor')}
          onChangePackage={() => setStage('picker')}
        />
      )}

      {stage === 'editor' && (
        <div className="workspace-body">
          <div style={{ width: sidebarWidth, flexShrink: 0, height: '100%' }}>
            <FileTreeSidebar
              locale={locale}
              selectedAssemblies={selectedAssemblies}
              activeAssembly={activeAssembly}
              readyFiles={readyFiles}
              activeFileKey={activeFileKey}
              isDecompiling={isDecompiling}
              onSelectAssembly={(asm) => {
                setActiveAssembly(asm);
                const firstInAsm = readyFiles.find((f) => f.assemblyName === asm);
                if (firstInAsm) {
                  void loadScript(firstInAsm.key, firstInAsm.fileName);
                } else {
                  setActiveFileKey(null);
                  setActiveScript(null);
                }
              }}
              onSelectFile={(file) => void loadScript(file.key, file.fileName)}
            />
          </div>

          <div
            className="resizer-handle"
            onMouseDown={() => {
              resizingRef.current = true;
              document.body.style.cursor = 'col-resize';
            }}
          />

          <CodeSplitEditor
            locale={locale}
            script={activeScript}
            loading={loadingScript}
            loadingFileName={activeFileName}
            showCSharp={showCSharp}
            showAsm={showAsm}
            themeMode={theme}
          />
        </div>
      )}

      {browserSaveOpen && (
        <div className="quiet-modal-backdrop" onClick={() => setBrowserSaveOpen(false)}>
          <form
            className="quiet-modal"
            onClick={(e) => e.stopPropagation()}
            onSubmit={(e) => {
              e.preventDefault();
              void doSaveAssemblyToDir(browserSaveDir);
            }}
          >
            <h3>{t.exportModalTitle(activeAssembly)}</h3>
            <p>{t.exportModalDesc}</p>
            <input
              type="text"
              className="clean-input"
              placeholder="/Users/you/Desktop/OutputCode"
              value={browserSaveDir}
              onChange={(e) => setBrowserSaveDir(e.target.value)}
              autoFocus
            />
            <div className="quiet-modal-actions">
              <button type="button" className="btn-ghost" onClick={() => setBrowserSaveOpen(false)}>
                {t.cancel}
              </button>
              <button type="submit" className="btn-primary" disabled={!browserSaveDir.trim() || savingCode}>
                {t.confirmExport}
              </button>
            </div>
          </form>
        </div>
      )}

      {toast && (
        <div className="quiet-toast">
          <span>{toast.message}</span>
          {toast.openPath && window.khymicsDesktop && (
            <button
              className="toast-open-btn"
              onClick={() => void window.khymicsDesktop?.openPath(toast.openPath!)}
            >
              {t.openFolder}
            </button>
          )}
        </div>
      )}
    </div>
  );
};
