import React, { useRef, useState } from 'react';
import { AlertCircle, ArrowUpRight, FolderOpen, Upload } from 'lucide-react';
import { ApiError, openPackageByPath, uploadPackageFile } from '../api';
import { getMessages, localizeExtractionError, type Locale } from '../i18n';
import type { PackageExtractionResult, RecentPackageEntry, WorkspaceStatus } from '../types';

interface PackagePickerViewProps {
  locale: Locale;
  recentPackages: RecentPackageEntry[];
  activePackagePath: string | null;
  hasActiveJob: boolean;
  isDecompiling: boolean;
  isPaused: boolean;
  allDone: boolean;
  completedCount: number;
  totalCount: number;
  onResumeCurrentProject: () => void;
  onLoaded: (extraction: PackageExtractionResult, status: WorkspaceStatus, filePath?: string) => void;
}

function samePath(a: string | null | undefined, b: string | null | undefined): boolean {
  if (!a || !b) return false;
  return a.replace(/\\/g, '/').toLowerCase() === b.replace(/\\/g, '/').toLowerCase();
}

export const PackagePickerView: React.FC<PackagePickerViewProps> = ({
  locale,
  recentPackages,
  activePackagePath,
  hasActiveJob,
  isDecompiling,
  isPaused,
  allDone,
  completedCount,
  totalCount,
  onResumeCurrentProject,
  onLoaded,
}) => {
  const t = getMessages(locale);
  const [dragging, setDragging] = useState(false);
  const [loading, setLoading] = useState(false);
  const [loadingPackageName, setLoadingPackageName] = useState('');
  const [manualPath, setManualPath] = useState('');
  const [showPathInput, setShowPathInput] = useState(false);
  const [errorState, setErrorState] = useState<{
    code: string;
    message: string;
    detectedAbis: string[];
  } | null>(null);
  const inputRef = useRef<HTMLInputElement | null>(null);

  const openPath = async (filePath: string) => {
    const clean = filePath.trim();
    if (!clean || loading) return;

    // 若所选安装包正是当前已在会话中的项目，直接恢复进入（正在反编译则直接回到代码页，否则回到选程序集页）
    if (samePath(clean, activePackagePath)) {
      onResumeCurrentProject();
      return;
    }

    const name = clean.split(/[/\\]/).pop() || clean;
    setLoading(true);
    setErrorState(null);
    setLoadingPackageName(name);
    try {
      const { extraction, status } = await openPackageByPath(clean);
      onLoaded(extraction, status, clean);
    } catch (err) {
      if (err instanceof ApiError) {
        setErrorState({
          code: err.code,
          message: err.message,
          detectedAbis: err.extraction?.detectedAbis ?? [],
        });
      } else {
        setErrorState({
          code: 'ERROR',
          message: err instanceof Error ? err.message : String(err),
          detectedAbis: [],
        });
      }
    } finally {
      setLoading(false);
    }
  };

  const openFile = async (file: File) => {
    if (loading) return;
    if (window.khymicsDesktop) {
      const nativePath = window.khymicsDesktop.getDroppedFilePath(file);
      if (nativePath) {
        await openPath(nativePath);
        return;
      }
    }
    setLoading(true);
    setErrorState(null);
    setLoadingPackageName(file.name);
    try {
      const { extraction, status } = await uploadPackageFile(file);
      onLoaded(extraction, status);
    } catch (err) {
      if (err instanceof ApiError) {
        setErrorState({
          code: err.code,
          message: err.message,
          detectedAbis: err.extraction?.detectedAbis ?? [],
        });
      } else {
        setErrorState({
          code: 'ERROR',
          message: err instanceof Error ? err.message : String(err),
          detectedAbis: [],
        });
      }
    } finally {
      setLoading(false);
    }
  };

  const pickFile = async () => {
    if (window.khymicsDesktop) {
      const picked = await window.khymicsDesktop.pickPackage();
      if (picked) await openPath(picked);
      return;
    }
    inputRef.current?.click();
  };

  return (
    <div className="center-stage">
      <div className="picker-shell">
        <div className="picker-brand">
          <img src="./khymics-icon.png" alt="Khymics" className="picker-logo" />
          <h1 className="picker-title">Khymics - Il2Cpp Decompiler</h1>
          <p className="picker-subtitle">
            {t.pickerSubtitlePrefix}
            <code>arm64-v8a</code>
            {t.pickerSubtitleMid}
            <code>.apk</code>
            {t.pickerSubtitleOr}
            <code>.xapk</code>
            {t.pickerSubtitleSuffix}
          </p>
        </div>

        <div
          className={`minimal-dropzone ${dragging ? 'is-dragging' : ''}`}
          onDragOver={(e) => {
            e.preventDefault();
            if (!loading) setDragging(true);
          }}
          onDragLeave={() => setDragging(false)}
          onDrop={(e) => {
            e.preventDefault();
            setDragging(false);
            const f = e.dataTransfer.files?.[0];
            if (f) void openFile(f);
          }}
        >
          <input
            ref={inputRef}
            type="file"
            accept=".apk,.xapk,.apks"
            style={{ display: 'none' }}
            onChange={(e) => {
              const f = e.target.files?.[0];
              if (f) void openFile(f);
              e.target.value = '';
            }}
          />

          {loading ? (
            <div className="minimal-loading">
              <span className="quiet-spinner" />
              <span>{t.unpackingMessage(loadingPackageName)}</span>
            </div>
          ) : (
            <>
              <div className="dropzone-icon-muted">
                <Upload size={22} strokeWidth={1.6} />
              </div>
              <div className="dropzone-copy">
                <p className="dropzone-primary">{t.dropzonePrimary}</p>
                <p className="dropzone-secondary">{t.dropzoneSecondary}</p>
              </div>
              <div className="dropzone-btn-row">
                <button className="btn-primary" onClick={pickFile}>
                  <FolderOpen size={15} />
                  <span>{t.selectPackageBtn}</span>
                </button>
                <button
                  className="btn-subtle"
                  onClick={() => setShowPathInput((v) => !v)}
                >
                  {showPathInput ? t.hideLocalPathBtn : t.enterLocalPathBtn}
                </button>
              </div>

              {showPathInput && (
                <form
                  className="inline-path-form"
                  onSubmit={(e) => {
                    e.preventDefault();
                    void openPath(manualPath);
                  }}
                >
                  <input
                    type="text"
                    className="clean-input"
                    placeholder={t.localPathPlaceholder}
                    value={manualPath}
                    onChange={(e) => setManualPath(e.target.value)}
                  />
                  <button type="submit" className="btn-subtle" disabled={!manualPath.trim()}>
                    {t.openBtn}
                  </button>
                </form>
              )}
            </>
          )}
        </div>

        {errorState && (
          <div className="quiet-alert">
            <AlertCircle size={16} className="alert-icon" />
            <div className="alert-content">
              <div className="alert-heading">
                {errorState.code === 'UNSUPPORTED_ARCH'
                  ? t.unsupportedArchHeading
                  : t.loadFailedHeading}
              </div>
              <p className="alert-text">
                {localizeExtractionError(
                  locale,
                  errorState.code,
                  errorState.message,
                  errorState.detectedAbis
                )}
              </p>
              {errorState.detectedAbis.length > 0 && (
                <div className="alert-abis">
                  {t.detectedAbisLabel(errorState.detectedAbis)}
                </div>
              )}
            </div>
          </div>
        )}

        {recentPackages.length > 0 && !loading && (
          <div className="recent-section">
            <div className="section-kicker">{t.recentSectionTitle}</div>
            <div className="recent-rows">
              {recentPackages.map((item) => {
                const isCurrent = samePath(item.filePath, activePackagePath);
                const statusBadge = isCurrent
                  ? isPaused
                    ? t.recentPaused(completedCount, totalCount)
                    : isDecompiling
                    ? t.recentDecompiling(completedCount, totalCount)
                    : allDone
                    ? t.recentDone
                    : hasActiveJob
                    ? t.recentResume
                    : t.recentLoaded
                  : null;

                return (
                  <button
                    key={item.filePath}
                    className={`recent-row ${isCurrent ? 'is-current' : ''}`}
                    onClick={() => void openPath(item.filePath)}
                  >
                    <div className="recent-row-left">
                      <div className="recent-name-row">
                        <span className="recent-name">{item.appName || item.fileName}</span>
                        {statusBadge && (
                          <span className={`recent-status-pill ${isDecompiling ? 'is-live' : ''}`}>
                            {statusBadge}
                          </span>
                        )}
                      </div>
                      <span className="recent-path">{item.filePath}</span>
                    </div>
                    <ArrowUpRight size={14} className="recent-arrow" />
                  </button>
                );
              })}
            </div>
          </div>
        )}
      </div>
    </div>
  );
};
