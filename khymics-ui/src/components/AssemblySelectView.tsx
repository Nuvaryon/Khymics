import React, { useMemo, useState } from 'react';
import { ArrowLeft, Check, Play } from 'lucide-react';
import { getMessages, type Locale } from '../i18n';
import type { AssemblySummary, WorkspaceStatus } from '../types';

interface AssemblySelectViewProps {
  locale: Locale;
  status: WorkspaceStatus;
  starting: boolean;
  hasActiveJob: boolean;
  isDecompiling: boolean;
  isPaused: boolean;
  completedCount: number;
  totalCount: number;
  currentSelectedAssemblies: string[];
  onStart: (selectedAssemblies: string[]) => void;
  onBackToEditor: () => void;
  onChangePackage: () => void;
}

export const AssemblySelectView: React.FC<AssemblySelectViewProps> = ({
  locale,
  status,
  starting,
  hasActiveJob,
  isDecompiling,
  isPaused,
  completedCount,
  totalCount,
  currentSelectedAssemblies,
  onStart,
  onBackToEditor,
  onChangePackage,
}) => {
  const t = getMessages(locale);
  const [selected, setSelected] = useState<Set<string>>(() => {
    if (currentSelectedAssemblies.length > 0) {
      return new Set(currentSelectedAssemblies);
    }
    const initial = status.assemblies
      .filter((a) => a.name.toLowerCase() === 'assembly-csharp.dll')
      .map((a) => a.name);
    if (initial.length === 0 && status.assemblies.length > 0) {
      initial.push(status.assemblies[0].name);
    }
    return new Set(initial);
  });
  const [filter, setFilter] = useState('');

  const filtered = useMemo(() => {
    const q = filter.trim().toLowerCase();
    if (!q) return status.assemblies;
    return status.assemblies.filter((a) => a.name.toLowerCase().includes(q));
  }, [status.assemblies, filter]);

  const toggle = (name: string) => {
    setSelected((prev) => {
      const next = new Set(prev);
      if (next.has(name)) next.delete(name);
      else next.add(name);
      return next;
    });
  };

  const selectedScripts = useMemo(() => {
    let total = 0;
    for (const a of status.assemblies) {
      if (selected.has(a.name)) total += a.scriptCount;
    }
    return total;
  }, [status.assemblies, selected]);

  return (
    <div className="center-stage">
      <div className="assembly-select-card">
        <div className="select-header">
          <div>
            <h2 className="select-title">{t.selectAssembliesTitle}</h2>
            <p className="select-meta">
              {t.selectAssembliesMeta(
                status.package?.appName || status.package?.packageFileName || '',
                status.profileSummary || '',
                status.assemblies.length
              )}
            </p>
          </div>
          <div className="select-header-actions">
            {hasActiveJob && (
              <button className="btn-subtle small" onClick={onBackToEditor} disabled={starting}>
                <ArrowLeft size={13} />
                <span>
                  {t.backToEditor}
                  {isPaused
                    ? t.backToEditorPaused(completedCount, totalCount)
                    : isDecompiling
                    ? ` (${completedCount}/${totalCount})`
                    : ''}
                </span>
              </button>
            )}
            <button className="btn-ghost" onClick={onChangePackage} disabled={starting}>
              {t.changePackageBtn}
            </button>
          </div>
        </div>

        {status.package?.warningMessage && (
          <div className="select-note">{status.package.warningMessage}</div>
        )}

        <div className="select-toolbar">
          <input
            type="text"
            className="clean-input"
            placeholder={t.filterAssembliesPlaceholder}
            value={filter}
            onChange={(e) => setFilter(e.target.value)}
          />
          <div className="select-quick-group">
            <button
              type="button"
              className="btn-ghost"
              onClick={() =>
                setSelected(new Set(status.assemblies.filter((a) => a.isRecommended).map((a) => a.name)))
              }
            >
              {t.quickGameLogic}
            </button>
            <button
              type="button"
              className="btn-ghost"
              onClick={() => setSelected(new Set(status.assemblies.map((a) => a.name)))}
            >
              {t.quickSelectAll}
            </button>
            <button type="button" className="btn-ghost" onClick={() => setSelected(new Set())}>
              {t.quickClear}
            </button>
          </div>
        </div>

        <div className="assembly-list">
          {filtered.map((asm: AssemblySummary) => {
            const isChecked = selected.has(asm.name);
            return (
              <div
                key={asm.name}
                className={`assembly-item ${isChecked ? 'is-checked' : ''}`}
                onClick={() => toggle(asm.name)}
              >
                <span className={`minimal-checkbox ${isChecked ? 'checked' : ''}`}>
                  {isChecked && <Check size={12} strokeWidth={2.6} />}
                </span>
                <span className="assembly-item-name">{asm.name}</span>
                {asm.isRecommended && <span className="assembly-hint-tag">{t.gameCodeTag}</span>}
                <span className="assembly-item-count">{t.scriptCountLabel(asm.scriptCount)}</span>
              </div>
            );
          })}
        </div>

        <div className="select-footer">
          <span className="select-summary">
            {t.selectedSummaryPrefix}
            <strong>{selected.size}</strong>
            {t.selectedSummaryMid(selectedScripts)}
          </span>
          <button
            className="btn-primary"
            disabled={selected.size === 0 || starting}
            onClick={() => onStart(Array.from(selected))}
          >
            {starting ? (
              <>
                <span className="quiet-spinner tiny" />
                <span>{t.preparingBtn}</span>
              </>
            ) : (
              <>
                <Play size={14} />
                <span>{hasActiveJob ? t.restartDecompileBtn : t.startDecompileBtn}</span>
              </>
            )}
          </button>
        </div>
      </div>
    </div>
  );
};
