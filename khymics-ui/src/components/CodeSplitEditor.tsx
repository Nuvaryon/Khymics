import React, { useState } from 'react';
import Editor from '@monaco-editor/react';
import { Check, Copy } from 'lucide-react';
import { getMessages, type Locale } from '../i18n';
import type { ScriptContent } from '../types';

interface CodeSplitEditorProps {
  locale: Locale;
  script: ScriptContent | null;
  loading: boolean;
  loadingFileName?: string;
  showCSharp: boolean;
  showAsm: boolean;
  themeMode: 'dark' | 'light';
}

export const CodeSplitEditor: React.FC<CodeSplitEditorProps> = ({
  locale,
  script,
  loading,
  loadingFileName,
  showCSharp,
  showAsm,
  themeMode,
}) => {
  const t = getMessages(locale);
  const [copiedPane, setCopiedPane] = useState<string | null>(null);

  const monacoTheme = themeMode === 'dark' ? 'khymics-dark' : 'khymics-light';
  const monacoOptions = {
    readOnly: true,
    minimap: { enabled: false },
    fontSize: 13,
    lineHeight: 21,
    fontFamily: "'JetBrains Mono', 'SF Mono', 'Cascadia Code', Menlo, Consolas, monospace",
    scrollBeyondLastLine: false,
    smoothScrolling: true,
    folding: true,
    wordWrap: 'off' as const,
    renderLineHighlight: 'line' as const,
    padding: { top: 12, bottom: 18 },
    automaticLayout: true,
    overviewRulerBorder: false,
    hideCursorInOverviewRuler: true,
  };

  const copyText = async (pane: string, content: string) => {
    await navigator.clipboard.writeText(content);
    setCopiedPane(pane);
    window.setTimeout(() => setCopiedPane((cur) => (cur === pane ? null : cur)), 1400);
  };

  if (loading && !script) {
    return (
      <main className="editor-placeholder">
        <span className="quiet-spinner" />
        <p className="placeholder-text">
          {t.loadingScript(loadingFileName || t.defaultScriptName)}
        </p>
      </main>
    );
  }

  if (!script) {
    return (
      <main className="editor-placeholder">
        <span className="quiet-spinner" />
        <p className="placeholder-text">{t.waitingFirstScript}</p>
      </main>
    );
  }

  const panes: Array<{
    id: 'csharp' | 'asm';
    label: string;
    language: string;
    value: string;
    visible: boolean;
  }> = [
    { id: 'csharp', label: t.paneCSharp, language: 'csharp', value: script.cSharp, visible: showCSharp },
    { id: 'asm', label: t.paneArm64, language: 'arm64', value: script.arm64, visible: showAsm },
  ];

  const activePanes = panes.filter((p) => p.visible);

  return (
    <main className="editor-stage">
      <div className="editor-file-bar">
        <span className="file-bar-path">{script.relativePath}</span>
        {loading && (
          <span className="file-bar-refreshing">
            <span className="quiet-spinner tiny" /> {t.refreshingScript}
          </span>
        )}
      </div>

      <div
        className="split-columns"
        style={{
          gridTemplateColumns: `repeat(${Math.max(1, activePanes.length)}, minmax(0, 1fr))`,
        }}
      >
        {activePanes.map((pane) => (
          <section key={pane.id} className="code-column">
            <div className="column-header">
              <span className="column-title">{pane.label}</span>
              <button
                className="column-copy-btn"
                onClick={() => void copyText(pane.id, pane.value)}
                title={t.copyPane(pane.label)}
              >
                {copiedPane === pane.id ? <Check size={13} /> : <Copy size={13} />}
              </button>
            </div>
            <div className="column-editor">
              <Editor
                height="100%"
                language={pane.language}
                theme={monacoTheme}
                value={pane.value}
                options={monacoOptions}
              />
            </div>
          </section>
        ))}
      </div>
    </main>
  );
};
