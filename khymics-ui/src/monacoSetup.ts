import { loader } from '@monaco-editor/react';
import * as monaco from 'monaco-editor';
import editorWorker from 'monaco-editor/esm/vs/editor/editor.worker?worker';

(self as unknown as { MonacoEnvironment: unknown }).MonacoEnvironment = {
  getWorker() {
    return new editorWorker();
  },
};

loader.config({ monaco });

let initialized = false;

export function ensureKhymicsMonacoSetup(): void {
  if (initialized) return;
  initialized = true;

  monaco.languages.register({ id: 'arm64' });
  monaco.languages.setMonarchTokensProvider('arm64', {
    tokenizer: {
      root: [
        [/;.*$/, 'comment'],
        [/^loc_[A-Za-z0-9_]+:/, 'type.identifier'],
        [/\b0x[0-9a-fA-F]+\b/, 'number.hex'],
        [/#-?0x[0-9a-fA-F]+|#-?\d+/, 'number'],
        [/\b(x[0-9]{1,2}|w[0-9]{1,2}|v[0-9]{1,2}|q[0-9]{1,2}|d[0-9]{1,2}|s[0-9]{1,2}|h[0-9]{1,2}|b[0-9]{1,2}|sp|wsp|lr|fp|xzr|wzr)\b/, 'variable'],
        [
          /\b(ldr|ldp|ldur|ldrb|ldrh|ldrsw|ldxr|ldar|str|stp|stur|strb|strh|stxr|stlr|mov|movz|movk|movn|adrp|adr|add|adds|sub|subs|mul|madd|msub|sdiv|udiv|and|ands|orr|eor|lsl|lsr|asr|ubfm|sbfm|bfm|cmp|cmn|tst|csel|csinc|cset|b|bl|br|blr|ret|cbz|cbnz|tbz|tbnz|b\.[a-z]+|fmov|fadd|fsub|fmul|fdiv|fcmp|fcvt[a-z]*|scvtf|ucvtf|nop|brk)\b/,
          'keyword',
        ],
        [/[[\],!]/, 'delimiter'],
      ],
    },
  });

  monaco.editor.defineTheme('khymics-dark', {
    base: 'vs-dark',
    inherit: true,
    rules: [
      { token: 'comment', foreground: '6F6E69', fontStyle: 'italic' },
      { token: 'keyword', foreground: 'E08B6F' },
      { token: 'type', foreground: '8AB4F8' },
      { token: 'type.identifier', foreground: '8AB4F8' },
      { token: 'identifier', foreground: 'E5E4DF' },
      { token: 'variable', foreground: 'D4C9B8' },
      { token: 'string', foreground: '9BC89B' },
      { token: 'number', foreground: 'E2B97B' },
      { token: 'number.hex', foreground: 'E2B97B' },
      { token: 'delimiter', foreground: '8C8B85' },
    ],
    colors: {
      'editor.background': '#161615',
      'editor.foreground': '#E5E4DF',
      'editorLineNumber.foreground': '#575652',
      'editorLineNumber.activeForeground': '#B4B3AD',
      'editor.lineHighlightBackground': '#1E1E1C',
      'editor.selectionBackground': '#393834',
      'editorCursor.foreground': '#D97757',
      'editorGutter.background': '#161615',
      'editorIndentGuide.background1': '#252522',
      'editorIndentGuide.activeBackground1': '#3B3A36',
      'scrollbarSlider.background': '#3A393666',
      'scrollbarSlider.hoverBackground': '#55544F99',
    },
  });

  monaco.editor.defineTheme('khymics-light', {
    base: 'vs',
    inherit: true,
    rules: [
      { token: 'comment', foreground: '8B8980', fontStyle: 'italic' },
      { token: 'keyword', foreground: 'B84B2A' },
      { token: 'type', foreground: '2563EB' },
      { token: 'type.identifier', foreground: '2563EB' },
      { token: 'identifier', foreground: '201F1C' },
      { token: 'variable', foreground: '4B4840' },
      { token: 'string', foreground: '2A7B4F' },
      { token: 'number', foreground: 'A16207' },
      { token: 'number.hex', foreground: 'A16207' },
      { token: 'delimiter', foreground: '7A7870' },
    ],
    colors: {
      'editor.background': '#FAF9F6',
      'editor.foreground': '#201F1C',
      'editorLineNumber.foreground': '#A6A49B',
      'editorLineNumber.activeForeground': '#4E4D47',
      'editor.lineHighlightBackground': '#F2F0EA',
      'editor.selectionBackground': '#E4DFD3',
      'editorCursor.foreground': '#C45D3B',
      'editorGutter.background': '#FAF9F6',
    },
  });
}
