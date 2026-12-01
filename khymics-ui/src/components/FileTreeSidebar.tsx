import React, { useMemo, useState } from 'react';
import { ChevronDown, ChevronRight, FileCode2, Folder, FolderOpen } from 'lucide-react';
import { getMessages, type Locale } from '../i18n';
import type { ScriptFileItem } from '../types';

interface FileTreeSidebarProps {
  locale: Locale;
  selectedAssemblies: string[];
  activeAssembly: string;
  readyFiles: ScriptFileItem[];
  activeFileKey: string | null;
  isDecompiling: boolean;
  onSelectAssembly: (asmName: string) => void;
  onSelectFile: (file: ScriptFileItem) => void;
}

interface FolderTreeNode {
  name: string;
  fullPath: string;
  folders: Map<string, FolderTreeNode>;
  files: ScriptFileItem[];
}

function buildFolderTree(items: ScriptFileItem[]): FolderTreeNode {
  const root: FolderTreeNode = { name: '', fullPath: '', folders: new Map(), files: [] };
  for (const item of items) {
    if (!item.folderPath) {
      root.files.push(item);
      continue;
    }
    const parts = item.folderPath.split('/').filter(Boolean);
    let cursor = root;
    let built = '';
    for (const part of parts) {
      built = built ? `${built}/${part}` : part;
      let next = cursor.folders.get(part);
      if (!next) {
        next = { name: part, fullPath: built, folders: new Map(), files: [] };
        cursor.folders.set(part, next);
      }
      cursor = next;
    }
    cursor.files.push(item);
  }
  return root;
}

export const FileTreeSidebar: React.FC<FileTreeSidebarProps> = ({
  locale,
  selectedAssemblies,
  activeAssembly,
  readyFiles,
  activeFileKey,
  isDecompiling,
  onSelectAssembly,
  onSelectFile,
}) => {
  const t = getMessages(locale);
  const [collapsedFolders, setCollapsedFolders] = useState<Record<string, boolean>>({});

  const asmFiles = useMemo(
    () => readyFiles.filter((f) => f.assemblyName === activeAssembly),
    [readyFiles, activeAssembly]
  );

  const tree = useMemo(() => buildFolderTree(asmFiles), [asmFiles]);

  const toggleFolder = (path: string) => {
    setCollapsedFolders((prev) => ({ ...prev, [path]: !prev[path] }));
  };

  const renderFolder = (node: FolderTreeNode, depth: number): React.ReactNode => {
    const sortedFolders = Array.from(node.folders.values()).sort((a, b) =>
      a.name.localeCompare(b.name, undefined, { sensitivity: 'base' })
    );
    const sortedFiles = [...node.files].sort((a, b) =>
      a.fileName.localeCompare(b.fileName, undefined, { sensitivity: 'base' })
    );

    return (
      <>
        {sortedFolders.map((folder) => {
          const isOpen = !collapsedFolders[folder.fullPath];
          return (
            <div key={folder.fullPath}>
              <div
                className="file-row folder-row"
                style={{ paddingLeft: 10 + depth * 14 }}
                onClick={() => toggleFolder(folder.fullPath)}
              >
                <span className="row-chevron">
                  {isOpen ? <ChevronDown size={13} /> : <ChevronRight size={13} />}
                </span>
                {isOpen ? (
                  <FolderOpen size={14} className="row-icon muted" />
                ) : (
                  <Folder size={14} className="row-icon muted" />
                )}
                <span className="row-name">{folder.name}</span>
              </div>
              {isOpen && renderFolder(folder, depth + 1)}
            </div>
          );
        })}

        {sortedFiles.map((file) => {
          const isActive = file.key === activeFileKey;
          return (
            <div
              key={file.key}
              className={`file-row script-row ${isActive ? 'is-active' : ''}`}
              style={{ paddingLeft: 14 + depth * 14 }}
              onClick={() => onSelectFile(file)}
              title={file.relativePath}
            >
              <FileCode2 size={13} className="row-icon" />
              <span className="row-name">{file.fileName}</span>
            </div>
          );
        })}
      </>
    );
  };

  return (
    <aside className="sidebar">
      {selectedAssemblies.length > 1 ? (
        <div className="sidebar-asm-tabs">
          {selectedAssemblies.map((asm) => (
            <button
              key={asm}
              className={`sidebar-asm-pill ${asm === activeAssembly ? 'is-active' : ''}`}
              onClick={() => onSelectAssembly(asm)}
              title={asm}
            >
              {asm.replace(/\.dll$/i, '')}
            </button>
          ))}
        </div>
      ) : (
        <div className="sidebar-single-header">
          <span className="sidebar-asm-title" title={activeAssembly}>
            {activeAssembly}
          </span>
          <span className="sidebar-asm-progress">{t.sidebarFileCount(asmFiles.length)}</span>
        </div>
      )}

      <div className="sidebar-tree">
        {asmFiles.length === 0 ? (
          <div className="sidebar-empty">
            {isDecompiling ? (
              <>
                <span className="quiet-spinner tiny" />
                <span>{t.sidebarWaiting}</span>
              </>
            ) : (
              <span>{t.sidebarEmpty}</span>
            )}
          </div>
        ) : (
          renderFolder(tree, 0)
        )}
      </div>
    </aside>
  );
};
