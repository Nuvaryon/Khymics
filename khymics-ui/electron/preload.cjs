const { contextBridge, ipcRenderer, webUtils } = require('electron');

contextBridge.exposeInMainWorld('khymicsDesktop', {
  getConfig: () => ipcRenderer.invoke('khymics:get-config'),
  getLocaleSync: () => ipcRenderer.sendSync('khymics:get-locale-sync'),
  setLocale: (locale) => ipcRenderer.invoke('khymics:set-locale', locale),
  pickPackage: () => ipcRenderer.invoke('khymics:pick-package'),
  pickOutputDir: () => ipcRenderer.invoke('khymics:pick-output-dir'),
  saveFile: (defaultName, content) => ipcRenderer.invoke('khymics:save-file', { defaultName, content }),
  openPath: (targetPath) => ipcRenderer.invoke('khymics:open-path', targetPath),
  getDroppedFilePath: (file) => {
    try {
      return webUtils.getPathForFile(file);
    } catch {
      return file && typeof file.path === 'string' ? file.path : '';
    }
  },
});
