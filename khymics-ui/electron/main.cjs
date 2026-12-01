const { app, BrowserWindow, dialog, ipcMain, Menu, shell, nativeImage } = require('electron');
const path = require('node:path');
const fs = require('node:fs');
const { spawn } = require('node:child_process');

app.setName('Khymics');

const isMac = process.platform === 'darwin';
const isWin = process.platform === 'win32';
const uiRoot = path.resolve(__dirname, '..');
const srcRoot = path.resolve(uiRoot, '..');

let mainWindow = null;
let hostProcess = null;
let hostBaseUrl = process.env.KHYMICS_API_URL || '';
let currentLocale = 'zh';

function normalizeLocale(val) {
  return typeof val === 'string' && val.trim().toLowerCase() === 'en' ? 'en' : 'zh';
}

function getPreferencesFilePath() {
  try {
    return path.join(app.getPath('appData'), 'Khymics', 'preferences.json');
  } catch {
    return path.join(app.getPath('userData'), 'preferences.json');
  }
}

function loadPersistedLocale() {
  try {
    const filePath = getPreferencesFilePath();
    if (fs.existsSync(filePath)) {
      const parsed = JSON.parse(fs.readFileSync(filePath, 'utf8'));
      if (parsed && typeof parsed.locale === 'string') {
        currentLocale = normalizeLocale(parsed.locale);
        return currentLocale;
      }
    }
  } catch {
    // ignore corrupted preferences file
  }
  return currentLocale;
}

function savePersistedLocale(locale) {
  const normalized = normalizeLocale(locale);
  currentLocale = normalized;
  try {
    const filePath = getPreferencesFilePath();
    fs.mkdirSync(path.dirname(filePath), { recursive: true });
    let data = {};
    if (fs.existsSync(filePath)) {
      try {
        const parsed = JSON.parse(fs.readFileSync(filePath, 'utf8'));
        if (parsed && typeof parsed === 'object' && !Array.isArray(parsed)) {
          data = parsed;
        }
      } catch {
        data = {};
      }
    }
    data.locale = normalized;
    const tmpPath = `${filePath}.${Date.now()}.tmp`;
    fs.writeFileSync(tmpPath, JSON.stringify(data, null, 2), 'utf8');
    fs.renameSync(tmpPath, filePath);
  } catch {
    // ignore write failure
  }
  return currentLocale;
}

function findProfilesDirectory() {
  const packagedProfiles = path.join(process.resourcesPath || '', 'profiles');
  if (fs.existsSync(packagedProfiles)) {
    return packagedProfiles;
  }

  let current = srcRoot;
  for (let depth = 0; depth < 6; depth++) {
    const candidates = [
      path.join(current, 'artifacts', 'profiles'),
      path.join(current, 'profiles'),
    ];
    for (const candidate of candidates) {
      if (fs.existsSync(candidate)) {
        return candidate;
      }
    }
    const parent = path.dirname(current);
    if (parent === current) break;
    current = parent;
  }
  return null;
}

function resolveDotnetExecutable() {
  if (process.env.DOTNET_EXE && fs.existsSync(process.env.DOTNET_EXE)) {
    return process.env.DOTNET_EXE;
  }
  const macBrew = '/opt/homebrew/opt/dotnet/libexec/dotnet';
  if (isMac && fs.existsSync(macBrew)) {
    return macBrew;
  }
  const macUsrLocal = '/usr/local/share/dotnet/dotnet';
  if (isMac && fs.existsSync(macUsrLocal)) {
    return macUsrLocal;
  }
  return isWin ? 'dotnet.exe' : 'dotnet';
}

function resolveHostLaunchSpec() {
  const exeName = isWin ? 'Khymics.Host.exe' : 'Khymics.Host';
  const packagedHost = path.join(process.resourcesPath || '', 'host', exeName);
  const devReleaseDll = path.join(srcRoot, 'Khymics.Host', 'bin', 'Release', 'net10.0', 'Khymics.Host.dll');
  const devDebugDll = path.join(srcRoot, 'Khymics.Host', 'bin', 'Debug', 'net10.0', 'Khymics.Host.dll');

  const candidates = app.isPackaged
    ? [packagedHost]
    : [devReleaseDll, devDebugDll, packagedHost];

  for (const candidate of candidates) {
    if (fs.existsSync(candidate)) {
      if (candidate.endsWith('.dll')) {
        return {
          cmd: resolveDotnetExecutable(),
          args: [candidate],
          cwd: srcRoot,
          hostDir: path.dirname(candidate),
        };
      }
      return {
        cmd: candidate,
        args: [],
        cwd: path.dirname(candidate),
        hostDir: path.dirname(candidate),
      };
    }
  }

  const csproj = path.join(srcRoot, 'Khymics.Host', 'Khymics.Host.csproj');
  return {
    cmd: resolveDotnetExecutable(),
    args: ['run', '--project', csproj, '-c', 'Release', '--no-build'],
    cwd: srcRoot,
    hostDir: srcRoot,
  };
}

function startHostBackend() {
  if (hostBaseUrl) {
    return Promise.resolve(hostBaseUrl);
  }

  return new Promise((resolve, reject) => {
    const spec = resolveHostLaunchSpec();
    const env = { ...process.env };
    const profilesDir = findProfilesDirectory();
    if (profilesDir) {
      env.IL2CPP_PROFILE_DIR = profilesDir;
    }

    const capstoneName = isWin ? 'capstone.dll' : isMac ? 'libcapstone.dylib' : 'libcapstone.so';
    const bundledCapstone = path.join(spec.hostDir, capstoneName);
    if (!env.IL2CPP_CAPSTONE_LIBRARY && fs.existsSync(bundledCapstone)) {
      env.IL2CPP_CAPSTONE_LIBRARY = bundledCapstone;
    }

    hostProcess = spawn(spec.cmd, spec.args, {
      cwd: spec.cwd,
      env,
      stdio: ['ignore', 'pipe', 'pipe'],
      windowsHide: true,
    });

    let settled = false;
    let stderrBuffer = '';
    const timeout = setTimeout(() => {
      if (!settled) {
        settled = true;
        reject(new Error(`Khymics.Host 后端启动超时。\n${stderrBuffer}`));
      }
    }, 30000);

    hostProcess.on('error', (spawnErr) => {
      if (!settled) {
        settled = true;
        clearTimeout(timeout);
        reject(new Error(`无法启动 Khymics.Host (${spec.cmd}): ${spawnErr.message}`));
      }
      hostProcess = null;
    });

    hostProcess.stdout.on('data', (chunk) => {
      const text = chunk.toString('utf8');
      process.stdout.write(`[Khymics.Host] ${text}`);
      const match = text.match(/KHYMICS_READY:(http:\/\/[^\s\r\n]+)/);
      if (match && !settled) {
        settled = true;
        clearTimeout(timeout);
        hostBaseUrl = match[1];
        resolve(hostBaseUrl);
      }
    });

    hostProcess.stderr.on('data', (chunk) => {
      const text = chunk.toString('utf8');
      stderrBuffer += text;
      process.stderr.write(`[Khymics.Host ERR] ${text}`);
    });

    hostProcess.on('exit', (code) => {
      if (!settled) {
        settled = true;
        clearTimeout(timeout);
        reject(new Error(`Khymics.Host 提前退出 (code=${code})。\n${stderrBuffer}`));
      }
      hostProcess = null;
    });
  });
}

function stopHostBackend() {
  if (hostProcess && !hostProcess.killed) {
    try {
      hostProcess.kill();
    } catch {
      // ignore
    }
    hostProcess = null;
  }
}

function resolveAppIconPath() {
  const iconFile = isWin ? 'khymics-icon.ico' : 'khymics-icon.png';
  const candidate = path.join(uiRoot, 'assets', iconFile);
  return fs.existsSync(candidate) ? candidate : path.join(uiRoot, 'public', 'khymics-icon.png');
}

function setupApplicationMenu() {
  if (!isMac) {
    Menu.setApplicationMenu(null);
    return;
  }

  const template = [
    {
      label: 'Khymics',
      submenu: [
        { role: 'about', label: 'About Khymics' },
        { type: 'separator' },
        { role: 'services' },
        { type: 'separator' },
        { role: 'hide', label: 'Hide Khymics' },
        { role: 'hideOthers' },
        { role: 'unhide' },
        { type: 'separator' },
        { role: 'quit', label: 'Quit Khymics' },
      ],
    },
    {
      label: 'Edit',
      submenu: [
        { role: 'undo' },
        { role: 'redo' },
        { type: 'separator' },
        { role: 'cut' },
        { role: 'copy' },
        { role: 'paste' },
        { role: 'selectAll' },
      ],
    },
    {
      label: 'Window',
      submenu: [
        { role: 'minimize' },
        { role: 'zoom' },
        { type: 'separator' },
        { role: 'front' },
      ],
    },
  ];
  Menu.setApplicationMenu(Menu.buildFromTemplate(template));
}

function createWindow() {
  const iconPath = resolveAppIconPath();
  if (isMac && !app.isPackaged && app.dock && fs.existsSync(iconPath)) {
    app.dock.setIcon(nativeImage.createFromPath(iconPath));
  }

  mainWindow = new BrowserWindow({
    width: 1480,
    height: 920,
    minWidth: 1080,
    minHeight: 680,
    title: 'Khymics',
    backgroundColor: '#161615',
    icon: iconPath,
    titleBarStyle: isMac ? 'hiddenInset' : 'default',
    trafficLightPosition: isMac ? { x: 16, y: 14 } : undefined,
    autoHideMenuBar: isWin,
    webPreferences: {
      preload: path.join(__dirname, 'preload.cjs'),
      contextIsolation: true,
      nodeIntegration: false,
      sandbox: false,
    },
  });

  const devUrl = process.env.KHYMICS_DEV_URL;
  if (devUrl) {
    mainWindow.loadURL(devUrl);
  } else {
    mainWindow.loadFile(path.join(uiRoot, 'dist', 'index.html'));
  }

  mainWindow.on('closed', () => {
    mainWindow = null;
  });
}

ipcMain.on('khymics:get-locale-sync', (event) => {
  event.returnValue = loadPersistedLocale();
});

ipcMain.handle('khymics:set-locale', (_event, locale) => savePersistedLocale(locale));

ipcMain.handle('khymics:get-config', () => ({
  apiBaseUrl: hostBaseUrl,
  platform: process.platform,
  isDesktop: true,
  locale: loadPersistedLocale(),
}));

ipcMain.handle('khymics:pick-package', async () => {
  const isEn = currentLocale === 'en';
  const result = await dialog.showOpenDialog(mainWindow, {
    title: isEn ? 'Select Android ARM64 APK / XAPK Package' : '选择 Android ARM64 APK / XAPK 安装包',
    properties: ['openFile'],
    filters: [
      {
        name: isEn ? 'Android Packages (*.apk, *.xapk, *.apks)' : 'Android 安装包 (*.apk, *.xapk, *.apks)',
        extensions: ['apk', 'xapk', 'apks'],
      },
      { name: isEn ? 'All Files' : '所有文件', extensions: ['*'] },
    ],
  });
  if (result.canceled || result.filePaths.length === 0) {
    return null;
  }
  return result.filePaths[0];
});

ipcMain.handle('khymics:pick-output-dir', async () => {
  const isEn = currentLocale === 'en';
  const result = await dialog.showOpenDialog(mainWindow, {
    title: isEn ? 'Select Code Output Directory' : '选择代码输出目录',
    properties: ['openDirectory', 'createDirectory'],
  });
  if (result.canceled || result.filePaths.length === 0) {
    return null;
  }
  return result.filePaths[0];
});

ipcMain.handle('khymics:save-file', async (_event, { defaultName, content }) => {
  const isEn = currentLocale === 'en';
  const result = await dialog.showSaveDialog(mainWindow, {
    title: isEn ? 'Save Decompiled Source' : '保存反编译源码',
    defaultPath: defaultName,
    filters: [
      { name: isEn ? 'C# Source (*.cs)' : 'C# 源码 (*.cs)', extensions: ['cs'] },
      { name: isEn ? 'Text Files (*.txt)' : '文本文件 (*.txt)', extensions: ['txt'] },
    ],
  });
  if (result.canceled || !result.filePath) {
    return null;
  }
  fs.writeFileSync(result.filePath, content, 'utf8');
  return result.filePath;
});

ipcMain.handle('khymics:open-path', async (_event, targetPath) => {
  if (!targetPath) return false;
  const err = await shell.openPath(targetPath);
  return err === '';
});

app.whenReady().then(async () => {
  loadPersistedLocale();
  setupApplicationMenu();
  try {
    await startHostBackend();
    createWindow();
  } catch (err) {
    const isEn = currentLocale === 'en';
    dialog.showErrorBox(
      isEn ? 'Failed to Start Khymics' : 'Khymics 启动失败',
      String(err && err.message ? err.message : err)
    );
    app.quit();
  }

  app.on('activate', () => {
    if (BrowserWindow.getAllWindows().length === 0) {
      createWindow();
    }
  });
});

app.on('window-all-closed', () => {
  if (!isMac) {
    stopHostBackend();
    app.quit();
  }
});

app.on('before-quit', () => {
  stopHostBackend();
});
