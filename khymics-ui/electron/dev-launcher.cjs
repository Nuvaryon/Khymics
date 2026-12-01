const { spawn } = require('node:child_process');
const path = require('node:path');
const http = require('node:http');

const uiRoot = path.resolve(__dirname, '..');
const isWin = process.platform === 'win32';
const npmCmd = isWin ? 'npm.cmd' : 'npm';

const vite = spawn(npmCmd, ['run', 'dev:web'], {
  cwd: uiRoot,
  stdio: 'inherit',
  shell: isWin,
});

function waitForVite(url, retries = 60) {
  return new Promise((resolve, reject) => {
    const attempt = (n) => {
      http
        .get(url, (res) => {
          res.resume();
          resolve();
        })
        .on('error', () => {
          if (n <= 0) reject(new Error('Vite dev server 未能按时启动'));
          else setTimeout(() => attempt(n - 1), 350);
        });
    };
    attempt(retries);
  });
}

waitForVite('http://127.0.0.1:5173')
  .then(() => {
    const electronBin = path.join(
      uiRoot,
      'node_modules',
      '.bin',
      isWin ? 'electron.cmd' : 'electron'
    );
    const child = spawn(electronBin, ['.'], {
      cwd: uiRoot,
      stdio: 'inherit',
      shell: isWin,
      env: { ...process.env, KHYMICS_DEV_URL: 'http://127.0.0.1:5173' },
    });
    child.on('exit', () => {
      vite.kill();
      process.exit(0);
    });
  })
  .catch((err) => {
    console.error(err);
    vite.kill();
    process.exit(1);
  });
