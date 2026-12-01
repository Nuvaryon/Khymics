const { execFileSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');

exports.default = async function afterPack(context) {
  if (context.electronPlatformName !== 'darwin') {
    return;
  }

  const appName = `${context.packager.appInfo.productFilename}.app`;
  const appPath = path.join(context.appOutDir, appName);
  const hostBin = path.join(appPath, 'Contents', 'Resources', 'host', 'Khymics.Host');
  const capstoneLib = path.join(appPath, 'Contents', 'Resources', 'host', 'libcapstone.dylib');

  if (fs.existsSync(hostBin)) {
    fs.chmodSync(hostBin, 0o755);
  }
  if (fs.existsSync(capstoneLib)) {
    fs.chmodSync(capstoneLib, 0o755);
  }

  if (process.platform === 'darwin' && !process.env.CSC_LINK) {
    // Re-apply valid ad-hoc signature for Apple Silicon execution
    if (fs.existsSync(capstoneLib)) {
      execFileSync('codesign', ['--force', '--sign', '-', capstoneLib], { stdio: 'inherit' });
    }
    if (fs.existsSync(hostBin)) {
      execFileSync('codesign', ['--force', '--sign', '-', hostBin], { stdio: 'inherit' });
    }
    execFileSync('codesign', ['--force', '--deep', '--sign', '-', appPath], { stdio: 'inherit' });
  }
};
