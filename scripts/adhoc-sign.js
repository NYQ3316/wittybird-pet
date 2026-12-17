// electron-builder afterPack 钩子：mac 打包后做 ad-hoc 签名（无需开发者账号）
// 未签名 app 在 macOS Gatekeeper 下直接判「已损坏」；ad-hoc 签名让判定降级为
// 「未公证开发者」，可正常打开（首次仍可能需右键 -> 打开 或系统设置放行一次）
const { execSync } = require('child_process');
const path = require('path');

exports.default = async function (context) {
  if (context.electronPlatformName !== 'darwin') return;
  const appPath = path.join(context.appOutDir, `${context.packager.appInfo.productFilename}.app`);
  console.log(`[adhoc-sign] codesign --force --deep --sign - "${appPath}"`);
  execSync(`codesign --force --deep --sign - "${appPath}"`, { stdio: 'inherit' });
  // 校验签名结构完整（不带 -R 校验，只看退出码）
  execSync(`codesign --verify --deep "${appPath}"`, { stdio: 'inherit' });
  console.log('[adhoc-sign] done');
};
