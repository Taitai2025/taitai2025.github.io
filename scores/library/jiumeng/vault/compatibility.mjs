import {createVaultFileReader} from './vault-crypto.mjs';
import {downloadPdf, verifiedChunks} from './download.mjs?revision=iframe-diagnostic';
import {createPdfPreview} from './preview.mjs';

const status = document.querySelector('#status');
const buttons = [...document.querySelectorAll('main button')];
let fixture;
let controller;
// GitHub transport was separately verified with these same two synthetic
// chunks. Serve only the temporary fixture locally during full migration.
async function demoChunk(descriptor, index, {signal} = {}) {
  const response = await fetch(`./compatibility-chunk-${String(index).padStart(5,'0')}.bin`,{signal,credentials:'omit'});
  if (!response.ok) throw new Error(`Demo chunk HTTP ${response.status}`);
  return new Uint8Array(await response.arrayBuffer());
}
const demoReader = (descriptor, options = {}) => createVaultFileReader(descriptor,{...options,loadChunk:demoChunk});
const progress = ({loaded, total}) => {
  status.textContent = `正在读取并校验：${loaded.toLocaleString()} / ${total.toLocaleString()} 字节`;
};
async function download() {
  if (controller) return;
  controller = new AbortController();
  const reader = demoReader(fixture.descriptor, {signal: controller.signal});
  buttons.forEach(button => {button.disabled = true;});
  try {
    const result = await downloadPdf(reader, {
      filename: '国乐谱汇_公开合成兼容性测试.pdf',
      bytes: fixture.descriptor.bytes,
      sha256: fixture.descriptor.sha256,
      signal: controller.signal,
      onProgress: progress,
    });
    status.textContent = `下载数据已完整校验并交给浏览器：${result.bytes.toLocaleString()} 字节；方式 ${result.method}。`;
  } catch (error) {status.textContent = `下载失败：${error.message} ${error.code || ''}`;}
  finally {reader.dispose(); controller = undefined; buttons.forEach(button => {button.disabled = false;});}
}
const preview = createPdfPreview({onDownload: download, dependencies:{createVaultFileReader:demoReader}});
document.querySelector('#preview').addEventListener('click', event => {
  void preview.open(fixture, event.currentTarget);
});
document.querySelector('#download').addEventListener('click', download);
document.querySelector('#verify').addEventListener('click', async () => {
  if (controller) return;
  controller = new AbortController();
  const reader = demoReader(fixture.descriptor, {signal: controller.signal});
  buttons.forEach(button => {button.disabled = true;});
  try {
    let count = 0;
    for await (const chunk of verifiedChunks(reader, {bytes:fixture.descriptor.bytes, sha256:fixture.descriptor.sha256,
      signal:controller.signal, onProgress:progress})) count += chunk.byteLength;
    status.textContent = `验证成功：${count.toLocaleString()} 字节，两块独立解密，完整 SHA-256 一致。`;
  } catch (error) {status.textContent = `验证失败：${error.message}`;}
  finally {reader.dispose();controller=undefined;buttons.forEach(button => {button.disabled = false;});}
});
window.addEventListener('pagehide', () => {controller?.abort();preview.dispose();});
try {
  const response = await fetch('./compatibility-data.json', {cache:'no-store',credentials:'omit'});
  if (!response.ok) throw new Error(`HTTP ${response.status}`);
  fixture = await response.json();
  buttons.forEach(button => {button.disabled = false;});
  status.textContent = '已准备好。可依次验证完整读取、密码预览及浏览器下载。（iframe 版本）';
} catch (error) {status.textContent = `准备失败：${error.message}`;}
