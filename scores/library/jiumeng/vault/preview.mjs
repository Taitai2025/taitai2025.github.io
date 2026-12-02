/* Single-page PDF.js rendering over the encrypted vault's bounded range reader. */
import {createVaultFileReader} from './vault-crypto.mjs';

const PDFJS_ROOT = new URL('./vendor/pdfjs-6.5.438/', import.meta.url);
const MAX_CANVAS_PIXELS = 8_388_608;
let library;

async function pdfLibrary() {
  if (!library) library = import('./vendor/pdfjs-6.5.438/legacy/build/pdf.mjs').then(pdfjs => {
    if (pdfjs.version !== '6.5.438') throw new Error('Unexpected PDF.js version');
    pdfjs.GlobalWorkerOptions.workerSrc = new URL('legacy/build/pdf.worker.mjs', PDFJS_ROOT).href;
    return pdfjs;
  }).catch(error => { library = undefined; throw error; });
  return library;
}

const MARKUP = `
<div class="jm-pdf-heading"><div><p class="jm-pdf-eyebrow">总谱 PDF 预览</p><h2 id="jm-pdf-title"></h2></div><button type="button" class="jm-pdf-close" data-close>关闭</button></div>
<div class="jm-pdf-toolbar">
  <button type="button" data-prev disabled aria-label="上一页">上一页</button>
  <form data-page-form><label for="jm-pdf-page">第 <input id="jm-pdf-page" type="number" min="1" step="1" value="1" disabled inputmode="numeric"> 页</label><span data-page-count></span></form>
  <button type="button" data-next disabled aria-label="下一页">下一页</button>
  <label class="jm-pdf-zoom">缩放 <select data-zoom disabled><option value="fit">适合宽度</option><option value="0.75">75%</option><option value="1">100%</option><option value="1.25">125%</option><option value="1.5">150%</option><option value="2">200%</option></select></label>
  <button type="button" data-download>下载 PDF</button>
</div>
<p id="jm-pdf-status" class="jm-pdf-status" role="status" aria-live="polite">正在准备预览…</p>
<form class="jm-pdf-password" data-password-form hidden>
  <h3>输入 PDF 打开密码</h3><p data-password-help>此处使用原 PDF 的打开密码。</p>
  <label for="jm-pdf-password">PDF 密码</label><div><input id="jm-pdf-password" type="password" autocomplete="off" required maxlength="256"><button type="submit">打开谱面</button></div>
</form>
<div class="jm-pdf-surface" data-surface tabindex="0" aria-label="谱面阅读区域"><canvas hidden role="img"></canvas></div>`;

export function createPdfPreview({document = globalThis.document, window = globalThis.window, onDownload = () => {}, dependencies} = {}) {
  let active;
  let disposed = false;
  const current = state => active === state && !state.controller.signal.aborted;

  function close({restoreFocus = true} = {}) {
    const state = active;
    if (!state) return;
    active = undefined;
    state.controller.abort();
    state.resizeObserver?.disconnect();
    clearTimeout(state.resizeTimer);
    state.renderTask?.cancel();
    state.reader?.dispose();
    state.passwordUpdate = undefined;
    state.passwordInput.value = '';
    state.canvas.width = state.canvas.height = 1;
    state.canvas.remove();
    if (state.dialog.open && typeof state.dialog.close === 'function') state.dialog.close();
    state.dialog.remove();
    // Destroying the loading task also terminates its document worker and caches.
    void state.loadingTask?.destroy().catch(() => {});
    if (restoreFocus && state.trigger?.isConnected) state.trigger.focus({preventScroll: true});
    state.trigger = undefined;
    state.pdf = undefined;
    state.page = undefined;
  }

  function fail(state, text) {
    if (!current(state) || state.failed) return;
    state.failed = true;
    state.status.textContent = text;
    state.status.setAttribute('data-error', '');
    state.passwordForm.hidden = true;
    state.passwordInput.value = '';
    state.passwordUpdate = undefined;
    state.dialog.removeAttribute('aria-busy');
    state.controls.forEach(control => { control.disabled = true; });
    state.renderTask?.cancel();
    state.reader?.dispose();
    void state.loadingTask?.destroy().catch(() => {});
  }

  function updateControls(state) {
    const count = state.pdf?.numPages || 1;
    state.previous.disabled = !state.pdf || state.number <= 1;
    state.next.disabled = !state.pdf || state.number >= count;
    state.pageInput.disabled = !state.pdf;
    state.pageInput.value = String(state.number);
    state.pageInput.max = String(count);
    state.zoom.disabled = !state.pdf;
    state.pageCount.textContent = state.pdf ? ` / 共 ${count.toLocaleString('zh-CN')} 页` : '';
  }

  async function render(state) {
    if (!current(state) || !state.pdf || state.failed) return;
    const revision = ++state.renderRevision;
    state.renderTask?.cancel();
    const oldTask = state.renderTask;
    if (oldTask) await oldTask.promise.catch(() => {});
    if (!current(state) || state.renderRevision !== revision) return;
    state.page?.cleanup();
    state.page = undefined;
    state.canvas.hidden = true;
    state.status.textContent = `正在读取第 ${state.number} 页…`;
    state.dialog.setAttribute('aria-busy', 'true');
    updateControls(state);
    try {
      const page = await state.pdf.getPage(state.number);
      if (!current(state) || state.renderRevision !== revision) { page.cleanup(); return; }
      state.page = page;
      const natural = page.getViewport({scale: 1});
      const availableWidth = Math.max(200, state.surface.clientWidth - 32);
      const scale = state.zoom.value === 'fit' ? availableWidth / natural.width : Number(state.zoom.value);
      const viewport = page.getViewport({scale});
      const pixelScale = Math.min(window.devicePixelRatio || 1, 2,
        Math.sqrt(MAX_CANVAS_PIXELS / (viewport.width * viewport.height)),
        8192 / viewport.width, 8192 / viewport.height);
      state.canvas.width = Math.max(1, Math.floor(viewport.width * pixelScale));
      state.canvas.height = Math.max(1, Math.floor(viewport.height * pixelScale));
      state.canvas.style.width = `${Math.ceil(viewport.width)}px`;
      state.canvas.style.height = `${Math.ceil(viewport.height)}px`;
      state.canvas.setAttribute('aria-label', `《${state.title}》第 ${state.number} 页，共 ${state.pdf.numPages} 页`);
      state.canvas.hidden = false;
      state.renderTask = page.render({canvas: state.canvas, viewport,
        transform: pixelScale === 1 ? null : [pixelScale, 0, 0, pixelScale, 0, 0],
        annotationMode: state.pdfjs.AnnotationMode.DISABLE, background: '#ffffff'});
      await state.renderTask.promise;
      if (!current(state) || state.renderRevision !== revision) return;
      state.status.textContent = `第 ${state.number} / ${state.pdf.numPages} 页`;
      state.surface.scrollTop = 0;
    } catch (error) {
      if (!current(state) || state.renderRevision !== revision || error?.name === 'RenderingCancelledException') return;
      fail(state, '这一页暂时无法显示。可关闭后重试，或下载 PDF 后阅读。');
    } finally {
      if (current(state) && state.renderRevision === revision) state.dialog.removeAttribute('aria-busy');
    }
  }

  async function open({id, title = '总谱', descriptor}, trigger) {
    if (disposed) return;
    close({restoreFocus: false});
    const dialog = document.createElement('dialog');
    dialog.className = 'jm-pdf-dialog';
    dialog.setAttribute('aria-labelledby', 'jm-pdf-title');
    dialog.setAttribute('aria-describedby', 'jm-pdf-status');
    dialog.innerHTML = MARKUP;
    const query = selector => dialog.querySelector(selector);
    const controller = new window.AbortController();
    const state = {
      id, title, trigger, dialog, controller, number: 1, renderRevision: 0,
      canvas: query('canvas'), surface: query('[data-surface]'), status: query('#jm-pdf-status'),
      passwordForm: query('[data-password-form]'), passwordInput: query('#jm-pdf-password'),
      previous: query('[data-prev]'), next: query('[data-next]'), pageInput: query('#jm-pdf-page'),
      pageCount: query('[data-page-count]'), zoom: query('[data-zoom]'),
      controls: [...dialog.querySelectorAll('[data-prev],[data-next],#jm-pdf-page,[data-zoom]')],
    };
    active = state;
    query('#jm-pdf-title').textContent = title;
    const listen = (element, type, callback) => element.addEventListener(type, callback, {signal: controller.signal});
    listen(query('[data-close]'), 'click', () => close());
    listen(dialog, 'cancel', event => { event.preventDefault(); close(); });
    listen(dialog, 'close', () => { if (active === state) close(); });
    listen(query('[data-download]'), 'click', () => { close(); onDownload(id); });
    const go = number => {
      if (!state.pdf || state.failed) return;
      const next = Math.max(1, Math.min(state.pdf.numPages, Math.trunc(number) || 1));
      if (next === state.number) return;
      state.number = next;
      void render(state);
    };
    listen(state.previous, 'click', () => go(state.number - 1));
    listen(state.next, 'click', () => go(state.number + 1));
    listen(query('[data-page-form]'), 'submit', event => { event.preventDefault(); go(Number(state.pageInput.value)); });
    listen(state.pageInput, 'change', () => go(Number(state.pageInput.value)));
    listen(state.zoom, 'change', () => { void render(state); });
    listen(dialog, 'keydown', event => {
      if (event.altKey || event.ctrlKey || event.metaKey || /^(INPUT|SELECT|TEXTAREA)$/.test(event.target.tagName)) return;
      if (event.key === 'ArrowLeft' || event.key === 'ArrowRight') {
        event.preventDefault(); go(state.number + (event.key === 'ArrowRight' ? 1 : -1));
      }
    });
    listen(state.passwordForm, 'submit', event => {
      event.preventDefault();
      if (!state.passwordUpdate || !state.passwordInput.value) return;
      let password = state.passwordInput.value;
      state.passwordInput.value = '';
      const update = state.passwordUpdate;
      state.passwordUpdate = undefined;
      state.passwordForm.hidden = true;
      state.status.textContent = '正在打开 PDF…';
      update(password);
      password = '';
    });
    document.body.appendChild(dialog);
    if (typeof dialog.showModal === 'function') dialog.showModal();
    else { dialog.setAttribute('open', ''); dialog.setAttribute('role', 'dialog'); dialog.setAttribute('aria-modal', 'true'); }
    if (typeof window.ResizeObserver === 'function') {
      state.resizeObserver = new window.ResizeObserver(() => {
        clearTimeout(state.resizeTimer);
        state.resizeTimer = setTimeout(() => { if (state.zoom.value === 'fit') void render(state); }, 150);
      });
      state.resizeObserver.observe(state.surface);
    }
    try {
      const pdfjs = dependencies?.pdfjs || await pdfLibrary();
      if (!current(state)) return;
      state.pdfjs = pdfjs;
      const makeReader = dependencies?.createVaultFileReader || createVaultFileReader;
      state.reader = makeReader(descriptor, {signal: controller.signal});
      const initial = await state.reader.readRange(0, Math.min(65_536, descriptor.bytes));
      if (!current(state)) return;
      class VaultRangeTransport extends pdfjs.PDFDataRangeTransport {
        constructor() { super(descriptor.bytes, initial, true); }
        requestDataRange(begin, end) {
          if (!current(state) || state.failed) return;
          void state.reader.readRange(begin, end).then(bytes => {
            if (current(state) && !state.failed) this.onDataRange(begin, bytes);
          }).catch(() => fail(state, '谱面数据暂时无法读取。请检查网络后重试，或使用下载入口。'));
        }
        abort() { state.reader?.dispose(); }
      }
      const range = new VaultRangeTransport();
      state.loadingTask = pdfjs.getDocument({
        range, length: descriptor.bytes, rangeChunkSize: 262_144,
        disableRange: false, disableStream: true, disableAutoFetch: true,
        disableWorkerRendering: true, isEvalSupported: false, enableXfa: false, verbosity: 0,
        cMapUrl: new URL('cmaps/', PDFJS_ROOT).href, cMapPacked: true,
        standardFontDataUrl: new URL('standard_fonts/', PDFJS_ROOT).href,
        wasmUrl: new URL('wasm/', PDFJS_ROOT).href, iccUrl: new URL('iccs/', PDFJS_ROOT).href,
      });
      state.loadingTask.onPassword = (updatePassword, reason) => {
        if (!current(state)) return;
        state.passwordUpdate = updatePassword;
        state.passwordInput.value = '';
        state.passwordForm.hidden = false;
        state.status.textContent = '需要原 PDF 的打开密码。';
        query('[data-password-help]').textContent = reason === pdfjs.PasswordResponses.INCORRECT_PASSWORD
          ? 'PDF 密码不正确，请重新输入。' : '此处使用原 PDF 的打开密码。';
        state.passwordInput.focus();
      };
      state.pdf = await state.loadingTask.promise;
      if (!current(state) || state.failed) return;
      state.passwordUpdate = undefined;
      state.passwordForm.hidden = true;
      updateControls(state);
      await render(state);
    } catch {
      fail(state, '暂时无法在线预览。可关闭后重试，或下载 PDF 后用原有密码打开。');
    }
  }

  return {open, close, dispose() { disposed = true; close({restoreFocus: false}); }};
}
