import { AnnotationMode, GlobalWorkerOptions, PasswordResponses, TextLayer, getDocument }
  from './vendor/pdfjs/6.5.438/pdf.min.mjs';

const vendor = new URL('./vendor/pdfjs/6.5.438/', import.meta.url);
GlobalWorkerOptions.workerSrc = new URL('pdf.worker.min.mjs', vendor).href;

export async function previewMobilePdf(host, bytes, signal, status, expectedPages) {
  signal.throwIfAborted();
  const reader = document.createElement('section');
  reader.className = 'part-pdf-local';
  reader.setAttribute('aria-label', '分谱 PDF 阅读区');
  reader.innerHTML = [
    '<form class="part-pdf-password" hidden>',
    '<label for="part-pdf-password-input">此 PDF 的打开口令</label>',
    '<div class="actions"><input id="part-pdf-password-input" type="password"',
    ' autocomplete="off" autocapitalize="off" spellcheck="false" required>',
    '<button class="button primary">打开分谱</button></div>',
    '<small>口令仅用于当前页面打开原文件。</small></form>',
    '<div class="part-pdf-pager" hidden>',
    '<button type="button" class="button" data-page-back>上一页</button>',
    '<form><label><span class="sr-only">页码</span><input type="number" min="1" inputmode="numeric" required></label>',
    '<span data-page-total></span><button class="button">跳转</button></form>',
    '<button type="button" class="button" data-page-next>下一页</button>',
    '<div class="part-pdf-zoom"><button type="button" class="button" data-page-fit>适合宽度</button>',
    '<button type="button" class="button" data-page-zoom>放大</button></div></div>',
    '<div class="part-pdf-paper" tabindex="0" aria-label="分谱页，可滚动和选取文字" hidden></div>',
  ].join('');
  const passwordForm = reader.querySelector('.part-pdf-password');
  const password = passwordForm.querySelector('input');
  const pager = reader.querySelector('.part-pdf-pager');
  const goTo = pager.querySelector('form');
  const pageInput = goTo.querySelector('input');
  const previous = pager.querySelector('[data-page-back]');
  const next = pager.querySelector('[data-page-next]');
  const fit = pager.querySelector('[data-page-fit]');
  const enlarge = pager.querySelector('[data-page-zoom]');
  const paper = reader.querySelector('.part-pdf-paper');
  const task = getDocument({
    data: new Uint8Array(bytes),
    cMapUrl: new URL('cmaps/', vendor).href,
    cMapPacked: true,
    standardFontDataUrl: new URL('standard_fonts/', vendor).href,
    iccUrl: new URL('iccs/', vendor).href,
    wasmUrl: new URL('wasm/', vendor).href,
    canvasMaxAreaInBytes: 16 * 1024 * 1024,
  });
  host.append(reader);
  let updatePassword;
  let pageDrawing;
  let textDrawing;
  let resizeObserver;
  let loadFailed = false;

  function dispose() {
    password.value = '';
    updatePassword = undefined;
    pageDrawing?.cancel();
    textDrawing?.cancel();
    resizeObserver?.disconnect();
    reader.remove();
    task.destroy().catch(() => {});
  }
  signal.addEventListener('abort', dispose, { once: true });

  task.onPassword = (supply, reason) => {
    if (signal.aborted) return;
    updatePassword = supply;
    passwordForm.hidden = false;
    password.disabled = false;
    password.value = '';
    const wrong = reason === PasswordResponses.INCORRECT_PASSWORD;
    password.setAttribute('aria-invalid', String(wrong));
    password.setAttribute('aria-describedby', 'part-pdf-status');
    status.textContent = wrong ? '口令有误，请重新输入。' : '请输入这份 PDF 的原有口令。';
    password.focus();
  };
  passwordForm.addEventListener('submit', event => {
    event.preventDefault();
    if (!updatePassword || !password.value || signal.aborted) return;
    const supply = updatePassword;
    updatePassword = undefined;
    const value = password.value;
    password.value = '';
    password.disabled = true;
    status.textContent = '正在核对口令…';
    supply(value);
  }, { signal });

  try {
    const documentPdf = await task.promise;
    signal.throwIfAborted();
    if (documentPdf.numPages !== expectedPages) throw new Error('Unexpected PDF page count');
    passwordForm.hidden = true;
    pager.hidden = false;
    paper.hidden = false;
    pageInput.max = documentPdf.numPages;
    pager.querySelector('[data-page-total]').textContent = '/ ' + documentPdf.numPages;
    let pageNumber = 1;
    let zoom = 1;
    let sequence = 0;

    async function render(number, factor = zoom) {
      if (signal.aborted || loadFailed || number < 1 || number > documentPdf.numPages) return;
      const order = ++sequence;
      pageDrawing?.cancel();
      textDrawing?.cancel();
      pageNumber = number;
      zoom = factor;
      pageInput.value = number;
      previous.disabled = number === 1;
      next.disabled = number === documentPdf.numPages;
      fit.disabled = zoom === 1;
      enlarge.disabled = zoom >= 2;
      try {
        const page = await documentPdf.getPage(number);
        if (order !== sequence || signal.aborted) return;
        const base = page.getViewport({ scale: 1 });
        const width = paper.clientWidth;
        if (width < 1) return;
        const viewport = page.getViewport({ scale: width * zoom / base.width });
        const density = Math.min(devicePixelRatio || 1, 2, Math.sqrt(4e6 / (viewport.width * viewport.height)));
        const sheet = document.createElement('div');
        sheet.className = 'part-pdf-sheet';
        sheet.style.width = viewport.width + 'px';
        sheet.style.height = viewport.height + 'px';
        sheet.style.setProperty('--total-scale-factor', viewport.scale);
        const canvas = document.createElement('canvas');
        canvas.setAttribute('aria-hidden', 'true');
        canvas.width = Math.ceil(viewport.width * density);
        canvas.height = Math.ceil(viewport.height * density);
        const overlay = document.createElement('div');
        overlay.className = 'textLayer';
        sheet.append(canvas, overlay);
        const drawing = page.render({
          canvas,
          viewport,
          transform: density === 1 ? null : [density, 0, 0, density, 0, 0],
          annotationMode: AnnotationMode.DISABLE,
        });
        pageDrawing = drawing;
        const text = new TextLayer({ textContentSource: page.streamTextContent(), container: overlay, viewport });
        textDrawing = text;
        const selection = text.render().catch(() => { overlay.remove(); });
        await drawing.promise;
        if (order !== sequence || signal.aborted) return;
        paper.replaceChildren(sheet);
        if (zoom === 1) paper.scrollLeft = 0;
        status.textContent = '第 ' + number + ' 页，共 ' + documentPdf.numPages + ' 页。';
        await selection;
      } catch (error) {
        if (signal.aborted || order !== sequence || error.name === 'RenderingCancelledException') return;
        status.textContent = '这一页暂时无法绘制。可以翻页，也可以打开或下载原 PDF。';
      }
    }
    previous.addEventListener('click', () => render(pageNumber - 1), { signal });
    next.addEventListener('click', () => render(pageNumber + 1), { signal });
    fit.addEventListener('click', () => render(pageNumber, 1), { signal });
    enlarge.addEventListener('click', () => render(pageNumber, Math.min(2, zoom + .25)), { signal });
    goTo.addEventListener('submit', event => {
      event.preventDefault();
      if (goTo.reportValidity()) render(Number(pageInput.value));
    }, { signal });
    if (typeof ResizeObserver === 'function') {
      let width = paper.clientWidth;
      resizeObserver = new ResizeObserver(() => {
        if (paper.clientWidth === width) return;
        width = paper.clientWidth;
        void render(pageNumber);
      });
      resizeObserver.observe(paper);
    }
    if (!documentPdf.numPages) throw new Error('Empty PDF');
    return await render(1);
  } catch (error) {
    if (signal.aborted) return;
    loadFailed = true;
    signal.removeEventListener('abort', dispose);
    dispose();
    throw error;
  }
}

