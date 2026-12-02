/* Native, password-aware PDF reading. The browser streams the encrypted PDF. */
(() => {
  'use strict';
  const origin = 'https://guoyue-pdf-preview.yangshutai51.chatgpt.site';
  const catalog = document.getElementById('catalog');
  const template = document.querySelector('[data-jfs-pdf-preview]');
  if (!catalog || !template || catalog.dataset.jfsPreviewOrigin !== origin) return;

  let dialog;
  let active;
  let trigger;
  const supported = () => typeof matchMedia === 'function' && matchMedia('(min-width: 640px)').matches
    && navigator.pdfViewerEnabled === true
    && typeof HTMLDialogElement !== 'undefined'
    && typeof HTMLDialogElement.prototype.showModal === 'function'
    && typeof AbortController !== 'undefined' && typeof fetch === 'function';

  function recordFor(link) {
    const row = link.closest('[data-score-id]');
    if (!row || !catalog.contains(row) || !/^BV[A-Za-z0-9]{10}$/.test(row.dataset.scoreId)) return;
    const preview = origin + '/pdf/' + row.dataset.scoreId;
    if (link.href !== preview) return;
    const bytes = Number(link.dataset.pdfBytes);
    const pages = Number(row.dataset.pages);
    const download = row.querySelector('.jfs-download');
    if (!Number.isSafeInteger(bytes) || bytes < 5 || !Number.isSafeInteger(pages) || pages < 1 || !download) return;
    let url;
    try { url = new URL(download.href); } catch (_) { return; }
    if (url.origin !== 'https://github.com' || url.username || url.password || url.search || url.hash
      || !/^\/Taitai2025\/taitai2025\.github\.io\/releases\/download\/[^/]+\/[^/]+\.pdf$/.test(url.pathname)) return;
    return {preview, download: url.href, bytes, pages, title: row.dataset.title || '总谱'};
  }

  function clearPreview({restoreFocus = true} = {}) {
    if (active) {
      active.controller.abort();
      clearTimeout(active.timeout);
      active = undefined;
    }
    if (dialog) {
      const frame = dialog.querySelector('iframe');
      frame.removeAttribute('src');
      frame.hidden = true;
      dialog.removeAttribute('aria-busy');
    }
    if (restoreFocus) {
      const destination = trigger?.isConnected ? trigger : document.getElementById('jfs-heading');
      destination?.focus({preventScroll: true});
    }
    trigger = undefined;
  }

  function ensureDialog() {
    if (dialog) return;
    document.body.append(template.content.cloneNode(true));
    dialog = document.querySelector('.jfs-preview-dialog');
    dialog.addEventListener('close', () => {
      // A queued close event from an earlier opening must not cancel a new one.
      if (!dialog.open) clearPreview();
    });
  }

  async function showPreview(link, record) {
    ensureDialog();
    if (dialog.open) return;
    clearPreview({restoreFocus: false});
    trigger = link;
    const status = dialog.querySelector('#jfs-pdf-status');
    const frame = dialog.querySelector('iframe');
    const placeholder = dialog.querySelector('[data-jfs-preview-placeholder]');
    dialog.querySelector('#jfs-pdf-title').textContent = record.title;
    dialog.querySelector('[data-jfs-preview-meta]').textContent = `${record.pages.toLocaleString('zh-CN')} 页 · ${(record.bytes / 1048576).toFixed(1)} MB · 需 PDF 打开密码`;
    dialog.querySelector('[data-jfs-pdf-download]').href = record.download;
    dialog.querySelector('[data-jfs-pdf-new-tab]').href = record.preview;
    frame.title = `《${record.title}》总谱 PDF 预览`;
    status.textContent = '正在连接预览…';
    placeholder.textContent = '预览将在这里打开。';
    placeholder.hidden = false;
    dialog.setAttribute('aria-busy', 'true');
    const pending = {controller: new AbortController(), timeout: undefined};
    active = pending;
    pending.timeout = setTimeout(() => pending.controller.abort(), 20000);
    dialog.showModal();
    try {
      // Availability is checked without buffering the file; the native reader
      // makes its own GET / Range requests only after these headers match.
      const response = await fetch(record.preview, {
        method: 'HEAD', signal: pending.controller.signal, credentials: 'omit',
        referrerPolicy: 'no-referrer', redirect: 'error',
      });
      if (active !== pending || !dialog.open || pending.controller.signal.aborted) return;
      const size = response.headers.get('content-length');
      const type = (response.headers.get('content-type') || '').split(';')[0].trim().toLowerCase();
      if (response.status !== 200 || response.redirected || type !== 'application/pdf'
        || !/^\d+$/.test(size || '') || Number(size) !== record.bytes) throw new Error('Preview unavailable');
      frame.src = record.preview;
      frame.hidden = false;
      placeholder.hidden = true;
      status.textContent = '下方由浏览器读取 PDF；如有提示，请输入原有打开密码。若显示空白，可在新标签页打开。';
    } catch (_) {
      if (active !== pending || !dialog.open) return;
      status.textContent = '暂时无法在线预览。可在新标签页重试，或下载 PDF 后用原有密码打开。';
      placeholder.textContent = '预览尚未打开，下载入口仍可使用。';
    } finally {
      clearTimeout(pending.timeout);
      if (active === pending) dialog.removeAttribute('aria-busy');
    }
  }

  // The catalogue moves existing rows when filtering and paging. Delegation
  // keeps the same behaviour for every row, including those initially hidden.
  catalog.addEventListener('click', event => {
    const link = event.target.closest?.('[data-jfs-preview]');
    if (!link || !catalog.contains(link) || event.defaultPrevented || event.button !== 0
      || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    const record = recordFor(link);
    if (!record) { event.preventDefault(); return; }
    if (!supported()) return;
    event.preventDefault();
    void showPreview(link, record);
  });
  addEventListener('pagehide', () => clearPreview({restoreFocus: false}));
})();
