(() => {
  const index = document.querySelector('[data-part-work]');
  if (!index) return;

  const raw = 'https://raw.githubusercontent.com/Taitai2025/taitai2025.github.io/score-pdf-files/';
  const validPath = /^parts\/([a-z0-9-]+)\/([a-z0-9-]+)-[a-f0-9]{16}\/(\d{4})\.pdf$/;
  const safeComponent = /^[a-z0-9-]+$/;
  const tags = new Set(index.dataset.partTags.split(' ').filter(tag => safeComponent.test(tag)));
  const slug = index.dataset.partWork;
  if (!safeComponent.test(slug) || !tags.size) return;
  const template = index.querySelector('[data-part-pdf-preview]');
  const records = new WeakMap();
  const linkState = index.querySelector('[data-part-link-state]');
  const linkMessage = index.querySelector('[data-part-link-message]');
  const linkRetry = index.querySelector('[data-part-link-retry]');
  let loadingLinks = false;
  let dialog;
  let objectUrl;
  let request;
  const compactViewer = () => window.matchMedia?.('(max-width: 40rem)').matches === true;

  function resetPreview() {
    request?.abort();
    request = undefined;
    if (dialog) dialog.querySelector('iframe').removeAttribute('src');
    if (objectUrl) URL.revokeObjectURL(objectUrl);
    objectUrl = undefined;
  }

  async function showPreview(link, record, useLocalReader) {
    if (!dialog) {
      index.append(template.content.cloneNode(true));
      dialog = index.querySelector('dialog');
      dialog.addEventListener('close', () => {
        if (!dialog.open) resetPreview();
      });
    }
    if (dialog.open) return;
    resetPreview();
    const title = dialog.querySelector('#part-pdf-title');
    const status = dialog.querySelector('#part-pdf-status');
    const frame = dialog.querySelector('iframe');
    const download = dialog.querySelector('[data-part-pdf-download]');
    const newTab = dialog.querySelector('[data-part-pdf-new-tab]');
    title.textContent = record.filename;
    status.textContent = '正在读取 PDF…';
    frame.hidden = true;
    download.href = link.href;
    download.removeAttribute('download');
    newTab.hidden = true;
    newTab.removeAttribute('href');
    const controller = new AbortController();
    request = controller;
    dialog.showModal();
    let timedOut = false;
    try {
      // Bound only transfer/body reads, never password entry or reading time.
      const timeout = setTimeout(() => { timedOut = true; controller.abort(); }, 30_000);
      let bytes;
      try {
        const response = await fetch(link.href, {
          signal: controller.signal,
          referrerPolicy: 'no-referrer',
        });
        if (!response.ok) throw new Error('PDF unavailable');
        bytes = await response.arrayBuffer();
      } finally {
        clearTimeout(timeout);
      }
      const header = new Uint8Array(bytes, 0, Math.min(bytes.byteLength, 5));
      if (bytes.byteLength !== record.bytes || String.fromCharCode(...header) !== '%PDF-') {
        throw new Error('PDF does not match the catalogue');
      }
      const hash = await crypto.subtle.digest('SHA-256', bytes);
      const actual = Array.from(new Uint8Array(hash), byte => byte.toString(16).padStart(2, '0')).join('');
      if (actual !== record.sha256) throw new Error('PDF checksum differs from the catalogue');
      if (controller.signal.aborted) return;

      objectUrl = URL.createObjectURL(new Blob([bytes], {type: 'application/pdf'}));
      download.href = objectUrl;
      download.download = record.filename;
      newTab.href = objectUrl;
      newTab.hidden = false;
      if (useLocalReader) {
        status.textContent = '正在准备手机预览…';
        try {
          const { previewMobilePdf } = await import('/scores/part-pdf-mobile.mjs');
          if (controller.signal.aborted) return;
          await previewMobilePdf(dialog, bytes, controller.signal, status, record.pages);
        } catch {
          if (controller.signal.aborted) return;
          status.textContent = '这里暂时打不开预览。可以在新标签页打开 PDF，或下载后输入这份谱的口令。';
        }
      } else {
        frame.src = objectUrl;
        frame.hidden = false;
        status.textContent = '看到浏览器的口令提示后，请输入这份 PDF 的口令。';
      }
    } catch (error) {
      // A closed/reopened dialog belongs to a different preview request.
      if (request !== controller || (controller.signal.aborted && !timedOut)) return;
      status.textContent = 'PDF 暂时打开不了。可下载这份 PDF，再用口令打开。';
    }
  }

  index.addEventListener('click', event => {
    const link = event.target.closest('[data-part-pdf-link]');
    const useLocalReader = compactViewer();
    if (!link || !records.has(link) || (!useLocalReader && !navigator.pdfViewerEnabled) || !crypto.subtle
      || typeof window.HTMLDialogElement?.prototype.showModal !== 'function'
      || event.defaultPrevented || event.button !== 0 || event.ctrlKey
      || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    void showPreview(link, records.get(link), useLocalReader);
  });

  async function readParts(path, versioned = false) {
    const controller = new AbortController();
    const timeout = setTimeout(() => controller.abort(), 12_000);
    try {
      const response = await fetch(raw + path, {referrerPolicy: 'no-referrer', signal: controller.signal});
      if (!response.ok) return null;
      const manifest = await response.json();
      if (!manifest || !Object.hasOwn(manifest, slug)) return null;
      if (versioned && Object.keys(manifest).length !== 1) return null;
      const parts = manifest[slug];
      if (parts && typeof parts === 'object' && !Array.isArray(parts) && Object.keys(parts).length) return parts;
    } catch (error) {
      // Older release indexes may be absent. Try the shared index if needed.
    } finally {
      clearTimeout(timeout);
    }
    return null;
  }

  async function addPublishedLinks() {
    if (loadingLinks) return;
    loadingLinks = true;
    if (linkState) linkState.hidden = false;
    if (linkMessage) linkMessage.textContent = '正在读取独立分谱链接…';
    if (linkRetry) linkRetry.setAttribute('aria-disabled', 'true');
    try {
      const indexes = await Promise.all([...tags].map(tag => readParts(
        `scores/data/direct-parts/${slug}/${tag}.json`, true,
      )));
      const legacy = indexes.includes(null) ? await readParts('scores/data/direct-parts.json') : null;
      const parts = Object.assign(Object.create(null), legacy, ...indexes);
      for (const row of index.querySelectorAll('[data-filename][data-part-pages]')) {
        const filename = row.dataset.filename;
        if (!Object.hasOwn(parts, filename)) continue;
        const part = parts[filename];
        if (!part || typeof part.path !== 'string') continue;
        const path = validPath.exec(part.path);
        if (!path || path[1] !== slug || !tags.has(path[2]) || Number(path[3]) === 0
          || !Number.isSafeInteger(part.bytes) || part.bytes < 5
          || part.pages !== Number(row.dataset.partPages)
          || typeof part.sha256 !== 'string' || !/^[a-f0-9]{64}$/.test(part.sha256)
          || row.querySelector('[data-part-pdf-link]')) continue;
        const link = document.createElement('a');
        link.className = 'button part-pdf-link';
        link.href = raw + part.path;
        link.setAttribute('aria-label', '打开 PDF ' + filename);
        link.setAttribute('data-part-pdf-link', '');
        link.textContent = '打开 PDF';
        records.set(link, {...part, filename});
        row.append(link);
      }
    } catch (error) {
      // ZIP downloads stay usable when the separate publication is unavailable.
    } finally {
      loadingLinks = false;
      const available = Boolean(index.querySelector('[data-part-pdf-link]'));
      if (available && linkRetry === document.activeElement) {
        index.querySelector('input[type="search"]')?.focus({preventScroll: true});
      }
      if (linkState) linkState.hidden = available;
      if (linkMessage) linkMessage.textContent = available ? '' : '单份 PDF 链接暂时没加载出来。可以重试，或下载分谱压缩包。';
      if (linkRetry) {
        linkRetry.hidden = available;
        linkRetry.removeAttribute('aria-disabled');
      }
    }
  }

  linkRetry?.addEventListener('click', addPublishedLinks);
  void addPublishedLinks();
})();
