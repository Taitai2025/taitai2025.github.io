/* Passwords and decrypted catalogue data live only in this page's memory. */
export const SESSION_MILLISECONDS = 8 * 60 * 60 * 1000;
const CATALOGUE_URL = new URL('./catalog.enc.json', import.meta.url);
const TAGS = new Set('DIV SPAN BUTTON SECTION NAV A P H1 H2 H3 DL DT DD STRONG TIME ASIDE FORM LABEL INPUT SELECT OPTION NOSCRIPT UL LI DETAILS SUMMARY SVG CIRCLE PATH'.split(' '));
const ATTRIBUTES = new Set('id class role hidden tabindex href target rel type name value for maxlength autocomplete placeholder datetime width height viewbox fill cx cy r d stroke stroke-width stroke-linecap'.split(' '));
const DATA_ATTRIBUTES = new Set('score-id title search ensemble resolution pages scope order collections sequences collection jm-preview jm-download jm-lock jm-download-bar jm-download-text jm-download-cancel jfs-filters jfs-clear jfs-prev jfs-next'.split(' '));

function permittedLink(value, base) {
  let url;
  try { url = new URL(value, base); } catch { return false; }
  if (url.username || url.password) return false;
  const current = new URL(base);
  if (url.origin === current.origin) {
    return ((value.startsWith('?') || value.startsWith('#')) && url.pathname === current.pathname)
      || (value.startsWith('/scores/') && !/%2e|\\/i.test(value) && !value.split('/').includes('..'));
  }
  return url.protocol === 'https:' && !url.search && !url.hash && !url.port
    && ((url.hostname === 'www.bilibili.com' && /^\/video\/BV[A-Za-z0-9]{10}\/?$/.test(url.pathname))
      || (url.hostname === 'space.bilibili.com' && url.pathname === '/520186738/'));
}

export function readerFragment(html, files, document, base = document.baseURI) {
  if (typeof html !== 'string' || html.length > 8_000_000) throw new Error('Invalid reader');
  const template = document.createElement('template');
  template.innerHTML = html;
  for (const element of template.content.querySelectorAll('*')) {
    if (!TAGS.has(element.tagName.toUpperCase())) throw new Error('Invalid reader element');
    for (const attribute of element.attributes) {
      const name = attribute.name.toLowerCase();
      if (!(ATTRIBUTES.has(name) || /^aria-[a-z-]+$/.test(name)
        || (name.startsWith('data-') && DATA_ATTRIBUTES.has(name.slice(5))))) throw new Error('Invalid reader attribute');
      if (name === 'href' && !permittedLink(attribute.value, base)) throw new Error('Invalid reader link');
      if (name === 'target' && attribute.value !== '_blank') throw new Error('Invalid reader target');
      if ((name === 'fill' || name === 'stroke') && !['none', 'currentColor'].includes(attribute.value)) throw new Error('Invalid reader graphic');
    }
  }
  const rows = [...template.content.querySelectorAll('[data-score-id]')];
  const seen = new Set();
  if (rows.length !== files.size || rows.length < 1) throw new Error('Catalogue count mismatch');
  for (const row of rows) {
    const id = row.dataset.scoreId;
    if (!/^BV[A-Za-z0-9]{10}$/.test(id) || !files.has(id) || seen.has(id)) throw new Error('Invalid catalogue record');
    seen.add(id);
    for (const attribute of ['data-jm-preview', 'data-jm-download']) {
      const buttons = row.querySelectorAll('button[' + attribute + ']');
      if (buttons.length !== 1 || buttons[0].getAttribute(attribute) !== id || buttons[0].type !== 'button') throw new Error('Invalid catalogue action');
    }
  }
  if (template.content.querySelectorAll('[data-jm-preview]').length !== rows.length
    || template.content.querySelectorAll('[data-jm-download]').length !== rows.length
    || template.content.querySelectorAll('[data-jm-lock]').length !== 1) throw new Error('Invalid catalogue controls');
  return template.content;
}

function filenameFor(row) {
  const title = (row.dataset.title || '总谱').replace(/[\\/:*?"<>|\u0000-\u001f]/g, ' ').trim().slice(0, 100);
  return `${title || '总谱'}-${row.dataset.scoreId}.pdf`;
}

export async function initVaultApp({document = globalThis.document, window = globalThis.window, dependencies} = {}) {
  const gate = document.querySelector('[data-jm-gate-panel]');
  const form = gate?.querySelector('[data-jm-gate]');
  const input = document.getElementById('jfs-access-password');
  const submit = form?.querySelector('button[type="submit"]');
  const status = document.getElementById('jfs-gate-status');
  const mount = document.getElementById('jm-reader');
  if (!gate || !form || !input || !submit || !status || !mount) return;
  const lifetime = new window.AbortController();
  let session;
  let generation = 0;
  let pending;
  let expiry;
  let ready = false;
  let busy = false;
  let api;
  const message = (text, error = false) => {
    status.textContent = text;
    status.toggleAttribute('data-error', error);
  };

  function lock(text = '已退出内部参考。再次查阅时请输入访问密码。', focus = true) {
    generation += 1;
    pending?.abort();
    pending = undefined;
    clearTimeout(expiry);
    const previous = session;
    session = undefined;
    previous?.preview.dispose();
    previous?.download?.controller.abort();
    previous?.download?.reader.dispose();
    previous?.disposeCatalogue();
    previous?.files.clear();
    mount.replaceChildren();
    mount.hidden = true;
    gate.hidden = false;
    input.value = '';
    input.disabled = !ready;
    submit.disabled = !ready;
    busy = false;
    try { window.history.replaceState(null, '', window.location.pathname); } catch { /* No state is persisted. */ }
    message(text);
    if (focus) input.focus({preventScroll: true});
  }

  function checkExpiry() {
    if (session && Date.now() >= session.expiresAt) {
      lock('本次查阅已满 8 小时，请重新输入访问密码。');
      return false;
    }
    return Boolean(session);
  }

  async function unlock(event) {
    event.preventDefault();
    if (!ready || busy) return;
    let password = input.value;
    input.value = '';
    if (!password || password.length > 256) {
      password = '';
      message('请输入访问密码。', true);
      input.focus();
      return;
    }
    busy = true;
    input.disabled = true;
    submit.disabled = true;
    message('正在打开内部目录…');
    const attempt = ++generation;
    const controller = new window.AbortController();
    const timeout = setTimeout(() => controller.abort(), 60_000);
    pending = controller;
    try {
      const response = await window.fetch(CATALOGUE_URL.href, {credentials: 'omit', cache: 'no-store', redirect: 'error', signal: controller.signal});
      if (!response.ok) throw new Error('Encrypted catalogue unavailable');
      const encoded = await response.text();
      if (encoded.length > 16_000_000) throw new Error('Encrypted catalogue too large');
      const decrypting = api.decryptCatalogue(password, JSON.parse(encoded));
      password = '';
      const decoded = await decrypting;
      if (generation !== attempt) return;
      if (controller.signal.aborted) throw new Error('Unlock timed out');
      const files = new Map(Object.entries(decoded.files));
      const fragment = readerFragment(decoded.html, files, document, window.location.href);
      mount.replaceChildren(fragment);
      const disposeCatalogue = api.initCatalogue(mount);
      const preview = api.createPdfPreview({document, window, onDownload: id => startDownload(id)});
      session = {files, disposeCatalogue, preview, expiresAt: Date.now() + SESSION_MILLISECONDS, download: undefined};
      gate.hidden = true;
      mount.hidden = false;
      const opened = session;
      expiry = setTimeout(() => {
        if (session === opened) lock('本次查阅已满 8 小时，请重新输入访问密码。');
      }, SESSION_MILLISECONDS);
      document.getElementById('jfs-heading')?.focus({preventScroll: true});
    } catch {
      if (generation !== attempt) return;
      mount.replaceChildren();
      message(controller.signal.aborted ? '连接超时，请检查网络后重试。' : '暂时无法打开目录。请确认访问密码与网络后重试。', true);
    } finally {
      clearTimeout(timeout);
      password = '';
      if (generation === attempt) {
        busy = false;
        pending = undefined;
        input.disabled = !ready;
        submit.disabled = !ready;
        if (!session) input.focus();
      }
    }
  }

  async function startDownload(id) {
    if (!checkExpiry()) return;
    const current = session;
    const descriptor = current.files.get(id);
    const row = mount.querySelector('[data-score-id="' + id + '"]');
    if (!descriptor || !row) return;
    const bar = mount.querySelector('[data-jm-download-bar]');
    const text = bar.querySelector('[data-jm-download-text]');
    const cancel = bar.querySelector('[data-jm-download-cancel]');
    bar.hidden = false;
    if (current.download) {
      text.textContent = '已有一份 PDF 正在下载，请等待完成或取消后重试。';
      return;
    }
    const controller = new window.AbortController();
    const reader = api.createVaultFileReader(descriptor, {signal: controller.signal});
    const job = {controller, reader};
    current.download = job;
    cancel.hidden = false;
    text.textContent = '正在准备下载…';
    try {
      await api.downloadPdf(reader, {
        filename: filenameFor(row), bytes: descriptor.bytes, sha256: descriptor.sha256, signal: controller.signal,
        onProgress: progress => {
          if (session !== current || current.download !== job) return;
          const loaded = typeof progress === 'number' ? progress : progress.loaded;
          if (Number.isFinite(loaded)) text.textContent = `正在下载：${Math.min(100, Math.floor(100 * loaded / descriptor.bytes))}%`;
        },
      });
      if (session === current) text.textContent = 'PDF 已交给浏览器保存。打开文件时仍需输入原有 PDF 密码。';
    } catch (error) {
      if (session === current) text.textContent = controller.signal.aborted ? '下载已取消。'
        : error?.message === '当前浏览器暂不支持大文件下载。请用新版 Chrome 或 Edge 打开此页面后重试。' ? error.message
          : '下载未完成。请检查网络后重试；较大的文件需要更长时间。';
    } finally {
      reader.dispose();
      if (session === current && current.download === job) {
        current.download = undefined;
        cancel.hidden = true;
      }
    }
  }

  form.addEventListener('submit', unlock, {signal: lifetime.signal});
  mount.addEventListener('click', event => {
    const target = event.target.closest?.('button');
    if (!target || !mount.contains(target)) return;
    if (target.hasAttribute('data-jm-lock')) { lock(); return; }
    if (!checkExpiry()) return;
    if (target.hasAttribute('data-jm-download-cancel')) { session.download?.controller.abort(); return; }
    const id = target.dataset.jmPreview || target.dataset.jmDownload;
    if (!id || !session.files.has(id)) return;
    if (target.hasAttribute('data-jm-download')) { void startDownload(id); return; }
    const row = target.closest('[data-score-id]');
    if (!row || row.dataset.scoreId !== id) return;
    session.preview.open({id, title: row.dataset.title || '总谱', descriptor: session.files.get(id)}, target);
  }, {signal: lifetime.signal});
  document.addEventListener('visibilitychange', checkExpiry, {signal: lifetime.signal});
  window.addEventListener('pagehide', () => lock('请重新输入访问密码。', false), {signal: lifetime.signal});

  try {
    if (!dependencies && (!window.isSecureContext || !window.crypto?.subtle)) throw new Error('Unsupported cryptography');
    if (dependencies) api = dependencies;
    else {
      const [crypto, catalogue, preview, download] = await Promise.all([
        import('./vault-crypto.mjs?v=1c44cb302032'), import('./catalog.js'), import('./preview.mjs'), import('./download.mjs'),
      ]);
      api = {...crypto, ...catalogue, ...preview, ...download};
    }
    if (lifetime.signal.aborted) return;
    ready = true;
    input.disabled = false;
    submit.disabled = false;
    message('输入访问密码即可进入。');
  } catch {
    message('此浏览器暂时无法准备访问入口。请刷新页面，或使用较新版本的浏览器。', true);
  }
  return {lock, dispose() { lock('请重新输入访问密码。', false); lifetime.abort(); ready = false; input.disabled = true; submit.disabled = true; }};
}

if (typeof document !== 'undefined' && document.querySelector('[data-jm-gate]')) void initVaultApp();
