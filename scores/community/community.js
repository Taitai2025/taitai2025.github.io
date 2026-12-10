/* Explicit, local-only draft preparation. Nothing is sent in the background. */
(() => {
  'use strict';
  const globalStatus = document.querySelector('[data-community-status]');
  async function copyText(text, status, label, destination = '邮件或聊天中', preview = null) {
    try {
      if (!navigator.clipboard?.writeText) throw new Error('Clipboard unavailable');
      await navigator.clipboard.writeText(text);
      status.textContent = `${label}已复制，可粘贴到${destination}。`;
    } catch {
      if (preview) {
        preview.focus();
        preview.select();
        status.textContent = `已选中${label}，可以用复制快捷键或长按复制。`;
      } else {
        status.textContent = `请选中页面上的${label}，再用复制快捷键或长按复制。`;
      }
    }
  }
  for (const button of document.querySelectorAll('[data-copy]')) {
    button.hidden = false;
    button.addEventListener('click', () => copyText(button.dataset.copy, globalStatus, button.dataset.copyLabel || '内容'));
  }
  for (const form of document.querySelectorAll('[data-community-draft]')) {
    const submit = form.querySelector('[data-draft-submit]');
    const result = form.querySelector('[data-draft-result]');
    const preview = form.querySelector('[data-draft-text]');
    const status = form.querySelector('[data-draft-status]');
    const letter = form.querySelector('[data-draft-mail]');
    const mailNote = form.querySelector('[data-draft-mail-note]');
    const privateFields = new Set([...form.querySelectorAll('[data-private-draft]')].map(field => field.name));
    const privateDetails = form.querySelector('[data-draft-private]');
    const privatePreview = privateDetails?.querySelector('[data-draft-private-text]');
    let draft = '';
    let privateDraft = '';
    const title = form.dataset.communityDraft;
    const recipient = form.dataset.recipient;
    if (!/^[\w.+-]+@[\w.-]+\.[a-z]{2,}$/i.test(recipient)) continue;
    form.querySelector('fieldset').disabled = false;
    submit.hidden = false;
    // The query carries only public catalogue metadata, never a password.
    if (title === '谱件查阅与交流') {
      const params = new URLSearchParams(location.search);
      for (const [param, field] of [['work', '作品名称'], ['version', '谱件版本']]) {
        const input = form.elements.namedItem(field);
        if (input && !input.value) input.value = (params.get(param) || '').replace(/[\u0000-\u001f]/g, ' ').slice(0, input.maxLength);
      }
    }
    const shareSource = form.querySelector('[data-share-source]');
    if (shareSource) {
      const types = {event: '演出线索', resource: '公开资源', rehearsal: '排练经验', correction: '谱件勘误', idea: '社区建议'};
      const select = form.querySelector('[data-share-type]');
      const value = types[new URLSearchParams(location.search).get('type')];
      if (value) select.value = value;
      const input = shareSource.querySelector('textarea');
      const required = shareSource.querySelector('[data-share-link-required]');
      const hint = shareSource.querySelector('small');
      function explainSource() {
        input.required = select.value === '演出线索' || select.value === '公开资源';
        input.setCustomValidity('');
        required.hidden = !input.required;
        hint.textContent = input.required ? '请贴上谱本、教程或演出公告的原网页。'
          : '知道出处时可以贴上原网页。';
      }
      select.addEventListener('change', explainSource);
      form.addEventListener('reset', () => queueMicrotask(explainSource));
      explainSource();
    }
    function clearDraft() {
      if (!draft) return;
      draft = '';
      privateDraft = '';
      preview.value = '';
      if (privateDetails) {
        privateDetails.open = false;
        privateDetails.hidden = true;
        privatePreview.value = '';
      }
      result.hidden = true;
      letter.removeAttribute('href');
      status.textContent = `更新内容后，点“${submit.textContent.trim()}”即可生成新草稿。`;
    }
    form.addEventListener('input', event => {
      if (event.target.setCustomValidity) event.target.setCustomValidity('');
      if (!result.contains(event.target)) clearDraft();
    });
    form.addEventListener('change', event => { if (!result.contains(event.target)) clearDraft(); });
    form.addEventListener('reset', clearDraft);
    form.addEventListener('submit', event => {
      event.preventDefault();
      for (const field of form.querySelectorAll('[required]')) {
        if (field.type === 'checkbox') continue;
        field.setCustomValidity(field.value.trim() ? '' : '请填写这一项。');
      }
      if (shareSource) {
        const input = shareSource.querySelector('textarea');
        const links = input.value.trim().split(/\s+/).filter(Boolean);
        const valid = links.every(link => {
          try {
            const address = new URL(link);
            return /^https?:\/\//i.test(link) && Boolean(address.hostname);
          } catch {
            return false;
          }
        });
        if (!valid) input.setCustomValidity('请填写以 https:// 或 http:// 开头的网页地址，每行一个。');
      }
      if (!form.reportValidity()) return;
      const entries = [...new FormData(form)].map(([name, value]) => [name, String(value).trim()]).filter(([, value]) => value);
      const formatDraft = fields => [`国乐谱汇 · ${title}`,
        ...fields.map(([name, value]) => `${name}：\n${value}`),
        '图片和附件可以随邮件或消息一并发送。'].join('\n\n');
      draft = formatDraft(entries.filter(([name]) => !privateFields.has(name)));
      privateDraft = privateDetails ? formatDraft(entries) : draft;
      const hasSeparateMail = privateDraft !== draft;
      if (privateDetails) {
        privateDetails.hidden = !hasSeparateMail;
        privatePreview.value = hasSeparateMail ? privateDraft : '';
      }
      preview.value = draft;
      result.hidden = false;
      const subject = `国乐谱汇 · ${title} · ${form.elements.namedItem('乐团名称')?.value || form.elements.namedItem('作品名称')?.value || ''}`.slice(0, 180);
      const full = `mailto:${recipient}?subject=${encodeURIComponent(subject)}&body=${encodeURIComponent(privateDraft)}`;
      if (full.length <= 1800) {
        letter.href = full;
        mailNote.textContent = hasSeparateMail
          ? '打开邮件后，检查正文里的回复方式，附上需要发送的图片或文件即可。'
          : '打开邮件后，检查草稿，再添上要发送的图片或附件。';
      } else {
        letter.href = `mailto:${recipient}?subject=${encodeURIComponent(subject)}`;
        mailNote.textContent = hasSeparateMail
          ? '请展开下方的邮件正文，复制到收件人和主题已填好的邮件里。'
          : '请把草稿复制到邮件正文，或把下载的草稿作为附件。收件人和主题已填好。';
      }
      status.textContent = privateDetails ? '草稿已准备好，可以贴到讨论区或用邮件发送。'
        : '草稿已准备好，可以用邮件、微信或 QQ 发送。';
      result.querySelector('[data-draft-heading]').focus();
    });
    form.querySelector('[data-copy-draft]').addEventListener('click', () => {
      if (draft) copyText(draft, status, privateDetails ? '公开草稿' : '草稿',
                          privateDetails ? '讨论区' : '邮件或聊天中', preview);
    });
    privateDetails?.querySelector('[data-copy-private-draft]').addEventListener('click', () => {
      if (privateDraft && !privateDetails.hidden) copyText(privateDraft, status, '邮件正文', '邮件中', privatePreview);
    });
    form.querySelector('[data-download-draft]').addEventListener('click', () => {
      if (!draft) return;
      const url = URL.createObjectURL(new Blob(['\ufeff' + draft + '\n'], {type: 'text/plain;charset=utf-8'}));
      const a = document.createElement('a');
      a.href = url;
      a.download = `国乐谱汇_${title}.txt`;
      a.click();
      setTimeout(() => URL.revokeObjectURL(url), 1000);
      status.textContent = '可把下载的草稿作为邮件或聊天附件。';
    });
  }
})();
