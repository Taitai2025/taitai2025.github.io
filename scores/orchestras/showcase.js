/* Progressive enhancement only: every story, photograph and link is in HTML. */
(() => {
  'use strict';
  const normalize = value => String(value || '').normalize('NFKC').toLocaleLowerCase().trim();

  function enhanceFilter(root) {
    const form = root.querySelector('[data-showcase-form]');
    const input = form?.querySelector('[data-showcase-search]');
    const select = form?.querySelector('[data-showcase-select]');
    const status = root.querySelector('[data-showcase-status]');
    const empty = root.querySelector('[data-showcase-empty]');
    const entries = [...root.querySelectorAll('[data-showcase-entry]')];
    if (!form || !input || !select || !status || !empty) return;
    const queryKey = root.dataset.queryKey;
    const facetKey = root.dataset.facetKey;
    const unit = root.dataset.unit;
    const allowed = new Set([...select.options].map(option => option.value));
    const indexed = entries.map(node => ({
      node, search: normalize(node.dataset.search), facet: node.dataset[facetKey],
      exactNames: (node.dataset.exactNames ? JSON.parse(node.dataset.exactNames) : []).map(normalize)
    }));

    function update({writeURL = true} = {}) {
      const query = normalize(input.value);
      const terms = query.split(/\s+/u).filter(Boolean);
      const eligible = entry => !select.value || entry.facet === select.value;
      const useExactMatch = query && indexed.some(entry => eligible(entry) && entry.exactNames.includes(query));
      let count = 0;
      indexed.forEach(entry => {
        const {node, search, exactNames} = entry;
        const match = eligible(entry) && (useExactMatch ? exactNames.includes(query) : terms.every(term => search.includes(term)));
        node.hidden = !match;
        if (match) count += 1;
      });
      status.textContent = `显示 ${count} / ${entries.length} ${unit}`;
      empty.hidden = count !== 0;
      if (writeURL) {
        try {
          const url = new URL(window.location.href);
          const query = input.value.trim().slice(0, input.maxLength);
          if (query) url.searchParams.set(queryKey, query);
          else url.searchParams.delete(queryKey);
          if (select.value) url.searchParams.set(facetKey, select.value);
          else url.searchParams.delete(facetKey);
          window.history.replaceState(window.history.state, '', url);
        } catch {
          // Filtering still works in local files or restricted history contexts.
        }
      }
    }

    function readURL() {
      const params = new URLSearchParams(window.location.search);
      input.value = (params.get(queryKey) || '').slice(0, input.maxLength);
      const selected = params.get(facetKey) || '';
      select.value = allowed.has(selected) ? selected : '';
      update({writeURL: false});
    }

    function reset() {
      input.value = '';
      select.value = '';
      update();
      input.focus();
    }

    input.addEventListener('input', () => update());
    select.addEventListener('change', () => update());
    form.addEventListener('submit', event => { event.preventDefault(); update(); });
    form.addEventListener('reset', event => { event.preventDefault(); reset(); });
    root.querySelectorAll('[data-showcase-reset]').forEach(button => button.addEventListener('click', reset));
    window.addEventListener('popstate', readURL);
    readURL();
    form.hidden = false;
  }

  function enhanceGallery(root) {
    const track = root.querySelector('[data-gallery-track]');
    const slides = [...root.querySelectorAll('[data-gallery-slide]')];
    const controls = root.querySelector('[data-gallery-controls]');
    const previous = root.querySelector('[data-gallery-prev]');
    const next = root.querySelector('[data-gallery-next]');
    const dots = [...root.querySelectorAll('[data-gallery-to]')];
    const status = root.querySelector('[data-gallery-status]');
    if (!track || slides.length < 2 || !controls || !previous || !next || !status) return;
    let current = 0;
    let scrollTimer;
    const reducedMotion = () => window.matchMedia?.('(prefers-reduced-motion: reduce)').matches ?? true;

    function render(index) {
      current = Math.max(0, Math.min(slides.length - 1, index));
      previous.disabled = current === 0;
      next.disabled = current === slides.length - 1;
      dots.forEach((dot, position) => {
        if (position === current) dot.setAttribute('aria-current', 'true');
        else dot.removeAttribute('aria-current');
      });
      const caption = slides[current].querySelector('h3')?.textContent || '';
      const message = `${current + 1} / ${slides.length} · ${caption}`;
      if (status.textContent !== message) status.textContent = message;
    }

    function nearest() {
      const left = track.getBoundingClientRect().left;
      const distances = slides.map(slide => Math.abs(slide.getBoundingClientRect().left - left));
      return distances.indexOf(Math.min(...distances));
    }

    function go(index) {
      const bounded = Math.max(0, Math.min(slides.length - 1, index));
      const left = Math.max(0, track.scrollLeft + slides[bounded].getBoundingClientRect().left - track.getBoundingClientRect().left);
      render(bounded);
      if (typeof track.scrollTo === 'function') track.scrollTo({left, behavior: reducedMotion() ? 'auto' : 'smooth'});
      else track.scrollLeft = left;
    }

    previous.addEventListener('click', () => go(current - 1));
    next.addEventListener('click', () => go(current + 1));
    dots.forEach(button => button.addEventListener('click', () => go(Number(button.dataset.galleryTo))));
    track.addEventListener('keydown', event => {
      if (event.target !== track || event.altKey || event.ctrlKey || event.metaKey) return;
      const destination = {ArrowLeft: current - 1, ArrowRight: current + 1, Home: 0, End: slides.length - 1}[event.key];
      if (destination === undefined) return;
      event.preventDefault();
      go(destination);
    });
    track.addEventListener('scroll', () => {
      window.clearTimeout(scrollTimer);
      scrollTimer = window.setTimeout(() => render(nearest()), 130);
    }, {passive: true});
    window.addEventListener('resize', () => render(nearest()));
    slides.forEach(slide => {
      const img = slide.querySelector('img');
      const fallback = slide.querySelector('[data-image-error]');
      if (!img || !fallback) return;
      const showError = () => { img.classList.add('is-unavailable'); fallback.hidden = false; };
      const clearError = () => { img.classList.remove('is-unavailable'); fallback.hidden = true; };
      img.addEventListener('error', showError);
      img.addEventListener('load', clearError);
      if (img.complete && img.naturalWidth === 0) showError();
    });
    render(0);
    controls.hidden = false;
  }

  function enhancePhotoStory(root) {
    const stack = root.querySelector('[data-photo-stack]');
    const frames = [...root.querySelectorAll('[data-photo-frame]')];
    const controls = root.querySelector('[data-photo-controls]');
    const toggle = root.querySelector('[data-photo-toggle]');
    const previous = root.querySelector('[data-photo-prev]');
    const next = root.querySelector('[data-photo-next]');
    const count = root.querySelector('[data-photo-count]');
    const announcement = root.querySelector('[data-photo-announcement]');
    if (!stack || frames.length < 2 || !controls || !toggle || !previous || !next || !count || !announcement) return;
    const motion = window.matchMedia?.('(prefers-reduced-motion: reduce)');
    const reduced = () => motion?.matches ?? true;
    const interval = Math.max(9000, Math.min(20000, Number(root.dataset.photoInterval) || 10000));
    let current = 0;
    let paused = false;
    let hovered = false;
    let inView = true;
    let pending = null;
    let pointerToggleAction = null;
    let timer;
    const unavailable = new Set();

    function announce(message, visible = false) {
      announcement.textContent = message;
      announcement.classList.toggle('sr-only', !visible);
    }
    function stop() { window.clearTimeout(timer); }
    function mayPlay() { return !paused && !hovered && inView && !document.hidden && !reduced(); }
    function schedule() {
      stop();
      if (!mayPlay() && pending && !pending.manual) clearTransition();
      if (mayPlay() && !pending) timer = window.setTimeout(() => go(current + 1, false), interval);
    }
    function playbackState() {
      toggle.disabled = reduced();
      toggle.textContent = reduced() ? '自动切换已关闭' : paused ? '播放自动切换' : '暂停自动切换';
      root.dataset.photoPlayback = reduced() || paused ? 'paused' : 'playing';
      schedule();
    }
    function clearTransition() {
      if (!pending) return;
      window.clearTimeout(pending.timer);
      frames[pending.target].classList.remove('is-entering');
      pending = null;
    }
    function pauseRotation() {
      paused = true;
      if (pending && !pending.manual) clearTransition();
      playbackState();
    }
    function expose(index) {
      frames.forEach((frame, n) => {
        frame.classList.toggle('is-current', n === index);
        frame.classList.remove('is-entering');
        frame.setAttribute('aria-hidden', n === index ? 'false' : 'true');
        frame.toggleAttribute('inert', n !== index);
        frame.querySelectorAll('a,button').forEach(node => {
          if (n === index) node.removeAttribute('tabindex');
          else node.setAttribute('tabindex', '-1');
        });
      });
      current = index;
      count.textContent = `${index + 1} / ${frames.length}`;
    }
    async function ready(image) {
      if (!image) throw new Error('Missing image');
      image.loading = 'eager';
      if (!image.hasAttribute('src') && image.dataset.photoSrc) {
        image.src = image.dataset.photoSrc;
      }
      if (typeof image.decode === 'function') {
        let decodeTimeout;
        try {
          await Promise.race([image.decode(), new Promise((resolve, reject) => {
            decodeTimeout = window.setTimeout(() => reject(new Error('Image unavailable')), 8000);
          })]);
        } finally { window.clearTimeout(decodeTimeout); }
        if (image.naturalWidth > 0) return;
        throw new Error('Image unavailable');
      }
      if (image.complete) {
        if (image.naturalWidth > 0) return;
        throw new Error('Image unavailable');
      }
      await new Promise((resolve, reject) => {
        const timeout = window.setTimeout(() => done(false), 8000);
        const loaded = () => done(image.naturalWidth > 0);
        const failed = () => done(false);
        function done(ok) {
          window.clearTimeout(timeout);
          image.removeEventListener('load', loaded);
          image.removeEventListener('error', failed);
          if (ok) resolve(); else reject(new Error('Image unavailable'));
        }
        image.addEventListener('load', loaded, {once: true});
        image.addEventListener('error', failed, {once: true});
      });
    }
    async function go(index, manual = true) {
      if (manual) pauseRotation();
      if (pending) return;
      const target = (index + frames.length) % frames.length;
      if (target === current) return;
      if (!manual && unavailable.has(target)) {
        paused = true;
        announce('这张照片没加载出来。可以换一张试试。', true);
        playbackState();
        return;
      }
      const transition = {target, manual};
      pending = transition;
      stop();
      try {
        await ready(frames[target].querySelector('img'));
      } catch {
        if (pending !== transition) return;
        unavailable.add(target);
        clearTransition();
        paused = true;
        announce('这张照片没加载出来。可以换一张试试。', true);
        playbackState();
        return;
      }
      if (pending !== transition) return;
      unavailable.delete(target);
      if (!manual && !mayPlay()) {
        clearTransition();
        schedule();
        return;
      }
      function finish() {
        if (pending !== transition) return;
        clearTransition();
        expose(target);
        if (manual) announce(`第 ${target + 1} 张，共 ${frames.length} 张：${frames[target].querySelector('[data-photo-caption]')?.textContent || ''}`);
        schedule();
      }
      transition.finish = finish;
      if (reduced() || document.hidden) finish();
      else {
        // Keep the old photograph opaque behind the incoming one. Captions
        // switch only after the dissolve, so their text never overlaps.
        frames[target].classList.add('is-entering');
        transition.timer = window.setTimeout(finish, 1850);
      }
    }
    root.classList.add('is-enhanced');
    frames.forEach(frame => { frame.hidden = false; });
    expose(0);
    // A leading image may fail before this deferred script starts. Keep its
    // caption and controls available, with the same visible recovery message.
    frames.forEach((frame, index) => {
      const image = frame.querySelector('img');
      if (!image) return;
      const failed = () => {
        if (index !== current) return;
        pauseRotation();
        announce('当前照片没加载出来。可以用上一张或下一张继续看。', true);
      };
      image.addEventListener('error', failed);
      if (image.hasAttribute('src') && image.complete && image.naturalWidth === 0) failed();
    });
    previous.addEventListener('click', () => go(current - 1));
    next.addEventListener('click', () => go(current + 1));
    toggle.addEventListener('pointerdown', () => { pointerToggleAction = !paused; });
    toggle.addEventListener('click', event => {
      paused = event.detail > 0 && pointerToggleAction !== null ? pointerToggleAction : !paused;
      pointerToggleAction = null;
      announce(paused ? '自动切换已暂停。' : '自动切换已开始。');
      if (paused) pauseRotation();
      else playbackState();
    });
    // Keyboard focus also stops an automatic transfer that has already started.
    root.addEventListener('focusin', pauseRotation);
    root.addEventListener('pointerenter', () => { hovered = true; schedule(); });
    root.addEventListener('pointerleave', () => { hovered = false; schedule(); });
    stack.addEventListener('keydown', event => {
      if (event.target !== stack || event.altKey || event.ctrlKey || event.metaKey) return;
      const destination = {ArrowLeft: current - 1, ArrowRight: current + 1, Home: 0, End: frames.length - 1}[event.key];
      if (destination === undefined) return;
      event.preventDefault();
      go(destination);
    });
    document.addEventListener('visibilitychange', schedule);
    function motionChanged() {
      if (reduced() && pending?.manual && pending.finish) pending.finish();
      playbackState();
    }
    if (motion?.addEventListener) motion.addEventListener('change', motionChanged);
    else motion?.addListener?.(motionChanged);
    if (typeof window.IntersectionObserver === 'function') {
      const observer = new window.IntersectionObserver(entries => {
        inView = entries.some(entry => entry.isIntersecting);
        schedule();
      }, {threshold: .1});
      observer.observe(root);
    }
    controls.hidden = false;
    playbackState();
  }

  document.querySelectorAll('[data-showcase-filter]').forEach(enhanceFilter);
  document.querySelectorAll('[data-orchestra-gallery]').forEach(enhanceGallery);
  document.querySelectorAll('[data-photo-story]').forEach(enhancePhotoStory);
})();
