/* The full navigation stays available if scripts are blocked. */
(() => {
  'use strict';
  const header = document.querySelector('.site-header');
  const menu = header?.querySelector('.campus-nav-more');
  if (!menu) return;
  const nav = header.querySelector('.nav');
  const button = header.querySelector('.menu-toggle');
  const summary = menu.querySelector('summary');
  const narrow = window.matchMedia?.('(max-width: 67rem)');
  const showSummary = () => summary.scrollIntoView({ block: 'nearest', inline: 'nearest' });
  const expanded = () => button?.getAttribute('aria-expanded') === 'true';
  function setOpen(open) {
    button?.setAttribute('aria-expanded', String(open));
    header.classList.toggle('menu-open', open);
    if (!open) menu.open = false;
  }
  function configure() {
    if (!button || !narrow) return;
    const inNav = nav.contains(document.activeElement);
    const onButton = button === document.activeElement;
    button.hidden = !narrow.matches;
    header.classList.toggle('compact-nav', narrow.matches);
    setOpen(narrow.matches && inNav);
    if (!narrow.matches && onButton) nav.querySelector('a')?.focus();
  }
  configure();
  button?.addEventListener('click', () => setOpen(!expanded()));
  narrow?.addEventListener?.('change', configure);
  summary.addEventListener('focus', showSummary);
  window.addEventListener('resize', () => {
    if (document.activeElement === summary) showSummary();
  });
  document.addEventListener('keydown', event => {
    if (event.key !== 'Escape') return;
    if (menu.open) {
      menu.open = false;
      summary.focus();
      showSummary();
    } else if (expanded()) {
      setOpen(false);
      button.focus();
    }
  });
  function dismiss(event) {
    if (!menu.contains(event.target)) menu.open = false;
    if (expanded() && !nav.contains(event.target) && !button.contains(event.target)) setOpen(false);
  }
  document.addEventListener('click', dismiss);
  document.addEventListener('focusin', dismiss);
  nav.addEventListener('click', event => {
    if (event.target.closest('a')) setOpen(false);
  });
})();

/* Small screens keep the keyword, city and time within reach. Secondary
   filters stay visible when a shared search URL already uses them. */
(() => {
  const media = window.matchMedia?.('(max-width: 740px)');
  if (!media) return;
  const calendar = document.querySelector('#event-filters');
  const form = calendar || document.querySelector('form.tools[data-filters]');
  if (!form) return;
  const host = calendar || form.querySelector('.filters');
  if (!host) return;
  const fields = [...host.querySelectorAll(calendar ? 'select[name="kind"],select[name="freshness"]' : 'select[name]')];
  if (!fields.length || fields.some(node=>!node.closest('label'))) return;
  const labels = fields.map(el=>el.closest('label'));
  labels.forEach((el,i)=>{ if(!el.id)el.id='extra-filter-'+i; });
  const refine = document.createElement('button');
  refine.type='button';
  refine.className='filter-refine';
  refine.setAttribute('aria-controls',labels.map(el=>el.id).join(' '));
  const count = () => fields.filter(f=>f.value).length;
  let show = Boolean(count());
  function redraw() {
    const open = !media.matches || show;
    const n=count();
    refine.hidden=!media.matches;
    refine.setAttribute('aria-expanded',String(open));
    const label=calendar?'更多筛选':'筛选条件';
    refine.textContent = (open?'收起筛选':label) + (!open && n?'（'+n+'）':'');
    labels.forEach(label=>{label.hidden=!open;});
  }
  refine.addEventListener('click',()=>{show=!show;redraw();});
  form.addEventListener('change',redraw);
  form.addEventListener('reset',()=>setTimeout(()=>{show=false;redraw();},0));
  media.addEventListener?.('change',redraw);
  host.insertBefore(refine,labels[0]);
  redraw();
})();
