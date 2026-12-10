/* Native details remain usable without JavaScript. Close on escape/outside. */
(() => {
  'use strict';
  const menu = document.querySelector('.campus-nav-more');
  if (!menu) return;
  const summary = menu.querySelector('summary');
  const showSummary = () => summary.scrollIntoView({block: 'nearest', inline: 'nearest'});
  summary.addEventListener('focus', showSummary);
  window.addEventListener('resize', () => {
    if (document.activeElement === summary) showSummary();
  });
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && menu.open) {
      menu.open = false;
      summary.focus();
      showSummary();
    }
  });
  document.addEventListener('click', event => {
    if (!menu.contains(event.target)) menu.open = false;
  });
})();
