/* Native details remain usable without JavaScript. Close on escape/outside. */
(() => {
  'use strict';
  const menu = document.querySelector('.campus-nav-more');
  if (!menu) return;
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && menu.open) {
      menu.open = false;
      menu.querySelector('summary').focus();
    }
  });
  document.addEventListener('click', event => {
    if (!menu.contains(event.target)) menu.open = false;
  });
})();
