/* Offline progressive enhancement: archive content and evidence are in HTML. */
(() => {
  'use strict';
  const normalize = value => String(value || '').normalize('NFKC').toLocaleLowerCase().trim();
  document.querySelectorAll('[data-archive-filter]').forEach(root => {
    const form = root.querySelector('[data-archive-form]');
    const query = form?.querySelector('[data-archive-query]');
    const year = form?.querySelector('[data-archive-year]');
    const category = form?.querySelector('[data-archive-category]');
    const status = root.querySelector('[data-archive-status]');
    const empty = root.querySelector('[data-archive-empty]');
    const entries = [...root.querySelectorAll('[data-archive-entry]')];
    if (!form || !query || !year || !category || !status || !empty) return;
    const indexed = entries.map(node => ({node, search: normalize(node.dataset.search), years: (node.dataset.years || node.dataset.year).split(/\s+/u), category: node.dataset.category}));
    const yearValues = new Set([...year.options].map(x => x.value));
    const categoryValues = new Set([...category.options].map(x => x.value));
    const more = document.createElement('div');
    more.className = 'archive-more';
    const button = document.createElement('button');
    button.type = 'button';
    button.className = 'button';
    button.textContent = '继续查看活动';
    more.append(button);
    root.querySelector('.archive-event-grid').after(more);
    let limit = 18;
    function update(writeURL = true) {
      const terms = normalize(query.value).split(/\s+/u).filter(Boolean);
      const filtering = terms.length > 0 || year.value || category.value;
      let matched = 0, shown = 0;
      indexed.forEach(item => {
        const match = (!year.value || item.years.includes(year.value)) && (!category.value || item.category === category.value) && terms.every(term => item.search.includes(term));
        if (match) matched++;
        const visible = match && (filtering || shown < limit);
        item.node.hidden = !visible;
        if (visible) shown++;
      });
      status.textContent = `显示 ${shown} 项活动 · ${matched} 项匹配 · 共 ${entries.length} 项档案`;
      empty.hidden = matched > 0;
      more.hidden = shown >= matched;
      button.textContent = `继续查看活动（还有 ${matched - shown} 项）`;
      if (writeURL) {
        try {
          const url = new URL(location.href);
          for (const [key,value] of [['aq',query.value.trim().slice(0,180)],['ay',year.value],['ac',category.value]]) {
            if (value) url.searchParams.set(key,value); else url.searchParams.delete(key);
          }
          history.replaceState(history.state,'',url);
        } catch { /* Local file viewing still supports filtering. */ }
      }
    }
    function readURL() {
      const p = new URLSearchParams(location.search);
      query.value = (p.get('aq') || '').slice(0,180);
      year.value = yearValues.has(p.get('ay')) ? p.get('ay') : '';
      category.value = categoryValues.has(p.get('ac')) ? p.get('ac') : '';
      limit = 18;
      update(false);
    }
    function reset() {query.value='';year.value='';category.value='';limit=18;update();query.focus();}
    query.addEventListener('input',() => {limit=18;update();});
    year.addEventListener('change',() => {limit=18;update();});
    category.addEventListener('change',() => {limit=18;update();});
    form.addEventListener('submit',event => {event.preventDefault();update();});
    form.addEventListener('reset',event => {event.preventDefault();reset();});
    root.querySelectorAll('[data-archive-reset]').forEach(node => node.addEventListener('click',reset));
    button.addEventListener('click',() => {
      const previousCount = entries.filter(node => !node.hidden).length;
      limit+=18;
      update(false);
      entries.filter(node => !node.hidden)[previousCount]?.querySelector('h3 a')?.focus();
    });
    window.addEventListener('popstate',readURL);
    readURL();
    form.hidden = false;
  });
  document.querySelectorAll('[data-archive-source-toggle]').forEach(button => {
    const list = document.getElementById(button.getAttribute('aria-controls'));
    if (!list) return;
    const setExpanded = expanded => {
      list.hidden = !expanded;
      button.setAttribute('aria-expanded', String(expanded));
      button.textContent = `${expanded ? '收起' : '展开'} ${button.dataset.count} 项来源`;
    };
    setExpanded(false);
    button.hidden = false;
    button.addEventListener('click',() => setExpanded(button.getAttribute('aria-expanded') !== 'true'));
  });
})();
