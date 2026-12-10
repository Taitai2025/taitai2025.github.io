const filters = document.querySelector('[data-filters]');
if (filters) {
  const search = filters.querySelector('input[type="search"]');
  const selectors = [...filters.querySelectorAll('select[name]')];
  const items = [...document.querySelectorAll('[data-entry]')];
  const groups = [...document.querySelectorAll('[data-filter-group]')];
  const status = document.querySelector('[data-filter-status]');
  const empty = document.querySelector('[data-filter-empty]');
  // Fall back to the previous search if an older cached page lacks the shared table.
  const foldHan = globalThis.GuoYueSearchFold || (value => value);
  const normalize = (value) => foldHan(value.normalize('NFKC')).toLocaleLowerCase().replace(/[《》「」『』“”‘’"'·•・]/g, '');
  const romanNumbers = new Map([
    ['i', '1'], ['ii', '2'], ['iii', '3'], ['iv', '4'], ['v', '5'], ['vi', '6'],
    ['vii', '7'], ['viii', '8'], ['ix', '9'], ['x', '10'], ['xi', '11'], ['xii', '12'],
  ]);
  // Ordinal units come only from explicit labels or generated directory aliases.
  // Bound the whole token, so movement 1 never becomes a prefix of movement 10.
  const sectionNumber = (value) => {
    const text = value.replace(/\s+/g, '').replace(/两/g, '二').replace(/〇/g, '零');
    let number;
    if (/^[0-9]+$/.test(text)) number = Number(text);
    else if (/^[ivxlcdm]+$/.test(text)) {
      const roman = {i: 1, v: 5, x: 10, l: 50, c: 100, d: 500, m: 1000};
      number = [...text].reduce((sum, char, index) => sum + (
        roman[char] < roman[text[index + 1]] ? -roman[char] : roman[char]), 0);
      let rest = number;
      let canonical = '';
      for (const [size, label] of [[1000, 'm'], [900, 'cm'], [500, 'd'], [400, 'cd'],
        [100, 'c'], [90, 'xc'], [50, 'l'], [40, 'xl'], [10, 'x'], [9, 'ix'], [5, 'v'], [4, 'iv'], [1, 'i']]) {
        while (rest >= size) { canonical += label; rest -= size; }
      }
      if (canonical !== text) return null;
    } else if (/^[零一二三四五六七八九]+$/.test(text)) {
      number = Number([...text].map(char => '零一二三四五六七八九'.indexOf(char)).join(''));
    } else if (/^(?:[一二三四五六七八九]百(?:零[一二三四五六七八九]|[一二三四五六七八九]十[一二三四五六七八九]?)?|[一二三四五六七八九]?十[一二三四五六七八九]?)$/.test(text)) {
      number = 0;
      let digit = 0;
      for (const char of text) {
        if ('十百'.includes(char)) { number += (digit || 1) * {十: 10, 百: 100}[char]; digit = 0; }
        else digit = '零一二三四五六七八九'.indexOf(char);
      }
      number += digit;
    }
    return Number.isSafeInteger(number) && number > 0 && number <= 999 ? number : null;
  };
  const canonicalSections = (value) => normalize(value).replace(
    /第\s*([0-9零〇一二两三四五六七八九十百ivxlcdm\s]+?)\s*(乐\s*章|分\s*曲|曲|段)/gu,
    (original, digits, suffix) => {
      const number = sectionNumber(digits);
      const unit = suffix.replace(/\s+/g, '').replace('分曲', '曲');
      return number === null ? original : ` ⟦section:${unit}:${number}⟧ `;
    },
  );
  const canonicalVoice = (value) => normalize(value).replace(
    /(\p{Script=Han})\s*(i{1,3}|iv|vi{0,3}|ix|xi{0,2}|[1-9]\d*)(?![a-z\d])/gu,
    (_, name, number) => `${name}‖${romanNumbers.get(number) ?? number}‖`,
  );
  const voiceNumber = '(?:[1-9][0-9]{0,2}|xii|xi|ix|viii|vii|vi|iv|iii|ii|x|v|i)';
  const combinedVoice = new RegExp(String.raw`^(.+?\p{Script=Han})[\s_]*(${voiceNumber}(?:\s*[-–—/,、]\s*${voiceNumber})+)(?=$|[\s_(])`, 'u');
  // Expand explicit or short-range combined labels without guessing from filenames.
  const combinedVoiceAliases = (label) => {
    const match = normalize(label).match(combinedVoice);
    if (!match) return [];
    const pieces = match[2].split(/\s*([-–—/,、])\s*/u);
    const readNumber = (value) => Number(romanNumbers.get(value) ?? value);
    const numbers = new Set([readNumber(pieces[0])]);
    for (let index = 1; index < pieces.length; index += 2) {
      const previous = readNumber(pieces[index - 1]);
      const next = readNumber(pieces[index + 1]);
      numbers.add(next);
      // Bound ranges so malformed metadata cannot expand an arbitrary sequence.
      if (/[-–—]/u.test(pieces[index]) && next > previous && next - previous <= 12) {
        for (let value = previous + 1; value < next; value += 1) numbers.add(value);
      }
    }
    return [...numbers].map((number) => canonicalVoice(`${match[1]}${number}`));
  };
  const melodyTerms = new Map([
    ['主旋律备用', 'reserve'], ['带主旋律提示', 'with'], ['带主旋律', 'with'],
    ['不带主旋律提示', 'without'], ['不带主旋律', 'without'],
    ['无主旋律提示', 'without'], ['无主旋律', 'without'],
  ]);
  const fileModifiers = new RegExp(
    `(${[...melodyTerms.keys(), '首调', '固定调', '五线谱']
      .sort((left, right) => right.length - left.length).join('|')})`,
    'g',
  );
  const formatAliases = new Map([
    ['带主旋律提示', '带主旋律'], ['不带主旋律提示', '不带主旋律'],
    ['无主旋律提示', '不带主旋律'], ['无主旋律', '不带主旋律'],
  ]);
  const params = new URLSearchParams(location.search);
  const query = params.get('q');
  if (query) search.value = query.slice(0, 180);
  for (const selector of selectors) {
    const value = params.get(selector.name);
    if (value && [...selector.options].some((option) => option.value === value)) selector.value = value;
  }
  const entries = items.map((node) => {
    const fileCount = node.querySelector('[data-voice-count]');
    const label = fileCount ? node.querySelector('summary')?.firstChild?.textContent.trim() || '' : '';
    return {
      node,
      searchable: normalize(node.dataset.search),
      title: normalize(node.dataset.workTitle || '').split(/[（(｜|]/u)[0],
      formats: new Set(normalize(node.dataset.formats || '').split('|').filter(Boolean)),
      voice: [canonicalVoice(node.dataset.search), ...combinedVoiceAliases(label)].join(' '),
      files: [...node.querySelectorAll('[data-filename]')].map((file) => ({
        node: file, name: canonicalVoice(canonicalSections([file.dataset.filename, file.dataset.partScope || '', file.dataset.partSection || ''].join(' '))), melody: file.dataset.melody,
      })),
      fileCount,
    };
  });
  const fileMode = Boolean(entries[0]?.fileCount);
  const formats = [...new Set([
    ...formatAliases.keys(), ...entries.flatMap((entry) => [...entry.formats]),
  ])].sort((left, right) => right.length - left.length);
  const splitFormat = (word) => {
    const format = formats.find((term) => word.endsWith(term));
    if (!format) return [word];
    const prefix = word.slice(0, word.length - format.length);
    const canonical = formatAliases.get(format) ?? format;
    return prefix ? [prefix, canonical] : [canonical];
  };
  const searchableWord = (word, entry) => {
    if (entry.node.dataset.workTitle && formats.includes(word)) return entry.formats.has(word);
    if (entry.searchable.includes(word)) return true;
    if (/[a-z]/i.test(word) && entry.searchable.replace(/\s+/g, '').includes(word)) return true;
    if (!entry.title || !word.startsWith(entry.title)) return false;
    const remaining = word.slice(entry.title.length);
    return Boolean(remaining && entry.searchable.includes(remaining));
  };
  const fileWord = (word, entry, file) => {
    if (melodyTerms.has(word)) return file.melody === melodyTerms.get(word);
    if (word.includes('‖')) return entry.voice.includes(word) || file.name.includes(word);
    return entry.searchable.includes(word) || file.name.includes(word);
  };
  const rememberFilters = () => {
    const next = new URLSearchParams(location.search);
    const value = search.value.trim();
    if (value) next.set('q', value); else next.delete('q');
    for (const selector of selectors) {
      if (selector.value) next.set(selector.name, selector.value); else next.delete(selector.name);
    }
    const suffix = next.toString();
    history.replaceState(history.state, '', location.pathname + (suffix ? `?${suffix}` : '') + location.hash);
  };
  const refresh = (remember = false) => {
    const query = search.value.trim();
    const normalized = fileMode ? canonicalVoice(canonicalSections(query)).replace(fileModifiers, ' $1 ') : normalize(query);
    const words = normalized.split(/\s+/).filter(Boolean);
    const terms = fileMode ? words : words.flatMap(splitFormat);
    const single = [];
    let count = 0;
    let visibleFiles = 0;
    for (const entry of entries) {
      const { node, files, fileCount } = entry;
      const filterMismatch = selectors.some((selector) => selector.value
        && !(node.getAttribute(`data-${selector.name}`) || '').split('|').includes(selector.value));
      if (fileCount) {
        const matching = filterMismatch ? [] : files.filter(file => terms.every(word => fileWord(word, entry, file)));
        const fileMatches = matching.length;
        const hideVoice = fileMatches === 0;
        if (node.hidden !== hideVoice) node.hidden = hideVoice;
        const countLabel = String(fileMatches);
        if (fileCount.textContent !== countLabel) fileCount.textContent = countLabel;
        if (fileMatches) {
          const visible = new Set(matching);
          for (const file of files) {
            const hideFile = !visible.has(file);
            if (file.node.hidden !== hideFile) file.node.hidden = hideFile;
          }
          visibleFiles += fileMatches;
          single.push(node);
        }
      } else {
        node.hidden = Boolean(filterMismatch || !terms.every((word) => searchableWord(word, entry)));
      }
      if (!node.hidden) count += 1;
    }
    if (single.length === 1 && words.length) single[0].open = true;
    status.textContent = fileMode
      ? `共 ${count} 个声部，${visibleFiles} 份匹配文件`
      : `显示 ${count} / ${items.length} 项`;
    if (empty) empty.hidden = count > 0;
    for (const group of groups) group.hidden = !group.querySelector('[data-entry]:not([hidden])');
    if (remember) rememberFilters();
  };
  filters.addEventListener('submit', (event) => { event.preventDefault(); refresh(true); });
  filters.addEventListener('input', () => refresh(true));
  filters.addEventListener('change', () => refresh(true));
  filters.addEventListener('reset', () => setTimeout(() => refresh(true), 0));
  filters.removeAttribute('hidden');
  refresh();
}
