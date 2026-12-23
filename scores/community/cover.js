/* The calendar also publishes independently of the home page. Keep the
   front-page dates in sync with that feed, including after midnight. */
(() => {
  'use strict';
  const target = document.querySelector('[data-front-schedule]');
  if (!target) return;
  const base = '/scores/events/';
  const create = (tag, text, cls) => {
    const node = document.createElement(tag);
    if (text) node.textContent = text;
    if (cls) node.className = cls;
    return node;
  };
  const week = new Intl.DateTimeFormat('zh-CN', { weekday: 'short', timeZone: 'Asia/Shanghai' });
  let timer, previous, events = [];
  function render() {
    clearTimeout(timer);
    if (document.hidden) return;
    const now = Date.now();
    const upcoming = events.map(show => ({
      show, time: show.starts.filter(stamp => Date.parse(stamp) > now).sort()[0]
    })).filter(entry => entry.time).sort((a,b) => a.time.localeCompare(b.time)).slice(0,4);
    if (!upcoming.length) {
      const archive = create('a','浏览往期演出与节目单 →');
      archive.href = base + 'programmes/';
      target.replaceChildren(archive);
      return;
    }
    const signature = upcoming.map(({show,time}) => show.id+time).join(',');
    if (signature !== previous) {
      const list = create('ol');
      for (const {show, time} of upcoming) {
        const item = create('li');
        const link = create('a');
        link.href = base + '#' + show.id;
        const date = create('time');
        date.dateTime = time;
        date.append(create('b',time.slice(5,10).replace('-','.')),create('span',week.format(new Date(time))+'  '+time.slice(11,16)));
        const location = create('span','','show-place');
        location.append(create('b',show.city),create('span',show.venue));
        const arrow = create('span','→','show-arrow');
        arrow.setAttribute('aria-hidden','true');
        link.append(date, create('strong',show.title), location, arrow);
        item.append(link);
        list.append(item);
      }
      target.replaceChildren(list);
      previous = signature;
    }
    timer = setTimeout(render,Math.max(250,Math.min(300000,Date.parse(upcoming[0].time)-now+100)));
  }
  fetch(base + 'calendar.json', { cache:'no-cache' }).then(response => {
    if (!response.ok) throw Error('Calendar unavailable');
    return response.json();
  }).then(feed => {
    events = feed.events.filter(show => /^event-[a-z0-9-]+$/.test(show.id) && Array.isArray(show.starts));
    render();
    document.addEventListener('visibilitychange', render);
    window.addEventListener('pageshow', render);
  }).catch(() => { /* The static link to the calendar remains available. */ });
})();
