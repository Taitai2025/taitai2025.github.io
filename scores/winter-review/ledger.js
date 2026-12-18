/* A pure time ledger, shared verbatim by the offline page and Node tests.
   Interval endpoints are integer microseconds. Ends are exclusive. */
const Ledger = (() => {
  'use strict';
  const US = 1000000;
  const us = seconds => Math.round(seconds * US);
  const sec = frames => frames / 25;
  const duration = frames => us(sec(frames));
  // Chrome can report a decoded frame's rational start rounded DOWN to a whole
  // microsecond even if the seek target was just inside the frame. Compare
  // against that integer lower bound. This affects labels only, never coverage.
  const frame = (value, count) => Math.max(0, Math.min(count - 1,
    Math.ceil((value + 1) * 25 / US) - 1));
  const bounded = (value, end) => Math.min(end, Math.max(0, value));
  const valid = (value, end) => Number.isSafeInteger(value) && value >= 0 && value <= end;

  function stamp(value, precise = true) {
    const ms = Math.max(0, precise ? Math.round(value / 1000) : Math.floor(value / 1000));
    const fields = [Math.floor(ms / 3600000), Math.floor(ms / 60000) % 60, Math.floor(ms / 1000) % 60];
    if (!precise && fields[0] === 0) fields.shift();
    return fields.map(x => String(x).padStart(2, '0')).join(':') +
      (precise ? '.' + String(ms % 1000).padStart(3, '0') : '');
  }

  function include(ranges, a, b) {
    if (a >= b) return;
    let first = ranges.length;
    while (first && ranges[first - 1][1] >= a) first--;
    let end = first;
    while (end < ranges.length && ranges[end][0] <= b) {
      a = Math.min(a, ranges[end][0]);
      b = Math.max(b, ranges[end++][1]);
    }
    ranges.splice(first, end - first, [a, b]);
  }

  function gaps(ranges, end) {
    let cursor = 0;
    const holes = [];
    for (const [a, b] of ranges) {
      if (cursor < a) holes.push([cursor, a]);
      cursor = b;
    }
    if (cursor < end) holes.push([cursor, end]);
    return holes;
  }

  const span = pair => pair[1] - pair[0];
  const total = ranges => ranges.reduce((n, pair) => n + span(pair), 0);
  function percent(covered, end) {
    return covered === end ? '100%' : (Math.floor(covered * 1000 / end) / 10).toFixed(1) + '%';
  }
  function state() {
    return {ranges: [], longest: [0, 0], notes: [], quality: null};
  }
  function restore(value, end) {
    const active = state();
    if (!value || !Array.isArray(value.ranges)) return active;
    for (const pair of value.ranges) {
      if (Array.isArray(pair) && pair.length === 2 && pair.every(x => valid(x, end))) {
        include(active.ranges, ...pair);
      }
    }
    const best = value.longest;
    if (Array.isArray(best) && best.length === 2 && best.every(x => valid(x, end)) &&
        span(best) > 0 && active.ranges.some(([a, b]) => a <= best[0] && b >= best[1])) {
      active.longest = best.slice();
    }
    if (Array.isArray(value.notes)) {
      active.notes = value.notes.filter(note => note && valid(note.at, end) &&
        typeof note.text === 'string' && typeof note.created === 'string')
        .map(({at, text, created}) => ({at, text, created}));
    }
    if(Array.isArray(value.profiles))active.profiles=[...new Set(value.profiles.filter(v=>['uhd','film','lite'].includes(v)))];
    const quality = value.quality;
    if (quality && valid(quality.total, Number.MAX_SAFE_INTEGER) && valid(quality.dropped, quality.total)) {
      active.quality = {total: quality.total, dropped: quality.dropped};
    }
    return active;
  }

  class Clock {
    constructor(record, end) {
      this.record = record;
      this.end = end;
      this.reset();
    }
    reset() { this.last = null; this.start = null; }
    // Callers also reset on every seek, visibility/focus, rate, volume or
    // source change. The wall-clock guard rejects discontinuities even if the
    // browser did not deliver the expected seek event between samples.
    point(mediaSeconds, wallMs, eligible, played) {
      if (!eligible || !Number.isFinite(mediaSeconds) || !Number.isFinite(wallMs)) {
        this.reset();
        return false;
      }
      const t = bounded(us(mediaSeconds), this.end);
      const prev = this.last;
      const seed = () => {
        this.last = {t, wallMs};
        this.start = t;
        return false;
      };
      if (!prev) return seed();
      const elapsed = Math.round((wallMs - prev.wallMs) * 1000);
      const advance = t - prev.t;
      if (elapsed < 0 || advance < 0 || advance > 1100000) return seed();
      // On the first callback after buffering/starting, the media clock often
      // advances by one audio quantum while the device clock warms up.
      // Only its verified native playback counts. Do not count the wall gap.
      const starting = !!played && prev.t === this.start && advance <= 200000;
      if (elapsed > 1100000 && !starting) return seed();
      // A paused clock must not continually refresh its wall-clock anchor.
      if (!advance) return false;
      // An audio device may take ~100 ms to start while currentTime still
      // reads zero. Accept only the actual media advance and only with a
      // native played range spanning both samples. Never forgive a fast jump.
      const margin = Math.max(70000, elapsed * .22);
      if (advance > elapsed + margin) return seed();
      if (played && !played(prev.t / US, t / US)) return seed();
      if (!starting && elapsed - advance > margin) {
        if (!played) return seed();
        // A genuine slow tick may cover a short native interval, but the
        // stall still breaks the continuous take. Ineligible events reset
        // this class before any such interval can be counted.
        this.start = prev.t;
      }
      this.last = {t, wallMs};
      include(this.record.ranges, prev.t, t);
      if (t - this.start > span(this.record.longest)) this.record.longest = [this.start, t];
      return true;
    }
  }
  return {US, us, sec, duration, frame, bounded, stamp, include, gaps, span, total, percent, state, restore, Clock};
})();
if (typeof module === 'object' && module.exports) module.exports = Ledger;

export default Ledger;
