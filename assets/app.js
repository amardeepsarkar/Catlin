/* Site-wide behaviour: theme, search, popovers, source-line highlighting, contents & lean filters. */
(function () {
  'use strict';
  var ROOT = document.body.getAttribute('data-root') || '';
  var docEl = document.documentElement;

  // ---------------------------------------------------------------- theme
  function effectiveTheme() {
    var t = docEl.getAttribute('data-theme');
    if (t) return t;
    return window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light';
  }
  var tbtn = document.querySelector('[data-theme-toggle]');
  if (tbtn) {
    tbtn.addEventListener('click', function () {
      var next = effectiveTheme() === 'dark' ? 'light' : 'dark';
      docEl.setAttribute('data-theme', next);
      try { localStorage.setItem('theme', next); } catch (e) { /* ignore */ }
      document.dispatchEvent(new CustomEvent('themechange'));
    });
  }
  if (window.matchMedia) {
    var mq = window.matchMedia('(prefers-color-scheme: dark)');
    var onMq = function () { document.dispatchEvent(new CustomEvent('themechange')); };
    if (mq.addEventListener) mq.addEventListener('change', onMq); else if (mq.addListener) mq.addListener(onMq);
  }
  window.siteTheme = effectiveTheme;

  // ---------------------------------------------------------------- search
  var overlay = document.querySelector('[data-search-overlay]');
  var input = document.querySelector('[data-search-input]');
  var list = document.querySelector('[data-search-results]');
  var index = null, loading = false, sel = 0, lastFocus = null;

  function loadIndex(cb) {
    if (index) return cb();
    if (window.SEARCH_INDEX) { index = prepare(window.SEARCH_INDEX); return cb(); }
    if (loading) return;
    loading = true;
    var s = document.createElement('script');
    s.src = ROOT + 'assets/search-index.js';
    s.onload = function () { index = prepare(window.SEARCH_INDEX || []); cb(); };
    s.onerror = function () { list.innerHTML = '<li class="sr-empty">The search index could not be loaded.</li>'; };
    document.head.appendChild(s);
  }
  function prepare(arr) {
    return arr.map(function (e) {
      e.h = (e.n + ' ' + (e.s || '') + ' ' + (e.l || '') + ' ' + (e.k || '')).toLowerCase();
      e.nl = e.n.toLowerCase();
      return e;
    });
  }
  function openSearch() {
    lastFocus = document.activeElement;
    overlay.hidden = false;
    input.value = '';
    list.innerHTML = '<li class="sr-empty">Type a number (35.6), label (c87:thm:1.1), milestone (H), title, or Lean name (thm11, w9KohnNirenberg).</li>';
    input.focus();
    loadIndex(function () { if (input.value) run(); });
  }
  function closeSearch() {
    overlay.hidden = true;
    if (lastFocus && lastFocus.focus) lastFocus.focus();
  }
  function esc(s) { return String(s).replace(/[&<>"]/g, function (c) { return {'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]; }); }
  function run() {
    if (!index) return;
    var q = input.value.trim().toLowerCase();
    if (!q) { list.innerHTML = ''; return; }
    var toks = q.split(/\s+/);
    var out = [];
    for (var i = 0; i < index.length; i++) {
      var e = index[i], ok = true;
      for (var j = 0; j < toks.length; j++) if (e.h.indexOf(toks[j]) < 0) { ok = false; break; }
      if (!ok) continue;
      var sc = e.t === 'r' ? 220 : (e.t === 'm' ? 100 : 0);
      var last = e.nl.split(/[ .]/).pop();
      if (e.t === 'r') {
        var num = e.nl.split(' ').pop();
        if (num === q || e.nl.endsWith(' ' + q)) sc += 400;
        if ((e.l || '').toLowerCase() === q) sc += 450;
      } else {
        if (e.nl === q || last === q) sc += 320;
        else if (e.nl.indexOf(q) === 0 || last.indexOf(q) === 0) sc += 130;
        sc -= e.nl.length / 10;
        if (e.s && e.s.indexOf('·') >= 0) sc += 45;
      }
      if (e.h.indexOf(q) >= 0) sc += 30;
      out.push([sc, e]);
      if (out.length > 5000) break;
    }
    out.sort(function (a, b) { return b[0] - a[0]; });
    out = out.slice(0, 45);
    sel = 0;
    if (!out.length) { list.innerHTML = '<li class="sr-empty">No matches.</li>'; return; }
    list.innerHTML = out.map(function (x, k) {
      var e = x[1];
      var n = e.t === 'r' ? esc(e.n) : '<code>' + esc(e.n) + '</code>';
      var tag = e.t === 'l' ? 'Lean' : (e.t === 'm' ? 'Module' : 'Result');
      return '<li role="option" aria-selected="' + (k === 0) + '"><a href="' + ROOT + esc(e.u) + '"><span class="sr-t">' +
        tag + '</span><span class="sr-n">' + n + '</span><span class="sr-s">' + esc(e.s || '') +
        (e.l ? ' · ' + esc(e.l) : '') + '</span></a></li>';
    }).join('');
  }
  function move(d) {
    var items = list.querySelectorAll('li[role=option]');
    if (!items.length) return;
    items[sel].setAttribute('aria-selected', 'false');
    sel = (sel + d + items.length) % items.length;
    items[sel].setAttribute('aria-selected', 'true');
    items[sel].scrollIntoView({block: 'nearest'});
  }
  if (overlay) {
    document.querySelectorAll('[data-search-open]').forEach(function (b) { b.addEventListener('click', openSearch); });
    overlay.addEventListener('click', function (e) { if (e.target === overlay) closeSearch(); });
    input.addEventListener('input', function () { loadIndex(run); });
    input.addEventListener('keydown', function (e) {
      if (e.key === 'ArrowDown') { e.preventDefault(); move(1); }
      else if (e.key === 'ArrowUp') { e.preventDefault(); move(-1); }
      else if (e.key === 'Enter') {
        var a = list.querySelector('li[aria-selected=true] a');
        if (a) { e.preventDefault(); window.location.href = a.href; }
      } else if (e.key === 'Escape') { e.preventDefault(); closeSearch(); }
    });
    document.addEventListener('keydown', function (e) {
      if (e.key === '/' && overlay.hidden) {
        var t = e.target;
        if (t && (t.tagName === 'INPUT' || t.tagName === 'TEXTAREA' || t.tagName === 'SELECT' || t.isContentEditable)) return;
        e.preventDefault();
        openSearch();
      } else if (e.key === 'Escape' && !overlay.hidden) closeSearch();
    });
  }

  // ---------------------------------------------------------------- popovers
  var pop = null, popTimer = null, popFor = null;
  function hidePop() {
    clearTimeout(popTimer);
    popTimer = setTimeout(function () { if (pop) { pop.remove(); pop = null; popFor = null; } }, 120);
  }
  function showPop(el) {
    var src = document.getElementById(el.getAttribute('data-pop'));
    if (!src) return;
    clearTimeout(popTimer);
    if (popFor === el && pop) return;
    if (pop) pop.remove();
    pop = document.createElement('div');
    pop.className = 'popover';
    pop.setAttribute('role', 'tooltip');
    pop.innerHTML = src.innerHTML;
    document.body.appendChild(pop);
    popFor = el;
    var r = el.getBoundingClientRect();
    var pw = pop.offsetWidth, ph = pop.offsetHeight;
    var left = Math.min(Math.max(8, r.left + window.scrollX - 20), window.scrollX + document.documentElement.clientWidth - pw - 8);
    var top = r.bottom + window.scrollY + 8;
    if (r.bottom + ph + 16 > window.innerHeight && r.top > ph + 16) top = r.top + window.scrollY - ph - 8;
    pop.style.left = left + 'px';
    pop.style.top = top + 'px';
    pop.addEventListener('mouseenter', function () { clearTimeout(popTimer); });
    pop.addEventListener('mouseleave', hidePop);
  }
  document.addEventListener('mouseover', function (e) {
    var el = e.target.closest && e.target.closest('[data-pop]');
    if (el) showPop(el);
  });
  document.addEventListener('mouseout', function (e) {
    var el = e.target.closest && e.target.closest('[data-pop]');
    if (el) hidePop();
  });
  document.addEventListener('focusin', function (e) {
    var el = e.target.closest && e.target.closest('[data-pop]');
    if (el) showPop(el); else if (pop && !pop.contains(e.target)) hidePop();
  });

  // ---------------------------------------------------------------- source browser
  var file = document.querySelector('pre.code-file');
  if (file) {
    var highlight = function () {
      file.querySelectorAll('.l.hl').forEach(function (l) { l.classList.remove('hl', 'hl-first'); });
      var m = /^#L(\d+)(?:-L?(\d+))?$/.exec(window.location.hash);
      if (!m) return;
      var a = parseInt(m[1], 10);
      var start = document.getElementById('L' + a);
      if (!start) return;
      var b = m[2] ? parseInt(m[2], 10) : parseInt(start.getAttribute('data-end') || a, 10);
      for (var i = a; i <= b; i++) {
        var l = document.getElementById('L' + i);
        if (l) l.classList.add('hl');
      }
      start.classList.add('hl-first');
    };
    window.addEventListener('hashchange', highlight);
    highlight();
    file.addEventListener('click', function (e) {
      var l = e.target;
      if (!l.classList || !l.classList.contains('l')) return;
      var x = e.clientX - l.getBoundingClientRect().left;
      if (x < 56) { history.replaceState(null, '', '#' + l.id); highlight(); }
    });
  }

  // ---------------------------------------------------------------- contents filter
  var q = document.getElementById('toc-q');
  if (q) {
    var kinds = {};
    var chips = document.querySelectorAll('.kchip');
    chips.forEach(function (c) { kinds[c.getAttribute('data-kind')] = true; });
    var ms = {};
    var mchips = document.querySelectorAll('.mchip');
    mchips.forEach(function (c) { ms[c.getAttribute('data-ms')] = true; });
    var formOnly = document.getElementById('toc-form');
    var lockOnly = document.getElementById('toc-lock');
    var apply = function () {
      var toks = q.value.trim().toLowerCase().split(/\s+/).filter(Boolean);
      var anyMsOff = Object.keys(ms).some(function (k) { return !ms[k]; });
      var anyKindOff = Object.keys(kinds).some(function (k) { return !kinds[k]; });
      document.querySelectorAll('.toc-sec').forEach(function (sec) {
        var any = false;
        sec.querySelectorAll('.toc-item').forEach(function (li) {
          var ok = kinds[li.getAttribute('data-kind')] !== false;
          if (ok && mchips.length) {
            var lm = li.getAttribute('data-ms') || '';
            if (lm && ms[lm] === false) ok = false;
          }
          if (ok && formOnly && formOnly.checked && li.getAttribute('data-form') !== '1') ok = false;
          if (ok && lockOnly && lockOnly.checked && li.getAttribute('data-lock') !== '1') ok = false;
          if (ok && toks.length) {
            var t = li.getAttribute('data-text') || '';
            for (var i = 0; i < toks.length; i++) if (t.indexOf(toks[i]) < 0) { ok = false; break; }
          }
          li.classList.toggle('hidden', !ok);
          if (ok) any = true;
        });
        var filtering = toks.length > 0 || (formOnly && formOnly.checked) || (lockOnly && lockOnly.checked) || anyKindOff || anyMsOff;
        sec.classList.toggle('hidden', !any && filtering);
      });
    };
    q.addEventListener('input', apply);
    if (formOnly) formOnly.addEventListener('change', apply);
    if (lockOnly) lockOnly.addEventListener('change', apply);
    chips.forEach(function (c) {
      c.addEventListener('click', function () {
        var k = c.getAttribute('data-kind');
        kinds[k] = !kinds[k];
        c.setAttribute('aria-pressed', String(kinds[k]));
        apply();
      });
    });
    mchips.forEach(function (c) {
      c.addEventListener('click', function () {
        var m = c.getAttribute('data-ms');
        ms[m] = !ms[m];
        c.setAttribute('aria-pressed', String(ms[m]));
        apply();
      });
    });
  }

  // ---------------------------------------------------------------- lean index filter
  var lq = document.getElementById('lean-q');
  if (lq) {
    var lmapped = document.getElementById('lean-mapped');
    var lapply = function () {
      var toks = lq.value.trim().toLowerCase().split(/\s+/).filter(Boolean);
      var onlyM = lmapped && lmapped.checked;
      document.querySelectorAll('.ftree').forEach(function (sec) {
        var any = false;
        sec.querySelectorAll('li').forEach(function (li) {
          var ok = true;
          if (onlyM && li.getAttribute('data-mapped') !== '1') ok = false;
          if (ok && toks.length) {
            var t = li.getAttribute('data-text') || '';
            for (var i = 0; i < toks.length; i++) if (t.indexOf(toks[i]) < 0) { ok = false; break; }
          }
          li.classList.toggle('hidden', !ok);
          if (ok) any = true;
        });
        sec.classList.toggle('hidden', !any && (toks.length > 0 || onlyM));
      });
    };
    lq.addEventListener('input', lapply);
    if (lmapped) lmapped.addEventListener('change', lapply);
  }
})();
