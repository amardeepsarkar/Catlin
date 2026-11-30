/* Interactive dependency graph of a track (Cytoscape.js + dagre). Data: window.GRAPH. */
(function () {
  'use strict';
  var G = window.GRAPH;
  var el = document.getElementById('cy');
  if (!G || !el || typeof cytoscape === 'undefined') return;
  if (typeof cytoscapeDagre !== 'undefined') cytoscape.use(cytoscapeDagre);
  var ROOT = document.body.getAttribute('data-root') || '';
  var PALETTE = ['#4e79a7', '#e8853a', '#59a14f', '#e15759', '#5fb3ad', '#d4b02f', '#b07aa1', '#ff8f9f',
    '#9c755f', '#7f8c99', '#3c9fd6', '#d37295', '#8cd17d', '#b6992d', '#6b8e23', '#8b658b', '#4682b4', '#cd853f'];
  var MS_PALETTE = {A: '#4e79a7', B: '#59a14f', C: '#e8853a', D: '#e15759', E: '#b07aa1', F: '#5fb3ad', G: '#d4b02f', H: '#2b5797'};
  var KINDVAR = {Theorem: '--k-theorem', Proposition: '--k-proposition', Lemma: '--k-lemma', Corollary: '--k-corollary',
    Leaf: '--k-leaf', Definition: '--k-definition', Convention: '--k-convention', Example: '--k-example',
    Remark: '--k-remark', Erratum: '--k-erratum'};

  function cssVar(n) { return getComputedStyle(document.documentElement).getPropertyValue(n).trim(); }
  function hex2rgb(h) {
    h = h.replace('#', '');
    if (h.length === 3) h = h.split('').map(function (c) { return c + c; }).join('');
    var n = parseInt(h, 16);
    return [(n >> 16) & 255, (n >> 8) & 255, n & 255];
  }
  function mix(a, b, t) {
    var x = hex2rgb(a), y = hex2rgb(b);
    return 'rgb(' + [0, 1, 2].map(function (i) { return Math.round(x[i] * t + y[i] * (1 - t)); }).join(',') + ')';
  }
  function esc(s) { return String(s).replace(/[&<>"]/g, function (c) { return {'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]; }); }

  var byId = {};
  G.nodes.forEach(function (n) { byId[n.id] = n; });
  var edgeWitness = {};
  var elements = [];
  G.nodes.forEach(function (n) {
    elements.push({group: 'nodes', data: {id: n.id, label: n.label, w: Math.max(58, n.label.length * 7.1 + 18)},
      classes: (n.ext ? 'ext ' : '') + (n.gl ? 'gl ' : '') + (n.locked ? 'locked' : '')});
  });
  G.edges.forEach(function (e, i) {
    edgeWitness[e.s + '->' + e.t] = e.w || null;
    elements.push({group: 'edges', data: {id: 'e' + i, source: e.s, target: e.t}, classes: e.r ? 'red' : 'nonred'});
  });

  var colorMode = 'section';
  function nodeColor(n) {
    if (n.ext) return cssVar('--muted') || '#888';
    if (colorMode === 'kind') return cssVar(KINDVAR[n.kind] || '--accent') || '#4e79a7';
    if (colorMode === 'milestone') return MS_PALETTE[n.ms] || cssVar('--accent') || '#4e79a7';
    return PALETTE[Math.max(0, n.secIndex) % PALETTE.length];
  }
  function style() {
    var surface = cssVar('--surface') || '#fff';
    var text = cssVar('--text') || '#222';
    var muted = cssVar('--muted') || '#888';
    var border = cssVar('--border-strong') || '#ccc';
    var accent = cssVar('--accent') || '#2b5797';
    var amber = cssVar('--amber') || '#a35a12';
    var green = cssVar('--green') || '#2e7d4f';
    var dark = (window.siteTheme && window.siteTheme() === 'dark');
    return [
      {selector: 'node', style: {
        'shape': 'round-rectangle', 'width': 'data(w)', 'height': 24, 'label': 'data(label)',
        'font-family': 'Inter, system-ui, sans-serif', 'font-size': 11, 'font-weight': 600, 'color': text,
        'text-valign': 'center', 'text-halign': 'center',
        'background-color': function (ele) { var c = nodeColor(byId[ele.id()]); return c.charAt(0) === '#' ? mix(c, surface.charAt(0) === '#' ? surface : (dark ? '#171a1f' : '#ffffff'), dark ? 0.32 : 0.22) : surface; },
        'border-width': 1.6, 'border-color': function (ele) { return nodeColor(byId[ele.id()]); },
        'transition-property': 'opacity', 'transition-duration': '120ms'}},
      {selector: 'node.ext', style: {'border-style': 'dashed', 'background-color': surface, 'color': muted}},
      {selector: 'node.gl', style: {'border-width': 2.6, 'border-color': green}},
      {selector: 'edge', style: {
        'width': 1.05, 'line-color': border, 'target-arrow-color': border, 'target-arrow-shape': 'triangle',
        'arrow-scale': 0.68, 'curve-style': 'bezier', 'opacity': 0.72}},
      {selector: 'edge.nonred', style: {'line-style': 'dashed', 'opacity': 0.42}},
      {selector: '.faded', style: {'opacity': 0.12}},
      {selector: 'edge.anc', style: {'line-color': accent, 'target-arrow-color': accent, 'width': 2, 'opacity': 1, 'z-index': 9}},
      {selector: 'edge.desc', style: {'line-color': amber, 'target-arrow-color': amber, 'width': 2, 'opacity': 1, 'z-index': 9}},
      {selector: 'node.anc', style: {'border-color': accent, 'border-width': 2.6}},
      {selector: 'node.desc', style: {'border-color': amber, 'border-width': 2.6}},
      {selector: 'node.focus', style: {'border-width': 3.5, 'border-color': text, 'z-index': 10}},
      {selector: 'node:selected', style: {'overlay-color': accent, 'overlay-opacity': 0.15, 'overlay-padding': 4}}
    ];
  }

  var cy = cytoscape({container: el, elements: elements, style: style(), wheelSensitivity: 0.25,
    minZoom: 0.05, maxZoom: 3, boxSelectionEnabled: false, autoungrabify: false});

  var reduceBox = document.getElementById('g-reduce');
  var extBox = document.getElementById('g-ext');
  var colorSel = document.getElementById('g-color');
  var focusSel = document.getElementById('g-focus');
  var depthSel = document.getElementById('g-depth');
  var info = document.getElementById('g-info');
  var legend = document.getElementById('g-legend');
  var shell = document.querySelector('.graph-shell');
  var secBoxes = Array.prototype.slice.call(document.querySelectorAll('.sec-opts input[data-sec]'));
  var msBoxes = Array.prototype.slice.call(document.querySelectorAll('.ms-opts input[data-ms]'));

  G.nodes.filter(function (n) { return !n.ext; }).forEach(function (n) {
    var o = document.createElement('option');
    o.value = n.id;
    o.textContent = n.label + (n.title ? ' — ' + n.title : '');
    focusSel.appendChild(o);
  });

  function visibleSet() {
    var secs = {};
    secBoxes.forEach(function (b) { secs[b.value] = b.checked; });
    var mss = {};
    msBoxes.forEach(function (b) { mss[b.value] = b.checked; });
    var focus = focusSel.value;
    var keep = null;
    if (focus) {
      var d = parseInt(depthSel.value, 10);
      keep = {};
      keep[focus] = true;
      var start = cy.getElementById(focus);
      ['incomers', 'outgoers'].forEach(function (dir) {
        var frontier = start;
        for (var i = 0; i < d; i++) {
          var nxt = frontier[dir]('node').filter(function (n) { return !keep[n.id()]; });
          if (!nxt.length) break;
          nxt.forEach(function (n) { keep[n.id()] = true; });
          frontier = nxt;
        }
      });
    }
    return function (n) {
      var data = byId[n.id()];
      if (keep) return !!keep[n.id()] && (extBox.checked || !data.ext);
      if (data.ext) return extBox.checked;
      if (msBoxes.length && data.ms && mss[data.ms] === false) return false;
      return secs[data.sec] !== false;
    };
  }

  function relayout(animate) {
    var vis = visibleSet();
    var shown = {};
    var shownCount = 0;
    cy.nodes().forEach(function (n) {
      if (vis(n)) { shown[n.id()] = true; shownCount++; }
    });
    var succ = {};
    var vedges = cy.edges().filter(function (e) { return shown[e.source().id()] && shown[e.target().id()]; });
    vedges.forEach(function (e) { (succ[e.source().id()] = succ[e.source().id()] || []).push(e.target().id()); });
    var desc = {};
    function descendants(u) {
      if (desc[u]) return desc[u];
      var seen = {}, st = (succ[u] || []).slice();
      while (st.length) {
        var w = st.pop();
        if (seen[w]) continue;
        seen[w] = true;
        (succ[w] || []).forEach(function (x) { if (!seen[x]) st.push(x); });
      }
      desc[u] = seen;
      return seen;
    }
    function redundant(e) {
      var u = e.source().id(), v = e.target().id();
      return (succ[u] || []).some(function (w) { return w !== v && w !== u && descendants(w)[v]; });
    }
    cy.batch(function () {
      cy.nodes().forEach(function (n) { n.style('display', shown[n.id()] ? 'element' : 'none'); });
      cy.edges().forEach(function (e) {
        var ok = shown[e.source().id()] && shown[e.target().id()];
        var red = ok && !redundant(e);
        e.toggleClass('nonred', !red);
        e.style('display', ok && (!reduceBox.checked || red) ? 'element' : 'none');
      });
    });
    var eles = cy.elements().filter(function (x) { return x.style('display') !== 'none'; });
    var ranker = shownCount > 260 ? 'tight-tree' : 'network-simplex';
    eles.layout({name: 'dagre', rankDir: 'LR', nodeSep: 10, rankSep: 64, edgeSep: 4, ranker: ranker,
      fit: true, padding: 24, animate: !!animate && shownCount <= 220, animationDuration: 220}).run();
    if (focusSel.value) {
      cy.nodes().removeClass('focus');
      cy.getElementById(focusSel.value).addClass('focus');
    } else cy.nodes().removeClass('focus');
  }

  function clearHL() { cy.elements().removeClass('faded anc desc'); }
  function hl(node) {
    clearHL();
    var anc = node.predecessors();
    var desc = node.successors();
    cy.elements().not(anc).not(desc).not(node).addClass('faded');
    anc.addClass('anc');
    desc.addClass('desc');
  }
  function shortDecl(s) { return s ? s.replace(/^Catlin\./, '') : ''; }
  function showInfo(node) {
    var n = byId[node.id()];
    var inc = node.incomers('node'), out = node.outgoers('node');
    var allAnc = node.predecessors('node').length, allDesc = node.successors('node').length;
    var badges = [];
    if (n.ms) badges.push('<span class="flag flag-ms">Milestone ' + esc(n.ms) + '</span>');
    if (n.locked) badges.push('<span class="flag flag-lock">locked</span>');
    if (n.gl) badges.push('<span class="flag flag-gl">classical pillar · proved</span>');
    badges.push('<span class="flag flag-lean">' + n.n + ' decl' + (n.n === 1 ? '' : 's') + ' · std axioms</span>');

    var usesHtml = '';
    if (inc.length) {
      var uitems = [];
      inc.slice(0, 6).forEach(function (u) {
        var ud = byId[u.id()];
        var w = edgeWitness[u.id() + '->' + n.id];
        var wt = w ? ' <span class="muted">(' + esc(shortDecl(w[1])) + ')</span>' : '';
        uitems.push('<li><a href="' + ROOT + esc(ud.url) + '">' + esc(ud.label) + '</a>' + wt + '</li>');
      });
      if (inc.length > 6) uitems.push('<li class="muted">+' + (inc.length - 6) + ' more</li>');
      usesHtml = '<p><strong>Uses (' + inc.length + ', ' + allAnc + ' total):</strong></p><ul class="g-rel-list">' + uitems.join('') + '</ul>';
    }
    var usedHtml = '';
    if (out.length) {
      var bitems = [];
      out.slice(0, 6).forEach(function (v) {
        var vd = byId[v.id()];
        var w = edgeWitness[n.id + '->' + v.id()];
        var wt = w ? ' <span class="muted">(' + esc(shortDecl(w[0])) + ')</span>' : '';
        bitems.push('<li><a href="' + ROOT + esc(vd.url) + '">' + esc(vd.label) + '</a>' + wt + '</li>');
      });
      if (out.length > 6) bitems.push('<li class="muted">+' + (out.length - 6) + ' more</li>');
      usedHtml = '<p><strong>Used by (' + out.length + ', ' + allDesc + ' total):</strong></p><ul class="g-rel-list">' + bitems.join('') + '</ul>';
    }

    info.innerHTML = '<h3>' + esc((n.ext ? n.paper + ' ' : '') + n.kind + ' ' + n.num) + '</h3>' +
      (n.title ? '<p>' + esc(n.title) + '</p>' : '') +
      '<p class="muted">' + (n.ext ? 'From ' + esc(n.paper) : esc((n.sec ? '§' + n.sec + ' ' : '') + n.secTitle)) + '</p>' +
      '<p style="display:flex;flex-wrap:wrap;gap:4px">' + badges.join(' ') + '</p>' +
      usesHtml + usedHtml +
      '<div class="g-actions"><a class="btn" href="' + ROOT + esc(n.url) + '">Open result</a>' +
      (n.ext ? '' : '<button type="button" class="tb-btn" data-nb="' + esc(n.id) + '">Neighbourhood</button>') + '</div>';
    var b = info.querySelector('[data-nb]');
    if (b) b.addEventListener('click', function () { focusSel.value = b.getAttribute('data-nb'); relayout(true); });
  }

  var touch = window.matchMedia && window.matchMedia('(hover: none)').matches;
  cy.on('mouseover', 'node', function (e) { hl(e.target); showInfo(e.target); el.style.cursor = 'pointer'; });
  cy.on('mouseout', 'node', function () { clearHL(); el.style.cursor = ''; });
  cy.on('tap', 'node', function (e) {
    var n = byId[e.target.id()];
    var oe = e.originalEvent || {};
    if (touch || oe.shiftKey) { hl(e.target); showInfo(e.target); return; }
    var url = ROOT + n.url;
    if (oe.ctrlKey || oe.metaKey) window.open(url, '_blank'); else window.location.href = url;
  });
  cy.on('tap', function (e) { if (e.target === cy) clearHL(); });

  function buildLegend() {
    var h = '';
    if (colorMode === 'section') {
      h += '<h4>Sections</h4><ul>';
      G.sections.forEach(function (s, i) {
        if (!G.nodes.some(function (n) { return !n.ext && n.sec === s.num; })) return;
        h += '<li><span class="sw" style="background:' + PALETTE[i % PALETTE.length] + '"></span>' + esc((s.num ? s.num + ' ' : '') + s.title) + '</li>';
      });
      h += '</ul>';
    } else if (colorMode === 'milestone' && G.milestones && G.milestones.length) {
      h += '<h4>Milestones</h4><ul>';
      G.milestones.forEach(function (m) {
        h += '<li><span class="sw" style="background:' + (MS_PALETTE[m.id] || cssVar('--accent')) + '"></span>' + esc('Milestone ' + m.id + ' — ' + m.short) + '</li>';
      });
      h += '</ul>';
    } else {
      h += '<h4>Kinds</h4><ul>';
      G.kinds.forEach(function (k) {
        h += '<li><span class="sw" style="background:' + cssVar(KINDVAR[k] || '--accent') + '"></span>' + esc(k) + '</li>';
      });
      h += '</ul>';
    }
    h += '<h4>Marks</h4><ul>' +
      '<li><span class="sw sw-ext"></span>Result of another track</li>' +
      '<li><span class="sw sw-gl"></span>Discharged classical pillar (kernel-proved)</li>' +
      '<li><span class="sw" style="background:' + cssVar('--accent') + '"></span>On hover: what it uses</li>' +
      '<li><span class="sw" style="background:' + cssVar('--amber') + '"></span>On hover: what uses it</li>' +
      '<li><span class="sw" style="border:1.5px dashed ' + cssVar('--border-strong') + '"></span>Dashed edge: implied by a longer path</li></ul>';
    legend.innerHTML = h;
  }

  colorSel.addEventListener('change', function () { colorMode = colorSel.value; cy.style(style()); buildLegend(); });
  reduceBox.addEventListener('change', function () { relayout(true); });
  extBox.addEventListener('change', function () { relayout(true); });
  focusSel.addEventListener('change', function () { relayout(true); });
  depthSel.addEventListener('change', function () { if (focusSel.value) relayout(true); });
  secBoxes.forEach(function (b) { b.addEventListener('change', function () { relayout(true); }); });
  msBoxes.forEach(function (b) { b.addEventListener('change', function () { relayout(true); }); });
  var sa = document.querySelector('[data-sec-all]'), sn = document.querySelector('[data-sec-none]');
  if (sa) sa.addEventListener('click', function () { secBoxes.forEach(function (b) { b.checked = true; }); relayout(true); });
  if (sn) sn.addEventListener('click', function () { secBoxes.forEach(function (b) { b.checked = false; }); relayout(true); });
  var ma = document.querySelector('[data-ms-all]'), mn = document.querySelector('[data-ms-none]');
  if (ma) ma.addEventListener('click', function () { msBoxes.forEach(function (b) { b.checked = true; }); relayout(true); });
  if (mn) mn.addEventListener('click', function () { msBoxes.forEach(function (b) { b.checked = false; }); relayout(true); });
  document.getElementById('g-fit').addEventListener('click', function () { cy.fit(cy.elements(':visible'), 24); });
  document.getElementById('g-reset').addEventListener('click', function () {
    focusSel.value = '';
    secBoxes.forEach(function (b) { b.checked = true; });
    msBoxes.forEach(function (b) { b.checked = true; });
    reduceBox.checked = true;
    extBox.checked = extBox.defaultChecked;
    relayout(true);
  });
  var fullBtn = document.getElementById('g-full');
  fullBtn.addEventListener('click', function () {
    var on = !shell.classList.contains('full');
    shell.classList.toggle('full', on);
    fullBtn.setAttribute('aria-pressed', String(on));
    fullBtn.textContent = on ? 'Exit full screen' : 'Full screen';
    setTimeout(function () { cy.resize(); cy.fit(cy.elements(':visible'), 24); }, 30);
  });
  document.addEventListener('keydown', function (e) {
    if (e.key === 'Escape' && shell.classList.contains('full')) fullBtn.click();
  });
  document.addEventListener('themechange', function () { cy.style(style()); buildLegend(); });

  var m = /[?&]focus=([^&#]+)/.exec(window.location.search);
  if (m) {
    var key = decodeURIComponent(m[1]);
    var hit = G.nodes.filter(function (n) { return !n.ext && n.key === key; })[0];
    if (hit) focusSel.value = hit.id;
  }
  buildLegend();
  relayout(false);
  if (focusSel.value) {
    var fn = cy.getElementById(focusSel.value);
    if (fn && fn.length) { hl(fn); showInfo(fn); }
  }
})();
