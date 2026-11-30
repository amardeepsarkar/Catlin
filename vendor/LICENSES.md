# Third-party components

Everything in this directory is vendored so that the site works offline (also from `file://`).
The files were downloaded once with `website/build/fetch_vendor.py`; versions are pinned there.

| Component | Version | Files | Licence | Source |
|---|---|---|---|---|
| KaTeX (stylesheet and fonts; formulas are rendered at build time) | 0.16.11 | `katex/katex.min.css`, `katex/fonts/*.woff2` | MIT (`katex/LICENSE`) | https://cdn.jsdelivr.net/npm/katex@0.16.11/ |
| Cytoscape.js | 3.30.2 | `cytoscape/cytoscape.min.js` | MIT (`cytoscape/LICENSE-cytoscape`) | https://cdn.jsdelivr.net/npm/cytoscape@3.30.2/ |
| dagre | 0.8.5 | `cytoscape/dagre.min.js` | MIT (`cytoscape/LICENSE-dagre`) | https://cdn.jsdelivr.net/npm/dagre@0.8.5/ |
| cytoscape-dagre | 2.5.0 | `cytoscape/cytoscape-dagre.js` | MIT (`cytoscape/LICENSE-cytoscape-dagre`) | https://cdn.jsdelivr.net/npm/cytoscape-dagre@2.5.0/ |
| Source Serif 4 (variable, roman and italic) | Google Fonts, 2026-11 | `fonts/source-serif-4-*.woff2` | SIL OFL 1.1 (`fonts/OFL-sourceserif4.txt`) | https://fonts.google.com/specimen/Source+Serif+4 |
| Inter (variable) | Google Fonts, 2026-11 | `fonts/inter-*.woff2` | SIL OFL 1.1 (`fonts/OFL-inter.txt`) | https://fonts.google.com/specimen/Inter |
| JetBrains Mono (variable, roman and italic) | Google Fonts, 2026-11 | `fonts/jetbrains-mono-*.woff2` | SIL OFL 1.1 (`fonts/OFL-jetbrainsmono.txt`) | https://fonts.google.com/specimen/JetBrains+Mono |

Font subsets kept: latin, latin-ext, greek (where available). `fonts/fonts.css` contains the
corresponding `@font-face` rules. The KaTeX stylesheet was reduced to reference only the WOFF2
fonts. The KaTeX JavaScript library (same version, MIT) is used only by the build
(`website/build/vendor/katex.min.js`) to pre-render all formulas.
