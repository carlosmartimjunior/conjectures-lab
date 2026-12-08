# Independent computational audit and reproducibility receipt ($\beta \le 10$)

[Landing page](README.md) · [Written proof](PROOF.md) · [Transport theorem](TRANSPORT.md) · [Lean 4 receipt](FORMALIZATION.md) · [Original Portuguese audit](review/AUDITORIA_LOCAL.md)

This document summarizes the independent verification of **Theorem A** ($\beta(H, C) \le 10$ under $\delta(G) \ge \lceil n/2 \rceil$) implemented in [`review/`](review/). The independent generator [`review/seams.rs`](review/seams.rs) (311 lines of pure Rust `std`, zero code shared with historical generators) enumerates physical blue seam matchings over the $2k$ degree slots via spanning-forest tracking (`mate[]`), exact inclusion–exclusion universe counts `universe(k, n, m)`, and precomputed monotonic pair pruning `sufficient()`.

---

## 1. Complete $k = 2 \ldots 10$ physical census ($4{,}051{,}960{,}819$ pairs)

All **$206$ $D_k$-canonical mask classes** for $k = 2 \ldots 10$ and all **$252$ unpruned labeled masks** for $k = 2 \ldots 7$ were regenerated and cross-checked:

| $k$ | $D_k$ classes | $s = 0$ pairs | $s \ge 1$ pairs | Total physical pairs | Stage 1 closed | Stage (c) ($C_4$ / $2r$) | Stage (d) ($P$ detours) | Hard residue (pairs) | Residual certification |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| **2** | 3 | 1 | 0 | **1** | 1 | 0 | 0 | 0 | 1 pair in `tiny` (pure-$P$) |
| **3** | 4 | 4 | 3 | **7** | 6 | 0 | 0 | 1 | 7 pairs in `tiny` (pure-$P$) |
| **4** | 6 | 25 | 42 | **67** | 66 | 0 | 0 | 1 | 1 orbit in `low.json` (1 pure, 1 Two-Star) |
| **5** | 8 | 208 | 716 | **924** | 881 | 0 | 0 | 43 | 8 orbits in `low.json` (6 pure, 3 Two-Star) |
| **6** | 13 | 2,121 | 12,339 | **14,460** | 14,358 | 0 | 0 | 102 | 15 orbits in `low.json` (6 pure, 12 Two-Star) |
| **7** | 18 | 25,828 | 244,372 | **270,200** | 269,712 | 0 | 28 | 460 | 10,324 pure-$P$ + 2 Two-Star (4 domains) |
| **8** | 30 | 365,457 | 5,454,919 | **5,820,376** | 5,816,187 | 0 | 3,643 | 546 | 39 pure-$P$ bridges + 2 Two-Star (4 domains) |
| **9** | 46 | 5,895,104 | 136,518,848 | **142,413,952** | 142,379,657 | 10,809 / 10,691 | 12,446 | 349 | 16 pure-$P$ bridges + 10 Two-Star (12 domains) |
| **10** | 78 | 106,794,993 | 3,796,645,839 | **3,903,440,832** | 3,903,132,339 | 121,165 / 138,622 | 47,160 | 1,546 | 60 pure-$P$ bridges + 18 Two-Star (20 domains) |
| **Total** | **206** | **113,083,741** | **3,938,877,078** | **4,051,960,819** | **4,051,599,207** | **281,287** | **63,277** | **3,048** | **100% covered, 0 gaps, 0 overlaps** |

---

## 2. Set-level cross-checks and audit receipts

1. **Exact universe bijection ($k = 2 \ldots 7$):** unpruned `seams.rs` matches `universe(k, n, m)` on **252/252** labeled masks, and [`review/coverage.cjs`](review/coverage.cjs) confirms exact 1-to-1 physical key bijection (0 missing, 0 extra) against historical archives.
2. **Post-circuit SHA-256 parity across all 206 classes ($k = 2 \ldots 10$):** [`review/compare.cjs`](review/compare.cjs) confirmed **206/206** identical canonical post-circuit SHA-256 digests between the independent seam generator and historical partitions.
3. **Individual same-direction persistent Stage-(d) witnesses:** [`review/detours.json`](review/detours.json) stores all **1,895** individual Stage-(d) routes ($k = 7 \ldots 10$, including all $1{,}218/1{,}218$ orbits of $k = 10, s = 0$ at exact depth $3$), each validated individually for depth, persistence, and mixed-length transport in [`review/transport.cjs`](review/transport.cjs).
4. **Complete Two-Star audit ($56/56$ domains, $14{,}451$ occupancy masks):** [`review/domains.cjs`](review/domains.cjs) validates exact gapless length-domain partitions and executes `checkStar()` on all $16$ low domains ($k = 4 \ldots 6$) and all $40$ large domains ($k = 7 \ldots 10$: $1{,}642$ models, $14{,}215$ masks, minimum Dirac slack $+1$). All $56$ domains and $14{,}451$ occupancy masks are additionally accepted by the executable Lean 4 checker [`lean/CheckTwoStarDomains.lean`](lean/CheckTwoStarDomains.lean).
5. **Transport regression suite:** [`review/transport.cjs`](review/transport.cjs) executed $34{,}741$ contractions, $52{,}102$ subdivisions, and $16$ attachment switches across $14{,}008$ main models (plus $797$ contractions, $1{,}202$ subdivisions, and $3$ switches across $360$ low/tiny models) with $0$ failures.
6. **Negative mutation controls ($7/7$ rejected):** corrupted pivots, altered lengths, duplicate center incidences, incompatible same-gap boundary marks, and deficit-slack violations are all rejected by the audit suite.

---

## 3. Reproduction

From `results/kazazi-backbite-reconfig/review/` (with Rust/Cargo and Node.js installed):

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File reproduce.ps1
```

*(Note: `reproduce.ps1` compares against the full historical archive paths when run inside the full workspace; the standalone `review/` scripts `seams.rs`, `low.rs`, `coverage.cjs`, `domains.cjs`, and `transport.cjs` are all included in full here alongside the serialized JSON receipts `coverage.json`, `detours.json`, `domains.json`, `low.json`, `transport.json`, and `resources.json`.)*
