# Lean verification status

[Home](../README.md) · [Full catalogue](../CONTENTS.md) · [History](../HISTORY.md)

Every Lean 4 module in this repository is checked under the strict policy: **zero `sorry`**, **zero `admit`**, **zero custom axioms**, and **zero `native_decide` (`Lean.ofReduceBool`)**, with every audited declaration depending only on subsets of `[propext, Classical.choice, Quot.sound]`.

---

## Kazazi’s backbite reconfiguration conjecture (Conjecture 7.8)

**Status: Partial (`🟢`, computer-assisted proof).** Across $28$ modules in Lean `v4.35.0` + Mathlib (plus the executable verifier `CheckTwoStarDomains.lean`), Lean unconditionally proves:

- **Global descent (`Kazazi.kazazi_conjecture_7_8_of_local`):** `LocalTheorem10 → ∀ G, IsDirac G → Connected (R(G))` over arbitrary finite vertex types `V` and both parities under exact $\delta(G) \ge \lceil n/2 \rceil$, including trivial orders $n \le 3$, Lemmas B1–B2, spanning $2$-factor cycle permutations, alternating trails and the $5$-edge window, virtual-successor closure with single-edge tail elongation, and sharpened Kleer–Patel–Stroh reconnection (including the empty-intersection equality case $Y = \varnothing$).
- **Local analytic machinery:** base cases $\beta \in \{0, 1\}$, route and bridge inductive descent (`localTheorem10_of_certificates`), $k$-block decomposition and $D_k \times \{H \leftrightarrow C\}$ symmetry (`certificate_of_frame`, `LocalCertificate.reverseTargets`), degree-$2$ contraction and subdivision transport across marked gaps (`contract_localCertificate`, `lift_localCertificate_subdivide`, `MarkedGaps.transport`), Stage 1 (`localCertificate_of_sufficientPair`) and Stage (c) (`stage_c_alternating_circuit`) filters, and end-to-end Two-Star physical realization (`exists_realized_candidate_with_layout`).
- **Discharged finite closures:** complete kernel-verified closure of Two-Star Domain 0 (`localCertificate_of_twoStarDomainZero`, all $28$ model payloads verified by `rfl` across $32$ occupancy rows), complete $4$-switch layout verification across all $16$ singleton masks (`KazaziFourSwitch`), and executable acceptance of all $56$ Two-Star domains and $14{,}451$ occupancy masks (`CheckTwoStarDomains.lean`).

**Remaining boundary:** `kazazi_conjecture_7_8_of_local` remains conditional on `hLocal : LocalTheorem10`; discharging the full finite dispatch for all remaining $2 \le k \le 10$ seam partitions, pure-$P$ models, and the remaining $55$ Two-Star domains inside the Lean kernel is ongoing on `research`. [Lean scope and receipt](../results/kazazi-backbite-reconfig/FORMALIZATION.md) · [Detailed build log](../results/kazazi-backbite-reconfig/lean/LEAN_STATUS.md).

---

## Erdős #287 (partial results)

**Status: Partial (`🟡`, open problem).** Lean 4 verifies the problem equivalence, sharp example $\{2, 3, 6\}$, $\max\text{-gap} \ge 2$, general $p$-adic obstruction engine, finite certificate up to $b \le 20{,}000$, and conditional reduction to `LinearPrimeCollisionHyp`. The full conjecture remains open. [Lean summary](../problems/erdos-287/LEAN.md).
