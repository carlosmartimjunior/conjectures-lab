# Lean 4 verification: Kazazi’s backbite reconfiguration conjecture

[Landing page](README.md) · [Written proof](PROOF.md) · [Transport theorem](TRANSPORT.md) · [Independent audit](AUDIT.md) · [Detailed Lean log](lean/LEAN_STATUS.md)

**Status: `🟢` Partial formalization (computer-assisted proof).** Across **$28$ Lean 4 (`v4.35.0` + Mathlib) modules** plus the executable Two-Star auditor [`CheckTwoStarDomains.lean`](lean/CheckTwoStarDomains.lean), the development has **zero `sorry`**, **zero `admit`**, **zero custom axioms**, and **zero `native_decide` (`Lean.ofReduceBool`)**. Every audited declaration depends exclusively on subsets of `[propext, Classical.choice, Quot.sound]`.

---

## 1. Headline theorems verified in Lean 4

- **Unconditional global descent (`LocalTheorem10 → Conjecture 7.8`):**
  **Lean excerpt**
  ```lean
  theorem kazazi_conjecture_7_8_of_local (hLocal : LocalTheorem10) :
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsDirac G →
        ∀ x y : UndirHamPath G, Relation.ReflTransGen (BackbiteRel G) x y
  ```
  Defined in [`KazaziGlobal.lean`](lean/KazaziGlobal.lean). Proves §§1–5 of [PROOF.md](PROOF.md) in full generality for arbitrary finite vertex types `V` and both parities under exact `IsDirac G` (`∀ v, Fintype.card V ≤ 2 * G.degree v`, proven equivalent to $\delta(G) \ge \lceil n/2 \rceil$ in `KazaziDefs.lean`).
- **Complete local analytic reduction (`KazaziLocalBase`, `KazaziBlocks`, `KazaziTransport`, `KazaziGapFamilies`, `KazaziFilters`, `KazaziTwoStar`):**
  - Base cases $\beta = 0$ (via `lemma_B1`) and $\beta \ne 1$; route and bridge inductive descent (`localTheorem10_of_certificates`).
  - Block decomposition `BlockDecomp G H C k` and $D_k \times \{H \leftrightarrow C\}$ symmetry (`certificate_of_frame`, `LocalCertificate.reverseTargets`).
  - Full degree-$2$ contraction and subdivision transport (`contract_localCertificate`, `lift_localCertificate_subdivide`, `MarkedGaps.transport`) across arbitrary independent gap lengths.
  - Stage 1 filter (`localCertificate_of_sufficientPair`) and Stage (c) alternating-circuit filter (`stage_c_alternating_circuit` via Dirac reconnection).
  - End-to-end Two-Star physical realization (`exists_realized_candidate_with_layout`) from `BlockDecomp` into the real Dirac graph $G$.
- **Kernel-verified finite closures already discharged:**
  - **Two-Star Domain 0 (`localCertificate_of_twoStarDomainZero`):** all $28$ model payloads (`SEVEN_COVERAGE.json`, `domains[0]`, word `[1,-5,-6,-7,4,3,2]`, $32$ occupancy rows, $29$ keys) verified by `rfl` in Lean and transported to arbitrary independent block lengths (`KazaziTwoStarDomain0*.lean`).
  - **4-Switch archive and squares (`KazaziFourSwitch.lean`, `KazaziFourSquares.lean`):** complete $k = 4$ layout verification across all $16$ singleton masks by `rfl`.
  - **Executable Two-Star domain audit (`CheckTwoStarDomains.lean`):** accepts all $56$ Two-Star domains and all $14{,}451$ occupancy masks from the historical archive.

## 2. Exact remaining formalization boundary

The headline theorem `kazazi_conjecture_7_8_of_local` still takes `hLocal : LocalTheorem10` as an explicit hypothesis. What remains to remove `hLocal` completely in Lean is the finite kernel dispatch connecting all remaining $k \in \{2, \ldots, 10\}$ seam partitions, pure-$P$ models, and the remaining $55$ Two-Star domains to `localTheorem10_of_certificates`.

---

## 3. Module inventory (28 modules + executable auditor)

| Phase | Modules | Role |
| --- | --- | --- |
| **Phase 1: Core & B1–B2** | [`KazaziDefs.lean`](lean/KazaziDefs.lean), [`KazaziB1B2.lean`](lean/KazaziB1B2.lean) | `UndirHamPath`, `BackbiteRel`, `IsDirac`, `IsTwoFactor`, `edgeBeta`, `n ≤ 3`, Lemmas B1–B2, `LocalTheorem10` |
| **Phase 2: Global Descent (§§2–5)** | [`Kazazi2Factor.lean`](lean/Kazazi2Factor.lean), [`KazaziWindow.lean`](lean/KazaziWindow.lean), [`KazaziClosure.lean`](lean/KazaziClosure.lean), [`KazaziReconnect.lean`](lean/KazaziReconnect.lean), [`KazaziGlobal.lean`](lean/KazaziGlobal.lean) | Cycle permutations, alternating trails & $5$-edge window, virtual-successor closure & $L=zu$ elongation, sharpened KPS reconnection ($Y = \varnothing$ included), `kazazi_conjecture_7_8_of_local` |
| **Phase 3: Local Analytic Machinery** | [`KazaziLocalBase.lean`](lean/KazaziLocalBase.lean), [`KazaziBlocks.lean`](lean/KazaziBlocks.lean), [`KazaziTransport.lean`](lean/KazaziTransport.lean), [`KazaziGapFamilies.lean`](lean/KazaziGapFamilies.lean), [`KazaziGapExamples.lean`](lean/KazaziGapExamples.lean), [`KazaziTwoStar.lean`](lean/KazaziTwoStar.lean), [`KazaziTwoStarPayload.lean`](lean/KazaziTwoStarPayload.lean), [`KazaziMarkedRoute.lean`](lean/KazaziMarkedRoute.lean), [`KazaziFilters.lean`](lean/KazaziFilters.lean) | $\beta \in \{0,1\}$, block decomposition & $D_k$ symmetry, degree-$2$ contraction/subdivision & marked-gap transport, Two-Star physical realization, Stage 1 & Stage (c) filters |
| **Phase 4 (in progress): Finite Closures** | [`KazaziTwoStarDomain0Data.lean`](lean/KazaziTwoStarDomain0Data.lean), [`KazaziTwoStarDomain0.lean`](lean/KazaziTwoStarDomain0.lean), [`KazaziTwoStarDomain0Layout.lean`](lean/KazaziTwoStarDomain0Layout.lean), [`KazaziTwoStarDomain0Final.lean`](lean/KazaziTwoStarDomain0Final.lean), [`KazaziFourWords.lean`](lean/KazaziFourWords.lean), [`KazaziFourArchive.lean`](lean/KazaziFourArchive.lean), [`KazaziFourBudget.lean`](lean/KazaziFourBudget.lean), [`KazaziFourNormalization.lean`](lean/KazaziFourNormalization.lean), [`KazaziFourSeams.lean`](lean/KazaziFourSeams.lean), [`KazaziFourSquares.lean`](lean/KazaziFourSquares.lean), [`KazaziSquareFrame.lean`](lean/KazaziSquareFrame.lean), [`KazaziFourSwitch.lean`](lean/KazaziFourSwitch.lean), [`CheckTwoStarDomains.lean`](lean/CheckTwoStarDomains.lean) | Kernel-verified Two-Star Domain 0 closure (`localCertificate_of_twoStarDomainZero`), $4$-switch finite archive & square models, and executable $56$-domain Two-Star verifier |

---

## 4. Reproducing the Lean build

With Lean `v4.35.0` (`elan`) and a prebuilt Mathlib `.lake/packages` directory pointed to by `-PackagesDir`:

```powershell
pwsh -NoProfile -File results/kazazi-backbite-reconfig/lean/verify-lean.ps1 -Clean -PackagesDir <path-to-mathlib-packages>
```

The script fails automatically on any compiler error, any warning, or any `#print axioms` output outside `{propext, Classical.choice, Quot.sound}`.
