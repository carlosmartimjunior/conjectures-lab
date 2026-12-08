import KazaziB1B2
import KazaziReconnect

/-!
# KazaziGlobal: Global Inductive Descent and Kazazi Conjecture 7.8 (§5)

This module formalizes Section 5 of `review/MANUSCRITO.md`, combining:
- `KazaziClosure.exists_twoFactor_descent` (§§2–3),
- `KazaziReconnect.reconnect_to_hamCycle` (§4),
- `KazaziDefs.edgeBeta_triangle` and `KazaziDefs.connected_of_fin` (§1), and
- `KazaziB1B2.connected_of_cycles_connected` (Lemmas B1–B2 and base cases `n ≤ 3`)

to prove unconditionally that the local 10-switch theorem (`Kazazi.LocalTheorem10`, Teorema A)
implies Kazazi Conjecture 7.8 (`arXiv:2610.05068v1`) for every finite simple Dirac graph `G`:
```lean
theorem kazazi_conjecture_7_8_of_local (hLocal : LocalTheorem10) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsDirac G →
      ∀ x y : UndirHamPath G, Relation.ReflTransGen (BackbiteRel G) x y
```
-/

namespace Kazazi

open Classical

section Global

/-- **Hamiltonian Cycle Descent (`review/MANUSCRITO.md`, §5):**
For any finite simple Dirac graph `G` and distinct Hamiltonian cycles `H, C` (`β(H, C) > 0`),
there exists an intermediate Hamiltonian cycle `J` of `G` such that:
- `β(H, J) ≤ 10`, and
- `β(J, C) < β(H, C)`. -/
theorem exists_hamCycle_descent {V : Type*} [Fintype V] {G : SimpleGraph V} (hD : IsDirac G)
    {H C : List V} (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hpos : 0 < edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) :
    ∃ J : List V, IsHamCycle G J ∧
      edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset J) ≤ 10 ∧
      edgeBeta (cycleEdgeFinset J) (cycleEdgeFinset C) <
        edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) := by
  rcases exists_twoFactor_descent hD hH hC hpos with ⟨T, hT, hbud, hdec⟩
  rcases reconnect_to_hamCycle hD hC (numCycles T - 1) T hT (le_refl _) with
    ⟨J, hJ, hbeta_TJ, hbeta_JC⟩
  have htri := edgeBeta_triangle (cycleEdgeFinset H) T.edgeFinset (cycleEdgeFinset J)
  exact ⟨J, hJ, by omega, lt_of_le_of_lt hbeta_JC hdec⟩

/-- **Strong Induction on `k = β(H, C)` on `Fin n` (`n ≥ 3`):**
Under `LocalTheorem10`, any prescribed openings of any two Hamiltonian cycles `H, C` of a
Dirac graph `G` on `Fin n` (`n ≥ 3`) lie in the same component of `R(G)`. -/
theorem hamCycles_connected_fin_of_local (hLocal : LocalTheorem10)
    (n : ℕ) (hn3 : 3 ≤ n) (G : SimpleGraph (Fin n)) (hD : IsDirac G) :
    ∀ (H C : List (Fin n)), IsHamCycle G H → IsHamCycle G C →
      ∀ (p q : List (Fin n)), IsOpening G p H → IsOpening G q C → SameComponent G p q := by
  have hind : ∀ (k : ℕ),
      ∀ (H C : List (Fin n)), IsHamCycle G H → IsHamCycle G C →
        edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) = k →
        ∀ (p q : List (Fin n)), IsOpening G p H → IsOpening G q C → SameComponent G p q := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H C hH hC hk p q hp hq
      by_cases hle10 : k ≤ 10
      · exact hLocal n hn3 G hD H C hH hC (by omega) p q hp hq
      · have hpos : 0 < edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) := by omega
        rcases exists_hamCycle_descent hD hH hC hpos with ⟨J, hJ, hHJ10, hJC_lt⟩
        have h1 : SameComponent G p J :=
          hLocal n hn3 G hD H J hH hJ hHJ10 p J hp hJ.isOpening_self
        have h2 : SameComponent G J q :=
          ih (edgeBeta (cycleEdgeFinset J) (cycleEdgeFinset C)) (by omega)
            J C hJ hC rfl J q hJ.isOpening_self hq
        exact h1.trans h2
  intro H C hH hC p q hp hq
  exact hind (edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) H C hH hC rfl p q hp hq

/-- Backbite connectivity of oriented Hamiltonian paths on any finite simple Dirac graph `G`. -/
theorem hamPaths_connected_of_local (hLocal : LocalTheorem10)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hD : IsDirac G) :
    ∀ p q : List V, IsHamPath G p → IsHamPath G q → SameComponent G p q := by
  apply connected_of_fin G hD
  intro H hDH
  apply connected_of_cycles_connected H hDH
  intro hge3
  have hn3 : 3 ≤ Fintype.card V := by simpa only [Fintype.card_fin] using hge3
  exact hamCycles_connected_fin_of_local hLocal (Fintype.card V) hn3 H hDH

/-- **Main Theorem (Kazazi Conjecture 7.8 from `LocalTheorem10`):**
Assuming `LocalTheorem10` (Teorema A of `review/MANUSCRITO.md`), for every finite simple graph
`G` satisfying Dirac's condition `δ(G) ≥ ⌈n / 2⌉`, any two undirected Hamiltonian paths of `G`
lie in the same connected component of the backbite reconfiguration graph `R(G)`. -/
theorem kazazi_conjecture_7_8_of_local (hLocal : LocalTheorem10) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsDirac G →
      ∀ x y : UndirHamPath G, Relation.ReflTransGen (BackbiteRel G) x y := by
  intro V _ _ G hD x y
  induction x using Quotient.inductionOn with | _ p =>
  induction y using Quotient.inductionOn with | _ q =>
  rw [reflTransGen_backbiteRel_iff]
  exact hamPaths_connected_of_local hLocal G hD p.1 q.1 p.2 q.2

end Global

end Kazazi

#print axioms Kazazi.exists_hamCycle_descent
#print axioms Kazazi.hamCycles_connected_fin_of_local
#print axioms Kazazi.hamPaths_connected_of_local
#print axioms Kazazi.kazazi_conjecture_7_8_of_local
