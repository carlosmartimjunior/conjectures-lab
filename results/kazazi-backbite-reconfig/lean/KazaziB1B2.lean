import KazaziDefs

/-!
# KazaziB1B2: Lemmas B1, B2, and Reduction of Connectivity to Hamiltonian Cycles

This module proves:
- **Lemma B1 (`lemma_B1`):** Any two openings of the same Hamiltonian cycle `C` (`n ≥ 3`)
  lie in the same connected component of `R(G)` (by rotating the opening along `C` via
  backbites pivoting on the opposite endpoint).
- **Lemma B2 (`lemma_B2`):** Under Dirac's condition (`IsDirac G`, `n ≥ 3`), every Hamiltonian
  path `A` reaches in `0` or `1` backbite an opening of a Hamiltonian cycle `K` of `G` with
  `|(E(K) \ E(A))| ≤ 2` and `|(E(A) \ E(K))| ≤ 1`.
- **Cycle Reduction Corollary (`connected_of_cycles_connected`):** Under `IsDirac G`, if all
  openings of all Hamiltonian cycles are connected in `R(G)`, then `R(G)` is connected for
  every finite graph of order `n ≥ 1`.
-/

namespace Kazazi

open Classical

section B1B2

variable {V : Type*}

/-! ## 1. Characterization of Openings and Lemma B1 -/

/-- In a simple cycle `c` of length `≥ 3`, any cycle-edge incident to `c[k]` goes to either
`c[(k + 1) % n]` or `c[(k + n - 1) % n]`. -/
lemma mem_cycleEdgeFinset_adj {c : List V} (hnd : c.Nodup) (h3 : 3 ≤ c.length)
    {k : ℕ} (hk : k < c.length) {y : V}
    (he : s(c[k]'hk, y) ∈ cycleEdgeFinset c) :
    y = c[(k + 1) % c.length]'(Nat.mod_lt _ (by omega)) ∨
    y = c[(k + c.length - 1) % c.length]'(Nat.mod_lt _ (by omega)) := by
  have hpos : 0 < c.length := by omega
  rw [mem_cycleEdgeFinset_iff hpos] at he
  rcases he with ⟨i, hi, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hki : k = i := (List.Nodup.getElem_inj_iff hnd).mp h1
    left
    subst hki
    exact h2
  · have hki : k = (i + 1) % c.length := (List.Nodup.getElem_inj_iff hnd).mp h1
    right
    have hi_eq : i = (k + c.length - 1) % c.length := by
      by_cases hlt : i + 1 < c.length
      · rw [Nat.mod_eq_of_lt hlt] at hki
        have hsub : k + c.length - 1 = i + c.length := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have hi_last : i = c.length - 1 := by omega
        have hmod0 : (i + 1) % c.length = 0 := by
          have : i + 1 = c.length := by omega
          rw [this, Nat.mod_self]
        rw [hmod0] at hki
        rw [hki, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        exact hi_last
    simpa [hi_eq] using h2

/-- Every opening of a Hamiltonian cycle `c` (`n ≥ 3`) is undirected-equivalent to a rotation
`c.rotate r` for some `r < c.length`. -/
lemma IsOpening.exists_rotate [Fintype V] {G : SimpleGraph V} {p c : List V}
    (hc : IsHamCycle G c) (hp : IsOpening G p c) :
    ∃ r < c.length, SameHamPath p (c.rotate r) := by
  have hn : p.length = c.length := hp.1.length_eq.trans hc.1.length_eq.symm
  have h3 : 3 ≤ c.length := hc.2.1
  have hpos : 0 < c.length := by omega
  have hp_sub : pathEdgeFinset p ⊆ cycleEdgeFinset c := by
    rcases hp.2 with ⟨h0, hins⟩
    rw [← hins]
    exact Finset.subset_insert _ _
  -- Find r < c.length such that p[0] = c[r]
  have hmem0 : p[0]'(by omega) ∈ c := hc.1.2.1 _
  rcases List.mem_iff_getElem.mp hmem0 with ⟨r, hr, hr_eq⟩
  -- Every consecutive edge of p lies in cycleEdgeFinset c
  have hedge : ∀ i (hi : i + 1 < c.length),
      s(p[i]'(by omega), p[i + 1]'(by omega)) ∈ cycleEdgeFinset c := by
    intro i hi
    apply hp_sub
    rw [mem_pathEdgeFinset_iff]
    exact ⟨i, by omega, rfl⟩
  -- Inspect p[1]
  have h1_mem : s(c[r]'hr, p[1]'(by omega)) ∈ cycleEdgeFinset c := by
    simpa only [hr_eq] using hedge 0 (by omega)
  rcases mem_cycleEdgeFinset_adj hc.1.1 h3 hr h1_mem with hfwd | hbwd
  · -- Forward orientation: p = c.rotate r
    refine ⟨r, hr, Or.inl ?_⟩
    have hidx : ∀ i (hi : i < c.length),
        p[i]'(by omega) = c[(r + i) % c.length]'(Nat.mod_lt _ hpos) := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i with
        | 0 =>
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hr]
          exact hr_eq.symm
        | 1 => exact hfwd
        | m + 2 =>
          have hm1 : p[m + 1]'(by omega) = c[(r + (m + 1)) % c.length]'(Nat.mod_lt _ hpos) :=
            ih (m + 1) (by omega) (by omega)
          have hm0 : p[m]'(by omega) = c[(r + m) % c.length]'(Nat.mod_lt _ hpos) :=
            ih m (by omega) (by omega)
          have he : s(c[(r + (m + 1)) % c.length]'(Nat.mod_lt _ hpos), p[m + 2]'(by omega)) ∈
              cycleEdgeFinset c := by
            simpa only [hm1] using hedge (m + 1) (by omega)
          rcases mem_cycleEdgeFinset_adj hc.1.1 h3 (Nat.mod_lt _ hpos) he with hplus | hminus
          · have hmod : ((r + (m + 1)) % c.length + 1) % c.length = (r + (m + 2)) % c.length := by
              rw [Nat.mod_add_mod]
              have hsum : r + (m + 1) + 1 = r + (m + 2) := by omega
              rw [hsum]
            simpa only [hmod] using hplus
          · exfalso
            have hmod : ((r + (m + 1)) % c.length + c.length - 1) % c.length =
                (r + m) % c.length := by
              have hlt : (r + (m + 1)) % c.length < c.length := Nat.mod_lt _ hpos
              have hge : 1 ≤ (r + (m + 1)) % c.length + c.length := by omega
              have heq1 : (r + (m + 1)) % c.length + c.length - 1 =
                  (r + (m + 1)) % c.length + (c.length - 1) := by omega
              rw [heq1, Nat.mod_add_mod]
              have hsum : r + (m + 1) + (c.length - 1) = (r + m) + c.length := by omega
              rw [hsum, Nat.add_mod_right]
            have hdup : p[m + 2]'(by omega) = p[m]'(by omega) := by
              rw [hm0]; simpa only [hmod] using hminus
            have hinj := (List.Nodup.getElem_inj_iff hp.1.1).mp hdup
            omega
    apply List.ext_getElem (by simp [hn])
    intro i hi1 hi2
    rw [List.getElem_rotate]
    have hcomm : (i + r) % c.length = (r + i) % c.length := by congr 1; omega
    simp only [hcomm]
    exact (hidx i (by omega)).symm
  · -- Backward orientation: p = (c.rotate ((r + 1) % c.length)).reverse
    refine ⟨(r + 1) % c.length, Nat.mod_lt _ hpos, Or.inr ?_⟩
    have hidx : ∀ i (hi : i < c.length),
        p[i]'(by omega) = c[(r + c.length - i) % c.length]'(Nat.mod_lt _ hpos) := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i with
        | 0 =>
          have : (r + c.length - 0) % c.length = r := by
            simp [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          simp only [this]
          exact hr_eq.symm
        | 1 => exact hbwd
        | m + 2 =>
          have hm1 : p[m + 1]'(by omega) =
              c[(r + c.length - (m + 1)) % c.length]'(Nat.mod_lt _ hpos) :=
            ih (m + 1) (by omega) (by omega)
          have hm0 : p[m]'(by omega) =
              c[(r + c.length - m) % c.length]'(Nat.mod_lt _ hpos) :=
            ih m (by omega) (by omega)
          have he : s(c[(r + c.length - (m + 1)) % c.length]'(Nat.mod_lt _ hpos),
              p[m + 2]'(by omega)) ∈ cycleEdgeFinset c := by
            simpa only [hm1] using hedge (m + 1) (by omega)
          rcases mem_cycleEdgeFinset_adj hc.1.1 h3 (Nat.mod_lt _ hpos) he with hplus | hminus
          · exfalso
            have hmod : ((r + c.length - (m + 1)) % c.length + 1) % c.length =
                (r + c.length - m) % c.length := by
              rw [Nat.mod_add_mod]; congr 1; omega
            have hdup : p[m + 2]'(by omega) = p[m]'(by omega) := by
              rw [hm0]; simpa only [hmod] using hplus
            have hinj := (List.Nodup.getElem_inj_iff hp.1.1).mp hdup
            omega
          · have hmod : ((r + c.length - (m + 1)) % c.length + c.length - 1) % c.length =
                (r + c.length - (m + 2)) % c.length := by
              have heq1 : (r + c.length - (m + 1)) % c.length + c.length - 1 =
                  (r + c.length - (m + 1)) % c.length + (c.length - 1) := by omega
              rw [heq1, Nat.mod_add_mod]
              have hsum : r + c.length - (m + 1) + (c.length - 1) =
                  (r + c.length - (m + 2)) + c.length := by omega
              rw [hsum, Nat.add_mod_right]
            simpa only [hmod] using hminus
    have hrev : p = (c.rotate ((r + 1) % c.length)).reverse := by
      apply List.ext_getElem (by simp [hn])
      intro i hi1 hi2
      rw [hidx i (by omega)]
      simp only [List.getElem_reverse, List.length_rotate, List.getElem_rotate]
      have hmod : (c.length - 1 - i + (r + 1) % c.length) % c.length =
          (r + c.length - i) % c.length := by
        rw [Nat.add_mod_mod]
        congr 1; omega
      simp only [hmod]
    rw [hrev, List.reverse_reverse]

/-- One opposite-endpoint backbite rotates a Hamiltonian cycle `c` backward by one position. -/
lemma IsHamCycle.backbiteStep_rotate_pred [Fintype V] {G : SimpleGraph V} {c : List V}
    (hc : IsHamCycle G c) :
    BackbiteStep G c (c.rotate (c.length - 1)) := by
  have h3 := hc.2.1
  rcases hc.2.2 with ⟨h0, hclose⟩
  have hleft : LeftBackbiteStep G c (backbiteAt c (c.length - 1)) := by
    refine ⟨c.length - 1, h0, by omega, by omega, (G.adj_comm _ _).mp hclose, rfl⟩
  have hrev : (c.rotate (c.length - 1)).reverse = backbiteAt c (c.length - 1) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.length_reverse, List.length_rotate] at hi1
    rw [List.getElem_reverse]
    simp only [List.length_rotate, List.getElem_rotate]
    by_cases hlt : i < c.length - 1
    · rw [backbiteAt_getElem_lt c hlt (by omega)]
      have hmod : (c.length - 1 - i + (c.length - 1)) % c.length = c.length - 1 - 1 - i := by
        have hsum : c.length - 1 - i + (c.length - 1) = (c.length - 1 - 1 - i) + c.length := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
    · have hi_eq : i = c.length - 1 := by omega
      rw [backbiteAt_getElem_ge c (by omega) (by omega)]
      simp only [hi_eq, Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
  exact ⟨c, backbiteAt c (c.length - 1), SameHamPath.refl c, Or.inr hrev.symm, hleft⟩

/-- One backbite rotates a Hamiltonian cycle `c` forward by one position (`c.rotate r → c.rotate (r+1)`). -/
lemma IsHamCycle.backbiteStep_rotate_succ [Fintype V] {G : SimpleGraph V} {c : List V}
    (hc : IsHamCycle G c) (r : ℕ) :
    BackbiteStep G (c.rotate r) (c.rotate (r + 1)) := by
  have hc1 := hc.rotate (r + 1)
  have hstep := hc1.backbiteStep_rotate_pred
  have hback : (c.rotate (r + 1)).rotate ((c.rotate (r + 1)).length - 1) = c.rotate r := by
    rw [List.length_rotate, List.rotate_rotate]
    have hsum : r + 1 + (c.length - 1) = r + c.length := by have := hc.2.1; omega
    rw [hsum]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_rotate]
    have hmod : (i + (r + c.length)) % c.length = (i + r) % c.length := by
      have : i + (r + c.length) = (i + r) + c.length := by omega
      rw [this, Nat.add_mod_right]
    simp only [hmod]
  rw [hback] at hstep
  exact hstep.symm hc1.1

lemma IsHamCycle.backbiteReach_rotate [Fintype V] {G : SimpleGraph V} {c : List V}
    (hc : IsHamCycle G c) (r : ℕ) :
    BackbiteReach G c (c.rotate r) := by
  induction r with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ r ih => exact Relation.ReflTransGen.tail ih (hc.backbiteStep_rotate_succ r)

/-- **Lemma B1:** Any two openings of the same Hamiltonian cycle `c` (`n ≥ 3`) lie in the same
connected component of `R(G)`. -/
theorem lemma_B1 [Fintype V] {G : SimpleGraph V} {c : List V} (hc : IsHamCycle G c)
    {p q : List V} (hp : IsOpening G p c) (hq : IsOpening G q c) :
    SameComponent G p q := by
  rcases hp.exists_rotate hc with ⟨r₁, _, hpr₁⟩
  rcases hq.exists_rotate hc with ⟨r₂, _, hqr₂⟩
  have h1 : SameComponent G p c :=
    (SameComponent.of_sameHamPath G hpr₁).trans
      ((SameComponent.of_reach (hc.backbiteReach_rotate r₁)).symm hc.1)
  have h2 : SameComponent G c q :=
    (SameComponent.of_reach (hc.backbiteReach_rotate r₂)).trans
      (SameComponent.of_sameHamPath G hqr₂.symm)
  exact h1.trans h2

/-! ## 2. Edge Differences of `backbiteAt` and Lemma B2 -/

lemma pathEdgeFinset_backbiteAt_subset (p : List V) {j : ℕ} (h0 : 0 < p.length)
    (hj : j < p.length) (_h2 : 2 ≤ j) :
    pathEdgeFinset (backbiteAt p j) ⊆ insert s(p[0]'h0, p[j]'hj) (pathEdgeFinset p) := by
  intro e he
  rw [mem_pathEdgeFinset_iff] at he
  rcases he with ⟨i, hi, rfl⟩
  rw [backbiteAt_length] at hi
  rw [Finset.mem_insert, mem_pathEdgeFinset_iff]
  have hjle : j ≤ p.length := Nat.le_of_lt hj
  by_cases hlt : i + 1 < j
  · right
    rw [backbiteAt_getElem_lt p (by omega) hjle, backbiteAt_getElem_lt p hlt hjle]
    refine ⟨j - 1 - (i + 1), by omega, ?_⟩
    have heq : j - 1 - (i + 1) + 1 = j - 1 - i := by omega
    simp only [heq]
    exact Sym2.eq_swap
  · by_cases heq : i + 1 = j
    · left
      rw [backbiteAt_getElem_lt p (by omega) hjle, backbiteAt_getElem_ge p (by omega) (by omega)]
      have hsub : j - 1 - i = 0 := by omega
      simp only [hsub, heq]
    · right
      rw [backbiteAt_getElem_ge p (by omega) (by omega),
          backbiteAt_getElem_ge p (by omega) (by omega)]
      exact ⟨i, hi, rfl⟩

lemma pathEdgeFinset_subset_backbiteAt (p : List V) {j : ℕ} (h0 : 0 < p.length)
    (hj : j < p.length) (h2 : 2 ≤ j) :
    pathEdgeFinset p ⊆ insert s(p[j - 1]'(by omega), p[j]'hj) (pathEdgeFinset (backbiteAt p j)) := by
  have hjle : j ≤ p.length := Nat.le_of_lt hj
  have hinv := backbiteAt_involution p hjle
  have hsub := pathEdgeFinset_backbiteAt_subset (backbiteAt p j)
    (by rw [backbiteAt_length]; exact h0) (by rw [backbiteAt_length]; exact hj) h2
  rw [hinv] at hsub
  have he0 : (backbiteAt p j)[0]'(by rw [backbiteAt_length]; exact h0) = p[j - 1]'(by omega) := by
    rw [backbiteAt_getElem_lt p (by omega) hjle]
    simp
  have hej : (backbiteAt p j)[j]'(by rw [backbiteAt_length]; exact hj) = p[j]'hj :=
    backbiteAt_getElem_ge p (le_refl j) hj
  simpa only [he0, hej] using hsub

/-- **Lemma B2 (Dirac Closure in `≤ 1` Backbite):** Under `IsDirac G` (`n ≥ 3`), every
Hamiltonian path `A` of `G` reaches in `0` or `1` backbite an opening `K` of a Hamiltonian cycle
of `G` with `|E(K) \ E(A)| ≤ 2` and `|E(A) \ E(K)| ≤ 1`. -/
theorem lemma_B2 [Fintype V] {G : SimpleGraph V} (hD : IsDirac G) (h3 : 3 ≤ Fintype.card V)
    {A : List V} (hA : IsHamPath G A) :
    ∃ K : List V, IsHamCycle G K ∧ (A = K ∨ BackbiteStep G A K) ∧
      (cycleEdgeFinset K \ pathEdgeFinset A).card ≤ 2 ∧
      (pathEdgeFinset A \ cycleEdgeFinset K).card ≤ 1 := by
  have hlen : A.length = Fintype.card V := hA.length_eq
  have hpos : 0 < A.length := by omega
  have hlast_lt : A.length - 1 < A.length := by omega
  by_cases hadj_ends : G.Adj (A[0]'hpos) (A[A.length - 1]'hlast_lt)
  · -- Direct closure (0 backbites)
    refine ⟨A, ⟨hA, by omega, hpos, (G.adj_comm _ _).mp hadj_ends⟩, Or.inl rfl, ?_, ?_⟩
    · rw [cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega)]
      have hsub : insert s(A[A.length - 1]'hlast_lt, A[0]'hpos) (pathEdgeFinset A) \
          pathEdgeFinset A ⊆ {s(A[A.length - 1]'hlast_lt, A[0]'hpos)} := by
        intro e he
        rw [Finset.mem_sdiff, Finset.mem_insert] at he
        rcases he.1 with rfl | hmem
        · exact Finset.mem_singleton_self _
        · exact (he.2 hmem).elim
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · rw [cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega)]
      have hemp : pathEdgeFinset A \
          insert s(A[A.length - 1]'hlast_lt, A[0]'hpos) (pathEdgeFinset A) = ∅ := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and,
          not_or, not_not]
        intro hmem _
        exact hmem
      simp [hemp]
  · -- Pigeonhole on {1, ..., n-1}: d(p_0) + d(p_{n-1}) ≥ n > n - 1
    let n := A.length
    have hn3 : 3 ≤ n := by omega
    let u := A[0]'hpos
    let w := A[n - 1]'hlast_lt
    -- Index sets in Fin n
    let S : Finset (Fin n) := Finset.univ.filter (fun i => G.Adj u (A[i.1]'i.2))
    let T : Finset (Fin n) := Finset.univ.filter (fun i =>
      ∃ h1 : 1 ≤ i.1, G.Adj (A[i.1 - 1]'(by omega)) w)
    let U : Finset (Fin n) := Finset.univ.filter (fun i => 1 ≤ i.1)
    -- |S| = deg_G(u)
    have hS_card : S.card = G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun i _ => A[i.1]'i.2) ?_ ?_ ?_
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact (SimpleGraph.mem_neighborFinset G u _).mpr hi
      · intro i _ j _ hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hA.1).mp hij)
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        rcases List.mem_iff_getElem.mp (hA.2.1 v) with ⟨idx, hidx, hget⟩
        refine ⟨⟨idx, hidx⟩, ?_, hget⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa only [hget] using hv
    -- |T| = deg_G(w)
    have hT_card : T.card = G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun i hi =>
        A[i.1 - 1]'(by
          have h := (Finset.mem_filter.mp hi).2
          omega)) ?_ ?_ ?_
      · intro i hi
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨h1, hadj⟩
        exact (SimpleGraph.mem_neighborFinset G w _).mpr ((G.adj_comm _ _).mp hadj)
      · intro i hi j hj hij
        have hi1 : 1 ≤ i.1 := (Finset.mem_filter.mp hi).2.1
        have hj1 : 1 ≤ j.1 := (Finset.mem_filter.mp hj).2.1
        have hsub : i.1 - 1 = j.1 - 1 := (List.Nodup.getElem_inj_iff hA.1).mp hij
        exact Fin.ext (by omega)
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        rcases List.mem_iff_getElem.mp (hA.2.1 v) with ⟨idx, hidx, hget⟩
        have hidx_lt : idx < n - 1 := by
          by_contra hge
          have heq : idx = n - 1 := by omega
          have hvw : v = w := by simpa only [heq] using hget.symm
          exact G.ne_of_adj (by simpa only [hvw] using hv) rfl
        refine ⟨⟨idx + 1, by omega⟩, ?_, by simpa using hget⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by omega, ?_⟩
        simp only [Nat.add_sub_cancel]
        exact (G.adj_comm _ _).mp (by simpa only [hget] using hv)
    -- S ⊆ U and T ⊆ U
    have hSU : S ⊆ U := by
      intro i hi
      simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt
      have hi0 : i.1 = 0 := by omega
      exact G.ne_of_adj (by simpa only [u, hi0] using hi) rfl
    have hTU : T ⊆ U := by
      intro i hi
      simp only [T, U, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    -- |U| = n - 1
    have hU_card : U.card = n - 1 := by
      have hcompl : U = Finset.univ.erase ⟨0, hpos⟩ := by
        ext i
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
          ne_eq, Fin.ext_iff]
        omega
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    -- Pigeonhole: |S ∩ T| > 0
    have hinter_pos : 0 < (S ∩ T).card := by
      have hunion_le : (S ∪ T).card ≤ U.card := Finset.card_le_card (Finset.union_subset hSU hTU)
      have hinc := Finset.card_union_add_card_inter S T
      have hDu : n ≤ 2 * G.degree u := by dsimp only [n]; rw [hlen]; exact hD u
      have hDw : n ≤ 2 * G.degree w := by dsimp only [n]; rw [hlen]; exact hD w
      omega
    rcases Finset.card_pos.mp hinter_pos with ⟨i, hi⟩
    rw [Finset.mem_inter] at hi
    have hiS : G.Adj u (A[i.1]'i.2) := (Finset.mem_filter.mp hi.1).2
    rcases (Finset.mem_filter.mp hi.2).2 with ⟨hi1, hiT⟩
    -- Non-adjacency of endpoints excludes border index i = 1
    have hi2 : 2 ≤ i.1 := by
      by_contra hlt
      have heq1 : i.1 = 1 := by omega
      exact hadj_ends (by simpa only [u, w, heq1] using hiT)
    -- Apply backbite at pivot i.1
    let K := backbiteAt A i.1
    have hleft : LeftBackbiteStep G A K := ⟨i.1, hpos, i.2, hi2, hiS, rfl⟩
    have hK_path : IsHamPath G K := hleft.preserves_isHamPath hA
    have hK_len : K.length = n := backbiteAt_length A i.1
    have hK_cycle : IsHamCycle G K := by
      refine ⟨hK_path, by omega, by omega, ?_⟩
      have hk0 : K[0]'(by omega) = A[i.1 - 1]'(by omega) := by
        simp only [K]
        rw [backbiteAt_getElem_lt A (by omega) (Nat.le_of_lt i.2)]
        simp
      have hklast : K[K.length - 1]'(by omega) = w := by
        simp only [K, hK_len]
        rw [backbiteAt_getElem_ge A (by omega) (by omega)]
      simp only [hk0, hklast]
      exact (G.adj_comm _ _).mp hiT
    refine ⟨K, hK_cycle, Or.inr (BackbiteStep.of_left hleft), ?_, ?_⟩
    · -- |cycleEdgeFinset K \ pathEdgeFinset A| ≤ 2
      rw [cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega)]
      have hsub1 := pathEdgeFinset_backbiteAt_subset A hpos i.2 hi2
      have hsub2 : insert s(K[K.length - 1]'(by omega), K[0]'(by omega)) (pathEdgeFinset K) \
          pathEdgeFinset A ⊆
          {s(K[K.length - 1]'(by omega), K[0]'(by omega)), s(A[0]'hpos, A[i.1]'i.2)} := by
        intro e he
        rw [Finset.mem_sdiff, Finset.mem_insert] at he
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases he.1 with rfl | hKmem
        · exact Or.inl rfl
        · have hmem := hsub1 hKmem
          rw [Finset.mem_insert] at hmem
          rcases hmem with rfl | hAmem
          · exact Or.inr rfl
          · exact (he.2 hAmem).elim
      exact le_trans (Finset.card_le_card hsub2) (by
        have := Finset.card_insert_le
          s(K[K.length - 1]'(by omega), K[0]'(by omega))
          ({s(A[0]'hpos, A[i.1]'i.2)} : Finset (Sym2 V))
        simpa using this)
    · -- |pathEdgeFinset A \ cycleEdgeFinset K| ≤ 1
      rw [cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega)]
      have hsub1 := pathEdgeFinset_subset_backbiteAt A hpos i.2 hi2
      have hsub2 : pathEdgeFinset A \
          insert s(K[K.length - 1]'(by omega), K[0]'(by omega)) (pathEdgeFinset K) ⊆
          {s(A[i.1 - 1]'(by omega), A[i.1]'i.2)} := by
        intro e he
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at he
        have hmem := hsub1 he.1
        rw [Finset.mem_insert] at hmem
        rcases hmem with rfl | hKmem
        · exact Finset.mem_singleton_self _
        · exact (he.2.2 hKmem).elim
      exact le_trans (Finset.card_le_card hsub2) (by simp)

/-! ## 3. Reduction of Backbite Connectivity to Hamiltonian Cycles -/

/-- **Cycle Reduction Corollary:** Under `IsDirac G`, if any prescribed openings of any two
Hamiltonian cycles of `G` lie in the same component of `R(G)`, then `R(G)` is connected for
every finite graph of order `n ≥ 1` (and trivially also for `n = 0`). -/
theorem connected_of_cycles_connected [Fintype V] (G : SimpleGraph V) (hD : IsDirac G)
    (hCycles : 3 ≤ Fintype.card V →
      ∀ (H C : List V), IsHamCycle G H → IsHamCycle G C →
        ∀ (p q : List V), IsOpening G p H → IsOpening G q C → SameComponent G p q) :
    ∀ (A B : List V), IsHamPath G A → IsHamPath G B → SameComponent G A B := by
  intro A B hA hB
  by_cases h3 : Fintype.card V ≤ 3
  · exact dirac_connected_le_three G hD h3 A B hA hB
  · have hge3 : 3 ≤ Fintype.card V := by omega
    rcases lemma_B2 hD hge3 hA with ⟨H, hH, hAH, _, _⟩
    rcases lemma_B2 hD hge3 hB with ⟨C, hC, hBC, _, _⟩
    have h1 : SameComponent G A H := by
      rcases hAH with rfl | hstep
      · exact SameComponent.refl G A
      · exact SameComponent.of_step hstep
    have h2 : SameComponent G H C :=
      hCycles hge3 H C hH hC H C hH.isOpening_self hC.isOpening_self
    have h3' : SameComponent G C B := by
      have hBC' : SameComponent G B C := by
        rcases hBC with rfl | hstep
        · exact SameComponent.refl G B
        · exact SameComponent.of_step hstep
      exact hBC'.symm hB
    exact (h1.trans h2).trans h3'

/-- Equivalent quotient-level statement: every two vertices of `R(G)` are connected by
`Relation.ReflTransGen (BackbiteRel G)`. -/
theorem undirHamPath_connected_of_cycles [Fintype V] (G : SimpleGraph V) (hD : IsDirac G)
    (hCycles : 3 ≤ Fintype.card V →
      ∀ (H C : List V), IsHamCycle G H → IsHamCycle G C →
        ∀ (p q : List V), IsOpening G p H → IsOpening G q C → SameComponent G p q) :
    ∀ x y : UndirHamPath G, Relation.ReflTransGen (BackbiteRel G) x y := by
  intro x y
  induction x using Quotient.inductionOn with | _ p =>
  induction y using Quotient.inductionOn with | _ q =>
  rw [reflTransGen_backbiteRel_iff]
  exact connected_of_cycles_connected G hD hCycles p.1 q.1 p.2 q.2

end B1B2

end Kazazi

#print axioms Kazazi.IsOpening.exists_rotate
#print axioms Kazazi.lemma_B1
#print axioms Kazazi.lemma_B2
#print axioms Kazazi.connected_of_cycles_connected
#print axioms Kazazi.undirHamPath_connected_of_cycles
