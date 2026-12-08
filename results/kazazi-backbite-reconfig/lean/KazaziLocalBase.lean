import KazaziB1B2
import KazaziWindow

namespace Kazazi

open Classical
noncomputable section

variable {V : Type*} [Fintype V] {G S : SimpleGraph V} {H C p q A K : List V} {k : ℕ}

/-- The strong induction hypothesis for the local proof. -/
def LocalBelow (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ {H C p q : List V}, IsHamCycle G H → IsHamCycle G C →
    edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) < k →
    IsOpening G p H → IsOpening G q C → SameComponent G p q

private theorem cycleCard (hH : IsHamCycle G H) :
    (cycleEdgeFinset H).card = Fintype.card V := by
  rw [← hamCycleGraph_edgeFinset hH.1.1 hH.2.1]
  exact hH.toTwoFactor.card_edgeFinset

theorem beta_zero_connected (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hβ : edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) = 0)
    (hp : IsOpening G p H) (hq : IsOpening G q C) :
    cycleEdgeFinset H = cycleEdgeFinset C ∧ SameComponent G p q := by
  have hsub : cycleEdgeFinset H ⊆ cycleEdgeFinset C := by
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hβ)
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [cycleCard hH, cycleCard hC])
  refine ⟨he, lemma_B1 hH hp ⟨hq.1, ?_⟩⟩
  rw [he]
  exact hq.2

theorem beta_ne_one (hH : IsHamCycle G H) (hC : IsHamCycle G C) :
    edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) ≠ 1 := by
  intro hβ
  have hc := edgeBeta_symm (cycleCard hH |>.trans (cycleCard hC).symm)
  rw [hβ] at hc
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hβ
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hc.symm
  induction e using Sym2.ind with
  | _ a b =>
    have hr : (redGraph H C).Adj a b := (redGraph_adj_iff hH C a b).mpr (by
      rw [he]; exact Finset.mem_singleton_self _)
    have hr' : (redGraph H C).Adj b a := (redGraph H C).adj_symm hr
    have blueAt (v : V) (hd : 0 < (redGraph H C).degree v) :
        ∃ w, (blueGraph H C).Adj v w := by
      rw [redGraph_degree_eq_blueGraph_degree hH hC v, ← SimpleGraph.card_neighborFinset_eq_degree] at hd
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hd
      exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩
    have degreePos {v w : V} (hh : (redGraph H C).Adj v w) :
        0 < (redGraph H C).degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hh⟩
    obtain ⟨x, hx⟩ := blueAt a (degreePos hr)
    obtain ⟨y, hy⟩ := blueAt b (degreePos hr')
    have hm (v w : V) (h : (blueGraph H C).Adj v w) : s(v,w) = f := by
      have hmem := (blueGraph_adj_iff H hC v w).mp h
      rwa [hf, Finset.mem_singleton] at hmem
    have hab := (redGraph H C).ne_of_adj hr
    have hxy := (hm a x hx).trans (hm b y hy).symm
    rcases Sym2.eq_iff.mp hxy with h | h
    · exact hab h.1
    · exact redGraph_blueGraph_disjoint hH hC a b ⟨hr, by simpa only [h.2] using hx⟩

omit [Fintype V] in
theorem backbiteReach_mono (h : S ≤ G) (hr : BackbiteReach S p q) :
    BackbiteReach G p q := by
  induction hr with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨p', q', hp, hq, j, h0, hj, h2, ha, he⟩ := hs
    exact ih.tail ⟨p', q', hp, hq, j, h0, hj, h2, h ha, he⟩

theorem step_descent_of_route_closure (ih : LocalBelow G k)
    (hH : IsHamCycle G H) (hC : IsHamCycle G C) (hK : IsHamCycle G K)
    (hp : IsOpening G p H) (hq : IsOpening G q C)
    {p₀ : List V} (h₀ : IsOpening G p₀ H) (hr : BackbiteReach G p₀ A)
    (ha : IsOpening G A K) (hb : edgeBeta (cycleEdgeFinset K) (cycleEdgeFinset C) < k) :
    SameComponent G p q :=
  ((lemma_B1 hH hp h₀).trans (.of_reach hr)).trans (ih hK hC hb ha hq)

private theorem b2_component (hD : IsDirac G) (hn : 3 ≤ Fintype.card V)
    (hA : IsHamPath G A) :
    ∃ K, IsHamCycle G K ∧ SameComponent G A K ∧
      edgeBeta (cycleEdgeFinset K) (pathEdgeFinset A) ≤ 2 ∧
      edgeBeta (pathEdgeFinset A) (cycleEdgeFinset K) ≤ 1 := by
  obtain ⟨K, hK, h, hin, hout⟩ := lemma_B2 hD hn hA
  exact ⟨K, hK, h.elim (fun he => he ▸ .refl G A) .of_step, hin, hout⟩

theorem step_descent_of_route_cost (ih : LocalBelow G k) (hk : 3 ≤ k)
    (hD : IsDirac G) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hp : IsOpening G p H) (hq : IsOpening G q C)
    {p₀ : List V} (h₀ : IsOpening G p₀ H) (hr : BackbiteReach G p₀ A)
    (hb : edgeBeta (pathEdgeFinset A) (cycleEdgeFinset C) ≤ k - 3) :
    SameComponent G p q := by
  have hn : 3 ≤ Fintype.card V := hH.1.length_eq ▸ hH.2.1
  obtain ⟨K, hK, hAK, hin, _⟩ := b2_component hD hn (hr.preserves_isHamPath h₀.1)
  have htri := edgeBeta_triangle (cycleEdgeFinset K) (pathEdgeFinset A) (cycleEdgeFinset C)
  exact (((lemma_B1 hH hp h₀).trans (.of_reach hr)).trans hAK).trans
    (ih hK hC (by omega) hK.isOpening_self hq)

theorem step_descent_of_reverse_route_closure (ih : LocalBelow G k)
    (hH : IsHamCycle G H) (hC : IsHamCycle G C) (hK : IsHamCycle G K)
    (hp : IsOpening G p H) (hq : IsOpening G q C)
    {q₀ : List V} (h₀ : IsOpening G q₀ C) (hr : BackbiteReach G q₀ A)
    (ha : IsOpening G A K) (hb : edgeBeta (cycleEdgeFinset K) (cycleEdgeFinset H) < k) :
    SameComponent G p q :=
  (step_descent_of_route_closure ih hC hH hK hq hp h₀ hr ha hb).symm hq.1

theorem step_descent_of_reverse_route_cost (ih : LocalBelow G k) (hk : 3 ≤ k)
    (hD : IsDirac G) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hp : IsOpening G p H) (hq : IsOpening G q C)
    {q₀ : List V} (h₀ : IsOpening G q₀ C) (hr : BackbiteReach G q₀ A)
    (hb : edgeBeta (pathEdgeFinset A) (cycleEdgeFinset H) ≤ k - 3) :
    SameComponent G p q :=
  (step_descent_of_route_cost ih hk hD hC hH hq hp h₀ hr hb).symm hq.1

private theorem bridge_tail (ih : LocalBelow G k) (hk : 4 ≤ k) (hD : IsDirac G)
    (hn : 3 ≤ Fintype.card V) (hC : IsHamCycle G C) (hq : IsOpening G q C)
    (tail : List (List V)) (hA : IsHamPath G A)
    (hpaths : ∀ B ∈ tail, IsHamPath G B)
    (hjumps : (A :: tail).IsChain fun X Y =>
      edgeBeta (pathEdgeFinset X) (pathEdgeFinset Y) ≤ k - 4)
    (hend : edgeBeta (pathEdgeFinset ((A :: tail).getLast (by simp)))
      (cycleEdgeFinset C) ≤ k - 3)
    (hK : IsHamCycle G K) (hin : edgeBeta (cycleEdgeFinset K) (pathEdgeFinset A) ≤ 2) :
    SameComponent G K q := by
  induction tail generalizing A K with
  | nil =>
    simp only [List.getLast_singleton] at hend
    have htri := edgeBeta_triangle (cycleEdgeFinset K) (pathEdgeFinset A) (cycleEdgeFinset C)
    exact ih hK hC (by omega) hK.isOpening_self hq
  | cons B rest ind =>
    rw [List.isChain_cons_cons] at hjumps
    have hB := hpaths B (by simp)
    obtain ⟨J, hJ, _, hjin, hjout⟩ := b2_component hD hn hB
    have hx := edgeBeta_triangle (cycleEdgeFinset K) (pathEdgeFinset A) (pathEdgeFinset B)
    have hy := edgeBeta_triangle (cycleEdgeFinset K) (pathEdgeFinset B) (cycleEdgeFinset J)
    have hj := hjumps.1
    have hKJ := ih hK hJ (by omega) hK.isOpening_self hJ.isOpening_self
    exact hKJ.trans (ind hB (fun X hX => hpaths X (List.mem_cons_of_mem _ hX))
      hjumps.2 (by simpa using hend) hJ hjin)

theorem step_descent_of_bridge (ih : LocalBelow G k) (hk : 4 ≤ k) (hD : IsDirac G)
    (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hp : IsOpening G p H) (hq : IsOpening G q C)
    (tail : List (List V)) (hA : IsHamPath G A) (hpaths : ∀ B ∈ tail, IsHamPath G B)
    (hstart : edgeBeta (pathEdgeFinset A) (cycleEdgeFinset H) ≤ k - 3)
    (hjumps : (A :: tail).IsChain fun X Y =>
      edgeBeta (pathEdgeFinset X) (pathEdgeFinset Y) ≤ k - 4)
    (hend : edgeBeta (pathEdgeFinset ((A :: tail).getLast (by simp)))
      (cycleEdgeFinset C) ≤ k - 3) :
    SameComponent G p q := by
  have hn : 3 ≤ Fintype.card V := hH.1.length_eq ▸ hH.2.1
  obtain ⟨K, hK, _, hin, _⟩ := b2_component hD hn hA
  have htri := edgeBeta_triangle (cycleEdgeFinset K) (pathEdgeFinset A) (cycleEdgeFinset H)
  have hs := edgeBeta_symm ((cycleCard hK).trans (cycleCard hH).symm)
  exact (ih hH hK (by omega) hp hK.isOpening_self).trans
    (bridge_tail ih hk hD hn hC hq tail hA hpaths hjumps hend hK hin)

/-- A positive finite-census witness after realization on the ambient vertices. -/
inductive LocalCertificate (G : SimpleGraph V) (H C : List V) (k : ℕ) : Prop
  | routeClosure {p₀ A K : List V} (start : IsOpening G p₀ H)
      (reach : BackbiteReach G p₀ A) (cycle : IsHamCycle G K) (finish : IsOpening G A K)
      (cost : edgeBeta (cycleEdgeFinset K) (cycleEdgeFinset C) < k)
  | reverseClosure {q₀ A K : List V} (start : IsOpening G q₀ C)
      (reach : BackbiteReach G q₀ A) (cycle : IsHamCycle G K) (finish : IsOpening G A K)
      (cost : edgeBeta (cycleEdgeFinset K) (cycleEdgeFinset H) < k)
  | routeCost {p₀ A : List V} (start : IsOpening G p₀ H)
      (reach : BackbiteReach G p₀ A) (bound : 3 ≤ k)
      (cost : edgeBeta (pathEdgeFinset A) (cycleEdgeFinset C) ≤ k - 3)
  | reverseCost {q₀ A : List V} (start : IsOpening G q₀ C)
      (reach : BackbiteReach G q₀ A) (bound : 3 ≤ k)
      (cost : edgeBeta (pathEdgeFinset A) (cycleEdgeFinset H) ≤ k - 3)
  | bridge (A : List V) (tail : List (List V)) (hA : IsHamPath G A)
      (paths : ∀ B ∈ tail, IsHamPath G B) (bound : 4 ≤ k)
      (first : edgeBeta (pathEdgeFinset A) (cycleEdgeFinset H) ≤ k - 3)
      (jumps : (A :: tail).IsChain fun X Y =>
        edgeBeta (pathEdgeFinset X) (pathEdgeFinset Y) ≤ k - 4)
      (last : edgeBeta (pathEdgeFinset ((A :: tail).getLast (by simp)))
        (cycleEdgeFinset C) ≤ k - 3)

theorem LocalCertificate.connect (hc : LocalCertificate G H C k) (ih : LocalBelow G k)
    (hD : IsDirac G) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hp : IsOpening G p H) (hq : IsOpening G q C) : SameComponent G p q := by
  cases hc with
  | routeClosure h₀ hr hK hA hb =>
    exact step_descent_of_route_closure ih hH hC hK hp hq h₀ hr hA hb
  | reverseClosure h₀ hr hK hA hb =>
    exact step_descent_of_reverse_route_closure ih hH hC hK hp hq h₀ hr hA hb
  | routeCost h₀ hr hk hb =>
    exact step_descent_of_route_cost ih hk hD hH hC hp hq h₀ hr hb
  | reverseCost h₀ hr hk hb =>
    exact step_descent_of_reverse_route_cost ih hk hD hH hC hp hq h₀ hr hb
  | bridge _ tail hA paths hk hs hj he =>
    exact step_descent_of_bridge ih hk hD hH hC hp hq tail hA paths hs hj he

theorem localTheorem10_of_certificates
    (certify : ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)), IsDirac G →
      ∀ (H C : List (Fin n)), IsHamCycle G H → IsHamCycle G C →
      let k := edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)
      2 ≤ k → k ≤ 10 → LocalCertificate G H C k) : LocalTheorem10 := by
  intro n hn G hD
  have main : ∀ k : ℕ, k ≤ 10 → ∀ H C p q : List (Fin n),
      IsHamCycle G H → IsHamCycle G C → IsOpening G p H → IsOpening G q C →
      edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) = k → SameComponent G p q := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
     intro hb H C p q hH hC hp hq eq
     have hbelow : LocalBelow G k := by
       intro X Y x y hX hY hXY hx hy
       exact ih _ hXY (by omega) X Y x y hX hY hx hy rfl
     by_cases hz : k = 0
     · exact (beta_zero_connected hH hC (eq.trans hz) hp hq).2
     have hne : k ≠ 1 := fun he => beta_ne_one hH hC (eq.trans he)
     have hw := certify n hn G hD H C hH hC (by omega) (by omega)
     rw [eq] at hw
     exact hw.connect hbelow hD hH hC hp hq
  intro H C hH hC hb p q hp hq
  exact main _ hb H C p q hH hC hp hq rfl

end
end Kazazi

#print axioms Kazazi.beta_zero_connected
#print axioms Kazazi.beta_ne_one
#print axioms Kazazi.backbiteReach_mono
#print axioms Kazazi.step_descent_of_route_closure
#print axioms Kazazi.step_descent_of_route_cost
#print axioms Kazazi.step_descent_of_reverse_route_closure
#print axioms Kazazi.step_descent_of_reverse_route_cost
#print axioms Kazazi.step_descent_of_bridge
#print axioms Kazazi.LocalCertificate.connect
#print axioms Kazazi.localTheorem10_of_certificates

