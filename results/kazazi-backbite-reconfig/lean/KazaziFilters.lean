import KazaziLocalBase
import KazaziBlocks
import KazaziReconnect

namespace Kazazi

open Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable {H C p q p₀ A K : List V} {k : ℕ}

omit [Fintype V] in
/-- A rotation at a junction reverses whole blocks and their orientations.
This identity is independent of interior lengths. -/
theorem stage1_expand_rotation (left : List (List V)) (pivot : V) (post : List V)
    (hLen : 2 ≤ left.flatten.length)
    (hAdj : G.Adj (left.flatten[0]'(by omega)) pivot) :
    LeftBackbiteStep G (left.flatten ++ pivot :: post)
      ((left.reverse.map List.reverse).flatten ++ pivot :: post) := by
  have h0 : 0 < (left.flatten ++ pivot :: post).length := by
    simp only [List.length_append, List.length_cons]
    omega
  have hJ : left.flatten.length < (left.flatten ++ pivot :: post).length := by
    simp only [List.length_append, List.length_cons]
    omega
  refine ⟨left.flatten.length, h0, hJ, hLen, ?_, ?_⟩
  · rw [List.getElem_append_left (by omega), List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact hAdj
  · unfold backbiteAt
    rw [List.take_append_of_le_length (le_refl _), List.take_length,
      List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append,
      List.reverse_flatten, List.map_reverse]

omit [Fintype V] in
/-- A red-to-blue physical backbite removes exactly one non-target edge. -/
theorem stage1_physical_step {T : Finset (Sym2 V)}
    (hnd : p.Nodup) {j : ℕ} (hj : j < p.length) (h2 : 2 ≤ j)
    (hin : s(p[0]'(by omega),p[j]) ∈ T)
    (hout : s(p[j-1]'(by omega),p[j]) ∉ T) :
    edgeBeta (pathEdgeFinset (backbiteAt p j)) T + 1 = edgeBeta (pathEdgeFinset p) T := by
  let r := s(p[j-1]'(by omega),p[j])
  have hindex : j-1+1 = j := by omega
  have hr : r ∈ pathEdgeFinset p := by
    apply (mem_pathEdgeFinset_iff _ _).mpr
    exact ⟨j-1, by omega, by simp [r,hindex]⟩
  have hqnd : (backbiteAt p j).Nodup := (backbiteAt_perm p j).nodup_iff.mpr hnd
  have hlen : (backbiteAt p j).length = p.length := backbiteAt_length p j
  have hzero : (backbiteAt p j)[0]'(by omega) = p[j-1]'(by omega) := by
    rw [backbiteAt_getElem_lt _ (by omega) (by omega)]
    simp
  have hpiv : (backbiteAt p j)[j]'(by omega) = p[j] :=
    backbiteAt_getElem_ge p (le_refl _) hj
  have hnot : r ∉ pathEdgeFinset (backbiteAt p j) := by
    intro hm
    obtain ⟨i, hi, he⟩ := (mem_pathEdgeFinset_iff _ _).mp hm
    rw [show r = s((backbiteAt p j)[0]'(by omega), (backbiteAt p j)[j]'(by omega)) by
      rw [hzero, hpiv]] at he
    rcases Sym2.eq_iff.mp he with he | he
    · have h0 := (List.Nodup.getElem_inj_iff hqnd).mp he.1
      have h1 := (List.Nodup.getElem_inj_iff hqnd).mp he.2
      omega
    · have h0 := (List.Nodup.getElem_inj_iff hqnd).mp he.1
      omega
  have hsub₁ := pathEdgeFinset_backbiteAt_subset p (by omega) hj h2
  have hsub₂ := pathEdgeFinset_subset_backbiteAt p (by omega) hj h2
  have heq : pathEdgeFinset (backbiteAt p j) \ T = (pathEdgeFinset p \ T).erase r := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · intro ⟨he, ht⟩
      refine ⟨fun h => hnot (h ▸ he), ?_, ht⟩
      rcases Finset.mem_insert.mp (hsub₁ he) with rfl | hm
      · exact (ht hin).elim
      · exact hm
    · intro ⟨hne, he, ht⟩
      refine ⟨?_, ht⟩
      rcases Finset.mem_insert.mp (hsub₂ he) with h | hm
      · exact (hne h).elim
      · exact hm
  unfold edgeBeta
  rw [heq, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hr,hout⟩)]

omit [Fintype V] in
/-- Removing designated old edges and adding only target edges leaves exactly the
old non-target edges that were not removed. -/
private theorem switch_cost {E T R B : Finset (Sym2 V)}
    (hR : R ⊆ E \ T) (hB : B ⊆ T) :
    edgeBeta ((E \ R) ∪ B) T = edgeBeta E T - R.card := by
  have he : ((E \ R) ∪ B) \ T = (E \ T) \ R := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, ht⟩
      · exact ⟨⟨h.1, ht⟩, h.2⟩
      · exact (ht (hB h)).elim
    · rintro ⟨⟨he, ht⟩, hr⟩
      exact ⟨Or.inl ⟨he, hr⟩, ht⟩
  unfold edgeBeta
  rw [he, Finset.card_sdiff_of_subset hR]

/-- Stage 1, with the physical reachability and exact seam update supplied by
the ordinal witness. The three removed red edges include the opening edge. -/
theorem stage1_monotone_two_step (ih : LocalBelow G k) (hk : 3 ≤ k)
    (hD : IsDirac G) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hp : IsOpening G p H) (hq : IsOpening G q C)
    (h₀ : IsOpening G p₀ H) (hreach : BackbiteReach G p₀ A)
    (hβ : edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) = k)
    {R B : Finset (Sym2 V)} (hR : R ⊆ cycleEdgeFinset H \ cycleEdgeFinset C)
    (hB : B ⊆ cycleEdgeFinset C) (hcount : R.card = 3)
    (hupdate : pathEdgeFinset A = (cycleEdgeFinset H \ R) ∪ B) :
    SameComponent G p q := by
  apply step_descent_of_route_cost ih hk hD hH hC hp hq h₀ hreach
  rw [hupdate, switch_cost hR hB, hβ, hcount]

/-- Stage 1, one backbite followed by a blue closing edge. -/
theorem stage1_one_step_closure (ih : LocalBelow G k)
    (hH : IsHamCycle G H) (hC : IsHamCycle G C) (hK : IsHamCycle G K)
    (hp : IsOpening G p H) (hq : IsOpening G q C)
    (h₀ : IsOpening G p₀ H) (hreach : BackbiteReach G p₀ A) (hopen : IsOpening G A K)
    (hβ : edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) = k)
    {R B : Finset (Sym2 V)} (hR : R ⊆ cycleEdgeFinset H \ cycleEdgeFinset C)
    (hB : B ⊆ cycleEdgeFinset C) (hcount : R.card = 2)
    (hupdate : cycleEdgeFinset K = (cycleEdgeFinset H \ R) ∪ B) :
    SameComponent G p q := by
  apply step_descent_of_route_closure ih hH hC hK hp hq h₀ hreach hopen
  rw [hupdate, switch_cost hR hB, hβ, hcount]
  have hc := Finset.card_le_card hR
  change (cycleEdgeFinset H \ cycleEdgeFinset C).card = k at hβ
  omega

omit [Fintype V] in
/-- Exact two-sided costs of an alternating exchange before joining components.
The sets R and B are the red and blue parts of the circuit. -/
theorem stage_c_exchange_costs {E T R B : Finset (Sym2 V)}
    (hR : R ⊆ E \ T) (hB : B ⊆ T \ E) :
    edgeBeta ((E \ R) ∪ B) E = B.card ∧
    edgeBeta ((E \ R) ∪ B) T = edgeBeta E T - R.card := by
  refine ⟨?_, switch_cost hR (fun _ h => (Finset.mem_sdiff.mp (hB h)).1)⟩
  have he : ((E \ R) ∪ B) \ E = B := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact (hn h.1).elim
      · exact h
    · intro h
      exact ⟨Or.inr h, (Finset.mem_sdiff.mp (hB h)).2⟩
  exact congrArg Finset.card he

/-- Stage (c) when the exchange has a single component. A Hamiltonian cycle
with the exchanged edges gives two strictly smaller induction arguments. -/
theorem stage_c_of_one_component (ih : LocalBelow G k)
    (hH : IsHamCycle G H) (hC : IsHamCycle G C) (hK : IsHamCycle G K)
    (hp : IsOpening G p H) (hq : IsOpening G q C)
    (hβ : edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) = k)
    {R B : Finset (Sym2 V)} (hR : R ⊆ cycleEdgeFinset H \ cycleEdgeFinset C)
    (hB : B ⊆ cycleEdgeFinset C \ cycleEdgeFinset H)
    (hr : 2 ≤ R.card) (hb : B.card ≤ k - 4)
    (hcards : B.card = R.card)
    (hupdate : cycleEdgeFinset K = (cycleEdgeFinset H \ R) ∪ B) :
    SameComponent G p q := by
  have hc := stage_c_exchange_costs hR hB
  rw [← hupdate, hβ] at hc
  have hcard {L : List V} (hL : IsHamCycle G L) :
      (cycleEdgeFinset L).card = Fintype.card V := by
    rw [← hamCycleGraph_edgeFinset hL.1.1 hL.2.1]
    exact hL.toTwoFactor.card_edgeFinset
  have hs := edgeBeta_symm ((hcard hH).trans (hcard hK).symm)
  have hc₁ := hc.1
  have hc₂ := hc.2
  exact (ih hH hK (by omega) hp hK.isOpening_self).trans
    (ih hK hC (by omega) hK.isOpening_self hq)

omit [Fintype V] in
/-- Cost of replacing an exchanged factor's red edges by one additional blue
edge. Applies to the two-component splice once its path is constructed. -/
theorem stage_c_splice_costs {E T U R B L : Finset (Sym2 V)} {e : Sym2 V}
    (hR : R ⊆ E \ T) (hB : B ⊆ T \ E)
    (hU : U = (E \ R) ∪ B) (hL : L ⊆ U \ T)
    (he : e ∈ T) (hne : e ∉ E) (hfresh : e ∉ B) :
    edgeBeta (insert e (U \ L)) E = B.card + 1 ∧
    edgeBeta (insert e (U \ L)) T = edgeBeta E T - R.card - L.card := by
  have heq : (insert e (U \ L)) \ E = insert e B := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, hU, Finset.mem_union]
    constructor
    · rintro ⟨rfl | ⟨h | h, _⟩, hn⟩
      · exact Or.inl rfl
      · exact (hn h.1).elim
      · exact Or.inr h
    · rintro (rfl | hh)
      · exact ⟨Or.inl rfl, hne⟩
      · have ht := (Finset.mem_sdiff.mp (hB hh)).1
        exact ⟨Or.inr ⟨Or.inr hh, fun hl => (Finset.mem_sdiff.mp (hL hl)).2 ht⟩,
          (Finset.mem_sdiff.mp (hB hh)).2⟩
  have hT : (insert e (U \ L)) \ T = (U \ T) \ L := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | ⟨hu, hl⟩, ht⟩
      · exact (ht he).elim
      · exact ⟨⟨hu, ht⟩, hl⟩
    · rintro ⟨⟨hu, ht⟩, hl⟩
      exact ⟨Or.inr ⟨hu, hl⟩, ht⟩
  have hcost := (stage_c_exchange_costs hR hB).2
  rw [← hU] at hcost
  unfold edgeBeta at hcost ⊢
  rw [heq, hT, Finset.card_insert_of_notMem hfresh, Finset.card_sdiff_of_subset hL, hcost]
  exact ⟨rfl, rfl⟩

/-- Stage (c): using Dirac reconnection on the exchanged factor gives the local
decrease in both component cases. Reconnection uses only the already proved
2-factor lemma, without invoking global or local connectivity. -/
theorem stage_c_alternating_circuit (ih : LocalBelow G k) (hD : IsDirac G)
    (hH : IsHamCycle G H) (hC : IsHamCycle G C) (hp : IsOpening G p H) (hq : IsOpening G q C)
    (hβ : edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) = k)
    {R B : Finset (Sym2 V)} (hR : R ⊆ cycleEdgeFinset H \ cycleEdgeFinset C)
    (hB : B ⊆ cycleEdgeFinset C \ cycleEdgeFinset H)
    (hr : 2 ≤ R.card) (hk : 6 ≤ k) (hb : B.card ≤ k - 4)
    (F : SimpleGraph V) (hF : IsTwoFactor G F) (hcomp : numCycles F ≤ 2)
    (hupdate : F.edgeFinset = (cycleEdgeFinset H \ R) ∪ B) :
    SameComponent G p q := by
  have hc := stage_c_exchange_costs hR hB
  rw [← hupdate, hβ] at hc
  have hcard : (cycleEdgeFinset H).card = Fintype.card V := by
    rw [← hamCycleGraph_edgeFinset hH.1.1 hH.2.1]
    exact hH.toTwoFactor.card_edgeFinset
  have hs := edgeBeta_symm (hcard.trans hF.card_edgeFinset.symm)
  obtain ⟨J,hJ,hFJ,hJC⟩ := reconnect_to_hamCycle hD hC 1 F hF (by omega)
  have htri := edgeBeta_triangle (cycleEdgeFinset H) F.edgeFinset (cycleEdgeFinset J)
  have hc₁ := hc.1
  have hc₂ := hc.2
  exact (ih hH hJ (by omega) hp hJ.isOpening_self).trans (ih hJ hC (by omega) hJ.isOpening_self hq)

/-- Balanced incidence of the two colors implies that the exchanged support
is a 2-factor. A simple alternating circuit supplies exactly that balance. -/
theorem stage_c_twoFactor (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    {R B : Finset (Sym2 V)} (hR : R ⊆ cycleEdgeFinset H \ cycleEdgeFinset C)
    (hB : B ⊆ cycleEdgeFinset C \ cycleEdgeFinset H)
    (balance : ∀ v, incCount R v = incCount B v) :
    let E := (cycleEdgeFinset H \ R) ∪ B
    IsTwoFactor G (graphOfFinset E) ∧ (graphOfFinset E).edgeFinset = E := by
  let F := hamCycleGraph H
  let T := hamCycleGraph C
  have hF : F.edgeFinset = cycleEdgeFinset H := hamCycleGraph_edgeFinset hH.1.1 hH.2.1
  have hT : T.edgeFinset = cycleEdgeFinset C := hamCycleGraph_edgeFinset hC.1.1 hC.2.1
  have hBdiag : ∀ e ∈ B, ¬ e.IsDiag := by
    intro e he
    apply T.not_isDiag_of_mem_edgeSet
    rw [← SimpleGraph.mem_edgeFinset, hT]
    exact (Finset.mem_sdiff.mp (hB he)).1
  have hFdiag : ∀ e ∈ cycleEdgeFinset H, ¬ e.IsDiag := by
    intro e he
    apply F.not_isDiag_of_mem_edgeSet
    rwa [← SimpleGraph.mem_edgeFinset, hF]
  refine ⟨⟨?_, ?_⟩, graphOfFinset_edgeFinset _ ?_⟩
  · intro u v ha
    have hmem := ((graphOfFinset_adj _ _ _).mp ha).2
    rcases Finset.mem_union.mp hmem with hh | hc
    · apply hH.hamCycleGraph_le
      rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hF]
      exact (Finset.mem_sdiff.mp hh).1
    · apply hC.hamCycleGraph_le
      rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hT]
      exact (Finset.mem_sdiff.mp (hB hc)).1
  · intro v
    have hr : R ⊆ F.edgeFinset := fun _ h => hF.symm ▸ (Finset.mem_sdiff.mp (hR h)).1
    have hb : Disjoint B F.edgeFinset := by
      rw [hF]
      exact Finset.disjoint_left.mpr fun _ h hh => (Finset.mem_sdiff.mp (hB h)).2 hh
    have hd := degree_edge_update F R B hr hb hBdiag v
    rw [hF, hH.toTwoFactor.2 v, balance] at hd
    exact Nat.add_right_cancel hd
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hFdiag _ (Finset.mem_sdiff.mp he).1
    · exact hBdiag _ he

omit [Fintype V] in
/-- On a simple alternating circuit the two colors match the same alternating
lists of vertices. The blue matching uses the cyclic permutation of one list. -/
theorem alternatingColors_balance {r : ℕ} {a b : Fin r → V} (σ : Equiv.Perm (Fin r))
    (hb : Function.Injective b) (hsep : ∀ i j, a i ≠ b j)
    (v : V) :
    incCount (Finset.univ.image fun i => s(a i,b i)) v =
      incCount (Finset.univ.image fun i => s(a (σ i),b i)) v := by
  have hinj (τ : Equiv.Perm (Fin r)) :
      Function.Injective (fun i => s(a (τ i),b i)) := by
    intro i j h
    rcases Sym2.eq_iff.mp h with h | h
    · exact hb h.2
    · exact (hsep _ _ h.1).elim
  rw [incCount_image_fin a b (fun i => hsep i i) (hinj (Equiv.refl _)) v,
    incCount_image_fin (fun i => a (σ i)) b (fun i => hsep (σ i) i) (hinj σ) v]
  simp only [Finset.sum_add_distrib]
  exact congrArg (· + ∑ i, if b i = v then 1 else 0)
    (Equiv.sum_comp σ (fun i => if a i = v then 1 else 0)).symm

private theorem opening_cost {P : List V} (hH : IsHamCycle G H) (hp : IsOpening G P H)
    (hn : ∀ (h : 0 < P.length), s(P[P.length-1]'(by omega),P[0]'h) ∉ cycleEdgeFinset C) :
    edgeBeta (pathEdgeFinset P) (cycleEdgeFinset C) + 1 =
      edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) := by
  obtain ⟨h0, he⟩ := hp.2
  have hlen : 3 ≤ P.length := by
    rw [hp.1.length_eq, ← hH.1.length_eq]
    exact hH.2.1
  let e := s(P[P.length-1]'(by omega),P[0]'h0)
  have hf : e ∉ pathEdgeFinset P := by
    intro he
    obtain ⟨i,hi,he⟩ := (mem_pathEdgeFinset_iff _ _).mp he
    rcases Sym2.eq_iff.mp he with h | h
    · have hj := (List.Nodup.getElem_inj_iff hp.1.1).mp h.1
      omega
    · have hj := (List.Nodup.getElem_inj_iff hp.1.1).mp h.1
      have hk := (List.Nodup.getElem_inj_iff hp.1.1).mp h.2
      omega
  have hcost : cycleEdgeFinset H \ cycleEdgeFinset C =
      insert e (pathEdgeFinset P \ cycleEdgeFinset C) := by
    rw [← he]
    change insert e (pathEdgeFinset P) \ cycleEdgeFinset C = _
    have hnot := hn h0
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    aesop
  unfold edgeBeta
  rw [hcost, Finset.card_insert_of_notMem (fun hm => hf (Finset.mem_sdiff.mp hm).1)]

/-- A one-step blue closure is a certificate before the induction hypothesis
is used. Its inputs identify the opening, removed and inserted edges. -/
theorem stage1_certificate_of_blue_closure (hH : IsHamCycle G H) {P : List V}
    (hp : IsOpening G P H)
    (hr : ∀ (h : 0 < P.length), s(P[P.length-1]'(by omega),P[0]'h) ∉ cycleEdgeFinset C)
    {j : ℕ} (hj : j < P.length) (h2 : 2 ≤ j)
    (hAdj : G.Adj (P[0]'(by omega)) P[j])
    (hin : s(P[0]'(by omega),P[j]) ∈ cycleEdgeFinset C)
    (hout : s(P[j-1]'(by omega),P[j]) ∉ cycleEdgeFinset C)
    (hK : IsHamCycle G (backbiteAt P j))
    (hc : ∀ (h : 0 < (backbiteAt P j).length),
      s((backbiteAt P j)[(backbiteAt P j).length-1]'(by omega),(backbiteAt P j)[0]'h) ∈ cycleEdgeFinset C) :
    LocalCertificate G H C (edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) := by
  let K := backbiteAt P j
  have hstep : LeftBackbiteStep G P K := ⟨j, by omega, hj, h2, hAdj, rfl⟩
  have h₁ := opening_cost (C := C) hH hp hr
  have h₂ := stage1_physical_step hp.1.1 hj h2 hin hout
  have hclosed : edgeBeta (cycleEdgeFinset K) (cycleEdgeFinset C) =
      edgeBeta (pathEdgeFinset K) (cycleEdgeFinset C) := by
    obtain ⟨h0, he⟩ := hK.isOpening_self.2
    have hmem := hc h0
    unfold edgeBeta
    congr 1
    rw [← he]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    aesop
  dsimp only [K] at hclosed
  exact .routeClosure hp (.single (.of_left hstep)) hK hK.isOpening_self (by omega)

/-- The second pivot may activate either endpoint. Both possible orientations
have the same undirected edge cost. -/
theorem stage1_certificate_of_two_steps (hH : IsHamCycle G H) {P : List V}
    (hp : IsOpening G P H)
    (hr : ∀ (h : 0 < P.length), s(P[P.length-1]'(by omega),P[0]'h) ∉ cycleEdgeFinset C)
    {j : ℕ} (hj : j < P.length) (h2 : 2 ≤ j)
    (hAdj : G.Adj (P[0]'(by omega)) P[j])
    (hin : s(P[0]'(by omega),P[j]) ∈ cycleEdgeFinset C)
    (hout : s(P[j-1]'(by omega),P[j]) ∉ cycleEdgeFinset C)
    {Q : List V} (hq : SameHamPath (backbiteAt P j) Q)
    {t : ℕ} (ht : t < Q.length) (ht2 : 2 ≤ t)
    (hAdj' : G.Adj (Q[0]'(by omega)) Q[t])
    (hin' : s(Q[0]'(by omega),Q[t]) ∈ cycleEdgeFinset C)
    (hout' : s(Q[t-1]'(by omega),Q[t]) ∉ cycleEdgeFinset C) :
    LocalCertificate G H C (edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) := by
  have hstep : LeftBackbiteStep G P (backbiteAt P j) := ⟨j, by omega, hj, h2, hAdj, rfl⟩
  have hqham := (hstep.preserves_isHamPath hp.1).of_sameHamPath hq
  have h₁ := opening_cost (C := C) hH hp hr
  have h₂ := stage1_physical_step hp.1.1 hj h2 hin hout
  have h₃ := stage1_physical_step hqham.1 ht ht2 hin' hout'
  have he : pathEdgeFinset Q = pathEdgeFinset (backbiteAt P j) := by
    rcases hq with rfl | rfl
    · rfl
    · exact pathEdgeFinset_reverse _
  rw [he] at h₃
  have hstep' : BackbiteStep G (backbiteAt P j) (backbiteAt Q t) :=
    ⟨Q, _, hq, .refl _, ⟨t, by omega, ht, ht2, hAdj', rfl⟩⟩
  exact .routeCost hp ((Relation.ReflTransGen.single (.of_left hstep)).tail hstep') (by omega) (by omega)

/-- A physical slot is an endpoint with the two names of a singleton merged. -/
abbrev OrdinalSlot := Nat × Bool
abbrev OrdinalEdge := OrdinalSlot × OrdinalSlot

private def ordinalSlot (mask : Nat) (i : Nat) (right : Bool) : OrdinalSlot :=
  (i, right && !mask.testBit i)

private def ordinalEntry (mask : Nat) (token : Nat × Bool) : OrdinalSlot :=
  ordinalSlot mask token.1 token.2

private def ordinalExit (mask : Nat) (token : Nat × Bool) : OrdinalSlot :=
  ordinalSlot mask token.1 (!token.2)

private def ordinalEqEdge (e f : OrdinalEdge) : Bool :=
  e == f || e == (f.2,f.1)

private def ordinalRed (k mask : Nat) (e : OrdinalEdge) : Bool :=
  (List.range k).any fun i =>
    ordinalEqEdge e (ordinalSlot mask i true, ordinalSlot mask ((i+1)%k) false)

private def ordinalNew (k mask : Nat) (e : OrdinalEdge) : Bool :=
  e.1 != e.2 && !ordinalRed k mask e &&
    !(e.1.1 == e.2.1 && e.1.2 != e.2.2)

private def ordinalReverse (order : List (Nat × Bool)) : List (Nat × Bool) :=
  order.reverse.map fun t => (t.1,!t.2)

private def ordinalTurn (k mask : Nat) (order : List (Nat × Bool))
    (pivot : Nat) (blue : OrdinalEdge) : Bool :=
  match order.head?, order[pivot-1]?, order[pivot]? with
  | some a, some x, some y =>
    decide (0 < pivot) &&
    (decide (1 < pivot) || !mask.testBit a.1) &&
    ordinalRed k mask (ordinalExit mask x, ordinalEntry mask y) &&
    ordinalNew k mask blue &&
    ordinalEqEdge blue (ordinalEntry mask a, ordinalEntry mask y)
  | _, _, _ => false

private def ordinalClose (k mask : Nat) (order : List (Nat × Bool)) (blue : OrdinalEdge) : Bool :=
  match order.head?, order.getLast? with
  | some a, some b =>
    ordinalNew k mask blue && ordinalEqEdge blue (ordinalEntry mask a, ordinalExit mask b)
  | _, _ => false

/-- A witness records a red opening, the first pivot block and either a
closing edge or a second pivot block, with the active side for each pivot. -/
structure OrdinalPlan where
  opening : Nat
  reverseStart : Bool
  firstPivot : Nat
  secondPivot : Option (Bool × Nat)
  deriving Repr, DecidableEq

def checkOrdinalPlan (k mask : Nat) (e f : OrdinalEdge) (plan : OrdinalPlan) : Bool :=
  let initial := ((List.range k).map fun i => (i,false)).rotate plan.opening
  let start := if plan.reverseStart then ordinalReverse initial else initial
  let next := ordinalReverse (start.take plan.firstPivot) ++ start.drop plan.firstPivot
  ordinalTurn k mask start plan.firstPivot e &&
    match plan.secondPivot with
    | none => ordinalClose k mask next f
    | some (reverse, pivot) =>
      ordinalTurn k mask (if reverse then ordinalReverse next else next) pivot f

private def ordinalPlans (k : Nat) : List OrdinalPlan :=
  (List.range k).flatMap fun i =>
    [false,true].flatMap fun reverse =>
      (List.range k).flatMap fun j =>
        ⟨i,reverse,j,none⟩ ::
        ([false,true].flatMap fun reverse' =>
          (List.range k).map fun t => ⟨i,reverse,j,some (reverse',t)⟩)

/-- Boolean sufficient-pair filter on k blocks. The check uses only the
merged slots, red seams and the pivot and closure data. -/
def sufficientPair (k mask : Nat) (e f : OrdinalEdge) : Bool :=
  (ordinalPlans k).any fun plan =>
    checkOrdinalPlan k mask e f plan || checkOrdinalPlan k mask f e plan

theorem sufficientPair_plan {k mask : Nat} {e f : OrdinalEdge}
    (h : sufficientPair k mask e f = true) :
    ∃ plan, plan ∈ ordinalPlans k ∧
      (checkOrdinalPlan k mask e f plan = true ∨ checkOrdinalPlan k mask f e plan = true) := by
  simpa only [sufficientPair, List.any_eq_true, Bool.or_eq_true] using h

-- The first block is unitary; the positive case uses one pivot and a closing seam.
example : sufficientPair 4 1 ((0,false),(2,false)) ((1,true),(3,true)) = true := by
  decide

example : checkOrdinalPlan 4 1 ((0,false),(1,false)) ((1,true),(3,true))
    ⟨0,false,2,none⟩ = false := by
  decide

omit [Fintype V] in
private theorem flatMap_length_bound {α : Type*} (expand : α → List V)
    (hne : ∀ a, expand a ≠ []) (order : List α) :
    order.length ≤ (order.flatMap expand).length := by
  induction order with
  | nil => simp
  | cons a tail ih =>
    have hpos := List.length_pos_iff.mpr (hne a)
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

omit [Fintype V] in
/-- A successful symbolic turn produces an actual rotation for every
expansion of its blocks. The expansion supplies the endpoints, and the
singleton test prevents a pivot at the first path neighbor. -/
theorem ordinalTurn_expands_edges {n mask : Nat} {order : List (Nat × Bool)} {pivot : Nat}
    {blue : OrdinalEdge} (expand : Nat × Bool → List V) (vertex : OrdinalSlot → V)
    (hne : ∀ a, expand a ≠ [])
    (hbig : ∀ a, mask.testBit a.1 = false → 2 ≤ (expand a).length)
    (hHead : ∀ a, (expand a).head? = some (vertex (ordinalEntry mask a)))
    (hReverse : ∀ a : Nat × Bool, expand (a.1,!a.2) = (expand a).reverse)
    (hAdj : G.Adj (vertex blue.1) (vertex blue.2))
    (hturn : ordinalTurn n mask order pivot blue = true) :
    ∃ (j : Nat) (h0 : 0 < (order.flatMap expand).length) (hj : j < (order.flatMap expand).length)
      (_h2 : 2 ≤ j) (red : OrdinalEdge),
      ordinalRed n mask red = true ∧
      G.Adj ((order.flatMap expand)[0]'h0) ((order.flatMap expand)[j]'hj) ∧
      s((order.flatMap expand)[0]'h0, (order.flatMap expand)[j]'hj) =
        s(vertex blue.1, vertex blue.2) ∧
      s((order.flatMap expand)[j-1]'(by omega), (order.flatMap expand)[j]'hj) =
        s(vertex red.1, vertex red.2) ∧
      (ordinalReverse (order.take pivot) ++ order.drop pivot).flatMap expand =
        backbiteAt (order.flatMap expand) j := by
  cases ha : order.head? with
  | none => simp [ordinalTurn, ha] at hturn
  | some a =>
    cases hx : order[pivot-1]? with
    | none => simp [ordinalTurn, ha, hx] at hturn
    | some x =>
      cases hy : order[pivot]? with
      | none => simp [ordinalTurn, ha, hx, hy] at hturn
      | some y =>
        simp only [ordinalTurn, ha, hx, hy, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hturn
        have hp := hturn.1.1.1.1
        have hsmall := hturn.1.1.1.2
        have hlt : pivot < order.length := by
          by_contra! h
          simp [List.getElem?_eq_none h] at hy
        let left := order.take pivot
        let rest := order.drop (pivot+1)
        have hr : order.drop pivot = y :: rest := by
          rw [List.drop_eq_getElem_cons hlt]
          have hh := List.getElem?_eq_getElem hlt
          rw [hy] at hh
          exact congrArg (· :: rest) (Option.some.inj hh).symm
        have hl : left.head? = some a := by simp [left, List.head?_take, Nat.ne_of_gt hp, ha]
        have hla : (left.flatMap expand).head? = some (vertex (ordinalEntry mask a)) := by
          cases he : left with
          | nil => simp [he] at hl
          | cons z tail =>
            have hza : z = a := by simpa [he] using hl
            subst z
            simp [hHead]
        have hlen : 2 ≤ (left.flatMap expand).length := by
          have he : left.length = pivot := by simp [left, Nat.le_of_lt hlt]
          rcases hsmall with hb | hb
          · have := flatMap_length_bound expand hne left
            omega
          · cases hleft : left with
            | nil => simp [hleft] at hl
            | cons z zs =>
              have hza : z = a := by simpa [hleft] using hl
              subst z
              have hbf : mask.testBit a.1 = false := by simpa using hb
              have hb' := hbig a hbf
              simp only [List.flatMap_cons, List.length_append]
              omega
        have he' : G.Adj (vertex (ordinalEntry mask a)) (vertex (ordinalEntry mask y)) := by
          have h := hturn.2
          simp only [ordinalEqEdge, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with h | h
          · rw [h] at hAdj
            exact hAdj
          · rw [h] at hAdj
            exact G.adj_symm hAdj
        have hr' : ((y :: rest).flatMap expand).head? = some (vertex (ordinalEntry mask y)) := by
          simp [hHead]
        cases hR : (y :: rest).flatMap expand with
        | nil => simp [hR] at hr'
        | cons v tail =>
          have hV : v = vertex (ordinalEntry mask y) := by simpa [hR] using hr'
          have hFirst : (left.flatMap expand)[0]'(by omega) = vertex (ordinalEntry mask a) := by
            simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega :
              0 < (left.flatMap expand).length)] using hla
          have hsplit : order.flatMap expand = left.flatMap expand ++ v :: tail := by
            calc
              _ = (left ++ order.drop pivot).flatMap expand :=
                congrArg (List.flatMap expand) (List.take_append_drop pivot order).symm
              _ = _ := by rw [List.flatMap_append, hr, hR]
          have hrev : (ordinalReverse left).flatMap expand = (left.flatMap expand).reverse := by
            rw [ordinalReverse,List.flatMap_map,List.reverse_flatMap]
            simp only [hReverse]
            rfl
          have hxl : left.getLast? = some x := by
            have hll : left.length = pivot := by simp [left, Nat.le_of_lt hlt]
            rw [List.getLast?_eq_getElem?, hll]
            simp [left, show pivot - 1 < pivot by omega, hx]
          have hLast : (left.flatMap expand).getLast? =
              some (vertex (ordinalExit mask x)) := by
            rw [← List.head?_reverse, ← hrev]
            have hh : (ordinalReverse left).head? = some (x.1,!x.2) := by
              simp [ordinalReverse, List.head?_reverse, hxl]
            cases hl' : ordinalReverse left with
            | nil => simp [hl'] at hh
            | cons z zs =>
              have hz : z = (x.1,!x.2) := by simpa [hl'] using hh
              subst z
              simp [hHead, ordinalEntry, ordinalExit]
          have hBlue : s(vertex (ordinalEntry mask a), vertex (ordinalEntry mask y)) =
              s(vertex blue.1, vertex blue.2) := by
            have h := hturn.2
            simp only [ordinalEqEdge, Bool.or_eq_true, beq_iff_eq] at h
            rcases h with h | h
            · rw [h]
            · rw [h, Sym2.eq_swap]
          simp only [hsplit,List.flatMap_append, hr,hR]
          let L := left.flatMap expand
          have hL : 0 < L.length := by change 0 < (left.flatMap expand).length; omega
          have hJ : L.length < (L ++ v :: tail).length := by
            simp only [List.length_append,List.length_cons]
            omega
          have hLastElem : L[L.length-1]'(by omega) = vertex (ordinalExit mask x) := by
            change L.getLast? = _ at hLast
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
              Option.some.injEq] at hLast
            exact hLast
          refine ⟨L.length, lt_of_le_of_lt (Nat.zero_le _) hJ, hJ, hlen,
            (ordinalExit mask x, ordinalEntry mask y), hturn.1.1.2, ?_, ?_, ?_, ?_⟩
          · rw [List.getElem_append_left hL, List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self,List.getElem_cons_zero]
            exact hFirst.symm ▸ hV.symm ▸ he'
          · rw [List.getElem_append_left hL, List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self,List.getElem_cons_zero]
            rw [hFirst,hV,hBlue]
          · rw [List.getElem_append_left (by omega : L.length - 1 < L.length),
              List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self,List.getElem_cons_zero]
            rw [hLastElem,hV]
          · unfold backbiteAt
            rw [List.take_append_of_le_length (le_refl _), List.take_length,
              List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]
            change (ordinalReverse left).flatMap expand ++ _ = _
            rw [hrev]

omit [Fintype V] in
theorem ordinalTurn_expands {n mask : Nat} {order : List (Nat × Bool)} {pivot : Nat}
    {blue : OrdinalEdge} (expand : Nat × Bool → List V) (vertex : OrdinalSlot → V)
    (hne : ∀ a, expand a ≠ [])
    (hbig : ∀ a, mask.testBit a.1 = false → 2 ≤ (expand a).length)
    (hHead : ∀ a, (expand a).head? = some (vertex (ordinalEntry mask a)))
    (hReverse : ∀ a : Nat × Bool, expand (a.1,!a.2) = (expand a).reverse)
    (hAdj : G.Adj (vertex blue.1) (vertex blue.2))
    (hturn : ordinalTurn n mask order pivot blue = true) :
    LeftBackbiteStep G (order.flatMap expand)
      ((ordinalReverse (order.take pivot) ++ order.drop pivot).flatMap expand) := by
  obtain ⟨j, h0, hj, h2, _, _, hadj, _, _, heq⟩ :=
    ordinalTurn_expands_edges expand vertex hne hbig hHead hReverse hAdj hturn
  exact ⟨j,h0,hj,h2,hadj,heq⟩

omit [Fintype V] in
private theorem ordinal_reverse_expands (expand : Nat × Bool → List V)
    (hReverse : ∀ a : Nat × Bool, expand (a.1,!a.2) = (expand a).reverse)
    (order : List (Nat × Bool)) :
    (ordinalReverse order).flatMap expand = (order.flatMap expand).reverse := by
  rw [ordinalReverse,List.flatMap_map,List.reverse_flatMap]
  simp only [hReverse]
  rfl

omit [Fintype V] in
private theorem ordinal_closed_edge {n mask : Nat} {order : List (Nat × Bool)}
    {blue : OrdinalEdge} (expand : Nat × Bool → List V) (vertex : OrdinalSlot → V)
    (hHead : ∀ a, (expand a).head? = some (vertex (ordinalEntry mask a)))
    (hReverse : ∀ a : Nat × Bool, expand (a.1,!a.2) = (expand a).reverse)
    (hclose : ordinalClose n mask order blue = true) (h0 : 0 < (order.flatMap expand).length) :
    s((order.flatMap expand)[(order.flatMap expand).length-1]'(by omega),
      (order.flatMap expand)[0]'h0) = s(vertex blue.1,vertex blue.2) := by
  cases hh : order.head? with
  | none => simp [ordinalClose,hh] at hclose
  | some a =>
    cases hl : order.getLast? with
    | none => simp [ordinalClose,hh,hl] at hclose
    | some b =>
      have hx : (order.flatMap expand).head? = some (vertex (ordinalEntry mask a)) := by
        cases order with
        | nil => simp at hh
        | cons x rest =>
          simp only [List.head?_cons,Option.some.injEq] at hh
          subst x
          simp [List.head?_flatMap,hHead]
      have hy : (order.flatMap expand).getLast? = some (vertex (ordinalExit mask b)) := by
        have hb : ∀ x, (expand x).getLast? = some (vertex (ordinalExit mask x)) := by
          intro x
          rw [← List.head?_reverse, ← hReverse]
          exact hHead (x.1,!x.2)
        rw [List.getLast?_flatMap]
        have hy := hl
        rw [← List.head?_reverse] at hy
        cases he : order.reverse with
        | nil => simp [he] at hy
        | cons y rest =>
          simp only [he,List.head?_cons,Option.some.injEq] at hy
          subst y
          simp [hb]
      have hx' : (order.flatMap expand)[0]'h0 = vertex (ordinalEntry mask a) := by
        simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using hx
      have hy' : (order.flatMap expand)[(order.flatMap expand).length-1]'(by omega) =
          vertex (ordinalExit mask b) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
          Option.some.injEq] at hy
        exact hy
      rw [hx',hy',Sym2.eq_swap (a := vertex (ordinalExit mask b))]
      simp only [ordinalClose,hh,hl,Bool.and_eq_true,ordinalEqEdge,Bool.or_eq_true,
        beq_iff_eq] at hclose
      rcases hclose.2 with he | he
      · rw [he]
      · rw [he,Sym2.eq_swap]

/-- Execute an accepted ordinal plan once its slots and initial red opening
are interpreted physically. The path cost is computed from the two turns,
or from one turn followed by the accepted blue closure. -/
theorem localCertificate_of_ordinalPlan {n mask : Nat} {e f : OrdinalEdge}
    (plan : OrdinalPlan) (checked : checkOrdinalPlan n mask e f plan = true)
    (expand : Nat × Bool → List V) (vertex : OrdinalSlot → V)
    (hne : ∀ a, expand a ≠ [])
    (hbig : ∀ a, mask.testBit a.1 = false → 2 ≤ (expand a).length)
    (hHead : ∀ a, (expand a).head? = some (vertex (ordinalEntry mask a)))
    (hReverse : ∀ a : Nat × Bool, expand (a.1,!a.2) = (expand a).reverse)
    (hH : IsHamCycle G H)
    (he : G.Adj (vertex e.1) (vertex e.2) ∧ s(vertex e.1,vertex e.2) ∈ cycleEdgeFinset C)
    (hf : G.Adj (vertex f.1) (vertex f.2) ∧ s(vertex f.1,vertex f.2) ∈ cycleEdgeFinset C)
    (hred : ∀ a, ordinalRed n mask a = true → s(vertex a.1,vertex a.2) ∉ cycleEdgeFinset C)
    (opening :
      let initial := ((List.range n).map fun i => (i,false)).rotate plan.opening
      let P := (if plan.reverseStart then ordinalReverse initial else initial).flatMap expand
      IsOpening G P H ∧
        ∀ h0 : 0 < P.length, s(P[P.length-1]'(by omega),P[0]'h0) ∉ cycleEdgeFinset C) :
    LocalCertificate G H C (edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) := by
  let initial := ((List.range n).map fun i => (i,false)).rotate plan.opening
  let start := if plan.reverseStart then ordinalReverse initial else initial
  let next := ordinalReverse (start.take plan.firstPivot) ++ start.drop plan.firstPivot
  let P := start.flatMap expand
  let Q := next.flatMap expand
  change IsOpening G P H ∧ _ at opening
  obtain ⟨hp,hr⟩ := opening
  change (ordinalTurn n mask start plan.firstPivot e &&
    (match plan.secondPivot with
    | none => ordinalClose n mask next f
    | some (rev,pivot) =>
      ordinalTurn n mask (if rev then ordinalReverse next else next) pivot f)) = true at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨j,h0,hj,h2,red,hR,hAdj,hIn,hOut,hQ⟩ :=
    ordinalTurn_expands_edges expand vertex hne hbig hHead hReverse he.1 checked.1
  change Q = backbiteAt P j at hQ
  have hblue : s(P[0]'h0,P[j]'hj) ∈ cycleEdgeFinset C := hIn.symm ▸ he.2
  have hcost : s(P[j-1]'(Nat.lt_of_le_of_lt (Nat.sub_le j 1) hj),P[j]'hj) ∉ cycleEdgeFinset C :=
    hOut.symm ▸ hred red hR
  cases hplan : plan.secondPivot with
  | none =>
    have hClose : ordinalClose n mask next f = true := by simpa only [hplan] using checked.2
    have hQpath : IsHamPath G Q := by
      rw [hQ]
      exact (show LeftBackbiteStep G P (backbiteAt P j) from ⟨j,h0,hj,h2,hAdj,rfl⟩)
        |>.preserves_isHamPath hp.1
    have hlen : 3 ≤ Q.length := by
      rw [hQpath.length_eq, ← hH.1.length_eq]
      exact hH.2.1
    have hclose (h : 0 < Q.length) :
        s(Q[Q.length-1]'(by omega),Q[0]'h) = s(vertex f.1,vertex f.2) :=
      ordinal_closed_edge expand vertex hHead hReverse hClose h
    have hK : IsHamCycle G Q := by
      refine ⟨hQpath,hlen,by omega,?_⟩
      rcases Sym2.eq_iff.mp (hclose (by omega)) with h | h
      · simpa only [h.1,h.2] using hf.1
      · simpa only [h.1,h.2] using G.adj_symm hf.1
    apply stage1_certificate_of_blue_closure hH hp hr hj h2 hAdj hblue hcost
    · exact hQ ▸ hK
    · have hm (h : 0 < Q.length) :
          s(Q[Q.length-1]'(by omega),Q[0]'h) ∈ cycleEdgeFinset C :=
        (hclose h).symm ▸ hf.2
      exact Eq.mp (congrArg (fun (X : List V) => ∀ h : 0 < X.length,
        s(X[X.length-1]'(by omega),X[0]'h) ∈ cycleEdgeFinset C) hQ) hm
  | some choice =>
    obtain ⟨rev,pivot⟩ := choice
    let after := if rev then ordinalReverse next else next
    have hTurn : ordinalTurn n mask after pivot f = true := by simpa only [hplan] using checked.2
    have hSame : SameHamPath (backbiteAt P j) (after.flatMap expand) := by
      rw [← hQ]
      cases rev
      · exact .refl _
      · exact Or.inr (ordinal_reverse_expands expand hReverse next)
    obtain ⟨t,ht0,ht,ht2,red',hR',hAdj',hIn',hOut',_⟩ :=
      ordinalTurn_expands_edges expand vertex hne hbig hHead hReverse hf.1 hTurn
    have hblue' : s((after.flatMap expand)[0]'ht0,(after.flatMap expand)[t]'ht) ∈
        cycleEdgeFinset C := hIn'.symm ▸ hf.2
    have hcost' : s((after.flatMap expand)[t-1]'(by omega),(after.flatMap expand)[t]'ht) ∉
        cycleEdgeFinset C := hOut'.symm ▸ hred red' hR'
    exact stage1_certificate_of_two_steps hH hp hr hj h2 hAdj hblue hcost hSame ht ht2
      hAdj' hblue' hcost'

private def BlockDecomp.ordinalBlock (d : BlockDecomp G H C k) (z : V) (i : Nat) :
    List V := if h : i < k then d.blockAt ⟨i,h⟩ else [z,z]

def BlockDecomp.ordinalExpand (d : BlockDecomp G H C k) (z : V)
    (a : Nat × Bool) : List V :=
  if a.2 then (d.ordinalBlock z a.1).reverse else d.ordinalBlock z a.1

def BlockDecomp.ordinalVertex (d : BlockDecomp G H C k) (z : V)
    (a : OrdinalSlot) : V := (blockSlot (d.ordinalBlock z a.1) a.2).getD z

private theorem BlockDecomp.ordinalBlock_ne (d : BlockDecomp G H C k) (z : V) (i : Nat) :
    d.ordinalBlock z i ≠ [] := by
  by_cases hi : i < k
  · rw [BlockDecomp.ordinalBlock,dite_eq_left hi]
    exact (d.nonempty_common (List.get_mem _ _)).1
  · simp [BlockDecomp.ordinalBlock,hi]

private theorem BlockDecomp.ordinal_big (d : BlockDecomp G H C k) (z : V)
    {mask : Nat} (hMask : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    (a : Nat × Bool) (hm : mask.testBit a.1 = false) : 2 ≤ (d.ordinalExpand z a).length := by
  have hi : 2 ≤ (d.ordinalBlock z a.1).length := by
    by_cases h : a.1 < k
    · have he : (d.blockAt ⟨a.1,h⟩).length ≠ 1 := by
        have hh := hMask ⟨a.1,h⟩
        rw [show (⟨a.1,h⟩ : Fin k).val = a.1 from rfl,hm] at hh
        simpa using hh.symm
      have hp := List.length_pos_iff.mpr (d.ordinalBlock_ne z a.1)
      rw [BlockDecomp.ordinalBlock,dite_eq_left h] at hp ⊢
      omega
    · simp [BlockDecomp.ordinalBlock,h]
  obtain ⟨i,b⟩ := a
  cases b <;> simpa [BlockDecomp.ordinalExpand] using hi

private theorem BlockDecomp.ordinal_head (d : BlockDecomp G H C k) (z : V)
    {mask : Nat} (hMask : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    (a : Nat × Bool) :
    (d.ordinalExpand z a).head? = some (d.ordinalVertex z (ordinalEntry mask a)) := by
  have hb : (d.ordinalBlock z a.1).head? = some ((d.ordinalBlock z a.1).head?.getD z) := by
    cases h : (d.ordinalBlock z a.1).head? with
    | none => exact (d.ordinalBlock_ne z a.1 (List.head?_eq_none_iff.mp h)).elim
    | some x => rfl
  have hl : (d.ordinalBlock z a.1).getLast? = some ((d.ordinalBlock z a.1).getLast?.getD z) := by
    cases h : (d.ordinalBlock z a.1).getLast? with
    | none => exact (d.ordinalBlock_ne z a.1 (List.getLast?_eq_none_iff.mp h)).elim
    | some x => rfl
  obtain ⟨i,side⟩ := a
  cases side
  · exact hb
  · change (d.ordinalBlock z i).reverse.head? =
      some ((blockSlot (d.ordinalBlock z i) (!mask.testBit i)).getD z)
    rw [List.head?_reverse]
    cases hm : mask.testBit i
    · exact hl
    · by_cases hi : i < k
      · have hlen : (d.ordinalBlock z i).length = 1 := by
          rw [BlockDecomp.ordinalBlock,dite_eq_left hi]
          have he := hMask ⟨i,hi⟩
          simpa [hm] using he.symm
        have hsingleton : (d.ordinalBlock z i).getLast? = (d.ordinalBlock z i).head? := by
          cases he : d.ordinalBlock z i with
          | nil => simp [he] at hlen
          | cons x l =>
            have hz : l = [] := by simpa [he] using hlen
            simp [hz]
        rw [hsingleton]
        exact hb
      · simp [BlockDecomp.ordinalBlock,hi,blockSlot]

private theorem BlockDecomp.ordinal_reverse (d : BlockDecomp G H C k) (z : V)
    (a : Nat × Bool) : d.ordinalExpand z (a.1,!a.2) = (d.ordinalExpand z a).reverse := by
  obtain ⟨i,b⟩ := a
  cases b <;> simp [BlockDecomp.ordinalExpand]

private theorem BlockDecomp.ordinal_forward_expands (d : BlockDecomp G H C k) (z : V) :
    ((List.range k).map fun i => (i,false)).flatMap (d.ordinalExpand z) = d.blocks.flatten := by
  rw [List.flatMap, List.map_map]
  congr 1
  apply List.ext_getElem
  · simp [d.count]
  · intro i hi hj
    have hik : i < k := d.count ▸ hj
    simp [Function.comp_def,BlockDecomp.ordinalExpand,BlockDecomp.ordinalBlock,
      BlockDecomp.blockAt,hik]

omit [Fintype V] in
theorem ordinal_flatMap_rotate {α : Type*} (expand : α → List V) (order : List α)
    (i : Nat) :
    (order.rotate i).flatMap expand =
      (order.flatMap expand).rotate ((order.take (i % order.length)).flatMap expand).length := by
  rw [List.rotate_eq_drop_append_take_mod,List.flatMap_append]
  have h := congrArg (List.flatMap expand) (List.take_append_drop (i % order.length) order)
  rw [List.flatMap_append] at h
  rw [← h, List.rotate_append_length_eq]

/-- Every start listed by the ordinal checker expands to a physical opening
of the original cycle, in either orientation. -/
theorem BlockDecomp.ordinal_plan_opening (d : BlockDecomp G H C k) (hH : IsHamCycle G H)
    (z : V) (plan : OrdinalPlan) :
    let initial := ((List.range k).map fun i => (i,false)).rotate plan.opening
    IsOpening G ((if plan.reverseStart then ordinalReverse initial else initial).flatMap
      (d.ordinalExpand z)) H := by
  dsimp only
  let order := (List.range k).map fun i => (i,false)
  let initial := order.rotate plan.opening
  have he := ordinal_flatMap_rotate (d.ordinalExpand z) order plan.opening
  change initial.flatMap (d.ordinalExpand z) = _ at he
  change _ = (((List.range k).map fun i => (i,false)).flatMap _).rotate _ at he
  rw [d.ordinal_forward_expands z,d.flatten_eq] at he
  have ho : IsOpening G (initial.flatMap (d.ordinalExpand z)) H := by
    rw [he, List.rotate_rotate]
    exact hH.isOpening_rotate _
  change IsOpening G ((if plan.reverseStart then ordinalReverse initial else initial).flatMap _) H
  cases plan.reverseStart
  · exact ho
  · exact ho.of_sameHamPath (Or.inr (ordinal_reverse_expands _ (d.ordinal_reverse z) _))

/-- A sufficient pair yields a local certificate on the physical blocks
once the red seam interpretation is supplied, including the opening cut. -/
theorem localCertificate_of_sufficientPair_of_red_seams
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (z : V) {mask : Nat} (hMask : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    {e f : OrdinalEdge} (hPair : sufficientPair k mask e f = true)
    (he : s(d.ordinalVertex z e.1,d.ordinalVertex z e.2) ∈ cycleEdgeFinset C)
    (hf : s(d.ordinalVertex z f.1,d.ordinalVertex z f.2) ∈ cycleEdgeFinset C)
    (hred : ∀ a, ordinalRed k mask a = true →
      s(d.ordinalVertex z a.1,d.ordinalVertex z a.2) ∉ cycleEdgeFinset C)
    (hCut : ∀ plan : OrdinalPlan, plan ∈ ordinalPlans k →
      let initial := ((List.range k).map fun i => (i,false)).rotate plan.opening
      let P := (if plan.reverseStart then ordinalReverse initial else initial).flatMap (d.ordinalExpand z)
      ∀ h0 : 0 < P.length, s(P[P.length-1]'(by omega),P[0]'h0) ∉ cycleEdgeFinset C) :
    LocalCertificate G H C (edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) := by
  have hAdj {u v : V} (h : s(u,v) ∈ cycleEdgeFinset C) : G.Adj u v :=
    hC.hamCycleGraph_le ((hamCycleGraph_adj hC.1.1 hC.2.1 u v).mpr h)
  have hne (a : Nat × Bool) : d.ordinalExpand z a ≠ [] := by
    obtain ⟨i,b⟩ := a
    cases b <;> simpa [BlockDecomp.ordinalExpand] using d.ordinalBlock_ne z i
  obtain ⟨plan,hp,h⟩ := sufficientPair_plan hPair
  have closePlan {a b : OrdinalEdge} (hc : checkOrdinalPlan k mask a b plan = true)
      (ha : s(d.ordinalVertex z a.1,d.ordinalVertex z a.2) ∈ cycleEdgeFinset C)
      (hb : s(d.ordinalVertex z b.1,d.ordinalVertex z b.2) ∈ cycleEdgeFinset C) :
      LocalCertificate G H C (edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) :=
    localCertificate_of_ordinalPlan plan hc _ _ hne (d.ordinal_big z hMask)
      (d.ordinal_head z hMask) (d.ordinal_reverse z) hH ⟨hAdj ha,ha⟩ ⟨hAdj hb,hb⟩
      hred ⟨d.ordinal_plan_opening hH z plan,hCut plan hp⟩
  exact h.elim (fun hh => closePlan hh he hf) (fun hh => closePlan hh hf he)

omit [Fintype V] in
private theorem blockJunction_at {bs : List (List V)} {i : Nat} (hi : i+1 < bs.length)
    {u v : V} (hu : (bs[i]'(by omega)).getLast? = some u)
    (hv : bs[i+1].head? = some v) : s(u,v) ∈ blockJunctions bs := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons first rest ih =>
    cases rest with
    | nil => simp at hi
    | cons second rest =>
      cases i with
      | zero =>
        change first.getLast? = some u at hu
        change second.head? = some v at hv
        simp [blockJunctions,hu,hv]
      | succ j =>
        have hmem : s(u,v) ∈ blockJunctions (second :: rest) :=
          ih (by simp only [List.length_cons] at hi ⊢; omega) hu hv
        cases hx : first.getLast? <;> cases hy : second.head? <;>
          simp [blockJunctions,hx,hy,hmem]

private theorem BlockDecomp.ordinalBlock_at (d : BlockDecomp G H C k) (z : V)
    {i : Nat} (hi : i < d.blocks.length) : d.ordinalBlock z i = d.blocks[i] := by
  have hk : i < k := d.count ▸ hi
  simp [BlockDecomp.ordinalBlock,BlockDecomp.blockAt,hk]

private theorem BlockDecomp.ordinal_slot_tail (d : BlockDecomp G H C k) (z : V)
    {mask : Nat} (hMask : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    (i : Nat) : (d.ordinalBlock z i).getLast? = some (d.ordinalVertex z (ordinalSlot mask i true)) := by
  rw [← List.head?_reverse]
  exact d.ordinal_head z hMask (i,true)

omit [Fintype V] in
theorem flatMap_endpoints {α : Type*} {order : List α} {a b : α}
    {expand : α → List V} {u v : V} (ha : order.head? = some a)
    (hb : order.getLast? = some b) (hu : (expand a).head? = some u)
    (hv : (expand b).getLast? = some v) :
    (order.flatMap expand).head? = some u ∧ (order.flatMap expand).getLast? = some v := by
  constructor
  · cases order with
    | nil => simp at ha
    | cons x rest =>
      have he : x = a := Option.some.inj ha
      subst x
      simp [List.head?_flatMap,hu]
  · rw [List.getLast?_flatMap]
    rw [← List.head?_reverse] at hb
    cases hh : order.reverse with
    | nil => simp [hh] at hb
    | cons x rest =>
      have he : x = b := by simpa [hh] using hb
      subst x
      simp [hv]

private theorem BlockDecomp.forward_red_seam (d : BlockDecomp G H C k) (hH : IsHamCycle G H)
    (z : V) {mask : Nat} (hMask : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    {i : Nat} (hi : i < k) :
    s(d.ordinalVertex z (ordinalSlot mask i true),
      d.ordinalVertex z (ordinalSlot mask ((i+1)%k) false)) ∉ cycleEdgeFinset C := by
  by_cases hn : i+1 < k
  · rw [Nat.mod_eq_of_lt hn]
    have hi' : i+1 < d.blocks.length := d.count.symm ▸ hn
    have htail := d.ordinal_slot_tail z hMask i
    have hhead := d.ordinal_head z hMask (i+1,false)
    change (d.ordinalBlock z (i+1)).head? = _ at hhead
    rw [d.ordinalBlock_at z (by omega : i < d.blocks.length)] at htail
    rw [d.ordinalBlock_at z hi'] at hhead
    obtain ⟨_,hseams⟩ := d.red_seams hH
    apply (Finset.mem_sdiff.mp (_ : _ ∈ cycleEdgeFinset H \ cycleEdgeFinset C)).2
    rw [hseams]
    exact Finset.mem_insert_of_mem (blockJunction_at hi' htail hhead)
  · have he : i+1 = k := by omega
    rw [he,Nat.mod_self]
    have hcount := d.count
    have h0 : 0 < d.blocks.length := by omega
    have hi' : i < d.blocks.length := by omega
    have h₁ : d.blocks.head? = some (d.ordinalBlock z 0) := by
      rw [d.ordinalBlock_at z h0,List.head?_eq_getElem?,List.getElem?_eq_getElem h0]
    have h₂ : d.blocks.getLast? = some (d.ordinalBlock z i) := by
      rw [d.ordinalBlock_at z hi',List.getLast?_eq_getElem?,show d.blocks.length-1 = i by omega,
        List.getElem?_eq_getElem hi']
    have hf := flatMap_endpoints (expand := id) h₁ h₂ (d.ordinal_head z hMask (0,false))
      (d.ordinal_slot_tail z hMask i)
    change (d.blocks.flatMap id).head? = _ ∧ (d.blocks.flatMap id).getLast? = _ at hf
    unfold List.flatMap at hf
    rw [List.map_id,d.flatten_eq] at hf
    obtain ⟨hp,hbad⟩ := d.closing_red
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hp,Option.some.injEq] at hf
    have hlast := hf.2
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hlast
    rw [hlast,hf.1] at hbad
    exact hbad

private theorem BlockDecomp.ordinal_red_sound (d : BlockDecomp G H C k) (hH : IsHamCycle G H)
    (z : V) {mask : Nat} (hMask : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    {a : OrdinalEdge} (h : ordinalRed k mask a = true) :
    s(d.ordinalVertex z a.1,d.ordinalVertex z a.2) ∉ cycleEdgeFinset C := by
  obtain ⟨i,hi,hs⟩ := List.any_eq_true.mp h
  simp only [ordinalEqEdge,Bool.or_eq_true,beq_iff_eq] at hs
  have hh := d.forward_red_seam hH z hMask (List.mem_range.mp hi)
  rcases hs with hs | hs
  · simpa [hs] using hh
  · simpa only [hs,Sym2.eq_swap] using hh

private theorem ordinalPlans_opening_lt {k : Nat} {plan : OrdinalPlan}
    (h : plan ∈ ordinalPlans k) : plan.opening < k := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  obtain ⟨rev,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_range.mp hi
  · obtain ⟨rev',_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mp hi

omit [Fintype V] in
private theorem closing_edge_eq_of_endpoints {p : List V} {a b : V}
    (h0 : 0 < p.length) (hhead : p.head? = some a) (hlast : p.getLast? = some b) :
    s(p[p.length-1]'(by omega),p[0]'h0) = s(b,a) := by
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem h0,Option.some.injEq] at hhead
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hlast
  rw [hhead,hlast]

private theorem BlockDecomp.ordinal_cut_red (d : BlockDecomp G H C k) (hH : IsHamCycle G H)
    (z : V) {mask : Nat} (hMask : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    (plan : OrdinalPlan) (hp : plan.opening < k) :
    let initial := ((List.range k).map fun i => (i,false)).rotate plan.opening
    let P := (if plan.reverseStart then ordinalReverse initial else initial).flatMap (d.ordinalExpand z)
    ∀ h0 : 0 < P.length, s(P[P.length-1]'(by omega),P[0]'h0) ∉ cycleEdgeFinset C := by
  dsimp only
  let j := plan.opening
  have hj : j < k := hp
  have hk : 0 < k := by omega
  let i := (k-1+j)%k
  have hi : i < k := Nat.mod_lt _ hk
  have hnext : (i+1)%k = j := by
    by_cases hz : j = 0
    · have hlast : k - 1 < k := by omega
      simp [i,hz,Nat.mod_eq_of_lt hlast,show k-1+1=k by omega]
    · have hei : i = j-1 := by
        unfold i
        rw [show k-1+j = j-1+k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hei,show j-1+1=j by omega,Nat.mod_eq_of_lt hj]
  let initial := ((List.range k).map fun i => (i,false)).rotate j
  let P := initial.flatMap (d.ordinalExpand z)
  have hplen : initial.length = k := by simp [initial]
  have h₁ : initial.head? = some (j,false) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    simp [initial,List.getElem_rotate,Nat.mod_eq_of_lt hj]
  have h₂ : initial.getLast? = some (i,false) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    simp [initial,List.getElem_rotate,i]
  have hEnds := flatMap_endpoints h₁ h₂ (d.ordinal_head z hMask (j,false))
    (d.ordinal_slot_tail z hMask i)
  have hr := d.forward_red_seam hH z hMask hi
  rw [hnext] at hr
  rcases Bool.eq_false_or_eq_true plan.reverseStart with hrev | hrev
  · simp only [hrev,ite_true]
    change ∀ h0 : 0 < ((ordinalReverse initial).flatMap (d.ordinalExpand z)).length, _
    simp only [ordinal_reverse_expands _ (d.ordinal_reverse z)]
    intro h0
    have hfirst : P.reverse.head? = _ := List.head?_reverse.trans hEnds.2
    have hlast : P.reverse.getLast? = _ := List.getLast?_reverse.trans hEnds.1
    rw [closing_edge_eq_of_endpoints h0 hfirst hlast, Sym2.eq_swap]
    exact hr
  · simp only [hrev,Bool.false_eq_true,ite_false]
    intro h0
    rw [closing_edge_eq_of_endpoints h0 hEnds.1 hEnds.2]
    exact hr

/-- Accepted pairs of target seams give the Stage 1 certificate on the
actual cycles, with no condition on nonunitary block lengths other than
the singleton mask. -/
theorem localCertificate_of_sufficientPair
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (z : V) {mask : Nat} (hMask : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    {e f : OrdinalEdge} (hPair : sufficientPair k mask e f = true)
    (he : s(d.ordinalVertex z e.1,d.ordinalVertex z e.2) ∈ cycleEdgeFinset C \ cycleEdgeFinset H)
    (hf : s(d.ordinalVertex z f.1,d.ordinalVertex z f.2) ∈ cycleEdgeFinset C \ cycleEdgeFinset H) :
    LocalCertificate G H C k := by
  rw [← d.beta_eq hH]
  exact localCertificate_of_sufficientPair_of_red_seams d hH hC z hMask hPair
    (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp hf).1
    (fun _ => d.ordinal_red_sound hH z hMask)
    (fun plan hp => d.ordinal_cut_red hH z hMask plan (ordinalPlans_opening_lt hp))

/-- Execute a supplied plan directly on the physical blocks. A closure plan
produces the intermediate Hamiltonian cycle and the route to its opening. -/
theorem localCertificate_of_checkedOrdinalPlan
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (z : V) {mask : Nat} (hMask : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    {e f : OrdinalEdge} (plan : OrdinalPlan) (hp : plan.opening < k)
    (hc : checkOrdinalPlan k mask e f plan = true)
    (he : s(d.ordinalVertex z e.1,d.ordinalVertex z e.2) ∈ cycleEdgeFinset C)
    (hf : s(d.ordinalVertex z f.1,d.ordinalVertex z f.2) ∈ cycleEdgeFinset C) :
    LocalCertificate G H C k := by
  have ha {u v : V} (h : s(u,v) ∈ cycleEdgeFinset C) : G.Adj u v :=
    hC.hamCycleGraph_le ((hamCycleGraph_adj hC.1.1 hC.2.1 u v).mpr h)
  have hn (a : Nat × Bool) : d.ordinalExpand z a ≠ [] := by
    obtain ⟨i,b⟩ := a
    cases b <;> simpa [BlockDecomp.ordinalExpand] using d.ordinalBlock_ne z i
  rw [← d.beta_eq hH]
  exact localCertificate_of_ordinalPlan plan hc _ _ hn (d.ordinal_big z hMask)
    (d.ordinal_head z hMask) (d.ordinal_reverse z) hH ⟨ha he,he⟩ ⟨ha hf,hf⟩
    (fun _ => d.ordinal_red_sound hH z hMask)
    ⟨d.ordinal_plan_opening hH z plan,d.ordinal_cut_red hH z hMask plan hp⟩

theorem BlockDecomp.signed_head (d : BlockDecomp G H C k) (z : V) {mask : Nat}
    (hm : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    (i : Nat) (b : Bool) : (d.ordinalExpand z (i,b)).head? =
      some (d.ordinalVertex z (i,b && !mask.testBit i)) := d.ordinal_head z hm (i,b)

theorem BlockDecomp.signed_last (d : BlockDecomp G H C k) (z : V) {mask : Nat}
    (hm : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    (i : Nat) (b : Bool) : (d.ordinalExpand z (i,b)).getLast? =
      some (d.ordinalVertex z (i,!b && !mask.testBit i)) := by
  rw [← List.head?_reverse,← d.ordinal_reverse z (i,b)]
  exact d.ordinal_head z hm (i,!b)

theorem BlockDecomp.signed_at (d : BlockDecomp G H C k) (z : V) (i : Fin k) (b : Bool) :
    d.ordinalExpand z (i.val,b) = if b then (d.blockAt i).reverse else d.blockAt i := by
  simp [BlockDecomp.ordinalExpand,BlockDecomp.ordinalBlock,i.isLt]

theorem BlockDecomp.source_seam_not_target (d : BlockDecomp G H C k) (hH : IsHamCycle G H)
    (z : V) {mask : Nat} (hm : ∀ i : Fin k, mask.testBit i = decide ((d.blockAt i).length = 1))
    {i : Nat} (hi : i < k) :
    s(d.ordinalVertex z (i,!mask.testBit i), d.ordinalVertex z ((i+1)%k,false)) ∉
      cycleEdgeFinset C := d.forward_red_seam hH z hm hi

end
end Kazazi

#print axioms Kazazi.BlockDecomp.source_seam_not_target

#print axioms Kazazi.BlockDecomp.signed_head
#print axioms Kazazi.BlockDecomp.signed_last
#print axioms Kazazi.BlockDecomp.signed_at

#print axioms Kazazi.localCertificate_of_sufficientPair
#print axioms Kazazi.localCertificate_of_checkedOrdinalPlan
#print axioms Kazazi.BlockDecomp.ordinalVertex

#print axioms Kazazi.BlockDecomp.ordinal_plan_opening

#print axioms Kazazi.localCertificate_of_sufficientPair_of_red_seams

#print axioms Kazazi.localCertificate_of_ordinalPlan

#print axioms Kazazi.stage1_monotone_two_step
#print axioms Kazazi.stage1_expand_rotation
#print axioms Kazazi.stage1_physical_step
#print axioms Kazazi.stage1_one_step_closure
#print axioms Kazazi.stage_c_exchange_costs
#print axioms Kazazi.stage_c_of_one_component
#print axioms Kazazi.stage_c_splice_costs
#print axioms Kazazi.stage_c_alternating_circuit
#print axioms Kazazi.stage_c_twoFactor
#print axioms Kazazi.alternatingColors_balance
#print axioms Kazazi.stage1_certificate_of_blue_closure
#print axioms Kazazi.stage1_certificate_of_two_steps
#print axioms Kazazi.OrdinalSlot
#print axioms Kazazi.OrdinalEdge
#print axioms Kazazi.OrdinalPlan
#print axioms Kazazi.checkOrdinalPlan
#print axioms Kazazi.sufficientPair
#print axioms Kazazi.sufficientPair_plan
#print axioms Kazazi.ordinalTurn_expands
#print axioms Kazazi.ordinalTurn_expands_edges

