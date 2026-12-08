import KazaziGapFamilies

namespace Kazazi

def pathPairs {V : Type*} (p : List V) : List (Sym2 V) :=
  (p.zip p.tail).map fun (x,y) => s(x,y)

def cyclePairs {V : Type*} (p : List V) : List (Sym2 V) :=
  (p.zip (p.rotate 1)).map fun (x,y) => s(x,y)

theorem pathPairs_edges {V : Type*} [DecidableEq V] (p : List V) :
    (pathPairs p).toFinset = pathEdgeFinset p := by
  induction p with
  | nil => simp [pathPairs,pathEdgeFinset]
  | cons a tail ih =>
    cases tail with
    | nil => simp [pathPairs,pathEdgeFinset]
    | cons b tail =>
      have he : pathPairs (a :: b :: tail) = s(a,b) :: pathPairs (b :: tail) := rfl
      rw [he,List.toFinset_cons,ih]
      ext e
      simp only [pathEdgeFinset,Finset.mem_insert]

theorem cyclePairs_edges {V : Type*} [DecidableEq V] (p : List V) :
    (cyclePairs p).toFinset = cycleEdgeFinset p := by
  classical
  ext e
  simp only [List.mem_toFinset,cyclePairs,cycleEdgeFinset]

def listedSupport {V : Type*} (edges : List (Sym2 V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ s(x,y) ∈ edges
  symm := by
    constructor
    intro x y h
    exact ⟨Ne.symm h.1,Sym2.eq_swap ▸ h.2⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

instance instDecidableListedSupport {V : Type*} [DecidableEq V] (edges : List (Sym2 V)) :
    DecidableRel (listedSupport edges).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ s(x,y) ∈ edges))

def pairCost {V : Type*} [DecidableEq V] (A B : List (Sym2 V)) : Nat :=
  (A.toFinset \ B.toFinset).card

theorem pairCost_eq {V : Type*} [DecidableEq V] (A B : List (Sym2 V)) :
    pairCost A B = edgeBeta A.toFinset B.toFinset := by
  unfold pairCost edgeBeta
  congr 1
  ext e
  simp only [Finset.mem_sdiff,List.mem_toFinset]

private def sevenSource : List (Fin 21) := List.finRange 21
private def sevenTarget : List (Fin 21) :=
  [0,1,2,20,19,18,5,4,3,8,7,6,11,10,9,14,13,12,17,16,15]
private def sevenLeft : List (Fin 21) :=
  [4,5,6,7,8,3,2,1,0,20,19,18,17,16,15,14,9,10,11,12,13]
private def sevenRight : List (Fin 21) :=
  [4,5,18,19,20,0,1,2,3,8,7,6,11,10,9,14,15,16,17,12,13]
private abbrev sevenSupport := listedSupport (cyclePairs sevenSource ++ cyclePairs sevenTarget)

private theorem sevenPath {p : List (Fin 21)} (hn : p.Nodup) (hc : ∀ v : Fin 21, v ∈ p)
    (ha : p.IsChain sevenSupport.Adj) : IsHamPath sevenSupport p := ⟨hn,hc,ha⟩

private theorem sevenH : IsHamCycle sevenSupport sevenSource := by
  exact ⟨sevenPath (by decide) (by decide) (by decide), by decide, by decide, by decide⟩

private theorem sevenC : IsHamCycle sevenSupport sevenTarget := by
  exact ⟨sevenPath (by decide) (by decide) (by decide), by decide, by decide, by decide⟩

/-- The residual pure-support bridge with word `[1,-7,-2,-3,-4,-5,-6]`
and mask zero in SEVEN_COVERAGE.json, at one separator per block. -/
theorem seven_residual_bridge_base :
    IsHamCycle sevenSupport sevenSource ∧ IsHamCycle sevenSupport sevenTarget ∧
    edgeBeta (cycleEdgeFinset sevenSource) (cycleEdgeFinset sevenTarget) = 7 ∧
    LocalCertificate sevenSupport sevenSource sevenTarget 7 := by
  refine ⟨sevenH,sevenC,?_,?_⟩
  · rw [← cyclePairs_edges,← cyclePairs_edges,← pairCost_eq]
    decide
  · have hL : IsHamPath sevenSupport sevenLeft := sevenPath (by decide) (by decide) (by decide)
    have hR : IsHamPath sevenSupport sevenRight := sevenPath (by decide) (by decide) (by decide)
    refine .bridge sevenLeft [sevenRight] hL ?_ (by decide) ?_ ?_ ?_
    · intro p h
      exact (List.mem_singleton.mp h).symm ▸ hR
    · rw [← pathPairs_edges,← cyclePairs_edges,← pairCost_eq]
      decide
    · apply List.isChain_cons_cons.mpr
      refine ⟨?_,by simp⟩
      rw [← pathPairs_edges,← pathPairs_edges,← pairCost_eq]
      decide
    · change edgeBeta (pathEdgeFinset sevenRight) (cycleEdgeFinset sevenTarget) ≤ 7 - 3
      rw [← pathPairs_edges,← cyclePairs_edges,← pairCost_eq]
      decide

private def starTarget : List (Fin 21) :=
  [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5]
private def starLeft : List (Fin 21) :=
  [7,8,9,10,11,6,5,4,3,12,13,14,2,1,0,20,19,18,17,16,15]
private def starRight : List (Fin 21) :=
  [7,8,3,4,5,6,11,10,9,18,19,20,0,1,2,14,13,12,17,16,15]
private abbrev starSupport :=
  listedSupport (cyclePairs sevenSource ++ cyclePairs starTarget ++ [s(3,12)])

private theorem starPath {p : List (Fin 21)} (hn : p.Nodup) (hc : ∀ v : Fin 21, v ∈ p)
    (ha : p.IsChain starSupport.Adj) : IsHamPath starSupport p := ⟨hn,hc,ha⟩

/-- Finite payload of domain 0, proof 3 in SEVEN_COVERAGE.json, in zero-based
indexing. Historical pattern `[[2,8]]` uses the left center at anchor 8
and the neighbor at anchor 2. Their physical base labels are 12 and 3. -/
theorem seven_twoStar_anchor_key_base :
    IsHamCycle starSupport sevenSource ∧ IsHamCycle starSupport starTarget ∧
    edgeBeta (cycleEdgeFinset sevenSource) (cycleEdgeFinset starTarget) = 7 ∧
    LocalCertificate starSupport sevenSource starTarget 7 := by
  have hH : IsHamCycle starSupport sevenSource :=
    ⟨starPath (by decide) (by decide) (by decide), by decide, by decide, by decide⟩
  have hC : IsHamCycle starSupport starTarget :=
    ⟨starPath (by decide) (by decide) (by decide), by decide, by decide, by decide⟩
  refine ⟨hH,hC,?_,?_⟩
  · rw [← cyclePairs_edges,← cyclePairs_edges,← pairCost_eq]
    decide
  · have hL : IsHamPath starSupport starLeft := starPath (by decide) (by decide) (by decide)
    have hR : IsHamPath starSupport starRight := starPath (by decide) (by decide) (by decide)
    refine .bridge starLeft [starRight] hL ?_ (by decide) ?_ ?_ ?_
    · intro p h
      exact (List.mem_singleton.mp h).symm ▸ hR
    · rw [← pathPairs_edges,← cyclePairs_edges,← pairCost_eq]
      decide
    · apply List.isChain_cons_cons.mpr
      refine ⟨?_,by simp⟩
      rw [← pathPairs_edges,← pathPairs_edges,← pairCost_eq]
      decide
    · change edgeBeta (pathEdgeFinset starRight) (cycleEdgeFinset starTarget) ≤ 7 - 3
      rw [← pathPairs_edges,← cyclePairs_edges,← pairCost_eq]
      decide

/-- This fixed anchor key already yields a certificate in any ambient
graph containing the two base cycles and its auxiliary edge. -/
theorem seven_twoStar_anchor_key_in_ambient {G : SimpleGraph (Fin 21)}
    (hH : IsHamCycle G sevenSource) (hC : IsHamCycle G starTarget)
    (hAux : G.Adj 12 3) : LocalCertificate G sevenSource starTarget 7 := by
  have hadj {x y : Fin 21} (h : starSupport.Adj x y) : G.Adj x y := by
    have hmem : s(x,y) ∈ cyclePairs sevenSource ++ cyclePairs starTarget ++ [s(3,12)] := h.2
    simp only [List.mem_append,List.mem_singleton] at hmem
    rcases hmem with (h | h) | h
    · apply hH.hamCycleGraph_le
      exact (hamCycleGraph_adj hH.1.1 hH.2.1 _ _).mpr
        (cyclePairs_edges sevenSource ▸ List.mem_toFinset.mpr h)
    · apply hC.hamCycleGraph_le
      exact (hamCycleGraph_adj hC.1.1 hC.2.1 _ _).mpr
        (cyclePairs_edges starTarget ▸ List.mem_toFinset.mpr h)
    · rcases Sym2.eq_iff.mp h with h | h
      · rw [h.1,h.2]
        exact G.adj_symm hAux
      · rw [h.1,h.2]
        exact hAux
  obtain ⟨hs,ht,_,hc⟩ := seven_twoStar_anchor_key_base
  have he : (⇑(Equiv.refl (Fin 21))) = id := rfl
  simpa only [he,List.map_id] using
    hc.map_of_adj (Equiv.refl _) (fun {_ _} h => hadj h) hs ht

private def sevenRedSeams : List (Sym2 (Fin 14)) :=
  [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0)]

private def sevenMarkedModel (extra : List (Sym2 (Fin 14))) : MarkedGaps (Fin 14) 7 where
  markedEdges := listedSupport (sevenRedSeams ++ extra)
  left i := Fin.ofNat _ (2*i.val)
  right i := Fin.ofNat _ (2*i.val+1)
  distinct := by decide

abbrev sevenPureMarked : MarkedGaps (Fin 14) 7 :=
  sevenMarkedModel [s(1,13),s(12,3),s(2,5),s(4,7),s(6,9),s(8,11),s(10,0)]

def sevenSourceMarks : List (DecoratedMark (Fin 14) 7) :=
  [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),
    (4,some (2,false)),(5,none),(6,some (3,false)),(7,none),
    (8,some (4,false)),(9,none),(10,some (5,false)),(11,none),
    (12,some (6,false)),(13,none)]

def sevenPureTargetMarks : List (DecoratedMark (Fin 14) 7) :=
  [(0,some (0,false)),(1,none),(13,some (6,true)),(12,none),
    (3,some (1,true)),(2,none),(5,some (2,true)),(4,none),
    (7,some (3,true)),(6,none),(9,some (4,true)),(8,none),
    (11,some (5,true)),(10,none)]

private instance (extra : List (Sym2 (Fin 14))) : DecidableRel (sevenMarkedModel extra).markedEdges.Adj :=
  inferInstanceAs (DecidableRel (listedSupport (sevenRedSeams ++ extra)).Adj)

private instance (extra : List (Sym2 (Fin 14))) : DecidableRel (sevenMarkedModel extra).tourStep := by
  intro x y
  obtain ⟨a,b⟩ := x
  cases b with
  | none =>
    change Decidable ((listedSupport (sevenRedSeams ++ extra)).Adj a y.1)
    infer_instance
  | some t =>
    obtain ⟨i,rev⟩ := t
    cases rev
    · change Decidable (a = (sevenMarkedModel extra).left i ∧ y.1 = (sevenMarkedModel extra).right i)
      infer_instance
    · change Decidable (a = (sevenMarkedModel extra).right i ∧ y.1 = (sevenMarkedModel extra).left i)
      infer_instance

private theorem sevenPureSourceHam (q : Fin 7 → Nat) :
    IsHamCycle (sevenPureMarked.support q) (expandGapOrder q (gapTourTokens sevenSourceMarks)) := by
  apply sevenPureMarked.hamCycle_of_tour (by decide) (0,some (0,false)) sevenSourceMarks.tail
  · decide
  · decide
  · decide

private theorem sevenPureTargetHam (q : Fin 7 → Nat) :
    IsHamCycle (sevenPureMarked.support q) (expandGapOrder q (gapTourTokens sevenPureTargetMarks)) := by
  apply sevenPureMarked.hamCycle_of_tour (by decide) (0,some (0,false)) sevenPureTargetMarks.tail
  · decide
  · decide
  · decide

private abbrev sevenBaseVector : Fin 7 → Nat := fun _ => 1
private abbrev SevenBaseVertex := GapVertex (Fin 14) sevenBaseVector

private def sevenBaseLabel : SevenBaseVertex → Fin 21
  | .inl v => Fin.ofNat _ (3*(v.val/2) + 2*(v.val%2))
  | .inr ⟨i,_⟩ => Fin.ofNat _ (3*i.val+1)

private noncomputable def sevenBaseEquiv : SevenBaseVertex ≃ Fin 21 :=
  Equiv.ofBijective sevenBaseLabel ⟨by unfold Function.Injective; decide,
    by unfold Function.Surjective; decide⟩

private theorem sevenBase_relabel (L : List SevenBaseVertex) (K : List (Fin 21))
    (h : L.map sevenBaseLabel = K) : K.map sevenBaseEquiv.symm = L := by
  change L.map sevenBaseEquiv = K at h
  rw [← h,List.map_map]
  have he : (⇑sevenBaseEquiv.symm ∘ ⇑sevenBaseEquiv) = id := funext sevenBaseEquiv.symm_apply_apply
  rw [he,List.map_id]

theorem adj_of_mapped_cyclePair {U V : Type*} [DecidableEq U] [Fintype V]
    (e : U ≃ V) {T : SimpleGraph V} {L : List U}
    (hL : IsHamCycle T (L.map e)) {x y : U} (h : s(x,y) ∈ cyclePairs L) :
    T.Adj (e x) (e y) := by
  let _ : DecidableEq V := Classical.decEq _
  have hlen : 2 ≤ L.length := by
    have h := hL.2.1
    rw [List.length_map] at h
    omega
  apply hL.hamCycleGraph_le
  apply (hamCycleGraph_adj hL.1.1 hL.2.1 _ _).mpr
  rw [cycle_edges_map_labels _ hlen]
  exact Finset.mem_image.mpr ⟨s(x,y),cyclePairs_edges L ▸ List.mem_toFinset.mpr h,rfl⟩

private theorem fromCycle {T : SimpleGraph SevenBaseVertex} {L : List (Fin 21)}
    (hL : IsHamCycle T (L.map sevenBaseEquiv.symm))
    {x y : Fin 21} (h : s(x,y) ∈ cyclePairs L) :
    T.Adj (sevenBaseEquiv.symm x) (sevenBaseEquiv.symm y) :=
  adj_of_mapped_cyclePair sevenBaseEquiv.symm hL h

private theorem sevenPureBase :
    LocalCertificate (sevenPureMarked.support sevenBaseVector)
      (expandGapOrder sevenBaseVector (gapTourTokens sevenSourceMarks))
      (expandGapOrder sevenBaseVector (gapTourTokens sevenPureTargetMarks)) 7 := by
  obtain ⟨hH,hC,_,hc⟩ := seven_residual_bridge_base
  have hmH : sevenSource.map sevenBaseEquiv.symm =
      expandGapOrder sevenBaseVector (gapTourTokens sevenSourceMarks) := sevenBase_relabel _ _ (by decide)
  have hmC : sevenTarget.map sevenBaseEquiv.symm =
      expandGapOrder sevenBaseVector (gapTourTokens sevenPureTargetMarks) := sevenBase_relabel _ _ (by decide)
  have hs : IsHamCycle (sevenPureMarked.support sevenBaseVector) (sevenSource.map sevenBaseEquiv.symm) := by
    rw [hmH]
    exact sevenPureSourceHam _
  have ht : IsHamCycle (sevenPureMarked.support sevenBaseVector) (sevenTarget.map sevenBaseEquiv.symm) := by
    rw [hmC]
    exact sevenPureTargetHam _
  have hadj {x y : Fin 21} (he : sevenSupport.Adj x y) :
      (sevenPureMarked.support sevenBaseVector).Adj (sevenBaseEquiv.symm x) (sevenBaseEquiv.symm y) :=
    (List.mem_append.mp he.2).elim (fromCycle hs) (fromCycle ht)
  simpa only [hmH,hmC] using
    hc.map_of_adj sevenBaseEquiv.symm (fun {_ _} h => hadj h) hH hC

/-- The residual pure-support bridge persists for all seven independently
chosen free lengths. The physical block sizes are `q i + 2`. -/
theorem seven_residual_bridge_all_lengths (q : Fin 7 → Nat) :
    LocalCertificate (sevenPureMarked.support q)
      (expandGapOrder q (gapTourTokens sevenSourceMarks))
      (expandGapOrder q (gapTourTokens sevenPureTargetMarks)) 7 :=
  sevenPureMarked.transport _ _ 7 sevenPureSourceHam sevenPureTargetHam sevenPureBase q

/-- Gap 0 is empty and gap 1 has two free vertices. Every other gap
retains its single separator. -/
theorem seven_residual_bridge_mixed :
    let q : Fin 7 → Nat := fun i => if i = 0 then 0 else if i = 1 then 2 else 1
    LocalCertificate (sevenPureMarked.support q)
      (expandGapOrder q (gapTourTokens sevenSourceMarks))
      (expandGapOrder q (gapTourTokens sevenPureTargetMarks)) 7 :=
  seven_residual_bridge_all_lengths _

/-- Realize the pure bridge on any physical labeling of the seven blocks
that contains the marked support. -/
theorem seven_residual_bridge_on_labels {V : Type*} [Fintype V]
    (q : Fin 7 → Nat) (e : GapVertex (Fin 14) q ≃ V) {G : SimpleGraph V}
    (h : ∀ ⦃x y⦄, (sevenPureMarked.support q).Adj x y → G.Adj (e x) (e y)) :
    LocalCertificate G
      ((expandGapOrder q (gapTourTokens sevenSourceMarks)).map e)
      ((expandGapOrder q (gapTourTokens sevenPureTargetMarks)).map e) 7 :=
  (seven_residual_bridge_all_lengths q).map_of_adj e h
    (sevenPureSourceHam q) (sevenPureTargetHam q)

/-- Marked support of domain 0, proof 3, including the auxiliary edge of
the key with left center 8 and anchor mark 2. -/
abbrev sevenAnchorKeyMarked : MarkedGaps (Fin 14) 7 :=
  sevenMarkedModel [s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(2,8)]

def sevenAnchorKeyTargetMarks : List (DecoratedMark (Fin 14) 7) :=
  [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),
    (11,some (5,true)),(10,none),(13,some (6,true)),(12,none),
    (6,some (3,false)),(7,none),(4,some (2,false)),(5,none),
    (2,some (1,false)),(3,none)]

private theorem sevenAnchorSourceHam (q : Fin 7 → Nat) :
    IsHamCycle (sevenAnchorKeyMarked.support q) (expandGapOrder q (gapTourTokens sevenSourceMarks)) := by
  apply sevenAnchorKeyMarked.hamCycle_of_tour (by decide) (0,some (0,false)) sevenSourceMarks.tail
  · decide
  · decide
  · decide

private theorem sevenAnchorTargetHam (q : Fin 7 → Nat) :
    IsHamCycle (sevenAnchorKeyMarked.support q)
      (expandGapOrder q (gapTourTokens sevenAnchorKeyTargetMarks)) := by
  apply sevenAnchorKeyMarked.hamCycle_of_tour (by decide) (0,some (0,false)) sevenAnchorKeyTargetMarks.tail
  · decide
  · decide
  · decide

private theorem sevenAnchorBase :
    LocalCertificate (sevenAnchorKeyMarked.support sevenBaseVector)
      (expandGapOrder sevenBaseVector (gapTourTokens sevenSourceMarks))
      (expandGapOrder sevenBaseVector (gapTourTokens sevenAnchorKeyTargetMarks)) 7 := by
  obtain ⟨hH,hC,_,hc⟩ := seven_twoStar_anchor_key_base
  have hmH : sevenSource.map sevenBaseEquiv.symm =
      expandGapOrder sevenBaseVector (gapTourTokens sevenSourceMarks) := sevenBase_relabel _ _ (by decide)
  have hmC : starTarget.map sevenBaseEquiv.symm =
      expandGapOrder sevenBaseVector (gapTourTokens sevenAnchorKeyTargetMarks) := sevenBase_relabel _ _ (by decide)
  have hs : IsHamCycle (sevenAnchorKeyMarked.support sevenBaseVector)
      (sevenSource.map sevenBaseEquiv.symm) := by
    rw [hmH]
    exact sevenAnchorSourceHam _
  have ht : IsHamCycle (sevenAnchorKeyMarked.support sevenBaseVector)
      (starTarget.map sevenBaseEquiv.symm) := by
    rw [hmC]
    exact sevenAnchorTargetHam _
  have hadj {x y : Fin 21} (he : starSupport.Adj x y) :
      (sevenAnchorKeyMarked.support sevenBaseVector).Adj (sevenBaseEquiv.symm x) (sevenBaseEquiv.symm y) := by
    have hAux : (sevenAnchorKeyMarked.support sevenBaseVector).Adj
        (sevenBaseEquiv.symm 3) (sevenBaseEquiv.symm 12) := by
      have hx : sevenBaseEquiv.symm (3 : Fin 21) = Sum.inl (2 : Fin 14) :=
        sevenBaseEquiv.symm_apply_eq.mpr rfl
      have hy : sevenBaseEquiv.symm (12 : Fin 21) = Sum.inl (8 : Fin 14) :=
        sevenBaseEquiv.symm_apply_eq.mpr rfl
      rw [hx,hy]
      exact Or.inl (show sevenAnchorKeyMarked.markedEdges.Adj 2 8 by decide)
    have hm : s(x,y) ∈ cyclePairs sevenSource ++ cyclePairs starTarget ++ [s(3,12)] := he.2
    simp only [List.mem_append,List.mem_singleton] at hm
    rcases hm with (hm | hm) | hm
    · exact fromCycle hs hm
    · exact fromCycle ht hm
    · rcases Sym2.eq_iff.mp hm with hm | hm
      · simpa only [hm.1,hm.2] using hAux
      · simpa only [hm.1,hm.2] using (sevenAnchorKeyMarked.support sevenBaseVector).adj_symm hAux
  simpa only [hmH,hmC] using
    hc.map_of_adj sevenBaseEquiv.symm (fun {_ _} h => hadj h) hH hC

/-- Transport of the fixed anchor key in domain 0, for all seven
independent free lengths. This statement concerns this model key. -/
theorem seven_twoStar_anchor_key_all_lengths (q : Fin 7 → Nat) :
    LocalCertificate (sevenAnchorKeyMarked.support q)
      (expandGapOrder q (gapTourTokens sevenSourceMarks))
      (expandGapOrder q (gapTourTokens sevenAnchorKeyTargetMarks)) 7 :=
  sevenAnchorKeyMarked.transport _ _ 7 sevenAnchorSourceHam sevenAnchorTargetHam sevenAnchorBase q

/-- The fixed model transports along its marked support embedding into an
ambient graph. The equivalence identifies the actual labels of its marks. -/
theorem seven_twoStar_anchor_key_transport_ambient {V : Type*} [Fintype V]
    (q : Fin 7 → Nat) (e : GapVertex (Fin 14) q ≃ V) {G : SimpleGraph V}
    (h : ∀ ⦃x y⦄, (sevenAnchorKeyMarked.support q).Adj x y → G.Adj (e x) (e y)) :
    LocalCertificate G
      ((expandGapOrder q (gapTourTokens sevenSourceMarks)).map e)
      ((expandGapOrder q (gapTourTokens sevenAnchorKeyTargetMarks)).map e) 7 :=
  (seven_twoStar_anchor_key_all_lengths q).map_of_adj e h
    (sevenAnchorSourceHam q) (sevenAnchorTargetHam q)

def TokenOccurrence {A : Type*} {g : Nat} (whole part : List (GapToken A g)) : Prop :=
  ∃ j : Fin (whole.length + 1), (whole.drop j.val).take part.length = part

theorem TokenOccurrence.infix {A : Type*} {g : Nat} {whole part : List (GapToken A g)}
    (h : TokenOccurrence whole part) : part <:+: whole := by
  obtain ⟨j,hj⟩ := h
  exact List.infix_iff_prefix_suffix.mpr
    ⟨whole.drop j.val,hj ▸ List.take_prefix _ _,List.drop_suffix _ _⟩

theorem expanded_closed_chain {A V : Type*} {g : Nat} [Fintype V]
    (q : Fin g → Nat) (e : GapVertex A q → V) {G : SimpleGraph V}
    (a : A) (tail : List (GapToken A g))
    (h : IsHamCycle G ((expandGapOrder q (.inl a :: tail)).map e)) :
    (expandGapOrder q ((.inl a :: tail) ++ [.inl a])).IsChain
      (fun x y => G.Adj (e x) (e y)) := by
  let L := (expandGapOrder q (.inl a :: tail)).map e
  change IsHamCycle G L at h
  obtain ⟨hp,_,h0,hclose⟩ := h
  have hh : L.head? = some (e (.inl a)) := rfl
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem h0] at hh
  have he := Option.some.inj hh
  have hl : L.getLast? = some L[L.length-1] := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
  rw [← List.isChain_map,expandGapOrder,List.flatMap_append,List.map_append]
  change (L ++ [e (.inl a)]).IsChain G.Adj
  refine List.isChain_append.mpr ⟨hp.2.2,by simp,?_⟩
  intro x hx y hy
  rw [hl] at hx
  have hx' : L[L.length-1] = x := by simpa using hx
  have hy' : e (.inl a) = y := by simpa using hy
  rw [← hx',← hy',← he]
  exact hclose

private def closedSourceTokens : List (GapToken (Fin 14) 7) :=
  gapTourTokens sevenSourceMarks ++ [.inl 0]

private def closedAnchorTargetTokens : List (GapToken (Fin 14) 7) :=
  gapTourTokens sevenAnchorKeyTargetMarks ++ [.inl 0]

/-- For the fixed key, the physical cycles and the one auxiliary edge
suffice to realize the entire marked support, including its empty gaps. -/
theorem seven_twoStar_anchor_key_in_ambient_all_lengths {V : Type*} [Fintype V]
    (q : Fin 7 → Nat) (e : GapVertex (Fin 14) q ≃ V) {G : SimpleGraph V}
    (hH : IsHamCycle G ((expandGapOrder q (gapTourTokens sevenSourceMarks)).map e))
    (hC : IsHamCycle G ((expandGapOrder q (gapTourTokens sevenAnchorKeyTargetMarks)).map e))
    (hAux : G.Adj (e (.inl 2)) (e (.inl 8))) :
    LocalCertificate G
      ((expandGapOrder q (gapTourTokens sevenSourceMarks)).map e)
      ((expandGapOrder q (gapTourTokens sevenAnchorKeyTargetMarks)).map e) 7 := by
  let R := fun x y => G.Adj (e x) (e y)
  have hSrc : (expandGapOrder q closedSourceTokens).IsChain R :=
    expanded_closed_chain q e 0 (gapTourTokens sevenSourceMarks).tail hH
  have hTgt : (expandGapOrder q closedAnchorTargetTokens).IsChain R :=
    expanded_closed_chain q e 0 (gapTourTokens sevenAnchorKeyTargetMarks).tail hC
  have hSeam {whole : List (GapToken (Fin 14) 7)} {a b : Fin 14}
      (hc : (expandGapOrder q whole).IsChain R)
      (ho : TokenOccurrence whole [.inl a,.inl b]) : R (.inl a) (.inl b) :=
    (hc.infix (ho.infix.flatMap _)).rel
  have hMarks : ∀ a b : Fin 14, sevenAnchorKeyMarked.markedEdges.Adj a b →
      s(a,b) = s((2 : Fin 14),(8 : Fin 14)) ∨
      TokenOccurrence closedSourceTokens [.inl a,.inl b] ∨
      TokenOccurrence closedSourceTokens [.inl b,.inl a] ∨
      TokenOccurrence closedAnchorTargetTokens [.inl a,.inl b] ∨
      TokenOccurrence closedAnchorTargetTokens [.inl b,.inl a] := by
    unfold TokenOccurrence
    decide
  have hInterval (i : Fin 7) :
      (expandGapOrder q
        [.inl (sevenAnchorKeyMarked.left i),.inr (i,false),.inl (sevenAnchorKeyMarked.right i)]).IsChain R := by
    have hex : ∀ i : Fin 7, TokenOccurrence closedSourceTokens
        [.inl (sevenAnchorKeyMarked.left i),.inr (i,false),.inl (sevenAnchorKeyMarked.right i)] := by
      unfold TokenOccurrence
      decide
    exact hSrc.infix ((hex i).infix.flatMap _)
  apply seven_twoStar_anchor_key_transport_ambient q e
  intro x y h
  change R x y
  rcases h with hm | ⟨i,j,hp | hp⟩
  · cases x with
    | inl a =>
      cases y with
      | inl b =>
        rcases hMarks a b hm with he | ho | ho | ho | ho
        · rcases Sym2.eq_iff.mp he with he | he
          · simpa only [he.1,he.2] using hAux
          · simpa only [he.1,he.2] using G.adj_symm hAux
        · exact hSeam hSrc ho
        · exact G.adj_symm (hSeam hSrc ho)
        · exact hSeam hTgt ho
        · exact G.adj_symm (hSeam hTgt ho)
      | inr b => exact hm.elim
    | inr a =>
      cases y <;> exact hm.elim
  · exact sevenAnchorKeyMarked.interval_of_chain q i (hInterval i) hp.1 hp.2
  · exact G.adj_symm (sevenAnchorKeyMarked.interval_of_chain q i (hInterval i) hp.1 hp.2)

end Kazazi

#print axioms Kazazi.seven_residual_bridge_base
#print axioms Kazazi.seven_residual_bridge_mixed
#print axioms Kazazi.seven_twoStar_anchor_key_base
#print axioms Kazazi.seven_twoStar_anchor_key_in_ambient
#print axioms Kazazi.sevenPureMarked
#print axioms Kazazi.sevenSourceMarks
#print axioms Kazazi.sevenPureTargetMarks
#print axioms Kazazi.seven_residual_bridge_all_lengths
#print axioms Kazazi.seven_residual_bridge_on_labels
#print axioms Kazazi.sevenAnchorKeyMarked
#print axioms Kazazi.sevenAnchorKeyTargetMarks
#print axioms Kazazi.seven_twoStar_anchor_key_all_lengths
#print axioms Kazazi.seven_twoStar_anchor_key_transport_ambient
#print axioms Kazazi.seven_twoStar_anchor_key_in_ambient_all_lengths
#print axioms Kazazi.pathPairs
#print axioms Kazazi.cyclePairs
#print axioms Kazazi.pathPairs_edges
#print axioms Kazazi.cyclePairs_edges
#print axioms Kazazi.listedSupport
#print axioms Kazazi.instDecidableListedSupport
#print axioms Kazazi.pairCost
#print axioms Kazazi.pairCost_eq
#print axioms Kazazi.adj_of_mapped_cyclePair
#print axioms Kazazi.TokenOccurrence
#print axioms Kazazi.TokenOccurrence.infix
#print axioms Kazazi.expanded_closed_chain

