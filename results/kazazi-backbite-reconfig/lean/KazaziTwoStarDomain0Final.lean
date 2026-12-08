import KazaziTwoStarDomain0
import KazaziTwoStarDomain0Layout

namespace Kazazi

/-- The entire first archived Two-Star domain. The counting theorem
chooses a key, and its very own archive model is transported to `G`. -/
theorem localCertificate_of_twoStarDomainZero
    {V : Type*} [Fintype V] {G : SimpleGraph V} {H C : List V} {k : Nat}
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hDirac : IsDirac G) (hFit : DomainZeroCompatible d) : LocalCertificate G H C k :=
  domainZero_certificate_of_verified_models d hH hC hDirac hFit domainZero_checked
    (fun _ hm => domainZero_model_source_order hm)
    (fun _ hm q e => domainZero_transport_model hm q e)

private abbrev proofThree : DomainZeroModel := domainZeroModels[3]

/-- The original anchor-to-anchor witness is still handled by the
general model transport at all seven lengths. -/
theorem domainZero_proofThree_regression {V : Type*} [Fintype V]
    (q : Fin 7 → Nat) (e : GapVertex (Fin 14) q ≃ V) {G : SimpleGraph V}
    (hH : IsHamCycle G ((expandGapOrder q (gapTourTokens sevenSourceMarks)).map e))
    (hC : IsHamCycle G ((expandGapOrder q (gapTourTokens sevenAnchorKeyTargetMarks)).map e))
    (hAux : G.Adj (e (.inl 2)) (e (.inl 8))) :
    LocalCertificate G ((expandGapOrder q (gapTourTokens sevenSourceMarks)).map e)
      ((expandGapOrder q (gapTourTokens sevenAnchorKeyTargetMarks)).map e) 7 := by
  have hm : proofThree ∈ domainZeroModels := List.getElem_mem _
  apply domainZero_transport_model hm q e hH hC
  intro a z he
  change (a,z) ∈ [((2 : Fin 14),(8 : Fin 14))] at he
  obtain ⟨ha,hz⟩ := Prod.mk.inj (List.mem_singleton.mp he)
  subst a z
  exact hAux

private abbrev consecutiveZeroModel : DomainZeroModel := domainZeroModels[19]

/-- A forward growth key on block zero splits that gap into two
independent pieces, here of sizes zero and three. A separate gap has
size two and the remaining gaps retain their base separators. -/
theorem domainZero_growth_mixed_regression :
    let m := consecutiveZeroModel
    let q : m.Gap → Nat := fun i =>
      if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 2 else 1
    ∃ h : m.HasDistinctEnds,
      LocalCertificate ((m.marked h).support q) (expandGapOrder q m.sourceTokens)
        (expandGapOrder q m.targetTokens) 7 := by
  have hm : consecutiveZeroModel ∈ domainZeroModels := List.getElem_mem _
  obtain ⟨hd,h⟩ := domainZero_transport_on_marked hm
  exact ⟨hd,h _⟩

/-- The row with occupancy zero permits the historical anchor key with
all seven original free gaps empty. -/
theorem domainZero_empty_occupancy_regression :
    domainZeroCert.rows[0].mask = 0 ∧
    ([(false,.anchor 2)] : List TwoStarArm) ∈ domainZeroCert.rows[0].candidates ∧
    ∃ h : proofThree.HasDistinctEnds,
      LocalCertificate ((proofThree.marked h).support (fun _ => 0))
        (expandGapOrder (fun _ => 0) proofThree.sourceTokens)
        (expandGapOrder (fun _ => 0) proofThree.targetTokens) 7 := by
  have hm : proofThree ∈ domainZeroModels := List.getElem_mem _
  obtain ⟨h,hcert⟩ := domainZero_transport_on_marked hm
  exact ⟨rfl,by decide,h,hcert _⟩

end Kazazi

#print axioms Kazazi.localCertificate_of_twoStarDomainZero
#print axioms Kazazi.domainZero_proofThree_regression
#print axioms Kazazi.domainZero_growth_mixed_regression
#print axioms Kazazi.domainZero_empty_occupancy_regression
