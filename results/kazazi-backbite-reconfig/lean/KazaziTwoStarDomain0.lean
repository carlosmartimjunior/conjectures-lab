import KazaziTwoStarDomain0Data
import KazaziMarkedRoute
import Mathlib.Tactic.IntervalCases

namespace Kazazi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem domainZero_checked : checkTwoStarDomainCert domainZeroCert = true := by cbv

#print axioms domainZero_checked

private def domainZeroBoundaryKeys : List (List TwoStarArm) :=
  domainZeroCert.models.filter fun key => domainZeroCert.rows.any fun row =>
    row.candidates.contains key || row.candidates.contains key.reverse

private def domainZeroGrowthKeys : List (List TwoStarArm) :=
  domainZeroCert.models.filter fun key => domainZeroCert.growth.zipIdx.any fun (rule,i) =>
    let shape := TwoStarDomainCert.growthPattern i rule
    key == shape || key == shape.reverse

private theorem domainZero_keys_eq : domainZeroCert.models = domainZeroModels.flatMap DomainZeroModel.keys := by
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem domainZero_key_inventory :
    domainZeroModels.length = 28 ∧
    domainZeroCert.models.Nodup ∧ domainZeroCert.models.length = 29 ∧
    domainZeroCert.rows.length = 32 ∧
    (domainZeroCert.rows.map (fun r => r.candidates.length)).sum = 592 ∧
    domainZeroBoundaryKeys.length = 22 ∧ domainZeroGrowthKeys.length = 7 ∧
    domainZeroCert.models.all (fun k => domainZeroBoundaryKeys.contains k ||
      domainZeroGrowthKeys.contains k) = true :=
  by
    exact ⟨rfl, of_decide_eq_true rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms domainZero_key_inventory

section PayloadChecks

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem domainZero_payload_0 :
    domainZeroModels[0].payload.check 7 = true := by rfl

private theorem domainZero_payload_1 :
    domainZeroModels[1].payload.check 7 = true := by rfl

private theorem domainZero_payload_2 :
    domainZeroModels[2].payload.check 7 = true := by rfl

private theorem domainZero_payload_3 :
    domainZeroModels[3].payload.check 7 = true := by rfl

private theorem domainZero_payload_4 :
    domainZeroModels[4].payload.check 7 = true := by rfl

private theorem domainZero_payload_5 :
    domainZeroModels[5].payload.check 7 = true := by rfl

private theorem domainZero_payload_6 :
    domainZeroModels[6].payload.check 7 = true := by rfl

private theorem domainZero_payload_7 :
    domainZeroModels[7].payload.check 7 = true := by rfl

private theorem domainZero_payload_8 :
    domainZeroModels[8].payload.check 7 = true := by rfl

private theorem domainZero_payload_9 :
    domainZeroModels[9].payload.check 7 = true := by rfl

private theorem domainZero_payload_10 :
    domainZeroModels[10].payload.check 7 = true := by rfl

private theorem domainZero_payload_11 :
    domainZeroModels[11].payload.check 7 = true := by rfl

private theorem domainZero_payload_12 :
    domainZeroModels[12].payload.check 7 = true := by rfl

private theorem domainZero_payload_13 :
    domainZeroModels[13].payload.check 7 = true := by rfl

private theorem domainZero_payload_14 :
    domainZeroModels[14].payload.check 7 = true := by rfl

private theorem domainZero_payload_15 :
    domainZeroModels[15].payload.check 7 = true := by rfl

private theorem domainZero_payload_16 :
    domainZeroModels[16].payload.check 7 = true := by rfl

private theorem domainZero_payload_17 :
    domainZeroModels[17].payload.check 7 = true := by rfl

private theorem domainZero_payload_18 :
    domainZeroModels[18].payload.check 7 = true := by rfl

private theorem domainZero_payload_19 :
    domainZeroModels[19].payload.check 7 = true := by rfl

private theorem domainZero_payload_20 :
    domainZeroModels[20].payload.check 7 = true := by rfl

private theorem domainZero_payload_21 :
    domainZeroModels[21].payload.check 7 = true := by rfl

private theorem domainZero_payload_22 :
    domainZeroModels[22].payload.check 7 = true := by rfl

private theorem domainZero_payload_23 :
    domainZeroModels[23].payload.check 7 = true := by rfl

private theorem domainZero_payload_24 :
    domainZeroModels[24].payload.check 7 = true := by rfl

private theorem domainZero_payload_25 :
    domainZeroModels[25].payload.check 7 = true := by rfl

private theorem domainZero_payload_26 :
    domainZeroModels[26].payload.check 7 = true := by rfl

private theorem domainZero_payload_27 :
    domainZeroModels[27].payload.check 7 = true := by rfl

private theorem domainZero_payloads_checked :
    domainZeroModels.all (fun m => m.payload.check 7) = true := by
  refine List.all_eq_true.mpr (fun m hm => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have hi' : i < 28 := hi
  interval_cases i
  · exact domainZero_payload_0
  · exact domainZero_payload_1
  · exact domainZero_payload_2
  · exact domainZero_payload_3
  · exact domainZero_payload_4
  · exact domainZero_payload_5
  · exact domainZero_payload_6
  · exact domainZero_payload_7
  · exact domainZero_payload_8
  · exact domainZero_payload_9
  · exact domainZero_payload_10
  · exact domainZero_payload_11
  · exact domainZero_payload_12
  · exact domainZero_payload_13
  · exact domainZero_payload_14
  · exact domainZero_payload_15
  · exact domainZero_payload_16
  · exact domainZero_payload_17
  · exact domainZero_payload_18
  · exact domainZero_payload_19
  · exact domainZero_payload_20
  · exact domainZero_payload_21
  · exact domainZero_payload_22
  · exact domainZero_payload_23
  · exact domainZero_payload_24
  · exact domainZero_payload_25
  · exact domainZero_payload_26
  · exact domainZero_payload_27

end PayloadChecks

/-- A key is looked up in the same model list used to build the domain
certificate. The result includes the exact archived base and witness,
with Hamiltonicity and the certificate verified by the kernel. -/
theorem domainZero_payload_of_key {key : List TwoStarArm} (hk : key ∈ domainZeroCert.models) :
    ∃ m ∈ domainZeroModels, key ∈ m.keys ∧
      IsHamCycle (listedSupport m.payload.edges) m.payload.source ∧
      IsHamCycle (listedSupport m.payload.edges) m.payload.target ∧
      LocalCertificate (listedSupport m.payload.edges) m.payload.source m.payload.target 7 := by
  obtain ⟨m,hm,hkey⟩ := List.mem_flatMap.mp (domainZero_keys_eq ▸ hk)
  exact ⟨m,hm,hkey,m.payload.sound (List.all_eq_true.mp domainZero_payloads_checked m hm)⟩

#print axioms domainZero_payload_of_key

namespace DomainZeroModel

/-- The domain-zero archive uses the same marked transport as other switch sizes. -/
abbrev asMarkedRoute (m : DomainZeroModel) : MarkedRouteModel where
  marks := 14 + m.split.extraMarks
  gaps := m.split.gaps
  cost := 7
  enough := by omega
  payload := m.payload
  sourceMarks := m.sourceMarks
  targetMarks := m.targetMarks
  markedEdges := m.markedEdges
  auxiliaryMarks := m.auxiliaryMarks
  leftMarks := m.leftMarks
  rightMarks := m.rightMarks
  baseMarks := m.baseMarks
  baseSeparators := m.baseSeparators

abbrev HasDistinctEnds (m : DomainZeroModel) := m.asMarkedRoute.HasDistinctEnds
abbrev marked (m : DomainZeroModel) (h : m.HasDistinctEnds) := m.asMarkedRoute.marked h
private def checkGeometry (m : DomainZeroModel) := m.asMarkedRoute.checkGeometry

end DomainZeroModel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem domainZero_geometries_checked :
    domainZeroModels.all DomainZeroModel.checkGeometry = true := by rfl

/-- The marked order contains every marked and free vertex once. -/
theorem domainZero_model_source_order {m : DomainZeroModel} (hm : m ∈ domainZeroModels)
    (q : m.Gap → Nat) :
    (expandGapOrder q m.sourceTokens).Nodup ∧ ∀ x, x ∈ expandGapOrder q m.sourceTokens := by
  obtain ⟨h,hh⟩ := MarkedRouteModel.geometry_of_check (m := m.asMarkedRoute)
    (List.all_eq_true.mp domainZero_geometries_checked m hm)
  have hcycle := MarkedRouteModel.expanded_model_cycle (m := m.asMarkedRoute) (q := q) hh.1
  exact ⟨hcycle.1.1,hcycle.1.2.1⟩

theorem domainZero_transport_on_marked {m : DomainZeroModel} (hm : m ∈ domainZeroModels) :
    ∃ h : m.HasDistinctEnds, ∀ q : m.Gap → Nat,
      LocalCertificate ((m.marked h).support q) (expandGapOrder q m.sourceTokens)
        (expandGapOrder q m.targetTokens) 7 := by
  have hp := List.all_eq_true.mp domainZero_payloads_checked m hm
  obtain ⟨h,hh⟩ := MarkedRouteModel.geometry_of_check (m := m.asMarkedRoute)
    (List.all_eq_true.mp domainZero_geometries_checked m hm)
  exact ⟨h,MarkedRouteModel.cert_over_marked_support hh hp⟩

/-- Use a selected model on real labels. Its marked support is contained
in the two physical cycles and its specified auxiliary edges. -/
theorem domainZero_transport_model {m : DomainZeroModel} (hm : m ∈ domainZeroModels)
    {V : Type*} [Fintype V] (q : m.Gap → Nat) (e : m.Vertex q ≃ V) {G : SimpleGraph V}
    (hH : IsHamCycle G ((expandGapOrder q m.sourceTokens).map e))
    (hC : IsHamCycle G ((expandGapOrder q m.targetTokens).map e))
    (ha : ∀ a b, (a,b) ∈ m.auxiliaryMarks → G.Adj (e (.inl a)) (e (.inl b))) :
    LocalCertificate G ((expandGapOrder q m.sourceTokens).map e)
      ((expandGapOrder q m.targetTokens).map e) 7 := by
  have hPayload := List.all_eq_true.mp domainZero_payloads_checked m hm
  obtain ⟨h,hh⟩ := MarkedRouteModel.geometry_of_check (m := m.asMarkedRoute)
    (List.all_eq_true.mp domainZero_geometries_checked m hm)
  exact MarkedRouteModel.cert_in_ambient hh hPayload q e hH hC ha

/-- Ambient transport of the exact model selected by domain zero's key.
All gaps in that model can vary independently, including length zero. -/
theorem domainZero_transport_selected {key : List TwoStarArm} (hk : key ∈ domainZeroCert.models) :
    ∃ m ∈ domainZeroModels, key ∈ m.keys ∧
      ∀ {V : Type*} [Fintype V] (q : m.Gap → Nat) (e : m.Vertex q ≃ V) {G : SimpleGraph V},
        IsHamCycle G ((expandGapOrder q m.sourceTokens).map e) →
        IsHamCycle G ((expandGapOrder q m.targetTokens).map e) →
        (∀ a b, (a,b) ∈ m.auxiliaryMarks → G.Adj (e (.inl a)) (e (.inl b))) →
        LocalCertificate G ((expandGapOrder q m.sourceTokens).map e)
          ((expandGapOrder q m.targetTokens).map e) 7 := by
  obtain ⟨m,hm,hkey⟩ := List.mem_flatMap.mp (domainZero_keys_eq ▸ hk)
  have hPayload := List.all_eq_true.mp domainZero_payloads_checked m hm
  exact ⟨m,hm,hkey,fun q e => m.asMarkedRoute.transport_checked
    (List.all_eq_true.mp domainZero_geometries_checked m hm) hPayload q e⟩

end Kazazi

#print axioms Kazazi.DomainZeroModel.HasDistinctEnds
#print axioms Kazazi.DomainZeroModel.marked
#print axioms Kazazi.domainZero_model_source_order
#print axioms Kazazi.domainZero_transport_on_marked
#print axioms Kazazi.domainZero_transport_model
#print axioms Kazazi.domainZero_transport_selected
