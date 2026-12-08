import KazaziFourArchive

namespace Kazazi.FourSwitch

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def layout (mask order signs : Nat) := (archiveLayout mask)[8*order+signs]!
def selected (mask order signs : Nat) := archiveRow (layout mask order signs).1

def checkLayout (mask order signs : Nat) : Bool :=
  let w := word order signs
  let cell := layout mask order signs
  let r := selected mask order signs
  decide (r.id = cell.1 ∧ cell.1 < 243 ∧ r.key = physicalKey mask w ∧
    cell.2 = baseBeta mask w ∧ (cell.2 = 4 ↔ r.method ≠ .smaller))

private theorem mask0_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 0 o)) = true := by rfl

private theorem mask1_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 1 o)) = true := by rfl

private theorem mask2_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 2 o)) = true := by rfl

private theorem mask3_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 3 o)) = true := by rfl

private theorem mask4_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 4 o)) = true := by rfl

private theorem mask5_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 5 o)) = true := by rfl

private theorem mask6_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 6 o)) = true := by rfl

private theorem mask7_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 7 o)) = true := by rfl

private theorem mask8_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 8 o)) = true := by rfl

private theorem mask9_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 9 o)) = true := by rfl

private theorem mask10_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 10 o)) = true := by rfl

private theorem mask11_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 11 o)) = true := by rfl

private theorem mask12_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 12 o)) = true := by rfl

private theorem mask13_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 13 o)) = true := by rfl

private theorem mask14_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 14 o)) = true := by rfl

private theorem mask15_checked :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout 15 o)) = true := by rfl

private theorem checkedLayouts (m : Fin 16) :
    (List.range 6).all (fun o => (List.range 8).all (checkLayout m.val o)) = true := by
  fin_cases m
  · exact mask0_checked
  · exact mask1_checked
  · exact mask2_checked
  · exact mask3_checked
  · exact mask4_checked
  · exact mask5_checked
  · exact mask6_checked
  · exact mask7_checked
  · exact mask8_checked
  · exact mask9_checked
  · exact mask10_checked
  · exact mask11_checked
  · exact mask12_checked
  · exact mask13_checked
  · exact mask14_checked
  · exact mask15_checked

/-- Every normalized input is linked to its exact archive index, physical key
and actual edge difference after coincident endpoint identifications. -/
theorem normalized_coverage (mask : Fin 16) (order : Fin 6) (signs : Fin 8) :
    let cell := layout mask order signs
    let r := selected mask order signs
    r.id = cell.1 ∧ cell.1 < 243 ∧ r.key = physicalKey mask (word order signs) ∧
      cell.2 = baseBeta mask (word order signs) ∧ (cell.2 = 4 ↔ r.method ≠ .smaller) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (checkedLayouts mask) _
    (List.mem_range.mpr order.isLt)) _ (List.mem_range.mpr signs.isLt)
  exact of_decide_eq_true h

def allRows := (List.range 243).map archiveRow
def fourRows := allRows.filter (fun r => r.method != .smaller)

private def rowChecked (id : Nat) : Bool :=
  let r := archiveRow id
  match r.method with
  | .direct | .intermediate =>
    match archiveHint id with
    | some h => h.check r && decide (h.plan.secondPivot.isSome = (r.method == .direct))
    | none => false
  | _ => true

private theorem checkedHints (i : Fin 243) : rowChecked i = true := by
  have table : (List.range 243).all rowChecked = true := by rfl
  exact List.all_eq_true.mp table i.val (List.mem_range.mpr i.isLt)

/-- Any of the 66 regular physical seam keys dispatches to a verified route
on the actual decomposition, with arbitrary independent block lengths. -/
theorem localCertificate_of_regular_key {V : Type*} [Fintype V] {G : SimpleGraph V} {H C : List V}
    (d : BlockDecomp G H C 4) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (z : V) (id : Fin 243)
    (hr : (archiveRow id).method = .direct ∨ (archiveRow id).method = .intermediate)
    (hm : ∀ i : Fin 4, (archiveRow id).mask.testBit i = decide ((d.blockAt i).length = 1))
    (hs : ∀ e ∈ seams (archiveRow id).mask (archiveRow id).target,
      s(d.ordinalVertex z (decode e).1,d.ordinalVertex z (decode e).2) ∈ cycleEdgeFinset C) :
    LocalCertificate G H C 4 := by
  have chk := checkedHints id
  cases hw : archiveHint id with
  | none => rcases hr with hh | hh <;> simp [rowChecked,hh,hw] at chk
  | some w =>
    apply w.transport d hH hC z _ hm hs
    rcases hr with hh | hh <;> simp only [rowChecked,hh,hw,Bool.and_eq_true] at chk <;> exact chk.1

theorem census_totals :
    allRows.length = 243 ∧ fourRows.length = 67 ∧
    (fourRows.filter (fun r => r.mask != 0)).length = 42 ∧
    (fourRows.filter (fun r => r.method == .direct)).length = 62 ∧
    (fourRows.filter (fun r => r.method == .intermediate)).length = 4 ∧
    (fourRows.filter (fun r => r.method == .squares)).map Row.id = [40] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def baseLabels (r : Row) := source.flatMap (block r.mask)

def baseMatches (r : Row) {n : Nat} (p : TwoStarPayload n) : Bool :=
  let label := fun v : Fin n => (baseLabels r)[v.val]!
  decide (n = (baseLabels r).length ∧ p.source.map label = baseLabels r ∧
    p.target.map label = r.target.flatMap (block r.mask) ∧ p.auxiliaries = [])

private def checkLink (i : Nat) : Bool :=
  match archiveBase i with
  | none => (archiveRow i).method == .smaller
  | some ⟨_,p⟩ => (archiveRow i).method != .smaller && baseMatches (archiveRow i) p

private theorem links : (List.range 243).all checkLink = true := by rfl

/-- The selected base certificate is tied to both endpoint-labeled orders.
It cannot be substituted by another representative with the same switch size. -/
theorem certificate_at_selected_base (i : Fin 243) (h : (archiveRow i).method ≠ .smaller) :
    ∃ (n : Nat) (p : TwoStarPayload n), archiveBase i = some ⟨n,p⟩ ∧
      baseMatches (archiveRow i) p = true ∧
      LocalCertificate (listedSupport p.edges) p.source p.target 4 := by
  have ok := List.all_eq_true.mp links i.val (List.mem_range.mpr i.isLt)
  cases he : archiveBase i.val with
  | none => simp [checkLink,he,h] at ok
  | some val =>
    rcases val with ⟨n,p⟩
    simp only [checkLink,he,Bool.and_eq_true] at ok
    exact ⟨n,p,rfl,ok.2,(p.sound (archiveBase_checked he)).2.2⟩

private def transferOK (x : Nat × Nat × Nat × Nat × Bool) : Bool :=
  let (m,o,s,id,replayed) := x
  decide (0 < m ∧ m < 16 ∧ o < 6 ∧ s < 8 ∧ layout m o s = (id,4) ∧
    (archiveRow id).method = .direct ∧
    (replayed = true ↔ (selected 0 o s).method = .direct))

theorem transfer_inventory : archiveTransfers.length = 104 ∧
    (archiveTransfers.filter (fun t => t.2.2.2.2)).length = 76 ∧
    archiveTransfers.all transferOK = true := ⟨rfl,rfl,rfl⟩

end Kazazi.FourSwitch

#print axioms Kazazi.FourSwitch.certificate_at_selected_base
#print axioms Kazazi.FourSwitch.transfer_inventory

#check Kazazi.FourSwitch.normalized_coverage
#print axioms Kazazi.FourSwitch.normalized_coverage
#print axioms Kazazi.FourSwitch.census_totals
#check Kazazi.FourSwitch.localCertificate_of_regular_key
#print axioms Kazazi.FourSwitch.localCertificate_of_regular_key
