import KazaziBlocks

namespace Kazazi

open Classical
noncomputable section

variable {V : Type*} [Fintype V]

theorem twoStar_deficit (G : SimpleGraph V) (hD : IsDirac G) (s t : V) :
    (Fintype.card V - 1 - G.degree s) + (Fintype.card V - 1 - G.degree t) ≤
      Fintype.card V - 2 := by
  have hs := hD s
  have ht := hD t
  have hds : G.degree s ≤ Fintype.card V - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card (t := Finset.univ.erase s) ?_).trans ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      simp [Ne.symm (G.ne_of_adj hx)]
    · simp
  have hdt : G.degree t ≤ Fintype.card V - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card (t := Finset.univ.erase t) ?_).trans ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      simp [Ne.symm (G.ne_of_adj hx)]
    · simp
  omega

/-- The side distinguishes the two incidences of the edge between the centers. -/
abbrev StarIncidence (V : Type*) := Bool × V

def starCenter (s t : V) (side : Bool) : V := if side then t else s

/-- Positive candidates on the actual vertices. Disjointness is by incidence. -/
structure TwoStarSpec (V : Type*) [Fintype V] (s t : V) where
  anchors : Finset V
  free : Finset V
  disjoint : Disjoint anchors free
  cover : anchors ∪ free = Finset.univ
  centers : s ∈ anchors ∧ t ∈ anchors ∧ s ≠ t
  occupiedWeak : ℕ
  occupiedWeak_le : occupiedWeak ≤ free.card
  growth : Finset (Finset (StarIncidence V))
  boundary : Finset (Finset (StarIncidence V))
  growth_count : growth.card = free.card - occupiedWeak
  boundary_count : anchors.card - 1 + occupiedWeak ≤ boundary.card
  separate : Disjoint growth boundary
  shape : ∀ A ∈ growth ∪ boundary, A.Nonempty ∧ A.card ≤ 2
  no_loop : ∀ A ∈ growth ∪ boundary, ∀ u ∈ A, starCenter s t u.1 ≠ u.2
  distinct_slots : ∀ A ∈ growth ∪ boundary, ∀ B ∈ growth ∪ boundary,
    A ≠ B → Disjoint A B

/-- Local construction of growth credits for a gap of size q. The second case
uses the same vertex in both stars, the last two use consecutive vertices. -/
inductive GapRule | one (side : Bool) | same | forward | backward

def gapCandidates (rule : GapRule) {m : ℕ} (atPos : Fin m → V) :
    Finset (Finset (StarIncidence V)) :=
  match rule with
  | .one side => Finset.univ.image fun i : Fin m => {(side, atPos i)}
  | .same => Finset.univ.image fun i : Fin m => {(false, atPos i), (true, atPos i)}
  | .forward => Finset.univ.image fun i : Fin (m - 1) =>
      {(false, atPos ⟨i.val, by omega⟩), (true, atPos ⟨i.val + 1, by omega⟩)}
  | .backward => Finset.univ.image fun i : Fin (m - 1) =>
      {(true, atPos ⟨i.val, by omega⟩), (false, atPos ⟨i.val + 1, by omega⟩)}

omit [Fintype V] in
private theorem starPair_first {l r l' r' : StarIncidence V}
    (hside : l.1 ≠ r'.1) (heq : ({l,r} : Finset (StarIncidence V)) = {l',r'}) :
    l = l' := by
  have hm : l ∈ ({l',r'} : Finset (StarIncidence V)) := heq ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hm with hh | hh
  · exact hh
  · exact (hside (congrArg Prod.fst (Finset.mem_singleton.mp hh))).elim

omit [Fintype V] in
theorem gapCandidates_card (rule : GapRule) {m : ℕ} (atPos : Fin m → V)
    (hinj : Function.Injective atPos) :
    (gapCandidates rule atPos).card = match rule with
      | .one _ | .same => m
      | .forward | .backward => m - 1 := by
  unfold gapCandidates
  cases rule
  case one side =>
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j he
    exact hinj (congrArg Prod.snd (Finset.singleton_inj.mp he))
  case same =>
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j he
    exact hinj (congrArg Prod.snd (starPair_first Bool.false_ne_true he))
  case forward =>
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j he
    exact Fin.ext (congrArg (fun x : Fin m => x.val)
      (hinj (congrArg Prod.snd (starPair_first Bool.false_ne_true he))))
  case backward =>
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j he
    exact Fin.ext (congrArg (fun x : Fin m => x.val)
      (hinj (congrArg Prod.snd (starPair_first (Ne.symm Bool.false_ne_true) he))))

omit [Fintype V] in
private theorem doubleSlots_disjoint {ι : Type*} {f g : ι → V}
    (hf : Function.Injective f) (hg : Function.Injective g) (side : Bool)
    {i j : ι} (hij : i ≠ j) :
    Disjoint ({(side,f i), (!side,g i)} : Finset (StarIncidence V))
      {(side,f j), (!side,g j)} := by
  apply Finset.disjoint_left.mpr
  intro z h₁ h₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  have hs : side ≠ !side := by cases side <;> decide
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact hij (hf (congrArg Prod.snd (h₁.symm.trans h₂)))
  · exact hs (congrArg Prod.fst (h₁.symm.trans h₂))
  · exact hs (congrArg Prod.fst (h₂.symm.trans h₁))
  · exact hij (hg (congrArg Prod.snd (h₁.symm.trans h₂)))

omit [Fintype V] in
theorem gapCandidates_disjoint (rule : GapRule) {m : ℕ} (atPos : Fin m → V)
    (hinj : Function.Injective atPos) {A B : Finset (StarIncidence V)}
    (hA : A ∈ gapCandidates rule atPos) (hB : B ∈ gapCandidates rule atPos) (hne : A ≠ B) :
    Disjoint A B := by
  have h₁ : Function.Injective (fun i : Fin (m-1) => atPos ⟨i.val, by omega⟩) :=
    fun i j h => Fin.ext (congrArg (fun x : Fin m => x.val) (hinj h))
  have h₂ : Function.Injective (fun i : Fin (m-1) => atPos ⟨i.val+1, by omega⟩) := by
    intro i j he
    have h := congrArg (fun x : Fin m => x.val) (hinj he)
    change i.val+1 = j.val+1 at h
    exact Fin.ext (by omega)
  cases rule
  case one side =>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.disjoint_left.mpr fun z hz hy => hne (by
      rw [Finset.mem_singleton.mp hz, Finset.mem_singleton] at hy
      rw [hy])
  case same =>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact doubleSlots_disjoint hinj hinj false (fun h => hne (h ▸ rfl))
  case forward =>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact doubleSlots_disjoint h₁ h₂ false (fun h => hne (h ▸ rfl))
  case backward =>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact doubleSlots_disjoint h₁ h₂ true (fun h => hne (h ▸ rfl))

def gapDebit (rule : GapRule) (q : ℕ) : ℕ :=
  match rule with
  | .one _ | .same => 0
  | .forward | .backward => min q 1

omit [Fintype V] in
/-- Summing over disjoint families gives L-a growth candidates. The sum
of the debits counts precisely the occupied weak gaps. -/
theorem gapCandidates_total {ι : Type*} (gaps : Finset ι) (len : ι → ℕ)
    (kind : ι → GapRule) (label : ∀ i, Fin (len i) → V)
    (hinj : ∀ i, Function.Injective (label i))
    (hdis : (gaps : Set ι).PairwiseDisjoint (fun i => gapCandidates (kind i) (label i))) :
    (gaps.biUnion fun i => gapCandidates (kind i) (label i)).card +
      (∑ i ∈ gaps, gapDebit (kind i) (len i)) = ∑ i ∈ gaps, len i := by
  rw [Finset.card_biUnion hdis, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [gapCandidates_card (kind i) (label i) (hinj i)]
  cases kind i <;> simp [gapDebit]

private theorem missingAt_card (G : SimpleGraph V) (v : V) :
    ((Finset.univ.erase v).filter fun u => ¬ G.Adj v u).card =
      Fintype.card V - 1 - G.degree v := by
  have he : ((Finset.univ.erase v).filter fun u => ¬ G.Adj v u) =
      Finset.univ.erase v \ G.neighborFinset v := by
    ext u
    simp
  rw [he, Finset.card_sdiff_of_subset, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree]
  intro u hu
  rw [SimpleGraph.mem_neighborFinset] at hu
  simp [Ne.symm (G.ne_of_adj hu)]

theorem exists_realized_twoStar_candidate (G : SimpleGraph V) (hD : IsDirac G)
    {s t : V} (spec : TwoStarSpec V s t) :
    ∃ A ∈ spec.growth ∪ spec.boundary, ∀ u ∈ A, G.Adj (starCenter s t u.1) u.2 := by
  classical
  by_contra! h
  let T := spec.growth ∪ spec.boundary
  let missing (v : V) := (Finset.univ.erase v).filter fun u => ¬ G.Adj v u
  let M : Finset (StarIncidence V) :=
    (missing s).map ⟨(false, ·), fun _ _ h => congrArg Prod.snd h⟩ ∪
    (missing t).map ⟨(true, ·), fun _ _ h => congrArg Prod.snd h⟩
  have hm : M.card = (missing s).card + (missing t).card := by
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y, _, he⟩ := Finset.mem_map.mp hv
    exact Bool.noConfusion (congrArg Prod.fst he)
  have hcard : T.card ≤ M.card := by
    refine Finset.card_le_card_of_injOn (fun A => if hA : A ∈ T then (h A hA).choose else (false,s)) ?_ ?_
    · intro A hA
      change A ∈ T at hA
      simpa only [Finset.mem_coe, dite_eq_left hA] using (show (h A hA).choose ∈ M from by
        obtain ⟨hu, hn⟩ := (h A hA).choose_spec
        have hne := spec.no_loop A hA _ hu
        generalize hh : (h A hA).choose = z at hn hne ⊢
        obtain ⟨side,v⟩ := z
        cases side
        · exact Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨v, by simpa [missing, starCenter, ne_comm] using And.intro hne hn, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_map.mpr
            ⟨v, by simpa [missing, starCenter, ne_comm] using And.intro hne hn, rfl⟩))
    · intro A hA B hB hab
      change A ∈ T at hA
      change B ∈ T at hB
      have hab' : (h A hA).choose = (h B hB).choose := by
        simpa only [dite_eq_left hA, dite_eq_left hB] using hab
      by_contra hne
      exact Finset.disjoint_left.mp (spec.distinct_slots A hA B hB hne)
        (h A hA).choose_spec.1 (by rw [hab']; exact (h B hB).choose_spec.1)
  have hn : spec.anchors.card + spec.free.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint spec.disjoint, spec.cover, Finset.card_univ]
  have ha : 2 ≤ spec.anchors.card := by
    have hh : ({s,t} : Finset V) ⊆ spec.anchors := by
      simp [Finset.insert_subset_iff, spec.centers.1, spec.centers.2.1]
    simpa [spec.centers.2.2] using Finset.card_le_card hh
  rw [hm, missingAt_card, missingAt_card, Finset.card_union_of_disjoint spec.separate,
    spec.growth_count] at hcard
  have hdef := twoStar_deficit G hD s t
  have hbound := spec.boundary_count
  have hweak := spec.occupiedWeak_le
  omega

/-- Boundary addresses are typed so that an anchor cannot alias a slot tag. -/
inductive TwoStarMark
  | anchor (i : Nat)
  | first (gap : Nat)
  | last (gap : Nat)
  | interior (gap : Nat)
  | consecutive (gap : Nat) (second : Bool)
  deriving DecidableEq, Repr

abbrev TwoStarArm := Bool × TwoStarMark

structure TwoStarBoundaryRow where
  mask : Nat
  candidates : List (List TwoStarArm)
  deriving Repr

/-- Ordered weak gaps use the same compact occupancy bits as domains.cjs.
A model is keyed by its one or two requested incidences. -/
structure TwoStarDomainCert where
  anchors : Nat
  lengthFloor : List Nat
  freeBlocks : List Nat
  leftCenter : Nat
  rightCenter : Nat
  growth : List GapRule
  models : List (List TwoStarArm)
  rows : List TwoStarBoundaryRow

def GapRule.weakDirection : GapRule → Option Bool
  | .one _ | .same => none
  | .forward => some true
  | .backward => some false

def checkTwoStarPool (cert : TwoStarDomainCert) (mask : Nat) (arm : TwoStarArm) : Bool :=
  let center := if arm.1 then cert.rightCenter else cert.leftCenter
  let weak := cert.growth.filterMap GapRule.weakDirection
  match arm.2 with
  | .anchor i => decide (i < cert.anchors ∧ i ≠ center)
  | .first i => mask.testBit i && (weak[i]? == some arm.1)
  | .last i => mask.testBit i && (weak[i]? == some (!arm.1))
  | .interior _ | .consecutive _ _ => false

private def twoStarSameGap : TwoStarMark → TwoStarMark → Bool
  | .first i, .first j | .first i, .last j | .last i, .first j | .last i, .last j => i == j
  | _, _ => false

private def twoStarModel (cert : TwoStarDomainCert) (arms : List TwoStarArm) : Bool :=
  cert.models.any fun row => row == arms || row == arms.reverse

def checkTwoStarRow (cert : TwoStarDomainCert) (row : TwoStarBoundaryRow) : Bool :=
  let occupied := (List.range (cert.growth.filterMap GapRule.weakDirection).length).filter row.mask.testBit
  decide (cert.anchors - 1 + occupied.length ≤ row.candidates.length) &&
    decide row.candidates.flatten.Nodup &&
    row.candidates.all fun candidate =>
      candidate.all (checkTwoStarPool cert row.mask) && twoStarModel cert candidate &&
      match candidate with
      | [_] => true
      | [a,b] => (a.1 != b.1) && !twoStarSameGap a.2 b.2
      | _ => false

def TwoStarDomainCert.growthPattern (i : Nat) : GapRule → List TwoStarArm
  | .one side => [(side,.interior i)]
  | .same => [(false,.interior i),(true,.interior i)]
  | .forward => [(false,.consecutive i false),(true,.consecutive i true)]
  | .backward => [(true,.consecutive i false),(false,.consecutive i true)]

def TwoStarDomainCert.fitsLengths (cert : TwoStarDomainCert) (lengths : List Nat) : Bool :=
  (lengths.length == cert.lengthFloor.length) &&
  (cert.lengthFloor.zip lengths).zipIdx.all fun ((lo, actual), i) =>
    if cert.freeBlocks.contains i then decide (lo ≤ actual) else lo == actual

/-- Computable table validation. Models advertise keys; their positive
route/bridge payload is a separate obligation. -/
def checkTwoStarDomainCert (cert : TwoStarDomainCert) : Bool :=
  let weak := cert.growth.filterMap GapRule.weakDirection
  (cert.lengthFloor.sum == cert.anchors) &&
  cert.lengthFloor.all (fun n => decide (0 < n)) &&
  decide cert.freeBlocks.Nodup &&
  (cert.freeBlocks.length == cert.growth.length) &&
  cert.freeBlocks.all (fun i => decide (2 ≤ cert.lengthFloor[i]?.getD 0)) &&
  decide (cert.leftCenter < cert.anchors ∧ cert.rightCenter < cert.anchors ∧
    cert.leftCenter ≠ cert.rightCenter) &&
  cert.growth.zipIdx.all (fun (g,i) => twoStarModel cert (TwoStarDomainCert.growthPattern i g)) &&
  (cert.rows.map TwoStarBoundaryRow.mask == List.range (2 ^ weak.length)) &&
  cert.rows.all (checkTwoStarRow cert)

theorem checkTwoStarDomainCert_row (cert : TwoStarDomainCert)
    (h : checkTwoStarDomainCert cert = true)
    {mask : Nat} (hm : mask < 2 ^ (cert.growth.filterMap GapRule.weakDirection).length) :
    ∃ row ∈ cert.rows, row.mask = mask ∧ checkTwoStarRow cert row = true := by
  simp only [checkTwoStarDomainCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hl : mask ∈ cert.rows.map TwoStarBoundaryRow.mask := by
    rw [h.1.2]
    exact List.mem_range.mpr hm
  obtain ⟨row, hr, he⟩ := List.mem_map.mp hl
  exact ⟨row, hr, he, h.2 _ hr⟩

theorem checkTwoStarRow_credit (cert : TwoStarDomainCert) (row : TwoStarBoundaryRow)
    (h : checkTwoStarRow cert row = true) :
    cert.anchors - 1 +
        ((List.range (cert.growth.filterMap GapRule.weakDirection).length).filter row.mask.testBit).length
      ≤ row.candidates.length ∧ row.candidates.flatten.Nodup := by
  simp only [checkTwoStarRow, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem checkTwoStarRow_candidate (cert : TwoStarDomainCert) (row : TwoStarBoundaryRow)
    (h : checkTwoStarRow cert row = true) {arms : List TwoStarArm} (ha : arms ∈ row.candidates) :
    (arms.length = 1 ∨ arms.length = 2) ∧
      (∀ arm ∈ arms, checkTwoStarPool cert row.mask arm = true) ∧
      (arms ∈ cert.models ∨ arms.reverse ∈ cert.models) := by
  simp only [checkTwoStarRow, Bool.and_eq_true, List.all_eq_true] at h
  have hh := h.2 _ ha
  have hm : arms ∈ cert.models ∨ arms.reverse ∈ cert.models := by
    obtain ⟨x, hx, he⟩ := List.any_eq_true.mp hh.1.2
    simp only [Bool.or_eq_true, beq_iff_eq] at he
    exact he.elim (fun h => Or.inl (h ▸ hx)) (fun h => Or.inr (h ▸ hx))
  refine ⟨?_, hh.1.1, hm⟩
  cases arms with
  | nil => simp at hh
  | cons a tail =>
    cases tail with
    | nil => exact Or.inl rfl
    | cons b tail =>
      cases tail with
      | nil => exact Or.inr rfl
      | cons c tail => simp at hh

/-- A row realized over a physical partition. The geometric facts are about
incidences; the row's cardinality and pairwise disjointness are checked below. -/
structure TwoStarPhysicalRow (cert : TwoStarDomainCert) (row : TwoStarBoundaryRow)
    (V : Type*) [Fintype V] (s t : V) where
  anchors : Finset V
  free : Finset V
  partition : Disjoint anchors free ∧ anchors ∪ free = Finset.univ
  centers : s ∈ anchors ∧ t ∈ anchors ∧ s ≠ t
  anchorCount : anchors.card = cert.anchors
  growth : Finset (Finset (StarIncidence V))
  occupied_le : ((List.range (cert.growth.filterMap GapRule.weakDirection).length).filter
    row.mask.testBit).length ≤ free.card
  growthCount : growth.card = free.card -
    ((List.range (cert.growth.filterMap GapRule.weakDirection).length).filter row.mask.testBit).length
  growthShape : ∀ A ∈ growth, A.Nonempty ∧ A.card ≤ 2
  growthNoLoop : ∀ A ∈ growth, ∀ u ∈ A, starCenter s t u.1 ≠ u.2
  growthDisjoint : ∀ A ∈ growth, ∀ B ∈ growth, A ≠ B → Disjoint A B
  slot : TwoStarArm → StarIncidence V
  slotInj : ∀ a b, checkTwoStarPool cert row.mask a = true →
    checkTwoStarPool cert row.mask b = true → slot a = slot b → a = b
  slotNoLoop : ∀ a, checkTwoStarPool cert row.mask a = true →
    starCenter s t (slot a).1 ≠ (slot a).2
  slotSeparate : ∀ a, checkTwoStarPool cert row.mask a = true →
    ∀ A ∈ growth, slot a ∉ A

/-- The verified row forces a realized growth candidate or a realized boundary
model, once its symbolic slot addresses are interpreted by the layout. -/
theorem exists_realized_row_candidate_of_checkTwoStarDomainCert
    (G : SimpleGraph V) (hD : IsDirac G) {s t : V}
    (cert : TwoStarDomainCert) (hc : checkTwoStarDomainCert cert = true)
    (row : TwoStarBoundaryRow) (hr : row ∈ cert.rows)
    (phys : TwoStarPhysicalRow cert row V s t) :
    (∃ A ∈ phys.growth, ∀ u ∈ A, G.Adj (starCenter s t u.1) u.2) ∨
    (∃ arms ∈ cert.models, (arms ∈ row.candidates ∨ arms.reverse ∈ row.candidates) ∧
      ∀ a ∈ arms, G.Adj (starCenter s t (phys.slot a).1) (phys.slot a).2) := by
  have hc' := hc
  simp only [checkTwoStarDomainCert, Bool.and_eq_true, List.all_eq_true] at hc'
  have hrow := hc'.2 row hr
  have ⟨hcount,hnd⟩ := checkTwoStarRow_credit cert row hrow
  let pack (arms : List TwoStarArm) := (arms.map phys.slot).toFinset
  let boundary := (row.candidates.map pack).toFinset
  have hpack {A : Finset (StarIncidence V)} : A ∈ boundary ↔
      ∃ arms ∈ row.candidates, pack arms = A := by
    simp only [boundary, List.mem_toFinset, List.mem_map]
  have hp {u : StarIncidence V} {arms : List TwoStarArm} :
      u ∈ pack arms ↔ ∃ a ∈ arms, phys.slot a = u := by
    simp only [pack, List.mem_toFinset, List.mem_map]
  have hpool {a : TwoStarArm} {arms : List TwoStarArm}
      (ha : a ∈ arms) (hmem : arms ∈ row.candidates) :
      checkTwoStarPool cert row.mask a = true :=
    (checkTwoStarRow_candidate cert row hrow hmem).2.1 a ha
  have hne {arms : List TwoStarArm} (hm : arms ∈ row.candidates) :
      (pack arms).Nonempty := by
    have hl := (checkTwoStarRow_candidate cert row hrow hm).1
    cases arms with
    | nil => simp at hl
    | cons a rest => exact ⟨phys.slot a, hp.mpr ⟨a, by simp, rfl⟩⟩
  have hpair : row.candidates.Pairwise (fun a b => Disjoint (pack a) (pack b)) := by
    have hd := (List.nodup_flatten.mp hnd).2
    refine hd.imp_of_mem (fun ha hb hab => Finset.disjoint_left.mpr ?_)
    intro u h₁ h₂
    obtain ⟨a,hma,he₁⟩ := hp.mp h₁
    obtain ⟨b,hmb,he₂⟩ := hp.mp h₂
    have he := phys.slotInj a b (hpool hma ha) (hpool hmb hb) (he₁.trans he₂.symm)
    exact hab hma (he.symm ▸ hmb)
  have hdn : (row.candidates.map pack).Nodup := by
    change List.Pairwise (· ≠ ·) (row.candidates.map pack)
    rw [List.pairwise_map]
    apply hpair.imp_of_mem
    intro A B ha _ hd he
    obtain ⟨u,hu⟩ := hne ha
    exact Finset.disjoint_left.mp hd hu (he ▸ hu)
  have hborder : boundary.card = row.candidates.length := by
    change (row.candidates.map pack).toFinset.card = _
    rw [List.toFinset_card_of_nodup hdn, List.length_map]
  have hdis {A : Finset (StarIncidence V)} (hg : A ∈ phys.growth) {B : Finset (StarIncidence V)}
      (hb : B ∈ boundary) : Disjoint A B := by
    obtain ⟨ar,har,rfl⟩ := hpack.mp hb
    refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨a,ha,rfl⟩ := hp.mp hv
    exact phys.slotSeparate a (hpool ha har) A hg hu
  have hBD {A B : Finset (StarIncidence V)} (ha : A ∈ boundary) (hb : B ∈ boundary)
      (hne' : A ≠ B) : Disjoint A B := by
    obtain ⟨a, hxa, rfl⟩ := hpack.mp ha
    obtain ⟨b, hxb, rfl⟩ := hpack.mp hb
    have hne'' : a ≠ b := fun h => hne' (congrArg pack h)
    have hsym := hpair
    rw [List.pairwise_iff_getElem] at hsym
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hxa
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hxb
    have hlt : i < j ∨ j < i := by
      by_contra! hl
      have he : i = j := by omega
      exact hne'' (by subst j; rfl)
    exact hlt.elim (fun h => hsym i j hi hj h) (fun h => (hsym j i hj hi h).symm)
  let spec : TwoStarSpec V s t := {
    anchors := phys.anchors
    free := phys.free
    disjoint := phys.partition.1
    cover := phys.partition.2
    centers := phys.centers
    occupiedWeak := _
    occupiedWeak_le := phys.occupied_le
    growth := phys.growth
    boundary := boundary
    growth_count := phys.growthCount
    boundary_count := by rw [phys.anchorCount,hborder]; exact hcount
    separate := Finset.disjoint_left.mpr fun A ha hb => by
      obtain ⟨u,hu⟩ := (phys.growthShape A ha).1
      exact Finset.disjoint_left.mp (hdis ha hb) hu hu
    shape := by
      intro A hA
      rcases Finset.mem_union.mp hA with hA | hA
      · exact phys.growthShape A hA
      · obtain ⟨ar,har,rfl⟩ := hpack.mp hA
        have h := (checkTwoStarRow_candidate cert row hrow har).1
        have hle := List.toFinset_card_le (ar.map phys.slot)
        rw [List.length_map] at hle
        exact ⟨hne har, by change (ar.map phys.slot).toFinset.card ≤ 2; omega⟩
    no_loop := by
      intro A hA u hu
      rcases Finset.mem_union.mp hA with hA | hA
      · exact phys.growthNoLoop A hA u hu
      · obtain ⟨ar,har,rfl⟩ := hpack.mp hA
        obtain ⟨a,ha,rfl⟩ := hp.mp hu
        exact phys.slotNoLoop a (hpool ha har)
    distinct_slots := by
      intro A hA B hB he
      rcases Finset.mem_union.mp hA with hA | hA <;>
        rcases Finset.mem_union.mp hB with hB | hB
      · exact phys.growthDisjoint A hA B hB he
      · exact hdis hA hB
      · exact (hdis hB hA).symm
      · exact hBD hA hB he
  }
  obtain ⟨A,hA,hsat⟩ := exists_realized_twoStar_candidate G hD spec
  rcases Finset.mem_union.mp hA with hg | hb
  · exact Or.inl ⟨A,hg,hsat⟩
  · right
    obtain ⟨ar,har,rfl⟩ := hpack.mp hb
    have hall : ∀ a ∈ ar, G.Adj (starCenter s t (phys.slot a).1) (phys.slot a).2 :=
      fun a ha => hsat _ (hp.mpr ⟨a,ha,rfl⟩)
    rcases (checkTwoStarRow_candidate cert row hrow har).2.2 with hm | hm
    · exact ⟨ar, hm, Or.inl har, hall⟩
    · exact ⟨ar.reverse, hm, Or.inr (by simpa using har), fun a ha => hall a (List.mem_reverse.mp ha)⟩

theorem exists_realized_model_of_checkTwoStarDomainCert
    (G : SimpleGraph V) (hD : IsDirac G) {s t : V}
    (cert : TwoStarDomainCert) (hc : checkTwoStarDomainCert cert = true)
    (row : TwoStarBoundaryRow) (hr : row ∈ cert.rows)
    (phys : TwoStarPhysicalRow cert row V s t) :
    (∃ A ∈ phys.growth, ∀ u ∈ A, G.Adj (starCenter s t u.1) u.2) ∨
    (∃ arms ∈ cert.models, ∀ a ∈ arms, G.Adj (starCenter s t (phys.slot a).1) (phys.slot a).2) := by
  refine (exists_realized_row_candidate_of_checkTwoStarDomainCert G hD cert hc row hr phys).imp_right ?_
  rintro ⟨arms,hm,_,ha⟩
  exact ⟨arms,hm,ha⟩

/-- Canonical addresses before relabeling to vertices of the real graph.
Gap offsets are counted from zero. -/
def TwoStarMark.boundaryAddress (len : Nat → Nat) : TwoStarMark → Sum Nat (Nat × Nat)
  | .anchor i => .inl i
  | .first j => .inr (j,0)
  | .last j => .inr (j,len j - 1)
  | .interior j | .consecutive j _ => .inr (j,0)

omit [Fintype V] in
theorem twoStar_boundary_address_inj (cert : TwoStarDomainCert) (mask : Nat)
    (len : Nat → Nat) {x y : TwoStarArm}
    (hx : checkTwoStarPool cert mask x = true) (hy : checkTwoStarPool cert mask y = true)
    (he : (x.1,x.2.boundaryAddress len) = (y.1,y.2.boundaryAddress len)) : x = y := by
  obtain ⟨s,a⟩ := x
  obtain ⟨t,b⟩ := y
  obtain ⟨rfl,hab⟩ := Prod.mk.inj he
  cases a <;> cases b <;> simp_all [checkTwoStarPool, TwoStarMark.boundaryAddress, Bool.and_eq_true]

omit [Fintype V] in
theorem twoStar_boundary_address_no_loop (cert : TwoStarDomainCert) (mask : Nat)
    (len : Nat → Nat) {x : TwoStarArm} (hx : checkTwoStarPool cert mask x = true) :
    x.2.boundaryAddress len ≠ .inl (if x.1 then cert.rightCenter else cert.leftCenter) := by
  obtain ⟨s,a⟩ := x
  cases a <;> simp_all [checkTwoStarPool, TwoStarMark.boundaryAddress, Bool.and_eq_true]

/-- Anchor positions are retained at both ends. The free gap occupies the
additional positions just after the historical cut (lo - 2) / 2. -/
def twoStarAnchorPart (lo : Nat) (p : List V) : List V :=
  let cut := (lo - 2) / 2 + 1
  p.take cut ++ p.drop (cut + (p.length - lo))

def twoStarGapPart (lo : Nat) (p : List V) : List V :=
  (p.drop ((lo - 2) / 2 + 1)).take (p.length - lo)

omit [Fintype V] in
theorem twoStar_split_block_perm (lo : Nat) (p : List V) :
    (twoStarAnchorPart lo p ++ twoStarGapPart lo p).Perm p := by
  let cut := (lo - 2) / 2 + 1
  let len := p.length - lo
  change ((p.take cut ++ p.drop (cut+len)) ++ (p.drop cut).take len).Perm p
  rw [List.append_assoc, ← List.drop_drop]
  exact ((List.perm_append_comm).append_left _).trans (by
    rw [List.take_append_drop, List.take_append_drop])

omit [Fintype V] in
theorem twoStar_anchor_length {lo : Nat} (p : List V) (hlo : 0 < lo) (hlen : lo ≤ p.length) :
    (twoStarAnchorPart lo p).length = lo := by
  have hcut : (lo-2)/2+1 ≤ lo := by omega
  simp only [twoStarAnchorPart, List.length_append, List.length_take, List.length_drop]
  omega

omit [Fintype V] in
theorem twoStar_gap_length {lo : Nat} (p : List V) (hlo : 0 < lo) (hlen : lo ≤ p.length) :
    (twoStarGapPart lo p).length = p.length - lo := by
  have hcut : (lo-2)/2+1 ≤ lo := by omega
  simp only [twoStarGapPart, List.length_take, List.length_drop]
  omega

/-- The zipped lists describe the ordered anchor data and each ordered
internal gap of the physical decomposition. Fixed blocks give empty gaps. -/
def twoStarPartition (lo : List Nat) (blocks : List (List V)) :
    List V × List (List V) :=
  ((lo.zip blocks).flatMap fun (n,p) => twoStarAnchorPart n p,
   (lo.zip blocks).map fun (n,p) => twoStarGapPart n p)

omit [Fintype V] in
theorem twoStarPartition_perm {lo : List Nat} {blocks : List (List V)}
    (hlen : lo.length = blocks.length) :
    ((twoStarPartition lo blocks).1 ++ (twoStarPartition lo blocks).2.flatten).Perm blocks.flatten := by
  induction lo generalizing blocks with
  | nil =>
    cases blocks with
    | nil => simp [twoStarPartition]
    | cons p rest => simp at hlen
  | cons n ns ih =>
    cases blocks with
    | nil => simp at hlen
    | cons p ps =>
      have ht : ns.length = ps.length := by simpa using hlen
      simp only [twoStarPartition,List.zip_cons_cons,List.flatMap_cons,List.map_cons,List.flatten_cons]
      rw [List.append_assoc]
      let A := twoStarAnchorPart n p
      let B := (twoStarPartition ns ps).1
      let C := twoStarGapPart n p
      let D := (twoStarPartition ns ps).2.flatten
      change (A ++ (B ++ (C ++ D))).Perm (p ++ ps.flatten)
      have hmove : (B ++ C).Perm (C ++ B) := List.perm_append_comm
      have hmove' : (A ++ (B ++ (C ++ D))).Perm (A ++ (C ++ (B ++ D))) := by
        simpa only [List.append_assoc] using (hmove.append_right D).append_left A
      exact hmove'.trans (by simpa only [List.append_assoc] using
        (twoStar_split_block_perm n p).append (ih ht))

theorem twoStarPhysicalPartition {G : SimpleGraph V} {H C : List V} {k : Nat}
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) {lo : List Nat}
    (hlen : lo.length = k) :
    let parts := twoStarPartition lo d.blocks
    Disjoint parts.1.toFinset parts.2.flatten.toFinset ∧
    parts.1.toFinset ∪ parts.2.flatten.toFinset = Finset.univ ∧
    parts.1.Nodup ∧ parts.2.flatten.Nodup := by
  dsimp only
  have hperm := twoStarPartition_perm (blocks := d.blocks) (hlen.trans d.count.symm)
  have hnd := List.nodup_append.mp (hperm.nodup_iff.mpr
    (d.flatten_eq.symm ▸ (hH.rotate d.start).1.1))
  refine ⟨Finset.disjoint_left.mpr ?_,?_,hnd.1,hnd.2.1⟩
  · intro x ha hf
    exact hnd.2.2 x (List.mem_toFinset.mp ha) x (List.mem_toFinset.mp hf) rfl
  · ext x
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, ← List.mem_append,
      hperm.mem_iff]
    exact ⟨fun _ => Finset.mem_univ _, fun _ => (d.partition hH).1 x⟩

omit [Fintype V] in
/-- The two free boundary incidences of a consecutive-pair gap. This
statement also covers a one-vertex gap. Its two sides remain different. -/
theorem twoStar_gap_leaves_boundary {m : Nat} (atPos : Fin m → V)
    (hi : Function.Injective atPos) (hm : 0 < m) {rule : GapRule} {side : Bool}
    (hr : rule.weakDirection = some side)
    {A : Finset (StarIncidence V)} (hA : A ∈ gapCandidates rule atPos) :
    (side,atPos ⟨0,hm⟩) ∉ A ∧ (!side,atPos ⟨m-1,by omega⟩) ∉ A := by
  cases rule
  case one s => simp [GapRule.weakDirection] at hr
  case same => simp [GapRule.weakDirection] at hr
  case forward =>
    have hs : side = true := by simpa [GapRule.weakDirection] using hr.symm
    subst side
    change A ∈ Finset.univ.image (fun i : Fin (m-1) =>
      ({(false, atPos ⟨i.val, by omega⟩), (true, atPos ⟨i.val+1, by omega⟩)} :
        Finset (StarIncidence V))) at hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    constructor <;> intro hh
    · simp at hh
      have hval := congrArg (fun i : Fin m => i.val) (hi hh)
      simp only at hval
      omega
    · simp at hh
      have hval := congrArg (fun i : Fin m => i.val) (hi hh)
      simp only at hval
      omega
  case backward =>
    have hs : side = false := by simpa [GapRule.weakDirection] using hr.symm
    subst side
    change A ∈ Finset.univ.image (fun i : Fin (m-1) =>
      ({(true, atPos ⟨i.val, by omega⟩), (false, atPos ⟨i.val+1, by omega⟩)} :
        Finset (StarIncidence V))) at hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    constructor <;> intro hh
    · simp at hh
      have hval := congrArg (fun i : Fin m => i.val) (hi hh)
      simp only at hval
      omega
    · simp at hh
      have hval := congrArg (fun i : Fin m => i.val) (hi hh)
      simp only at hval
      omega

theorem TwoStarDomainCert.fitsLengths_at {cert : TwoStarDomainCert} {lengths : List Nat}
    (h : cert.fitsLengths lengths = true) {i lo n : Nat}
    (hlo : cert.lengthFloor[i]? = some lo) (hn : lengths[i]? = some n) :
    lo ≤ n ∧ (i ∉ cert.freeBlocks → lo = n) := by
  simp only [TwoStarDomainCert.fitsLengths, Bool.and_eq_true, List.all_eq_true] at h
  have hi : ((lo,n),i) ∈ (cert.lengthFloor.zip lengths).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr ⟨hlo,hn⟩)
  have hb := h.2 _ hi
  by_cases hm : i ∈ cert.freeBlocks
  · have he : cert.freeBlocks.contains i = true := List.contains_iff_mem.mpr hm
    simp only [he, ite_true, decide_eq_true_eq] at hb
    exact ⟨hb, fun hh => (hh hm).elim⟩
  · have he : cert.freeBlocks.contains i = false := by
      simpa [List.contains_iff_mem] using hm
    simp only [he, Bool.false_eq_true, ite_false, beq_iff_eq] at hb
    exact ⟨hb.le, fun _ => hb⟩

/-- The physical split has exactly the anchor count declared by the domain.
The remaining vertices are the free interiors. -/
theorem twoStarPhysicalPartition_counts {G : SimpleGraph V} {H C : List V} {k : Nat}
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H)
    (cert : TwoStarDomainCert) (hc : checkTwoStarDomainCert cert = true)
    (hf : cert.fitsLengths (d.blocks.map List.length) = true) :
    let parts := twoStarPartition cert.lengthFloor d.blocks
    parts.1.toFinset.card = cert.anchors ∧
      parts.2.flatten.toFinset.card = Fintype.card V - cert.anchors := by
  dsimp only
  have heq : cert.lengthFloor.length = d.blocks.length := by
    have h := hf
    simp only [TwoStarDomainCert.fitsLengths, Bool.and_eq_true, beq_iff_eq, List.length_map] at h
    exact h.1.symm
  have hlayout := twoStarPhysicalPartition d hH (heq.trans d.count)
  simp only [checkTwoStarDomainCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs,hp⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hc
  have hlen : (twoStarPartition cert.lengthFloor d.blocks).1.length = cert.anchors := by
    unfold twoStarPartition
    dsimp only
    rw [List.length_flatMap]
    have hm :
        ((cert.lengthFloor.zip d.blocks).map fun (n,p) => (twoStarAnchorPart n p).length) =
        (cert.lengthFloor.zip d.blocks).map Prod.fst := by
      apply List.map_congr_left
      intro pair hm
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
      have hz := List.getElem?_zip_eq_some.mp ((List.getElem?_eq_getElem hi).trans (congrArg some he))
      have hn : (d.blocks.map List.length)[i]? = some pair.2.length := by
        rw [List.getElem?_map,hz.2]
        rfl
      have hl : pair.1 ∈ cert.lengthFloor := List.mem_of_getElem? hz.1
      exact twoStar_anchor_length pair.2 (hp _ hl) (cert.fitsLengths_at hf hz.1 hn).1
    rw [hm, List.map_fst_zip heq.le, hs]
  have ha := (List.toFinset_card_of_nodup hlayout.2.2.1).trans hlen
  have hcard := congrArg Finset.card hlayout.2.1
  rw [Finset.card_union_of_disjoint hlayout.1, Finset.card_univ, ha] at hcard
  exact ⟨ha, by omega⟩

omit [Fintype V] in
theorem gapCandidate_incidence_in_gap {m : Nat} {atPos : Fin m → V} {rule : GapRule}
    {A : Finset (StarIncidence V)} (hA : A ∈ gapCandidates rule atPos)
    {u : StarIncidence V} (hu : u ∈ A) : u.2 ∈ Set.range atPos := by
  cases rule
  case one side =>
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.mem_singleton.mp hu]
    exact ⟨i,rfl⟩
  all_goals
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_insert.mp hu with he | he
    · rw [he]
      exact ⟨_,rfl⟩
    · rw [Finset.mem_singleton.mp he]
      exact ⟨_,rfl⟩

omit [Fintype V] in
/-- A growth incidence cannot land on an anchor or on a vertex of another
gap, regardless of the types of the two gaps. -/
theorem gapCandidates_separate_of_disjoint {m : Nat} {atPos : Fin m → V}
    {rule : GapRule} {A : Finset (StarIncidence V)} (hA : A ∈ gapCandidates rule atPos)
    {other : Set V} (hdis : Disjoint (Set.range atPos) other)
    {side : Bool} {v : V} (hv : v ∈ other) : (side,v) ∉ A := by
  intro hm
  exact Set.disjoint_left.mp hdis (gapCandidate_incidence_in_gap hA hm) hv

private theorem exists_mask_of_bits (bits : List Bool) :
    ∃ mask, mask < 2 ^ bits.length ∧
      ∀ i (hi : i < bits.length), mask.testBit i = bits[i] := by
  induction bits with
  | nil => exact ⟨0,by decide,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | cons b bits ih =>
    obtain ⟨m,hm,hbits⟩ := ih
    let mask := m*2 + b.toNat
    have hbit : b.toNat < 2 := by cases b <;> decide
    refine ⟨mask, ?_, ?_⟩
    · rw [List.length_cons,pow_succ]
      dsimp only [mask]
      omega
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.testBit_zero]
        change decide ((m*2+b.toNat)%2=1) = b
        rw [show (m*2+b.toNat)%2=b.toNat by omega]
        cases b <;> decide
      | succ j =>
        rw [Nat.testBit_succ]
        have hd : mask / 2 = m := by dsimp only [mask]; omega
        rw [hd]
        exact hbits j (by simpa using hi)

/-- Select the checked row for the observed occupancies, in weak-gap order.
Each bit of that row equals the corresponding observed occupancy. -/
theorem checkTwoStarDomainCert_occupancy_row (cert : TwoStarDomainCert)
    (hc : checkTwoStarDomainCert cert = true) (bits : List Bool)
    (hlen : bits.length = (cert.growth.filterMap GapRule.weakDirection).length) :
    ∃ row ∈ cert.rows, checkTwoStarRow cert row = true ∧
      ∀ i (hi : i < bits.length), row.mask.testBit i = bits[i] := by
  obtain ⟨mask,hm,hbits⟩ := exists_mask_of_bits bits
  obtain ⟨row,hr,he,hv⟩ := checkTwoStarDomainCert_row cert hc (hlen ▸ hm)
  exact ⟨row,hr,hv,by simpa only [he] using hbits⟩

/-- The free gaps in the order of the domain's growth rules. -/
def twoStarDomainGaps (cert : TwoStarDomainCert) (blocks : List (List V)) : List (List V) :=
  cert.freeBlocks.map fun i => ((twoStarPartition cert.lengthFloor blocks).2[i]?).getD []

/-- The gaps used by the growth rules account for every free vertex of the
physical partition, in the numbering declared by the domain. -/
theorem twoStarDomainGaps_cover {G : SimpleGraph V} {H C : List V} {k : Nat}
    (d : BlockDecomp G H C k) (cert : TwoStarDomainCert)
    (hc : checkTwoStarDomainCert cert = true)
    (hf : cert.fitsLengths (d.blocks.map List.length) = true) :
    (twoStarDomainGaps cert d.blocks).length = cert.growth.length ∧
      (twoStarDomainGaps cert d.blocks).flatten.toFinset =
        (twoStarPartition cert.lengthFloor d.blocks).2.flatten.toFinset := by
  simp only [checkTwoStarDomainCert,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,hpos⟩,_⟩,hcount⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hc
  refine ⟨by simpa only [twoStarDomainGaps,List.length_map] using hcount,?_⟩
  ext v
  simp only [List.mem_toFinset,List.mem_flatten,twoStarDomainGaps,List.mem_map]
  constructor
  · rintro ⟨gap,⟨i,_,rfl⟩,hv⟩
    cases he : (twoStarPartition cert.lengthFloor d.blocks).2[i]? with
    | none => simp [he] at hv
    | some p => exact ⟨p,List.mem_of_getElem? he,by simpa [he] using hv⟩
  · rintro ⟨gap,hm,hv⟩
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    have hgap : (twoStarPartition cert.lengthFloor d.blocks).2[i]? = some gap :=
      (List.getElem?_eq_getElem hi).trans (congrArg some he)
    have hi' : i < (cert.lengthFloor.zip d.blocks).length := by
      simpa only [twoStarPartition,List.length_map] using hi
    let pair := (cert.lengthFloor.zip d.blocks)[i]
    have hpair := List.getElem?_zip_eq_some.mp (List.getElem?_eq_getElem hi')
    have hgl : gap = twoStarGapPart pair.1 pair.2 := by
      have heq := hgap
      simp only [twoStarPartition,List.getElem?_map,List.getElem?_eq_getElem hi',
        Option.map_some,Option.some.injEq] at heq
      exact heq.symm
    have hblocks : (d.blocks.map List.length)[i]? = some pair.2.length := by
      rw [List.getElem?_map,hpair.2]
      rfl
    have hfree : i ∈ cert.freeBlocks := by
      by_contra h
      have heq := (cert.fitsLengths_at hf hpair.1 hblocks).2 h
      have hp := hpos _ (List.mem_of_getElem? hpair.1)
      have hzero := twoStar_gap_length pair.2 hp heq.le
      have hE : gap = [] := List.length_eq_zero_iff.mp (by
        rw [hgl,hzero,heq,Nat.sub_self])
      simp [hE] at hv
    exact ⟨gap,⟨i,hfree,by simp [hgap]⟩,hv⟩

/-- The occupancy bits of the physical gaps, with a bit only for each gap
whose growth rule uses consecutive vertices. -/
def twoStarOccupancy (growth : List GapRule) (gaps : List (List V)) : List Bool :=
  (growth.zip gaps).filterMap fun (rule,gap) => rule.weakDirection.map (fun _ => !gap.isEmpty)

omit [Fintype V] in
private theorem twoStarOccupancy_length {growth : List GapRule} {gaps : List (List V)}
    (h : growth.length = gaps.length) :
    (twoStarOccupancy growth gaps).length = (growth.filterMap GapRule.weakDirection).length := by
  induction growth generalizing gaps with
  | nil => simp [twoStarOccupancy]
  | cons rule tail ih =>
    cases gaps with
    | nil => simp at h
    | cons gap gaps =>
      have he : tail.length = gaps.length := by simpa using h
      have hh := ih he
      cases rule <;> simp [twoStarOccupancy,List.filterMap_cons,GapRule.weakDirection] at hh ⊢ <;> omega

/-- A concrete decomposition in the domain determines an audited occupancy
row, without any assumption on which of its free gaps are nonempty. -/
theorem twoStarPhysicalOccupancy_row {G : SimpleGraph V} {H C : List V} {k : Nat}
    (d : BlockDecomp G H C k) (cert : TwoStarDomainCert)
    (hc : checkTwoStarDomainCert cert = true)
    (hf : cert.fitsLengths (d.blocks.map List.length) = true) :
    let bits := twoStarOccupancy cert.growth (twoStarDomainGaps cert d.blocks)
    ∃ row ∈ cert.rows, checkTwoStarRow cert row = true ∧
      ∀ i (hi : i < bits.length), row.mask.testBit i = bits[i] :=
  checkTwoStarDomainCert_occupancy_row cert hc _
    (twoStarOccupancy_length (twoStarDomainGaps_cover d cert hc hf).1.symm)

omit [Fintype V] in
private theorem nodup_flatten_select_gaps {gaps : List (List V)} (hg : gaps.flatten.Nodup)
    {indices : List Nat} (hi : indices.Nodup) :
    (indices.map fun i => gaps[i]?.getD []).flatten.Nodup := by
  obtain ⟨hpaths,hdisjoint⟩ := List.nodup_flatten.mp hg
  apply List.nodup_flatten.mpr
  constructor
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    cases h : gaps[i]? with
    | none => simp
    | some q => simpa [h] using hpaths q (List.mem_of_getElem? h)
  · rw [List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp hi).imp
    intro i j hne
    cases h₁ : gaps[i]? with
    | none => simp
    | some p =>
      cases h₂ : gaps[j]? with
      | none => simp
      | some q =>
        obtain ⟨hi,hei⟩ := List.getElem?_eq_some_iff.mp h₁
        obtain ⟨hj,hej⟩ := List.getElem?_eq_some_iff.mp h₂
        have hh : List.Disjoint p q := by
          by_cases h : i < j
          · simpa only [hei,hej] using hdisjoint.rel_getElem_of_lt hi hj h
          · have hh : j < i := by omega
            simpa only [hei,hej] using (hdisjoint.rel_getElem_of_lt hj hi hh).symm
        simpa only [h₁,h₂,Option.getD_some] using hh

/-- Flattening the selected gaps and adjoining the anchors lists each
physical vertex once. -/
theorem twoStarDomainLayout_nodup {G : SimpleGraph V} {H C : List V} {k : Nat}
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) (cert : TwoStarDomainCert)
    (hc : checkTwoStarDomainCert cert = true)
    (hf : cert.fitsLengths (d.blocks.map List.length) = true) :
    let anchors := (twoStarPartition cert.lengthFloor d.blocks).1
    let gaps := twoStarDomainGaps cert d.blocks
    (anchors ++ gaps.flatten).Nodup ∧ (anchors ++ gaps.flatten).toFinset = Finset.univ := by
  dsimp only
  have hl := hf
  simp only [TwoStarDomainCert.fitsLengths,Bool.and_eq_true,beq_iff_eq,List.length_map] at hl
  have hpart := twoStarPhysicalPartition d hH (hl.1.symm.trans d.count)
  obtain ⟨_, hcover⟩ := twoStarDomainGaps_cover d cert hc hf
  simp only [checkTwoStarDomainCert,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,hnd⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hc
  constructor
  · apply List.nodup_append.mpr
    refine ⟨hpart.2.2.1,nodup_flatten_select_gaps hpart.2.2.2 hnd, ?_⟩
    intro a ha b hb he
    subst b
    have hb' := List.mem_toFinset.mpr hb
    rw [hcover] at hb'
    exact Finset.disjoint_left.mp hpart.1 (List.mem_toFinset.mpr ha) hb'
  · rw [List.toFinset_append,hcover]
    exact hpart.2.1

omit [Fintype V] in
private theorem gapCandidate_shape {m : Nat} {atPos : Fin m → V} {rule : GapRule}
    {A : Finset (StarIncidence V)} (hA : A ∈ gapCandidates rule atPos) :
    A.Nonempty ∧ A.card ≤ 2 := by
  cases rule
  case one side =>
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    simp
  all_goals
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨⟨_,Finset.mem_insert_self _ _⟩, (Finset.card_insert_le _ _).trans (by simp)⟩

omit [Fintype V] in
private theorem twoStarOccupancy_debit {growth : List GapRule} {gaps : List (List V)}
    (hlen : growth.length = gaps.length) :
    (twoStarOccupancy growth gaps).count true =
      ((growth.zip gaps).map fun (rule,gap) => gapDebit rule gap.length).sum := by
  induction growth generalizing gaps with
  | nil => simp [twoStarOccupancy]
  | cons rule tail ih =>
    cases gaps with
    | nil => simp at hlen
    | cons gap rest =>
      have he : tail.length = rest.length := by simpa using hlen
      have h := ih he
      have hcons : twoStarOccupancy (rule :: tail) (gap :: rest) =
          match rule.weakDirection with
          | none => twoStarOccupancy tail rest
          | some _ => (!gap.isEmpty) :: twoStarOccupancy tail rest := by
        unfold twoStarOccupancy
        rw [List.zip_cons_cons,List.filterMap_cons]
        cases he : rule.weakDirection <;> simp [he]
      rw [hcons,List.zip_cons_cons,List.map_cons,List.sum_cons]
      cases rule <;> cases gap <;>
        simp [GapRule.weakDirection,gapDebit,h] <;> omega

omit [Fintype V] in
private theorem gap_vertex_mem {spec : List (GapRule × List V)} (i : Fin spec.length)
    (j : Fin (spec[i.val].2.length)) : spec[i.val].2[j.val] ∈ (spec.map Prod.snd).flatten := by
  exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,List.getElem_mem i.isLt,rfl⟩,List.getElem_mem j.isLt⟩

omit [Fintype V] in
private theorem distinct_gap_labels {spec : List (GapRule × List V)}
    (hnd : (spec.map Prod.snd).flatten.Nodup) {i j : Fin spec.length} (hne : i ≠ j)
    (u : Fin spec[i.val].2.length) (v : Fin spec[j.val].2.length) :
    spec[i.val].2[u.val] ≠ spec[j.val].2[v.val] := by
  have hp := (List.nodup_flatten.mp hnd).2
  have hi : i.val < (spec.map Prod.snd).length := by simp
  have hj : j.val < (spec.map Prod.snd).length := by simp
  have hd : List.Disjoint spec[i.val].2 spec[j.val].2 := by
    by_cases h : i.val < j.val
    · simpa using hp.rel_getElem_of_lt hi hj h
    · have hh : j.val < i.val := by
        have hn : i.val ≠ j.val := fun he => hne (Fin.ext he)
        omega
      simpa using (hp.rel_getElem_of_lt hj hi hh).symm
  intro he
  exact hd (List.getElem_mem u.isLt) (he.symm ▸ List.getElem_mem v.isLt)

omit [Fintype V] in
private theorem sum_fin_list {α : Type*} (spec : List α) (f : α → Nat) :
    (∑ i : Fin spec.length, f spec[i.val]) = (spec.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

def twoStarCreditFamily (spec : List (GapRule × List V)) (i : Fin spec.length) :
    Finset (Finset (StarIncidence V)) :=
  gapCandidates spec[i.val].1 (fun j : Fin spec[i.val].2.length => spec[i.val].2[j.val])

def twoStarCredits (spec : List (GapRule × List V)) : Finset (Finset (StarIncidence V)) :=
  Finset.univ.biUnion (twoStarCreditFamily spec)

omit [Fintype V] in
/-- Assemble all growth credits from the physical lists of the gaps.
The debit is the number of occupied weak gaps. -/
theorem twoStarPhysicalGrowth {growth : List GapRule} {gaps : List (List V)}
    (hlen : growth.length = gaps.length) (hnd : gaps.flatten.Nodup) :
    let credits := twoStarCredits (growth.zip gaps)
    credits.card + (twoStarOccupancy growth gaps).count true = gaps.flatten.length ∧
      (∀ A ∈ credits, A.Nonempty ∧ A.card ≤ 2 ∧ ∀ u ∈ A, u.2 ∈ gaps.flatten) ∧
      (∀ A ∈ credits, ∀ B ∈ credits, A ≠ B → Disjoint A B) := by
  let spec := growth.zip gaps
  let len (i : Fin spec.length) := spec[i.val].2.length
  let kind (i : Fin spec.length) := spec[i.val].1
  let atPos (i : Fin spec.length) (j : Fin (len i)) := spec[i.val].2[j.val]
  let family (i : Fin spec.length) := gapCandidates (kind i) (atPos i)
  have hsnd : spec.map Prod.snd = gaps := List.map_snd_zip hlen.ge
  have hnd' : (spec.map Prod.snd).flatten.Nodup := hsnd.symm ▸ hnd
  have hinj (i : Fin spec.length) : Function.Injective (atPos i) := by
    intro j l he
    have hmem : spec[i.val].2 ∈ spec.map Prod.snd := List.mem_map.mpr ⟨_,List.getElem_mem i.isLt,rfl⟩
    have hpath := (List.nodup_flatten.mp hnd').1 _ hmem
    exact Fin.ext ((List.Nodup.getElem_inj_iff hpath).mp he)
  have hsep {i j : Fin spec.length} (hne : i ≠ j)
      {A B : Finset (StarIncidence V)} (ha : A ∈ family i) (hb : B ∈ family j) :
      Disjoint A B := by
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨x,hx⟩ := gapCandidate_incidence_in_gap ha hu
    obtain ⟨y,hy⟩ := gapCandidate_incidence_in_gap hb hv
    exact distinct_gap_labels hnd' hne x y (hx.trans hy.symm)
  have hdis : ((Finset.univ : Finset (Fin spec.length)) : Set (Fin spec.length)).PairwiseDisjoint family := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr fun A ha hb => ?_
    exact (Finset.disjoint_left.mp (hsep hne ha hb))
      (gapCandidate_shape ha).1.choose_spec (gapCandidate_shape ha).1.choose_spec
  change (Finset.univ.biUnion family).card + _ = _ ∧
    (∀ A ∈ Finset.univ.biUnion family, _) ∧ (∀ A ∈ Finset.univ.biUnion family, _)
  refine ⟨?_,?_,?_⟩
  · have h := gapCandidates_total Finset.univ len kind atPos hinj hdis
    change (Finset.univ.biUnion family).card +
      (∑ i : Fin spec.length, gapDebit spec[i.val].1 spec[i.val].2.length) =
        ∑ i : Fin spec.length, spec[i.val].2.length at h
    have hlength : (spec.map fun p => p.2.length).sum = gaps.flatten.length := by
      simp only [List.length_flatten,← hsnd,List.map_map,Function.comp_def]
    rw [sum_fin_list spec (fun p => gapDebit p.1 p.2.length),
      sum_fin_list spec (fun p => p.2.length),hlength] at h
    rw [twoStarOccupancy_debit hlen]
    exact h
  · intro A hA
    obtain ⟨i,_,ha⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨hne,hcard⟩ := gapCandidate_shape ha
    refine ⟨hne,hcard,fun u hu => ?_⟩
    obtain ⟨x,hx⟩ := gapCandidate_incidence_in_gap ha hu
    rw [← hx, ← hsnd]
    exact gap_vertex_mem i x
  · intro A hA B hB hne
    obtain ⟨i,_,ha⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨j,_,hb⟩ := Finset.mem_biUnion.mp hB
    by_cases heq : i = j
    · subst j
      exact gapCandidates_disjoint (kind i) (atPos i) (hinj i) ha hb hne
    · exact hsep heq ha hb

def twoStarWeakPairs (growth : List GapRule) (gaps : List (List V)) :
    List (Bool × List V) :=
  (growth.zip gaps).filterMap fun (rule,gap) => rule.weakDirection.map fun side => (side,gap)

omit [Fintype V] in
private theorem twoStarWeakPairs_cons (r : GapRule) (rs : List GapRule)
    (g : List V) (gs : List (List V)) :
    twoStarWeakPairs (r::rs) (g::gs) =
      match r.weakDirection with
      | none => twoStarWeakPairs rs gs
      | some side => (side,g) :: twoStarWeakPairs rs gs := by
  unfold twoStarWeakPairs
  rw [List.zip_cons_cons,List.filterMap_cons]
  cases he : r.weakDirection <;> simp [he]

omit [Fintype V] in
private theorem twoStarWeakPairs_dirs {growth : List GapRule} {gaps : List (List V)}
    (he : growth.length = gaps.length) :
    (twoStarWeakPairs growth gaps).map Prod.fst = growth.filterMap GapRule.weakDirection := by
  induction growth generalizing gaps with
  | nil => simp [twoStarWeakPairs]
  | cons r rs ih =>
    cases gaps with
    | nil => simp at he
    | cons g gs =>
      have ht : rs.length = gs.length := by simpa using he
      rw [twoStarWeakPairs_cons,List.filterMap_cons]
      cases he : r.weakDirection <;> simp [ih ht]

omit [Fintype V] in
private theorem twoStarWeakPairs_occupancy {growth : List GapRule} {gaps : List (List V)} :
    (twoStarWeakPairs growth gaps).map (fun p => !p.2.isEmpty) = twoStarOccupancy growth gaps := by
  induction growth generalizing gaps with
  | nil => simp [twoStarWeakPairs,twoStarOccupancy]
  | cons r rs ih =>
    cases gaps with
    | nil => simp [twoStarWeakPairs,twoStarOccupancy]
    | cons g gs =>
      rw [twoStarWeakPairs_cons]
      simp only [twoStarOccupancy,List.zip_cons_cons,List.filterMap_cons]
      cases r.weakDirection <;> simp [ih,twoStarOccupancy]

omit [Fintype V] in
private theorem twoStarWeakPairs_sublist {growth : List GapRule} {gaps : List (List V)} :
    List.Sublist ((twoStarWeakPairs growth gaps).map Prod.snd) gaps := by
  induction growth generalizing gaps with
  | nil => simp [twoStarWeakPairs]
  | cons r rs ih =>
    cases gaps with
    | nil => simp [twoStarWeakPairs]
    | cons g gs =>
      rw [twoStarWeakPairs_cons]
      cases r.weakDirection
      · exact (ih (gaps := gs)).cons _
      · exact (ih (gaps := gs)).cons_cons _

omit [Fintype V] in
private theorem twoStarWeakPairs_mem {growth : List GapRule} {gaps : List (List V)}
    {side : Bool} {gap : List V} (h : (side,gap) ∈ twoStarWeakPairs growth gaps) :
    ∃ rule, (rule,gap) ∈ growth.zip gaps ∧ rule.weakDirection = some side := by
  obtain ⟨⟨rule,gap'⟩,hm,hh⟩ := List.mem_filterMap.mp h
  cases he : rule.weakDirection with
  | none => simp [he] at hh
  | some side' =>
    have heq : (side',gap') = (side,gap) := by simpa [he] using hh
    obtain ⟨heSide,heGap⟩ := Prod.mk.inj heq
    subst side' gap'
    exact ⟨rule,hm,he⟩

def twoStarLookup (anchors : List V) (gaps : List (List V)) :
    Sum Nat (Nat × Nat) → Option V
  | .inl i => anchors[i]?
  | .inr (j,i) => gaps[j]?.bind fun gap => gap[i]?

/-- Resolve the address against the actual ordered anchors and weak gaps. -/
def twoStarBoundaryLookup (anchors : List V) (weak : List (Bool × List V))
    (mark : TwoStarMark) : Option V :=
  twoStarLookup anchors (weak.map Prod.snd)
    (mark.boundaryAddress fun i => (weak[i]?.map fun p => p.2.length).getD 0)

omit [Fintype V] in
private theorem getElem?_eq_of_nodup {xs : List V} (hn : xs.Nodup) {i j : Nat} {v : V}
    (hi : xs[i]? = some v) (hj : xs[j]? = some v) : i = j := by
  obtain ⟨hi,hx⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj,hy⟩ := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj_iff hn).mp (hx.trans hy.symm)

omit [Fintype V] in
private theorem twoStarLookup_inj {anchors : List V} {gaps : List (List V)}
    (hn : (anchors ++ gaps.flatten).Nodup) {u v : Sum Nat (Nat × Nat)} {x : V}
    (hu : twoStarLookup anchors gaps u = some x) (hv : twoStarLookup anchors gaps v = some x) :
    u = v := by
  obtain ⟨ha,hg,hd⟩ := List.nodup_append.mp hn
  have lookup_gap {p : Nat × Nat} (he : twoStarLookup anchors gaps (.inr p) = some x) :
      ∃ gap, gaps[p.1]? = some gap ∧ gap[p.2]? = some x := by
    cases hh : gaps[p.1]? with
    | none => simp [twoStarLookup,hh] at he
    | some gap => exact ⟨gap,rfl,by simpa [twoStarLookup,hh] using he⟩
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      exact congrArg Sum.inl (getElem?_eq_of_nodup ha hu hv)
    | inr p =>
      obtain ⟨gap,hgap,hx⟩ := lookup_gap hv
      exact (hd x (List.mem_of_getElem? hu) x
        (List.mem_flatten.mpr ⟨gap,List.mem_of_getElem? hgap,List.mem_of_getElem? hx⟩) rfl).elim
  | inr p =>
    obtain ⟨gp,hp,hxp⟩ := lookup_gap hu
    cases v with
    | inl j =>
      exact (hd x (List.mem_of_getElem? hv) x
        (List.mem_flatten.mpr ⟨gp,List.mem_of_getElem? hp,List.mem_of_getElem? hxp⟩) rfl).elim
    | inr q =>
      obtain ⟨gq,hq,hxq⟩ := lookup_gap hv
      have hl : p.1 = q.1 := by
        obtain ⟨hi,hei⟩ := List.getElem?_eq_some_iff.mp hp
        obtain ⟨hj,hej⟩ := List.getElem?_eq_some_iff.mp hq
        have hpair := (List.nodup_flatten.mp hg).2
        by_contra hne
        have hdis : List.Disjoint gp gq := by
          by_cases ht : p.1 < q.1
          · simpa only [hei,hej] using hpair.rel_getElem_of_lt hi hj ht
          · have ht' : q.1 < p.1 := by omega
            simpa only [hei,hej] using (hpair.rel_getElem_of_lt hj hi ht').symm
        exact hdis (List.mem_of_getElem? hxp) (List.mem_of_getElem? hxq)
      have he : gp = gq := by rw [hl] at hp; exact Option.some.inj (hp.symm.trans hq)
      have hN := (List.nodup_flatten.mp hg).1 gp (List.mem_of_getElem? hp)
      exact congrArg Sum.inr (Prod.ext hl (getElem?_eq_of_nodup hN hxp (he.symm ▸ hxq)))

omit [Fintype V] in
private theorem twoStarLookup_pool (cert : TwoStarDomainCert) (mask : Nat)
    {anchors : List V} {entries : List (Bool × List V)}
    (ha : anchors.length = cert.anchors)
    (he : entries.map Prod.fst = cert.growth.filterMap GapRule.weakDirection)
    (hm : ∀ i (hi : i < entries.length), mask.testBit i = !entries[i].2.isEmpty)
    (arm : TwoStarArm) (h : checkTwoStarPool cert mask arm = true) :
    ∃ v, twoStarLookup anchors (entries.map Prod.snd)
      (arm.2.boundaryAddress fun j => ((entries[j]?.map fun p => p.2.length).getD 0)) = some v := by
  obtain ⟨side,mark⟩ := arm
  have located (i : Nat) (h : mask.testBit i = true)
      (hi : (cert.growth.filterMap GapRule.weakDirection)[i]?.isSome = true) :
      ∃ entry, entries[i]? = some entry ∧ 0 < entry.2.length := by
    have hidx : i < entries.length := by
      rw [← he] at hi
      simpa using hi
    refine ⟨entries[i], List.getElem?_eq_getElem hidx, ?_⟩
    have hnonempty := (hm i hidx).symm.trans h
    cases hx : entries[i].2 <;> simp_all
  cases mark with
  | anchor i =>
    simp only [checkTwoStarPool,decide_eq_true_eq] at h
    have hi : i < anchors.length := ha.symm ▸ h.1
    exact ⟨anchors[i],List.getElem?_eq_getElem hi⟩
  | first i =>
    simp only [checkTwoStarPool,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨entry,hp,hl⟩ := located i h.1 (by simp [h.2])
    refine ⟨entry.2[0],?_⟩
    simp only [twoStarLookup,TwoStarMark.boundaryAddress,List.getElem?_map,hp,
      Option.map_some,Option.bind_some,List.getElem?_eq_getElem hl]
  | last i =>
    simp only [checkTwoStarPool,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨entry,hp,hl⟩ := located i h.1 (by simp [h.2])
    have hi : entry.2.length-1 < entry.2.length := by omega
    refine ⟨entry.2[entry.2.length-1],?_⟩
    simp only [twoStarLookup,TwoStarMark.boundaryAddress,List.getElem?_map,hp,
      Option.map_some,Option.bind_some,Option.getD_some,List.getElem?_eq_getElem hi]
  | interior _ => simp [checkTwoStarPool] at h
  | consecutive _ _ => simp [checkTwoStarPool] at h

omit [Fintype V] in
private theorem twoStar_credit_weak_ends {growth : List GapRule} {gaps : List (List V)}
    (hlen : growth.length = gaps.length) (hn : gaps.flatten.Nodup)
    {side : Bool} {gap : List V}
    (hw : (side,gap) ∈ twoStarWeakPairs growth gaps) (hpos : 0 < gap.length)
    {A : Finset (StarIncidence V)} (ha : A ∈ twoStarCredits (growth.zip gaps)) :
    (side,gap[0]'hpos) ∉ A ∧ (!side,gap[gap.length-1]'(by omega)) ∉ A := by
  let spec := growth.zip gaps
  have hnd : (spec.map Prod.snd).flatten.Nodup := by
    rw [show spec.map Prod.snd = gaps from List.map_snd_zip hlen.ge]
    exact hn
  obtain ⟨rule,hr,hs⟩ := twoStarWeakPairs_mem hw
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hr
  let j' : Fin spec.length := ⟨j,hj⟩
  have he' : spec[j'.val] = (rule,gap) := he
  have hrule : spec[j'.val].1 = rule := congrArg Prod.fst he'
  have hgap : spec[j'.val].2 = gap := congrArg Prod.snd he'
  subst rule gap
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
  by_cases hEq : i = j'
  · subst i
    have hI : Function.Injective (fun u : Fin (spec[j'.val].2.length) =>
        spec[j'.val].2[u.val]) := by
      intro u v huv
      have hmem : spec[j'.val].2 ∈ spec.map Prod.snd :=
        List.mem_map.mpr ⟨_,List.getElem_mem j'.isLt,rfl⟩
      exact Fin.ext ((List.Nodup.getElem_inj_iff ((List.nodup_flatten.mp hnd).1 _ hmem)).mp huv)
    exact twoStar_gap_leaves_boundary _ hI hpos hs hi
  · have hex (b : Bool) (idx : Fin spec[j'.val].2.length) :
        (b,spec[j'.val].2[idx.val]) ∉ A := by
      intro hm
      obtain ⟨u,hu⟩ := gapCandidate_incidence_in_gap hi hm
      exact distinct_gap_labels hnd hEq u idx hu
    exact ⟨hex side ⟨0,hpos⟩,hex (!side) ⟨_,by omega⟩⟩

/-- A fitting decomposition realizes the checked occupancy row using the
physical anchor vertices and the ordered vertices of its free gaps. -/
theorem exists_twoStarPhysicalRow_with_layout
    {G : SimpleGraph V} {H C : List V} {k : Nat} (d : BlockDecomp G H C k)
    (hH : IsHamCycle G H) (cert : TwoStarDomainCert) (hc : checkTwoStarDomainCert cert = true)
    (hf : cert.fitsLengths (d.blocks.map List.length) = true) :
    let anchors := (twoStarPartition cert.lengthFloor d.blocks).1
    let gaps := twoStarDomainGaps cert d.blocks
    ∃ row ∈ cert.rows, ∃ (s t : V) (phys : TwoStarPhysicalRow cert row V s t),
      phys.growth = twoStarCredits (cert.growth.zip gaps) ∧
      anchors[cert.leftCenter]? = some s ∧ anchors[cert.rightCenter]? = some t ∧
      ∀ a, checkTwoStarPool cert row.mask a = true →
        (phys.slot a).1 = a.1 ∧
        twoStarBoundaryLookup anchors (twoStarWeakPairs cert.growth gaps) a.2 = some (phys.slot a).2 := by
  let anchors := (twoStarPartition cert.lengthFloor d.blocks).1
  let gaps := twoStarDomainGaps cert d.blocks
  let weak := twoStarWeakPairs cert.growth gaps
  let bits := twoStarOccupancy cert.growth gaps
  let credits := twoStarCredits (cert.growth.zip gaps)
  obtain ⟨hnd,hall⟩ := twoStarDomainLayout_nodup d hH cert hc hf
  obtain ⟨hna,hng,hdis⟩ := List.nodup_append.mp hnd
  have hlen : cert.growth.length = gaps.length := (twoStarDomainGaps_cover d cert hc hf).1.symm
  have hAcard := (twoStarPhysicalPartition_counts d hH cert hc hf).1
  have hA : anchors.length = cert.anchors := (List.toFinset_card_of_nodup hna).symm.trans hAcard
  have hg := twoStarPhysicalGrowth hlen hng
  obtain ⟨row,hr,_,hmask⟩ := twoStarPhysicalOccupancy_row d cert hc hf
  have hdirs : weak.map Prod.fst = cert.growth.filterMap GapRule.weakDirection :=
    twoStarWeakPairs_dirs hlen
  have hwlen : weak.length = (cert.growth.filterMap GapRule.weakDirection).length := by
    simpa only [List.length_map] using congrArg List.length hdirs
  have hWmap : weak.map (fun p => !p.2.isEmpty) = bits := twoStarWeakPairs_occupancy
  have hwbits : weak.length = bits.length := by
    simpa only [List.length_map] using congrArg List.length hWmap
  have hwMask (i : Nat) (hi : i < weak.length) : row.mask.testBit i = !weak[i].2.isEmpty := by
    have hi' : i < bits.length := hwbits ▸ hi
    have he := congrArg (fun l : List Bool => l[i]?) hWmap
    rw [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
      List.getElem?_eq_getElem hi'] at he
    exact (hmask i hi').trans (Option.some.inj he.symm)
  have hweaknd : (anchors ++ (weak.map Prod.snd).flatten).Nodup := by
    have hsub : List.Sublist (weak.map Prod.snd).flatten gaps.flatten :=
      (twoStarWeakPairs_sublist (growth := cert.growth) (gaps := gaps)).flatten
    exact (hsub.append_left anchors).nodup hnd
  have hc' := hc
  simp only [checkTwoStarDomainCert,Bool.and_eq_true,decide_eq_true_eq] at hc'
  obtain ⟨hs,ht,hst⟩ := hc'.1.1.1.2
  have hs' : cert.leftCenter < anchors.length := hA.symm ▸ hs
  have ht' : cert.rightCenter < anchors.length := hA.symm ▸ ht
  let s := anchors[cert.leftCenter]
  let t := anchors[cert.rightCenter]
  have hsMem : s ∈ anchors := List.getElem_mem hs'
  have htMem : t ∈ anchors := List.getElem_mem ht'
  have hne : s ≠ t := fun he => hst ((List.Nodup.getElem_inj_iff hna).mp he)
  let len (j : Nat) := (weak[j]?.map fun p => p.2.length).getD 0
  let slot (a : TwoStarArm) : StarIncidence V :=
    (a.1,(twoStarLookup anchors (weak.map Prod.snd) (a.2.boundaryAddress len)).getD s)
  have hslot (a : TwoStarArm) (ha : checkTwoStarPool cert row.mask a = true) :
      twoStarLookup anchors (weak.map Prod.snd) (a.2.boundaryAddress len) = some (slot a).2 := by
    obtain ⟨v,hv⟩ := twoStarLookup_pool cert row.mask hA hdirs hwMask a ha
    change twoStarLookup anchors _ (a.2.boundaryAddress len) = some v at hv
    simp [slot,hv]
  have hnum : ((List.range (cert.growth.filterMap GapRule.weakDirection).length).filter
      row.mask.testBit).length = bits.count true := by
    have hm : (List.range bits.length).map row.mask.testBit = bits := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simpa only [List.getElem_map,List.getElem_range] using hmask i hj
    rw [← hwlen,hwbits]
    have he : ((· == true) ∘ row.mask.testBit) = row.mask.testBit := by
      funext i
      change (row.mask.testBit i == true) = row.mask.testBit i
      cases row.mask.testBit i <;> rfl
    symm
    calc
      bits.count true = ((List.range bits.length).map row.mask.testBit).count true :=
        congrArg (List.count true) hm.symm
      _ = _ := by rw [List.count_eq_countP,List.countP_map,he,List.countP_eq_length_filter]
  have hsum : credits.card + bits.count true = gaps.flatten.toFinset.card :=
    hg.1.trans (List.toFinset_card_of_nodup hng).symm
  refine ⟨row,hr,s,t,{
    anchors := anchors.toFinset
    free := gaps.flatten.toFinset
    partition := ⟨?_, ?_⟩
    centers := ⟨List.mem_toFinset.mpr hsMem,List.mem_toFinset.mpr htMem,hne⟩
    anchorCount := hAcard
    growth := credits
    occupied_le := by rw [hnum]; omega
    growthCount := by rw [hnum]; omega
    growthShape := fun A ha => ⟨(hg.2.1 A ha).1,(hg.2.1 A ha).2.1⟩
    growthNoLoop := ?_
    growthDisjoint := hg.2.2
    slot := slot
    slotInj := ?_
    slotNoLoop := ?_
    slotSeparate := ?_
  },rfl,List.getElem?_eq_getElem hs',List.getElem?_eq_getElem ht',fun a ha => ⟨rfl,hslot a ha⟩⟩
  · exact Finset.disjoint_left.mpr fun x hx hy =>
      hdis x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
  · simpa only [List.toFinset_append] using hall
  · intro A ha u hu
    have hm := (hg.2.1 A ha).2.2 u hu
    cases hb : u.1
    · exact hdis s hsMem _ hm
    · exact hdis t htMem _ hm
  · intro a b ha hb he
    apply twoStar_boundary_address_inj cert row.mask len ha hb
    refine Prod.ext (congrArg (fun u : StarIncidence V => u.1) he) ?_
    exact twoStarLookup_inj hweaknd (hslot a ha) ((congrArg Prod.snd he).symm ▸ hslot b hb)
  · intro a ha he
    apply twoStar_boundary_address_no_loop cert row.mask len ha
    refine twoStarLookup_inj hweaknd (hslot a ha) ?_
    rw [← he]
    cases h : a.1
    · exact List.getElem?_eq_getElem hs'
    · exact List.getElem?_eq_getElem ht'
  · intro a ha A hAA hm
    have hval := hslot a ha
    obtain ⟨side,mark⟩ := a
    have locate {i : Nat} {dir : Bool} (hDir : (cert.growth.filterMap GapRule.weakDirection)[i]? =
          some dir) (hOcc : row.mask.testBit i = true) :
        ∃ gap, weak[i]? = some (dir,gap) ∧ 0 < gap.length := by
      have hi : i < weak.length := by
        rw [hwlen]
        exact (List.getElem?_eq_some_iff.mp hDir).1
      have he : weak[i].1 = dir := by
        rw [← hdirs, List.getElem?_map,List.getElem?_eq_getElem hi] at hDir
        exact Option.some.inj hDir
      have hp : 0 < weak[i].2.length := by
        have h := (hwMask i hi).symm.trans hOcc
        cases he : weak[i].2 <;> simp_all
      refine ⟨weak[i].2, (List.getElem?_eq_getElem hi).trans ?_, hp⟩
      exact congrArg some (Prod.ext he rfl)
    cases mark with
    | anchor i =>
      change anchors[i]? = some (slot (side,.anchor i)).2 at hval
      exact hdis _ (List.mem_of_getElem? hval) _ ((hg.2.1 A hAA).2.2 _ hm) rfl
    | first i =>
      simp only [checkTwoStarPool,Bool.and_eq_true,beq_iff_eq] at ha
      obtain ⟨gap,he,hpos⟩ := locate ha.2 ha.1
      have hgap := (twoStar_credit_weak_ends hlen hng (List.mem_of_getElem? he) hpos hAA).1
      simp only [twoStarLookup, TwoStarMark.boundaryAddress,List.getElem?_map,he,
        Option.map_some,Option.bind_some,List.getElem?_eq_getElem hpos] at hval
      exact hgap (Option.some.inj hval ▸ hm)
    | last i =>
      simp only [checkTwoStarPool,Bool.and_eq_true,beq_iff_eq] at ha
      obtain ⟨gap,he,hpos⟩ := locate ha.2 ha.1
      have hgap := (twoStar_credit_weak_ends hlen hng (List.mem_of_getElem? he) hpos hAA).2
      have hidx : gap.length-1 < gap.length := by omega
      simp only [twoStarLookup,TwoStarMark.boundaryAddress,List.getElem?_map,len,he,
        Option.map_some,Option.bind_some,Option.getD_some,List.getElem?_eq_getElem hidx] at hval
      cases side <;> exact hgap (Option.some.inj hval ▸ hm)
    | interior _ => simp [checkTwoStarPool] at ha
    | consecutive _ _ => simp [checkTwoStarPool] at ha

theorem exists_twoStarPhysicalRow_of_blockDecomp
    {G : SimpleGraph V} {H C : List V} {k : Nat} (d : BlockDecomp G H C k)
    (hH : IsHamCycle G H) (cert : TwoStarDomainCert) (hc : checkTwoStarDomainCert cert = true)
    (hf : cert.fitsLengths (d.blocks.map List.length) = true) :
    ∃ row ∈ cert.rows, ∃ (s t : V) (phys : TwoStarPhysicalRow cert row V s t),
      phys.growth = twoStarCredits (cert.growth.zip (twoStarDomainGaps cert d.blocks)) := by
  obtain ⟨row,hr,s,t,phys,hg,_,_,_⟩ := exists_twoStarPhysicalRow_with_layout d hH cert hc hf
  exact ⟨row,hr,s,t,phys,hg⟩

private theorem checked_growth_model {cert : TwoStarDomainCert}
    (hc : checkTwoStarDomainCert cert = true) {i : Nat} {rule : GapRule}
    (h : cert.growth[i]? = some rule) :
    TwoStarDomainCert.growthPattern i rule ∈ cert.models ∨
      (TwoStarDomainCert.growthPattern i rule).reverse ∈ cert.models := by
  simp only [checkTwoStarDomainCert,Bool.and_eq_true,List.all_eq_true] at hc
  have hj : (rule,i) ∈ cert.growth.zipIdx := List.mem_zipIdx_iff_getElem?.mpr h
  obtain ⟨key,hkey,he⟩ := List.any_eq_true.mp (hc.1.1.2 _ hj)
  simp only [Bool.or_eq_true,beq_iff_eq] at he
  exact he.elim (fun h => Or.inl (h ▸ hkey)) (fun h => Or.inr (h ▸ hkey))

/-- A checked domain forces a physical candidate in the actual Dirac graph.
A growth key names the rule instantiated at a specific gap and a boundary
key is interpreted directly by the selected physical row. -/
theorem exists_realized_candidate_of_blockDecomp
    {G : SimpleGraph V} {H C : List V} {k : Nat} (d : BlockDecomp G H C k)
    (hH : IsHamCycle G H) (hD : IsDirac G)
    (cert : TwoStarDomainCert) (hc : checkTwoStarDomainCert cert = true)
    (hf : cert.fitsLengths (d.blocks.map List.length) = true) :
    let spec := cert.growth.zip (twoStarDomainGaps cert d.blocks)
    ∃ row ∈ cert.rows, ∃ (s t : V) (phys : TwoStarPhysicalRow cert row V s t),
      (∃ (i : Fin spec.length), ∃ A ∈ twoStarCreditFamily spec i, ∃ key ∈ cert.models,
        (key = TwoStarDomainCert.growthPattern i.val spec[i.val].1 ∨
          key = (TwoStarDomainCert.growthPattern i.val spec[i.val].1).reverse) ∧
        ∀ u ∈ A, G.Adj (starCenter s t u.1) u.2) ∨
      (∃ key ∈ cert.models, ∀ a ∈ key, G.Adj (starCenter s t (phys.slot a).1) (phys.slot a).2) := by
  dsimp only
  obtain ⟨row,hr,s,t,phys,hg⟩ := exists_twoStarPhysicalRow_of_blockDecomp d hH cert hc hf
  refine ⟨row,hr,s,t,phys,?_⟩
  rcases exists_realized_model_of_checkTwoStarDomainCert G hD cert hc row hr phys with
    ⟨A,hA,hAdj⟩ | h
  · rw [hg] at hA
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hA
    have hRule := (List.getElem?_zip_eq_some.mp (List.getElem?_eq_getElem i.isLt)).1
    rcases checked_growth_model hc hRule with hkey | hkey
    · exact Or.inl ⟨i,A,hi,_,hkey,Or.inl rfl,hAdj⟩
    · exact Or.inl ⟨i,A,hi,_,hkey,Or.inr rfl,hAdj⟩
  · exact Or.inr h

/-- The same selection argument with the layout equations retained. In the
boundary branch the selected key is still tied to its checked row. -/
theorem exists_realized_candidate_with_layout
    {G : SimpleGraph V} {H C : List V} {k : Nat} (d : BlockDecomp G H C k)
    (hH : IsHamCycle G H) (hD : IsDirac G)
    (cert : TwoStarDomainCert) (hc : checkTwoStarDomainCert cert = true)
    (hf : cert.fitsLengths (d.blocks.map List.length) = true) :
    let anchors := (twoStarPartition cert.lengthFloor d.blocks).1
    let gaps := twoStarDomainGaps cert d.blocks
    let spec := cert.growth.zip gaps
    ∃ (s t : V), anchors[cert.leftCenter]? = some s ∧ anchors[cert.rightCenter]? = some t ∧
      ((∃ (i : Fin spec.length), ∃ A ∈ twoStarCreditFamily spec i, ∃ key ∈ cert.models,
        (key = TwoStarDomainCert.growthPattern i.val (spec[i.val]'i.isLt).1 ∨
          key = (TwoStarDomainCert.growthPattern i.val (spec[i.val]'i.isLt).1).reverse) ∧
        ∀ u ∈ A, G.Adj (starCenter s t u.1) u.2) ∨
      (∃ row ∈ cert.rows, ∃ key ∈ cert.models, (key ∈ row.candidates ∨ key.reverse ∈ row.candidates) ∧
        ∀ a ∈ key, ∃ v, twoStarBoundaryLookup anchors (twoStarWeakPairs cert.growth gaps) a.2 = some v ∧
          G.Adj (starCenter s t a.1) v)) := by
  dsimp only
  obtain ⟨row,hr,s,t,phys,hg,hs,ht,hLayout⟩ := exists_twoStarPhysicalRow_with_layout d hH cert hc hf
  refine ⟨s,t,hs,ht,?_⟩
  rcases exists_realized_row_candidate_of_checkTwoStarDomainCert G hD cert hc row hr phys with
    ⟨A,hA,hAdj⟩ | ⟨key,hkey,hrow,hAdj⟩
  · rw [hg] at hA
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hA
    have hRule := (List.getElem?_zip_eq_some.mp (List.getElem?_eq_getElem i.isLt)).1
    rcases checked_growth_model hc hRule with hkey | hkey
    · exact Or.inl ⟨i,A,hi,_,hkey,Or.inl rfl,hAdj⟩
    · exact Or.inl ⟨i,A,hi,_,hkey,Or.inr rfl,hAdj⟩
  · refine Or.inr ⟨row,hr,key,hkey,hrow,?_⟩
    intro a ha
    have hchecks := hc
    simp only [checkTwoStarDomainCert,Bool.and_eq_true,List.all_eq_true] at hchecks
    have hchecked := hchecks.2 row hr
    have hMem : ∃ arms ∈ row.candidates, a ∈ arms :=
      hrow.elim (fun h => ⟨key,h,ha⟩) (fun h => ⟨key.reverse,h,List.mem_reverse.mpr ha⟩)
    obtain ⟨arms,hm,ha'⟩ := hMem
    obtain ⟨he,hv⟩ := hLayout a ((checkTwoStarRow_candidate cert row hchecked hm).2.1 a ha')
    exact ⟨_,hv,he ▸ hAdj a ha⟩

end
end Kazazi

#print axioms Kazazi.exists_realized_candidate_of_blockDecomp
#print axioms Kazazi.exists_realized_candidate_with_layout
#print axioms Kazazi.exists_twoStarPhysicalRow_with_layout
#print axioms Kazazi.exists_realized_row_candidate_of_checkTwoStarDomainCert
#print axioms Kazazi.twoStarBoundaryLookup
#print axioms Kazazi.twoStarLookup
#print axioms Kazazi.twoStarWeakPairs

#print axioms Kazazi.exists_twoStarPhysicalRow_of_blockDecomp
#print axioms Kazazi.twoStarCreditFamily
#print axioms Kazazi.twoStarCredits
#print axioms Kazazi.TwoStarDomainCert.growthPattern

#print axioms Kazazi.twoStarPhysicalGrowth

#print axioms Kazazi.twoStarDomainLayout_nodup

#print axioms Kazazi.twoStarOccupancy

#print axioms Kazazi.twoStarPhysicalOccupancy_row

#print axioms Kazazi.twoStarDomainGaps

#print axioms Kazazi.twoStarDomainGaps_cover

#print axioms Kazazi.checkTwoStarDomainCert_occupancy_row

#print axioms Kazazi.gapCandidate_incidence_in_gap

#print axioms Kazazi.gapCandidates_separate_of_disjoint

#print axioms Kazazi.TwoStarDomainCert.fitsLengths_at

#print axioms Kazazi.twoStarPhysicalPartition_counts

#print axioms Kazazi.twoStarAnchorPart

#print axioms Kazazi.twoStarGapPart

#print axioms Kazazi.twoStar_split_block_perm

#print axioms Kazazi.twoStar_anchor_length

#print axioms Kazazi.twoStar_gap_length

#print axioms Kazazi.twoStarPartition

#print axioms Kazazi.twoStarPartition_perm

#print axioms Kazazi.twoStarPhysicalPartition

#print axioms Kazazi.twoStar_gap_leaves_boundary

#print axioms Kazazi.twoStar_deficit
#print axioms Kazazi.gapCandidates_card
#print axioms Kazazi.gapCandidates_disjoint
#print axioms Kazazi.gapCandidates_total
#print axioms Kazazi.exists_realized_twoStar_candidate
#print axioms Kazazi.TwoStarMark
#print axioms Kazazi.TwoStarArm
#print axioms Kazazi.TwoStarBoundaryRow
#print axioms Kazazi.TwoStarDomainCert
#print axioms Kazazi.GapRule.weakDirection
#print axioms Kazazi.checkTwoStarPool
#print axioms Kazazi.checkTwoStarRow
#print axioms Kazazi.checkTwoStarDomainCert
#print axioms Kazazi.TwoStarDomainCert.fitsLengths
#print axioms Kazazi.checkTwoStarDomainCert_row
#print axioms Kazazi.checkTwoStarRow_credit
#print axioms Kazazi.checkTwoStarRow_candidate
#print axioms Kazazi.TwoStarPhysicalRow
#print axioms Kazazi.exists_realized_model_of_checkTwoStarDomainCert
#print axioms Kazazi.TwoStarMark.boundaryAddress
#print axioms Kazazi.twoStar_boundary_address_inj
#print axioms Kazazi.twoStar_boundary_address_no_loop

