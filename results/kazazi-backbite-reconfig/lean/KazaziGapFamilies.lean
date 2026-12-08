import KazaziTransport
import KazaziBlocks

namespace Kazazi

open Classical
noncomputable section

universe u

/-- The type of the free vertices records both the gap and the ordered
position in that gap. The marks and anchors are the left summand. -/
abbrev GapVertex (A : Type u) {g : Nat} (q : Fin g → Nat) :=
  A ⊕ (Σ i : Fin g, Fin (q i))

variable {g : Nat}

/-- Immune to changes of vector lengths, the label contains each physical
coordinate together with its unchanged offset. -/
def gapLabel {A : Type u} {g : Nat} {q : Fin g → Nat} :
    GapVertex A q → A ⊕ (Fin g × Nat)
  | .inl a => .inl a
  | .inr ⟨i,p⟩ => .inr (i,p.val)

theorem gapLabel_injective {A : Type u} {g : Nat} {q : Fin g → Nat} :
    Function.Injective (gapLabel (A := A) (q := q)) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (Sum.inl.inj h)
    | inr p => cases h
  | inr p =>
    obtain ⟨i,pi⟩ := p
    cases y with
    | inl b => cases h
    | inr p =>
      obtain ⟨j,pj⟩ := p
      have h' : (i,pi.val) = (j,pj.val) := Sum.inr.inj h
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj h'
      subst j
      have he : pi = pj := Fin.ext e₂
      subst pj
      rfl

/-- The new vertex is appended at the right of its gap. -/
def appendGapVertex {A : Type u} {g : Nat} (q : Fin g → Nat) (i : Fin g) :
    Option (GapVertex A q) → GapVertex A (Function.update q i (q i+1))
  | none => .inr ⟨i,⟨q i,by simp⟩⟩
  | some (.inl a) => .inl a
  | some (.inr ⟨j,p⟩) => .inr ⟨j,⟨p.val,by
      by_cases h : j = i
      · subst j
        simp only [Function.update_self]
        exact Nat.lt_succ_of_lt p.isLt
      · simp [Function.update_of_ne h]⟩⟩

theorem gapLabel_append_old {A : Type u} {g : Nat} (q : Fin g → Nat) (i : Fin g)
    (v : GapVertex A q) : gapLabel (appendGapVertex q i (some v)) = gapLabel v := by
  cases v <;> rfl

private theorem appendGapVertex_injective {A : Type u} {g : Nat} (q : Fin g → Nat) (i : Fin g) :
    Function.Injective (appendGapVertex (A := A) q i) := by
  have hf (v : GapVertex A q) :
      appendGapVertex q i (some v) ≠ appendGapVertex q i none := by
    intro he
    have he := congrArg gapLabel he
    rw [gapLabel_append_old] at he
    cases v with
    | inl a => cases he
    | inr t =>
      obtain ⟨j,p⟩ := t
      have hh : (j,p.val) = (i,q i) := Sum.inr.inj he
      obtain ⟨hj,hp⟩ := Prod.mk.inj hh
      subst j
      omega
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v => exact (hf v h.symm).elim
  | some u =>
    cases y with
    | none => exact (hf u h).elim
    | some v =>
      have he := congrArg gapLabel h
      rw [gapLabel_append_old,gapLabel_append_old] at he
      exact congrArg some (gapLabel_injective he)

private theorem appendGapVertex_surjective {A : Type u} {g : Nat} (q : Fin g → Nat) (i : Fin g) :
    Function.Surjective (appendGapVertex (A := A) q i) := by
  intro v
  cases v with
  | inl a => exact ⟨some (.inl a),rfl⟩
  | inr t =>
    obtain ⟨j,p⟩ := t
    by_cases h : p.val < q j
    · exact ⟨some (.inr ⟨j,⟨p.val,h⟩⟩), rfl⟩
    · have hji : j = i := by
        by_contra hn
        exact h (by simpa only [Function.update_of_ne hn] using p.isLt)
      subst j
      have hp : p.val = q i := by
        have hi := p.isLt
        simp only [Function.update_self] at hi
        omega
      refine ⟨none,?_⟩
      apply gapLabel_injective
      change Sum.inr (i,q i) = Sum.inr (i,p.val)
      rw [hp]

/-- Append one vertex, preserving every old anchor and free label. -/
def appendGapEquiv {A : Type u} {g : Nat} (q : Fin g → Nat) (i : Fin g) :
    Option (GapVertex A q) ≃ GapVertex A (Function.update q i (q i+1)) :=
  Equiv.ofBijective (appendGapVertex q i)
    ⟨appendGapVertex_injective q i,appendGapVertex_surjective q i⟩

def survivingSomeEquiv {X Y : Type u} (e : Option X ≃ Y) :
    X ≃ {y : Y // y ≠ e none} :=
  Equiv.ofBijective (fun x => ⟨e (some x),fun h => Option.some_ne_none x (e.injective h)⟩) (by
    constructor
    · intro x y h
      exact Option.some.inj (e.injective (congrArg Subtype.val h))
    · intro y
      have he := e.apply_symm_apply y.val
      cases hx : e.symm y.val with
      | none => rw [hx] at he; exact (y.property he.symm).elim
      | some x =>
        rw [hx] at he
        exact ⟨x,Subtype.ext he⟩)

/-- Deleting the single free vertex keeps exactly the labels of the updated
vector, including coordinates that were already empty or longer than one. -/
def deleteUnitGapEquiv {A : Type u} {g : Nat} (q : Fin g → Nat) (i : Fin g) (hi : q i = 1) :
    {v : GapVertex A q // v ≠ Sum.inr ⟨i,⟨0,by omega⟩⟩} ≃
      GapVertex A (Function.update q i 0) := by
  let r := Function.update q i 0
  have hq : Function.update r i (r i+1) = q := by
    funext j
    by_cases h : j = i
    · subst j
      simp [r,hi]
    · simp [r,h]
  let e := (appendGapEquiv (A := A) r i).trans
    (Equiv.cast (congrArg (GapVertex A) hq))
  have hnone : e none = Sum.inr ⟨i,⟨0,by omega⟩⟩ := by
    apply gapLabel_injective
    have cast_label (q' q'' : Fin g → Nat) (he : q' = q'') (v : GapVertex A q') :
        gapLabel (Equiv.cast (congrArg (GapVertex A) he) v) = gapLabel v := by
      subst q''
      rfl
    simp only [e,Equiv.trans_apply]
    rw [cast_label _ _ hq ((appendGapEquiv (A := A) r i) none)]
    change Sum.inr (i,r i) = Sum.inr (i,0)
    simp [r]
  rw [← hnone]
  exact (survivingSomeEquiv e).symm

/-- The graph on the marks contains retained common edges, seams and any
auxiliary edges. Only the interiors of the specified intervals can grow. -/
structure MarkedGaps (A : Type u) (g : Nat) where
  markedEdges : SimpleGraph A
  left : Fin g → A
  right : Fin g → A
  distinct : ∀ i, left i ≠ right i

variable {A : Type u} (M : MarkedGaps A g)

/-- Positions are read from the left mark, followed by the free vertices
and finally the right mark. A vertex can lie on several interval boundaries. -/
def MarkedGaps.position (q : Fin g → Nat) (i : Fin g) : GapVertex A q → Option Nat
  | .inl a => if a = M.left i then some 0 else if a = M.right i then some (q i+1) else none
  | .inr ⟨j,p⟩ => if i = j then some (p.val+1) else none

def MarkedGaps.vertexAt (q : Fin g → Nat) (i : Fin g) (p : Fin (q i+2)) :
    GapVertex A q :=
  if h₀ : p.val = 0 then .inl (M.left i)
  else if h₁ : p.val = q i+1 then .inl (M.right i)
  else .inr ⟨i,⟨p.val-1,by have := p.isLt; omega⟩⟩

private theorem MarkedGaps.vertexAt_position (q : Fin g → Nat) (i : Fin g)
    (p : Fin (q i+2)) : M.position q i (M.vertexAt q i p) = some p.val := by
  unfold MarkedGaps.vertexAt
  split
  · rename_i h
    simp [MarkedGaps.position,h]
  · rename_i h₀
    split
    · rename_i h
      simp [MarkedGaps.position,(M.distinct i).symm,h]
    · simp only [MarkedGaps.position,ite_true]
      congr 1
      omega

private theorem MarkedGaps.position_unique {q : Fin g → Nat} {i : Fin g}
    {x : GapVertex A q} {p : Nat} (h : M.position q i x = some p)
    (hp : p < q i+2) : x = M.vertexAt q i ⟨p,hp⟩ := by
  cases x with
  | inl a =>
    change (if a = M.left i then some 0 else if a = M.right i then some (q i+1) else none) =
      some p at h
    split at h
    · rename_i ha
      have hp' : p = 0 := (Option.some.inj h).symm
      simp [MarkedGaps.vertexAt,hp',ha]
    · split at h
      · rename_i ha
        have hp' : p = q i+1 := (Option.some.inj h).symm
        simp [MarkedGaps.vertexAt,hp',ha]
      · contradiction
  | inr t =>
    obtain ⟨j,t⟩ := t
    change (if i = j then some (t.val+1) else none) = some p at h
    split at h
    · rename_i hi
      subst j
      have he : p = t.val+1 := (Option.some.inj h).symm
      have hn : p ≠ q i+1 := by have := t.isLt; omega
      have h0 : p ≠ 0 := by omega
      simp only [MarkedGaps.vertexAt,dite_eq_right h0,dite_eq_right hn]
      apply gapLabel_injective
      change Sum.inr (i,t.val) = Sum.inr (i,p-1)
      rw [he,Nat.add_sub_cancel]
    · contradiction

private def markedAdj (M : MarkedGaps A g) {q : Fin g → Nat} :
    GapVertex A q → GapVertex A q → Prop
  | .inl a,.inl b => M.markedEdges.Adj a b
  | _,_ => False

/-- Full support on marks and free coordinates, including all auxiliary
edges in the graph on marks. -/
def MarkedGaps.support (q : Fin g → Nat) : SimpleGraph (GapVertex A q) where
  Adj x y := markedAdj M x y ∨ ∃ i j,
    (M.position q i x = some j ∧ M.position q i y = some (j+1)) ∨
    (M.position q i y = some j ∧ M.position q i x = some (j+1))
  symm := by
    constructor
    intro x y h
    rcases h with hm | ⟨i,j,h⟩
    · cases x <;> cases y
      · exact Or.inl (M.markedEdges.adj_symm hm)
      · exact hm.elim
      · exact hm.elim
      · exact hm.elim
    · exact Or.inr ⟨i,j,h.symm⟩
  loopless := by
    constructor
    intro x h
    rcases h with hm | ⟨i,j,h | h⟩
    · cases x
      · exact M.markedEdges.irrefl hm
      · exact hm
    · have he := Option.some.inj (h.1.symm.trans h.2)
      omega
    · have he := Option.some.inj (h.1.symm.trans h.2)
      omega

/-- An unmarked vertex has exactly the two consecutive neighbors of its
interval, even with all the marked auxiliary edges present. -/
theorem MarkedGaps.free_neighbors (q : Fin g → Nat) (i : Fin g) (p : Fin (q i))
    (x : GapVertex A q) :
    (M.support q).Adj (.inr ⟨i,p⟩) x ↔
      x = M.vertexAt q i ⟨p.val,by have := p.isLt; omega⟩ ∨
      x = M.vertexAt q i ⟨p.val+2,by have := p.isLt; omega⟩ := by
  have hhere : M.position q i (.inr ⟨i,p⟩) = some (p.val+1) := by simp [MarkedGaps.position]
  constructor
  · rintro (h | ⟨j,t,h | h⟩)
    · exact h.elim
    · have hji : j = i := by
        by_contra hn
        simp [MarkedGaps.position,hn] at h
      subst j
      have ht : t = p.val+1 := Option.some.inj (h.1.symm.trans hhere)
      subst t
      exact Or.inr (M.position_unique h.2 (by have := p.isLt; omega))
    · have hji : j = i := by
        by_contra hn
        simp [MarkedGaps.position,hn] at h
      subst j
      have ht : t = p.val := Nat.add_right_cancel (Option.some.inj (h.2.symm.trans hhere))
      subst t
      exact Or.inl (M.position_unique h.1 (by have := p.isLt; omega))
  · rintro (rfl | rfl)
    · exact Or.inr ⟨i,p.val,Or.inr ⟨M.vertexAt_position q i _,hhere⟩⟩
    · exact Or.inr ⟨i,p.val+1,Or.inl ⟨hhere,M.vertexAt_position q i _⟩⟩

private theorem MarkedGaps.position_lt {q : Fin g → Nat} {i : Fin g}
    {x : GapVertex A q} {n : Nat} (h : M.position q i x = some n) :
    n < q i + 2 := by
  cases x with
  | inl a =>
    change (if a = M.left i then some 0 else if a = M.right i then some (q i+1) else none) =
      some n at h
    split at h
    · have hn := Option.some.inj h
      omega
    · split at h
      · have hn := Option.some.inj h
        omega
      · contradiction
  | inr t =>
    obtain ⟨j,p⟩ := t
    change (if i = j then some (p.val+1) else none) = some n at h
    split at h
    · rename_i he
      subst j
      have hn := Option.some.inj h
      have hp := p.isLt
      omega
    · contradiction

private theorem MarkedGaps.right_position (q : Fin g → Nat) (i : Fin g) :
    M.position q i (.inl (M.right i)) = some (q i+1) := by
  simp [MarkedGaps.position,(M.distinct i).symm]

/-- The position of an old vertex is unchanged except for the right mark
of the edited interval. -/
theorem MarkedGaps.append_position (q : Fin g → Nat) (i j : Fin g) (x : GapVertex A q) :
    M.position (Function.update q i (q i+1)) j (appendGapVertex q i (some x)) =
      if j = i ∧ x = .inl (M.right i) then some (q i+2) else M.position q j x := by
  cases x with
  | inl a =>
    by_cases hji : j = i
    · subst j
      by_cases ha : a = M.right i
      · subst a
        simp [MarkedGaps.position,appendGapVertex,(M.distinct i).symm]
      · simp [MarkedGaps.position,appendGapVertex,ha]
    · simp [MarkedGaps.position,appendGapVertex,hji]
  | inr t =>
    obtain ⟨k,p⟩ := t
    simp [MarkedGaps.position,appendGapVertex]

private theorem MarkedGaps.fresh_position (q : Fin g → Nat) (i j : Fin g) :
    M.position (Function.update q i (q i+1)) j (appendGapVertex q i none) =
      if j = i then some (q i+1) else none := by
  simp [MarkedGaps.position,appendGapVertex]

/-- In a nonempty gap, the fresh vertex is inserted between the old last
free vertex and the right mark. -/
theorem MarkedGaps.fresh_neighbors (q : Fin g → Nat) (i : Fin g) (x : GapVertex A q) :
    (M.support (Function.update q i (q i+1))).Adj
      (appendGapVertex q i none) (appendGapVertex q i (some x)) ↔
    x = M.vertexAt q i ⟨q i,by omega⟩ ∨ x = .inl (M.right i) := by
  let r := Function.update q i (q i+1)
  let a := M.vertexAt q i ⟨q i,by omega⟩
  let b : GapVertex A q := .inl (M.right i)
  change (M.support r).Adj _ _ ↔ x = a ∨ x = b
  have ha : M.position q i a = some (q i) := M.vertexAt_position q i _
  have hab : a ≠ b := by
    intro h
    rw [h, show M.position q i b = some (q i+1) from M.right_position q i] at ha
    have he := Option.some.inj ha
    omega
  have hn : M.position r i (appendGapVertex q i none) = some (q i+1) := by
    simp [r,M.fresh_position]
  have hold : M.position r i (appendGapVertex q i (some x)) =
      if x = b then some (q i+2) else M.position q i x := by
    simp [r,b,M.append_position]
  constructor
  · rintro (h | ⟨j,t,h⟩)
    · exact h.elim
    · have hj : j = i := by
        by_contra hj
        have hh : M.position r j (appendGapVertex q i none) = none := by
          simp [r,M.fresh_position,hj]
        rcases h with h | h
        · rw [hh] at h
          cases h.1
        · rw [hh] at h
          cases h.2
      subst j
      rw [hn,hold] at h
      by_cases hx : x = b
      · exact Or.inr hx
      · simp only [ite_eq_right hx] at h
        rcases h with h | h
        · have ht := Option.some.inj h.1
          have hh := M.position_lt h.2
          omega
        · have ht := Nat.add_right_cancel (Option.some.inj h.2)
          rw [← ht] at h
          exact Or.inl (M.position_unique h.1 (by omega))
  · intro he
    rcases he with he | he
    · exact Or.inr ⟨i,q i,Or.inr ⟨by rw [hold,he,ite_eq_right hab,ha],hn⟩⟩
    · exact Or.inr ⟨i,q i+1,Or.inl ⟨hn,by rw [hold,he,ite_eq_left rfl]⟩⟩

private def MarkedGaps.railAdj (q : Fin g → Nat) (i : Fin g) (x y : GapVertex A q) : Prop :=
  ∃ j, (M.position q i x = some j ∧ M.position q i y = some (j+1)) ∨
       (M.position q i y = some j ∧ M.position q i x = some (j+1))

private theorem MarkedGaps.railAdj_comm {q : Fin g → Nat} {i : Fin g} {x y : GapVertex A q} :
    M.railAdj q i x y ↔ M.railAdj q i y x := by
  constructor <;> rintro ⟨j,h⟩ <;> exact ⟨j,h.symm⟩

private theorem MarkedGaps.old_right_neighbor {q : Fin g → Nat} {i : Fin g} {x : GapVertex A q}
    (h : M.railAdj q i (.inl (M.right i)) x) :
    x = M.vertexAt q i ⟨q i,by omega⟩ := by
  obtain ⟨j,h | h⟩ := h
  · have he := Option.some.inj ((M.right_position q i).symm.trans h.1)
    have hb := M.position_lt h.2
    omega
  · have he := Nat.add_right_cancel (Option.some.inj (h.2.symm.trans (M.right_position q i)))
    rw [he] at h
    exact M.position_unique h.1 (by omega)

private theorem MarkedGaps.old_position_after_append {q : Fin g → Nat} {i : Fin g}
    {x : GapVertex A q} {t : Nat}
    (h : M.position (Function.update q i (q i+1)) i (appendGapVertex q i (some x)) = some t) :
    t ≤ q i ∨ t = q i+2 := by
  rw [M.append_position] at h
  by_cases hx : x = .inl (M.right i)
  · simp only [hx,true_and,ite_true] at h
    exact Or.inr (Option.some.inj h).symm
  · simp only [hx,and_false,ite_false] at h
    have hb := M.position_lt h
    by_cases he : t = q i+1
    · have hw : x = M.vertexAt q i ⟨t,hb⟩ := M.position_unique h hb
      have hr : M.vertexAt q i ⟨t,hb⟩ = Sum.inl (M.right i) := by
        simp [MarkedGaps.vertexAt,he]
      exact (hx (hw.trans hr)).elim
    · omega

private theorem MarkedGaps.no_old_neighbor_at_new_right {q : Fin g → Nat}
    {i : Fin g} {x : GapVertex A q} :
    ¬ M.railAdj (Function.update q i (q i+1)) i
      (appendGapVertex q i (some (.inl (M.right i)))) (appendGapVertex q i (some x)) := by
  have hr : M.position (Function.update q i (q i+1)) i
      (appendGapVertex q i (some (.inl (M.right i)))) = some (q i+2) := by
    simp [M.append_position]
  rintro ⟨t,h | h⟩
  · have ht := Option.some.inj (hr.symm.trans h.1)
    have hh := M.old_position_after_append h.2
    omega
  · have ht := Option.some.inj (hr.symm.trans h.2)
    have hh := M.old_position_after_append h.1
    omega

private theorem MarkedGaps.rail_append_old {q : Fin g → Nat} {i j : Fin g} {x y : GapVertex A q} :
    M.railAdj (Function.update q i (q i+1)) j (appendGapVertex q i (some x))
        (appendGapVertex q i (some y)) ↔
      M.railAdj q j x y ∧ (j ≠ i ∨ x ≠ .inl (M.right i) ∧ y ≠ .inl (M.right i)) := by
  by_cases hj : j = i
  · subst j
    by_cases hx : x = .inl (M.right i)
    · subst x
      simp [M.no_old_neighbor_at_new_right]
    · by_cases hy : y = .inl (M.right i)
      · subst y
        rw [M.railAdj_comm]
        simp [M.no_old_neighbor_at_new_right]
      · simp [MarkedGaps.railAdj, M.append_position, hx, hy]
  · simp [MarkedGaps.railAdj, M.append_position, hj]

private theorem MarkedGaps.marked_adj_append_old {q : Fin g → Nat} (i : Fin g)
    (x y : GapVertex A q) :
    markedAdj M (appendGapVertex q i (some x)) (appendGapVertex q i (some y)) ↔
      markedAdj M x y := by
  cases x <;> cases y <;> rfl

/-- Growth in a positive coordinate is exactly subdivision. In particular
no auxiliary incident to a mark changes. -/
theorem MarkedGaps.grow_adj (q : Fin g → Nat) (i : Fin g) (hi : 0 < q i)
    (x y : Option (GapVertex A q)) :
    (subdividedSupport (M.support q) (M.vertexAt q i ⟨q i,by omega⟩)
      (.inl (M.right i))).Adj x y ↔
    (M.support (Function.update q i (q i+1))).Adj (appendGapVertex q i x) (appendGapVertex q i y) := by
  let a := M.vertexAt q i ⟨q i,by omega⟩
  let b : GapVertex A q := .inl (M.right i)
  let r := Function.update q i (q i+1)
  have ha : a = Sum.inr ⟨i,⟨q i-1,by omega⟩⟩ := by
    simp only [a,MarkedGaps.vertexAt,dite_eq_right (Nat.ne_of_gt hi),
      dite_eq_right (show q i ≠ q i+1 by omega)]
  have hmarked : ¬ markedAdj M a b := by
    rw [ha]
    exact id
  have hmarked' : ¬ markedAdj M b a := by
    rw [ha]
    exact id
  have hgap {j : Fin g} (hj : j ≠ i) : M.position q j a = none := by
    simp [ha,MarkedGaps.position,hj]
  change (subdividedSupport (M.support q) a b).Adj x y ↔ (M.support r).Adj _ _
  cases x with
  | none =>
    cases y with
    | none => exact ⟨False.elim,(M.support r).irrefl⟩
    | some y => exact (M.fresh_neighbors q i y).symm
  | some x =>
    cases y with
    | none =>
      change (x = a ∨ x = b) ↔ _
      exact (M.fresh_neighbors q i x).symm.trans ((M.support r).adj_comm _ _)
    | some y =>
      change ((markedAdj M x y ∨ ∃ j, M.railAdj q j x y) ∧ s(x,y) ≠ s(a,b)) ↔
        (markedAdj M _ _ ∨ ∃ j, M.railAdj r j _ _)
      rw [M.marked_adj_append_old]
      constructor
      · rintro ⟨hm | ⟨j,hj⟩,hne⟩
        · exact Or.inl hm
        · refine Or.inr ⟨j,M.rail_append_old.mpr ⟨hj,?_⟩⟩
          by_cases hji : j = i
          · subst j
            refine Or.inr ⟨?_,?_⟩
            · intro hx
              have he : y = a := M.old_right_neighbor (hx ▸ hj)
              exact hne (Sym2.eq_iff.mpr (Or.inr ⟨hx,he⟩))
            · intro hy
              have he : x = a := M.old_right_neighbor (hy ▸ (M.railAdj_comm.mp hj))
              exact hne (Sym2.eq_iff.mpr (Or.inl ⟨he,hy⟩))
          · exact Or.inl hji
      · rintro (hm | ⟨j,hj⟩)
        · refine ⟨Or.inl hm,fun he => ?_⟩
          rcases Sym2.eq_iff.mp he with he | he
          · exact hmarked (by simpa only [he.1,he.2] using hm)
          · exact hmarked' (by simpa only [he.1,he.2] using hm)
        · obtain ⟨hj,hs⟩ := M.rail_append_old.mp hj
          refine ⟨Or.inr ⟨j,hj⟩,fun he => ?_⟩
          rcases hs with hji | ⟨hx,hy⟩
          · have without {y : GapVertex A q} : ¬ M.railAdj q j a y := by
              rintro ⟨t,h | h⟩
              · have h' := (hgap hji).symm.trans h.1
                cases h'
              · have h' := (hgap hji).symm.trans h.2
                cases h'
            rcases Sym2.eq_iff.mp he with he | he
            · exact without (by simpa only [he.1,he.2] using hj)
            · exact without (by simpa only [he.1,he.2] using M.railAdj_comm.mp hj)
          · rcases Sym2.eq_iff.mp he with he | he
            · exact hy he.2
            · exact hx he.1

/-- In the inverse direction, deleting the sole vertex appended to an
empty interval recovers the exact support. A parallel edge among the
marks is retained by the left summand of contracted adjacency. -/
theorem MarkedGaps.contract_empty_adj (q : Fin g → Nat) (i : Fin g) (hi : q i = 0)
    (x y : GapVertex A q) :
    let r := Function.update q i (q i+1)
    let e := appendGapEquiv (A := A) q i
    let f := survivingSomeEquiv e
    (contractedSupport (M.support r) (e none)).Adj (f x) (f y) ↔ (M.support q).Adj x y := by
  let r := Function.update q i (q i+1)
  let e := appendGapEquiv (A := A) q i
  let f := survivingSomeEquiv e
  let a := M.vertexAt q i ⟨q i,by omega⟩
  let b : GapVertex A q := .inl (M.right i)
  have hA : a = Sum.inl (M.left i) := by simp [a,MarkedGaps.vertexAt,hi]
  have hab : a ≠ b := fun h => M.distinct i (Sum.inl.inj (hA.symm.trans h))
  have old : (M.support q).Adj a b := by
    have ha : M.position q i a = some 0 := by
      simpa only [hi,a] using M.vertexAt_position q i ⟨q i,by omega⟩
    have hb : M.position q i b = some 1 := by
      simpa only [hi,b,Nat.zero_add] using M.right_position q i
    exact Or.inr ⟨i,0,Or.inl ⟨ha,hb⟩⟩
  have fresh (u : GapVertex A q) :
      (M.support r).Adj (e none) (e (some u)) ↔ u = a ∨ u = b :=
    M.fresh_neighbors q i u
  change ((M.support r).Adj (e (some x)) (e (some y)) ∨
      f x ≠ f y ∧ (M.support r).Adj (e (some x)) (e none) ∧
        (M.support r).Adj (e none) (e (some y))) ↔
    (M.support q).Adj x y
  constructor
  · rintro (h | ⟨hne,hl,hr⟩)
    · change markedAdj M (appendGapVertex q i (some x)) (appendGapVertex q i (some y)) ∨
        ∃ j, M.railAdj r j (appendGapVertex q i (some x)) (appendGapVertex q i (some y)) at h
      rcases h with hm | ⟨j,hj⟩
      · exact Or.inl ((M.marked_adj_append_old i x y).mp hm)
      · exact Or.inr ⟨j,(M.rail_append_old.mp hj).1⟩
    · have hxy : x ≠ y := fun h => hne (congrArg f h)
      have hx := (fresh x).mp ((M.support r).adj_symm hl)
      have hy := (fresh y).mp hr
      have hp : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by aesop
      rcases hp with h | h
      · simpa only [h.1,h.2] using old
      · simpa only [h.1,h.2] using (M.support q).adj_symm old
  · have shortcut {u v : GapVertex A q}
        (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) (hne : u ≠ v) :
        f u ≠ f v ∧ (M.support r).Adj (e (some u)) (e none) ∧
          (M.support r).Adj (e none) (e (some v)) :=
      ⟨fun h => hne (f.injective h), (M.support r).adj_symm ((fresh u).mpr hu), (fresh v).mpr hv⟩
    rintro (hm | ⟨j,hj⟩)
    · exact Or.inl (Or.inl ((M.marked_adj_append_old i x y).mpr hm))
    · by_cases hji : j = i
      · subst j
        by_cases hxb : x = b
        · have hya : y = a := M.old_right_neighbor (by
            rw [hxb] at hj
            exact hj)
          exact Or.inr (shortcut (Or.inr hxb) (Or.inl hya) (by rw [hxb,hya]; exact hab.symm))
        · by_cases hyb : y = b
          · have hxa : x = a := M.old_right_neighbor (by
              rw [hyb] at hj
              exact M.railAdj_comm.mp hj)
            exact Or.inr (shortcut (Or.inl hxa) (Or.inr hyb) (by rw [hxa,hyb]; exact hab))
          · exact Or.inl (Or.inr ⟨i,M.rail_append_old.mpr ⟨hj,Or.inr ⟨hxb,hyb⟩⟩⟩)
      · exact Or.inl (Or.inr ⟨j,M.rail_append_old.mpr ⟨hj,Or.inl hji⟩⟩)

/-- An anchor token contributes one vertex. An interval token contributes
its free vertices in the specified direction, possibly an empty list. -/
abbrev GapToken (A : Type u) (g : Nat) := A ⊕ (Fin g × Bool)

private def forwardGap (A : Type u) {g : Nat} (q : Fin g → Nat) (j : Fin g) :
    List (GapVertex A q) := (List.finRange (q j)).map fun v => .inr ⟨j,v⟩

private def expandToken {A : Type u} {g : Nat} (q : Fin g → Nat) :
    GapToken A g → List (GapVertex A q)
  | .inl a => [.inl a]
  | .inr (j,rev) => if rev then (forwardGap A q j).reverse else forwardGap A q j

def expandGapOrder {A : Type u} {g : Nat} (q : Fin g → Nat) (order : List (GapToken A g)) :
    List (GapVertex A q) := order.flatMap (expandToken q)

/-- Label the vertices of a marked order by the actual lists in its gaps. -/
def labelGapLayout {A V : Type*} {g : Nat} (mark : A → V) (gap : Fin g → List V) :
    GapVertex A (fun i => (gap i).length) → V
  | .inl a => mark a
  | .inr ⟨i,p⟩ => (gap i)[p.val]

def readGapToken {A V : Type*} {g : Nat} (mark : A → V) (gap : Fin g → List V) :
    GapToken A g → List V
  | .inl a => [mark a]
  | .inr (i,rev) => if rev then (gap i).reverse else gap i

theorem expandGapOrder_map_layout {A V : Type*} {g : Nat}
    (mark : A → V) (gap : Fin g → List V) (order : List (GapToken A g)) :
    (expandGapOrder (fun i => (gap i).length) order).map (labelGapLayout mark gap) =
      order.flatMap (readGapToken mark gap) := by
  rw [expandGapOrder,List.map_flatMap]
  apply List.flatMap_congr
  intro t ht
  cases t with
  | inl a => rfl
  | inr t =>
    obtain ⟨i,r⟩ := t
    have h : (forwardGap A (fun j => (gap j).length) i).map (labelGapLayout mark gap) = gap i := by
      rw [forwardGap,List.map_map,← List.ofFn_eq_map]
      exact List.ofFn_getElem
    cases r <;> simp [expandToken,readGapToken,h]

/-- Reverse a block of tokens and the orientations of its gaps. -/
def reverseGapTokens {A : Type*} {g : Nat} (order : List (GapToken A g)) : List (GapToken A g) :=
  order.reverse.map fun t => match t with
    | .inl a => .inl a
    | .inr (i,rev) => .inr (i,!rev)

theorem read_reverseGapTokens {A V : Type*} {g : Nat}
    (mark : A → V) (gap : Fin g → List V) (order : List (GapToken A g)) :
    (reverseGapTokens order).flatMap (readGapToken mark gap) =
      (order.flatMap (readGapToken mark gap)).reverse := by
  induction order with
  | nil => rfl
  | cons t tail ih =>
    rw [reverseGapTokens,List.reverse_cons,List.map_append,List.map_singleton,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.flatMap_cons,List.reverse_append]
    rw [← ih,reverseGapTokens]
    cases t with
    | inl a => rfl
    | inr t =>
      obtain ⟨i,r⟩ := t
      cases r <;> simp [readGapToken]

private theorem forwardGap_append {A : Type u} {g : Nat} (q : Fin g → Nat) (i j : Fin g) :
    forwardGap A (Function.update q i (q i+1)) j =
      ((forwardGap A q j).map fun x => appendGapVertex q i (some x)) ++
        if j = i then [appendGapVertex q i none] else [] := by
  by_cases he : j = i
  · subst j
    apply List.ext_getElem
    · simp [forwardGap]
    · intro k hl hr
      by_cases hk : k < q i
      · have hh : k < ((forwardGap A q i).map fun x => appendGapVertex q i (some x)).length := by
          simpa [forwardGap] using hk
        simp only [ite_true] at hr ⊢
        rw [List.getElem_append_left hh,List.getElem_map]
        apply gapLabel_injective
        rw [gapLabel_append_old]
        simp only [forwardGap,List.getElem_map,List.getElem_finRange,gapLabel,Fin.val_cast]
      · have hlen : k < q i+1 := by simpa [forwardGap] using hl
        have hh : k = q i := by omega
        have hz : ((forwardGap A q i).map fun x => appendGapVertex q i (some x)).length = q i := by
          simp [forwardGap]
        simp only [ite_true] at hr ⊢
        have hle : ((forwardGap A q i).map fun x => appendGapVertex q i (some x)).length ≤ k := by
          omega
        rw [List.getElem_append_right hle]
        apply gapLabel_injective
        simp only [hz,hh,Nat.sub_self,List.getElem_cons_zero]
        simp only [forwardGap,List.getElem_map,List.getElem_finRange,gapLabel,Fin.val_cast]
        rfl
  · simp only [ite_eq_right he,List.append_nil]
    apply List.ext_getElem
    · simp [forwardGap,Function.update_of_ne he]
    · intro k hl hr
      rw [List.getElem_map]
      apply gapLabel_injective
      rw [gapLabel_append_old]
      simp only [forwardGap,List.getElem_map,List.getElem_finRange,gapLabel,Fin.val_cast]

/-- Projecting out the new vertex recovers the exact old cyclic reading.
The equation holds for either orientation and for a previously empty gap. -/
theorem expandGapOrder_project_append {A : Type u} {g : Nat}
    (q : Fin g → Nat) (i : Fin g) (order : List (GapToken A g)) :
    ((expandGapOrder (Function.update q i (q i+1)) order).map
        (appendGapEquiv q i).symm).filterMap id = expandGapOrder q order := by
  let e := appendGapEquiv (A := A) q i
  have h_old (x : GapVertex A q) : e.symm (appendGapVertex q i (some x)) = some x :=
    e.symm_apply_apply (some x)
  have h_new : e.symm (appendGapVertex q i none) = none := e.symm_apply_apply none
  have h_forward (j : Fin g) :
      ((forwardGap A (Function.update q i (q i+1)) j).map e.symm).filterMap id =
        forwardGap A q j := by
    rw [forwardGap_append,List.map_append,List.filterMap_append,List.map_map]
    have he : (e.symm ∘ fun x => appendGapVertex q i (some x)) = some := funext h_old
    rw [he,List.filterMap_map]
    change (forwardGap A q j).filterMap some ++ _ = _
    rw [List.filterMap_some]
    by_cases hj : j = i <;> simp [hj,h_new]
  change ((expandGapOrder _ order).map e.symm).filterMap id = _
  induction order with
  | nil => rfl
  | cons x order ih =>
    simp only [expandGapOrder,List.flatMap_cons,List.map_append,List.filterMap_append] at ih ⊢
    rw [ih]
    cases x with
    | inl a =>
      have ha : appendGapVertex q i (some (.inl a)) = .inl a := rfl
      have he := h_old (.inl a)
      rw [ha] at he
      simp [expandToken,he]
    | inr t =>
      obtain ⟨j,rev⟩ := t
      cases rev
      · simp only [expandToken,Bool.false_eq_true,ite_false,h_forward]
      · simp only [expandToken,ite_true,List.map_reverse,List.filterMap_reverse,h_forward]

/-- Projection through the survivor equivalence is deletion from the
ordered list. This relates the contraction and subdivision coordinates. -/
theorem contractOrder_survivor_map {X Y : Type u} (e : Option X ≃ Y) (p : List Y) :
    (contractOrder (e none) p).map (survivingSomeEquiv e).symm =
      (p.map e.symm).filterMap id := by
  induction p with
  | nil => rfl
  | cons v tail ih =>
    have hx := e.apply_symm_apply v
    cases he : e.symm v with
    | none =>
      rw [he] at hx
      subst v
      simpa [contractOrder] using ih
    | some x =>
      rw [he] at hx
      have hv : v ≠ e none := fun hv => Option.some_ne_none x (e.injective (hx.trans hv))
      have hf : survivingSomeEquiv e x = ⟨v,hv⟩ := Subtype.ext hx
      have hq : contractOrder (e none) (v :: tail) = ⟨v,hv⟩ :: contractOrder (e none) tail :=
        by simp [contractOrder,hv]
      rw [hq,List.map_cons,List.map_cons,List.filterMap_cons,he,← hf]
      simp only [Equiv.symm_apply_apply,id_eq]
      rw [ih]
      rfl

/-- Transport on the explicit marked graph and expanded orders. The two
input tours must be Hamiltonian throughout the family. All identifications
of the coordinate edits are supplied by the marked-interval construction. -/
theorem MarkedGaps.transport [Fintype A] (H C : List (GapToken A g)) (k : Nat)
    (hH : ∀ q, IsHamCycle (M.support q) (expandGapOrder q H))
    (hC : ∀ q, IsHamCycle (M.support q) (expandGapOrder q C))
    (base : LocalCertificate (M.support (fun _ => 1))
      (expandGapOrder (fun _ => 1) H) (expandGapOrder (fun _ => 1) C) k) :
    ∀ q, LocalCertificate (M.support q) (expandGapOrder q H) (expandGapOrder q C) k := by
  apply transport_route_and_bridge_across_gaps
    (fun q => LocalCertificate (M.support q) (expandGapOrder q H) (expandGapOrder q C) k) base
  · intro q i hi hc
    let r := Function.update q i 0
    have hr : r i = 0 := by simp [r]
    let q' := Function.update r i (r i+1)
    have hq' : q' = q := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [q',r,hi]
      · simp [q',r,hj]
    have hc' : LocalCertificate (M.support q') (expandGapOrder q' H) (expandGapOrder q' C) k :=
      hq'.symm ▸ hc
    let e := appendGapEquiv (A := A) r i
    let z := e none
    let a₀ := M.vertexAt r i ⟨r i,by omega⟩
    let b₀ : GapVertex A r := .inl (M.right i)
    let a := e (some a₀)
    let b := e (some b₀)
    let f := survivingSomeEquiv e
    let _ : Fintype {x : GapVertex A q' // x ≠ z} :=
      @Subtype.fintype (GapVertex A q') (fun x => x ≠ z)
        (fun x => @instDecidableNot (x = z) (Classical.propDecidable (x = z))) (by infer_instance)
    have ha : a₀ = .inl (M.left i) := by simp [a₀,MarkedGaps.vertexAt,hr]
    have hab : a₀ ≠ b₀ := fun hh => M.distinct i (Sum.inl.inj (ha.symm.trans hh))
    have hdeg (x : GapVertex A q') (hx : (M.support q').Adj z x) : x = a ∨ x = b := by
      obtain ⟨u,rfl⟩ := e.surjective x
      cases u with
      | none => exact ((M.support q').irrefl hx).elim
      | some v =>
        rcases (M.fresh_neighbors r i v).mp hx with he | he
        · exact Or.inl (congrArg (e ∘ some) he)
        · exact Or.inr (congrArg (e ∘ some) he)
    have hlen := (hH r).1.length_eq
    have hn : 3 ≤ Fintype.card {x : GapVertex A q' // x ≠ z} := by
      rw [← Fintype.card_congr f,← hlen]
      exact (hH r).2.1
    have heA : z ≠ a := fun he => Option.some_ne_none _ (e.injective he.symm)
    have heB : z ≠ b := fun he => Option.some_ne_none _ (e.injective he.symm)
    have hg : a ≠ b := fun he => hab (Option.some.inj (e.injective he))
    have hcert := contract_localCertificate heA heB hg hdeg hn (hH q') (hC q') hc'
    have hAdj {x y : {v : GapVertex A q' // v ≠ z}}
        (h : (contractedSupport (M.support q') z).Adj x y) :
        (M.support r).Adj (f.symm x) (f.symm y) := by
      apply (M.contract_empty_adj r i hr (f.symm x) (f.symm y)).mp
      change (contractedSupport (M.support q') z).Adj (f (f.symm x)) (f (f.symm y))
      simpa only [Equiv.apply_symm_apply] using h
    have hm := hcert.map_of_adj f.symm (fun {_ _} hh => hAdj hh)
      (contract_hamCycle (z := z) (hH q') hn) (contract_hamCycle (z := z) (hC q') hn)
    have hmH : (contractOrder z (expandGapOrder q' H)).map f.symm = expandGapOrder r H :=
      (contractOrder_survivor_map e _).trans (expandGapOrder_project_append r i H)
    have hmC : (contractOrder z (expandGapOrder q' C)).map f.symm = expandGapOrder r C :=
      (contractOrder_survivor_map e _).trans (expandGapOrder_project_append r i C)
    rwa [hmH,hmC] at hm
  · intro q i hi hc
    let r := Function.update q i (q i+1)
    let a := M.vertexAt q i ⟨q i,by omega⟩
    let b : GapVertex A q := .inl (M.right i)
    let d := M.vertexAt q i ⟨q i-1,by omega⟩
    let e := appendGapEquiv (A := A) q i
    have ha : a = .inr ⟨i,⟨q i-1,by omega⟩⟩ := by
      simp only [a,MarkedGaps.vertexAt,dite_eq_right (Nat.ne_of_gt hi),
        dite_eq_right (show q i ≠ q i+1 by omega)]
    have hlast : M.vertexAt q i ⟨q i+1,by omega⟩ = b := by simp [b,MarkedGaps.vertexAt]
    have hdeg (x : GapVertex A q) (hx : (M.support q).Adj a x) : x = b ∨ x = d := by
      rw [ha,M.free_neighbors] at hx
      have hidx : q i-1+2 = q i+1 := by omega
      have hd' : M.vertexAt q i ⟨q i-1+2,by omega⟩ = b := by
        rw [show (⟨q i-1+2,by omega⟩ : Fin (q i+2)) = ⟨q i+1,by omega⟩ from Fin.ext hidx]
        exact hlast
      exact hx.elim Or.inr (fun h => Or.inl (h.trans hd'))
    have hab : (M.support q).Adj a b := by
      exact Or.inr ⟨i,q i,Or.inl ⟨M.vertexAt_position q i _,M.right_position q i⟩⟩
    have heH := cycle_contains_degree_two_edge hdeg (hH q)
    have heC := cycle_contains_degree_two_edge hdeg (hC q)
    have hcert := lift_localCertificate_subdivide hdeg hab (hH q) (hC q) heH heC hc
    have hn : 3 ≤ Fintype.card (GapVertex A q) := by
      rw [← (hH q).1.length_eq]
      exact (hH q).2.1
    have hg (x y : Option (GapVertex A q)) :
        (subdividedSupport (M.support q) a b).Adj x y ↔ (M.support r).Adj (e x) (e y) :=
      M.grow_adj q i hi x y
    have hGeom (order : List (GapToken A g))
        (ho : IsHamCycle (M.support q) (expandGapOrder q order))
        (hn' : IsHamCycle (M.support r) (expandGapOrder r order))
        (he : s(a,b) ∈ cycleEdgeFinset (expandGapOrder q order)) :
        cycleEdgeFinset ((subdivideCycle ho he).map e) = cycleEdgeFinset (expandGapOrder r order) := by
      let new := expandGapOrder r order
      have hback : IsHamCycle (subdividedSupport (M.support q) a b) (new.map e.symm) :=
        hn'.map_of_adj e.symm (fun {x y} h => (hg (e.symm x) (e.symm y)).mpr (by
          simpa only [Equiv.apply_symm_apply] using h))
      have hE := subdivided_cycle_edges_of_projection hn hback
      rw [show (new.map e.symm).filterMap id = expandGapOrder q order from
        expandGapOrder_project_append q i order] at hE
      have heq := (subdivideCycle_spec ho he).2.trans hE.symm
      have h3 := hback.2.1
      have hc3 := (subdivideCycle_spec ho he).1.2.1
      rw [cycle_edges_map_labels e (by omega), heq,← cycle_edges_map_labels e (by omega)]
      simp [List.map_map,Function.comp_def,new]
    exact (hcert.map_of_adj e (fun {x y} => (hg x y).mp)
      (subdivideCycle_spec (hH q) heH).1 (subdivideCycle_spec (hC q) heC).1).of_cycle_edges
        (hGeom H (hH q) (hH r) heH) (hGeom C (hC q) (hC r) heC)

def tokenIndex {A : Type u} {g : Nat} : GapToken A g → A ⊕ Fin g
  | .inl a => .inl a
  | .inr (i,_) => .inr i

private def vertexIndex {A : Type u} {g : Nat} {q : Fin g → Nat} : GapVertex A q → A ⊕ Fin g
  | .inl a => .inl a
  | .inr ⟨i,_⟩ => .inr i

private theorem token_mem_index {A : Type u} {g : Nat} {q : Fin g → Nat}
    {t : GapToken A g} {v : GapVertex A q} (h : v ∈ expandToken q t) :
    vertexIndex v = tokenIndex t := by
  cases t with
  | inl a =>
    obtain rfl := List.mem_singleton.mp h
    rfl
  | inr j =>
    obtain ⟨i,r⟩ := j
    have hm : v ∈ forwardGap A q i := by
      cases r <;> simpa [expandToken] using h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
    rfl

private theorem token_nodup {A : Type u} {g : Nat} (q : Fin g → Nat) (t : GapToken A g) :
    (expandToken q t).Nodup := by
  cases t with
  | inl a => simp [expandToken]
  | inr j =>
    obtain ⟨i,r⟩ := j
    have h : (forwardGap A q i).Nodup := by
      apply List.Nodup.map _ (List.nodup_finRange _)
      intro p q h
      exact Fin.ext (congrArg Prod.snd (Sum.inr.inj (congrArg gapLabel h)))
    cases r <;> simpa [expandToken] using h

private theorem token_covers {A : Type u} {g : Nat} {q : Fin g → Nat}
    {t : GapToken A g} {v : GapVertex A q} (h : vertexIndex v = tokenIndex t) :
    v ∈ expandToken q t := by
  cases t with
  | inl a =>
    cases v with
    | inl b => exact List.mem_singleton.mpr (congrArg Sum.inl (Sum.inl.inj h))
    | inr x => cases h
  | inr t =>
    obtain ⟨i,r⟩ := t
    cases v with
    | inl a => cases h
    | inr x =>
      obtain ⟨j,p⟩ := x
      have he : j = i := Sum.inr.inj h
      subst j
      have hm : Sum.inr ⟨i,p⟩ ∈ forwardGap A q i :=
        List.mem_map.mpr ⟨p,by simp,rfl⟩
      cases r <;> simpa [expandToken] using hm

/-- A decorated mark records the interval immediately after it in the
tour. A bare mark is followed by a retained edge of the marked graph. -/
abbrev DecoratedMark (A : Type u) (g : Nat) := A × Option (Fin g × Bool)

def gapTourTokens {A : Type u} {g : Nat} (marks : List (DecoratedMark A g)) :
    List (GapToken A g) :=
  marks.flatMap fun (a,gap) => .inl a :: (gap.map Sum.inr).toList

def MarkedGaps.tourStep (x y : DecoratedMark A g) : Prop :=
  match x.2 with
  | none => M.markedEdges.Adj x.1 y.1
  | some (i,false) => x.1 = M.left i ∧ y.1 = M.right i
  | some (i,true) => x.1 = M.right i ∧ y.1 = M.left i

private def expandMark (q : Fin g → Nat) (x : DecoratedMark A g) : List (GapVertex A q) :=
  .inl x.1 :: match x.2 with
  | none => []
  | some t => expandToken q (.inr t)

private theorem expandTour_eq {A : Type u} {g : Nat} (q : Fin g → Nat)
    (marks : List (DecoratedMark A g)) :
    expandGapOrder q (gapTourTokens marks) = marks.flatMap (expandMark q) := by
  induction marks with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨a,b⟩ := x
    cases b <;> simp [gapTourTokens,expandGapOrder,expandMark,expandToken] at ih ⊢ <;> exact ih

private theorem MarkedGaps.interval_order (q : Fin g → Nat) (i : Fin g) :
    (List.finRange (q i + 2)).map (M.vertexAt q i) =
      (Sum.inl (M.left i) :: forwardGap A q i) ++ [Sum.inl (M.right i)] := by
  rw [List.finRange_succ_last (n := q i+1),List.map_append,
    List.map_map,List.map_singleton,List.finRange_succ (n := q i),List.map_cons,List.map_map]
  have h0 : M.vertexAt q i ((0 : Fin (q i+1)).castSucc) = Sum.inl (M.left i) := by
    simp [MarkedGaps.vertexAt]
  have hlast : M.vertexAt q i (Fin.last (q i+1)) = Sum.inl (M.right i) := by
    simp [MarkedGaps.vertexAt]
  have hfun : ((M.vertexAt q i ∘ Fin.castSucc) ∘ Fin.succ) =
      (fun p : Fin (q i) => Sum.inr ⟨i,p⟩) := by
    funext p
    have hLt := p.isLt
    simp [MarkedGaps.vertexAt,Function.comp_def,Nat.ne_of_lt hLt]
  rw [show (M.vertexAt q i ∘ Fin.castSucc) 0 = _ from h0,hlast,hfun]
  rfl

private theorem MarkedGaps.interval_chain (q : Fin g → Nat) (i : Fin g) :
    ((Sum.inl (M.left i) :: forwardGap A q i) ++ [Sum.inl (M.right i)]).IsChain (M.support q).Adj := by
  rw [← M.interval_order q i,List.isChain_iff_getElem]
  intro j hj
  refine Or.inr ⟨i,j,Or.inl ⟨?_,?_⟩⟩
  all_goals
    simp only [List.getElem_map,List.getElem_finRange,M.vertexAt_position]
    rfl

/-- A forward interval occurring in an ambient walk realizes every
consecutive pair in its position numbering, including a zero-length gap. -/
theorem MarkedGaps.interval_of_chain (q : Fin g → Nat) (i : Fin g)
    {R : GapVertex A q → GapVertex A q → Prop}
    (h : (expandGapOrder q [.inl (M.left i),.inr (i,false),.inl (M.right i)]).IsChain R)
    {x y : GapVertex A q} {j : Nat}
    (hx : M.position q i x = some j) (hy : M.position q i y = some (j+1)) : R x y := by
  change ((Sum.inl (M.left i) :: forwardGap A q i) ++ [Sum.inl (M.right i)]).IsChain R at h
  rw [← M.interval_order q i,List.isChain_iff_getElem] at h
  have hy' := M.position_lt hy
  have hj : j+1 < ((List.finRange (q i+2)).map (M.vertexAt q i)).length := by
    simpa using hy'
  have he := h j hj
  simp only [List.getElem_map,List.getElem_finRange] at he
  change R (M.vertexAt q i ⟨j,by omega⟩) (M.vertexAt q i ⟨j+1,hy'⟩) at he
  rwa [← M.position_unique hx (by omega),← M.position_unique hy hy'] at he

private theorem MarkedGaps.expand_mark_step (q : Fin g → Nat) {x y : DecoratedMark A g}
    (hh : M.tourStep x y) :
    (expandMark q x ++ [Sum.inl y.1]).IsChain (M.support q).Adj := by
  obtain ⟨a,b⟩ := x
  cases b with
  | none => exact List.isChain_cons_cons.mpr ⟨Or.inl hh, by simp⟩
  | some t =>
    obtain ⟨i,rev⟩ := t
    cases rev
    · have hh : a = M.left i ∧ y.1 = M.right i := hh
      simpa only [expandMark,expandToken,Bool.false_eq_true,ite_false,hh.1,hh.2] using
        M.interval_chain q i
    · have hh : a = M.right i ∧ y.1 = M.left i := hh
      have he := (List.isChain_reverse.mpr (M.interval_chain q i)).imp
        (fun _ _ ha => (M.support q).adj_symm ha)
      simpa [expandMark,expandToken,hh.1,hh.2,List.reverse_append,List.reverse_cons,
        List.append_assoc] using he

private theorem MarkedGaps.expand_tour_chain (q : Fin g → Nat)
    (marks : List (DecoratedMark A g)) (last : DecoratedMark A g)
    (h : (marks ++ [last]).IsChain M.tourStep) :
    (marks.flatMap (expandMark q) ++ [Sum.inl last.1]).IsChain (M.support q).Adj := by
  induction marks with
  | nil => simp
  | cons x tail ih =>
    cases tail with
    | nil =>
      have he : M.tourStep x last := (List.isChain_cons_cons.mp h).1
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using M.expand_mark_step q he
    | cons y tail =>
      obtain ⟨hxy,ht⟩ := List.isChain_cons_cons.mp h
      have hl := M.expand_mark_step q hxy
      have hr := ih ht
      let rest := (expandMark q y).tail ++ tail.flatMap (expandMark q) ++ [Sum.inl last.1]
      have hr' : ([Sum.inl y.1] ++ rest).IsChain (M.support q).Adj := by
        simpa [rest,expandMark,List.append_assoc] using hr
      simpa [rest,expandMark,List.append_assoc] using
        hl.append_overlap hr' (by simp)

/-- The tour test is independent of lengths. The marks and interval names
occur once, and the cyclic order of decorated marks must follow the graph.
These facts imply Hamiltonicity at every vector, including zero intervals. -/
theorem MarkedGaps.hamCycle_of_tour [Fintype A] (hA : 3 ≤ Fintype.card A)
    (first : DecoratedMark A g) (rest : List (DecoratedMark A g))
    (hnd : ((gapTourTokens (first::rest)).map tokenIndex).Nodup)
    (hcover : ∀ x : A ⊕ Fin g, x ∈ (gapTourTokens (first::rest)).map tokenIndex)
    (hchain : ((first::rest) ++ [first]).IsChain M.tourStep)
    (q : Fin g → Nat) :
    IsHamCycle (M.support q) (expandGapOrder q (gapTourTokens (first::rest))) := by
  let l := gapTourTokens (first::rest)
  let p := expandGapOrder q l
  have hn : p.Nodup := by
    change ((l.map (expandToken q)).flatten).Nodup
    apply List.nodup_flatten.mpr
    constructor
    · intro xs hm
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
      exact token_nodup q t
    · rw [List.pairwise_map]
      have hp := List.nodup_iff_pairwise_ne.mp hnd
      rw [List.pairwise_map] at hp
      apply hp.imp
      intro t u ht v hv hw
      exact ht ((token_mem_index hv).symm.trans (token_mem_index hw))
  have hm (v : GapVertex A q) : v ∈ p := by
    obtain ⟨t,ht,he⟩ := List.mem_map.mp (hcover (vertexIndex v))
    exact List.mem_flatMap.mpr ⟨t,ht,token_covers he.symm⟩
  have hc : (p ++ [Sum.inl first.1]).IsChain (M.support q).Adj := by
    dsimp [p,l]
    rw [expandTour_eq]
    exact M.expand_tour_chain q _ _ hchain
  have hp : IsHamPath (M.support q) p := ⟨hn,hm,hc.left_of_append⟩
  have hn₃ : 3 ≤ p.length := by
    rw [hp.length_eq]
    exact hA.trans (Fintype.card_le_of_injective Sum.inl Sum.inl_injective)
  have hpos : 0 < p.length := by omega
  have hfirst : p[0]'hpos = Sum.inl first.1 := by
    have hh : p.head? = some (Sum.inl first.1) := by
      dsimp [p,l]
      rw [expandTour_eq]
      rfl
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hpos] at hh
    exact Option.some.inj hh
  refine ⟨hp,hn₃,hpos,?_⟩
  have hi : p.length-1+1 < (p ++ [Sum.inl first.1]).length := by simp; omega
  have he := (List.isChain_iff_getElem.mp hc) (p.length-1) hi
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ p.length)] at he
  rw [List.getElem_append_left (by omega : p.length-1 < p.length),
    List.getElem_append_right (le_refl _)] at he
  change (M.support q).Adj (p[p.length-1]'(by omega)) p[0]
  simpa only [hfirst,Nat.sub_self,List.getElem_cons_zero] using he

/-- Quantitative form of the free-vertex neighborhood calculation. -/
theorem MarkedGaps.free_degree [Fintype A] (q : Fin g → Nat) (i : Fin g) (p : Fin (q i)) :
    (M.support q).degree (.inr ⟨i,p⟩) = 2 := by
  let l := M.vertexAt q i ⟨p.val,by have := p.isLt; omega⟩
  let r := M.vertexAt q i ⟨p.val+2,by have := p.isLt; omega⟩
  have hne : l ≠ r := by
    intro h
    have hEq := congrArg (M.position q i) h
    rw [show M.position q i l = some p.val from M.vertexAt_position q i _,
      show M.position q i r = some (p.val+2) from M.vertexAt_position q i _] at hEq
    have hh := Option.some.inj hEq
    omega
  have hSet : (M.support q).neighborFinset (.inr ⟨i,p⟩) = {l,r} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset,M.free_neighbors]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rfl
  rw [←SimpleGraph.card_neighborFinset_eq_degree,hSet,Finset.card_pair hne]

end
end Kazazi

#print axioms Kazazi.MarkedGaps.free_degree
#print axioms Kazazi.MarkedGaps.interval_of_chain

#print axioms Kazazi.DecoratedMark
#print axioms Kazazi.tokenIndex

#print axioms Kazazi.gapTourTokens

#print axioms Kazazi.MarkedGaps.tourStep

#print axioms Kazazi.MarkedGaps.hamCycle_of_tour

#print axioms Kazazi.MarkedGaps.transport

#print axioms Kazazi.GapToken

#print axioms Kazazi.expandGapOrder
#print axioms Kazazi.labelGapLayout
#print axioms Kazazi.readGapToken
#print axioms Kazazi.expandGapOrder_map_layout
#print axioms Kazazi.reverseGapTokens
#print axioms Kazazi.read_reverseGapTokens

#print axioms Kazazi.expandGapOrder_project_append

#print axioms Kazazi.contractOrder_survivor_map

#print axioms Kazazi.MarkedGaps.contract_empty_adj

#print axioms Kazazi.MarkedGaps.grow_adj

#print axioms Kazazi.MarkedGaps.append_position

#print axioms Kazazi.MarkedGaps.fresh_neighbors

#print axioms Kazazi.MarkedGaps

#print axioms Kazazi.MarkedGaps.position
#print axioms Kazazi.MarkedGaps.vertexAt

#print axioms Kazazi.MarkedGaps.support

#print axioms Kazazi.MarkedGaps.free_neighbors

#print axioms Kazazi.gapLabel

#print axioms Kazazi.gapLabel_injective

#print axioms Kazazi.appendGapVertex

#print axioms Kazazi.gapLabel_append_old

#print axioms Kazazi.appendGapEquiv

#print axioms Kazazi.deleteUnitGapEquiv
#print axioms Kazazi.survivingSomeEquiv

#print axioms Kazazi.GapVertex

