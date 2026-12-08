import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Relation

/-!
# KazaziDefs: Core Definitions for Kazazi Conjecture 7.8 (arXiv:2610.05068v1)

This module defines the auditable core objects following Section 1 of
`review/MANUSCRITO.md` and Kazazi (`arXiv:2610.05068v1`, §§1, 7):
- Oriented Hamiltonian paths, undirected equivalence `SameHamPath`, and quotient `UndirHamPath`.
- Elementary backbite moves (`backbiteAt`, `LeftBackbiteStep`, `BackbiteStep`), exact
  reversibility with the same pivot, preservation of Hamiltonian paths, and reachability `BackbiteReach`.
- The Dirac minimum-degree condition `IsDirac` and its equivalence with `n / 2 ≤ deg` over `ℝ`
  and `⌈n / 2⌉ ≤ deg`.
- Edge finsets (`pathEdgeFinset`, `cycleEdgeFinset`), Hamiltonian cycles (`IsHamCycle`),
  openings (`IsOpening`), spanning 2-factors (`IsTwoFactor`), the symmetric edge metric `edgeBeta`,
  isomorphism transfer to `Fin n`, trivial base cases `n ≤ 3`, and the exact interface `LocalTheorem10`.
-/

namespace Kazazi

open Classical

section Core

variable {V W : Type*}

/-! ## 1. Hamiltonian Paths and Undirected Equivalence -/

/-- An oriented Hamiltonian path in a simple graph `G` on a finite vertex type `V`. -/
def IsHamPath [Fintype V] (G : SimpleGraph V) (p : List V) : Prop :=
  p.Nodup ∧ (∀ v : V, v ∈ p) ∧ p.IsChain G.Adj

/-- Undirected equivalence of Hamiltonian paths (identified up to reversal). -/
def SameHamPath (p q : List V) : Prop :=
  q = p ∨ q = p.reverse

lemma SameHamPath.refl (p : List V) : SameHamPath p p := Or.inl rfl

lemma SameHamPath.symm {p q : List V} (h : SameHamPath p q) : SameHamPath q p := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (List.reverse_reverse p).symm

lemma SameHamPath.trans {p q r : List V} (h1 : SameHamPath p q) (h2 : SameHamPath q r) :
    SameHamPath p r := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (List.reverse_reverse p)

lemma SameHamPath.length_eq {p q : List V} (h : SameHamPath p q) : p.length = q.length := by
  rcases h with rfl | rfl <;> simp

lemma IsHamPath.length_eq [Fintype V] {G : SimpleGraph V} {p : List V} (hp : IsHamPath G p) :
    p.length = Fintype.card V := by
  have h1 : p.toFinset = Finset.univ := by
    ext v
    simp [hp.2.1 v]
  rw [← List.toFinset_card_of_nodup hp.1, h1, Finset.card_univ]

lemma IsHamPath.reverse [Fintype V] {G : SimpleGraph V} {p : List V} (hp : IsHamPath G p) :
    IsHamPath G p.reverse := by
  refine ⟨List.nodup_reverse.mpr hp.1, fun v => List.mem_reverse.mpr (hp.2.1 v), ?_⟩
  rw [List.isChain_reverse]
  exact hp.2.2.imp (fun _ _ h => (G.adj_comm _ _).mp h)

lemma IsHamPath.of_sameHamPath [Fintype V] {G : SimpleGraph V} {p q : List V}
    (hp : IsHamPath G p) (h : SameHamPath p q) : IsHamPath G q := by
  rcases h with rfl | rfl
  · exact hp
  · exact hp.reverse

/-- Subtype of oriented Hamiltonian paths of `G`. -/
abbrev HamPath [Fintype V] (G : SimpleGraph V) := { p : List V // IsHamPath G p }

/-- Setoid identifying oriented Hamiltonian paths up to reversal. -/
def sameHamPathSetoid [Fintype V] (G : SimpleGraph V) : Setoid (HamPath G) where
  r p q := SameHamPath p.1 q.1
  iseqv := ⟨fun p => SameHamPath.refl p.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Vertices of the backbite reconfiguration graph `R(G)`: undirected Hamiltonian paths. -/
abbrev UndirHamPath [Fintype V] (G : SimpleGraph V) := Quotient (sameHamPathSetoid G)

/-! ## 2. Backbite Operations, Reversibility, and Preservation -/

/-- Reverses the prefix before pivot index `j`: `(p.take j).reverse ++ p.drop j`. -/
def backbiteAt (p : List V) (j : ℕ) : List V :=
  (p.take j).reverse ++ p.drop j

@[simp]
lemma backbiteAt_length (p : List V) (j : ℕ) : (backbiteAt p j).length = p.length := by
  simp [backbiteAt]
  omega

lemma backbiteAt_perm (p : List V) (j : ℕ) : (backbiteAt p j).Perm p := by
  unfold backbiteAt
  have h1 : ((p.take j).reverse ++ p.drop j).Perm (p.take j ++ p.drop j) :=
    (List.reverse_perm _).append_right _
  rwa [List.take_append_drop] at h1

lemma backbiteAt_involution (p : List V) {j : ℕ} (hj : j ≤ p.length) :
    backbiteAt (backbiteAt p j) j = p := by
  unfold backbiteAt
  have hlen : (p.take j).reverse.length = j := by simp [hj]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.reverse_reverse, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append, List.take_append_drop]

lemma backbiteAt_getElem_lt (p : List V) {j i : ℕ} (hi : i < j) (hj : j ≤ p.length) :
    (backbiteAt p j)[i]'(by rw [backbiteAt_length]; omega) = p[j - 1 - i]'(by omega) := by
  unfold backbiteAt
  have hlen : (p.take j).reverse.length = j := by simp [hj]
  rw [List.getElem_append_left (by omega)]
  simp [List.getElem_reverse, List.getElem_take, Nat.min_eq_left hj]

lemma backbiteAt_getElem_ge (p : List V) {j i : ℕ} (hji : j ≤ i) (hi : i < p.length) :
    (backbiteAt p j)[i]'(by rw [backbiteAt_length]; omega) = p[i]'hi := by
  unfold backbiteAt
  have hlen : (p.take j).reverse.length = j := by simp [Nat.le_of_lt (lt_of_le_of_lt hji hi)]
  rw [List.getElem_append_right (by omega)]
  simp [hlen, List.getElem_drop, Nat.add_sub_cancel' hji]

/-- Elementary left-endpoint backbite: active endpoint `p[0]` pivots on `p[j]` (`2 ≤ j < len`).
Note that the opposite endpoint `j = p.length - 1` is explicitly permitted when `p.length ≥ 3`. -/
def LeftBackbiteStep (G : SimpleGraph V) (p q : List V) : Prop :=
  ∃ (j : ℕ) (h0 : 0 < p.length) (hj : j < p.length),
    2 ≤ j ∧ G.Adj (p[0]'h0) (p[j]'hj) ∧ q = backbiteAt p j

/-- Full backbite step allowing activation at either endpoint and undirected identification. -/
def BackbiteStep (G : SimpleGraph V) (p q : List V) : Prop :=
  ∃ p' q', SameHamPath p p' ∧ SameHamPath q q' ∧ LeftBackbiteStep G p' q'

/-- Reflexive-transitive closure of `BackbiteStep G` (connectivity in `R(G)`). -/
abbrev BackbiteReach (G : SimpleGraph V) : List V → List V → Prop :=
  Relation.ReflTransGen (BackbiteStep G)

lemma isChain_backbiteAt {G : SimpleGraph V} {p : List V} (hch : p.IsChain G.Adj)
    {j : ℕ} (h0 : 0 < p.length) (hj : j < p.length) (_h2 : 2 ≤ j)
    (hadj : G.Adj (p[0]'h0) (p[j]'hj)) :
    (backbiteAt p j).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  rw [backbiteAt_length] at hi
  have hjle : j ≤ p.length := Nat.le_of_lt hj
  by_cases hlt : i + 1 < j
  · rw [backbiteAt_getElem_lt p (by omega) hjle, backbiteAt_getElem_lt p hlt hjle]
    have hstep := hch (j - 1 - (i + 1)) (by omega)
    have heq : j - 1 - (i + 1) + 1 = j - 1 - i := by omega
    simp only [heq] at hstep
    exact (G.adj_comm _ _).mp hstep
  · by_cases heq : i + 1 = j
    · rw [backbiteAt_getElem_lt p (by omega) hjle, backbiteAt_getElem_ge p (by omega) (by omega)]
      have hsub : j - 1 - i = 0 := by omega
      simp only [hsub, heq]
      exact hadj
    · rw [backbiteAt_getElem_ge p (by omega) (by omega),
          backbiteAt_getElem_ge p (by omega) (by omega)]
      exact hch i hi

lemma LeftBackbiteStep.preserves_isHamPath [Fintype V] {G : SimpleGraph V} {p q : List V}
    (hp : IsHamPath G p) (hstep : LeftBackbiteStep G p q) : IsHamPath G q := by
  rcases hstep with ⟨j, h0, hj, h2, hadj, rfl⟩
  have hperm := backbiteAt_perm p j
  refine ⟨hperm.nodup_iff.mpr hp.1, fun v => hperm.mem_iff.mpr (hp.2.1 v), ?_⟩
  exact isChain_backbiteAt hp.2.2 h0 hj h2 hadj

/-- Exact reversibility of a left backbite using the **same pivot index `j`**. -/
lemma LeftBackbiteStep.symm {G : SimpleGraph V} {p q : List V}
    (hch : p.IsChain G.Adj) (hstep : LeftBackbiteStep G p q) :
    LeftBackbiteStep G q p := by
  rcases hstep with ⟨j, h0, hj, h2, _, rfl⟩
  have hlen : (backbiteAt p j).length = p.length := backbiteAt_length p j
  refine ⟨j, by omega, by omega, h2, ?_, (backbiteAt_involution p (Nat.le_of_lt hj)).symm⟩
  rw [backbiteAt_getElem_lt p (by omega) (Nat.le_of_lt hj),
      backbiteAt_getElem_ge p (le_refl j) hj]
  rw [List.isChain_iff_getElem] at hch
  have hstep' := hch (j - 1) (by omega)
  have heq : j - 1 + 1 = j := by omega
  simp only [Nat.sub_zero, heq] at hstep' ⊢
  exact hstep'

lemma BackbiteStep.preserves_isHamPath [Fintype V] {G : SimpleGraph V} {p q : List V}
    (hp : IsHamPath G p) (hstep : BackbiteStep G p q) : IsHamPath G q := by
  rcases hstep with ⟨p', q', hpp', hqq', hleft⟩
  exact (hleft.preserves_isHamPath (hp.of_sameHamPath hpp')).of_sameHamPath hqq'.symm

lemma BackbiteStep.symm [Fintype V] {G : SimpleGraph V} {p q : List V}
    (hp : IsHamPath G p) (hstep : BackbiteStep G p q) : BackbiteStep G q p := by
  rcases hstep with ⟨p', q', hpp', hqq', hleft⟩
  have hp' := hp.of_sameHamPath hpp'
  exact ⟨q', p', hqq', hpp', hleft.symm hp'.2.2⟩

lemma BackbiteStep.of_left {G : SimpleGraph V} {p q : List V} (h : LeftBackbiteStep G p q) :
    BackbiteStep G p q :=
  ⟨p, q, SameHamPath.refl p, SameHamPath.refl q, h⟩

lemma BackbiteStep.compat_sameHamPath {G : SimpleGraph V} {p₁ p₂ q₁ q₂ : List V}
    (hp : SameHamPath p₁ p₂) (hq : SameHamPath q₁ q₂) (hstep : BackbiteStep G p₁ q₁) :
    BackbiteStep G p₂ q₂ := by
  rcases hstep with ⟨p', q', hpp', hqq', hleft⟩
  exact ⟨p', q', hp.symm.trans hpp', hq.symm.trans hqq', hleft⟩

lemma BackbiteReach.preserves_isHamPath [Fintype V] {G : SimpleGraph V} {p q : List V}
    (hp : IsHamPath G p) (hr : BackbiteReach G p q) : IsHamPath G q := by
  induction hr with
  | refl => exact hp
  | tail _ hstep ih => exact hstep.preserves_isHamPath ih

lemma BackbiteReach.symm [Fintype V] {G : SimpleGraph V} {p q : List V}
    (hp : IsHamPath G p) (hr : BackbiteReach G p q) : BackbiteReach G q p := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    have hb := BackbiteReach.preserves_isHamPath hp hab
    exact Relation.ReflTransGen.head (hbc.symm hb) ih

lemma BackbiteReach.of_sameHamPath_left {G : SimpleGraph V} {p p' q : List V}
    (h : SameHamPath p p') (hr : BackbiteReach G p' q) (hne : p' ≠ q) :
    BackbiteReach G p q := by
  rcases Relation.ReflTransGen.cases_head hr with heq | ⟨u, hpu, huq⟩
  · exact (hne heq).elim
  · exact Relation.ReflTransGen.head (hpu.compat_sameHamPath h.symm (SameHamPath.refl _)) huq

/-- Undirected reachability relation: `p` and `q` lie in the same connected component of `R(G)`.
Notice that `SameHamPath p q` represents the SAME vertex of `R(G)` (0 backbites). -/
def SameComponent (G : SimpleGraph V) (p q : List V) : Prop :=
  ∃ p' q', SameHamPath p p' ∧ SameHamPath q q' ∧ BackbiteReach G p' q'

lemma SameComponent.refl (G : SimpleGraph V) (p : List V) : SameComponent G p p :=
  ⟨p, p, SameHamPath.refl p, SameHamPath.refl p, Relation.ReflTransGen.refl⟩

lemma SameComponent.of_sameHamPath (G : SimpleGraph V) {p q : List V} (h : SameHamPath p q) :
    SameComponent G p q :=
  ⟨q, q, h, SameHamPath.refl q, Relation.ReflTransGen.refl⟩

lemma SameComponent.of_step {G : SimpleGraph V} {p q : List V} (h : BackbiteStep G p q) :
    SameComponent G p q :=
  ⟨p, q, SameHamPath.refl p, SameHamPath.refl q, Relation.ReflTransGen.single h⟩

lemma SameComponent.of_reach {G : SimpleGraph V} {p q : List V} (h : BackbiteReach G p q) :
    SameComponent G p q :=
  ⟨p, q, SameHamPath.refl p, SameHamPath.refl q, h⟩

lemma SameComponent.symm [Fintype V] {G : SimpleGraph V} {p q : List V}
    (hp : IsHamPath G p) (h : SameComponent G p q) : SameComponent G q p := by
  rcases h with ⟨p', q', hpp', hqq', hr⟩
  exact ⟨q', p', hqq', hpp', BackbiteReach.symm (hp.of_sameHamPath hpp') hr⟩

lemma SameComponent.trans {G : SimpleGraph V} {p q r : List V}
    (h1 : SameComponent G p q) (h2 : SameComponent G q r) : SameComponent G p r := by
  rcases h1 with ⟨p', q₁, hpp', hqq₁, hr1⟩
  rcases h2 with ⟨q₂, r', hqq₂, hrr', hr2⟩
  have hq : SameHamPath q₁ q₂ := hqq₁.symm.trans hqq₂
  by_cases heq : q₂ = r'
  · subst heq
    exact ⟨p', q₁, hpp', hrr'.trans hq.symm, hr1⟩
  · have hr2' : BackbiteReach G q₁ r' := BackbiteReach.of_sameHamPath_left hq hr2 heq
    exact ⟨p', r', hpp', hrr', hr1.trans hr2'⟩

/-- Lifted adjacency relation on `UndirHamPath G` (the edges of `R(G)`). -/
def BackbiteRel [Fintype V] (G : SimpleGraph V) : UndirHamPath G → UndirHamPath G → Prop :=
  Quotient.lift₂ (fun p q => BackbiteStep G p.1 q.1) (by
    intro p₁ q₁ p₂ q₂ hp hq
    exact propext ⟨fun h => h.compat_sameHamPath hp hq, fun h => h.compat_sameHamPath hp.symm hq.symm⟩)

lemma BackbiteRel.symm [Fintype V] {G : SimpleGraph V} {x y : UndirHamPath G}
    (h : BackbiteRel G x y) : BackbiteRel G y x := by
  induction x using Quotient.inductionOn with | _ p =>
  induction y using Quotient.inductionOn with | _ q =>
  exact BackbiteStep.symm p.2 h

/-- Connectivity of `R(G)` on the quotient `UndirHamPath G` coincides with `SameComponent`. -/
lemma reflTransGen_backbiteRel_iff [Fintype V] {G : SimpleGraph V} (p q : HamPath G) :
    Relation.ReflTransGen (BackbiteRel G) ⟦p⟧ ⟦q⟧ ↔ SameComponent G p.1 q.1 := by
  constructor
  · intro h
    have aux : ∀ x y : UndirHamPath G, Relation.ReflTransGen (BackbiteRel G) x y →
        ∀ (a b : HamPath G), x = ⟦a⟧ → y = ⟦b⟧ → SameComponent G a.1 b.1 := by
      intro x y hxy
      induction hxy with
      | refl =>
        intro a b ha hb
        have heq : (⟦a⟧ : UndirHamPath G) = ⟦b⟧ := ha.symm.trans hb
        exact SameComponent.of_sameHamPath G (Quotient.exact heq)
      | @tail y z hxy hyz ih =>
        intro a b ha hb
        induction y using Quotient.inductionOn with | _ m =>
        have h1 : SameComponent G a.1 m.1 := ih a m ha rfl
        have h2 : BackbiteRel G ⟦m⟧ ⟦b⟧ := by rwa [← hb]
        exact h1.trans (SameComponent.of_step h2)
    exact aux ⟦p⟧ ⟦q⟧ h p q rfl rfl
  · rintro ⟨p', q', hpp', hqq', hr⟩
    have hp' : IsHamPath G p' := p.2.of_sameHamPath hpp'
    have hq' : IsHamPath G q' := q.2.of_sameHamPath hqq'
    have h1 : (⟦p⟧ : UndirHamPath G) = ⟦⟨p', hp'⟩⟧ := Quotient.sound hpp'
    have h2 : (⟦q⟧ : UndirHamPath G) = ⟦⟨q', hq'⟩⟧ := Quotient.sound hqq'
    rw [h1, h2]
    clear h1 h2 hpp' hqq' p q
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hpb hbc ih =>
      have hb : IsHamPath G b := BackbiteReach.preserves_isHamPath hp' hpb
      exact Relation.ReflTransGen.tail (ih hb) hbc

/-! ## 3. The Dirac Minimum-Degree Condition -/

/-- Dirac's condition `δ(G) ≥ ⌈n / 2⌉`, stated directly as `n ≤ 2 * deg_G(v)` for all `v`. -/
noncomputable def IsDirac [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ v : V, Fintype.card V ≤ 2 * G.degree v

lemma isDirac_iff_ceil_nat [Fintype V] (G : SimpleGraph V) :
    IsDirac G ↔ ∀ v : V, (Fintype.card V + 1) / 2 ≤ G.degree v := by
  unfold IsDirac
  constructor <;> intro h v <;> have hv := h v <;> omega

lemma isDirac_iff_real [Fintype V] (G : SimpleGraph V) :
    IsDirac G ↔ ∀ v : V, ((Fintype.card V : ℝ) / 2) ≤ (G.degree v : ℝ) := by
  unfold IsDirac
  constructor
  · intro h v
    have hv : (Fintype.card V : ℝ) ≤ (2 * G.degree v : ℕ) := Nat.cast_le.mpr (h v)
    push_cast at hv
    linarith
  · intro h v
    have hv := h v
    have h2 : (Fintype.card V : ℝ) ≤ ((2 * G.degree v : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp h2

lemma isDirac_iff_nat_ceil_real [Fintype V] (G : SimpleGraph V) :
    IsDirac G ↔ ∀ v : V, Nat.ceil ((Fintype.card V : ℝ) / 2) ≤ G.degree v := by
  rw [isDirac_iff_real]
  constructor
  · intro h v
    exact Nat.ceil_le.mpr (h v)
  · intro h v
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (h v))

/-! ## 4. Edge Finsets, Hamiltonian Cycles, Openings, 2-Factors, and Metric β -/

/-- The finset of undirected edges of a path `p`. -/
noncomputable def pathEdgeFinset : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | a :: b :: t => insert s(a, b) (pathEdgeFinset (b :: t))

/-- The finset of undirected edges of a cyclic list `c` (including its closing edge). -/
noncomputable def cycleEdgeFinset (c : List V) : Finset (Sym2 V) :=
  (c.zip (c.rotate 1)).map (fun x => s(x.1, x.2)) |>.toFinset

lemma mem_pathEdgeFinset_iff (p : List V) (e : Sym2 V) :
    e ∈ pathEdgeFinset p ↔
      ∃ (i : ℕ) (hi : i + 1 < p.length), e = s(p[i]'(by omega), p[i + 1]'hi) := by
  induction p with
  | nil => simp [pathEdgeFinset]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdgeFinset]
    | cons b r =>
      simp only [pathEdgeFinset, Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr ⟨i, by simpa using Nat.lt_of_succ_lt_succ hi, rfl⟩

lemma pathEdgeFinset_reverse (p : List V) : pathEdgeFinset p.reverse = pathEdgeFinset p := by
  ext e
  rw [mem_pathEdgeFinset_iff, mem_pathEdgeFinset_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_reverse] at hi
    refine ⟨p.length - 2 - i, by omega, ?_⟩
    simp only [List.getElem_reverse]
    have h1 : p.length - 1 - i = p.length - 2 - i + 1 := by omega
    have h2 : p.length - 1 - (i + 1) = p.length - 2 - i := by omega
    simp only [h1, h2]
    exact Sym2.eq_swap
  · rintro ⟨i, hi, rfl⟩
    refine ⟨p.length - 2 - i, by rw [List.length_reverse]; omega, ?_⟩
    simp only [List.getElem_reverse]
    have h1 : p.length - 1 - (p.length - 2 - i) = i + 1 := by omega
    have h2 : p.length - 1 - (p.length - 2 - i + 1) = i := by omega
    simp only [h1, h2]
    exact Sym2.eq_swap

lemma mem_cycleEdgeFinset_iff {c : List V} (hc : 0 < c.length) (e : Sym2 V) :
    e ∈ cycleEdgeFinset c ↔
      ∃ (i : ℕ) (hi : i < c.length), e = s(c[i]'hi, c[(i + 1) % c.length]'(Nat.mod_lt _ hc)) := by
  unfold cycleEdgeFinset
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    rw [List.mem_iff_getElem] at hxy
    rcases hxy with ⟨i, hi, hget⟩
    have hlen : (c.zip (c.rotate 1)).length = c.length := by simp
    have hic : i < c.length := by omega
    rw [List.getElem_zip] at hget
    have hx : x = c[i]'hic := (Prod.mk.inj hget).1.symm
    have hy : y = (c.rotate 1)[i]'(by simp; exact hic) := (Prod.mk.inj hget).2.symm
    rw [List.getElem_rotate] at hy
    exact ⟨i, hic, by simp [hx, hy]⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(c[i]'hi, c[(i + 1) % c.length]'(Nat.mod_lt _ hc)), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hi], ?_⟩
    rw [List.getElem_zip, List.getElem_rotate]

lemma cycleEdgeFinset_eq_insert_pathEdgeFinset {c : List V} (hc : 2 ≤ c.length) :
    cycleEdgeFinset c = insert s(c[c.length - 1]'(by omega), c[0]'(by omega)) (pathEdgeFinset c) := by
  ext e
  rw [mem_cycleEdgeFinset_iff (by omega), Finset.mem_insert, mem_pathEdgeFinset_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hlast : i + 1 < c.length
    · right
      refine ⟨i, hlast, ?_⟩
      simp [Nat.mod_eq_of_lt hlast]
    · left
      have heq : i = c.length - 1 := by omega
      have hmod : (c.length - 1 + 1) % c.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [heq, hmod]
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · refine ⟨c.length - 1, by omega, ?_⟩
      have hmod : (c.length - 1 + 1) % c.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hmod]
    · refine ⟨i, by omega, ?_⟩
      simp [Nat.mod_eq_of_lt hi]

lemma cycleEdgeFinset_rotate (c : List V) (r : ℕ) :
    cycleEdgeFinset (c.rotate r) = cycleEdgeFinset c := by
  by_cases hc : c.length = 0
  · have : c = [] := List.eq_nil_of_length_eq_zero hc
    subst this; simp [cycleEdgeFinset]
  · have hpos : 0 < c.length := Nat.pos_of_ne_zero hc
    have hpos' : 0 < (c.rotate r).length := by simpa using hpos
    ext e
    rw [mem_cycleEdgeFinset_iff hpos', mem_cycleEdgeFinset_iff hpos]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hic : i < c.length := by simpa using hi
      refine ⟨(i + r) % c.length, Nat.mod_lt _ hpos, ?_⟩
      simp only [List.length_rotate, List.getElem_rotate]
      have hmod : ((i + r) % c.length + 1) % c.length = ((i + 1) % c.length + r) % c.length := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega
      simp only [hmod]
    · rintro ⟨i, hi, rfl⟩
      let j := (i + (c.length - r % c.length)) % c.length
      have hj : j < (c.rotate r).length := by rw [List.length_rotate]; exact Nat.mod_lt _ hpos
      refine ⟨j, hj, ?_⟩
      simp only [List.length_rotate, List.getElem_rotate]
      have h1 : (j + r) % c.length = i := by
        dsimp only [j]
        have hrle : r % c.length ≤ c.length := Nat.le_of_lt (Nat.mod_lt r hpos)
        have hdiv : (r - r % c.length) % c.length = 0 := by
          have := Nat.div_add_mod r c.length
          have hsub : r - r % c.length = c.length * (r / c.length) := by omega
          rw [hsub, Nat.mul_mod_right]
        have hsum : i + (c.length - r % c.length) + r = (i + c.length) + (r - r % c.length) := by
          have := Nat.mod_le r c.length
          omega
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mod, hdiv,
            Nat.add_zero, Nat.mod_mod, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have h2 : ((j + 1) % c.length + r) % c.length = (i + 1) % c.length := by
        rw [Nat.mod_add_mod]
        have hrew : j + 1 + r = (j + r) + 1 := by omega
        rw [hrew, ← Nat.mod_add_mod (j + r), h1]
      simp only [h1, h2]

lemma cycleEdgeFinset_reverse (c : List V) :
    cycleEdgeFinset c.reverse = cycleEdgeFinset c := by
  by_cases hc : c.length < 2
  · cases c with
    | nil => simp [cycleEdgeFinset]
    | cons a t =>
      cases t with
      | nil => simp [cycleEdgeFinset]
      | cons b r => simp at hc
  · have h2 : 2 ≤ c.length := by omega
    rw [cycleEdgeFinset_eq_insert_pathEdgeFinset (by simpa using h2),
        cycleEdgeFinset_eq_insert_pathEdgeFinset h2, pathEdgeFinset_reverse]
    simp only [List.length_reverse, List.getElem_reverse, Nat.sub_zero, Nat.sub_self]
    rw [Sym2.eq_swap]

/-- A Hamiltonian cycle represented as a cyclic vertex list of length `≥ 3`. -/
def IsHamCycle [Fintype V] (G : SimpleGraph V) (c : List V) : Prop :=
  IsHamPath G c ∧ 3 ≤ c.length ∧ ∃ (h0 : 0 < c.length), G.Adj (c[c.length - 1]'(by omega)) (c[0]'h0)

lemma IsHamCycle.adj_next [Fintype V] {G : SimpleGraph V} {c : List V} (hc : IsHamCycle G c)
    (k : ℕ) (hk : k < c.length) :
    G.Adj (c[k]'hk) (c[(k + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
  rcases hc with ⟨hp, h3, h0, hclose⟩
  by_cases hlt : k + 1 < c.length
  · simp only [Nat.mod_eq_of_lt hlt]
    exact (List.isChain_iff_getElem.mp hp.2.2) k hlt
  · have hk' : k = c.length - 1 := by omega
    have hmod : (c.length - 1 + 1) % c.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hk', hmod]
    exact hclose

lemma IsHamCycle.rotate [Fintype V] {G : SimpleGraph V} {c : List V} (hc : IsHamCycle G c) (r : ℕ) :
    IsHamCycle G (c.rotate r) := by
  have hstep := hc.adj_next
  rcases hc with ⟨hp, h3, h0, _⟩
  have hperm := List.rotate_perm c r
  refine ⟨⟨hperm.nodup_iff.mpr hp.1, fun v => hperm.mem_iff.mpr (hp.2.1 v), ?_⟩,
          by simpa using h3, by simpa using h0, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_rotate] at hi
    simp only [List.getElem_rotate]
    have hmod : (i + 1 + r) % c.length = ((i + r) % c.length + 1) % c.length := by
      rw [Nat.add_mod ((i + r) % c.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    simp only [hmod]
    exact hstep ((i + r) % c.length) (Nat.mod_lt _ h0)
  · simp only [List.length_rotate, List.getElem_rotate, Nat.zero_add]
    have hmod : r % c.length = ((c.length - 1 + r) % c.length + 1) % c.length := by
      rw [Nat.add_mod ((c.length - 1 + r) % c.length), Nat.mod_mod, ← Nat.add_mod]
      have hsum : c.length - 1 + r + 1 = r + c.length := by omega
      rw [hsum, Nat.add_mod_right]
    simp only [hmod]
    exact hstep ((c.length - 1 + r) % c.length) (Nat.mod_lt _ h0)

lemma IsHamCycle.reverse [Fintype V] {G : SimpleGraph V} {c : List V} (hc : IsHamCycle G c) :
    IsHamCycle G c.reverse := by
  rcases hc with ⟨hp, h3, h0, hclose⟩
  refine ⟨hp.reverse, by simpa using h3, by simpa using h0, ?_⟩
  simp only [List.length_reverse, List.getElem_reverse, Nat.sub_self, Nat.sub_zero]
  exact (G.adj_comm _ _).mp hclose

/-- `p` is an opening of Hamiltonian cycle `c` if `p` is a Hamiltonian path whose edges together
with its endpoint pair form `cycleEdgeFinset c`. -/
def IsOpening [Fintype V] (G : SimpleGraph V) (p c : List V) : Prop :=
  IsHamPath G p ∧ ∃ (h0 : 0 < p.length),
    insert s(p[p.length - 1]'(by omega), p[0]'h0) (pathEdgeFinset p) = cycleEdgeFinset c

lemma IsHamCycle.isOpening_self [Fintype V] {G : SimpleGraph V} {c : List V}
    (hc : IsHamCycle G c) : IsOpening G c c := by
  have h3 := hc.2.1
  refine ⟨hc.1, by omega, ?_⟩
  exact (cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega)).symm

lemma IsHamCycle.isOpening_rotate [Fintype V] {G : SimpleGraph V} {c : List V}
    (hc : IsHamCycle G c) (r : ℕ) : IsOpening G (c.rotate r) c := by
  have hrot := hc.rotate r
  have h3 := hrot.2.1
  refine ⟨hrot.1, by omega, ?_⟩
  rw [← cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega), cycleEdgeFinset_rotate]

lemma IsOpening.of_sameHamPath [Fintype V] {G : SimpleGraph V} {p q c : List V}
    (hp : IsOpening G p c) (h : SameHamPath p q) : IsOpening G q c := by
  rcases h with rfl | rfl
  · exact hp
  · rcases hp with ⟨hpath, h0, hins⟩
    refine ⟨hpath.reverse, by simpa using h0, ?_⟩
    rw [pathEdgeFinset_reverse]
    simp only [List.length_reverse, List.getElem_reverse, Nat.sub_self, Nat.sub_zero]
    rw [Sym2.eq_swap]
    exact hins

/-- Spanning 2-factor of `G`: a spanning subgraph in which every vertex has degree 2. -/
noncomputable def IsTwoFactor [Fintype V] (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ v : V, F.degree v = 2

lemma IsTwoFactor.card_edgeFinset [Fintype V] {G F : SimpleGraph V} (hF : IsTwoFactor G F) :
    F.edgeFinset.card = Fintype.card V := by
  have hsum := F.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v : V, F.degree v = 2 * Fintype.card V := by
    simp [hF.2, mul_comm]
  omega

/-- Asymmetric edge-difference count `β(S, T) = |S \ T|` between edge finsets. -/
noncomputable def edgeBeta (S T : Finset (Sym2 V)) : ℕ :=
  (S \ T).card

lemma edgeBeta_symm {S T : Finset (Sym2 V)} (hcard : S.card = T.card) :
    edgeBeta S T = edgeBeta T S := by
  unfold edgeBeta
  have h1 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
  have h2 : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at h2
  omega

lemma edgeBeta_triangle (R S T : Finset (Sym2 V)) :
    edgeBeta R T ≤ edgeBeta R S + edgeBeta S T := by
  unfold edgeBeta
  have hsub : R \ T ⊆ (R \ S) ∪ (S \ T) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases hS : e ∈ S
    · exact Or.inr ⟨hS, he.2⟩
    · exact Or.inl ⟨he.1, hS⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

lemma IsTwoFactor.edgeBeta_symm [Fintype V] {G S T : SimpleGraph V}
    (hS : IsTwoFactor G S) (hT : IsTwoFactor G T) :
    edgeBeta S.edgeFinset T.edgeFinset = edgeBeta T.edgeFinset S.edgeFinset :=
  Kazazi.edgeBeta_symm (hS.card_edgeFinset.trans hT.card_edgeFinset.symm)

/-! ## 5. Isomorphism Transfer to `Fin n` -/

/-- Pull back a simple graph along an equivalence `e : W ≃ V`. -/
def comapGraph (e : W ≃ V) (G : SimpleGraph V) : SimpleGraph W :=
  G.comap e

lemma comapGraph_degree [Fintype V] [Fintype W] (e : W ≃ V) (G : SimpleGraph V) (w : W) :
    (comapGraph e G).degree w = G.degree (e w) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    simpa [comapGraph, SimpleGraph.comap_adj] using hy

lemma isDirac_comap [Fintype V] [Fintype W] (e : W ≃ V) {G : SimpleGraph V} (hD : IsDirac G) :
    IsDirac (comapGraph e G) := by
  intro w
  rw [comapGraph_degree, Fintype.card_congr e]
  exact hD (e w)

lemma isHamPath_map_equiv [Fintype V] [Fintype W] (e : W ≃ V) {G : SimpleGraph V} {p : List W}
    (hp : IsHamPath (comapGraph e G) p) : IsHamPath G (p.map e) := by
  refine ⟨hp.1.map e.injective, fun v => ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨e.symm v, hp.2.1 (e.symm v), e.apply_symm_apply v⟩
  · rw [List.isChain_map]
    exact hp.2.2

lemma isHamPath_map_symm [Fintype V] [Fintype W] (e : W ≃ V) {G : SimpleGraph V} {p : List V}
    (hp : IsHamPath G p) : IsHamPath (comapGraph e G) (p.map e.symm) := by
  refine ⟨hp.1.map e.symm.injective, fun w => ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨e w, hp.2.1 (e w), e.symm_apply_apply w⟩
  · rw [List.isChain_map]
    exact hp.2.2.imp (fun a b hab => by
      simp only [comapGraph, SimpleGraph.comap_adj, Equiv.apply_symm_apply]
      exact hab)

lemma backbiteAt_map (f : W → V) (p : List W) (j : ℕ) :
    (backbiteAt p j).map f = backbiteAt (p.map f) j := by
  simp [backbiteAt, List.map_append, List.map_reverse, List.map_take, List.map_drop]

lemma SameHamPath.map (f : W → V) {p q : List W} (h : SameHamPath p q) :
    SameHamPath (p.map f) (q.map f) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (List.map_reverse)

lemma BackbiteStep.map_equiv (e : W ≃ V) {G : SimpleGraph V} {p q : List W}
    (h : BackbiteStep (comapGraph e G) p q) :
    BackbiteStep G (p.map e) (q.map e) := by
  rcases h with ⟨p', q', hpp', hqq', j, h0, hj, h2, hadj, rfl⟩
  refine ⟨p'.map e, (backbiteAt p' j).map e, hpp'.map e, hqq'.map e,
          j, by simpa using h0, by simpa using hj, h2, ?_, backbiteAt_map e p' j⟩
  simpa only [List.getElem_map, comapGraph, SimpleGraph.comap_adj] using hadj

lemma BackbiteReach.map_equiv (e : W ≃ V) {G : SimpleGraph V} {p q : List W}
    (hr : BackbiteReach (comapGraph e G) p q) :
    BackbiteReach G (p.map e) (q.map e) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep.map_equiv e)

lemma SameComponent.map_equiv (e : W ≃ V) {G : SimpleGraph V} {p q : List W}
    (h : SameComponent (comapGraph e G) p q) :
    SameComponent G (p.map e) (q.map e) := by
  rcases h with ⟨p', q', hpp', hqq', hr⟩
  exact ⟨p'.map e, q'.map e, hpp'.map e, hqq'.map e, BackbiteReach.map_equiv e hr⟩

/-- Transfer of backbite connectivity from `Fin n` to any finite vertex type `V`. -/
theorem connected_of_fin [Fintype V] (G : SimpleGraph V) (hD : IsDirac G)
    (hFin : ∀ (H : SimpleGraph (Fin (Fintype.card V))), IsDirac H →
      ∀ p q : List (Fin (Fintype.card V)), IsHamPath H p → IsHamPath H q →
        SameComponent H p q) :
    ∀ p q : List V, IsHamPath G p → IsHamPath G q → SameComponent G p q := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  intro p q hp hq
  have h1 := hFin (comapGraph e G) (isDirac_comap e hD)
    (p.map e.symm) (q.map e.symm) (isHamPath_map_symm e hp) (isHamPath_map_symm e hq)
  have h2 := h1.map_equiv e
  simpa [List.map_map] using h2

/-! ## 6. Trivial Base Orders `n ≤ 3` -/

/-- For `n ≤ 3`, any two Hamiltonian paths of a Dirac graph lie in the same component of `R(G)`. -/
theorem dirac_connected_le_three [Fintype V] (G : SimpleGraph V) (hD : IsDirac G)
    (hle : Fintype.card V ≤ 3) :
    ∀ p q : List V, IsHamPath G p → IsHamPath G q → SameComponent G p q := by
  intro p q hp hq
  have hlp : p.length = Fintype.card V := hp.length_eq
  have hlq : q.length = Fintype.card V := hq.length_eq
  have hperm : p.Perm q := by
    refine (List.perm_ext_iff_of_nodup hp.1 hq.1).mpr (fun v => ?_)
    exact ⟨fun _ => hq.2.1 v, fun _ => hp.2.1 v⟩
  match p with
  | [] =>
    simp only [List.length_nil] at hlp
    have : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact SameComponent.refl G []
  | [a] =>
    simp only [List.length_singleton] at hlp
    have hlen1 : q.length = 1 := by omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨b, rfl⟩
    have hmem : b ∈ [a] := hperm.symm.mem_iff.mp (by simp)
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact SameComponent.refl G [b]
  | [a, b] =>
    simp only [List.length_cons, List.length_nil] at hlp
    have hlen2 : q.length = 2 := by omega
    rcases List.length_eq_two.mp hlen2 with ⟨x, y, rfl⟩
    have hpx : x ∈ [a, b] := hperm.symm.mem_iff.mp (by simp)
    have hpy : y ∈ [a, b] := hperm.symm.mem_iff.mp (by simp)
    have hxy : x ≠ y := by simpa using hq.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx hpy
    rcases hpx with rfl | rfl <;> rcases hpy with rfl | rfl
    · exact (hxy rfl).elim
    · exact SameComponent.refl G [x, y]
    · exact SameComponent.of_sameHamPath G (Or.inr rfl)
    · exact (hxy rfl).elim
  | [a, b, c] =>
    simp only [List.length_cons, List.length_nil] at hlp
    have hcard : Fintype.card V = 3 := by omega
    have hK3 : ∀ u v : V, u ≠ v → G.Adj u v := by
      intro u v huv
      have hdeg : 2 ≤ (G.neighborFinset u).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        have := hD u; omega
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_erase]
        exact ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩
      have hcard_er : (Finset.univ.erase u : Finset V).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
      have heq : G.neighborFinset u = Finset.univ.erase u :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hv : v ∈ G.neighborFinset u := by
        rw [heq, Finset.mem_erase]
        exact ⟨huv.symm, Finset.mem_univ v⟩
      exact (SimpleGraph.mem_neighborFinset G u v).mp hv
    have hnodup : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      have := hp.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      exact ⟨this.1.1, this.1.2, this.2.1⟩
    have h_abc_bac : SameComponent G [a, b, c] [b, a, c] := by
      refine SameComponent.of_step (BackbiteStep.of_left ⟨2, by simp, by simp, le_refl 2, ?_, rfl⟩)
      exact hK3 a c hnodup.2.1
    have h_abc_bca : SameComponent G [a, b, c] [b, c, a] := by
      have h1 : SameComponent G [a, b, c] [c, b, a] := SameComponent.of_sameHamPath G (Or.inr rfl)
      have h2 : SameComponent G [c, b, a] [b, c, a] := by
        refine SameComponent.of_step (BackbiteStep.of_left ⟨2, by simp, by simp, le_refl 2, ?_, rfl⟩)
        exact hK3 c a hnodup.2.1.symm
      exact h1.trans h2
    have hlen3 : q.length = 3 := by omega
    rcases List.length_eq_three.mp hlen3 with ⟨x, y, z, rfl⟩
    have hx : x ∈ [a, b, c] := hperm.symm.mem_iff.mp (by simp)
    have hy : y ∈ [a, b, c] := hperm.symm.mem_iff.mp (by simp)
    have hz : z ∈ [a, b, c] := hperm.symm.mem_iff.mp (by simp)
    have hqnd : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      have := hq.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      exact ⟨this.1.1, this.1.2, this.2.1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
    all_goals try exact (hqnd.1 rfl).elim
    all_goals try exact (hqnd.2.1 rfl).elim
    all_goals try exact (hqnd.2.2 rfl).elim
    · exact SameComponent.refl G [x, y, z]
    · exact h_abc_bca.trans (SameComponent.of_sameHamPath G (Or.inr rfl))
    · exact h_abc_bac
    · exact h_abc_bca
    · exact h_abc_bac.trans (SameComponent.of_sameHamPath G (Or.inr rfl))
    · exact SameComponent.of_sameHamPath G (Or.inr rfl)
  | _ :: _ :: _ :: _ :: _ =>
    simp at hlp; omega

/-! ## 7. Exact Interface for Phase 2 (`LocalTheorem10`) -/

/-- Exact statement of the local 10-switch theorem (`Teorema A` in `review/MANUSCRITO.md`):
for any Dirac graph `G` on `Fin n` (`n ≥ 3`) and any two Hamiltonian cycles `H, C` with
`β(H, C) ≤ 10`, any prescribed openings of `H` and `C` lie in the same component of `R(G)`. -/
def LocalTheorem10 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)), IsDirac G →
    ∀ (H C : List (Fin n)), IsHamCycle G H → IsHamCycle G C →
      edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) ≤ 10 →
      ∀ (p q : List (Fin n)), IsOpening G p H → IsOpening G q C →
        SameComponent G p q

end Core

end Kazazi

#print axioms Kazazi.LeftBackbiteStep.symm
#print axioms Kazazi.LeftBackbiteStep.preserves_isHamPath
#print axioms Kazazi.BackbiteStep.symm
#print axioms Kazazi.reflTransGen_backbiteRel_iff
#print axioms Kazazi.isDirac_iff_real
#print axioms Kazazi.isDirac_iff_nat_ceil_real
#print axioms Kazazi.edgeBeta_symm
#print axioms Kazazi.edgeBeta_triangle
#print axioms Kazazi.IsTwoFactor.card_edgeFinset
#print axioms Kazazi.connected_of_fin
#print axioms Kazazi.dirac_connected_le_three
