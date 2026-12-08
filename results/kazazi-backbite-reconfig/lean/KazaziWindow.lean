import Kazazi2Factor

/-!
# KazaziWindow: Alternating Closed Trails, Short-Circuit Exchange, and 5-Edge Windows (§2)

This module formalizes Section 2 of `review/MANUSCRITO.md`:
- `graphOfFinset E`: simple graph from a `Finset (Sym2 V)` (avoiding `fromEdgeSet` instance
  clashes under `open Classical`) and edge-incidence degree accounting `degree_edge_update`.
- Red/blue decomposition of `H △ C` (`R = H \ C`, `B = C \ H`) and degree balance
  `deg_R(v) = deg_B(v) ≤ 2`.
- Non-dependent `RedBluePairing` and dart permutation `dartStep : Equiv.Perm (RDart H C)` whose
  orbits are edge-disjoint alternating closed trails with NO repeated undirected red or blue edges
  and period `m ≥ 2`.
- **Case A** (an orbit of period `s ∈ {2, 3}`): exchanging its `s` red edges for its `s` blue edges
  produces a 2-factor `T` with `β(H, T) = s`, `numCycles T ≤ s`,
  `β(H, T) + 3 * (numCycles T - 1) ≤ 9`, and `β(T, C) = β(H, C) - s < β(H, C)`.
- **Case B** (every orbit has period `≥ 4`): extracting a 5-edge alternating window
  `(u, v, w, x, y, z)` with `u ≠ z` (using the 5-edge closed-subtrail reversal when
  `v₁ = v₆ ∧ v₃ = v₈`), producing a spanning subgraph `D = H - {uv, wx, yz} + {vw, xy}` with
  `deg_D(u) = deg_D(z) = 1`, `deg_D(q) = 2` for `q ∉ {u, z}`, `numCycles D ≤ 3`,
  `|H \ D| = 3`, `|D \ H| = 2`, and `|C \ D| + 2 = β(H, C)`.
-/

namespace Kazazi

open Classical

section Window

variable {V : Type*}

/-! ## 1. Simple Graph from an Edge Finset and Edge-Incidence Degree Accounting -/

/-- Simple graph whose edges are the non-diagonal elements of a `Finset (Sym2 V)`. -/
def graphOfFinset (E : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma graphOfFinset_adj (E : Finset (Sym2 V)) (u v : V) :
    (graphOfFinset E).Adj u v ↔ u ≠ v ∧ s(u, v) ∈ E := Iff.rfl

lemma graphOfFinset_edgeFinset [Fintype V] (E : Finset (Sym2 V))
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    (graphOfFinset E).edgeFinset = E := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, graphOfFinset_adj]
  refine ⟨fun h => h.2, fun h => ⟨fun hab => hnd s(a, b) h (by simp [hab]), h⟩⟩

/-- Number of edges in `S` incident to vertex `v`. -/
noncomputable def incCount (S : Finset (Sym2 V)) (v : V) : ℕ :=
  (S.filter (fun e => v ∈ e)).card

lemma degree_eq_incCount [Fintype V] (F : SimpleGraph V) (v : V) :
    F.degree v = incCount F.edgeFinset v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold incCount
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hw, Sym2.mem_mk_left v w⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · exact (F.ne_of_adj hw₁ h2.symm).elim
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨hedge, hv⟩
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at hedge
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, (SimpleGraph.mem_neighborFinset F v b).mpr hedge, rfl⟩
    · exact ⟨a, (SimpleGraph.mem_neighborFinset F v a).mpr ((F.adj_comm _ _).mp hedge), Sym2.eq_swap⟩

lemma incCount_union_of_disjoint {S T : Finset (Sym2 V)} (h : Disjoint S T) (v : V) :
    incCount (S ∪ T) v = incCount S v + incCount T v := by
  unfold incCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h

lemma incCount_sdiff_add {S T : Finset (Sym2 V)} (h : T ⊆ S) (v : V) :
    incCount (S \ T) v + incCount T v = incCount S v := by
  rw [← incCount_union_of_disjoint Finset.sdiff_disjoint v, Finset.sdiff_union_of_subset h]

lemma incCount_singleton {a b : V} (hab : a ≠ b) (v : V) :
    incCount ({s(a, b)} : Finset (Sym2 V)) v =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  unfold incCount
  by_cases ha : a = v
  · subst ha
    have hne : b ≠ a := hab.symm
    have hf : Finset.filter (fun e : Sym2 V => a ∈ e) {s(a, b)} = {s(a, b)} := by simp
    simp [hf, hne]
  · by_cases hb : b = v
    · subst hb
      have hf : Finset.filter (fun e : Sym2 V => b ∈ e) {s(a, b)} = {s(a, b)} := by simp
      simp [hf, ha]
    · have hf : Finset.filter (fun e : Sym2 V => v ∈ e) {s(a, b)} = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl hv
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact ha rfl
        · exact hb rfl
      simp [hf, ha, hb]

lemma incCount_insert {a b : V} (hab : a ≠ b) {S : Finset (Sym2 V)} (hmem : s(a, b) ∉ S) (v : V) :
    incCount (insert s(a, b) S) v =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) + incCount S v := by
  rw [← Finset.singleton_union, incCount_union_of_disjoint (Finset.disjoint_singleton_left.mpr hmem),
      incCount_singleton hab]

/-- Replacing `E_rem ⊆ F.edgeFinset` by `E_add` (disjoint from `F.edgeFinset` and loopless)
changes vertex degrees by `deg_F'(v) + incCount E_rem v = deg_F(v) + incCount E_add v`. -/
lemma degree_edge_update [Fintype V] (F : SimpleGraph V) (E_rem E_add : Finset (Sym2 V))
    (hrem : E_rem ⊆ F.edgeFinset) (hdisj : Disjoint E_add F.edgeFinset)
    (hnd : ∀ e ∈ E_add, ¬ e.IsDiag) (v : V) :
    (graphOfFinset ((F.edgeFinset \ E_rem) ∪ E_add)).degree v + incCount E_rem v =
      F.degree v + incCount E_add v := by
  have hnd_all : ∀ e ∈ (F.edgeFinset \ E_rem) ∪ E_add, ¬ e.IsDiag := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with h1 | h2
    · have hF : e ∈ F.edgeFinset := (Finset.mem_sdiff.mp h1).1
      rw [SimpleGraph.mem_edgeFinset] at hF
      exact F.not_isDiag_of_mem_edgeSet hF
    · exact hnd e h2
  rw [degree_eq_incCount (graphOfFinset _) v, degree_eq_incCount F v,
      graphOfFinset_edgeFinset _ hnd_all]
  have hdisj' : Disjoint (F.edgeFinset \ E_rem) E_add :=
    Disjoint.mono_left Finset.sdiff_subset hdisj.symm
  rw [incCount_union_of_disjoint hdisj']
  have hsdiff := incCount_sdiff_add hrem v
  omega

lemma incCount_image_fin {m : ℕ} (a b : Fin m → V)
    (hne : ∀ i, a i ≠ b i)
    (hinj : ∀ i j, s(a i, b i) = s(a j, b j) → i = j) (v : V) :
    incCount (Finset.univ.image (fun i : Fin m => s(a i, b i))) v =
      ∑ i : Fin m, ((if a i = v then 1 else 0) + (if b i = v then 1 else 0)) := by
  unfold incCount
  have hfilt : (Finset.univ.image (fun i : Fin m => s(a i, b i))).filter (fun e => v ∈ e) =
      (Finset.univ.filter (fun i : Fin m => a i = v ∨ b i = v)).image (fun i => s(a i, b i)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hv⟩
      rw [Sym2.mem_iff] at hv
      exact ⟨i, by tauto, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [Sym2.mem_iff]
      tauto
  rw [hfilt, Finset.card_image_of_injOn (fun i _ j _ h => hinj i j h)]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hab := hne i
  by_cases ha : a i = v <;> by_cases hb : b i = v
  · exfalso; exact hab (ha.trans hb.symm)
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

/-! ## 2. Red/Blue Symmetric Difference Graphs and Dart Permutation -/

section RedBlue

variable [Fintype V] {G : SimpleGraph V} {H C : List V}

/-- Simple graph of red edges `H \ C`. -/
noncomputable def redGraph (H C : List V) : SimpleGraph V :=
  graphOfFinset (cycleEdgeFinset H \ cycleEdgeFinset C)

/-- Simple graph of blue edges `C \ H`. -/
noncomputable def blueGraph (H C : List V) : SimpleGraph V :=
  graphOfFinset (cycleEdgeFinset C \ cycleEdgeFinset H)

lemma redGraph_edgeFinset (hH : IsHamCycle G H) (C : List V) :
    (redGraph H C).edgeFinset = cycleEdgeFinset H \ cycleEdgeFinset C := by
  unfold redGraph
  apply graphOfFinset_edgeFinset
  intro e he
  have hmem : e ∈ (hamCycleGraph H).edgeFinset := by
    rw [hamCycleGraph_edgeFinset hH.1.1 hH.2.1]
    exact (Finset.mem_sdiff.mp he).1
  rw [SimpleGraph.mem_edgeFinset] at hmem
  exact (hamCycleGraph H).not_isDiag_of_mem_edgeSet hmem

lemma blueGraph_edgeFinset (H : List V) (hC : IsHamCycle G C) :
    (blueGraph H C).edgeFinset = cycleEdgeFinset C \ cycleEdgeFinset H := by
  unfold blueGraph
  apply graphOfFinset_edgeFinset
  intro e he
  have hmem : e ∈ (hamCycleGraph C).edgeFinset := by
    rw [hamCycleGraph_edgeFinset hC.1.1 hC.2.1]
    exact (Finset.mem_sdiff.mp he).1
  rw [SimpleGraph.mem_edgeFinset] at hmem
  exact (hamCycleGraph C).not_isDiag_of_mem_edgeSet hmem

lemma redGraph_adj_iff (hH : IsHamCycle G H) (C : List V) (u v : V) :
    (redGraph H C).Adj u v ↔ s(u, v) ∈ cycleEdgeFinset H \ cycleEdgeFinset C := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, redGraph_edgeFinset hH C]

lemma blueGraph_adj_iff (H : List V) (hC : IsHamCycle G C) (u v : V) :
    (blueGraph H C).Adj u v ↔ s(u, v) ∈ cycleEdgeFinset C \ cycleEdgeFinset H := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, blueGraph_edgeFinset H hC]

lemma redGraph_blueGraph_disjoint (hH : IsHamCycle G H) (hC : IsHamCycle G C) (u v : V) :
    ¬ ((redGraph H C).Adj u v ∧ (blueGraph H C).Adj u v) := by
  rw [redGraph_adj_iff hH C, blueGraph_adj_iff H hC, Finset.mem_sdiff, Finset.mem_sdiff]
  rintro ⟨⟨_, hnc⟩, ⟨hc, _⟩⟩
  exact hnc hc

lemma redGraph_degree_eq_blueGraph_degree (hH : IsHamCycle G H) (hC : IsHamCycle G C) (v : V) :
    (redGraph H C).degree v = (blueGraph H C).degree v := by
  rw [degree_eq_incCount (redGraph H C) v, degree_eq_incCount (blueGraph H C) v,
      redGraph_edgeFinset hH C, blueGraph_edgeFinset H hC]
  have hHdeg : incCount (cycleEdgeFinset H) v = 2 := by
    rw [← hamCycleGraph_edgeFinset hH.1.1 hH.2.1, ← degree_eq_incCount (hamCycleGraph H) v]
    exact hH.toTwoFactor.2 v
  have hCdeg : incCount (cycleEdgeFinset C) v = 2 := by
    rw [← hamCycleGraph_edgeFinset hC.1.1 hC.2.1, ← degree_eq_incCount (hamCycleGraph C) v]
    exact hC.toTwoFactor.2 v
  have h1 : incCount (cycleEdgeFinset H \ cycleEdgeFinset C) v +
      incCount (cycleEdgeFinset H ∩ cycleEdgeFinset C) v = incCount (cycleEdgeFinset H) v := by
    rw [← incCount_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have h2 : incCount (cycleEdgeFinset C \ cycleEdgeFinset H) v +
      incCount (cycleEdgeFinset C ∩ cycleEdgeFinset H) v = incCount (cycleEdgeFinset C) v := by
    rw [← incCount_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at h2
  omega

/-- Oriented red darts `(u, v)` with `s(u, v) ∈ H \ C`. -/
abbrev RDart (H C : List V) := { p : V × V // (redGraph H C).Adj p.1 p.2 }

/-- Reversal involution on oriented red darts: `(u, v) ↦ (v, u)`. -/
def revDart (H C : List V) : Equiv.Perm (RDart H C) where
  toFun d := ⟨(d.1.2, d.1.1), ((redGraph H C).adj_comm _ _).mp d.2⟩
  invFun d := ⟨(d.1.2, d.1.1), ((redGraph H C).adj_comm _ _).mp d.2⟩
  left_inv d := by cases d; rfl
  right_inv d := by cases d; rfl

omit [Fintype V] in
lemma revDart_ne_self (d : RDart H C) : revDart H C d ≠ d := by
  intro h
  have h1 : d.1.2 = d.1.1 := congrArg (fun x => x.1.1) h
  exact (redGraph H C).ne_of_adj d.2 h1.symm

/-- Non-dependent packaging of local red-to-blue incidence bijections at every vertex `v`. -/
structure RedBluePairing (H C : List V) where
  toBlue : V → V → V
  toRed : V → V → V
  toBlue_adj : ∀ v u, (redGraph H C).Adj v u → (blueGraph H C).Adj v (toBlue v u)
  toRed_adj : ∀ v w, (blueGraph H C).Adj v w → (redGraph H C).Adj v (toRed v w)
  toRed_toBlue : ∀ v u, (redGraph H C).Adj v u → toRed v (toBlue v u) = u
  toBlue_toRed : ∀ v w, (blueGraph H C).Adj v w → toBlue v (toRed v w) = w

omit [Fintype V] in
lemma RedBluePairing.toBlue_inj (P : RedBluePairing H C) {v u₁ u₂ : V}
    (h1 : (redGraph H C).Adj v u₁) (h2 : (redGraph H C).Adj v u₂)
    (heq : P.toBlue v u₁ = P.toBlue v u₂) : u₁ = u₂ := by
  calc u₁ = P.toRed v (P.toBlue v u₁) := (P.toRed_toBlue v u₁ h1).symm
    _ = P.toRed v (P.toBlue v u₂) := by rw [heq]
    _ = u₂ := P.toRed_toBlue v u₂ h2

/-- Existence of a `RedBluePairing H C` whenever `H, C` are Hamiltonian cycles. -/
lemma exists_redBluePairing (hH : IsHamCycle G H) (hC : IsHamCycle G C) :
    Nonempty (RedBluePairing H C) := by
  have hex : ∀ v : V, Nonempty ({ u : V // u ∈ (redGraph H C).neighborFinset v } ≃
                                { w : V // w ∈ (blueGraph H C).neighborFinset v }) := by
    intro v
    have hcard : ((redGraph H C).neighborFinset v).card = ((blueGraph H C).neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      exact redGraph_degree_eq_blueGraph_degree hH hC v
    exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)⟩
  let φ : ∀ v : V, { u : V // u ∈ (redGraph H C).neighborFinset v } ≃
                   { w : V // w ∈ (blueGraph H C).neighborFinset v } :=
    fun v => Classical.choice (hex v)
  refine ⟨{
    toBlue := fun v u =>
      if h : u ∈ (redGraph H C).neighborFinset v then (φ v ⟨u, h⟩).1 else v
    toRed := fun v w =>
      if h : w ∈ (blueGraph H C).neighborFinset v then ((φ v).symm ⟨w, h⟩).1 else v
    toBlue_adj := fun v u huv => by
      have hmem : u ∈ (redGraph H C).neighborFinset v :=
        (SimpleGraph.mem_neighborFinset _ v u).mpr huv
      simp only [hmem, ↓reduceDIte]
      exact (SimpleGraph.mem_neighborFinset _ v _).mp (φ v ⟨u, hmem⟩).2
    toRed_adj := fun v w hvw => by
      have hmem : w ∈ (blueGraph H C).neighborFinset v :=
        (SimpleGraph.mem_neighborFinset _ v w).mpr hvw
      simp only [hmem, ↓reduceDIte]
      exact (SimpleGraph.mem_neighborFinset _ v _).mp ((φ v).symm ⟨w, hmem⟩).2
    toRed_toBlue := fun v u huv => by
      have hmem : u ∈ (redGraph H C).neighborFinset v :=
        (SimpleGraph.mem_neighborFinset _ v u).mpr huv
      simp only [hmem, ↓reduceDIte]
      have hmem2 : (φ v ⟨u, hmem⟩).1 ∈ (blueGraph H C).neighborFinset v := (φ v ⟨u, hmem⟩).2
      simp only [hmem2, ↓reduceDIte]
      have hsub : (⟨(φ v ⟨u, hmem⟩).1, hmem2⟩ : { w // w ∈ (blueGraph H C).neighborFinset v }) =
          φ v ⟨u, hmem⟩ := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    toBlue_toRed := fun v w hvw => by
      have hmem : w ∈ (blueGraph H C).neighborFinset v :=
        (SimpleGraph.mem_neighborFinset _ v w).mpr hvw
      simp only [hmem, ↓reduceDIte]
      have hmem2 : ((φ v).symm ⟨w, hmem⟩).1 ∈ (redGraph H C).neighborFinset v :=
        ((φ v).symm ⟨w, hmem⟩).2
      simp only [hmem2, ↓reduceDIte]
      have hsub : (⟨((φ v).symm ⟨w, hmem⟩).1, hmem2⟩ : { u // u ∈ (redGraph H C).neighborFinset v }) =
          (φ v).symm ⟨w, hmem⟩ := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
  }⟩

/-- Alternating dart permutation `dartStep P : Equiv.Perm (RDart H C)`:
enter `v` along red `(u, v)`, leave `v` along blue `(v, w)` where `w = P.toBlue v u`,
and leave `w` along red `(w, x)` where `x = P.toRed w v`. -/
def dartStep (P : RedBluePairing H C) : Equiv.Perm (RDart H C) where
  toFun d :=
    let w := P.toBlue d.1.2 d.1.1
    have hvw : (blueGraph H C).Adj d.1.2 w := P.toBlue_adj _ _ (((redGraph H C).adj_comm _ _).mp d.2)
    let x := P.toRed w d.1.2
    have hwx : (redGraph H C).Adj w x := P.toRed_adj _ _ (((blueGraph H C).adj_comm _ _).mp hvw)
    ⟨(w, x), hwx⟩
  invFun d :=
    let v := P.toBlue d.1.1 d.1.2
    have hwv : (blueGraph H C).Adj d.1.1 v := P.toBlue_adj _ _ d.2
    let u := P.toRed v d.1.1
    have hvu : (redGraph H C).Adj v u := P.toRed_adj _ _ (((blueGraph H C).adj_comm _ _).mp hwv)
    ⟨(u, v), ((redGraph H C).adj_comm _ _).mp hvu⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, huv⟩
    have hvu : (redGraph H C).Adj v u := ((redGraph H C).adj_comm _ _).mp huv
    have hvw : (blueGraph H C).Adj v (P.toBlue v u) := P.toBlue_adj v u hvu
    have hwv : (blueGraph H C).Adj (P.toBlue v u) v := ((blueGraph H C).adj_comm _ _).mp hvw
    have hv_eq : P.toBlue (P.toBlue v u) (P.toRed (P.toBlue v u) v) = v := P.toBlue_toRed _ _ hwv
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      rw [hv_eq, P.toRed_toBlue v u hvu]
    · exact hv_eq
  right_inv d := by
    rcases d with ⟨⟨w, x⟩, hwx⟩
    have hwv : (blueGraph H C).Adj w (P.toBlue w x) := P.toBlue_adj w x hwx
    have hvw : (blueGraph H C).Adj (P.toBlue w x) w := ((blueGraph H C).adj_comm _ _).mp hwv
    have hw_eq : P.toBlue (P.toBlue w x) (P.toRed (P.toBlue w x) w) = w := P.toBlue_toRed _ _ hvw
    apply Subtype.ext
    apply Prod.ext
    · exact hw_eq
    · dsimp only
      rw [hw_eq, P.toRed_toBlue w x hwx]

omit [Fintype V] in
lemma dartStep_blue_adj (P : RedBluePairing H C) (d : RDart H C) :
    (blueGraph H C).Adj d.1.2 (dartStep P d).1.1 :=
  P.toBlue_adj d.1.2 d.1.1 (((redGraph H C).adj_comm _ _).mp d.2)

omit [Fintype V] in
/-- Key dihedral symmetry: `dartStep P (revDart H C (dartStep P d)) = revDart H C d`. -/
lemma dartStep_rev_dartStep (P : RedBluePairing H C) (d : RDart H C) :
    dartStep P (revDart H C (dartStep P d)) = revDart H C d := by
  rcases d with ⟨⟨u, v⟩, huv⟩
  have hvu : (redGraph H C).Adj v u := ((redGraph H C).adj_comm _ _).mp huv
  have hvw : (blueGraph H C).Adj v (P.toBlue v u) := P.toBlue_adj v u hvu
  have hwv : (blueGraph H C).Adj (P.toBlue v u) v := ((blueGraph H C).adj_comm _ _).mp hvw
  have hv_eq : P.toBlue (P.toBlue v u) (P.toRed (P.toBlue v u) v) = v := P.toBlue_toRed _ _ hwv
  apply Subtype.ext
  apply Prod.ext
  · exact hv_eq
  · dsimp only [dartStep, revDart, Equiv.coe_fn_mk]
    rw [hv_eq, P.toRed_toBlue v u hvu]

omit [Fintype V] in
lemma revDart_dartStep_pow (P : RedBluePairing H C) (k : ℕ) (d : RDart H C) :
    revDart H C ((dartStep P ^ k) d) = ((dartStep P)⁻¹ ^ k) (revDart H C d) := by
  have h1 : ∀ x, revDart H C (dartStep P x) = (dartStep P)⁻¹ (revDart H C x) := by
    intro x
    apply (dartStep P).injective
    have hcan : (dartStep P) ((dartStep P)⁻¹ (revDart H C x)) = revDart H C x :=
      Equiv.apply_symm_apply (dartStep P) (revDart H C x)
    rw [hcan]
    exact dartStep_rev_dartStep P x
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, ih]

omit [Fintype V] in
/-- No orbit of `dartStep P` can contain both a dart `d` and its reversal `revDart H C d`! -/
lemma dartStep_pow_ne_revDart (P : RedBluePairing H C) (d : RDart H C) (k : ℕ) :
    (dartStep P ^ k) d ≠ revDart H C d := by
  intro hk
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · let d' := (dartStep P ^ q) d
    have hrev : revDart H C d' = d' := by
      calc revDart H C d'
          = ((dartStep P)⁻¹ ^ q) (revDart H C d) := revDart_dartStep_pow P q d
        _ = ((dartStep P)⁻¹ ^ q) ((dartStep P ^ (q + q)) d) := by rw [← hk]
        _ = (((dartStep P)⁻¹ ^ q) * (dartStep P ^ (q + q))) d := rfl
        _ = (dartStep P ^ q) d := by
            rw [pow_add (dartStep P) q q, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
    exact revDart_ne_self d' hrev
  · let d' := (dartStep P ^ q) d
    have hstep_rev : dartStep P d' = revDart H C d' := by
      have h1 : revDart H C (dartStep P d') = d' := by
        calc revDart H C (dartStep P d')
            = revDart H C ((dartStep P ^ (q + 1)) d) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
          _ = ((dartStep P)⁻¹ ^ (q + 1)) (revDart H C d) := revDart_dartStep_pow P (q + 1) d
          _ = ((dartStep P)⁻¹ ^ (q + 1)) ((dartStep P ^ (2 * q + 1)) d) := by rw [← hk]
          _ = (((dartStep P)⁻¹ ^ (q + 1)) * (dartStep P ^ ((q + 1) + q))) d := by
                have : 2 * q + 1 = (q + 1) + q := by omega
                rw [this]; rfl
          _ = (dartStep P ^ q) d := by
                rw [pow_add (dartStep P) (q + 1) q, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
      have h2 := congrArg (revDart H C) h1
      have hinv : ∀ x : RDart H C, revDart H C (revDart H C x) = x := fun x => by cases x; rfl
      simpa only [hinv] using h2
    have hblue := dartStep_blue_adj P d'
    rw [hstep_rev] at hblue
    exact (blueGraph H C).ne_of_adj hblue rfl

/-- Minimal positive period of a dart `d` under `dartStep P`. -/
noncomputable def dartPeriod (P : RedBluePairing H C) (d : RDart H C) : ℕ :=
  Nat.find (⟨orderOf (dartStep P), orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩ :
    ∃ m : ℕ, 0 < m ∧ (dartStep P ^ m) d = d)

lemma dartPeriod_pos (P : RedBluePairing H C) (d : RDart H C) : 0 < dartPeriod P d :=
  (Nat.find_spec (⟨orderOf (dartStep P), orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩ :
    ∃ m : ℕ, 0 < m ∧ (dartStep P ^ m) d = d)).1

lemma dartStep_pow_period (P : RedBluePairing H C) (d : RDart H C) :
    (dartStep P ^ dartPeriod P d) d = d :=
  (Nat.find_spec (⟨orderOf (dartStep P), orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩ :
    ∃ m : ℕ, 0 < m ∧ (dartStep P ^ m) d = d)).2

lemma dartPeriod_ge_two (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (P : RedBluePairing H C) (d : RDart H C) : 2 ≤ dartPeriod P d := by
  have hpos := dartPeriod_pos P d
  by_contra hlt
  have h1 : dartPeriod P d = 1 := by omega
  have hfix : dartStep P d = d := by
    have := dartStep_pow_period P d
    rw [h1, pow_one] at this
    exact this
  have hblue := dartStep_blue_adj P d
  rw [hfix] at hblue
  exact redGraph_blueGraph_disjoint hH hC d.1.1 d.1.2 ⟨d.2, ((blueGraph H C).adj_comm _ _).mp hblue⟩

lemma dartStep_pow_inj_lt_period (P : RedBluePairing H C) (d : RDart H C)
    {i j : ℕ} (hi : i < dartPeriod P d) (hj : j < dartPeriod P d)
    (heq : (dartStep P ^ i) d = (dartStep P ^ j) d) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (by omega)).symm
  by_contra hne
  have hpos : 0 < j - i := by omega
  have hlt : j - i < dartPeriod P d := by omega
  have hper : (dartStep P ^ (j - i)) d = d := by
    apply (dartStep P ^ i).injective
    change ((dartStep P ^ i) * (dartStep P ^ (j - i))) d = (dartStep P ^ i) d
    rw [← pow_add, Nat.add_sub_cancel' hle, heq]
  exact Nat.find_min (⟨orderOf (dartStep P), orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩ :
    ∃ m : ℕ, 0 < m ∧ (dartStep P ^ m) d = d) hlt ⟨hpos, hper⟩

/-- Undirected red edges along a period `0 ≤ i < dartPeriod P d` are pairwise distinct. -/
lemma dartStep_red_edge_inj (P : RedBluePairing H C) (d : RDart H C)
    {i j : ℕ} (hi : i < dartPeriod P d) (hj : j < dartPeriod P d)
    (heq : s(((dartStep P ^ i) d).1.1, ((dartStep P ^ i) d).1.2) =
           s(((dartStep P ^ j) d).1.1, ((dartStep P ^ j) d).1.2)) : i = j := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply dartStep_pow_inj_lt_period P d hi hj
    apply Subtype.ext; exact Prod.ext h1 h2
  · exfalso
    have hrev : (dartStep P ^ i) d = revDart H C ((dartStep P ^ j) d) := by
      apply Subtype.ext; exact Prod.ext h1 h2
    have hshift : (dartStep P ^ (i + j)) d = revDart H C d := by
      calc (dartStep P ^ (i + j)) d
          = (dartStep P ^ j) ((dartStep P ^ i) d) := by rw [Nat.add_comm, pow_add]; rfl
        _ = (dartStep P ^ j) (revDart H C ((dartStep P ^ j) d)) := by rw [hrev]
        _ = (dartStep P ^ j) (((dartStep P)⁻¹ ^ j) (revDart H C d)) := by
              rw [revDart_dartStep_pow]
        _ = ((dartStep P ^ j) * ((dartStep P)⁻¹ ^ j)) (revDart H C d) := rfl
        _ = revDart H C d := by rw [inv_pow, mul_inv_cancel]; rfl
    exact dartStep_pow_ne_revDart P d (i + j) hshift

/-- Undirected blue edges along a period `0 ≤ i < dartPeriod P d` are pairwise distinct. -/
lemma dartStep_blue_edge_inj (P : RedBluePairing H C) (d : RDart H C)
    {i j : ℕ} (hi : i < dartPeriod P d) (hj : j < dartPeriod P d)
    (heq : s(((dartStep P ^ i) d).1.2, ((dartStep P ^ (i + 1)) d).1.1) =
           s(((dartStep P ^ j) d).1.2, ((dartStep P ^ (j + 1)) d).1.1)) : i = j := by
  let di := (dartStep P ^ i) d
  let dj := (dartStep P ^ j) d
  have hdi1 : (dartStep P ^ (i + 1)) d = dartStep P di := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hdj1 : (dartStep P ^ (j + 1)) d = dartStep P dj := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  rw [hdi1, hdj1] at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hdi1_eq : di.1.1 = dj.1.1 := by
      have hi_adj : (redGraph H C).Adj di.1.2 di.1.1 := ((redGraph H C).adj_comm _ _).mp di.2
      have hj_adj : (redGraph H C).Adj di.1.2 dj.1.1 := h1 ▸ ((redGraph H C).adj_comm _ _).mp dj.2
      have htb : P.toBlue di.1.2 di.1.1 = P.toBlue di.1.2 dj.1.1 := by
        change P.toBlue di.1.2 di.1.1 = P.toBlue dj.1.2 dj.1.1 at h2
        rw [← h1] at h2
        exact h2
      exact P.toBlue_inj hi_adj hj_adj htb
    apply dartStep_pow_inj_lt_period P d hi hj
    apply Subtype.ext; exact Prod.ext hdi1_eq h1
  · exfalso
    have hdi_rev : di = revDart H C (dartStep P dj) := by
      apply Subtype.ext
      apply Prod.ext
      · have hi_adj : (redGraph H C).Adj di.1.2 di.1.1 := ((redGraph H C).adj_comm _ _).mp di.2
        have hstep_adj : (redGraph H C).Adj di.1.2 (dartStep P dj).1.2 := h1 ▸ (dartStep P dj).2
        have hblue_dj : (blueGraph H C).Adj (dartStep P dj).1.1 dj.1.2 :=
          ((blueGraph H C).adj_comm _ _).mp (dartStep_blue_adj P dj)
        have hφ_dj : P.toBlue (dartStep P dj).1.1 (dartStep P dj).1.2 = dj.1.2 :=
          P.toBlue_toRed (dartStep P dj).1.1 dj.1.2 hblue_dj
        have htb : P.toBlue di.1.2 di.1.1 = P.toBlue di.1.2 (dartStep P dj).1.2 := by
          change P.toBlue di.1.2 di.1.1 = dj.1.2 at h2
          rw [h2, ← hφ_dj, h1]
        exact P.toBlue_inj hi_adj hstep_adj htb
      · exact h1
    have hshift : (dartStep P ^ (i + (j + 1))) d = revDart H C d := by
      calc (dartStep P ^ (i + (j + 1))) d
          = (dartStep P ^ (j + 1)) di := by rw [Nat.add_comm, pow_add]; rfl
        _ = (dartStep P ^ (j + 1)) (revDart H C ((dartStep P ^ (j + 1)) d)) := by
              rw [hdi_rev, hdj1]
        _ = (dartStep P ^ (j + 1)) (((dartStep P)⁻¹ ^ (j + 1)) (revDart H C d)) := by
              rw [revDart_dartStep_pow]
        _ = ((dartStep P ^ (j + 1)) * ((dartStep P)⁻¹ ^ (j + 1))) (revDart H C d) := rfl
        _ = revDart H C d := by rw [inv_pow, mul_inv_cancel]; rfl
    exact dartStep_pow_ne_revDart P d (i + (j + 1)) hshift

/-! ## 3. Case A: Short Alternating Closed Trail (`s ∈ {2, 3}`) -/

lemma short_circuit_twoFactor (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (P : RedBluePairing H C) (d₀ : RDart H C) (hle3 : dartPeriod P d₀ ≤ 3) :
    ∃ T : SimpleGraph V, IsTwoFactor G T ∧
      edgeBeta (cycleEdgeFinset H) T.edgeFinset + 3 * (numCycles T - 1) ≤ 9 ∧
      edgeBeta T.edgeFinset (cycleEdgeFinset C) < edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) := by
  let s := dartPeriod P d₀
  have hs2 : 2 ≤ s := dartPeriod_ge_two hH hC P d₀
  let a : Fin s → V := fun i => ((dartStep P ^ i.1) d₀).1.1
  let b : Fin s → V := fun i => ((dartStep P ^ i.1) d₀).1.2
  let nxt : Fin s → Fin s := fun i => ⟨(i.1 + 1) % s, Nat.mod_lt _ (by omega)⟩
  have ha_nxt : ∀ i : Fin s, a (nxt i) = ((dartStep P ^ (i.1 + 1)) d₀).1.1 := by
    intro i
    dsimp only [a, nxt]
    by_cases hlt : i.1 + 1 < s
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.1 + 1 = s := by omega
      rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq, dartStep_pow_period P d₀]
  let E_rem : Finset (Sym2 V) := Finset.univ.image (fun i : Fin s => s(a i, b i))
  let E_add : Finset (Sym2 V) := Finset.univ.image (fun i : Fin s => s(b i, a (nxt i)))
  have hrem_sub_R : E_rem ⊆ cycleEdgeFinset H \ cycleEdgeFinset C := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact (redGraph_adj_iff hH C _ _).mp ((dartStep P ^ i.1) d₀).2
  have hadd_sub_B : E_add ⊆ cycleEdgeFinset C \ cycleEdgeFinset H := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [ha_nxt i, ← blueGraph_adj_iff H hC]
    have hstep := dartStep_blue_adj P ((dartStep P ^ i.1) d₀)
    rwa [← Equiv.Perm.mul_apply, ← pow_succ'] at hstep
  have hrem_sub_H : E_rem ⊆ (hamCycleGraph H).edgeFinset := by
    rw [hamCycleGraph_edgeFinset hH.1.1 hH.2.1]
    exact Finset.Subset.trans hrem_sub_R Finset.sdiff_subset
  have hadd_disj_H : Disjoint E_add (hamCycleGraph H).edgeFinset := by
    rw [hamCycleGraph_edgeFinset hH.1.1 hH.2.1]
    exact Finset.disjoint_left.mpr (fun e he => (Finset.mem_sdiff.mp (hadd_sub_B he)).2)
  have hadd_nodiag : ∀ e ∈ E_add, ¬ e.IsDiag := by
    intro e he
    have hCmem : e ∈ (hamCycleGraph C).edgeFinset := by
      rw [hamCycleGraph_edgeFinset hC.1.1 hC.2.1]
      exact (Finset.mem_sdiff.mp (hadd_sub_B he)).1
    rw [SimpleGraph.mem_edgeFinset] at hCmem
    exact (hamCycleGraph C).not_isDiag_of_mem_edgeSet hCmem
  let E_T : Finset (Sym2 V) := ((hamCycleGraph H).edgeFinset \ E_rem) ∪ E_add
  let T : SimpleGraph V := graphOfFinset E_T
  have hT_edges : T.edgeFinset = (cycleEdgeFinset H \ E_rem) ∪ E_add := by
    have hnd : ∀ e ∈ E_T, ¬ e.IsDiag := by
      intro e he
      rw [Finset.mem_union] at he
      rcases he with h1 | h2
      · have hHmem := (Finset.mem_sdiff.mp h1).1
        rw [SimpleGraph.mem_edgeFinset] at hHmem
        exact (hamCycleGraph H).not_isDiag_of_mem_edgeSet hHmem
      · exact hadd_nodiag e h2
    dsimp only [T]
    rw [graphOfFinset_edgeFinset E_T hnd]
    simp only [E_T, hamCycleGraph_edgeFinset hH.1.1 hH.2.1]
  have hred_inj : ∀ i j : Fin s, s(a i, b i) = s(a j, b j) → i = j := fun i j h =>
    Fin.ext (dartStep_red_edge_inj P d₀ i.2 j.2 h)
  have hblue_inj : ∀ i j : Fin s, s(b i, a (nxt i)) = s(b j, a (nxt j)) → i = j := by
    intro i j h
    rw [ha_nxt i, ha_nxt j] at h
    exact Fin.ext (dartStep_blue_edge_inj P d₀ i.2 j.2 h)
  have hrem_card : E_rem.card = s := by
    rw [Finset.card_image_of_injOn (fun i _ j _ h => hred_inj i j h), Finset.card_univ, Fintype.card_fin]
  have hadd_card : E_add.card = s := by
    rw [Finset.card_image_of_injOn (fun i _ j _ h => hblue_inj i j h), Finset.card_univ, Fintype.card_fin]
  have hT_twoFactor : IsTwoFactor G T := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      have hmem : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      rw [hT_edges, Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · have hHmem : s(u, v) ∈ cycleEdgeFinset H := (Finset.mem_sdiff.mp h1).1
        exact hH.hamCycleGraph_le ((hamCycleGraph_adj hH.1.1 hH.2.1 u v).mpr hHmem)
      · have hCmem : s(u, v) ∈ cycleEdgeFinset C := (Finset.mem_sdiff.mp (hadd_sub_B h2)).1
        exact hC.hamCycleGraph_le ((hamCycleGraph_adj hC.1.1 hC.2.1 u v).mpr hCmem)
    · intro v
      have hdeg := degree_edge_update (hamCycleGraph H) E_rem E_add hrem_sub_H hadd_disj_H hadd_nodiag v
      have hH2 : (hamCycleGraph H).degree v = 2 := hH.toTwoFactor.2 v
      have hinc_rem : incCount E_rem v =
          ∑ i : Fin s, ((if a i = v then 1 else 0) + (if b i = v then 1 else 0)) :=
        incCount_image_fin a b (fun i => (redGraph H C).ne_of_adj ((dartStep P ^ i.1) d₀).2) hred_inj v
      have hinc_add : incCount E_add v =
          ∑ i : Fin s, ((if b i = v then 1 else 0) + (if a (nxt i) = v then 1 else 0)) :=
        incCount_image_fin b (fun i => a (nxt i)) (fun i => by
          rw [ha_nxt i]
          have hstep := dartStep_blue_adj P ((dartStep P ^ i.1) d₀)
          rw [← Equiv.Perm.mul_apply, ← pow_succ'] at hstep
          exact (blueGraph H C).ne_of_adj hstep) hblue_inj v
      have hshift : ∑ i : Fin s, (if a (nxt i) = v then 1 else 0) =
          ∑ i : Fin s, (if a i = v then 1 else 0) := by
        let e : Fin s ≃ Fin s := {
          toFun := nxt
          invFun := fun i => ⟨(i.1 + s - 1) % s, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i => by
            apply Fin.ext
            dsimp only [nxt]
            have hi := i.2
            by_cases hlt : i.1 + 1 < s
            · rw [Nat.mod_eq_of_lt hlt]
              have : i.1 + 1 + s - 1 = i.1 + s := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            · have heq : i.1 + 1 = s := by omega
              rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s)]
              omega
          right_inv := fun i => by
            apply Fin.ext
            dsimp only [nxt]
            have hi := i.2
            by_cases h0 : i.1 = 0
            · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s),
                  Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.mod_self]
            · have hsub : (i.1 + s - 1) % s = i.1 - 1 := by
                have : i.1 + s - 1 = (i.1 - 1) + s := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hsub, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
        }
        exact Equiv.sum_comp e (fun i => if a i = v then 1 else 0)
      have hinc_eq : incCount E_rem v = incCount E_add v := by
        rw [hinc_rem, hinc_add, Finset.sum_add_distrib, Finset.sum_add_distrib, hshift, add_comm]
      dsimp only [T, E_T]
      omega
  have hsdiff_HT : cycleEdgeFinset H \ T.edgeFinset = E_rem := by
    rw [hT_edges]
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not]
    constructor
    · rintro ⟨hHmem, h1, _⟩; exact h1 hHmem
    · intro hrem
      refine ⟨(Finset.mem_sdiff.mp (hrem_sub_R hrem)).1, fun _ => hrem, fun hadd => ?_⟩
      exact (Finset.mem_sdiff.mp (hadd_sub_B hadd)).2 (Finset.mem_sdiff.mp (hrem_sub_R hrem)).1
  have hbeta_HT : edgeBeta (cycleEdgeFinset H) T.edgeFinset = s := by
    unfold edgeBeta; rw [hsdiff_HT, hrem_card]
  have hnc_le : numCycles T ≤ s := by
    have h1 := numCycles_le_card_sdiff_of_hamCycle hH T (by rw [hsdiff_HT, hrem_card]; omega)
    rwa [hsdiff_HT, hrem_card] at h1
  have hbeta_TC : edgeBeta T.edgeFinset (cycleEdgeFinset C) + s =
      edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) := by
    have hsym1 := edgeBeta_symm (S := T.edgeFinset) (T := cycleEdgeFinset C) (by
      rw [hT_twoFactor.card_edgeFinset, ← hamCycleGraph_edgeFinset hC.1.1 hC.2.1,
          hC.toTwoFactor.card_edgeFinset])
    have hsym2 := edgeBeta_symm (S := cycleEdgeFinset H) (T := cycleEdgeFinset C) (by
      rw [← hamCycleGraph_edgeFinset hH.1.1 hH.2.1, ← hamCycleGraph_edgeFinset hC.1.1 hC.2.1,
          hH.toTwoFactor.card_edgeFinset, hC.toTwoFactor.card_edgeFinset])
    rw [hsym1, hsym2]
    unfold edgeBeta
    have hsdiff_CT : cycleEdgeFinset C \ T.edgeFinset = (cycleEdgeFinset C \ cycleEdgeFinset H) \ E_add := by
      rw [hT_edges]
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not]
      constructor
      · rintro ⟨hCmem, h1, h2⟩
        refine ⟨⟨hCmem, fun hHmem => ?_⟩, h2⟩
        exact (Finset.mem_sdiff.mp (hrem_sub_R (h1 hHmem))).2 hCmem
      · rintro ⟨⟨hCmem, hnH⟩, hnadd⟩
        exact ⟨hCmem, fun hHmem => (hnH hHmem).elim, hnadd⟩
    rw [hsdiff_CT, Finset.card_sdiff_of_subset hadd_sub_B, hadd_card]
    have hle_B : s ≤ (cycleEdgeFinset C \ cycleEdgeFinset H).card := by
      rw [← hadd_card]; exact Finset.card_le_card hadd_sub_B
    omega
  refine ⟨T, hT_twoFactor, ?_, ?_⟩
  · omega
  · omega

/-! ## 4. Case B: 5-Edge Window Subgraph (`WindowSubgraph`) -/

/-- Spanning subgraph `D = H - {uv, wx, yz} + {vw, xy}` produced by §2 when no short
alternating closed trail (`s ∈ {2, 3}`) exists. -/
structure WindowSubgraph (G : SimpleGraph V) (H C : List V) where
  D : SimpleGraph V
  u : V
  z : V
  huz : u ≠ z
  hle : D ≤ G
  hdeg_u : D.degree u = 1
  hdeg_z : D.degree z = 1
  hdeg_other : ∀ v : V, v ≠ u → v ≠ z → D.degree v = 2
  hcomp : numCycles D ≤ 3
  hrem_card : (cycleEdgeFinset H \ D.edgeFinset).card = 3
  hadd_card : (D.edgeFinset \ cycleEdgeFinset H).card = 2
  hC_sub : cycleEdgeFinset H ∩ cycleEdgeFinset C ⊆ D.edgeFinset
  hC_gain : (cycleEdgeFinset C \ D.edgeFinset).card + 2 =
            edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)

/-- Build a `WindowSubgraph` from any eligible 5-edge alternating window `(u, v, w, x, y, z)`
with `u ≠ z`, three distinct red edges `s(u,v), s(w,x), s(y,z)`, and two distinct blue edges
`s(v,w), s(x,y)`. -/
lemma windowSubgraph_of_five_edges (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    {u v w x y z : V} (huz : u ≠ z)
    (huv : (redGraph H C).Adj u v) (hwx : (redGraph H C).Adj w x) (hyz : (redGraph H C).Adj y z)
    (hvw : (blueGraph H C).Adj v w) (hxy : (blueGraph H C).Adj x y)
    (hr12 : s(u, v) ≠ s(w, x)) (hr13 : s(u, v) ≠ s(y, z)) (hr23 : s(w, x) ≠ s(y, z))
    (hb12 : s(v, w) ≠ s(x, y)) :
    Nonempty (WindowSubgraph G H C) := by
  let E_rem : Finset (Sym2 V) := {s(u, v), s(w, x), s(y, z)}
  let E_add : Finset (Sym2 V) := {s(v, w), s(x, y)}
  have hrem_sub_R : E_rem ⊆ cycleEdgeFinset H \ cycleEdgeFinset C := by
    intro e he
    simp only [E_rem, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact (redGraph_adj_iff hH C u v).mp huv
    · exact (redGraph_adj_iff hH C w x).mp hwx
    · exact (redGraph_adj_iff hH C y z).mp hyz
  have hadd_sub_B : E_add ⊆ cycleEdgeFinset C \ cycleEdgeFinset H := by
    intro e he
    simp only [E_add, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact (blueGraph_adj_iff H hC v w).mp hvw
    · exact (blueGraph_adj_iff H hC x y).mp hxy
  have hrem_sub_H : E_rem ⊆ (hamCycleGraph H).edgeFinset := by
    rw [hamCycleGraph_edgeFinset hH.1.1 hH.2.1]
    exact Finset.Subset.trans hrem_sub_R Finset.sdiff_subset
  have hadd_disj_H : Disjoint E_add (hamCycleGraph H).edgeFinset := by
    rw [hamCycleGraph_edgeFinset hH.1.1 hH.2.1]
    exact Finset.disjoint_left.mpr (fun e he => (Finset.mem_sdiff.mp (hadd_sub_B he)).2)
  have hadd_nodiag : ∀ e ∈ E_add, ¬ e.IsDiag := by
    intro e he
    have hCmem : e ∈ (hamCycleGraph C).edgeFinset := by
      rw [hamCycleGraph_edgeFinset hC.1.1 hC.2.1]
      exact (Finset.mem_sdiff.mp (hadd_sub_B he)).1
    rw [SimpleGraph.mem_edgeFinset] at hCmem
    exact (hamCycleGraph C).not_isDiag_of_mem_edgeSet hCmem
  let E_D : Finset (Sym2 V) := ((hamCycleGraph H).edgeFinset \ E_rem) ∪ E_add
  let D : SimpleGraph V := graphOfFinset E_D
  have hD_edges : D.edgeFinset = (cycleEdgeFinset H \ E_rem) ∪ E_add := by
    have hnd : ∀ e ∈ E_D, ¬ e.IsDiag := by
      intro e he
      rw [Finset.mem_union] at he
      rcases he with h1 | h2
      · have hHmem := (Finset.mem_sdiff.mp h1).1
        rw [SimpleGraph.mem_edgeFinset] at hHmem
        exact (hamCycleGraph H).not_isDiag_of_mem_edgeSet hHmem
      · exact hadd_nodiag e h2
    dsimp only [D]
    rw [graphOfFinset_edgeFinset E_D hnd]
    simp only [E_D, hamCycleGraph_edgeFinset hH.1.1 hH.2.1]
  have hrem_card : E_rem.card = 3 := by
    simp [E_rem, hr12, hr13, hr23]
  have hadd_card : E_add.card = 2 := by
    simp [E_add, hb12]
  have hdeg_formula : ∀ q : V,
      D.degree q + (if u = q then 1 else 0) + (if z = q then 1 else 0) = 2 := by
    intro q
    have hdeg := degree_edge_update (hamCycleGraph H) E_rem E_add hrem_sub_H hadd_disj_H hadd_nodiag q
    have hH2 : (hamCycleGraph H).degree q = 2 := hH.toTwoFactor.2 q
    have hinc_rem : incCount E_rem q =
        (if u = q then 1 else 0) + (if v = q then 1 else 0) +
        (if w = q then 1 else 0) + (if x = q then 1 else 0) +
        (if y = q then 1 else 0) + (if z = q then 1 else 0) := by
      dsimp only [E_rem]
      rw [incCount_insert ((redGraph H C).ne_of_adj huv) (by simp [hr12, hr13]),
          incCount_insert ((redGraph H C).ne_of_adj hwx) (by simp [hr23]),
          incCount_singleton ((redGraph H C).ne_of_adj hyz)]
      omega
    have hinc_add : incCount E_add q =
        (if v = q then 1 else 0) + (if w = q then 1 else 0) +
        (if x = q then 1 else 0) + (if y = q then 1 else 0) := by
      dsimp only [E_add]
      rw [incCount_insert ((blueGraph H C).ne_of_adj hvw) (by simp [hb12]),
          incCount_singleton ((blueGraph H C).ne_of_adj hxy)]
      omega
    dsimp only [D, E_D]
    omega
  have hsdiff_HD : cycleEdgeFinset H \ D.edgeFinset = E_rem := by
    rw [hD_edges]
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not]
    constructor
    · rintro ⟨hHmem, h1, _⟩; exact h1 hHmem
    · intro hrem
      refine ⟨(Finset.mem_sdiff.mp (hrem_sub_R hrem)).1, fun _ => hrem, fun hadd => ?_⟩
      exact (Finset.mem_sdiff.mp (hadd_sub_B hadd)).2 (Finset.mem_sdiff.mp (hrem_sub_R hrem)).1
  have hsdiff_DH : D.edgeFinset \ cycleEdgeFinset H = E_add := by
    rw [hD_edges]
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hnH⟩
      · exact (hnH h1.1).elim
      · exact h2
    · intro hadd
      exact ⟨Or.inr hadd, (Finset.mem_sdiff.mp (hadd_sub_B hadd)).2⟩
  refine ⟨{
    D := D
    u := u
    z := z
    huz := huz
    hle := fun a b hab => by
      have hmem : s(a, b) ∈ D.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
      rw [hD_edges, Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · exact hH.hamCycleGraph_le ((hamCycleGraph_adj hH.1.1 hH.2.1 a b).mpr (Finset.mem_sdiff.mp h1).1)
      · exact hC.hamCycleGraph_le ((hamCycleGraph_adj hC.1.1 hC.2.1 a b).mpr (Finset.mem_sdiff.mp (hadd_sub_B h2)).1)
    hdeg_u := by have := hdeg_formula u; simp [huz.symm] at this; omega
    hdeg_z := by have := hdeg_formula z; simp [huz] at this; omega
    hdeg_other := fun q hqu hqz => by
      have := hdeg_formula q
      simp [hqu.symm, hqz.symm] at this
      omega
    hcomp := by
      have h1 := numCycles_le_card_sdiff_of_hamCycle hH D (by rw [hsdiff_HD, hrem_card]; omega)
      rwa [hsdiff_HD, hrem_card] at h1
    hrem_card := by rw [hsdiff_HD, hrem_card]
    hadd_card := by rw [hsdiff_DH, hadd_card]
    hC_sub := by
      intro e he
      rw [Finset.mem_inter] at he
      rw [hD_edges, Finset.mem_union, Finset.mem_sdiff]
      left
      refine ⟨he.1, fun hrem => (Finset.mem_sdiff.mp (hrem_sub_R hrem)).2 he.2⟩
    hC_gain := by
      have hsym := edgeBeta_symm (S := cycleEdgeFinset H) (T := cycleEdgeFinset C) (by
        rw [← hamCycleGraph_edgeFinset hH.1.1 hH.2.1, ← hamCycleGraph_edgeFinset hC.1.1 hC.2.1,
            hH.toTwoFactor.card_edgeFinset, hC.toTwoFactor.card_edgeFinset])
      rw [hsym]
      unfold edgeBeta
      have hsdiff_CD : cycleEdgeFinset C \ D.edgeFinset =
          (cycleEdgeFinset C \ cycleEdgeFinset H) \ E_add := by
        rw [hD_edges]
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not]
        constructor
        · rintro ⟨hCmem, h1, h2⟩
          refine ⟨⟨hCmem, fun hHmem => ?_⟩, h2⟩
          exact (Finset.mem_sdiff.mp (hrem_sub_R (h1 hHmem))).2 hCmem
        · rintro ⟨⟨hCmem, hnH⟩, hnadd⟩
          exact ⟨hCmem, fun hHmem => (hnH hHmem).elim, hnadd⟩
      rw [hsdiff_CD, Finset.card_sdiff_of_subset hadd_sub_B, hadd_card]
      have hle_B : 2 ≤ (cycleEdgeFinset C \ cycleEdgeFinset H).card := by
        rw [← hadd_card]; exact Finset.card_le_card hadd_sub_B
      omega
  }⟩

/-! ## 5. Unified §2 Theorem: Short Circuit (`s ∈ {2, 3}`) or 5-Edge Window -/

/-- **Section 2 Dichotomy (`review/MANUSCRITO.md`, §2):**
Given distinct Hamiltonian cycles `H, C` (`β(H, C) > 0`), either:
1. There is a short alternating closed trail (`s ∈ {2, 3}`) yielding a 2-factor `T` with
   `β(H, T) + 3 * (numCycles T - 1) ≤ 9` and `β(T, C) < β(H, C)`; or
2. Every alternating closed trail has `≥ 8` edges (`≥ 4` red edges), yielding a 5-edge window
   `WindowSubgraph G H C` with `u ≠ z`. -/
theorem exists_short_circuit_or_window (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hpos : 0 < edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) :
    (∃ T : SimpleGraph V, IsTwoFactor G T ∧
      edgeBeta (cycleEdgeFinset H) T.edgeFinset + 3 * (numCycles T - 1) ≤ 9 ∧
      edgeBeta T.edgeFinset (cycleEdgeFinset C) < edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C))
    ∨ Nonempty (WindowSubgraph G H C) := by
  rcases exists_redBluePairing hH hC with ⟨P⟩
  by_cases hshort : ∃ d₀ : RDart H C, dartPeriod P d₀ ≤ 3
  · rcases hshort with ⟨d₀, hle3⟩
    exact Or.inl (short_circuit_twoFactor hH hC P d₀ hle3)
  · right
    push Not at hshort
    have hne_R : (cycleEdgeFinset H \ cycleEdgeFinset C).Nonempty := Finset.card_pos.mp hpos
    rcases hne_R with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with | _ a₀ b₀ =>
    let d₀ : RDart H C := ⟨(a₀, b₀), (redGraph_adj_iff hH C a₀ b₀).mpr he₀⟩
    have hper4 : 4 ≤ dartPeriod P d₀ := by have := hshort d₀; omega
    let d1 := (dartStep P ^ 1) d₀
    let d2 := (dartStep P ^ 2) d₀
    let d3 := (dartStep P ^ 3) d₀
    let v1 := d₀.1.1; let v2 := d₀.1.2
    let v3 := d1.1.1; let v4 := d1.1.2
    let v5 := d2.1.1; let v6 := d2.1.2
    let v7 := d3.1.1; let v8 := d3.1.2
    have hr0 : (redGraph H C).Adj v1 v2 := d₀.2
    have hr1 : (redGraph H C).Adj v3 v4 := d1.2
    have hr2 : (redGraph H C).Adj v5 v6 := d2.2
    have hr3 : (redGraph H C).Adj v7 v8 := d3.2
    have hb0 : (blueGraph H C).Adj v2 v3 := by
      have := dartStep_blue_adj P d₀
      simpa [d1, v2, v3] using this
    have hb1 : (blueGraph H C).Adj v4 v5 := by
      have hstep := dartStep_blue_adj P d1
      have h2 : dartStep P d1 = d2 := by
        dsimp only [d1, d2]
        rw [pow_succ' (dartStep P) 1, Equiv.Perm.mul_apply]
      simpa [h2, v4, v5] using hstep
    have hb2 : (blueGraph H C).Adj v6 v7 := by
      have hstep := dartStep_blue_adj P d2
      have h3 : dartStep P d2 = d3 := by
        dsimp only [d2, d3]
        rw [pow_succ' (dartStep P) 2, Equiv.Perm.mul_apply]
      simpa [h3, v6, v7] using hstep
    have hred_ne : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j →
        s(((dartStep P ^ i) d₀).1.1, ((dartStep P ^ i) d₀).1.2) ≠
        s(((dartStep P ^ j) d₀).1.1, ((dartStep P ^ j) d₀).1.2) := by
      intro i j hi hj hne heq
      exact hne (dartStep_red_edge_inj P d₀ (by omega) (by omega) heq)
    have hblue_ne : ∀ i j : ℕ, i < 3 → j < 3 → i ≠ j →
        s(((dartStep P ^ i) d₀).1.2, ((dartStep P ^ (i + 1)) d₀).1.1) ≠
        s(((dartStep P ^ j) d₀).1.2, ((dartStep P ^ (j + 1)) d₀).1.1) := by
      intro i j hi hj hne heq
      exact hne (dartStep_blue_edge_inj P d₀ (by omega) (by omega) heq)
    have hr01 : s(v1, v2) ≠ s(v3, v4) := hred_ne 0 1 (by omega) (by omega) (by omega)
    have hr02 : s(v1, v2) ≠ s(v5, v6) := hred_ne 0 2 (by omega) (by omega) (by omega)
    have hr03 : s(v1, v2) ≠ s(v7, v8) := hred_ne 0 3 (by omega) (by omega) (by omega)
    have hr12 : s(v3, v4) ≠ s(v5, v6) := hred_ne 1 2 (by omega) (by omega) (by omega)
    have hr13 : s(v3, v4) ≠ s(v7, v8) := hred_ne 1 3 (by omega) (by omega) (by omega)
    have hr23 : s(v5, v6) ≠ s(v7, v8) := hred_ne 2 3 (by omega) (by omega) (by omega)
    have hb01 : s(v2, v3) ≠ s(v4, v5) := hblue_ne 0 1 (by omega) (by omega) (by omega)
    have hb02 : s(v2, v3) ≠ s(v6, v7) := hblue_ne 0 2 (by omega) (by omega) (by omega)
    have hb12 : s(v4, v5) ≠ s(v6, v7) := hblue_ne 1 2 (by omega) (by omega) (by omega)
    by_cases h16 : v1 ≠ v6
    · exact windowSubgraph_of_five_edges hH hC h16 hr0 hr1 hr2 hb0 hb1 hr01 hr02 hr12 hb01
    · by_cases h38 : v3 ≠ v8
      · exact windowSubgraph_of_five_edges hH hC h38 hr1 hr2 hr3 hb1 hb2 hr12 hr13 hr23 hb12
      · push Not at h16 h38
        have h48 : v4 ≠ v8 := by
          rw [← h38]
          exact ((redGraph H C).ne_of_adj hr1).symm
        have hb17 : (blueGraph H C).Adj v1 v7 := by rwa [h16]
        have hr1_sym : (redGraph H C).Adj v4 v3 := ((redGraph H C).adj_comm _ _).mp hr1
        have hr0_sym : (redGraph H C).Adj v2 v1 := ((redGraph H C).adj_comm _ _).mp hr0
        have hb0_sym : (blueGraph H C).Adj v3 v2 := ((blueGraph H C).adj_comm _ _).mp hb0
        exact windowSubgraph_of_five_edges hH hC h48 hr1_sym hr0_sym hr3 hb0_sym hb17
          (by rw [Sym2.eq_swap (a := v4), Sym2.eq_swap (a := v2)]; exact hr01.symm)
          (by rw [Sym2.eq_swap (a := v4)]; exact hr13)
          (by rw [Sym2.eq_swap (a := v2)]; exact hr03)
          (by rw [Sym2.eq_swap (a := v3), h16]; exact hb02)

end RedBlue

end Window

end Kazazi

#print axioms Kazazi.degree_edge_update
#print axioms Kazazi.redGraph_degree_eq_blueGraph_degree
#print axioms Kazazi.dartStep_pow_ne_revDart
#print axioms Kazazi.exists_short_circuit_or_window
