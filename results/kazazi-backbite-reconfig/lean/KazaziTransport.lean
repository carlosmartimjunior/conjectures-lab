import KazaziLocalBase

namespace Kazazi

open Classical
noncomputable section

variable {V : Type*}

/-- The support after suppressing z. Using a subtype deletes the vertex even
when the ambient graph contains additional edges at it. -/
def contractedSupport (S : SimpleGraph V) (z : V) : SimpleGraph {v : V // v ≠ z} where
  Adj x y := S.Adj x.val y.val ∨ x ≠ y ∧ S.Adj x.val z ∧ S.Adj z y.val
  symm := by
    constructor
    intro x y h
    rcases h with h | ⟨hne, h₁, h₂⟩
    · exact Or.inl (S.adj_symm h)
    · exact Or.inr ⟨Ne.symm hne, S.adj_symm h₂, S.adj_symm h₁⟩
  loopless := by constructor; intro x h; exact h.elim S.irrefl (fun h => h.1 rfl)

/-- Restriction of an ordered state to the remaining vertex set. -/
def contractOrder (z : V) (p : List V) : List {v : V // v ≠ z} :=
  p.filterMap fun v => if h : v ≠ z then some ⟨v,h⟩ else none

private theorem contractOrder_mem (z : V) (x : {v : V // v ≠ z}) (p : List V) :
    x ∈ contractOrder z p ↔ x.val ∈ p := by
  rw [contractOrder, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hh⟩
    split at hh
    · cases hh
      exact ha
    · contradiction
  · intro h
    exact ⟨x.val, h, by simp [x.property]⟩

private theorem contractOrder_chain (S : SimpleGraph V) (z : V) (p : List V)
    (hnd : p.Nodup) (hc : p.IsChain S.Adj) :
    (contractOrder z p).IsChain (contractedSupport S z).Adj := by
  induction p with
  | nil => simp [contractOrder]
  | cons a p ih =>
    have hn := List.nodup_cons.mp hnd
    have hct := hc.tail
    by_cases ha : a = z
    · simpa [contractOrder, ha] using ih hn.2 hct
    cases p with
    | nil => simp [contractOrder, ha]
    | cons b r =>
      have hab := (List.isChain_cons_cons.mp hc).1
      by_cases hb : b = z
      · subst b
        have hzn := (List.nodup_cons.mp hn.2).1
        cases r with
        | nil => simp [contractOrder, ha]
        | cons c r =>
          have hzC := (List.isChain_cons_cons.mp hct).1
          have hcz : c ≠ z := fun he => hzn (by simp [he])
          have hac : a ≠ c := fun he => hn.1 (by simp [he])
          have htail := ih hn.2 hct
          have ht : contractOrder z (z :: c :: r) =
              ⟨c,hcz⟩ :: contractOrder z r := by simp [contractOrder, hcz]
          rw [ht] at htail
          have hy : contractOrder z (a :: z :: c :: r) =
              ⟨a,ha⟩ :: ⟨c,hcz⟩ :: contractOrder z r := by simp [contractOrder, ha, hcz]
          rw [hy, List.isChain_cons_cons]
          exact ⟨Or.inr ⟨fun h => hac (congrArg Subtype.val h), hab, hzC⟩, htail⟩
      · have htail := ih hn.2 hct
        simp only [contractOrder, List.filterMap_cons, dite_eq_left hb] at htail
        simp only [contractOrder, List.filterMap_cons, dite_eq_left ha, dite_eq_left hb,
          List.isChain_cons_cons]
        exact ⟨Or.inl hab, htail⟩

/-- Suppression projects every Hamiltonian path. Under degree two the only
possible newly adjacent distinct pair consists of the two specified neighbors. -/
theorem contract_deg2 [Fintype V] (S : SimpleGraph V) (z : V)
    (p : List V) (hp : IsHamPath S p) :
    IsHamPath (contractedSupport S z) (contractOrder z p) := by
  refine ⟨?_, fun x => (contractOrder_mem z x p).mpr (hp.2.1 x.val),
    contractOrder_chain S z p hp.1 hp.2.2⟩
  have hnd := hp.1
  clear hp
  induction p with
  | nil => simp [contractOrder]
  | cons a r ih =>
    have hh := List.nodup_cons.mp hnd
    by_cases ha : a = z
    · simpa [contractOrder, ha] using ih hh.2
    · have hr := ih hh.2
      change (contractOrder z (a :: r)).Nodup
      rw [show contractOrder z (a :: r) = ⟨a,ha⟩ :: contractOrder z r by
        simp [contractOrder, ha]]
      exact List.nodup_cons.mpr ⟨fun h => hh.1 ((contractOrder_mem z _ r).mp h), hr⟩

private theorem contractOrder_append (z : V) (p q : List V) :
    contractOrder z (p ++ q) = contractOrder z p ++ contractOrder z q := by
  simp [contractOrder, List.filterMap_append]

private theorem contractOrder_reverse (z : V) (p : List V) :
    contractOrder z p.reverse = (contractOrder z p).reverse := by
  induction p with
  | nil => simp [contractOrder]
  | cons a p ih =>
    rw [List.reverse_cons, contractOrder_append, ih]
    by_cases ha : a = z <;> simp [contractOrder, ha]

/-- When cutting the cyclic reading at an edge away from z, the projected
Hamiltonian path has the same closing edge in the contracted support. -/
theorem contract_cycle_away_from_separator [Fintype V] (S : SimpleGraph V) (z : V)
    {a b : V} (ha : a ≠ z) (hb : b ≠ z) (middle : List V)
    (h : IsHamCycle S (a :: middle ++ [b])) (hn : 3 ≤ Fintype.card {v : V // v ≠ z}) :
    IsHamCycle (contractedSupport S z) (contractOrder z (a :: middle ++ [b])) := by
  have hp := contract_deg2 S z _ h.1
  have he : contractOrder z (a :: middle ++ [b]) =
      ⟨a,ha⟩ :: contractOrder z middle ++ [⟨b,hb⟩] := by
    rw [show a :: middle ++ [b] = (a :: middle) ++ [b] by rfl, contractOrder_append]
    simp only [contractOrder, List.filterMap_cons, dite_eq_left ha, dite_eq_left hb, List.filterMap_nil]
  have hlast : (a :: middle ++ [b])[(a :: middle ++ [b]).length-1]'(by simp) = b := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [List.getElem_append_right (by simp)]
    simp
  obtain ⟨_,hclose⟩ := h.2.2
  rw [hlast] at hclose
  rw [he] at hp ⊢
  refine ⟨hp, hp.length_eq.symm ▸ hn, by simp, ?_⟩
  change (contractedSupport S z).Adj
    (((⟨a,ha⟩ :: contractOrder z middle) ++ [⟨b,hb⟩])[_]'_)
    ⟨a,ha⟩
  let l : List {v : V // v ≠ z} := ⟨a,ha⟩ :: contractOrder z middle
  let finish : {v : V // v ≠ z} := ⟨b,hb⟩
  have he : (l ++ [finish])[(l ++ [finish]).length - 1]'(by simp) = finish := by
    rw [List.getElem_append_right (by simp)]
    simp
  change (contractedSupport S z).Adj ((l ++ [finish])[_]'_) ⟨a,ha⟩
  rw [he]
  exact Or.inl hclose

private theorem rotation_at_join {S : SimpleGraph V} {a b : V} (pre post : List V)
    (h : S.Adj a b) :
    SameHamPath ((a :: pre) ++ b :: post) ((a :: pre).reverse ++ b :: post) ∨
      BackbiteStep S ((a :: pre) ++ b :: post) ((a :: pre).reverse ++ b :: post) := by
  cases pre with
  | nil => exact Or.inl (.refl _)
  | cons c rest =>
    let l := a :: c :: rest
    have hb : (l ++ b :: post)[l.length]'(by simp) = b := by
      rw [List.getElem_append_right (le_refl _)]
      simp
    have ha : (l ++ b :: post)[0]'(by simp [l]) = a := by simp [l]
    have hi : l.length < (l ++ b :: post).length := by
      simp only [List.length_append, List.length_cons]
      omega
    refine Or.inr (BackbiteStep.of_left ⟨l.length, by simp, hi,
      by simp only [l, List.length_cons]; omega, ?_, ?_⟩)
    · rwa [ha, hb]
    · unfold backbiteAt
      rw [List.take_append_of_le_length (le_refl _), List.take_length,
        List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]

/-- Projection of a rotation whose active vertex and pivot both survive.
The old predecessor of the pivot is allowed to be z. -/
theorem contract_step_surviving_pivot (S : SimpleGraph V) (z : V) {a b : V}
    (ha : a ≠ z) (hb : b ≠ z) (hadj : S.Adj a b) (pre post : List V) :
    let p := contractOrder z ((a :: pre) ++ b :: post)
    let q := contractOrder z ((a :: pre).reverse ++ b :: post)
    SameHamPath p q ∨ BackbiteStep (contractedSupport S z) p q := by
  have hp : contractOrder z (a :: pre) = ⟨a,ha⟩ :: contractOrder z pre := by simp [contractOrder, ha]
  have hq : contractOrder z (b :: post) = ⟨b,hb⟩ :: contractOrder z post := by simp [contractOrder, hb]
  dsimp only
  rw [contractOrder_append, contractOrder_append, contractOrder_reverse, hp, hq]
  exact rotation_at_join (contractOrder z pre) (contractOrder z post) (Or.inl hadj)

/-- If the deleted separator is the opposite pivot, the projected move is
only an orientation change. -/
theorem contract_step_opposite_pivot (z : V) (pre : List V) :
    SameHamPath (contractOrder z (pre ++ [z])) (contractOrder z (pre.reverse ++ [z])) := by
  rw [contractOrder_append, contractOrder_append, contractOrder_reverse]
  exact Or.inr (by simp [contractOrder])

/-- An active separator is replaced by its old path-neighbor. The shortcut
in the contracted support supplies the new adjacency of the rotation. -/
theorem contract_step_active_separator (S : SimpleGraph V) (z : V) {a b : V}
    (ha : a ≠ z) (hb : b ≠ z) (hab : a ≠ b)
    (haz : S.Adj a z) (hzb : S.Adj z b) (pre post : List V) :
    let p := contractOrder z ((z :: a :: pre) ++ b :: post)
    let q := contractOrder z ((z :: a :: pre).reverse ++ b :: post)
    SameHamPath p q ∨ BackbiteStep (contractedSupport S z) p q := by
  have hp : contractOrder z (z :: a :: pre) = ⟨a,ha⟩ :: contractOrder z pre := by
    simp [contractOrder, ha]
  have hq : contractOrder z (b :: post) = ⟨b,hb⟩ :: contractOrder z post := by
    simp [contractOrder, hb]
  dsimp only
  rw [contractOrder_append, contractOrder_append, contractOrder_reverse, hp, hq]
  exact rotation_at_join (contractOrder z pre) (contractOrder z post)
    (Or.inr ⟨fun he => hab (congrArg Subtype.val he), haz, hzb⟩)

/-- All elementary rotations project to a rotation or to the same undirected
state. The degree-two hypothesis is expressed by the two allowed neighbors. -/
theorem contract_left_step {S : SimpleGraph V} {z a b : V}
    (hz : ∀ x, S.Adj z x → x = a ∨ x = b) {p q : List V}
    (hnd : p.Nodup) (hchain : p.IsChain S.Adj) (h : LeftBackbiteStep S p q) :
    SameHamPath (contractOrder z p) (contractOrder z q) ∨
      BackbiteStep (contractedSupport S z) (contractOrder z p) (contractOrder z q) := by
  obtain ⟨j,h0,hj,h2,hadj,rfl⟩ := h
  have hsplit : p.take j ++ p[j] :: p.drop (j+1) = p := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hnew : backbiteAt p j = (p.take j).reverse ++ p[j] :: p.drop (j+1) := by
    unfold backbiteAt
    rw [List.drop_eq_getElem_cons hj]
  rw [hnew]
  by_cases hpiv : p[j] = z
  · have hlast : p.length ≤ j+1 := by
      by_contra! hn
      have hpre := (List.isChain_iff_getElem.mp hchain) (j-1) (by omega)
      have hsuf := (List.isChain_iff_getElem.mp hchain) j hn
      have he : j-1+1 = j := by omega
      have hpre' : S.Adj (p[j - 1]'(by omega)) z := by simpa only [he, hpiv] using hpre
      rw [hpiv] at hsuf hadj
      have h01 : p[0]'h0 ≠ p[j-1]'(by omega) := fun h =>
        (by omega : 0 ≠ j-1) ((List.Nodup.getElem_inj_iff hnd).mp h)
      have h02 : p[0]'h0 ≠ p[j+1]'hn := fun h =>
        (by omega : 0 ≠ j+1) ((List.Nodup.getElem_inj_iff hnd).mp h)
      have h12 : p[j-1]'(by omega) ≠ p[j+1]'hn := fun h =>
        (by omega : j-1 ≠ j+1) ((List.Nodup.getElem_inj_iff hnd).mp h)
      rcases hz _ (S.adj_symm hadj) with h | h <;>
        rcases hz _ (S.adj_symm hpre') with h' | h' <;>
        rcases hz _ hsuf with h'' | h'' <;> aesop
    have hpost : p.drop (j+1) = [] := List.drop_of_length_le hlast
    rw [hpiv, hpost]
    left
    have hold : p.take j ++ [z] = p := by simpa only [hpiv,hpost] using hsplit
    conv_lhs => rw [← hold]
    exact contract_step_opposite_pivot z (p.take j)
  · have ht : (p.take j).length = j := by simp [Nat.le_of_lt hj]
    have htake : p.take j = p[0]'h0 :: p[1]'(by omega) :: (p.take j).drop 2 := by
      have h₀ := List.drop_eq_getElem_cons (l := p.take j) (i := 0) (by omega)
      have h₁ := List.drop_eq_getElem_cons (l := p.take j) (i := 1) (by omega)
      simpa only [List.drop_zero, List.getElem_take, h₁] using h₀
    have hold : (p[0]'h0 :: p[1]'(by omega) :: (p.take j).drop 2) ++ p[j] :: p.drop (j+1) = p := by
      calc _ = _ := congrArg (· ++ p[j] :: p.drop (j+1)) htake.symm
           _ = p := hsplit
    rw [htake]
    by_cases ha : p[0]'h0 = z
    · have hn : p[1]'(by omega) ≠ z := fun h =>
        Nat.zero_ne_one ((List.Nodup.getElem_inj_iff hnd).mp (ha.trans h.symm))
      have hb : p[1]'(by omega) ≠ p[j] := fun h =>
        (by omega : 1 ≠ j) ((List.Nodup.getElem_inj_iff hnd).mp h)
      have he := (List.isChain_iff_getElem.mp hchain) 0 (by omega)
      rw [ha] at hadj he ⊢
      have hold' : (z :: p[1]'(by omega) :: (p.take j).drop 2) ++ p[j] :: p.drop (j+1) = p := by
        simpa only [ha] using hold
      simpa only [hold'] using (contract_step_active_separator S z hn hpiv hb (S.adj_symm he) hadj
        ((p.take j).drop 2) (p.drop (j+1)))
    · simpa only [hold] using (contract_step_surviving_pivot S z ha hpiv hadj
        (p[1]'(by omega) :: (p.take j).drop 2) (p.drop (j+1)))

theorem contract_backbite_step [Fintype V] {S : SimpleGraph V} {z a b : V}
    (hz : ∀ x, S.Adj z x → x = a ∨ x = b) {p q : List V}
    (hp : IsHamPath S p) (h : BackbiteStep S p q) :
    SameHamPath (contractOrder z p) (contractOrder z q) ∨
      BackbiteStep (contractedSupport S z) (contractOrder z p) (contractOrder z q) := by
  have project {u v : List V} (he : SameHamPath u v) :
      SameHamPath (contractOrder z u) (contractOrder z v) := by
    rcases he with rfl | rfl
    · exact .refl _
    · exact Or.inr (contractOrder_reverse z u)
  obtain ⟨u, v, hu, hv, hstep⟩ := h
  have huH := hp.of_sameHamPath hu
  rcases contract_left_step hz huH.1 huH.2.2 hstep with he | hs
  · exact Or.inl ((project hu).trans (he.trans (project hv).symm))
  · obtain ⟨x,y,hx,hy,hl⟩ := hs
    exact Or.inr ⟨x,y,(project hu).trans hx,(project hv).trans hy,hl⟩

theorem contract_backbite_reach [Fintype V] {S : SimpleGraph V} {z a b : V}
    (hz : ∀ x, S.Adj z x → x = a ∨ x = b) {p q : List V}
    (hp : IsHamPath S p) (h : BackbiteReach S p q) :
    SameComponent (contractedSupport S z) (contractOrder z p) (contractOrder z q) := by
  induction h with
  | refl => exact .refl _ _
  | tail hr hs ih =>
    exact ih.trans ((contract_backbite_step hz (BackbiteReach.preserves_isHamPath hp hr) hs).elim
      (SameComponent.of_sameHamPath _) SameComponent.of_step)

/-- The fresh vertex is none. Existing vertices are embedded by some. -/
def subdividedSupport (S : SimpleGraph V) (a b : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some v | some v, none => v = a ∨ v = b
    | some u, some v => S.Adj u v ∧ s(u,v) ≠ s(a,b)
  symm := by
    constructor
    intro x y
    cases x <;> cases y
    · exact id
    · exact id
    · exact id
    · rintro ⟨h₁,h₂⟩
      exact ⟨S.adj_symm h₁, fun he => h₂ (Sym2.eq_swap.trans he)⟩
  loopless := by
    constructor
    intro v
    cases v
    · exact id
    · exact fun h => S.irrefl h.1

/-- At a degree-two vertex a path can omit ab only when a is an endpoint. -/
theorem omitted_subdivision_edge_at_endpoint [Fintype V] {S : SimpleGraph V} {a b d : V}
    (hdeg : ∀ x, S.Adj a x → x = b ∨ x = d) {p : List V}
    (hp : IsHamPath S p) (hm : s(a,b) ∉ pathEdgeFinset p) :
    p.head? = some a ∨ p.getLast? = some a := by
  obtain ⟨i,hi,ha⟩ := List.mem_iff_getElem.mp (hp.2.1 a)
  by_cases h₀ : i = 0
  · left
    subst i
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, ha]
  by_cases hj : i+1 < p.length
  · exfalso
    have hi' : i-1+1 = i := by omega
    have hpre : S.Adj a (p[i - 1]'(by omega)) := S.adj_symm (by
      simpa only [hi',ha] using (List.isChain_iff_getElem.mp hp.2.2) (i-1) (by omega))
    have hpost : S.Adj a p[i+1] := by
      simpa only [ha] using (List.isChain_iff_getElem.mp hp.2.2) i hj
    have hai : p[i - 1 + 1]'(by omega) = a := by simpa only [hi'] using ha
    have hn₁ : (p[i - 1]'(by omega)) ≠ b := fun hh =>
      hm ((mem_pathEdgeFinset_iff _ _).mpr ⟨i-1, by omega, by rw [hai,hh,Sym2.eq_swap]⟩)
    have hn₂ : (p[i+1]'hj) ≠ b := fun hh =>
      hm ((mem_pathEdgeFinset_iff _ _).mpr ⟨i, hj, by rw [ha,hh]⟩)
    have h₁ := (hdeg _ hpre).resolve_left hn₁
    have h₂ := (hdeg _ hpost).resolve_left hn₂
    have he := (List.Nodup.getElem_inj_iff hp.1).mp (h₁.trans h₂.symm)
    omega
  · right
    have hi' : i = p.length - 1 := by omega
    rw [List.getLast?_eq_getElem?, ← hi', List.getElem?_eq_getElem hi, ha]

/-- Lift a path omitting the subdivided edge by attaching the new vertex at
the active endpoint a. -/
theorem subdivide_attach [Fintype V] (S : SimpleGraph V) {a b : V} (tail : List V)
    (hp : IsHamPath S (a :: tail)) (hm : s(a,b) ∉ pathEdgeFinset (a :: tail)) :
    IsHamPath (subdividedSupport S a b) (none :: (a :: tail).map some) := by
  have hchain : ((a :: tail).map some).IsChain (subdividedSupport S a b).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    rw [List.getElem_map, List.getElem_map]
    refine ⟨(List.isChain_iff_getElem.mp hp.2.2) i hi, ?_⟩
    intro he
    exact hm ((mem_pathEdgeFinset_iff _ _).mpr ⟨i, hi, he.symm⟩)
  refine ⟨List.nodup_cons.mpr ⟨by simp, hp.1.map (Option.some_injective _)⟩, ?_, ?_⟩
  · intro v
    cases v with
    | none => exact List.mem_cons_self
    | some v =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hp.2.1 v, rfl⟩)
  · cases tail with
    | nil => exact List.isChain_cons_cons.mpr ⟨Or.inl rfl, by simp⟩
    | cons v rest => exact List.isChain_cons_cons.mpr ⟨Or.inl rfl, hchain⟩

/-- The two attachments in the same fiber are joined by the rotation with
opposite pivot. The assertion includes the concrete lists on both sides. -/
theorem subdivision_flip_attachment (S : SimpleGraph V) (a b : V) (middle : List V) :
    BackbiteStep (subdividedSupport S a b)
      (none :: some a :: middle.map some ++ [some b])
      (some a :: middle.map some ++ [some b, none]) := by
  let p : List (Option V) := some a :: middle.map some ++ [some b]
  have hp : p.reverse.length = p.length := List.length_reverse
  have hp2 : 2 ≤ p.length := by simp [p]
  have hphead : (p.reverse ++ [none])[0]'(by simp) = some b := by
    simp [p, List.reverse_append]
  have hpend : (p.reverse ++ [none])[p.length]'(by simp) = none := by
    rw [List.getElem_append_right (by omega)]
    simp
  refine ⟨p.reverse ++ [none], p ++ [none], ?_, ?_, ?_⟩
  · exact Or.inr (by simp [p, List.reverse_cons, List.append_assoc])
  · exact Or.inl (by simp [p, List.append_assoc])
  · refine ⟨p.length, by simp, by simp, hp2, ?_, ?_⟩
    · rw [hphead, hpend]
      exact Or.inr rfl
    · unfold backbiteAt
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.reverse_reverse, List.nil_append]

/-- Assemble the path-level lifting proof from the elementary fiber cases.
The elementary hypothesis is stated on actual edges of the reconfiguration
graph and can use an extra opposite-pivot move. -/
theorem lift_backbite_reach {W : Type*} {S : SimpleGraph V} {T : SimpleGraph W}
    (lift : List V → List W)
    (step : ∀ p q, BackbiteStep S p q → SameComponent T (lift p) (lift q))
    {p q : List V} (h : BackbiteReach S p q) :
    SameComponent T (lift p) (lift q) := by
  induction h with
  | refl => exact .refl _ _
  | tail _ hs ih => exact ih.trans (step _ _ hs)

/-- Simultaneous bridge transport from cardinalities and shared-edge accounting.
Applies to suppression (d = 1, g = 0) and subdivision (d = 0, g = 1). -/
theorem transport_cost_of_overlap {α β : Type*} (A B : Finset α) (A' B' : Finset β)
    (d g : ℕ) (hsize : A'.card + d = A.card + g)
    (hoverlap : (A ∩ B).card + g ≤ (A' ∩ B').card + d) :
    (A' \ B').card ≤ (A \ B).card := by
  have h := Finset.card_sdiff_add_card_inter A B
  have h' := Finset.card_sdiff_add_card_inter A' B'
  omega

/-- Delete the separator incidences and add the shortcut precisely when the
state used both. Edges elsewhere are retained. -/
def contractEdges {α : Type*} (az zb ab : α) (A : Finset α) : Finset α :=
  let remaining := (A.erase az).erase zb
  if az ∈ A ∧ zb ∈ A then insert ab remaining else remaining

private theorem contract_card {α : Type*} {A : Finset α} {az zb ab : α}
    (hneq : az ≠ zb) (hnew : az ∈ A → zb ∈ A → ab ∉ A) :
    (az ∈ A ∨ zb ∈ A → (contractEdges az zb ab A).card + 1 = A.card) ∧
      A.card ≤ (contractEdges az zb ab A).card + 1 := by
  by_cases ha : az ∈ A <;> by_cases hb : zb ∈ A
  · have hb' : zb ∈ A.erase az := Finset.mem_erase.mpr ⟨Ne.symm hneq,hb⟩
    have hf : ab ∉ (A.erase az).erase zb := fun hm =>
      hnew ha hb (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
    have hx := Finset.card_erase_add_one ha
    have hy := Finset.card_erase_add_one hb'
    simp only [contractEdges, ite_eq_left (And.intro ha hb), Finset.card_insert_of_notMem hf]
    exact ⟨fun _ => by omega, by omega⟩
  · have hpos := Finset.card_pos.mpr ⟨az,ha⟩
    simp [contractEdges, ha, hb, Nat.sub_add_cancel hpos]
  · simp [contractEdges, ha, Finset.card_erase_add_one hb]
  · simp [contractEdges, ha, hb]

private theorem contract_edges_mono {α : Type*} (az zb ab : α) {A B : Finset α}
    (h : A ⊆ B) : contractEdges az zb ab A ⊆ contractEdges az zb ab B := by
  intro e he
  by_cases hA : az ∈ A ∧ zb ∈ A
  · have hB : az ∈ B ∧ zb ∈ B := ⟨h hA.1,h hA.2⟩
    simp only [contractEdges, ite_eq_left hA, ite_eq_left hB, Finset.mem_insert, Finset.mem_erase] at he ⊢
    aesop
  · by_cases hB : az ∈ B ∧ zb ∈ B <;>
      simp_all [contractEdges, Finset.mem_erase] <;> aesop

/-- The contraction cost bound applies to the two paths together, including
the case when their remaining attachments differ. -/
theorem contract_bridge_costs {α : Type*} (A B : Finset α) {az zb ab : α}
    (hneq : az ≠ zb) (hA : az ∈ A ∨ zb ∈ A)
    (hnew : az ∈ A → zb ∈ A → ab ∉ A) :
    (contractEdges az zb ab A \ contractEdges az zb ab B).card ≤ (A \ B).card := by
  refine transport_cost_of_overlap A B _ _ 1 0 (by simpa using (contract_card hneq hnew).1 hA) ?_
  have hz : az ∈ A ∩ B → zb ∈ A ∩ B → ab ∉ A ∩ B := by
    intro ha hb hc
    exact hnew (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hc).1
  have hi := (contract_card hneq hz).2
  have hsub : contractEdges az zb ab (A ∩ B) ⊆ contractEdges az zb ab A ∩ contractEdges az zb ab B :=
    Finset.subset_inter
    (contract_edges_mono az zb ab Finset.inter_subset_left)
    (contract_edges_mono az zb ab Finset.inter_subset_right)
  have hl := Finset.card_le_card hsub
  omega

/-- The uniform subdivision rule attaches at a on paths omitting ab. -/
def subdivideEdges {α : Type*} (ab az zb : α) (A : Finset α) : Finset α :=
  if ab ∈ A then insert az (insert zb (A.erase ab)) else insert az A

theorem lift_bridge_costs {α : Type*} (A B : Finset α) {ab az zb : α}
    (hzb : zb ≠ ab) (haz : az ≠ zb) (hza : zb ∉ A) (hzb' : zb ∉ B) :
    (subdivideEdges ab az zb A \ subdivideEdges ab az zb B).card ≤ (A \ B).card := by
  have subset :
      subdivideEdges ab az zb A \ subdivideEdges ab az zb B ⊆
        insert zb ((A \ B).erase ab) := by
    intro e he
    simp only [Finset.mem_sdiff] at he
    by_cases hAB : ab ∈ A <;> by_cases hBB : ab ∈ B <;>
      simp_all [subdivideEdges, Finset.mem_insert, Finset.mem_erase] <;> aesop
  by_cases hh : ab ∈ A \ B
  · apply (Finset.card_le_card subset).trans
    have h := Finset.card_insert_le zb ((A \ B).erase ab)
    rw [Finset.card_erase_of_mem hh] at h
    have hn : 0 < (A \ B).card := Finset.card_pos.mpr ⟨ab,hh⟩
    omega
  · apply Finset.card_le_card
    intro e he
    have hf := subset he
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exfalso
      have hA : ab ∈ A := by
        by_contra hn
        simp [subdivideEdges, hn, Ne.symm haz, hza] at he
      have hB : ab ∈ B := by
        by_contra hn
        exact hh (Finset.mem_sdiff.mpr ⟨hA,hn⟩)
      exact (Finset.mem_sdiff.mp he).2 (by simp [subdivideEdges, hB])
    · exact (Finset.mem_erase.mp hf).2

theorem subdivide_preserves_cycle_beta {α : Type*} (H C : Finset α) {ab az zb : α}
    (hh : ab ∈ H) (hc : ab ∈ C) (ha : az ∉ H) (hb : az ∉ C)
    (hza : zb ∉ H) (hzb : zb ∉ C) :
    (subdivideEdges ab az zb H \ subdivideEdges ab az zb C).card = (H \ C).card := by
  congr 1
  ext e
  simp only [subdivideEdges, ite_eq_left hh, ite_eq_left hc, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_erase]
  constructor
  · rintro ⟨rfl | rfl | ⟨_,hm⟩,hn⟩
    · exact (hn (Or.inl rfl)).elim
    · exact (hn (Or.inr (Or.inl rfl))).elim
    · exact ⟨hm, fun h => hn (Or.inr (Or.inr ⟨‹e ≠ ab›,h⟩))⟩
  · rintro ⟨hm,hn⟩
    have hne : e ≠ ab := fun he => hn (he ▸ hc)
    refine ⟨Or.inr (Or.inr ⟨hne,hm⟩), ?_⟩
    rintro (rfl | rfl | ⟨_,h⟩)
    · exact ha hm
    · exact hza hm
    · exact hn h

/-- Coordinate composition. P can require both route reachability and bridge
inequalities simultaneously. The elementary edits must preserve P with all
other coordinates held at their current values. -/
theorem transport_route_and_bridge_across_gaps {k : ℕ} (P : (Fin k → ℕ) → Prop)
    (base : P (fun _ => 1))
    (contract : ∀ q i, q i = 1 → P q → P (Function.update q i 0))
    (subdivide : ∀ q i, 0 < q i → P q → P (Function.update q i (q i + 1))) :
    ∀ q, P q := by
  intro target
  have single : ∀ (q : Fin k → ℕ) (i : Fin k) (m : ℕ),
      q i = 1 → P q → P (Function.update q i m) := by
    intro q i m hq hP
    cases m with
    | zero => exact contract q i hq hP
    | succ m =>
      induction m with
      | zero =>
        have he : Function.update q i 1 = q := by
          funext j
          by_cases hij : j = i <;> simp [hij, hq]
        simpa [he] using hP
      | succ m ih =>
        have h := subdivide (Function.update q i (m+1)) i (by simp) ih
        have he : Function.update (Function.update q i (m+1)) i
            (Function.update q i (m+1) i + 1) = Function.update q i (m+2) := by
          funext j
          by_cases hij : j = i <;> simp [hij]
        exact he ▸ h
  have all : ∀ s : Finset (Fin k), P (fun i => if i ∈ s then target i else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using base
    | @insert i s hi ih =>
      let q : Fin k → ℕ := fun j => if j ∈ s then target j else 1
      have he : Function.update q i (target i) =
          (fun j => if j ∈ insert i s then target j else 1) := by
        funext j
        by_cases hj : j = i <;> simp [q, hj]
      exact he ▸ single q i (target i) (by simp [q, hi]) ih
  simpa using all Finset.univ

private theorem subdivide_chain_of_omits (S : SimpleGraph V) {a b : V} {p : List V}
    (hp : p.IsChain S.Adj) (hm : s(a,b) ∉ pathEdgeFinset p) :
    (p.map some).IsChain (subdividedSupport S a b).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map] at hi
  rw [List.getElem_map, List.getElem_map]
  refine ⟨(List.isChain_iff_getElem.mp hp) i hi, ?_⟩
  intro he
  exact hm ((mem_pathEdgeFinset_iff _ _).mpr ⟨i, hi, he.symm⟩)

private theorem subdivide_mem_path_edges {p : List V} {x y : V}
    (he : s(x,y) ∈ pathEdgeFinset p) : x ∈ p ∧ y ∈ p := by
  obtain ⟨i, hi, he⟩ := (mem_pathEdgeFinset_iff _ _).mp he
  rcases Sym2.eq_iff.mp he with h | h <;> exact
    ⟨h.1.symm ▸ List.getElem_mem _, h.2.symm ▸ List.getElem_mem _⟩

/-- Replace an occurrence of the common edge by its two-edge subdivision.
The statement keeps the orientation of both parts of the path. -/
theorem subdivide_insert_between [Fintype V] {S : SimpleGraph V} {a b : V}
    {left right : List V} (hp : IsHamPath S ((left ++ [a]) ++ b :: right)) :
    IsHamPath (subdividedSupport S a b)
      ((left ++ [a]).map some ++ none :: (b :: right).map some) := by
  let L := left ++ [a]
  let R := b :: right
  have hnd := List.nodup_append.mp hp.1
  have hAl : a ∈ L := by simp [L]
  have hBr : b ∈ R := by simp [R]
  have hBl : b ∉ L := fun hh => hnd.2.2 b hh b hBr rfl
  have hAr : a ∉ R := fun hh => hnd.2.2 a hAl a hh rfl
  have hcL := subdivide_chain_of_omits S (a := a) (b := b) hp.2.2.left_of_append
    (fun he => hBl (subdivide_mem_path_edges he).2)
  have hcR := subdivide_chain_of_omits S (a := a) (b := b) hp.2.2.right_of_append
    (fun he => hAr (subdivide_mem_path_edges he).1)
  change IsHamPath (subdividedSupport S a b) (L.map some ++ none :: R.map some)
  refine ⟨?_, ?_, ?_⟩
  · have hh := hp.1.map (Option.some_injective _)
    rw [List.map_append] at hh
    obtain ⟨hL,hR,hdisj⟩ := List.nodup_append.mp hh
    exact List.nodup_append.mpr ⟨hL, List.nodup_cons.mpr ⟨by simp,hR⟩, fun x hx y hy =>
      (List.mem_cons.mp hy).elim (fun he hxy => by simp [he,hxy] at hx) (hdisj x hx y)⟩
  · intro v
    cases v with
    | none => simp
    | some v =>
      have h := hp.2.1 v
      rw [List.mem_append] at h
      rw [List.mem_append]
      exact h.elim (fun he => Or.inl (List.mem_map.mpr ⟨v,he,rfl⟩))
        (fun he => Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,he,rfl⟩)))
  · apply hcL.append
    · simpa only [R, List.map_cons, List.isChain_cons_cons] using
        (And.intro (show (subdividedSupport S a b).Adj none (some b) from Or.inr rfl) hcR)
    · intro x hx y hy
      have hx' : x = some a := by
        exact (show some a = x from by simpa [L, List.getLast?_append] using hx).symm
      have hy' : y = none := (show none = y from by simpa using hy).symm
      subst x
      subst y
      exact Or.inl rfl

/-- A positive Hamiltonian path lifts as an oriented list; projection simply
deletes the new vertex and unwraps some. -/
theorem exists_subdivided_path [Fintype V] {S : SimpleGraph V} {a b d : V}
    (hdeg : ∀ x, S.Adj a x → x = b ∨ x = d) {p : List V} (hp : IsHamPath S p) :
    ∃ q, IsHamPath (subdividedSupport S a b) q ∧ q.filterMap id = p := by
  have unmap (l : List V) : (l.map some).filterMap id = l := by
    rw [List.filterMap_map]
    exact List.filterMap_some
  by_cases hm : s(a,b) ∈ pathEdgeFinset p
  · obtain ⟨i, hi, he⟩ := (mem_pathEdgeFinset_iff _ _).mp hm
    have hcut : p = (p.take i ++ [p[i]'(by omega)]) ++ p[i+1] :: p.drop (i+2) := by
      calc
        p = p.take i ++ p.drop i := (List.take_append_drop i p).symm
        _ = _ := by
          simp only [List.drop_eq_getElem_cons (by omega : i < p.length),
            List.drop_eq_getElem_cons hi, List.append_assoc, List.singleton_append]
    rcases Sym2.eq_iff.mp he with h | h
    · have hEq : p = (p.take i ++ [a]) ++ b :: p.drop (i+2) := by
        simpa only [← h.1, ← h.2] using hcut
      have hh := subdivide_insert_between (hEq ▸ hp)
      refine ⟨_, hh, ?_⟩
      rw [List.filterMap_append, List.filterMap_cons, unmap]
      change (p.take i ++ [a]) ++ ((b :: p.drop (i+2)).map some).filterMap id = p
      rw [unmap]
      exact hEq.symm
    · have hEq : p = (p.take i ++ [b]) ++ a :: p.drop (i+2) := by
        simpa only [← h.1, ← h.2] using hcut
      have hG : subdividedSupport S b a = subdividedSupport S a b := by
        ext u v
        cases u <;> cases v <;> simp [subdividedSupport, or_comm, Sym2.eq_swap]
      have hh := subdivide_insert_between (hEq ▸ hp)
      rw [hG] at hh
      refine ⟨_, hh, ?_⟩
      rw [List.filterMap_append, List.filterMap_cons, unmap]
      change (p.take i ++ [b]) ++ ((a :: p.drop (i+2)).map some).filterMap id = p
      rw [unmap]
      exact hEq.symm
  · obtain h | h := omitted_subdivision_edge_at_endpoint hdeg hp hm
    · cases p with
      | nil => contradiction
      | cons v tail =>
        have hv : v = a := by simpa using h
        subst v
        exact ⟨_, subdivide_attach S tail hp hm,
          by simp [List.filterMap_map]⟩
    · have hr : p.reverse.head? = some a := by simpa using h
      have hpm := hp.reverse
      have hm' : s(a,b) ∉ pathEdgeFinset p.reverse := by
        rwa [pathEdgeFinset_reverse]
      cases he : p.reverse with
      | nil => simp [he] at hr
      | cons v tail =>
        have hv : v = a := by simpa [he] using hr
        subst v
        have hQ := (subdivide_attach S tail (he ▸ hpm) (he ▸ hm')).reverse
        refine ⟨_, hQ, ?_⟩
        simp [List.filterMap_reverse, List.filterMap_map, ← he]

private theorem path_closes_at {W : Type*} [Fintype W] {T : SimpleGraph W} {p : List W}
    {x y : W} (hp : IsHamPath T p) (hn : 3 ≤ p.length)
    (hx : p.head? = some x) (hy : p.getLast? = some y) (he : T.Adj y x) :
    IsHamCycle T p := by
  have h0 : 0 < p.length := by omega
  have hL : p[p.length-1]'(by omega) = y := by
    simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : p.length-1 < p.length)] using hy
  have hF : p[0]'h0 = x := by
    simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using hx
  exact ⟨hp,hn,h0,by simpa only [hL,hF] using he⟩

/-- When the common edge was the closing edge, attaching at a leaves b and
the fresh vertex as endpoints. They close by the other half of that edge. -/
theorem lift_isOpening_subdivide_closing [Fintype V] {S : SimpleGraph V} {H p : List V}
    {a b : V} (hH : IsHamCycle S H) (hp : IsOpening S p H)
    (ha : p.head? = some a) (hb : p.getLast? = some b) :
    ∃ q, IsHamCycle (subdividedSupport S a b) q ∧
      IsOpening (subdividedSupport S a b) q q ∧ q.filterMap id = p := by
  have hn : 3 ≤ p.length := by
    rw [hp.1.length_eq, ← hH.1.length_eq]
    exact hH.2.1
  have h0 : 0 < p.length := by omega
  have hF : p[0]'h0 = a := by
    simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using ha
  have hL : p[p.length-1]'(by omega) = b := by
    simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : p.length-1 < p.length)] using hb
  have hm : s(a,b) ∉ pathEdgeFinset p := by
    intro hm
    obtain ⟨i, hi, he⟩ := (mem_pathEdgeFinset_iff _ _).mp hm
    rw [← hF,← hL] at he
    rcases Sym2.eq_iff.mp he with h | h
    · have h₁ := (List.Nodup.getElem_inj_iff hp.1.1).mp h.1
      have h₂ := (List.Nodup.getElem_inj_iff hp.1.1).mp h.2
      omega
    · have h₁ := (List.Nodup.getElem_inj_iff hp.1.1).mp h.1
      omega
  cases p with
  | nil => contradiction
  | cons v tail =>
    have hv : v = a := by simpa using ha
    subst v
    let q : List (Option V) := none :: (a :: tail).map some
    have hq : IsHamPath (subdividedSupport S a b) q := subdivide_attach S tail hp.1 hm
    have hqL : q.getLast? = some (some b) := by
      rw [show q = [none] ++ (a :: tail).map some by rfl,
        List.getLast?_append, List.getLast?_map, hb]
      rfl
    have hnq : 3 ≤ q.length := by
      change 3 ≤ (none :: (a :: tail).map some).length
      rw [List.length_cons,List.length_map]
      omega
    have hK := path_closes_at hq hnq (x := none)
      (by rfl) hqL (by exact Or.inr rfl)
    exact ⟨q,hK,hK.isOpening_self,by simp [q,List.filterMap_map]⟩

/-- When the common edge is internal, its subdivision preserves both old
endpoints. A distinct closing edge remains an edge of the subdivided graph. -/
theorem lift_isOpening_subdivide_internal [Fintype V] {S : SimpleGraph V}
    {a b u v : V} {left right : List V}
    (hp : IsHamPath S ((left ++ [a]) ++ b :: right))
    (hu : ((left ++ [a]) ++ b :: right).head? = some u)
    (hv : ((left ++ [a]) ++ b :: right).getLast? = some v)
    (he : S.Adj v u) (hf : s(v,u) ≠ s(a,b)) :
    let q := (left ++ [a]).map some ++ none :: (b :: right).map some
    IsHamCycle (subdividedSupport S a b) q ∧ IsOpening (subdividedSupport S a b) q q := by
  let q : List (Option V) := (left ++ [a]).map some ++ none :: (b :: right).map some
  have hq := subdivide_insert_between hp
  have hqu : q.head? = some (some u) := by
    cases left <;> simpa [q] using congrArg (Option.map some) hu
  have hqv : q.getLast? = some (some v) := by
    have hR : (b :: right).getLast? = some v := by
      cases hh : (b :: right).getLast? with
      | none => simp at hh
      | some z => simpa [List.getLast?_append, hh] using hv
    rw [show q = ((left ++ [a]).map some ++ [none]) ++ (b :: right).map some by
      simp only [q, List.append_assoc, List.singleton_append],
      List.getLast?_append, List.getLast?_map, hR]
    rfl
  have hK := path_closes_at hq (by simp; omega) hqu hqv (by exact ⟨he,hf⟩)
  exact ⟨hK,hK.isOpening_self⟩

/-- If the old rotation leaves the opposite endpoint in place and inserts
an edge other than ab, an attachment at that endpoint commutes with it.
In the omitted-edge case the path hypotheses identify that endpoint as a. -/
theorem subdivide_step_with_tail_attachment {S : SimpleGraph V} {a b : V} {p : List V}
    {j : Nat} (hj : j < p.length) (h2 : 2 ≤ j)
    (he : S.Adj (p[0]'(by omega)) p[j])
    (hf : s(p[0]'(by omega), p[j]) ≠ s(a,b)) :
    LeftBackbiteStep (subdividedSupport S a b) (p.map some ++ [none])
      ((backbiteAt p j).map some ++ [none]) := by
  have h0 : 0 < p.length := by omega
  have hJ : j < (p.map some ++ [none]).length := by
    simp only [List.length_append, List.length_map, List.length_singleton]
    omega
  refine ⟨j, by simp, hJ, h2, ?_, ?_⟩
  · rw [List.getElem_append_left (by simpa using h0), List.getElem_append_left (by simpa using hj),
      List.getElem_map, List.getElem_map]
    exact ⟨he,hf⟩
  · rw [backbiteAt_map]
    have hl : j ≤ (p.map some).length := by simp [Nat.le_of_lt hj]
    simp only [backbiteAt, List.take_append_of_le_length hl, List.drop_append_of_le_length hl,
      List.append_assoc]

/-- Inserting the subdivided edge from a marked endpoint lifts by activating
the new vertex. The canonical lift of the output puts the new vertex at the
junction between the reversed prefix and the suffix. -/
theorem subdivide_step_inserting_from_left {S : SimpleGraph V} {a b : V} {p : List V}
    {j : Nat} (hj : j < p.length) (h2 : 2 ≤ j) (hb : p[j] = b) :
    LeftBackbiteStep (subdividedSupport S a b) (none :: p.map some)
      ((p.take j).reverse.map some ++ none :: (p.drop j).map some) := by
  have hJ : j+1 < (none :: p.map some).length := by simpa using hj
  refine ⟨j+1, by simp, hJ, by omega, ?_, ?_⟩
  · rw [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
    rw [hb]
    exact Or.inr rfl
  · simp only [backbiteAt, List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
      List.map_take, List.map_reverse, List.map_drop, List.append_assoc, List.singleton_append]

/-- The two edges at the fresh vertex and the old cycle with its split edge erased. -/
def subdividedCycleEdges (c : List V) (a b : V) : Finset (Sym2 (Option V)) :=
  insert s(none, some a) (insert s(none, some b)
    (((cycleEdgeFinset c).erase s(a,b)).image (Sym2.map some)))

private theorem path_edges_map_some (p : List V) :
    pathEdgeFinset (p.map some) = (pathEdgeFinset p).image (Sym2.map some) := by
  induction p with
  | nil => simp [pathEdgeFinset]
  | cons a p ih =>
    cases p with
    | nil => simp [pathEdgeFinset]
    | cons b tail =>
      ext e
      simp only [List.map_cons, pathEdgeFinset, Finset.image_insert, Sym2.map_mk, Finset.mem_insert]
      rw [List.map_cons] at ih
      rw [ih]

private theorem project_rotation_cycle_edges (p : List (Option V)) (i : Nat) :
    cycleEdgeFinset ((p.rotate i).filterMap id) = cycleEdgeFinset (p.filterMap id) := by
  let j := i % p.length
  rw [List.rotate_eq_drop_append_take_mod, List.filterMap_append]
  change cycleEdgeFinset ((p.drop j).filterMap id ++ (p.take j).filterMap id) = _
  have h := congrArg (List.filterMap id) (List.take_append_drop j p)
  rw [List.filterMap_append] at h
  rw [← h, ← List.rotate_append_length_eq, cycleEdgeFinset_rotate]

private theorem cycle_edge_missing_from_open_path {p : List V} (hnd : p.Nodup)
    (hn : 3 ≤ p.length) :
    s(p[p.length-1]'(by omega),p[0]'(by omega)) ∉ pathEdgeFinset p := by
  intro hm
  obtain ⟨i, hi, he⟩ := (mem_pathEdgeFinset_iff _ _).mp hm
  rcases Sym2.eq_iff.mp he with h | h
  · have hi₁ := (List.Nodup.getElem_inj_iff hnd).mp h.1
    omega
  · have hi₁ := (List.Nodup.getElem_inj_iff hnd).mp h.1
    have hi₂ := (List.Nodup.getElem_inj_iff hnd).mp h.2
    omega

private theorem filterMap_id_map_some (p : List V) : (p.map some).filterMap id = p := by
  rw [List.filterMap_map]
  exact List.filterMap_some

private theorem some_list_of_no_none {p : List (Option V)} (h : none ∉ p) :
    p = (p.filterMap id).map some := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have ht : none ∉ p := fun hm => h (List.mem_cons_of_mem x hm)
    cases x with
    | none => exact (h List.mem_cons_self).elim
    | some a => simpa using congrArg (List.cons (some a)) (ih ht)

/-- A cycle in the subdivided support is determined, as an edge set,
by the projected cycle. This applies to every orientation and opening. -/
theorem subdivided_cycle_edges_of_projection [Fintype V] {S : SimpleGraph V} {a b : V}
    {q : List (Option V)} (hn : 3 ≤ Fintype.card V) (h : IsHamCycle (subdividedSupport S a b) q) :
    cycleEdgeFinset q = subdividedCycleEdges (q.filterMap id) a b := by
  obtain ⟨i,hi,hiNone⟩ := List.mem_iff_getElem.mp (h.1.2.1 none)
  let r := q.rotate i
  have hr := h.rotate i
  have h0 : 0 < r.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hr.2.1
  have hn : r[0]'h0 = none := by
    simp [r, List.getElem_rotate, Nat.mod_eq_of_lt hi, hiNone]
  have hcycle : cycleEdgeFinset r = cycleEdgeFinset q := cycleEdgeFinset_rotate q i
  have hproject : cycleEdgeFinset (r.filterMap id) = cycleEdgeFinset (q.filterMap id) :=
    project_rotation_cycle_edges q i
  rw [← hcycle]
  unfold subdividedCycleEdges
  rw [← hproject]
  cases eq : r with
  | nil => simp [eq] at h0
  | cons z tail =>
    have hz : z = none := by simpa [eq] using hn
    subst z
    have hp : IsHamCycle (subdividedSupport S a b) (none :: tail) := eq ▸ hr
    have hNo : none ∉ tail := (List.nodup_cons.mp hp.1.1).1
    let p := tail.filterMap id
    have hpmap : tail = p.map some := some_list_of_no_none hNo
    rw [hpmap] at hp
    rw [hpmap, List.filterMap_cons, filterMap_id_map_some]
    change cycleEdgeFinset (none :: p.map some) =
      insert s(none, some a) (insert s(none, some b)
        (((cycleEdgeFinset p).erase s(a,b)).image (Sym2.map some)))
    have hplen : 2 ≤ p.length := by
      have hl := hp.2.1
      simp only [List.length_cons, List.length_map] at hl
      omega
    have hn3 : 3 ≤ p.length := by
      have hl := hp.1.length_eq
      simp only [List.length_cons, List.length_map, Fintype.card_option] at hl
      omega
    have hpn : p.Nodup := by
      have hn' := (List.nodup_cons.mp hp.1.1).2
      exact List.Nodup.of_map some hn'
    let u := p[0]'(by omega)
    let v := p[p.length-1]'(by omega)
    have huv : u ≠ v := fun hh =>
      (by omega : 0 ≠ p.length-1) ((List.Nodup.getElem_inj_iff hpn).mp hh)
    have hLast : (none :: p.map some).getLast? = some (some v) := by
      have he : p.getLast? = some v := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      rw [show none :: p.map some = [none] ++ p.map some by rfl,
        List.getLast?_append, List.getLast?_map, he]
      rfl
    have hpLen : 0 < (none :: p.map some).length := by simp
    have hnLast : (none :: p.map some)[(none :: p.map some).length - 1]'(by omega) = some v := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hLast
      exact Option.some.inj hLast
    have hu : u = a ∨ u = b := by
      have hc := (List.isChain_iff_getElem.mp hp.1.2.2) 0 (by simp; omega)
      rw [List.getElem_cons_zero,List.getElem_cons_succ,List.getElem_map] at hc
      exact hc
    have hv : v = a ∨ v = b := by
      obtain ⟨_, hc⟩ := hp.2.2
      rw [hnLast,List.getElem_cons_zero] at hc
      exact hc
    have huvEdge : s(v,u) = s(a,b) := by
      rcases hu with he | he <;> rcases hv with hf | hf <;>
        simp_all
    have hEdges : (cycleEdgeFinset p).erase s(a,b) = pathEdgeFinset p := by
      rw [cycleEdgeFinset_eq_insert_pathEdgeFinset hplen, ← huvEdge]
      exact Finset.erase_insert (cycle_edge_missing_from_open_path hpn hn3)
    rw [hEdges, ← path_edges_map_some]
    have he : pathEdgeFinset (none :: p.map some) =
        insert s(none,some u) (pathEdgeFinset (p.map some)) := by
      cases hx : p with
      | nil => simp [hx] at hplen
      | cons x xs =>
        have hu' : u = x := by simp [u,hx]
        ext e
        simp only [hu', List.map_cons, pathEdgeFinset, Finset.mem_insert]
    rw [cycleEdgeFinset_eq_insert_pathEdgeFinset (by simp; omega), he]
    rw [hnLast,List.getElem_cons_zero, Sym2.eq_swap (a := some v)]
    rcases hu with he | he <;> rcases hv with hf | hf <;>
      simp_all
    all_goals
      ext e
      simp only [Finset.mem_insert]
    all_goals exact or_left_comm

private theorem subdividedSupport_comm (S : SimpleGraph V) (a b : V) :
    subdividedSupport S b a = subdividedSupport S a b := by
  ext u v
  cases u <;> cases v <;> simp [subdividedSupport, or_comm, Sym2.eq_swap]

private theorem split_at_path_edge {p : List V} {a b : V} (he : s(a,b) ∈ pathEdgeFinset p) :
    ∃ l r : List V, p = (l ++ [a]) ++ b :: r ∨ p = (l ++ [b]) ++ a :: r := by
  obtain ⟨i, hi, he⟩ := (mem_pathEdgeFinset_iff _ _).mp he
  have hc : p = (p.take i ++ [p[i]'(by omega)]) ++ p[i+1] :: p.drop (i+2) := by
    calc
      p = p.take i ++ p.drop i := (List.take_append_drop i p).symm
      _ = _ := by
        simp only [List.drop_eq_getElem_cons (by omega : i < p.length),
          List.drop_eq_getElem_cons hi, List.append_assoc, List.singleton_append]
  refine ⟨p.take i, p.drop (i+2), ?_⟩
  rcases Sym2.eq_iff.mp he with h | h
  · exact Or.inl (by simpa only [← h.1, ← h.2] using hc)
  · exact Or.inr (by simpa only [← h.1, ← h.2] using hc)

private theorem unmap_subdivided_path (left right : List V) :
    (left.map some ++ none :: right.map some).filterMap id = left ++ right := by
  rw [List.filterMap_append,List.filterMap_cons,filterMap_id_map_some]
  change left ++ (right.map some).filterMap id = _
  rw [filterMap_id_map_some]

/-- The cyclic reading of a subdivided cycle can extend any prescribed
reading of the original cycle. -/
theorem exists_subdivided_cycle [Fintype V] {S : SimpleGraph V} {c : List V} {a b : V}
    (hc : IsHamCycle S c) (he : s(a,b) ∈ cycleEdgeFinset c) :
    ∃ q, IsHamCycle (subdividedSupport S a b) q ∧ q.filterMap id = c := by
  have hn := hc.2.1
  let u := c[0]'(by omega)
  let v := c[c.length-1]'(by omega)
  have hhead : c.head? = some u := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have hlast : c.getLast? = some v := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hcl : S.Adj v u := by
    obtain ⟨_,h⟩ := hc.2.2
    exact h
  have hclose : s(v,u) ∉ pathEdgeFinset c := cycle_edge_missing_from_open_path hc.1.1 hn
  by_cases hp : s(a,b) ∈ pathEdgeFinset c
  · obtain ⟨l,r,hex | hex⟩ := split_at_path_edge hp
    · have hneq : s(v,u) ≠ s(a,b) := fun hh => hclose (hh.symm ▸ hp)
      have hq := (lift_isOpening_subdivide_internal (hex ▸ hc.1)
        (hex ▸ hhead) (hex ▸ hlast) hcl hneq).1
      exact ⟨_,hq,(unmap_subdivided_path _ _).trans hex.symm⟩
    · have hneq : s(v,u) ≠ s(b,a) := fun hh => hclose ((hh.trans Sym2.eq_swap).symm ▸ hp)
      have hq := (lift_isOpening_subdivide_internal (hex ▸ hc.1)
        (hex ▸ hhead) (hex ▸ hlast) hcl hneq).1
      rw [subdividedSupport_comm S a b] at hq
      exact ⟨_,hq,(unmap_subdivided_path _ _).trans hex.symm⟩
  · rw [cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega)] at he
    have hh : s(a,b) = s(v,u) := (Finset.mem_insert.mp he).resolve_right hp
    rcases Sym2.eq_iff.mp hh with h | h
    · obtain ⟨q,hq,_,hqproj⟩ := lift_isOpening_subdivide_closing hc hc.isOpening_self
        (by rwa [← h.2] at hhead) (by rwa [← h.1] at hlast)
      exact ⟨q,subdividedSupport_comm S a b ▸ hq,hqproj⟩
    · obtain ⟨q,hq,_,hqproj⟩ := lift_isOpening_subdivide_closing hc hc.isOpening_self
        (by rwa [← h.1] at hhead) (by rwa [← h.2] at hlast)
      exact ⟨q,hq,hqproj⟩

/-- Fix one reference reading. The fresh vertex is none in the Option support.
The edge set is independent of the choice of reading. -/
def subdivideCycle [Fintype V] {S : SimpleGraph V} {c : List V} {a b : V}
    (hc : IsHamCycle S c) (he : s(a,b) ∈ cycleEdgeFinset c) : List (Option V) :=
  (exists_subdivided_cycle hc he).choose

theorem subdivideCycle_spec [Fintype V] {S : SimpleGraph V} {c : List V} {a b : V}
    (hc : IsHamCycle S c) (he : s(a,b) ∈ cycleEdgeFinset c) :
    IsHamCycle (subdividedSupport S a b) (subdivideCycle hc he) ∧
    cycleEdgeFinset (subdivideCycle hc he) = subdividedCycleEdges c a b := by
  obtain ⟨hK,hproj⟩ := (exists_subdivided_cycle hc he).choose_spec
  change (subdivideCycle hc he).filterMap id = c at hproj
  have hn : 3 ≤ Fintype.card V := hc.1.length_eq ▸ hc.2.1
  refine ⟨hK, ?_⟩
  have heq := subdivided_cycle_edges_of_projection hn hK
  change cycleEdgeFinset (subdivideCycle hc he) =
    subdividedCycleEdges ((subdivideCycle hc he).filterMap id) a b at heq
  rw [heq, hproj]

/-- The lift of any opening is an opening of the same reference cycle.
Its projection is the prescribed old opening, including its orientation. -/
theorem lift_isOpening_subdivide [Fintype V] {S : SimpleGraph V} {c p : List V} {a b : V}
    (hc : IsHamCycle S c) (he : s(a,b) ∈ cycleEdgeFinset c) (hp : IsOpening S p c) :
    ∃ q, IsOpening (subdividedSupport S a b) q (subdivideCycle hc he) ∧ q.filterMap id = p := by
  have hn : 3 ≤ Fintype.card V := hc.1.length_eq ▸ hc.2.1
  have hp3 : 3 ≤ p.length := hp.1.length_eq.symm ▸ hn
  obtain ⟨h0, hE⟩ := hp.2
  have heq : cycleEdgeFinset p = cycleEdgeFinset c :=
    (cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega)).trans hE
  have hpcycle : IsHamCycle S p := by
    refine ⟨hp.1, hp3, h0, ?_⟩
    apply hc.hamCycleGraph_le
    rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,
      hamCycleGraph_edgeFinset hc.1.1 hc.2.1, ← hE]
    exact Finset.mem_insert_self _ _
  obtain ⟨q,hq,hqproj⟩ := exists_subdivided_cycle hpcycle (heq.symm ▸ he)
  have hEq : cycleEdgeFinset q = cycleEdgeFinset (subdivideCycle hc he) := by
    rw [subdivided_cycle_edges_of_projection hn hq, hqproj, (subdivideCycle_spec hc he).2]
    simp only [subdividedCycleEdges,heq]
  exact ⟨q, ⟨hq.1, by simpa only [hEq] using hq.isOpening_self.2⟩,hqproj⟩

private theorem backbiteAt_append_pivot {α : Type*} (left right : List α) (x : α) :
    backbiteAt (left ++ x :: right) left.length = left.reverse ++ x :: right := by
  simp only [backbiteAt, List.take_append_of_le_length (le_refl _), List.take_length,
    List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]

/-- When the active endpoint and the pivot are old vertices, projecting
the physical rotation gives the same reversal of the projected prefix. -/
theorem lift_subdivided_rotate_at_some {S : SimpleGraph V} {a b : V} {p : List V}
    {q : List (Option V)} {j : Nat} (hj : j < p.length) (h2 : 2 ≤ j)
    (hq : q.filterMap id = p) (hn : p.Nodup)
    (hhead : q.head? = some (some (p[0]'(by omega))))
    (he : S.Adj (p[0]'(by omega)) p[j])
    (hnew : s(p[0]'(by omega),p[j]) ≠ s(a,b)) :
    ∃ r, LeftBackbiteStep (subdividedSupport S a b) q r ∧
      r.filterMap id = backbiteAt p j := by
  have hm : some p[j] ∈ q := by
    have hh : p[j] ∈ q.filterMap id := hq.symm ▸ List.getElem_mem hj
    obtain ⟨x,hx,he⟩ := List.mem_filterMap.mp hh
    exact he ▸ hx
  obtain ⟨left,right,hqsplit⟩ := List.append_of_mem hm
  have hpsplit : p = left.filterMap id ++ p[j] :: right.filterMap id := by
    calc
      p = q.filterMap id := hq.symm
      _ = _ := by simp [hqsplit]
  have hi : (left.filterMap id).length < p.length := by
    have hl := congrArg List.length hpsplit
    simp only [List.length_append,List.length_cons] at hl
    omega
  have hpivot : p[(left.filterMap id).length]'hi = p[j] := by
    have hh : p[(left.filterMap id).length]? = some p[j] := by
      conv_lhs => rw [hpsplit]
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    rwa [List.getElem?_eq_getElem hi, Option.some.injEq] at hh
  have hjEq : (left.filterMap id).length = j := (List.Nodup.getElem_inj_iff hn).mp hpivot
  have h2' : 2 ≤ left.length := by
    have hl := List.length_filterMap_le (f := id) (l := left)
    omega
  have hqsize : left.length < q.length := by simp [hqsplit]
  refine ⟨backbiteAt q left.length, ⟨left.length, by omega, hqsize, h2', ?_, rfl⟩, ?_⟩
  · have h0 : 0 < q.length := by omega
    have hzero : q[0]'h0 = some (p[0]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, Option.some.injEq] at hhead
      exact hhead
    have hpiv : q[left.length]'hqsize = some p[j] := by
      have hh : q[left.length]? = some (some p[j]) := by
        conv_lhs => rw [hqsplit]
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      rwa [List.getElem?_eq_getElem hqsize, Option.some.injEq] at hh
    rw [hzero,hpiv]
    exact ⟨he,hnew⟩
  · calc
      _ = (left.reverse ++ some p[j] :: right).filterMap id :=
        congrArg (List.filterMap id) (by rw [hqsplit, backbiteAt_append_pivot])
      _ = (left.filterMap id).reverse ++ p[j] :: right.filterMap id := by simp
      _ = _ := by
        conv_rhs => rw [← hjEq]
        exact (congrArg (fun l => backbiteAt l (left.filterMap id).length) hpsplit |>.trans
          (backbiteAt_append_pivot _ _ _)).symm

private theorem rotation_chord_not_on_path {p : List V} (hn : p.Nodup)
    {j : Nat} (hj : j < p.length) (h2 : 2 ≤ j) :
    s(p[0]'(by omega),p[j]) ∉ pathEdgeFinset p := by
  intro he
  obtain ⟨i,hi,he⟩ := (mem_pathEdgeFinset_iff _ _).mp he
  rcases Sym2.eq_iff.mp he with he | he
  · have h₁ := (List.Nodup.getElem_inj_iff hn).mp he.1
    have h₂ := (List.Nodup.getElem_inj_iff hn).mp he.2
    omega
  · have h₁ := (List.Nodup.getElem_inj_iff hn).mp he.1
    omega

private theorem old_path_head_at_zero {p : List V} (hp : 0 < p.length) :
    p.head? = some (p[0]'hp) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp]

/-- Each left rotation has physical representatives joined by a rotation.
The representative at the start can depend on the active endpoint. -/
theorem exists_lift_leftBackbiteStep_subdivide [Fintype V] {S : SimpleGraph V} {a b d : V}
    (hdeg : ∀ x, S.Adj a x → x = b ∨ x = d)
    {p r : List V} (hp : IsHamPath S p) (hs : LeftBackbiteStep S p r) :
    ∃ q t : List (Option V), IsHamPath (subdividedSupport S a b) q ∧
      IsHamPath (subdividedSupport S a b) t ∧ q.filterMap id = p ∧
      t.filterMap id = r ∧ LeftBackbiteStep (subdividedSupport S a b) q t := by
  obtain ⟨j,h0,hj,h2,he,hr⟩ := hs
  subst r
  have hhead := old_path_head_at_zero h0
  by_cases hnew : s(p[0]'h0,p[j]) = s(a,b)
  · have hm : s(a,b) ∉ pathEdgeFinset p := hnew ▸ rotation_chord_not_on_path hp.1 hj h2
    have lift {u v : V} (hactive : p[0]'h0 = u) (hpivot : p[j] = v)
        (homit : s(u,v) ∉ pathEdgeFinset p) :
        ∃ q t : List (Option V), IsHamPath (subdividedSupport S u v) q ∧
          IsHamPath (subdividedSupport S u v) t ∧ q.filterMap id = p ∧
          t.filterMap id = backbiteAt p j ∧ LeftBackbiteStep (subdividedSupport S u v) q t := by
      have hq : IsHamPath (subdividedSupport S u v) (none :: p.map some) := by
        cases hP : p with
        | nil => simp [hP] at h0
        | cons x xs =>
          have hx : x = u := by simpa [hP] using hhead.trans (congrArg some hactive)
          subst x
          exact subdivide_attach S xs (hP ▸ hp) (hP ▸ homit)
      have ht := subdivide_step_inserting_from_left (S := S) (a := u) hj h2 hpivot
      refine ⟨_,_,hq,ht.preserves_isHamPath hq, ?_, ?_, ht⟩
      · exact unmap_subdivided_path [] p
      · exact unmap_subdivided_path _ _
    rcases Sym2.eq_iff.mp hnew with h | h
    · exact lift h.1 h.2 hm
    · rw [← subdividedSupport_comm S a b]
      exact lift h.1 h.2 (by rwa [Sym2.eq_swap])
  · have lift {q : List (Option V)} (hq : IsHamPath (subdividedSupport S a b) q)
        (hproj : q.filterMap id = p) (hqh : q.head? = some (some (p[0]'h0))) :
        ∃ q t : List (Option V), IsHamPath (subdividedSupport S a b) q ∧
          IsHamPath (subdividedSupport S a b) t ∧ q.filterMap id = p ∧
          t.filterMap id = backbiteAt p j ∧ LeftBackbiteStep (subdividedSupport S a b) q t := by
      obtain ⟨t,ht,htp⟩ := lift_subdivided_rotate_at_some hj h2 hproj hp.1 hqh he hnew
      exact ⟨q,t,hq,ht.preserves_isHamPath hq,hproj,htp,ht⟩
    by_cases hab : s(a,b) ∈ pathEdgeFinset p
    · obtain ⟨left,right,hsplit | hsplit⟩ := split_at_path_edge hab
      · have hq := subdivide_insert_between (hsplit ▸ hp)
        refine lift hq ((unmap_subdivided_path _ _).trans hsplit.symm) ?_
        have hh := (congrArg List.head? hsplit).symm.trans hhead
        cases left <;> simp_all
      · have hq := subdivide_insert_between (hsplit ▸ hp)
        rw [subdividedSupport_comm S a b] at hq
        refine lift hq ((unmap_subdivided_path _ _).trans hsplit.symm) ?_
        have hh := (congrArg List.head? hsplit).symm.trans hhead
        cases left <;> simp_all
    · have hne : p[0]'h0 ≠ a := by
        intro ha
        have hjb : p[j] ≠ b := fun hb => hnew (by rw [ha,hb])
        have h1 : 1 < p.length := by omega
        have h1b : p[1]'h1 ≠ b := fun hb =>
          hab ((mem_pathEdgeFinset_iff _ _).mpr ⟨0,h1,by rw [ha,hb]⟩)
        have he₁ : S.Adj a (p[1]'h1) := by
          simpa only [ha] using (List.isChain_iff_getElem.mp hp.2.2) 0 h1
        have h1d := (hdeg _ he₁).resolve_left h1b
        have hjd := (hdeg _ (ha ▸ he)).resolve_left hjb
        have heq := (List.Nodup.getElem_inj_iff hp.1).mp (h1d.trans hjd.symm)
        omega
      have hl := (omitted_subdivision_edge_at_endpoint hdeg hp hab).resolve_left
        (fun hh => hne (Option.some.inj (hhead.symm.trans hh)))
      have hrev : p.reverse.head? = some a := by simpa only [List.head?_reverse] using hl
      obtain ⟨tail,hrevEq⟩ : ∃ tail, p.reverse = a :: tail := by
        cases hP : p.reverse with
        | nil => simp [hP] at hrev
        | cons x xs =>
          simp only [hP,List.head?_cons,Option.some.injEq] at hrev
          exact ⟨xs,congrArg (· :: xs) hrev⟩
      have hpr : IsHamPath S (a :: tail) := hrevEq ▸ hp.reverse
      have hmr : s(a,b) ∉ pathEdgeFinset (a :: tail) := by
        rw [← hrevEq,pathEdgeFinset_reverse]
        exact hab
      have hq := (subdivide_attach S tail hpr hmr).reverse
      rw [← hrevEq,List.reverse_cons,← List.map_reverse,List.reverse_reverse] at hq
      refine lift hq (by simp) ?_
      rw [List.head?_append,List.head?_map,hhead]
      rfl

private theorem subdivided_chain_omits {S : SimpleGraph V} {a b : V} {p : List V}
    (hp : (p.map some).IsChain (subdividedSupport S a b).Adj) :
    s(a,b) ∉ pathEdgeFinset p := by
  intro he
  obtain ⟨i,hi,he⟩ := (mem_pathEdgeFinset_iff _ _).mp he
  have h := (List.isChain_iff_getElem.mp hp) i (by simpa)
  rw [List.getElem_map,List.getElem_map] at h
  exact h.2 he.symm

private theorem split_at_fresh {p : List (Option V)}
    (hn : p.Nodup) (hm : none ∈ p) :
    ∃ L R : List V, p = L.map some ++ none :: R.map some := by
  obtain ⟨l,r,hr⟩ := List.append_of_mem hm
  have hd := List.nodup_append.mp (hr ▸ hn)
  have h₁ : none ∉ l := fun h => hd.2.2 none h none List.mem_cons_self rfl
  have h₂ := (List.nodup_cons.mp hd.2.1).1
  exact ⟨l.filterMap id, r.filterMap id,
    hr.trans (congrArg₂ (fun l r => l ++ none :: r)
      (some_list_of_no_none h₁) (some_list_of_no_none h₂))⟩

private theorem old_ends_of_fresh_split [Fintype V] {S : SimpleGraph V} {a b : V} {L R : List V}
    (hq : IsHamPath (subdividedSupport S a b) (L.map some ++ none :: R.map some)) :
    (∀ x, L.getLast? = some x → x = a ∨ x = b) ∧
      (∀ y, R.head? = some y → y = a ∨ y = b) := by
  constructor
  · intro x hx
    have hlen : 0 < L.length := by
      cases L <;> simp_all
    have hidx : L.length - 1 + 1 = (L.map some).length := by
      simp only [List.length_map]
      omega
    have hbound : L.length - 1 + 1 < (L.map some ++ none :: R.map some).length := by
      rw [hidx]
      simp
    have hleft : L.length - 1 < (L.map some).length := by simpa using (by omega :
      L.length - 1 < L.length)
    have hadj := (List.isChain_iff_getElem.mp hq.2.2) (L.length-1) hbound
    simp only [hidx] at hadj
    rw [List.getElem_append_left hleft,
      List.getElem_append_right (le_refl _), List.getElem_map] at hadj
    simp only [Nat.sub_self, List.getElem_cons_zero] at hadj
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hx
    exact hx ▸ hadj
  · intro y hy
    cases R with
    | nil => simp at hy
    | cons z tail =>
      have he : z = y := by simpa using hy
      subst z
      have hlen : (L.map some).length + 1 <
          (L.map some ++ none :: (y :: tail).map some).length := by simp
      have h := (List.isChain_iff_getElem.mp hq.2.2) (L.map some).length hlen
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at h
      change (subdividedSupport S a b).Adj none (some y)
      simpa only [Nat.add_sub_cancel_left, Nat.sub_self, List.map_cons, List.getElem_cons_zero,
        List.getElem_cons_succ] using h

private inductive SubdivisionPlacement (p : List V) (a b : V) : List (Option V) → Prop
  | first (hh : p.head? = some a ∨ p.head? = some b)
      (he : s(a,b) ∉ pathEdgeFinset p) : SubdivisionPlacement p a b (none :: p.map some)
  | last (hl : p.getLast? = some a ∨ p.getLast? = some b)
      (he : s(a,b) ∉ pathEdgeFinset p) : SubdivisionPlacement p a b (p.map some ++ [none])
  | inside (L R : List V) (u v : V) (hp : p = L ++ u :: v :: R)
      (he : s(u,v) = s(a,b)) :
      SubdivisionPlacement p a b ((L ++ [u]).map some ++ none :: (v :: R).map some)

private theorem placement_of_subdivided_path [Fintype V] {S : SimpleGraph V} {a b : V}
    {p : List V} (hp : 2 ≤ p.length)
    {q : List (Option V)} (hq : IsHamPath (subdividedSupport S a b) q)
    (hproj : q.filterMap id = p) : SubdivisionPlacement p a b q := by
  obtain ⟨l,r,hs⟩ := split_at_fresh hq.1 (hq.2.1 none)
  have hh := old_ends_of_fresh_split (hs ▸ hq)
  have he : p = l ++ r := hproj.symm.trans (by rw [hs]; exact unmap_subdivided_path l r)
  subst q
  cases r with
  | nil =>
    have he' : p = l := he.trans (List.append_nil l)
    have hp' : 0 < l.length := by rw [he'] at hp; omega
    let v := l[l.length-1]'(by omega)
    have hv : l.getLast? = some v := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have ht : (l.map some).IsChain (subdividedSupport S a b).Adj := hq.2.2.left_of_append
    have hmark := (hh.1 v hv).imp (fun h => congrArg some h) (fun h => congrArg some h)
    have hlast := hmark.imp (hv.trans ·) (hv.trans ·)
    rw [he']
    exact .last hlast (subdivided_chain_omits ht)
  | cons v r =>
    have hv := hh.2 v rfl
    cases hl : l.reverse with
    | nil =>
      have hnil : l = [] := by simpa using hl
      subst l
      have ht : ((v :: r).map some).IsChain (subdividedSupport S a b).Adj :=
        hq.2.2.tail
      have hmark := hv.imp (fun h => congrArg some h) (fun h => congrArg some h)
      rw [he]
      exact .first hmark (subdivided_chain_omits ht)
    | cons u ls =>
      have hL : l = ls.reverse ++ [u] := by
        simpa [List.reverse_cons] using congrArg List.reverse hl
      have hu := hh.1 u (by simp [hL,List.getLast?_append])
      have hne : u ≠ v := by
        have hd := List.nodup_append.mp hq.1
        exact fun eq => hd.2.2 (some u) (by simp [hL]) (some v) (by simp) (congrArg some eq)
      have huv : s(u,v) = s(a,b) := by
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all
      rw [hL]
      exact .inside _ _ u v (by simpa [hL,List.append_assoc] using he) huv

private theorem split_endpoints_get {p L R : List V} {a b : V}
    (he : p = L ++ a :: b :: R) :
    p[L.length]? = some a ∧ p[L.length+1]? = some b := by
  rw [he, List.getElem?_append_right (le_refl _),
    List.getElem?_append_right (Nat.le_succ _), Nat.sub_self,
    show L.length + 1 - L.length = 1 by omega]
  exact ⟨rfl,rfl⟩

private theorem split_endpoints_mem {p L R : List V} {a b : V}
    (he : p = L ++ a :: b :: R) : s(a,b) ∈ pathEdgeFinset p := by
  have hh := split_endpoints_get he
  have hi : L.length+1 < p.length := by simp [he]
  have h₁ := Option.some.inj ((List.getElem?_eq_getElem (by omega : L.length < p.length)).symm.trans hh.1)
  have h₂ := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hh.2)
  exact (mem_pathEdgeFinset_iff _ _).mpr ⟨L.length,hi,by rw [h₁,h₂]⟩

private theorem attached_ends_reach {S : SimpleGraph V} {a b : V} {p : List V}
    (hn : p.Nodup) (hlen : 2 ≤ p.length)
    (hh : p.head? = some a ∨ p.head? = some b)
    (hl : p.getLast? = some a ∨ p.getLast? = some b) :
    BackbiteReach (subdividedSupport S a b) (none :: p.map some) (p.map some ++ [none]) := by
  cases p with
  | nil => simp at hlen
  | cons x tail =>
    cases ht : tail.reverse with
    | nil =>
      have hnil : tail = [] := by simpa using ht
      simp [hnil] at hlen
    | cons y revmid =>
      let mid := revmid.reverse
      have htail : tail = mid ++ [y] := by
        simpa [mid,List.reverse_cons] using congrArg List.reverse ht
      rw [htail] at hn hl ⊢
      have hne : x ≠ y := by
        intro he
        exact (List.nodup_cons.mp hn).1 (by simp [he])
      simp only [List.head?_cons, Option.some.injEq] at hh
      have hly : (x :: (mid ++ [y])).getLast? = some y := by
        change ((x :: mid) ++ [y]).getLast? = _
        rw [List.getLast?_append]
        rfl
      rw [hly,Option.some.injEq,Option.some.injEq] at hl
      rcases hh with hh | hh <;> rcases hl with hl | hl
      · exact (hne (hh.trans hl.symm)).elim
      · subst x y
        simpa only [List.map_cons,List.map_append,List.map_nil,List.append_assoc,List.cons_append,
          List.nil_append] using
          (Relation.ReflTransGen.single (subdivision_flip_attachment S a b mid))
      · subst x y
        rw [← subdividedSupport_comm S a b]
        simpa only [List.map_cons,List.map_append,List.map_nil,List.append_assoc,List.cons_append,
          List.nil_append] using
          (Relation.ReflTransGen.single (subdivision_flip_attachment S b a mid))
      · exact (hne (hh.trans hl.symm)).elim

private theorem placement_inside_unique {p L R M N : List V} {a b u v : V}
    (hn : p.Nodup) (hl : p = L ++ a :: b :: R) (hm : p = M ++ u :: v :: N)
    (he : s(a,b) = s(u,v)) :
    (L ++ [a]).map some ++ none :: (b :: R).map some =
      (M ++ [u]).map some ++ none :: (v :: N).map some := by
  have hinj {i j : Nat} {x : V} (hi : p[i]? = some x) (hj : p[j]? = some x) : i = j := by
    obtain ⟨hi,hei⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj,hej⟩ := List.getElem?_eq_some_iff.mp hj
    exact (List.Nodup.getElem_inj_iff hn).mp (hei.trans hej.symm)
  obtain ⟨hLa,hLb⟩ := split_endpoints_get hl
  obtain ⟨hMu,hMv⟩ := split_endpoints_get hm
  rcases Sym2.eq_iff.mp he with he | he
  · have hi : L.length = M.length := hinj hLa (he.1.symm ▸ hMu)
    obtain ⟨hL,hrest⟩ := List.append_inj (hl.symm.trans hm) hi
    cases hL
    rw [he.1] at hrest ⊢
    rw [(List.cons.inj hrest).2]
  · have h₁ : L.length = M.length+1 := hinj hLa (he.1.symm ▸ hMv)
    have h₂ : L.length+1 = M.length := hinj hLb (he.2.symm ▸ hMu)
    omega

/-- The physical representatives with the same oriented projection are
connected by zero or one rotation. A possible move switches attachments. -/
theorem subdivided_path_fiber [Fintype V] {S : SimpleGraph V} {a b : V} {p : List V}
    (hn : p.Nodup) (hlen : 2 ≤ p.length) {q t : List (Option V)}
    (hq : IsHamPath (subdividedSupport S a b) q) (ht : IsHamPath (subdividedSupport S a b) t)
    (hqproj : q.filterMap id = p) (htproj : t.filterMap id = p) :
    BackbiteReach (subdividedSupport S a b) q t := by
  have hQ := placement_of_subdivided_path hlen hq hqproj
  have hT := placement_of_subdivided_path hlen ht htproj
  cases hQ with
  | first hqhead hqe =>
    cases hT with
    | first => exact .refl
    | last htlast => exact attached_ends_reach hn hlen hqhead htlast
    | inside L R u v he hs => exact (hqe (hs ▸ split_endpoints_mem he)).elim
  | last hqlast hqe =>
    cases hT with
    | first hthead => exact (attached_ends_reach hn hlen hthead hqlast).symm ht
    | last => exact .refl
    | inside L R u v he hs => exact (hqe (hs ▸ split_endpoints_mem he)).elim
  | inside L R u v he hs =>
    cases hT with
    | first _ hte => exact (hte (hs ▸ split_endpoints_mem he)).elim
    | last _ hte => exact (hte (hs ▸ split_endpoints_mem he)).elim
    | inside M N x y hf hh =>
      rw [placement_inside_unique hn he hf (hs.trans hh.symm)]

private theorem reorient_subdivided_path [Fintype V] {S : SimpleGraph V} {a b : V}
    {p p' : List V} {q : List (Option V)} (hp : SameHamPath p p')
    (hq : IsHamPath (subdividedSupport S a b) q) (he : q.filterMap id = p') :
    ∃ q', IsHamPath (subdividedSupport S a b) q' ∧ q'.filterMap id = p ∧ SameHamPath q q' := by
  rcases hp with h | h
  · exact ⟨q,hq,he.trans h,.refl _⟩
  · exact ⟨q.reverse,hq.reverse,by rw [List.filterMap_reverse,he,h,List.reverse_reverse],Or.inr rfl⟩

/-- An arbitrary backbite lifts between any two representatives of its
oriented endpoints. Fiber moves account for lateral changes of attachment. -/
theorem lift_backbiteStep_subdivide [Fintype V] {S : SimpleGraph V} {a b d : V}
    (hdeg : ∀ x, S.Adj a x → x = b ∨ x = d) (hab : S.Adj a b)
    {p r : List V} (hp : IsHamPath S p) (hs : BackbiteStep S p r)
    {q t : List (Option V)}
    (hq : IsHamPath (subdividedSupport S a b) q) (ht : IsHamPath (subdividedSupport S a b) t)
    (hqproj : q.filterMap id = p) (htproj : t.filterMap id = r) :
    BackbiteReach (subdividedSupport S a b) q t := by
  have hpr := hs.preserves_isHamPath hp
  have hlen : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff.mpr ⟨a,b,hab.ne⟩
  obtain ⟨p',r',hpp,hrr,hs⟩ := hs
  obtain ⟨q',t',hq',ht',hqe,hte,hst⟩ :=
    exists_lift_leftBackbiteStep_subdivide hdeg (hp.of_sameHamPath hpp) hs
  obtain ⟨Q,hQ,hQp,hQq⟩ := reorient_subdivided_path hpp hq' hqe
  obtain ⟨T,hT,hTp,hTt⟩ := reorient_subdivided_path hrr ht' hte
  have hm := (BackbiteStep.of_left hst).compat_sameHamPath hQq hTt
  have hstart := subdivided_path_fiber hp.1 (hp.length_eq.symm ▸ hlen) hq hQ hqproj hQp
  have hend := subdivided_path_fiber hpr.1 (hpr.length_eq.symm ▸ hlen) hT ht hTp htproj
  exact (hstart.tail hm).trans hend

/-- A route lifts through one subdivision. The endpoint representatives
can be chosen by the opening or bridge to which the route is attached. -/
theorem lift_backbiteReach_subdivide [Fintype V] {S : SimpleGraph V} {a b d : V}
    (hdeg : ∀ x, S.Adj a x → x = b ∨ x = d) (hab : S.Adj a b)
    {p r : List V} (hp : IsHamPath S p) (hs : BackbiteReach S p r)
    {q t : List (Option V)}
    (hq : IsHamPath (subdividedSupport S a b) q) (ht : IsHamPath (subdividedSupport S a b) t)
    (hqproj : q.filterMap id = p) (htproj : t.filterMap id = r) :
    BackbiteReach (subdividedSupport S a b) q t := by
  induction hs generalizing t with
  | refl =>
    have hlen : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨a,b,hab.ne⟩
    exact subdivided_path_fiber hp.1 (hp.length_eq.symm ▸ hlen) hq ht hqproj htproj
  | tail hr hs ih =>
    have hpath := BackbiteReach.preserves_isHamPath hp hr
    obtain ⟨w,hw,hwe⟩ := exists_subdivided_path hdeg hpath
    exact (ih hw hwe).trans (lift_backbiteStep_subdivide hdeg hab hpath hs hw ht hwe htproj)

/-- Subdivision along an edge shared by both cycles lifts a route between
openings of the canonically subdivided cycles. -/
theorem lift_opening_route_subdivide [Fintype V] {S : SimpleGraph V}
    {a b d : V} (hdeg : ∀ x, S.Adj a x → x = b ∨ x = d) (hab : S.Adj a b)
    {H C p r : List V} (hH : IsHamCycle S H) (hC : IsHamCycle S C)
    (heH : s(a,b) ∈ cycleEdgeFinset H) (heC : s(a,b) ∈ cycleEdgeFinset C)
    (hp : IsOpening S p H) (hr : IsOpening S r C) (hroute : BackbiteReach S p r) :
    ∃ q t, IsOpening (subdividedSupport S a b) q (subdivideCycle hH heH) ∧
      IsOpening (subdividedSupport S a b) t (subdivideCycle hC heC) ∧
      BackbiteReach (subdividedSupport S a b) q t := by
  obtain ⟨q,hq,hqp⟩ := lift_isOpening_subdivide hH heH hp
  obtain ⟨t,ht,htp⟩ := lift_isOpening_subdivide hC heC hr
  exact ⟨q,t,hq,ht,lift_backbiteReach_subdivide hdeg hab hp.1 hroute hq.1 ht.1 hqp htp⟩

private theorem path_edges_join {W : Type*} (l r : List W) (a b : W) :
    pathEdgeFinset ((l ++ [a]) ++ b :: r) =
      pathEdgeFinset (l ++ [a]) ∪ insert s(a,b) (pathEdgeFinset (b :: r)) := by
  induction l with
  | nil =>
    ext e
    simp only [List.nil_append,List.singleton_append,pathEdgeFinset,Finset.mem_union,
      Finset.notMem_empty,false_or,Finset.mem_insert]
  | cons x l ih =>
    cases l with
    | nil =>
      ext e
      simp only [List.cons_append,List.nil_append,pathEdgeFinset,
        Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false]
    | cons y l =>
      ext e
      simp only [List.cons_append,pathEdgeFinset,Finset.mem_union,Finset.mem_insert]
      have hi := Finset.ext_iff.mp ih e
      simp only [List.cons_append,Finset.mem_union,Finset.mem_insert] at hi
      rw [hi]
      exact or_assoc.symm

private theorem old_edge_embedding : Function.Injective (Sym2.map (some : V → Option V)) := by
  intro e f he
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk,Sym2.eq_iff,Option.some.injEq] at he
      exact Sym2.eq_iff.mpr he

private theorem fresh_incidence_not_in_image (A : Finset (Sym2 V)) (x : V) :
    s(none,some x) ∉ A.image (Sym2.map some) := by
  intro hm
  obtain ⟨e,_,he⟩ := Finset.mem_image.mp hm
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk,Sym2.eq_iff] at he
    rcases he with he | he
    · cases he.1
    · cases he.2

private theorem path_edges_split_old {a b : V} (l r : List V)
    (hnd : ((l ++ [a]) ++ b :: r).Nodup) :
    pathEdgeFinset ((l ++ [a]).map some ++ none :: (b :: r).map some) =
      subdivideEdges s(some a,some b) s(none,some a) s(none,some b)
        ((pathEdgeFinset ((l ++ [a]) ++ b :: r)).image (Sym2.map some)) := by
  let A := (pathEdgeFinset (l ++ [a])).image (Sym2.map some)
  let B := (pathEdgeFinset (b :: r)).image (Sym2.map some)
  let E := s(some a,some b)
  have hd := (List.nodup_append.mp hnd).2.2
  have ha : a ∉ b :: r := fun hm => hd a (by simp) a hm rfl
  have hb : b ∉ l ++ [a] := fun hm => hd b hm b List.mem_cons_self rfl
  have hnot {p : List V} (hm : s(a,b) ∉ pathEdgeFinset p) :
      E ∉ (pathEdgeFinset p).image (Sym2.map some) := by
    intro he
    obtain ⟨e,he,hh⟩ := Finset.mem_image.mp he
    have hE : E = Sym2.map some s(a,b) := rfl
    rw [hE] at hh
    exact hm (old_edge_embedding hh ▸ he)
  have hA : E ∉ A := hnot fun h => hb (subdivide_mem_path_edges h).2
  have hB : E ∉ B := hnot fun h => ha (subdivide_mem_path_edges h).1
  have hOld : (pathEdgeFinset ((l ++ [a]) ++ b :: r)).image (Sym2.map some) =
      A ∪ insert E B := by rw [path_edges_join,Finset.image_union,Finset.image_insert]; rfl
  have hNew : pathEdgeFinset ((l ++ [a]).map some ++ none :: (b :: r).map some) =
      A ∪ insert s(none,some a) (insert s(none,some b) B) := by
    rw [List.map_append,List.map_singleton,path_edges_join]
    have hfront := path_edges_map_some (l ++ [a])
    rw [List.map_append,List.map_singleton] at hfront
    rw [hfront]
    have hre : pathEdgeFinset (none :: (b :: r).map some) =
        insert s(none,some b) B := by
      have hb' := path_edges_map_some (b :: r)
      rw [List.map_cons] at hb'
      ext e
      simp only [List.map_cons,pathEdgeFinset,Finset.mem_insert]
      rw [hb']
    rw [hre, Sym2.eq_swap (a := some a)]
    ext e
    simp only [A,Finset.mem_union,Finset.mem_insert]
  rw [hOld,hNew]
  have hmem : E ∈ A ∪ insert E B := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  unfold subdivideEdges
  split
  · ext e
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
    aesop
  · rename_i h
    exact (h hmem).elim

private theorem path_edges_attach_old (a : V) (tail : List V) :
    pathEdgeFinset (none :: (a :: tail).map some) =
      insert s(none,some a) ((pathEdgeFinset (a :: tail)).image (Sym2.map some)) := by
  have he := path_edges_map_some (a :: tail)
  rw [List.map_cons] at he
  ext e
  simp only [List.map_cons,pathEdgeFinset,Finset.mem_insert]
  rw [he]

/-- An oriented path has a lift realizing the uniform edge rule for bridge
costs. Paths omitting the common edge all use the attachment at a. -/
theorem exists_uniform_subdivided_path [Fintype V] {S : SimpleGraph V} {a b d : V}
    (hdeg : ∀ x, S.Adj a x → x = b ∨ x = d) {p : List V} (hp : IsHamPath S p) :
    ∃ q, IsHamPath (subdividedSupport S a b) q ∧ q.filterMap id = p ∧
      pathEdgeFinset q = subdivideEdges s(some a,some b) s(none,some a) s(none,some b)
        ((pathEdgeFinset p).image (Sym2.map some)) := by
  by_cases hm : s(a,b) ∈ pathEdgeFinset p
  · obtain ⟨l,r,he | he⟩ := split_at_path_edge hm
    · subst p
      exact ⟨_,subdivide_insert_between hp,unmap_subdivided_path _ _,
        path_edges_split_old l r hp.1⟩
    · subst p
      have hq := subdivide_insert_between hp
      rw [subdividedSupport_comm S a b] at hq
      have he := path_edges_split_old l r hp.1
      refine ⟨_,hq,unmap_subdivided_path _ _,he.trans ?_⟩
      rw [Sym2.eq_swap (a := some b) (b := some a)]
      have hi : s(some a,some b) ∈
          (pathEdgeFinset ((l ++ [b]) ++ a :: r)).image (Sym2.map some) :=
        Finset.mem_image.mpr ⟨s(a,b),hm,rfl⟩
      simp only [subdivideEdges,ite_eq_left hi]
      ext e
      simp only [Finset.mem_insert]
      exact or_left_comm
  · have hom (p : List V) (hf : s(a,b) ∉ pathEdgeFinset p) :
        s(some a,some b) ∉ (pathEdgeFinset p).image (Sym2.map some) := by
      intro hh
      obtain ⟨e,he,hh⟩ := Finset.mem_image.mp hh
      have heq : e = s(a,b) := old_edge_embedding hh
      exact hf (heq ▸ he)
    have hfit (tail : List V) (h : s(a,b) ∉ pathEdgeFinset (a :: tail)) :
        pathEdgeFinset (none :: (a :: tail).map some) =
          subdivideEdges s(some a,some b) s(none,some a) s(none,some b)
            ((pathEdgeFinset (a :: tail)).image (Sym2.map some)) := by
      rw [path_edges_attach_old,subdivideEdges,ite_eq_right (hom _ h)]
      ext e
      simp only [Finset.mem_insert]
    rcases omitted_subdivision_edge_at_endpoint hdeg hp hm with hl | hl
    · cases p with
      | nil => simp at hl
      | cons x xs =>
        have he : x = a := Option.some.inj hl
        subst x
        exact ⟨_,subdivide_attach S xs hp hm,unmap_subdivided_path [] _,hfit xs hm⟩
    · have hh : p.reverse.head? = some a := by rwa [List.head?_reverse]
      cases he : p.reverse with
      | nil => simp [he] at hh
      | cons x xs =>
        have hx : x = a := by simpa [he] using hh
        subst x
        have hf : s(a,b) ∉ pathEdgeFinset (a :: xs) := by rwa [← he,pathEdgeFinset_reverse]
        have hq := (subdivide_attach S xs (he ▸ hp.reverse) hf).reverse
        refine ⟨_,hq, ?_,?_⟩
        · have hproj : (none :: (a :: xs).map some).filterMap id = a :: xs :=
            unmap_subdivided_path [] _
          rw [List.filterMap_reverse,hproj,← he,List.reverse_reverse]
        · rw [pathEdgeFinset_reverse,hfit xs hf,← he,pathEdgeFinset_reverse]

private theorem finset_sdiff_instances {α : Type*} (d e : DecidableEq α) (s t : Finset α) :
    @SDiff.sdiff _ (@Finset.instSDiff α d) s t =
      @SDiff.sdiff _ (@Finset.instSDiff α e) s t := by
  ext u
  simp only [Finset.mem_sdiff]

private theorem edgeBeta_uniform_subdivision {a b : V} (hab : a ≠ b)
    (A B : Finset (Sym2 V)) :
    edgeBeta
      (subdivideEdges s(some a,some b) s(none,some a) s(none,some b) (A.image (Sym2.map some)))
      (subdivideEdges s(some a,some b) s(none,some a) s(none,some b) (B.image (Sym2.map some))) ≤
        edgeBeta A B := by
  have hab' : s(none,some a) ≠ s(none,some b) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact hab (Option.some.inj h.2)
    · cases h.1
  have hne : s(none,some b) ≠ s(some a,some b) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h <;> cases h.1
  have h := lift_bridge_costs (A.image (Sym2.map some))
    (B.image (Sym2.map some)) hne hab'
    (fresh_incidence_not_in_image _ _) (fresh_incidence_not_in_image _ _)
  rw [edgeBeta,finset_sdiff_instances _ (Classical.decEq _)]
  apply h.trans_eq
  have he := congrArg Finset.card
    (Finset.image_sdiff A B old_edge_embedding)
  rw [Finset.card_image_of_injective _ old_edge_embedding,
    finset_sdiff_instances _ (Classical.decEq (Sym2 (Option V)))] at he
  exact he.symm

/-- The same uniform lift on both paths preserves the upper bound on a
bridge jump under subdivision. -/
theorem lift_bridge_paths_subdivide [Fintype V] {S : SimpleGraph V} {a b d : V}
    (hdeg : ∀ x, S.Adj a x → x = b ∨ x = d) (hab : S.Adj a b)
    {p r : List V} (hp : IsHamPath S p) (hr : IsHamPath S r) :
    ∃ q t, IsHamPath (subdividedSupport S a b) q ∧ IsHamPath (subdividedSupport S a b) t ∧
      q.filterMap id = p ∧ t.filterMap id = r ∧
      edgeBeta (pathEdgeFinset q) (pathEdgeFinset t) ≤ edgeBeta (pathEdgeFinset p) (pathEdgeFinset r) := by
  obtain ⟨q,hq,hqp,hqE⟩ := exists_uniform_subdivided_path hdeg hp
  obtain ⟨t,ht,htp,htE⟩ := exists_uniform_subdivided_path hdeg hr
  refine ⟨q,t,hq,ht,hqp,htp,?_⟩
  rw [hqE,htE]
  exact edgeBeta_uniform_subdivision hab.ne _ _

theorem cycle_contains_degree_two_edge [Fintype V] {S : SimpleGraph V} {a b d : V}
    (hdeg : ∀ x, S.Adj a x → x = b ∨ x = d)
    {c : List V} (hc : IsHamCycle S c) : s(a,b) ∈ cycleEdgeFinset c := by
  by_contra h
  have hsub : (hamCycleGraph c).neighborFinset a ⊆ ({d} : Finset V) := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    have hh := hdeg x (hc.hamCycleGraph_le hx)
    rcases hh with he | he
    · exact (h (he ▸ (hamCycleGraph_adj hc.1.1 hc.2.1 a x).mp hx)).elim
    · exact Finset.mem_singleton.mpr he
  have hcard := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree,hc.toTwoFactor.2 a,Finset.card_singleton] at hcard
  omega

private theorem subdivideCycle_uniform_edges [Fintype V] {S : SimpleGraph V}
    {c : List V} {a b : V} (hc : IsHamCycle S c) (he : s(a,b) ∈ cycleEdgeFinset c) :
    cycleEdgeFinset (subdivideCycle hc he) =
      subdivideEdges s(some a,some b) s(none,some a) s(none,some b)
        ((cycleEdgeFinset c).image (Sym2.map some)) := by
  have hm : s(some a,some b) ∈ (cycleEdgeFinset c).image (Sym2.map some) :=
    Finset.mem_image.mpr ⟨s(a,b),he,rfl⟩
  rw [(subdivideCycle_spec hc he).2,subdividedCycleEdges,subdivideEdges,ite_eq_left hm]
  have hh := Finset.image_erase old_edge_embedding (cycleEdgeFinset c) s(a,b)
  rw [Sym2.map_mk] at hh
  rw [hh]
  ext e
  simp only [Finset.mem_insert,Finset.mem_erase]

/-- Subdivision at a degree-two vertex transports a complete elementary
certificate. The same uniform attachment is used at every bridge state. -/
theorem lift_localCertificate_subdivide [Fintype V] {S : SimpleGraph V} {a b d : V}
    (hdeg : ∀ x, S.Adj a x → x = b ∨ x = d) (hab : S.Adj a b)
    {H C : List V} {k : Nat} (hH : IsHamCycle S H) (hC : IsHamCycle S C)
    (heH : s(a,b) ∈ cycleEdgeFinset H) (heC : s(a,b) ∈ cycleEdgeFinset C)
    (cert : LocalCertificate S H C k) :
    LocalCertificate (subdividedSupport S a b) (subdivideCycle hH heH) (subdivideCycle hC heC) k := by
  have hclose {L R p A K : List V} (hL : IsHamCycle S L) (hR : IsHamCycle S R)
      (heL : s(a,b) ∈ cycleEdgeFinset L) (heR : s(a,b) ∈ cycleEdgeFinset R)
      (hstart : IsOpening S p L) (hreach : BackbiteReach S p A)
      (hK : IsHamCycle S K) (hfinish : IsOpening S A K)
      (hcost : edgeBeta (cycleEdgeFinset K) (cycleEdgeFinset R) < k) :
      ∃ p' A' K', IsOpening (subdividedSupport S a b) p' (subdivideCycle hL heL) ∧
        BackbiteReach (subdividedSupport S a b) p' A' ∧
        IsHamCycle (subdividedSupport S a b) K' ∧ IsOpening (subdividedSupport S a b) A' K' ∧
        edgeBeta (cycleEdgeFinset K') (cycleEdgeFinset (subdivideCycle hR heR)) < k := by
    have heK := cycle_contains_degree_two_edge hdeg hK
    obtain ⟨p',A',hp',hA',hReach⟩ :=
      lift_opening_route_subdivide hdeg hab hL hK heL heK hstart hfinish hreach
    refine ⟨p',A',subdivideCycle hK heK,hp',hReach,(subdivideCycle_spec hK heK).1,hA',?_⟩
    rw [subdivideCycle_uniform_edges hK heK,subdivideCycle_uniform_edges hR heR]
    exact (edgeBeta_uniform_subdivision hab.ne _ _).trans_lt hcost
  have hrouteCost {L R p A : List V} (hL : IsHamCycle S L) (hR : IsHamCycle S R)
      (heL : s(a,b) ∈ cycleEdgeFinset L) (heR : s(a,b) ∈ cycleEdgeFinset R)
      (hstart : IsOpening S p L) (hreach : BackbiteReach S p A)
      (hcost : edgeBeta (pathEdgeFinset A) (cycleEdgeFinset R) ≤ k-3) :
      ∃ p' A', IsOpening (subdividedSupport S a b) p' (subdivideCycle hL heL) ∧
        BackbiteReach (subdividedSupport S a b) p' A' ∧
        edgeBeta (pathEdgeFinset A') (cycleEdgeFinset (subdivideCycle hR heR)) ≤ k-3 := by
    have hA := hreach.preserves_isHamPath hstart.1
    obtain ⟨p',hp',hpp⟩ := lift_isOpening_subdivide hL heL hstart
    obtain ⟨A',hA',hAA,hEdges⟩ := exists_uniform_subdivided_path hdeg hA
    have hr' := lift_backbiteReach_subdivide hdeg hab hstart.1 hreach hp'.1 hA' hpp hAA
    refine ⟨p',A',hp',hr',?_⟩
    rw [hEdges,subdivideCycle_uniform_edges hR heR]
    exact (edgeBeta_uniform_subdivision hab.ne _ _).trans hcost
  cases cert with
  | routeClosure hstart hr hK hfinish hcost =>
    obtain ⟨_,_,_,hp,hpA,hK',hAK,hb⟩ := hclose hH hC heH heC hstart hr hK hfinish hcost
    exact .routeClosure hp hpA hK' hAK hb
  | reverseClosure hstart hr hK hfinish hcost =>
    obtain ⟨_,_,_,hp,hpA,hK',hAK,hb⟩ := hclose hC hH heC heH hstart hr hK hfinish hcost
    exact .reverseClosure hp hpA hK' hAK hb
  | routeCost hstart hr hk hcost =>
    obtain ⟨_,_,hp,hpA,hb⟩ := hrouteCost hH hC heH heC hstart hr hcost
    exact .routeCost hp hpA hk hb
  | reverseCost hstart hr hk hcost =>
    obtain ⟨_,_,hp,hpA,hb⟩ := hrouteCost hC hH heC heH hstart hr hcost
    exact .reverseCost hp hpA hk hb
  | bridge A tail hA paths hk first jumps last =>
    let lift (B : List V) : List (Option V) :=
      if h : IsHamPath S B then (exists_uniform_subdivided_path hdeg h).choose else []
    have hLift (B : List V) (hB : IsHamPath S B) :
        IsHamPath (subdividedSupport S a b) (lift B) ∧
        pathEdgeFinset (lift B) = subdivideEdges s(some a,some b) s(none,some a) s(none,some b)
          ((pathEdgeFinset B).image (Sym2.map some)) := by
      unfold lift
      rw [dite_eq_left hB]
      exact ⟨(exists_uniform_subdivided_path hdeg hB).choose_spec.1,
        (exists_uniform_subdivided_path hdeg hB).choose_spec.2.2⟩
    have hall (B : List V) (hB : B ∈ A :: tail) : IsHamPath S B :=
      (List.mem_cons.mp hB).elim (· ▸ hA) (paths B)
    have hLast := hall ((A :: tail).getLast (by simp)) (List.getLast_mem _)
    refine .bridge (lift A) (tail.map lift) (hLift A hA).1
      (fun B hB => ?_) hk ?_ ?_ ?_
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hB
      exact (hLift P (paths P hP)).1
    · rw [(hLift A hA).2,subdivideCycle_uniform_edges hH heH]
      exact (edgeBeta_uniform_subdivision hab.ne _ _).trans first
    · change ((A :: tail).map lift).IsChain _
      rw [List.isChain_iff_getElem] at jumps ⊢
      intro i hi
      have hi' : i+1 < (A :: tail).length := by simpa only [List.length_map] using hi
      rw [List.getElem_map,List.getElem_map,
        (hLift _ (hall _ (List.getElem_mem (by omega)))).2,
        (hLift _ (hall _ (List.getElem_mem hi'))).2]
      exact (edgeBeta_uniform_subdivision hab.ne _ _).trans (jumps i hi')
    · change edgeBeta (pathEdgeFinset (((A :: tail).map lift).getLast (by simp))) _ ≤ _
      rw [List.getLast_map,(hLift _ hLast).2,subdivideCycle_uniform_edges hC heC]
      exact (edgeBeta_uniform_subdivision hab.ne _ _).trans last

private theorem projected_labels (z : V) (p : List V) :
    (contractOrder z p).map Subtype.val = p.filter (fun v => decide (v ≠ z)) := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    by_cases hv : v = z <;> simp [contractOrder, hv] at ih ⊢ <;> exact ih

private theorem path_edges_map_labels {W : Type*} (f : W → V) (p : List W) :
    pathEdgeFinset (p.map f) = (pathEdgeFinset p).image (Sym2.map f) := by
  induction p with
  | nil => simp [pathEdgeFinset]
  | cons a p ih =>
    cases p with
    | nil => simp [pathEdgeFinset]
    | cons b tail =>
      ext e
      simp only [List.map_cons, pathEdgeFinset, Finset.image_insert, Sym2.map_mk, Finset.mem_insert]
      rw [List.map_cons] at ih
      rw [ih]

theorem cycle_edges_map_labels {W : Type*} (f : W → V) {p : List W}
    (h : 2 ≤ p.length) : cycleEdgeFinset (p.map f) = (cycleEdgeFinset p).image (Sym2.map f) := by
  rw [cycleEdgeFinset_eq_insert_pathEdgeFinset (by simpa using h),
    cycleEdgeFinset_eq_insert_pathEdgeFinset h, path_edges_map_labels, Finset.image_insert,
    Sym2.map_mk]
  simp only [List.length_map, List.getElem_map]

private theorem projected_cycle_rotate (z : V) (p : List V) (i : Nat) :
    cycleEdgeFinset (contractOrder z (p.rotate i)) = cycleEdgeFinset (contractOrder z p) := by
  let j := i % p.length
  rw [List.rotate_eq_drop_append_take_mod, contractOrder_append]
  change cycleEdgeFinset (contractOrder z (p.drop j) ++ contractOrder z (p.take j)) = _
  have h := congrArg (contractOrder z) (List.take_append_drop j p)
  rw [contractOrder_append] at h
  rw [← h, ← List.rotate_append_length_eq, cycleEdgeFinset_rotate]

private theorem filter_keeps_without {z : V} {p : List V} (h : z ∉ p) :
    p.filter (fun v => decide (v ≠ z)) = p := by
  apply List.filter_eq_self.mpr
  intro x hx
  simpa using (fun he : x = z => h (he ▸ hx))

private theorem distinct_edge_labels {W : Type*} {f : W → V} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e e' he
  induction e using Sym2.ind with
  | _ a b =>
    induction e' using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at he
      exact Sym2.eq_iff.mpr (he.elim
        (fun h => Or.inl ⟨hf h.1, hf h.2⟩) (fun h => Or.inr ⟨hf h.1, hf h.2⟩))

private theorem contract_front_cycle [Fintype V] {S : SimpleGraph V} {z : V}
    {p : List V} (h : IsHamCycle S (z :: p))
    (hn : 3 ≤ Fintype.card {v : V // v ≠ z}) :
    IsHamCycle (contractedSupport S z) (contractOrder z (z :: p)) := by
  let P := contractOrder z (z :: p)
  have hp := contract_deg2 S z _ h.1
  have hlen : 3 ≤ P.length := hp.length_eq.symm ▸ hn
  have hz : z ∉ p := (List.nodup_cons.mp h.1.1).1
  have he : P.map Subtype.val = p := by
    rw [projected_labels,List.filter_cons,show decide (z ≠ z) = false by simp]
    exact filter_keeps_without hz
  have hpl : P.length = p.length := by
    have := congrArg List.length he
    simpa only [List.length_map] using this
  let x := P[0]'(by omega)
  let y := P[P.length-1]'(by omega)
  have hx : (z :: p)[1]'(by simp; omega) = x.val := by
    change p[0]'(by omega) = _
    have hh := congrArg (fun Q : List V => Q[0]?) he
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : 0 < P.length),
      List.getElem?_eq_getElem (by omega : 0 < p.length)] at hh
    exact (Option.some.inj hh).symm
  have hy : (z :: p)[(z :: p).length-1]'(by simp) = y.val := by
    have hh := congrArg (fun Q : List V => Q[P.length-1]?) he
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : P.length-1 < P.length),
      List.getElem?_eq_getElem (by omega : P.length-1 < p.length)] at hh
    have hidx : (z::p).length-1 = P.length-1+1 := by simp; omega
    simpa only [hidx, List.getElem_cons_succ] using (Option.some.inj hh).symm
  have hadj := (List.isChain_iff_getElem.mp h.1.2.2) 0 (by simp; omega)
  rw [List.getElem_cons_zero,hx] at hadj
  obtain ⟨_,hc⟩ := h.2.2
  rw [hy,List.getElem_cons_zero] at hc
  have hne : y ≠ x := fun hxy =>
    (by omega : P.length-1 ≠ 0) ((List.Nodup.getElem_inj_iff hp.1).mp hxy)
  exact ⟨hp, hlen, show 0 < P.length by omega, Or.inr ⟨hne,hc,hadj⟩⟩

/-- Contracting a spanning cycle preserves its Hamiltonicity as long as
at least three vertices survive. The closing edge can use the shortcut. -/
theorem contract_hamCycle [Fintype V] {S : SimpleGraph V} {z : V} {p : List V}
    (h : IsHamCycle S p) (hn : 3 ≤ Fintype.card {v : V // v ≠ z}) :
    IsHamCycle (contractedSupport S z) (contractOrder z p) := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (h.1.2.1 z)
  let r := p.rotate i
  have hr := h.rotate i
  have hlen : 0 < r.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hr.2.1
  have hz : r[0]'hlen = z := by simp [r,List.getElem_rotate,Nat.mod_eq_of_lt hi,he]
  have hc : IsHamCycle (contractedSupport S z) (contractOrder z r) := by
    cases hr' : r with
    | nil => simp [hr'] at hlen
    | cons x tail =>
      have hx : x = z := by simpa [hr'] using hz
      subst x
      exact contract_front_cycle (hr' ▸ hr) hn
  let P := contractOrder z p
  have hp := contract_deg2 S z _ h.1
  have hp3 : 3 ≤ P.length := hp.length_eq.symm ▸ hn
  refine ⟨hp,hp3,show 0 < P.length by omega,?_⟩
  apply hc.hamCycleGraph_le
  apply (hamCycleGraph_adj hc.1.1 hc.2.1 _ _).mpr
  rw [projected_cycle_rotate]
  apply (mem_cycleEdgeFinset_iff (show 0 < P.length by omega) _).mpr
  refine ⟨P.length-1,by omega,?_⟩
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ P.length),Nat.mod_self]
  rfl

private theorem prune_one {α : Type*} (U : Finset α) {x y f u : α}
    (hx : x ∉ U) (hy : y ∉ U) (hu : u = x ∨ u = y) (hne : x ≠ y) :
    contractEdges x y f (insert u U) = U := by
  rcases hu with he | he
  · subst u
    have hh : y ∉ insert x U := by simp [Ne.symm hne,hy]
    rw [contractEdges, ite_eq_right (fun h => hh h.2), Finset.erase_insert hx,
      Finset.erase_eq_of_notMem hy]
  · subst u
    have hh : x ∉ insert y U := by simp [hne,hx]
    rw [contractEdges, ite_eq_right (fun h => hh h.1)]
    ext e
    simp only [Finset.mem_erase, Finset.mem_insert]
    aesop

private theorem prune_two {α : Type*} (U : Finset α) {x y f u v : α}
    (hx : x ∉ U) (hy : y ∉ U) (hne : x ≠ y)
    (huv : (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
    contractEdges x y f (insert u (insert v U)) = insert f U := by
  have h : insert u (insert v U) = insert x (insert y U) := by
    rcases huv with h | h
    · rw [h.1,h.2]
    · rw [h.1,h.2,Finset.insert_comm]
  rw [h,contractEdges]
  have hm : x ∈ insert x (insert y U) ∧ y ∈ insert x (insert y U) := by simp
  rw [ite_eq_left hm,Finset.erase_insert (by simp [hne,hx]),Finset.erase_insert hy]

private theorem separator_incidence_absent {p : List V} {z a : V} (hz : z ∉ p) :
    s(z,a) ∉ pathEdgeFinset p := fun hm => hz (subdivide_mem_path_edges hm).1

private theorem distinct_neighbors_pair {a b u v : V}
    (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) (hne : u ≠ v) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by aesop

private theorem contract_path_front_edges {S : SimpleGraph V} {z a b u : V}
    (hab : a ≠ b) (hdeg : ∀ x, S.Adj z x → x = a ∨ x = b)
    {r : List V} (h : (z :: u :: r).IsChain S.Adj) (hn : (z :: u :: r).Nodup) :
    pathEdgeFinset ((contractOrder z (z :: u :: r)).map Subtype.val) =
      contractEdges s(z,a) s(z,b) s(a,b) (pathEdgeFinset (z :: u :: r)) := by
  let _ : DecidableEq (Sym2 V) := Classical.decEq _
  have hz : z ∉ u :: r := (List.nodup_cons.mp hn).1
  have he : (contractOrder z (z :: u :: r)).map Subtype.val = u :: r := by
    rw [projected_labels,List.filter_cons,show decide (z ≠ z) = false by simp]
    exact filter_keeps_without hz
  have hu := hdeg u (List.isChain_cons_cons.mp h).1
  have hne : s(z,a) ≠ s(z,b) := fun he => by
    rcases Sym2.eq_iff.mp he with h | h
    · exact hab h.2
    · exact hab (h.2.trans h.1)
  have ht : pathEdgeFinset (z :: u :: r) = insert s(z,u) (pathEdgeFinset (u :: r)) := by
    ext e
    simp only [pathEdgeFinset, Finset.mem_insert]
  rw [he,ht,prune_one _ (separator_incidence_absent hz) (separator_incidence_absent hz) _ hne]
  exact hu.imp (fun h => by rw [h]) (fun h => by rw [h])

private theorem contract_path_middle_edges {S : SimpleGraph V} {z a b u v : V}
    (hab : a ≠ b) (hdeg : ∀ x, S.Adj z x → x = a ∨ x = b)
    {l r : List V} (h : ((l ++ [u]) ++ z :: v :: r).IsChain S.Adj)
    (hn : ((l ++ [u]) ++ z :: v :: r).Nodup) :
    pathEdgeFinset ((contractOrder z ((l ++ [u]) ++ z :: v :: r)).map Subtype.val) =
      contractEdges s(z,a) s(z,b) s(a,b) (pathEdgeFinset ((l ++ [u]) ++ z :: v :: r)) := by
  let _ : DecidableEq (Sym2 V) := Classical.decEq _
  let L := l ++ [u]
  let R := v :: r
  let U := pathEdgeFinset L ∪ pathEdgeFinset R
  have hd := List.nodup_append.mp hn
  have hzL : z ∉ L := fun hm => hd.2.2 _ hm _ List.mem_cons_self rfl
  have hzR : z ∉ R := (List.nodup_cons.mp hd.2.1).1
  have huv : u ≠ v := fun he => hd.2.2 _ (by simp) _ (List.mem_cons_of_mem _ List.mem_cons_self) he
  have hleft : S.Adj u z := by
    change (L ++ z :: R).IsChain S.Adj at h
    have hi : L.length < (L ++ z :: R).length := by simp
    have hpos : 0 < L.length := by simp [L]
    have hidx : L.length-1+1 < (L ++ z :: R).length := by omega
    have hh := (List.isChain_iff_getElem.mp h) (L.length-1) hidx
    have ht : (L ++ z :: R)[L.length]'hi = z := by
      simp [List.getElem_append_right]
    have hu : (L ++ z :: R)[L.length-1]'(by omega) = u := by
      rw [List.getElem_append_left (by simp [L])]
      simp [L, List.getElem_append_right]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ L.length),hu,ht] using hh
  have hright : S.Adj z v := (List.isChain_cons_cons.mp h.right_of_append).1
  have hp := distinct_neighbors_pair (hdeg u (S.adj_symm hleft)) (hdeg v hright) huv
  have he : (contractOrder z (L ++ z :: R)).map Subtype.val = L ++ R := by
    rw [projected_labels,List.filter_append,List.filter_cons,
      show decide (z ≠ z) = false by simp, filter_keeps_without hzL]
    exact congrArg (L ++ ·) (filter_keeps_without hzR)
  have hf : pathEdgeFinset (L ++ R) = insert s(u,v) U := by
    rw [path_edges_join]
    ext e
    simp only [U,Finset.mem_union,Finset.mem_insert]
    tauto
  have hold : pathEdgeFinset (L ++ z :: R) = insert s(z,u) (insert s(z,v) U) := by
    rw [path_edges_join]
    ext e
    simp only [U,R,pathEdgeFinset,Finset.mem_union,Finset.mem_insert]
    rw [Sym2.eq_swap (a := u) (b := z)]
    tauto
  have hnU (x : V) : s(z,x) ∉ U := fun h =>
    (Finset.mem_union.mp h).elim (separator_incidence_absent hzL) (separator_incidence_absent hzR)
  have hne : s(z,a) ≠ s(z,b) := fun he => by
    rcases Sym2.eq_iff.mp he with h | h
    · exact hab h.2
    · exact hab (h.2.trans h.1)
  change pathEdgeFinset ((contractOrder z (L ++ z :: R)).map Subtype.val) =
    contractEdges _ _ _ (pathEdgeFinset (L ++ z :: R))
  rw [he,hf,hold,prune_two U (hnU a) (hnU b) hne]
  · rcases hp with h | h
    · rw [h.1,h.2]
    · rw [h.1,h.2,Sym2.eq_swap]
  · exact hp.elim (fun h => Or.inl ⟨by rw [h.1],by rw [h.2]⟩)
      (fun h => Or.inr ⟨by rw [h.1],by rw [h.2]⟩)

/-- The contracted path's edges in old vertex labels. At an endpoint only
one incidence is deleted. At an interior separator the shortcut is added. -/
theorem contract_path_edges [Fintype V] {S : SimpleGraph V} {z a b : V}
    (hab : a ≠ b) (hdeg : ∀ x, S.Adj z x → x = a ∨ x = b)
    {p : List V} (h : IsHamPath S p) (hn : 2 ≤ p.length) :
    (pathEdgeFinset (contractOrder z p)).image (Sym2.map Subtype.val) =
      contractEdges s(z,a) s(z,b) s(a,b) (pathEdgeFinset p) := by
  rw [← path_edges_map_labels]
  obtain ⟨l,r,rfl⟩ := List.append_of_mem (h.2.1 z)
  cases r with
  | nil =>
    cases hl : l.reverse with
    | nil => have he : l = [] := List.reverse_eq_nil_iff.mp hl; simp [he] at hn
    | cons u tail =>
      have he : (l ++ [z]).reverse = z :: u :: tail := by simp [hl]
      have hh := h.reverse
      change IsHamPath S (l ++ [z]).reverse at hh
      rw [he] at hh
      have hE := contract_path_front_edges hab hdeg hh.2.2 hh.1
      rw [← he,contractOrder_reverse, List.map_reverse,
        pathEdgeFinset_reverse,pathEdgeFinset_reverse] at hE
      exact hE
  | cons v r =>
    cases hl : l.reverse with
    | nil =>
      have he : l = [] := List.reverse_eq_nil_iff.mp hl
      subst l
      exact contract_path_front_edges hab hdeg h.2.2 h.1
    | cons u tail =>
      have he : l = tail.reverse ++ [u] := by
        simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse hl
      subst l
      exact contract_path_middle_edges hab hdeg h.2.2 h.1

/-- In old labels, contraction removes both separator incidences
and inserts the edge between the two surviving neighbors. -/
theorem contract_cycle_edges [Fintype V] {S : SimpleGraph V} {z a b : V}
    (hab : a ≠ b) (hdeg : ∀ x, S.Adj z x → x = a ∨ x = b)
    {p : List V} (h : IsHamCycle S p) (hn : 3 ≤ Fintype.card {v : V // v ≠ z}) :
    (cycleEdgeFinset (contractOrder z p)).image (Sym2.map Subtype.val) =
      contractEdges s(z,a) s(z,b) s(a,b) (cycleEdgeFinset p) := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (h.1.2.1 z)
  let r := p.rotate i
  have hr := h.rotate i
  have hlen : 0 < r.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hr.2.1
  have hz : r[0]'hlen = z := by simp [r,List.getElem_rotate,Nat.mod_eq_of_lt hi,he]
  rw [← cycleEdgeFinset_rotate p i, ← projected_cycle_rotate z p i]
  change (cycleEdgeFinset (contractOrder z r)).image (Sym2.map Subtype.val) =
    contractEdges _ _ _ (cycleEdgeFinset r)
  cases hr' : r with
  | nil => simp [hr'] at hlen
  | cons x tail =>
    have hx : x = z := by simpa [hr'] using hz
    subst x
    have hR : IsHamCycle S (z :: tail) := hr' ▸ hr
    have hp := contract_deg2 S z _ hR.1
    have hp3 : 3 ≤ (contractOrder z (z :: tail)).length := hp.length_eq.symm ▸ hn
    rw [← cycle_edges_map_labels Subtype.val (by omega)]
    let _ : DecidableEq (Sym2 V) := Classical.decEq _
    have ht : z ∉ tail := (List.nodup_cons.mp hR.1.1).1
    have hmap : (contractOrder z (z :: tail)).map Subtype.val = tail := by
      rw [projected_labels,List.filter_cons,show decide (z ≠ z) = false by simp]
      exact filter_keeps_without ht
    have h3 : 3 ≤ tail.length := by
      rw [← hmap,List.length_map]
      exact hp3
    let u := tail[0]'(by omega)
    let v := tail[tail.length-1]'(by omega)
    have huv : u ≠ v := fun heq =>
      (by omega : 0 ≠ tail.length-1) ((List.Nodup.getElem_inj_iff
        (List.nodup_cons.mp hR.1.1).2).mp heq)
    have hzu : S.Adj z u := by
      have hh := (List.isChain_iff_getElem.mp hR.1.2.2) 0 (by simp; omega)
      exact hh
    have hvz : S.Adj v z := by
      obtain ⟨_,hh⟩ := hR.2.2
      have hi : (z::tail).length-1 = tail.length-1+1 := by simp; omega
      simpa only [hi,List.getElem_cons_succ,List.getElem_cons_zero] using hh
    have hpairs := distinct_neighbors_pair (hdeg u hzu) (hdeg v (S.adj_symm hvz)) huv
    have hold : cycleEdgeFinset (z :: tail) =
        insert s(z,u) (insert s(z,v) (pathEdgeFinset tail)) := by
      have hn' : 2 ≤ (z :: tail).length := by simp; omega
      have hi : (z::tail).length-1 = tail.length-1+1 := by simp; omega
      rw [cycleEdgeFinset_eq_insert_pathEdgeFinset hn']
      simp only [hi,List.getElem_cons_succ,List.getElem_cons_zero]
      have hv : tail[tail.length-1]'(by omega) = v := rfl
      have hfront : pathEdgeFinset (z :: tail) = insert s(z,u) (pathEdgeFinset tail) := by
        cases hT : tail with
        | nil => simp [hT] at h3
        | cons w rest =>
          have hu : u = w := by simp [u,hT]
          ext e
          simp only [hu,pathEdgeFinset,Finset.mem_insert]
      rw [hv,hfront,Sym2.eq_swap (a := v) (b := z)]
      ext e
      simp only [Finset.mem_insert]
      exact or_left_comm
    have hne : s(z,a) ≠ s(z,b) := fun heq => by
      rcases Sym2.eq_iff.mp heq with h | h
      · exact hab h.2
      · exact hab (h.2.trans h.1)
    rw [hmap,hold,
      prune_two _ (separator_incidence_absent ht) (separator_incidence_absent ht) hne,
      cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega : 2 ≤ tail.length)]
    · have hu : tail[0]'(by omega) = u := rfl
      have hv : tail[tail.length-1]'(by omega) = v := rfl
      rw [hu,hv]
      rcases hpairs with h | h
      · rw [h.1,h.2,Sym2.eq_swap]
        ext e
        simp only [Finset.mem_insert]
      · rw [h.1,h.2]
        ext e
        simp only [Finset.mem_insert]
    · exact hpairs.elim (fun h => Or.inl ⟨by rw [h.1],by rw [h.2]⟩)
        (fun h => Or.inr ⟨by rw [h.1],by rw [h.2]⟩)

/-- A projected opening closes to the projected cycle even if the cut
used one of the separator incidences. -/
theorem contract_isOpening [Fintype V] {S : SimpleGraph V} {z a b : V}
    (hab : a ≠ b) (hdeg : ∀ x, S.Adj z x → x = a ∨ x = b)
    {p c : List V} (hc : IsHamCycle S c) (hp : IsOpening S p c)
    (hn : 3 ≤ Fintype.card {v : V // v ≠ z}) :
    IsOpening (contractedSupport S z) (contractOrder z p) (contractOrder z c) := by
  have h3 : 3 ≤ p.length := by rw [hp.1.length_eq,← hc.1.length_eq]; exact hc.2.1
  obtain ⟨h0,hE⟩ := hp.2
  have hcEq : cycleEdgeFinset p = cycleEdgeFinset c := by
    rw [cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega),hE]
  have hpCycle : IsHamCycle S p := by
    refine ⟨hp.1,h3,h0,?_⟩
    apply hc.hamCycleGraph_le
    apply (hamCycleGraph_adj hc.1.1 hc.2.1 _ _).mpr
    rw [← hE]
    exact Finset.mem_insert_self _ _
  have he₁ := contract_cycle_edges hab hdeg hpCycle hn
  have he₂ := contract_cycle_edges hab hdeg hc hn
  rw [hcEq, ← he₂] at he₁
  have he := Finset.image_injective (distinct_edge_labels Subtype.val_injective) he₁
  have hproj := contract_hamCycle hpCycle hn
  obtain ⟨hP,hpos,hclose⟩ := hproj.isOpening_self
  exact ⟨hP,hpos,hclose.trans he⟩

private theorem separator_card [Fintype V] (z : V) :
    Fintype.card {v : V // v ≠ z} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype_compl (fun v => v = z), Fintype.card_subtype_eq z]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨z⟩
  omega

private theorem contract_path_card {p : List V} (hp : p.Nodup) :
    (pathEdgeFinset p).card = p.length - 1 := by
  induction p with
  | nil => simp [pathEdgeFinset]
  | cons a tail ih =>
    cases tail with
    | nil => simp [pathEdgeFinset]
    | cons b rest =>
      have hn := List.nodup_cons.mp hp
      have hf : s(a,b) ∉ pathEdgeFinset (b :: rest) :=
        separator_incidence_absent hn.1
      have hE : pathEdgeFinset (a :: b :: rest) = insert s(a,b) (pathEdgeFinset (b :: rest)) := by
        ext e
        simp only [pathEdgeFinset, Finset.mem_insert]
      rw [hE, Finset.card_insert_of_notMem hf, ih hn.2]
      simp

private theorem contract_cycle_card [Fintype V] {S : SimpleGraph V} {p : List V}
    (hp : IsHamCycle S p) : (cycleEdgeFinset p).card = Fintype.card V := by
  rw [← hamCycleGraph_edgeFinset hp.1.1 hp.2.1]
  exact hp.toTwoFactor.card_edgeFinset

private theorem edgeBeta_image_equivalence {W : Type*} (f : W → V) (hf : Function.Injective f)
    (A B : Finset (Sym2 W)) :
    edgeBeta (A.image (Sym2.map f)) (B.image (Sym2.map f)) = edgeBeta A B := by
  unfold edgeBeta
  rw [← Finset.image_sdiff _ _ (distinct_edge_labels hf),
    Finset.card_image_of_injective _ (distinct_edge_labels hf)]

private theorem contraction_bound_from_projection {z a b : V}
    (haz : z ≠ a) (hbz : z ≠ b) (hab : a ≠ b)
    {A B : Finset (Sym2 V)} {A' B' : Finset (Sym2 {v : V // v ≠ z})}
    (hA : A'.image (Sym2.map Subtype.val) = contractEdges s(z,a) s(z,b) s(a,b) A)
    (hB : B'.image (Sym2.map Subtype.val) = contractEdges s(z,a) s(z,b) s(a,b) B)
    (hcard : A'.card + 1 = A.card) :
    edgeBeta A' B' ≤ edgeBeta A B := by
  let x := s(z,a)
  let y := s(z,b)
  let f := s(a,b)
  have hxy : x ≠ y := fun h => by
    rcases Sym2.eq_iff.mp h with h | h
    · exact hab h.2
    · exact hbz h.1
  have hfx : f ≠ x := fun h => by
    rcases Sym2.eq_iff.mp h with h | h
    · exact haz h.1.symm
    · exact hbz h.2.symm
  have hfy : f ≠ y := fun h => by
    rcases Sym2.eq_iff.mp h with h | h
    · exact haz h.1.symm
    · exact hbz h.2.symm
  have hs : (contractEdges x y f A).card + 1 = A.card := by
    rw [← hA, Finset.card_image_of_injective _ (distinct_edge_labels Subtype.val_injective)]
    exact hcard
  let _ : DecidableEq (Sym2 V) := Classical.decEq _
  have hm : x ∈ A ∨ y ∈ A := by
    by_contra h
    push Not at h
    simp [contractEdges,h.1,h.2,Finset.erase_eq_of_notMem] at hs
  have hf (hx : x ∈ A) (hy : y ∈ A) : f ∉ A := by
    intro he
    have hy' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy,hy⟩
    have hf' : f ∈ (A.erase x).erase y := by simp [hfx,hfy,he]
    simp only [contractEdges,ite_eq_left (And.intro hx hy),Finset.insert_eq_of_mem hf'] at hs
    have h₁ := Finset.card_erase_add_one hx
    have h₂ := Finset.card_erase_add_one hy'
    omega
  rw [← edgeBeta_image_equivalence Subtype.val Subtype.val_injective A' B', hA,hB]
  unfold edgeBeta
  have h := contract_bridge_costs A B hxy hm hf
  rw [finset_sdiff_instances _ (Classical.decEq (Sym2 V))
      (contractEdges x y f A) (contractEdges x y f B),
      finset_sdiff_instances _ (Classical.decEq (Sym2 V)) A B]
  exact h

private theorem projected_path_card [Fintype V] {S : SimpleGraph V} {z : V} {p : List V}
    (hp : IsHamPath S p) (hn : 3 ≤ Fintype.card {v : V // v ≠ z}) :
    (pathEdgeFinset (contractOrder z p)).card + 1 = (pathEdgeFinset p).card := by
  have hq := contract_deg2 S z p hp
  rw [contract_path_card hq.1, contract_path_card hp.1, hq.length_eq, hp.length_eq]
  have h := separator_card z
  omega

/-- Contraction of a degree-two separator transports all five certificate
constructors. The shortcut is allowed to be present in the ambient support. -/
theorem contract_localCertificate [Fintype V] {S : SimpleGraph V} {z a b : V}
    (haz : z ≠ a) (hbz : z ≠ b) (hab : a ≠ b)
    (hdeg : ∀ x, S.Adj z x → x = a ∨ x = b)
    (hn : 3 ≤ Fintype.card {v : V // v ≠ z})
    {H C : List V} {k : Nat} (hH : IsHamCycle S H) (hC : IsHamCycle S C)
    (cert : LocalCertificate S H C k) :
    LocalCertificate (contractedSupport S z) (contractOrder z H) (contractOrder z C) k := by
  have pathE {p : List V} (hp : IsHamPath S p) := by
    have hlen := hp.length_eq
    have hc := separator_card z
    exact contract_path_edges hab hdeg hp (by omega)
  have cycleE {p : List V} (hp : IsHamCycle S p) := contract_cycle_edges hab hdeg hp hn
  have pathCost {p q : List V} (hp : IsHamPath S p) (hq : IsHamPath S q) :=
    contraction_bound_from_projection haz hbz hab (pathE hp) (pathE hq) (projected_path_card hp hn)
  have endCost {p c : List V} (hp : IsHamPath S p) (hc : IsHamCycle S c) :=
    contraction_bound_from_projection haz hbz hab (pathE hp) (cycleE hc) (projected_path_card hp hn)
  have cycleCost {p q : List V} (hp : IsHamCycle S p) (hq : IsHamCycle S q) :
      edgeBeta (cycleEdgeFinset (contractOrder z p)) (cycleEdgeFinset (contractOrder z q)) ≤
        edgeBeta (cycleEdgeFinset p) (cycleEdgeFinset q) := by
    apply contraction_bound_from_projection haz hbz hab (cycleE hp) (cycleE hq)
    rw [contract_cycle_card (contract_hamCycle hp hn), contract_cycle_card hp]
    exact separator_card z
  have pathEq {p q : List {v : V // v ≠ z}} (he : SameHamPath p q) :
      pathEdgeFinset q = pathEdgeFinset p := by
    rcases he with rfl | rfl
    · rfl
    · exact pathEdgeFinset_reverse _
  cases cert with
  | routeClosure hstart hr hK hfinish hcost =>
    obtain ⟨P,Q,hp,hq,hr'⟩ := contract_backbite_reach hdeg hstart.1 hr
    exact .routeClosure ((contract_isOpening hab hdeg hH hstart hn).of_sameHamPath hp) hr'
      (contract_hamCycle hK hn) ((contract_isOpening hab hdeg hK hfinish hn).of_sameHamPath hq)
      ((cycleCost hK hC).trans_lt hcost)
  | reverseClosure hstart hr hK hfinish hcost =>
    obtain ⟨P,Q,hp,hq,hr'⟩ := contract_backbite_reach hdeg hstart.1 hr
    exact .reverseClosure ((contract_isOpening hab hdeg hC hstart hn).of_sameHamPath hp) hr'
      (contract_hamCycle hK hn) ((contract_isOpening hab hdeg hK hfinish hn).of_sameHamPath hq)
      ((cycleCost hK hH).trans_lt hcost)
  | routeCost hstart hr hk hcost =>
    obtain ⟨P,Q,hp,hq,hr'⟩ := contract_backbite_reach hdeg hstart.1 hr
    refine .routeCost ((contract_isOpening hab hdeg hH hstart hn).of_sameHamPath hp) hr' hk ?_
    rw [pathEq hq]
    exact (endCost (hr.preserves_isHamPath hstart.1) hC).trans hcost
  | reverseCost hstart hr hk hcost =>
    obtain ⟨P,Q,hp,hq,hr'⟩ := contract_backbite_reach hdeg hstart.1 hr
    refine .reverseCost ((contract_isOpening hab hdeg hC hstart hn).of_sameHamPath hp) hr' hk ?_
    rw [pathEq hq]
    exact (endCost (hr.preserves_isHamPath hstart.1) hH).trans hcost
  | bridge A tail hA paths hk first jumps last =>
    let L := A :: tail
    have hall (p : List V) (hp : p ∈ L) : IsHamPath S p :=
      (List.mem_cons.mp hp).elim (fun h => h.symm ▸ hA) (paths p)
    refine .bridge (contractOrder z A) (tail.map (contractOrder z))
      (contract_deg2 S z A hA) ?_ hk ((endCost hA hH).trans first) ?_ ?_
    · intro B hB
      obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hB
      exact contract_deg2 S z p (paths p hm)
    · change (L.map (contractOrder z)).IsChain _
      rw [List.isChain_iff_getElem] at jumps ⊢
      intro i hi
      have hi' : i+1 < L.length := by simpa only [List.length_map] using hi
      rw [List.getElem_map,List.getElem_map]
      exact (pathCost (hall _ (List.getElem_mem (by omega))) (hall _ (List.getElem_mem hi'))).trans
        (jumps i hi')
    · change edgeBeta (pathEdgeFinset ((L.map (contractOrder z)).getLast (by simp [L]))) _ ≤ _
      rw [List.getLast_map]
      exact (endCost (hall _ (List.getLast_mem _)) hC).trans last

theorem IsHamCycle.map_of_adj {W : Type*} [Fintype V] [Fintype W]
    {S : SimpleGraph V} {T : SimpleGraph W} (e : V ≃ W)
    (hAdj : ∀ ⦃x y⦄, S.Adj x y → T.Adj (e x) (e y))
    {p : List V} (h : IsHamCycle S p) : IsHamCycle T (p.map e) := by
  have hp : IsHamPath T (p.map e) :=
    isHamPath_map_equiv e ⟨h.1.1,h.1.2.1,h.1.2.2.imp (fun _ _ ha => hAdj ha)⟩
  obtain ⟨h0,hclose⟩ := h.2.2
  refine ⟨hp, by simpa only [List.length_map] using h.2.1,
    by simpa only [List.length_map] using h0, ?_⟩
  simp only [List.length_map,List.getElem_map]
  exact hAdj hclose

/-- Relabel an entire certificate and optionally add ambient edges.
The same equivalence is used for the cycles and every witness path. -/
theorem LocalCertificate.map_of_adj {W : Type*} [Fintype V] [Fintype W]
    {S : SimpleGraph V} {T : SimpleGraph W} (e : V ≃ W)
    (hAdj : ∀ ⦃x y⦄, S.Adj x y → T.Adj (e x) (e y))
    {H C : List V} {k : Nat} (hH : IsHamCycle S H) (hC : IsHamCycle S C)
    (cert : LocalCertificate S H C k) :
    LocalCertificate T (H.map e) (C.map e) k := by
  have hle : S ≤ comapGraph e T := by intro x y h; exact hAdj h
  have hp {p : List V} (h : IsHamPath S p) : IsHamPath T (p.map e) :=
    isHamPath_map_equiv e ⟨h.1,h.2.1,h.2.2.imp (fun _ _ ha => hAdj ha)⟩
  have hc {p : List V} (h : IsHamCycle S p) : IsHamCycle T (p.map e) :=
    h.map_of_adj e (fun {_ _} ha => hAdj ha)
  have hcE {p : List V} (h : IsHamCycle S p) :=
    cycle_edges_map_labels e (show 2 ≤ p.length by have := h.2.1; omega)
  have ho {p c : List V} (hc' : IsHamCycle S c) (h : IsOpening S p c) :
      IsOpening T (p.map e) (c.map e) := by
    obtain ⟨h0,hclose⟩ := h.2
    refine ⟨hp h.1,by simpa only [List.length_map] using h0,?_⟩
    simp only [List.length_map,List.getElem_map,path_edges_map_labels,hcE hc']
    rw [← hclose,Finset.image_insert,Sym2.map_mk]
  have hr {p q : List V} (h : BackbiteReach S p q) : BackbiteReach T (p.map e) (q.map e) :=
    (backbiteReach_mono hle h).map_equiv e
  have cost (A B : Finset (Sym2 V)) := edgeBeta_image_equivalence e e.injective A B
  cases cert with
  | routeClosure start reach cycle finish bound =>
    refine .routeClosure (ho hH start) (hr reach) (hc cycle) (ho cycle finish) ?_
    rwa [hcE cycle,hcE hC,cost]
  | reverseClosure start reach cycle finish bound =>
    refine .reverseClosure (ho hC start) (hr reach) (hc cycle) (ho cycle finish) ?_
    rwa [hcE cycle,hcE hH,cost]
  | routeCost start reach hk bound =>
    refine .routeCost (ho hH start) (hr reach) hk ?_
    rwa [path_edges_map_labels,hcE hC,cost]
  | reverseCost start reach hk bound =>
    refine .reverseCost (ho hC start) (hr reach) hk ?_
    rwa [path_edges_map_labels,hcE hH,cost]
  | bridge A tail hA paths hk first jumps last =>
    refine .bridge (A.map e) (tail.map (List.map e)) (hp hA) ?_ hk ?_ ?_ ?_
    · intro p hm
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      exact hp (paths q hq)
    · rwa [path_edges_map_labels,hcE hH,cost]
    · change ((A :: tail).map (List.map e)).IsChain _
      rw [List.isChain_iff_getElem] at jumps ⊢
      intro i hi
      have hi' : i+1 < (A :: tail).length := by simpa only [List.length_map] using hi
      rw [List.getElem_map,List.getElem_map,path_edges_map_labels,path_edges_map_labels,cost]
      exact jumps i hi'
    · change edgeBeta (pathEdgeFinset (((A :: tail).map (List.map e)).getLast (by simp))) _ ≤ _
      rwa [List.getLast_map,path_edges_map_labels,hcE hC,cost]

end
end Kazazi

#print axioms Kazazi.LocalCertificate.map_of_adj

#print axioms Kazazi.contract_localCertificate

#print axioms Kazazi.contract_cycle_edges

#print axioms Kazazi.contract_isOpening

#print axioms Kazazi.contract_path_edges

#print axioms Kazazi.contract_hamCycle
#print axioms Kazazi.cycle_edges_map_labels
#print axioms Kazazi.IsHamCycle.map_of_adj

#print axioms Kazazi.lift_localCertificate_subdivide
#print axioms Kazazi.cycle_contains_degree_two_edge

#print axioms Kazazi.exists_uniform_subdivided_path

#print axioms Kazazi.lift_bridge_paths_subdivide

#print axioms Kazazi.lift_opening_route_subdivide

#print axioms Kazazi.subdivided_path_fiber

#print axioms Kazazi.lift_backbiteStep_subdivide

#print axioms Kazazi.lift_backbiteReach_subdivide

#print axioms Kazazi.exists_lift_leftBackbiteStep_subdivide

#print axioms Kazazi.lift_subdivided_rotate_at_some

#print axioms Kazazi.exists_subdivided_cycle

#print axioms Kazazi.subdivideCycle

#print axioms Kazazi.subdivideCycle_spec

#print axioms Kazazi.lift_isOpening_subdivide

#print axioms Kazazi.subdividedCycleEdges

#print axioms Kazazi.subdivided_cycle_edges_of_projection

#print axioms Kazazi.contract_deg2
#print axioms Kazazi.contract_cycle_away_from_separator
#print axioms Kazazi.contract_step_surviving_pivot
#print axioms Kazazi.contract_step_opposite_pivot
#print axioms Kazazi.contract_step_active_separator
#print axioms Kazazi.contract_left_step
#print axioms Kazazi.contract_backbite_step
#print axioms Kazazi.contract_backbite_reach
#print axioms Kazazi.subdivide_attach
#print axioms Kazazi.omitted_subdivision_edge_at_endpoint
#print axioms Kazazi.subdivision_flip_attachment
#print axioms Kazazi.lift_backbite_reach
#print axioms Kazazi.transport_cost_of_overlap
#print axioms Kazazi.contract_bridge_costs
#print axioms Kazazi.lift_bridge_costs
#print axioms Kazazi.subdivide_preserves_cycle_beta
#print axioms Kazazi.transport_route_and_bridge_across_gaps
#print axioms Kazazi.subdivide_insert_between
#print axioms Kazazi.exists_subdivided_path
#print axioms Kazazi.lift_isOpening_subdivide_closing
#print axioms Kazazi.lift_isOpening_subdivide_internal
#print axioms Kazazi.subdivide_step_with_tail_attachment
#print axioms Kazazi.subdivide_step_inserting_from_left

