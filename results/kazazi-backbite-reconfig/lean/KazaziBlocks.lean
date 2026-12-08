import KazaziLocalBase
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.Rev

namespace Kazazi

open Classical
noncomputable section

variable {V W : Type*}

/-- The runs of a linear traversal. The only permitted split is at a
noncommon edge. Keeping a separate constructor for each junction makes the
unit blocks genuine one-vertex lists. -/
inductive CommonRuns (T : Finset (Sym2 V)) : List V → List (List V) → Prop
  | single (v : V) : CommonRuns T [v] [[v]]
  | extend {u v : V} {p b : List V} {rest : List (List V)}
      (hp : CommonRuns T (v :: p) ((v :: b) :: rest))
      (he : s(u,v) ∈ T) : CommonRuns T (u :: v :: p) ((u :: v :: b) :: rest)
  | split {u v : V} {p b : List V} {rest : List (List V)}
      (hp : CommonRuns T (v :: p) ((v :: b) :: rest))
      (he : s(u,v) ∉ T) : CommonRuns T (u :: v :: p) ([u] :: (v :: b) :: rest)

private theorem runs_exist (T : Finset (Sym2 V)) (v : V) (p : List V) :
    ∃ b rest, CommonRuns T (v :: p) ((v :: b) :: rest) := by
  induction p generalizing v with
  | nil => exact ⟨[], [], .single v⟩
  | cons u p ih =>
    obtain ⟨b, rest, hr⟩ := ih u
    by_cases h : s(v,u) ∈ T
    · exact ⟨u :: b, rest, .extend hr h⟩
    · exact ⟨[], (u :: b) :: rest, .split hr h⟩

private theorem runs_flatten {T : Finset (Sym2 V)} {p : List V} {bs : List (List V)}
    (h : CommonRuns T p bs) : bs.flatten = p := by
  induction h <;> simp_all

private theorem runs_common {T : Finset (Sym2 V)} {p : List V} {bs : List (List V)}
    (h : CommonRuns T p bs) :
    ∀ b ∈ bs, b ≠ [] ∧ b.IsChain (fun u v => s(u,v) ∈ T) := by
  induction h with
  | single v => simp
  | @extend u v p b rest h he ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨by simp, ?_⟩
      rw [List.isChain_cons_cons]
      exact ⟨he, (ih _ (by simp)).2⟩
    · exact ih x (List.mem_cons_of_mem _ hx)
  | split h he ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · exact ih x hx

private theorem path_cons_edges (u v : V) (p : List V) :
    pathEdgeFinset (u :: v :: p) = insert s(u,v) (pathEdgeFinset (v :: p)) := by
  rfl

private theorem runs_edges_subset {T : Finset (Sym2 V)} {p : List V} {bs : List (List V)}
    (h : CommonRuns T p bs) : ∀ b ∈ bs, pathEdgeFinset b ⊆ pathEdgeFinset p := by
  induction h with
  | single v => simp
  | @extend u v p b rest h he ih =>
    intro q hq
    rw [path_cons_edges]
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [path_cons_edges]
      exact Finset.insert_subset_insert (s(u,v)) (ih (v :: b) List.mem_cons_self)
    · exact (ih _ (List.mem_cons_of_mem _ hq)).trans (Finset.subset_insert _ _)
  | @split u v p b rest h he ih =>
    intro q hq
    rw [path_cons_edges]
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [pathEdgeFinset]
    · exact (ih _ hq).trans (Finset.subset_insert _ _)

private theorem path_edge_incident {p : List V} {u v : V}
    (he : s(u,v) ∈ pathEdgeFinset p) : u ∈ p := by
  obtain ⟨i, hi, hh⟩ := (mem_pathEdgeFinset_iff _ _).mp he
  have hm : u ∈ (s(p[i]'(by omega),p[i+1]'hi) : Sym2 V) := by
    rw [← hh]
    simp
  rw [Sym2.mem_iff] at hm
  rcases hm with h | h
  · exact h ▸ List.getElem_mem (l := p) (by omega : i < p.length)
  · exact h ▸ List.getElem_mem hi

private theorem runs_count {T : Finset (Sym2 V)} {p : List V} {bs : List (List V)}
    (h : CommonRuns T p bs) (hnd : p.Nodup) :
    bs.length = (pathEdgeFinset p \ T).card + 1 := by
  induction h with
  | single v =>
    have he : pathEdgeFinset [v] = ∅ := by
      ext e
      simp [mem_pathEdgeFinset_iff]
    simp [he]
  | @extend u v p b rest h he ih =>
    have heq : insert s(u,v) (pathEdgeFinset (v :: p)) \ T =
        pathEdgeFinset (v :: p) \ T := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      aesop
    rw [path_cons_edges, heq]
    exact ih (List.nodup_cons.mp hnd).2
  | @split u v p b rest h he ih =>
    have heq : insert s(u,v) (pathEdgeFinset (v :: p)) \ T =
        insert s(u,v) (pathEdgeFinset (v :: p) \ T) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      aesop
    have hf : s(u,v) ∉ pathEdgeFinset (v :: p) \ T := fun hm =>
      (List.nodup_cons.mp hnd).1 (path_edge_incident (Finset.mem_sdiff.mp hm).1)
    rw [path_cons_edges, heq, Finset.card_insert_of_notMem hf, ← ih (List.nodup_cons.mp hnd).2]
    simp [Nat.add_assoc]

/-- One linear presentation of a cyclic common-block decomposition. The
traversal begins immediately after a red edge, so no block wraps around it. -/
structure BlockDecomp [Fintype V] (G : SimpleGraph V) (H C : List V) (k : ℕ) where
  start : ℕ
  blocks : List (List V)
  runs : CommonRuns (cycleEdgeFinset C) (H.rotate start) blocks
  count : blocks.length = k
  closing_red : ∃ (hp : 0 < (H.rotate start).length),
    s((H.rotate start)[(H.rotate start).length-1]'(by omega),(H.rotate start)[0]'hp) ∉
      cycleEdgeFinset C

theorem exists_blockDecomp [Fintype V] {G : SimpleGraph V} {H C : List V}
    (hH : IsHamCycle G H) (hk : 2 ≤ edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) :
    Nonempty (BlockDecomp G H C (edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C))) := by
  let T := cycleEdgeFinset C
  have hred : 0 < (cycleEdgeFinset H \ T).card := by
    change 0 < edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hred
  obtain ⟨i, hi, rfl⟩ := (mem_cycleEdgeFinset_iff (by have := hH.2.1; omega) _).mp
    (Finset.mem_sdiff.mp he).1
  let P := H.rotate (i+1)
  have hlen : P.length = H.length := List.length_rotate _ _
  have hH3 := hH.2.1
  have hn : 2 ≤ P.length := by omega
  have hnext : P[0]'(by omega) = H[(i+1) % H.length]'(Nat.mod_lt _ (by omega)) := by
    simp [P, List.getElem_rotate]
  have hlast : P[P.length-1]'(by omega) = H[i] := by
    simp only [P, List.length_rotate, List.getElem_rotate]
    have heq : H.length - 1 + (i+1) = i + H.length := by omega
    simp [heq, Nat.mod_eq_of_lt hi]
  let bEdge := s(P[P.length-1]'(by omega),P[0]'(by omega))
  have hnot : bEdge ∉ T := by
    simpa only [bEdge, hlast, hnext] using (Finset.mem_sdiff.mp he).2
  have hND : P.Nodup := (hH.rotate (i+1)).1.1
  have hfresh : bEdge ∉ pathEdgeFinset P \ T := by
    intro hm
    obtain ⟨j,hj,hjEq⟩ := (mem_pathEdgeFinset_iff _ _).mp (Finset.mem_sdiff.mp hm).1
    rcases Sym2.eq_iff.mp hjEq with h | h
    · have := (List.Nodup.getElem_inj_iff hND).mp h.1
      omega
    · have := (List.Nodup.getElem_inj_iff hND).mp h.2
      have := (List.Nodup.getElem_inj_iff hND).mp h.1
      omega
  have hset : cycleEdgeFinset H \ T = insert bEdge (pathEdgeFinset P \ T) := by
    rw [← cycleEdgeFinset_rotate H (i+1)]
    change cycleEdgeFinset P \ T = _
    rw [cycleEdgeFinset_eq_insert_pathEdgeFinset hn]
    ext x
    change x ∈ insert bEdge (pathEdgeFinset P) \ T ↔ _
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    aesop
  have hex : ∃ bs, CommonRuns T P bs := by
    cases hP : P with
    | nil => simp [hP] at hn
    | cons v p =>
      obtain ⟨b, rest, rr⟩ := runs_exist T v p
      exact ⟨_, rr⟩
  obtain ⟨bs, hbs⟩ := hex
  have hp : 0 < P.length := by omega
  refine ⟨⟨i+1, bs, hbs, ?_, ⟨hp, hnot⟩⟩⟩
  have hcount := runs_count hbs hND
  change bs.length = (cycleEdgeFinset H \ T).card
  rw [hset, Finset.card_insert_of_notMem hfresh, hcount]

theorem BlockDecomp.flatten_eq [Fintype V] {G : SimpleGraph V} {H C : List V} {k : ℕ}
    (d : BlockDecomp G H C k) : d.blocks.flatten = H.rotate d.start :=
  runs_flatten d.runs

theorem BlockDecomp.nonempty_common [Fintype V] {G : SimpleGraph V} {H C : List V} {k : ℕ}
    (d : BlockDecomp G H C k) {b : List V} (hb : b ∈ d.blocks) :
    b ≠ [] ∧ b.IsChain (fun u v => s(u,v) ∈ cycleEdgeFinset C) :=
  runs_common d.runs b hb

theorem BlockDecomp.total_length [Fintype V] {G : SimpleGraph V} {H C : List V} {k : ℕ}
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) :
    (d.blocks.map List.length).sum = Fintype.card V := by
  rw [← List.length_flatten, d.flatten_eq, List.length_rotate, hH.1.length_eq]

theorem BlockDecomp.partition [Fintype V] {G : SimpleGraph V} {H C : List V} {k : ℕ}
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) :
    (∀ v : V, v ∈ d.blocks.flatten) ∧
      (∀ b ∈ d.blocks, b.Nodup) ∧ d.blocks.Pairwise List.Disjoint := by
  have hr := (hH.rotate d.start).1
  exact ⟨fun v => d.flatten_eq.symm ▸ hr.2.1 v,
    List.nodup_flatten.mp (d.flatten_eq.symm ▸ hr.1)⟩

/-- The ordered internal junctions between successive runs. -/
def blockJunctions : List (List V) → Finset (Sym2 V)
  | x :: y :: rest =>
    let tail := blockJunctions (y :: rest)
    match x.getLast?, y.head? with
    | some a, some b => insert s(a,b) tail
    | _, _ => tail
  | _ => ∅

private theorem runs_junctions {T : Finset (Sym2 V)} {p : List V} {bs : List (List V)}
    (h : CommonRuns T p bs) : blockJunctions bs = pathEdgeFinset p \ T := by
  induction h with
  | single v => simp [blockJunctions, pathEdgeFinset]
  | @extend u v p b rest h he ih =>
    have ht : blockJunctions ((u :: v :: b) :: rest) = blockJunctions ((v :: b) :: rest) := by
      cases rest <;> simp [blockJunctions]
    rw [ht, ih, path_cons_edges]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    aesop
  | @split u v p b rest h he ih =>
    simp only [blockJunctions, List.getLast?_singleton, List.head?_cons, path_cons_edges]
    rw [ih]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    aesop

theorem BlockDecomp.red_seams [Fintype V] {G : SimpleGraph V} {H C : List V} {k : ℕ}
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) :
    ∃ h0 : 0 < (H.rotate d.start).length,
      cycleEdgeFinset H \ cycleEdgeFinset C =
      insert s((H.rotate d.start)[(H.rotate d.start).length - 1]'(by omega),
        (H.rotate d.start)[0]'h0) (blockJunctions d.blocks) := by
  obtain ⟨h0, hh⟩ := d.closing_red
  refine ⟨h0, ?_⟩
  have hr := (hH.rotate d.start).2.1
  rw [← cycleEdgeFinset_rotate H d.start, cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega),
    runs_junctions d.runs]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  aesop

theorem BlockDecomp.beta_eq [Fintype V] {G : SimpleGraph V} {H C : List V} {k : ℕ}
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) :
    edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) = k := by
  obtain ⟨h0, he⟩ := d.red_seams hH
  let P := H.rotate d.start
  have hP := hH.rotate d.start
  have hlen : 3 ≤ P.length := hP.2.1
  have hf : s(P[P.length-1]'(by omega),P[0]'h0) ∉ pathEdgeFinset P \ cycleEdgeFinset C := by
    intro hm
    obtain ⟨j,hj,he⟩ := (mem_pathEdgeFinset_iff _ _).mp (Finset.mem_sdiff.mp hm).1
    rcases Sym2.eq_iff.mp he with h | h
    · have h₁ := (List.Nodup.getElem_inj_iff hP.1.1).mp h.1
      omega
    · have h₁ := (List.Nodup.getElem_inj_iff hP.1.1).mp h.1
      have h₂ := (List.Nodup.getElem_inj_iff hP.1.1).mp h.2
      omega
  rw [edgeBeta,he,runs_junctions d.runs,Finset.card_insert_of_notMem hf,
    ← runs_count d.runs hP.1.1, d.count]

/-- The complete neighborhood of an interior of a common block, with the
two common incidences supplied by the block traversal. -/
theorem common_interior_neighbors [Fintype V] {G : SimpleGraph V} {H C : List V}
    (hH : IsHamCycle G H) (hC : IsHamCycle G C) {a z b : V} (hab : a ≠ b)
    (ha : s(z,a) ∈ cycleEdgeFinset H ∩ cycleEdgeFinset C)
    (hb : s(z,b) ∈ cycleEdgeFinset H ∩ cycleEdgeFinset C) :
    (hamCycleGraph H).neighborFinset z = {a,b} ∧
      (hamCycleGraph C).neighborFinset z = {a,b} := by
  have hn {L : List V} (hL : IsHamCycle G L)
      (h₁ : s(z,a) ∈ cycleEdgeFinset L) (h₂ : s(z,b) ∈ cycleEdgeFinset L) :
      (hamCycleGraph L).neighborFinset z = {a,b} := by
    have hmem {v : V} (hv : s(z,v) ∈ cycleEdgeFinset L) :
        v ∈ (hamCycleGraph L).neighborFinset z := by
      rw [SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_edgeSet,
        ← SimpleGraph.mem_edgeFinset, hamCycleGraph_edgeFinset hL.1.1 hL.2.1]
      exact hv
    have hs : ({a,b} : Finset V) ⊆ (hamCycleGraph L).neighborFinset z := by
      simp [Finset.insert_subset_iff, hmem h₁, hmem h₂]
    symm
    apply Finset.eq_of_subset_of_card_le hs
    rw [SimpleGraph.card_neighborFinset_eq_degree, hL.toTwoFactor.2 z]
    simp [hab]
  exact ⟨hn hH (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1,
    hn hC (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2⟩

/-- At an interior with two distinct common neighbors there is no blue slot. -/
theorem common_interior_no_blue [Fintype V] {G : SimpleGraph V} {H C : List V}
    (hH : IsHamCycle G H) (hC : IsHamCycle G C) {a z b v : V} (hab : a ≠ b)
    (ha : s(z,a) ∈ cycleEdgeFinset H ∩ cycleEdgeFinset C)
    (hb : s(z,b) ∈ cycleEdgeFinset H ∩ cycleEdgeFinset C) :
    s(z,v) ∉ cycleEdgeFinset C \ cycleEdgeFinset H := by
  intro hv
  have hn := (common_interior_neighbors hH hC hab ha hb).2
  have hm : v ∈ ({a,b} : Finset V) := by
    rw [← hn, SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_edgeSet,
      ← SimpleGraph.mem_edgeFinset, hamCycleGraph_edgeFinset hC.1.1 hC.2.1]
    exact (Finset.mem_sdiff.mp hv).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp ha).1
  · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hb).1

theorem blue_edges_count [Fintype V] {G : SimpleGraph V} {H C : List V}
    (hH : IsHamCycle G H) (hC : IsHamCycle G C) :
    (cycleEdgeFinset C \ cycleEdgeFinset H).card =
      (cycleEdgeFinset H \ cycleEdgeFinset C).card := by
  apply (edgeBeta_symm ?_).symm
  rw [← hamCycleGraph_edgeFinset hH.1.1 hH.2.1, ← hamCycleGraph_edgeFinset hC.1.1 hC.2.1,
    hH.toTwoFactor.card_edgeFinset, hC.toTwoFactor.card_edgeFinset]

def BlockDecomp.singletonMask [Fintype V] {G : SimpleGraph V} {H C : List V} {k : ℕ}
    (d : BlockDecomp G H C k) : Finset (Fin k) :=
  Finset.univ.filter fun i => (d.blocks.get ⟨i.val, by rw [d.count]; exact i.isLt⟩).length = 1

theorem singleton_endpoints {p : List V} (hnd : p.Nodup) (hp : 0 < p.length) :
    p[0]'hp = p[p.length-1]'(by omega) ↔ p.length = 1 := by
  rw [List.Nodup.getElem_inj_iff hnd]
  omega

/-- An endpoint of every blue edge occurs at the first or last position of
one of the blocks. Applying this to the reversed edge treats its other end. -/
theorem BlockDecomp.blue_at_endpoint [Fintype V] {G : SimpleGraph V} {H C : List V} {k : ℕ}
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    {z v : V} (he : s(z,v) ∈ cycleEdgeFinset C \ cycleEdgeFinset H) :
    ∃ b ∈ d.blocks, b.head? = some z ∨ b.getLast? = some z := by
  obtain ⟨ba, hb, hz⟩ := List.mem_flatten.mp ((d.partition hH).1 z)
  obtain ⟨i, hi, hez⟩ := List.mem_iff_getElem.mp hz
  refine ⟨ba, hb, ?_⟩
  by_cases h₀ : i = 0
  · left
    subst i
    simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] using congrArg some hez
  by_cases hi' : i + 1 < ba.length
  · exfalso
    have hpred : i-1+1 = i := by omega
    have hnd := (d.partition hH).2.1 ba hb
    have hne : ba[i-1]'(by omega) ≠ ba[i+1]'hi' := fun hs =>
      (by omega : i-1 ≠ i+1) ((List.Nodup.getElem_inj_iff hnd).mp hs)
    have hp : pathEdgeFinset ba ⊆ cycleEdgeFinset H := by
      have hr := (hH.rotate d.start).2.1
      rw [← cycleEdgeFinset_rotate H d.start, cycleEdgeFinset_eq_insert_pathEdgeFinset (by omega)]
      exact (runs_edges_subset d.runs ba hb).trans (Finset.subset_insert _ _)
    have ha : s(ba[i-1]'(by omega),z) ∈ cycleEdgeFinset H ∩ cycleEdgeFinset C := by
      refine Finset.mem_inter.mpr ⟨hp ((mem_pathEdgeFinset_iff _ _).mpr ⟨i-1,by omega,?_⟩),?_⟩
      · simp [hpred,hez]
      · simpa only [hpred,hez] using
          (List.isChain_iff_getElem.mp (d.nonempty_common hb).2) (i-1) (by omega)
    have ht : s(z,ba[i+1]'hi') ∈ cycleEdgeFinset H ∩ cycleEdgeFinset C := by
      refine Finset.mem_inter.mpr ⟨hp ((mem_pathEdgeFinset_iff _ _).mpr ⟨i,hi',?_⟩),?_⟩
      · rw [hez]
      · simpa only [hez] using (List.isChain_iff_getElem.mp (d.nonempty_common hb).2) i hi'
    exact common_interior_no_blue hH hC hne (by rw [Sym2.eq_swap]; exact ha) ht he
  · right
    have hl : i = ba.length - 1 := by omega
    rw [List.getLast?_eq_getElem?]
    rw [← hl, List.getElem?_eq_getElem hi, hez]

theorem sameComponent_relabel [Fintype V] [Fintype W] (e : W ≃ V) (G : SimpleGraph V)
    {p q : List W} :
    SameComponent (comapGraph e G) p q ↔ SameComponent G (p.map e) (q.map e) := by
  refine ⟨SameComponent.map_equiv e, fun h => ?_⟩
  have he : comapGraph e.symm (comapGraph e G) = G := by
    ext x y
    simp [comapGraph]
  rw [← he] at h
  simpa [List.map_map, Function.comp_def] using (SameComponent.map_equiv e.symm h)

section BlockSymmetry

variable [Fintype V] {G : SimpleGraph V} {H C H' C' : List V} {k : ℕ}

omit [Fintype V] in
private theorem pathCardOfNodup {p : List V} (hp : p.Nodup) :
    (pathEdgeFinset p).card = p.length - 1 := by
  induction p with
  | nil => simp [pathEdgeFinset]
  | cons a tail ih =>
    cases tail with
    | nil => simp [pathEdgeFinset]
    | cons b r =>
      have hnt := (List.nodup_cons.mp hp).2
      have hn : s(a,b) ∉ pathEdgeFinset (b :: r) := fun he =>
        (List.nodup_cons.mp hp).1 (path_edge_incident he)
      rw [path_cons_edges, Finset.card_insert_of_notMem hn, ih hnt]
      simp

private theorem bridgeCost_symm {A B : List V} (ha : IsHamPath G A) (hb : IsHamPath G B) :
    edgeBeta (pathEdgeFinset A) (pathEdgeFinset B) =
      edgeBeta (pathEdgeFinset B) (pathEdgeFinset A) := by
  apply edgeBeta_symm
  rw [pathCardOfNodup ha.1, pathCardOfNodup hb.1, ha.length_eq, hb.length_eq]

theorem LocalCertificate.reverseTargets (cert : LocalCertificate G H C k) :
    LocalCertificate G C H k := by
  cases cert with
  | routeClosure h₀ hr hK hA hb => exact .reverseClosure h₀ hr hK hA hb
  | reverseClosure h₀ hr hK hA hb => exact .routeClosure h₀ hr hK hA hb
  | routeCost h₀ hr hk hb => exact .reverseCost h₀ hr hk hb
  | reverseCost h₀ hr hk hb => exact .routeCost h₀ hr hk hb
  | bridge A tail hA paths hk first jumps last =>
    let L := A :: tail
    have hall : ∀ X ∈ L, IsHamPath G X := by
      intro X hX
      cases List.mem_cons.mp hX with
      | inl he => exact he ▸ hA
      | inr he => exact paths X he
    have hz : L.reverse ≠ [] := by simp [L]
    have hrev : L.reverse.IsChain (fun X Y =>
        edgeBeta (pathEdgeFinset X) (pathEdgeFinset Y) ≤ k - 4) := by
      rw [List.isChain_reverse]
      rw [List.isChain_iff_getElem] at jumps ⊢
      intro i hi
      have his : i < L.length := by omega
      have ha := hall L[i] (List.getElem_mem his)
      have hb := hall L[i+1] (List.getElem_mem hi)
      rw [bridgeCost_symm hb ha]
      exact jumps i hi
    cases he : L.reverse with
    | nil => exact (hz he).elim
    | cons Z rest =>
      have hZ : IsHamPath G Z := hall Z (List.mem_reverse.mp (by simp [he]))
      have hEnd : (Z :: rest).getLast (by simp) = A := by
        have expr : (L.reverse).getLast hz = A := by simp [L]
        simpa only [he] using expr
      have hStart : Z = L.getLast (by simp [L]) := by
        have expr : L.reverse.head? = some (L.getLast (by simp [L])) := by
          simp [List.head?_reverse, List.getLast?_eq_some_getLast]
        simpa only [he, List.head?_cons, Option.some.injEq] using expr
      exact .bridge Z rest hZ
        (fun X hX => hall X (List.mem_reverse.mp (by simp [he, hX]))) hk
        (hStart.symm ▸ last) (he ▸ hrev) (hEnd.symm ▸ first)

/-- Rotation and reversal of either cycle preserve all certificate conditions
because openings and distances use the undirected edge set. -/
theorem LocalCertificate.of_cycle_edges (hH : cycleEdgeFinset H = cycleEdgeFinset H')
    (hC : cycleEdgeFinset C = cycleEdgeFinset C') (cert : LocalCertificate G H C k) :
    LocalCertificate G H' C' k := by
  have opening {X Y p : List V} (h : cycleEdgeFinset X = cycleEdgeFinset Y)
      (hp : IsOpening G p X) : IsOpening G p Y := by
    unfold IsOpening at *
    rwa [← h]
  cases cert with
  | routeClosure h₀ hr hK hA hb =>
    exact .routeClosure (opening hH h₀) hr hK hA (hC ▸ hb)
  | reverseClosure h₀ hr hK hA hb =>
    exact .reverseClosure (opening hC h₀) hr hK hA (hH ▸ hb)
  | routeCost h₀ hr hk hb =>
    exact .routeCost (opening hH h₀) hr hk (hC ▸ hb)
  | reverseCost h₀ hr hk hb =>
    exact .reverseCost (opening hC h₀) hr hk (hH ▸ hb)
  | bridge A tail hA paths hk first jumps last =>
    exact .bridge A tail hA paths hk (hH ▸ first) jumps (hC ▸ last)

def BlockDecomp.blockAt (d : BlockDecomp G H C k) (i : Fin k) : List V :=
  d.blocks.get ⟨i, by rw [d.count]; exact i.isLt⟩

/-- Coordinates of the same physical decomposition in a rotated frame, or
in a rotated frame read in the opposite direction. -/
def BlockDecomp.frame (d : BlockDecomp G H C k) (r : Fin k) (reverse : Bool)
    (i : Fin k) : List V :=
  if reverse then (d.blockAt (finCycle r (Fin.revPerm i))).reverse
  else d.blockAt (finCycle r i)

def blockSlot (block : List V) (right : Bool) : Option V :=
  if right then block.getLast? else block.head?

theorem BlockDecomp.frame_rotate (d : BlockDecomp G H C k) (r i : Fin k) :
    (d.frame r false i).length = (d.blockAt (finCycle r i)).length := rfl

theorem BlockDecomp.frame_reflect (d : BlockDecomp G H C k) (r i : Fin k)
    (side : Bool) :
    let j := finCycle r (Fin.revPerm i)
    (d.frame r true i).length = (d.blockAt j).length ∧
      blockSlot (d.frame r true i) side = blockSlot (d.blockAt j) (!side) := by
  cases side <;> simp [BlockDecomp.frame, blockSlot]

theorem BlockDecomp.frame_rotate_slot (d : BlockDecomp G H C k) (r i : Fin k)
    (side : Bool) :
    blockSlot (d.frame r false i) side = blockSlot (d.blockAt (finCycle r i)) side := rfl

theorem BlockDecomp.frame_order (d : BlockDecomp G H C k) (r : Fin k) (reverse : Bool) :
    (List.ofFn (d.frame r reverse)) =
      if reverse then (d.blocks.rotate r).reverse.map List.reverse else d.blocks.rotate r := by
  have hrot : List.ofFn (d.frame r false) = d.blocks.rotate r := by
    apply List.ext_getElem
    · simp [d.count]
    · intro i hi hj
      simp [BlockDecomp.frame, BlockDecomp.blockAt, List.getElem_rotate, d.count,
        Fin.val_add]
  cases reverse
  · exact hrot
  · change List.ofFn (d.frame r true) = (d.blocks.rotate r).reverse.map List.reverse
    rw [← hrot]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [BlockDecomp.frame, List.getElem_reverse, Fin.revPerm, Fin.rev]
      congr 2
      exact Fin.ext (by change k - (i+1) = k - 1 - i; omega)

theorem BlockDecomp.frame_cycle_edges (d : BlockDecomp G H C k) (r : Fin k) (reverse : Bool) :
    cycleEdgeFinset (List.ofFn (d.frame r reverse)).flatten = cycleEdgeFinset H := by
  let t := r.val % d.blocks.length
  have hrot : (d.blocks.rotate r).flatten = (H.rotate d.start).rotate (d.blocks.take t).flatten.length := by
    rw [List.rotate_eq_drop_append_take_mod, List.flatten_append]
    change (d.blocks.drop t).flatten ++ (d.blocks.take t).flatten =
      (H.rotate d.start).rotate (d.blocks.take t).flatten.length
    have h := congrArg List.flatten (List.take_append_drop t d.blocks)
    rw [List.flatten_append, d.flatten_eq] at h
    rw [← h]
    exact (List.rotate_append_length_eq _ _).symm
  rw [d.frame_order]
  cases reverse
  · simp only [Bool.false_eq_true, ite_false, hrot, cycleEdgeFinset_rotate]
  · change cycleEdgeFinset ((d.blocks.rotate r).reverse.map List.reverse).flatten = _
    rw [List.map_reverse, ← List.reverse_flatten, cycleEdgeFinset_reverse, hrot,
      cycleEdgeFinset_rotate, cycleEdgeFinset_rotate]

theorem BlockDecomp.certificate_of_frame (d : BlockDecomp G H C k) (r : Fin k)
    (reverse : Bool) (cert : LocalCertificate G (List.ofFn (d.frame r reverse)).flatten C k) :
    LocalCertificate G H C k :=
  cert.of_cycle_edges (d.frame_cycle_edges r reverse) rfl

theorem LocalCertificate.of_rotation_reverse
    (cert : LocalCertificate G (H.rotate r₁) (C.rotate r₂).reverse k) :
    LocalCertificate G H C k := by
  exact cert.of_cycle_edges (cycleEdgeFinset_rotate _ _)
    ((cycleEdgeFinset_reverse _).trans (cycleEdgeFinset_rotate _ _))

theorem exists_swapped_blockDecomp (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hk : 2 ≤ edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) :
    Nonempty (BlockDecomp G C H (edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C))) := by
  have hEq := blue_edges_count hH hC
  change edgeBeta (cycleEdgeFinset C) (cycleEdgeFinset H) =
    edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) at hEq
  rw [← hEq]
  exact exists_blockDecomp hC (hEq.symm ▸ hk)

end BlockSymmetry

end
end Kazazi

set_option pp.fullNames true
#print axioms Kazazi.BlockDecomp.flatten_eq
#print axioms Kazazi.exists_blockDecomp
#print axioms Kazazi.BlockDecomp.nonempty_common
#print axioms Kazazi.BlockDecomp.total_length
#print axioms Kazazi.BlockDecomp.partition
#print axioms Kazazi.BlockDecomp.red_seams
#print axioms Kazazi.BlockDecomp.beta_eq
#print axioms Kazazi.common_interior_neighbors
#print axioms Kazazi.common_interior_no_blue
#print axioms Kazazi.blue_edges_count
#print axioms Kazazi.singleton_endpoints
#print axioms Kazazi.BlockDecomp.blue_at_endpoint
#print axioms Kazazi.sameComponent_relabel
#print axioms Kazazi.LocalCertificate.reverseTargets
#print axioms Kazazi.LocalCertificate.of_cycle_edges
#print axioms Kazazi.BlockDecomp.blockAt
#print axioms Kazazi.BlockDecomp.frame
#print axioms Kazazi.blockSlot
#print axioms Kazazi.BlockDecomp.frame_rotate
#print axioms Kazazi.BlockDecomp.frame_reflect
#print axioms Kazazi.BlockDecomp.frame_rotate_slot
#print axioms Kazazi.BlockDecomp.frame_order
#print axioms Kazazi.BlockDecomp.frame_cycle_edges
#print axioms Kazazi.BlockDecomp.certificate_of_frame
#print axioms Kazazi.LocalCertificate.of_rotation_reverse
#print axioms Kazazi.exists_swapped_blockDecomp

