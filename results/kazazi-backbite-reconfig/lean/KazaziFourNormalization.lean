import KazaziBlocks
import Mathlib.Data.List.Sort

namespace Kazazi.FourSwitch

open Classical
noncomputable section

private def consecutive (a b : Nat) := a+1 = b ∨ b+1 = a

private theorem no_uturn {a b : Nat} {rest : List Nat} (first : a+1 = b)
    (nd : (a::b::rest).Nodup) (hc : (a::b::rest).IsChain consecutive) :
    (a::b::rest).IsChain (fun x y => x+1 = y) := by
  induction rest generalizing a b with
  | nil => simpa using first
  | cons c rest ih =>
    obtain ⟨_,tail⟩ := List.isChain_cons_cons.mp hc
    have neq : a ≠ c := by have h := (List.nodup_cons.mp nd).1; aesop
    obtain h | h := (List.isChain_cons_cons.mp tail).1
    · exact List.isChain_cons_cons.mpr ⟨first,ih h (List.nodup_cons.mp nd).2 tail⟩
    · omega

private theorem directed_or_reverse (xs : List Nat) (nd : xs.Nodup) (hc : xs.IsChain consecutive) :
    xs.IsChain (fun x y => x+1 = y) ∨ xs.reverse.IsChain (fun x y => x+1 = y) := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b rest =>
      obtain h | h := (List.isChain_cons_cons.mp hc).1
      · exact Or.inl (no_uturn h nd hc)
      · right
        rw [List.isChain_reverse]
        suffices aux : ∀ {a b : Nat} {rest : List Nat}, b+1 = a →
            (a::b::rest).Nodup → (a::b::rest).IsChain consecutive →
            (a::b::rest).IsChain (fun x y => y+1=x) from aux h nd hc
        intro a b rest
        induction rest generalizing a b with
        | nil => intro first _ _; simpa using first
        | cons c rest ih =>
          intro first hn ch
          obtain ⟨_,tail⟩ := List.isChain_cons_cons.mp ch
          have neq : a ≠ c := by have hh := (List.nodup_cons.mp hn).1; aesop
          obtain h | h := (List.isChain_cons_cons.mp tail).1
          · omega
          · exact List.isChain_cons_cons.mpr ⟨first,ih h (List.nodup_cons.mp hn).2 tail⟩

private theorem run_eq_range (xs : List Nat) (hc : xs.IsChain (fun a b => a+1=b)) :
    xs = List.range' (xs.headD 0) xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hab,ht⟩ := List.isChain_cons_cons.mp hc
      change a :: b :: rest = List.range' a ((b :: rest).length + 1)
      rw [List.range'_succ,hab]
      exact congrArg (List.cons a) (ih ht)

/-- Every common block occupies a consecutive interval of indices of the
opened target, in one of the two orientations. The proof includes singletons. -/
theorem common_block_interval {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H C : List V} {k : Nat} (d : BlockDecomp G H C k) (hH : IsHamCycle G H)
    (c : BlockDecomp G C H k) (hC : IsHamCycle G C) {b : List V} (hb : b ∈ d.blocks) :
    let rank := fun x => (C.rotate c.start).idxOf x
    ∃ rev : Bool, let p := (if rev then b.reverse else b).map rank
                  p = List.range' (p.headD 0) p.length := by
  classical
  let P := C.rotate c.start
  let rank := fun x => P.idxOf x
  have hP := hC.rotate c.start
  have inj : Function.Injective rank := fun {x y} he => (List.idxOf_inj (hP.1.2.1 x)).mp he
  have nd := (d.partition hH).2.1 b hb
  have hsub : pathEdgeFinset b ⊆ cycleEdgeFinset H := by
    obtain ⟨xs,ys,he⟩ := List.append_of_mem hb
    have hin : b <:+: H.rotate d.start := by
      rw [← d.flatten_eq,he,List.flatten_append,List.flatten_cons]
      exact ⟨xs.flatten,ys.flatten,by simp [List.append_assoc]⟩
    intro e he
    obtain ⟨i,hi,ee⟩ := (mem_pathEdgeFinset_iff _ _).mp he
    have hchain := (hH.rotate d.start).1.2.2
    have hh := hH.rotate d.start
    have inner : (H.rotate d.start).IsChain (fun x y => s(x,y) ∈ cycleEdgeFinset H) := by
      rw [List.isChain_iff_getElem]
      intro j hj
      rw [← cycleEdgeFinset_rotate H d.start,cycleEdgeFinset_eq_insert_pathEdgeFinset
        (by have := hh.2.1; omega)]
      exact Finset.mem_insert_of_mem ((mem_pathEdgeFinset_iff _ _).mpr ⟨j,hj,rfl⟩)
    rw [ee]
    exact (List.isChain_iff_getElem.mp (inner.infix hin)) i hi
  have hc : (b.map rank).IsChain consecutive := by
    rw [List.isChain_map,List.isChain_iff_getElem]
    intro i hi
    let x := b[i]'(by omega)
    let y := b[i+1]'hi
    have hh : s(x,y) ∈ cycleEdgeFinset H := hsub ((mem_pathEdgeFinset_iff _ _).mpr ⟨i,hi,rfl⟩)
    have ht : s(x,y) ∈ cycleEdgeFinset C := (List.isChain_iff_getElem.mp (d.nonempty_common hb).2) i hi
    obtain ⟨hz,hz'⟩ := c.closing_red
    rw [← cycleEdgeFinset_rotate C c.start,cycleEdgeFinset_eq_insert_pathEdgeFinset
      (by have := hP.2.1; omega)] at ht
    have hp := (Finset.mem_insert.mp ht).resolve_left (fun he => hz' (he ▸ hh))
    obtain ⟨j,hj,he⟩ := (mem_pathEdgeFinset_iff _ _).mp hp
    change consecutive (rank x) (rank y)
    have h0 : rank ((C.rotate c.start)[j]'(by omega)) = j := hP.1.1.idxOf_getElem _ _
    have h1 : rank ((C.rotate c.start)[j+1]'hj) = j+1 := hP.1.1.idxOf_getElem _ _
    rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rw [hx,hy,h0,h1]
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases directed_or_reverse _ (nd.map inj) hc with yes | yes
  · exact ⟨false,run_eq_range _ yes⟩
  · refine ⟨true,run_eq_range _ ?_⟩
    simpa [List.map_reverse] using yes

/-- Reading the target from a blue cut orders the common blocks by the
first index of their intervals. Sorting cannot interleave two disjoint intervals. -/
theorem exists_signed_block_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H C : List V} {k : Nat} (d : BlockDecomp G H C k) (hH : IsHamCycle G H)
    (c : BlockDecomp G C H k) (hC : IsHamCycle G C) :
    ∃ (order : List (Fin k)) (sign : Fin k → Bool), order.Perm (List.finRange k) ∧
      order.flatMap (fun i => if sign i then (d.blockAt i).reverse else d.blockAt i) =
        C.rotate c.start := by
  classical
  let P := C.rotate c.start
  have hP := hC.rotate c.start
  let rank := fun x => P.idxOf x
  have inj : Function.Injective rank := fun {x y} he => (List.idxOf_inj (hP.1.2.1 x)).mp he
  have hn (i : Fin k) : d.blockAt i ≠ [] := (d.nonempty_common (List.get_mem _ _)).1
  have chooseSign (i : Fin k) := common_block_interval d hH c hC
    (b := d.blockAt i) (List.get_mem _ _)
  let sign (i : Fin k) := Classical.choose (chooseSign i)
  let B (i : Fin k) := if sign i then (d.blockAt i).reverse else d.blockAt i
  let X (i : Fin k) := (B i).map rank
  let start (i : Fin k) := (X i).headD 0
  have interval (i : Fin k) : X i = List.range' (start i) (X i).length :=
    Classical.choose_spec (chooseSign i)
  have pos (i : Fin k) : 0 < (X i).length := by
    have hi := List.length_pos_iff.mpr (hn i)
    simp only [X,B,List.length_map]
    split <;> simpa using hi
  let order := (List.finRange k).mergeSort (fun i j => decide (start i ≤ start j))
  have horder : order.Perm (List.finRange k) := List.mergeSort_perm _ _
  have base : (List.finRange k).flatMap d.blockAt = d.blocks.flatten := by
    rw [List.flatMap,← List.ofFn_eq_map]
    congr 1
    apply List.ext_getElem
    · simp [d.count]
    · intro i hi hj
      simp [List.getElem_ofFn,BlockDecomp.blockAt]
  have orient (i : Fin k) : (B i).Perm (d.blockAt i) := by
    dsimp [B]
    split
    · exact List.reverse_perm _
    · rfl
  have perm : (order.flatMap B).Perm P := by
    apply (horder.flatMap (fun i _ => orient i)).trans
    rw [base,d.flatten_eq]
    have hh := hH.rotate d.start
    exact (List.perm_ext_iff_of_nodup hh.1.1 hP.1.1).mpr fun x =>
      ⟨fun _ => hP.1.2.1 x,fun _ => hh.1.2.1 x⟩
  have hrank : P.map rank = List.range P.length := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i < P.length := by simpa only [List.length_map] using hi
      rw [List.getElem_map,List.getElem_range]
      exact hP.1.1.idxOf_getElem i hi'
  have perms : (order.flatMap X).Perm (List.range P.length) := by
    rw [← hrank]
    simpa only [X,List.map_flatMap] using perm.map rank
  have nd := perms.nodup_iff.mpr (List.nodup_range)
  have hd := (List.nodup_flatten.mp (show (order.map X).flatten.Nodup from nd)).2
  rw [List.pairwise_map] at hd
  have hs : order.Pairwise (fun i j => start i ≤ start j) := by
    apply (List.pairwise_mergeSort (le := fun i j : Fin k => decide (start i ≤ start j))
      (by simp; exact fun _ _ _ => Nat.le_trans)
      (by simp; exact fun i j => le_total (start i) (start j)) _).imp
    intro i j hij
    exact of_decide_eq_true hij
  have inc : (order.flatMap X).Pairwise (· ≤ ·) := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      rw [interval i]
      exact List.pairwise_le_range' _
    · apply (hs.and hd).imp
      intro i j hij x hx y hy
      have hstart : start j ∈ X j := by
        rw [interval j,List.mem_range']
        exact ⟨0,pos j,by simp⟩
      have notin := fun h => List.disjoint_left.mp hij.2 h hstart
      have sep : start i + (X i).length ≤ start j := by
        by_contra! h
        apply notin
        rw [interval i,List.mem_range']
        exact ⟨start j - start i,by omega,by have := hij.1; omega⟩
      rw [interval i,List.mem_range'] at hx
      rw [interval j,List.mem_range'] at hy
      obtain ⟨u,hu,hx⟩ := hx
      obtain ⟨v,_,hy⟩ := hy
      omega
  have eqn := perms.eq_of_pairwise' inc List.pairwise_le_range
  refine ⟨order,sign,horder,?_⟩
  apply (List.map_injective_iff.mpr inj)
  change (order.flatMap B).map rank = P.map rank
  simpa only [List.map_flatMap,hrank] using eqn

end
end Kazazi.FourSwitch

#print axioms Kazazi.FourSwitch.exists_signed_block_order

#print axioms Kazazi.FourSwitch.common_block_interval
