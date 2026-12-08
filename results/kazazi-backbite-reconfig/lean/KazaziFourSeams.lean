import KazaziFourWords
import KazaziFourNormalization
import Mathlib.Data.Nat.Bitwise

namespace Kazazi.FourSwitch

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H C : List V}

def readBlock (d : BlockDecomp G H C 4) (z : V) (t : Nat) :=
  d.ordinalExpand z (decodeSlot t)

private theorem decode_slot (m t : Nat) :
    decodeSlot (slot m t) = (t/2,(t%2 == 1) && !m.testBit (t/2)) := by
  unfold slot decodeSlot
  split <;> simp_all

private theorem toggle (t : Nat) : decodeSlot (t ^^^ 1) = (t/2,!(t%2 == 1)) := by
  rcases Nat.even_or_odd t with h | h
  · rw [Nat.xor_one_of_even h]
    have he := Nat.even_iff.mp h
    simp [decodeSlot,he,show (t+1)%2=1 by omega,show (t+1)/2=t/2 by omega]
  · rw [Nat.xor_one_of_odd h]
    have he := Nat.odd_iff.mp h
    simp [decodeSlot,he,show (t-1)%2=0 by omega,show (t-1)/2=t/2 by omega]

private theorem decode_tail (m t : Nat) :
    decodeSlot (slot m (t ^^^ 1)) = (t/2,!(t%2 == 1) && !m.testBit (t/2)) := by
  have h := toggle t
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  rw [decode_slot]
  change (t ^^^ 1)/2 = t/2 at h₁
  change ((t ^^^ 1)%2 == 1) = !(t%2 == 1) at h₂
  rw [h₁,h₂]

private theorem end_of_list {A : Type*} {p : List A} {a b : A} (hh : p.head? = some a)
    (ht : p.getLast? = some b) (hl : 2 ≤ p.length) : s(b,a) ∈ cycleEdgeFinset p := by
  classical
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hh
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at ht
  rw [← hh,← ht,cycleEdgeFinset_eq_insert_pathEdgeFinset hl]
  exact Finset.mem_insert_self _ _

/-- Each cyclic seam of the signed word is the closing edge after rotating
to the following block. This also covers two names for one singleton. -/
theorem seams_mem_of_order (d : BlockDecomp G H C 4) (z : V) {m : Nat}
    (hm : ∀ i : Fin 4, m.testBit i = decide ((d.blockAt i).length = 1))
    (w : List Nat) (hlen : 2 ≤ (w.flatMap (readBlock d z)).length)
    (hC : cycleEdgeFinset (w.flatMap (readBlock d z)) = cycleEdgeFinset C) :
    ∀ e ∈ seams m w,
      s(d.ordinalVertex z (decode e).1,d.ordinalVertex z (decode e).2) ∈ cycleEdgeFinset C := by
  classical
  intro e he
  obtain ⟨i,hi,hval⟩ := List.mem_iff_getElem.mp he
  have hwi : i < w.length := by simpa [seams] using hi
  let j := (i+1)%w.length
  have hj : j < w.length := Nat.mod_lt _ (by omega)
  let R := w.rotate (i+1)
  have hhead : R.head? = some w[j] := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp [R]; omega)]
    simp [R,List.getElem_rotate,j]
  have hlast : R.getLast? = some w[i] := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by simp [R]; omega)]
    simp only [R,List.length_rotate,List.getElem_rotate,Option.some.injEq]
    congr 1
    rw [show w.length-1+(i+1) = i+w.length by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hwi]
  let U := d.ordinalVertex z (decodeSlot (slot m (w[i] ^^^ 1)))
  let W := d.ordinalVertex z (decodeSlot (slot m w[j]))
  have hp : (readBlock d z w[j]).head? = some W := by
    simpa only [W,decode_slot,readBlock,decodeSlot] using d.signed_head z hm (w[j]/2) (w[j]%2 == 1)
  have ht : (readBlock d z w[i]).getLast? = some U := by
    simpa only [U,decode_tail,readBlock,decodeSlot] using d.signed_last z hm (w[i]/2) (w[i]%2 == 1)
  obtain ⟨en,ex⟩ := flatMap_endpoints hhead hlast hp ht
  have rot := ordinal_flatMap_rotate (readBlock d z) w (i+1)
  change R.flatMap (readBlock d z) = _ at rot
  have len : 2 ≤ (R.flatMap (readBlock d z)).length := by simpa [rot] using hlen
  have mem := end_of_list en ex len
  rw [rot,cycleEdgeFinset_rotate,hC] at mem
  have key : pair (slot m (w[i] ^^^ 1)) (slot m w[j]) = e := by
    simpa [seams,List.getElem_zip,List.getElem_rotate,j] using hval
  rw [← key]
  by_cases le : slot m (w[i] ^^^ 1) ≤ slot m w[j]
  · simpa [decode,pair,min_eq_left le,max_eq_right le,U,W] using mem
  · have le' := le_of_not_ge le
    simpa [decode,pair,min_eq_right le',max_eq_left le',U,W,Sym2.eq_swap] using mem

def encode (order : List Nat) (bits : Nat) : List Nat :=
  order.map fun i => 2*i + (bits.testBit i).toNat

/-- Canonicalize the rotation and the direction before indexing the Rust table. -/
def canonical (w : List Nat) : List Nat :=
  let start := w.rotate (w.findIdx (fun t => t/2 == 0))
  if (start.headD 0)%2 = 0 then start else
    let rev := start.reverse.map (fun t => t ^^^ 1)
    rev.rotate (rev.findIdx (fun t => t/2 == 0))

def rawCode (w : List Nat) : Nat × Nat :=
  let t := (canonical w).tail
  (permutations.idxOf (t.map (·/2)), (t[0]!)%2 + 2*((t[1]!)%2) + 4*((t[2]!)%2))

def allOrders := ([0,1,2,3] : List Nat).permutations'

private theorem raw_codes : allOrders.all (fun o => (List.range 16).all (fun bits =>
    let u := encode o bits
    let code := rawCode u
    decide (code.1 < 6 ∧ code.2 < 8 ∧ word code.1 code.2 = canonical u))) = true := by rfl

private theorem raw_keys (m : Fin 16) : allOrders.all (fun o => (List.range 16).all (fun bits =>
    let u := encode o bits
    decide (physicalKey m u = physicalKey m (canonical u)))) = true := by
  fin_cases m <;> rfl

theorem canonical_key {o : List Nat} (ho : o.Perm [0,1,2,3]) (s m : Fin 16) :
    let u := encode o s
    let code := rawCode u
    code.1 < 6 ∧ code.2 < 8 ∧ physicalKey m u = physicalKey m (word code.1 code.2) := by
  have hmem : o ∈ allOrders := List.mem_permutations'.mpr ho
  have c := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp raw_codes _ hmem) _
    (List.mem_range.mpr s.isLt))
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (raw_keys m) _ hmem) _
    (List.mem_range.mpr s.isLt))
  exact ⟨c.1,c.2.1,c.2.2.symm ▸ h⟩

theorem four_bits (b : Fin 4 → Bool) : ∃ m : Fin 16, ∀ i : Fin 4, m.val.testBit i = b i := by
  let bits := (b 0).toNat + 2*(b 1).toNat + 4*(b 2).toNat + 8*(b 3).toNat
  have bound : bits < 16 := by
    dsimp [bits]
    cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> decide
  refine ⟨⟨bits,bound⟩,?_⟩
  intro i
  fin_cases i <;> dsimp [bits] <;>
    cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> rfl

/-- Both masks and all four slots are recovered from physical cycles. -/
theorem exists_physical_seam_key (d : BlockDecomp G H C 4) (hH : IsHamCycle G H)
    (hC : IsHamCycle G C) (z : V) :
    ∃ (m : Fin 16) (o : Fin 6) (s : Fin 8),
      (∀ i : Fin 4, m.val.testBit i = decide ((d.blockAt i).length = 1)) ∧
      ∀ e ∈ seams m (word o s),
        s(d.ordinalVertex z (decode e).1,d.ordinalVertex z (decode e).2) ∈ cycleEdgeFinset C := by
  obtain ⟨m,hm⟩ := four_bits (fun i => decide ((d.blockAt i).length = 1))
  have beta := d.beta_eq hH
  have other : edgeBeta (cycleEdgeFinset C) (cycleEdgeFinset H) = 4 :=
    (blue_edges_count hH hC).trans beta
  obtain ⟨c⟩ := exists_blockDecomp (C := H) hC (by omega)
  let c' : BlockDecomp G C H 4 := other ▸ c
  obtain ⟨ord,sign,hord,ho⟩ := exists_signed_block_order d hH c' hC
  obtain ⟨bits,hbits⟩ := four_bits sign
  let o := ord.map Fin.val
  have op : o.Perm [0,1,2,3] := by simpa [o] using hord.map Fin.val
  let u := encode o bits
  have hu : u.flatMap (readBlock d z) = C.rotate c'.start := by
    rw [← ho]
    simp only [u,o,encode,List.map_map,List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    have hi := hbits i
    change d.ordinalExpand z (decodeSlot (2*i.val+(bits.val.testBit i.val).toNat)) = _
    rw [hi]
    cases hb : sign i <;> simp [decodeSlot,d.signed_at z i,hb,Nat.mul_comm]
  obtain ⟨hi,hj,key⟩ := canonical_key op bits m
  let code := rawCode u
  refine ⟨m,⟨code.1,hi⟩,⟨code.2,hj⟩,hm,?_⟩
  intro e he
  have key' := congrArg Prod.snd key
  have hu' : e ∈ seams m u := by
    apply List.mem_toFinset.mp
    exact key'.symm ▸ List.mem_toFinset.mpr he
  exact seams_mem_of_order d z hm u (by rw [hu,List.length_rotate]; have := hC.2.1; omega)
    (by rw [hu,cycleEdgeFinset_rotate]) e hu'

end Kazazi.FourSwitch

#print axioms Kazazi.FourSwitch.canonical_key
#print axioms Kazazi.FourSwitch.exists_physical_seam_key

#print axioms Kazazi.FourSwitch.seams_mem_of_order
