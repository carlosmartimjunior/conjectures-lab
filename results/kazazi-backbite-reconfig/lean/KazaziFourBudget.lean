import KazaziTwoStar

namespace Kazazi.FourSwitch

open Classical
noncomputable section

variable {V I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V}

private theorem absent_bound (v : V) (holes : Finset V) (f : I ↪ V)
    (hv : v ∉ holes) (hn : ∀ x ∈ holes, ¬ G.Adj v x)
    (havoid : ∀ i, f i ≠ v ∧ f i ∉ holes) :
    (Finset.univ.filter fun i => ¬ G.Adj v (f i)).card + holes.card + G.degree v + 1 ≤
      Fintype.card V := by
  let bad := (Finset.univ.filter fun i => ¬ G.Adj v (f i)).map f
  let nb := G.neighborFinset v
  have hd : Disjoint bad holes := by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact (havoid i).2
  have hd' : Disjoint (bad ∪ holes) nb := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have ha : G.Adj v x := (SimpleGraph.mem_neighborFinset _ _ _).mp hx'
    rcases Finset.mem_union.mp hx with hb | hh
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hb
      exact (Finset.mem_filter.mp hi).2 ha
    · exact hn x hh ha
  have sub : (bad ∪ holes) ∪ nb ⊆ Finset.univ.erase v := by
    intro x hx
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
        exact (havoid i).1 hi
      · exact hv h
    · exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
  have hc := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hd',Finset.card_union_of_disjoint hd,Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ] at hc
  have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change _ + _ + (G.neighborFinset v).card ≤ _ at hc
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
  omega

/-- The two-center bound on the whole four-block family. Each center's
seven forbidden neighbors and the center itself are outside its variable
list. Injectivity is required separately on each side, so the same physical
leaf on opposite sides does not introduce a spurious collision. -/
theorem square_surviving_pairs (dirac : IsDirac G) (s t : V)
    (hs ht : Finset V) (f g : I ↪ V) (num : Fintype.card I + 12 = Fintype.card V)
    (cs : hs.card = 7) (ct : ht.card = 7) (ns : s ∉ hs) (nt : t ∉ ht)
    (as_ : ∀ x ∈ hs, ¬ G.Adj s x) (at_ : ∀ x ∈ ht, ¬ G.Adj t x)
    (df : ∀ i, f i ≠ s ∧ f i ∉ hs) (dg : ∀ i, g i ≠ t ∧ g i ∉ ht) :
    4 + Fintype.card V % 2 ≤
      (Finset.univ.filter fun i => G.Adj s (f i) ∧ G.Adj t (g i)).card := by
  have bs := absent_bound s hs f ns as_ df
  have bt := absent_bound t ht g nt at_ dg
  let a := Finset.univ.filter fun i => ¬ G.Adj s (f i)
  let b := Finset.univ.filter fun i => ¬ G.Adj t (g i)
  have split : (Finset.univ.filter fun i => G.Adj s (f i) ∧ G.Adj t (g i)) =
      Finset.univ \ (a ∪ b) := by ext i; simp [a,b]
  have sub : a ∪ b ⊆ Finset.univ := Finset.subset_univ _
  have count := Finset.card_sdiff_add_card_eq_card sub
  have hu := Finset.card_union_le a b
  rw [Finset.card_univ,← split] at count
  change a.card + _ + _ + 1 ≤ _ at bs
  change b.card + _ + _ + 1 ≤ _ at bt
  have ds := dirac s
  have dt := dirac t
  omega

theorem exists_neighbor_outside_three (dirac : IsDirac G) (z : V)
    (excluded : Finset V) (hc : excluded.card ≤ 3) (hz : z ∈ excluded)
    (hn : 5 ≤ Fintype.card V) : ∃ x ∉ excluded, G.Adj z x := by
  by_contra! h
  have sub : G.neighborFinset z ⊆ excluded.erase z := by
    intro x hx
    have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ha).symm,by_contra fun he => h x he ha⟩
  have hh := Finset.card_le_card sub
  rw [SimpleGraph.card_neighborFinset_eq_degree,Finset.card_erase_of_mem hz] at hh
  have := dirac z
  omega

end
end Kazazi.FourSwitch

#print axioms Kazazi.FourSwitch.square_surviving_pairs
#print axioms Kazazi.FourSwitch.exists_neighbor_outside_three
