import KazaziClosure

/-!
# KazaziReconnect: Sharpened KPS Reconnection Under Exact Dirac (§4)

This module formalizes Section 4 of `review/MANUSCRITO.md` (Kleer–Patel–Stroh Lemma 3
sharpened to exact Dirac `δ(G) ≥ ⌈n / 2⌉` by including the `Y = ∅` parity-tight branch):
- `isCyclePerm_swap_merge`: universal lemma proving `Equiv.swap (ρ u₁) (ρ u₂) * ρ` is always
  an `IsCyclePerm` whenever `u₁, u₂` lie in distinct orbits of `ρ`.
- `reconnect_step`: given a spanning 2-factor `T` of a Dirac graph `G` with `2 ≤ numCycles T`
  and a target Hamiltonian cycle `C`, covers all 6 rows of §4 (`Y = ∅`, `y = ρ v`, `y = w`,
  `y = a ∨ y = ρ b`, `xy ⊂ P ∪ Q` via `exists_revArc`, and `xy ⊂ R` via two swap-merges)
  to produce a 2-factor `T'` with `numCycles T' < numCycles T`, `β(T, T') ≤ 3`, and
  `β(T', C) ≤ β(T, C)`.
- `reconnect_to_hamCycle`: strong induction on `numCycles T - 1` yielding a Hamiltonian cycle
  `J` (`IsHamCycle G J`) with `β(T, J) ≤ 3 * (numCycles T - 1)` and `β(J, C) ≤ β(T, C)`.
-/

namespace Kazazi

open Classical

section Reconnect

variable {V : Type*}

/-! ## 1. Universal Swap-Merge Validity Lemma -/

/-- Composing any `IsCyclePerm ρ` with `Equiv.swap (ρ u₁) (ρ u₂)` for vertices `u₁, u₂` in
DIFFERENT orbits of `ρ` ALWAYS yields an `IsCyclePerm`! -/
lemma isCyclePerm_swap_merge [Fintype V] {ρ : Equiv.Perm V} (hρ : IsCyclePerm ρ)
    {u₁ u₂ : V} (hdiff : ¬ SameOrbit ρ u₁ u₂) :
    IsCyclePerm (Equiv.swap (ρ u₁) (ρ u₂) * ρ) := by
  let τ := Equiv.swap (ρ u₁) (ρ u₂) * ρ
  have hne : u₁ ≠ u₂ := fun h => hdiff (h ▸ SameOrbit.refl ρ u₁)
  have hτ_u1 : τ u₁ = ρ u₂ := by simp [τ]
  have hτ_u2 : τ u₂ = ρ u₁ := by simp [τ]
  have hτ_other : ∀ x, x ≠ u₁ → x ≠ u₂ → τ x = ρ x := by
    intro x h1 h2
    simp only [τ, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (ρ.injective h)) (fun h => h2 (ρ.injective h))
  have hru2_ne_u1 : ρ u₂ ≠ u₁ := fun h => hdiff (SameOrbit.symm (h ▸ SameOrbit.step u₂))
  have hru1_ne_u2 : ρ u₁ ≠ u₂ := fun h => hdiff (h ▸ SameOrbit.step u₁)
  constructor
  · intro v
    by_cases h1 : v = u₁
    · subst h1; rw [hτ_u1]; exact hru2_ne_u1
    · by_cases h2 : v = u₂
      · subst h2; rw [hτ_u2]; exact hru1_ne_u2
      · rw [hτ_other v h1 h2]; exact hρ.1 v
  · intro v
    by_cases h1 : v = u₁
    · subst h1
      rw [hτ_u1, hτ_other (ρ u₂) hru2_ne_u1 (hρ.1 u₂)]
      intro h
      exact hdiff (SameOrbit.symm ((SameOrbit.step u₂).trans (h ▸ SameOrbit.step (ρ u₂))))
    · by_cases h2 : v = u₂
      · subst h2
        rw [hτ_u2, hτ_other (ρ u₁) (hρ.1 u₁) hru1_ne_u2]
        intro h
        exact hdiff ((SameOrbit.step u₁).trans (h ▸ SameOrbit.step (ρ u₁)))
      · rw [hτ_other v h1 h2]
        by_cases hr1 : ρ v = u₁
        · rw [hr1, hτ_u1]
          intro h
          have hv1 : SameOrbit ρ v u₁ := hr1 ▸ SameOrbit.step v
          have hu2v : SameOrbit ρ u₂ v := h ▸ SameOrbit.step u₂
          exact hdiff (hv1.symm.trans hu2v.symm)
        · by_cases hr2 : ρ v = u₂
          · rw [hr2, hτ_u2]
            intro h
            have hv2 : SameOrbit ρ v u₂ := hr2 ▸ SameOrbit.step v
            have hu1v : SameOrbit ρ u₁ v := h ▸ SameOrbit.step u₁
            exact hdiff (hu1v.trans hv2)
          · rw [hτ_other (ρ v) hr1 hr2]; exact hρ.2 v

/-! ## 2. Single Reconnection Step (`reconnect_step`, §4 Table Rows 1–6) -/

/-- **Sharpened KPS Reconnection Step (`review/MANUSCRITO.md`, §4):**
If `T` is a spanning 2-factor of a Dirac graph `G` with `2 ≤ numCycles T` and `C` is a
Hamiltonian cycle of `G`, then there exists a spanning 2-factor `T'` of `G` with:
- `numCycles T' < numCycles T`,
- `β(T, T') ≤ 3`, and
- `β(T', C) ≤ β(T, C)`. -/
theorem reconnect_step [Fintype V] {G T : SimpleGraph V} (hD : IsDirac G)
    {C : List V} (hC : IsHamCycle G C) (hT : IsTwoFactor G T)
    (h2 : 2 ≤ numCycles T) :
    ∃ T' : SimpleGraph V, IsTwoFactor G T' ∧
      numCycles T' < numCycles T ∧
      edgeBeta T.edgeFinset T'.edgeFinset ≤ 3 ∧
      edgeBeta T'.edgeFinset (cycleEdgeFinset C) ≤ edgeBeta T.edgeFinset (cycleEdgeFinset C) := by
  have hC_pos : 0 < C.length := by have := hC.2.1; omega
  have hcard_C : (cycleEdgeFinset C).card = Fintype.card V := by
    rw [← hamCycleGraph_edgeFinset hC.1.1 hC.2.1]; exact hC.toTwoFactor.card_edgeFinset
  -- Step 1: Find a crossing edge vw ∈ C between two distinct components of T
  have hex_diff : ∃ v₀ v₁ : V, ¬ T.Reachable v₀ v₁ := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton T.ConnectedComponent := ⟨fun c₁ c₂ => by
      induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ x =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ y =>
      exact SimpleGraph.ConnectedComponent.sound (hall x y)⟩
    have hle1 : Fintype.card T.ConnectedComponent ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    unfold numCycles at h2
    omega
  rcases hex_diff with ⟨v₀, v₁, hnr01⟩
  rcases List.mem_iff_getElem.mp (hC.1.2.1 v₀) with ⟨i₀, hi₀, hi₀_eq⟩
  rcases List.mem_iff_getElem.mp (hC.1.2.1 v₁) with ⟨j₀, hj₀, hj₀_eq⟩
  have hex_t : ∃ t : ℕ, t < C.length ∧
      ¬ T.Reachable v₀ (C[(i₀ + t) % C.length]'(Nat.mod_lt _ hC_pos)) := by
    refine ⟨(j₀ + C.length - i₀) % C.length, Nat.mod_lt _ hC_pos, ?_⟩
    have hmod : (i₀ + (j₀ + C.length - i₀) % C.length) % C.length = j₀ := by
      rw [Nat.add_mod_mod]
      have : i₀ + (j₀ + C.length - i₀) = j₀ + C.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj₀]
    simpa only [hmod, hj₀_eq] using hnr01
  let t := Nat.find hex_t
  have ht_spec := Nat.find_spec hex_t
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have heq : t = 0 := by omega
    have hzero : ¬ T.Reachable v₀ (C[(i₀ + t) % C.length]'(Nat.mod_lt _ hC_pos)) := ht_spec.2
    simp only [heq, Nat.add_zero, Nat.mod_eq_of_lt hi₀, hi₀_eq] at hzero
    exact hzero (SimpleGraph.Reachable.refl v₀)
  let v := C[(i₀ + (t - 1)) % C.length]'(Nat.mod_lt _ hC_pos)
  let w := C[(i₀ + t) % C.length]'(Nat.mod_lt _ hC_pos)
  have hv_reach : T.Reachable v₀ v := by
    have hmin := Nat.find_min hex_t (m := t - 1) (by omega)
    push Not at hmin
    exact hmin (by omega)
  have hnr_vw : ¬ T.Reachable v w := fun h => ht_spec.2 (hv_reach.trans h)
  have hvw_C : s(v, w) ∈ cycleEdgeFinset C := by
    rw [mem_cycleEdgeFinset_iff hC_pos]
    refine ⟨(i₀ + (t - 1)) % C.length, Nat.mod_lt _ hC_pos, ?_⟩
    have hmod : ((i₀ + (t - 1)) % C.length + 1) % C.length = (i₀ + t) % C.length := by
      rw [Nat.mod_add_mod]; congr 1; omega
    simp only [v, w, hmod]
  have hvw_G : G.Adj v w := hC.hamCycleGraph_le ((hamCycleGraph_adj hC.1.1 hC.2.1 v w).mpr hvw_C)
  have hvw_nT : ¬ T.Adj v w := fun h => hnr_vw (SimpleGraph.Adj.reachable h)
  -- Step 2: Pick va ∈ P \ C and wb ∈ Q \ C
  have hex_a : ∃ a : V, T.Adj v a ∧ s(v, a) ∉ cycleEdgeFinset C := by
    by_contra hall
    push Not at hall
    have hsub : T.neighborFinset v ⊆ (hamCycleGraph C).neighborFinset v := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      exact (hamCycleGraph_adj hC.1.1 hC.2.1 v x).mpr (hall x hx)
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          hT.2 v, hC.toTwoFactor.2 v])
    have hw_C : w ∈ (hamCycleGraph C).neighborFinset v :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((hamCycleGraph_adj hC.1.1 hC.2.1 v w).mpr hvw_C)
    rw [← heq, SimpleGraph.mem_neighborFinset] at hw_C
    exact hvw_nT hw_C
  have hex_b : ∃ b : V, T.Adj w b ∧ s(w, b) ∉ cycleEdgeFinset C := by
    by_contra hall
    push Not at hall
    have hsub : T.neighborFinset w ⊆ (hamCycleGraph C).neighborFinset w := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      exact (hamCycleGraph_adj hC.1.1 hC.2.1 w x).mpr (hall x hx)
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          hT.2 w, hC.toTwoFactor.2 w])
    have hv_C : v ∈ (hamCycleGraph C).neighborFinset w :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((hamCycleGraph_adj hC.1.1 hC.2.1 w v).mpr (by rw [Sym2.eq_swap]; exact hvw_C))
    rw [← heq, SimpleGraph.mem_neighborFinset] at hv_C
    exact hvw_nT ((T.adj_comm _ _).mp hv_C)
  rcases hex_a with ⟨a, hva_T, hva_nC⟩
  rcases hex_b with ⟨b, hwb_T, hwb_nC⟩
  -- Step 3: Orient T as ρ with ρ a = v and ρ w = b
  rcases hT.exists_cyclePerm with ⟨ρ₀, hρ₀, hρ₀_eq⟩
  have hex_ρ1 : ∃ (ρ₁ : Equiv.Perm V) (hρ₁ : IsCyclePerm ρ₁), permGraph hρ₁ = T ∧ ρ₁ a = v := by
    have hadj : (permGraph hρ₀).Adj v a := hρ₀_eq.symm ▸ hva_T
    rcases hadj with h1 | h2
    · refine ⟨revComp ρ₀ a, revComp_isCyclePerm hρ₀ a, by rw [revComp_permGraph hρ₀ a, hρ₀_eq], ?_⟩
      dsimp only [revComp, Equiv.coe_fn_mk]
      simp only [SameOrbit.refl, ↓reduceIte]
      rw [← h1, ρ₀.symm_apply_apply]
    · exact ⟨ρ₀, hρ₀, hρ₀_eq, h2⟩
  rcases hex_ρ1 with ⟨ρ₁, hρ₁, hρ₁_eq, hρ₁a⟩
  have hdiff_aw1 : ¬ SameOrbit ρ₁ w a := by
    intro h
    have hr : T.Reachable w a := hρ₁_eq ▸ (sameOrbit_iff_reachable hρ₁ w a).mp h
    exact hnr_vw ((SimpleGraph.Adj.reachable hva_T).trans hr.symm)
  have hex_ρ : ∃ (ρ : Equiv.Perm V) (hρ : IsCyclePerm ρ),
      permGraph hρ = T ∧ ρ a = v ∧ ρ w = b := by
    have hadj : (permGraph hρ₁).Adj w b := hρ₁_eq.symm ▸ hwb_T
    rcases hadj with h1 | h2
    · exact ⟨ρ₁, hρ₁, hρ₁_eq, hρ₁a, h1⟩
    · refine ⟨revComp ρ₁ w, revComp_isCyclePerm hρ₁ w, by rw [revComp_permGraph hρ₁ w, hρ₁_eq], ?_, ?_⟩
      · dsimp only [revComp, Equiv.coe_fn_mk]
        simp only [hdiff_aw1, ↓reduceIte, hρ₁a]
      · dsimp only [revComp, Equiv.coe_fn_mk]
        simp only [SameOrbit.refl, ↓reduceIte]
        rw [← h2, ρ₁.symm_apply_apply]
  rcases hex_ρ with ⟨ρ, hρ, hρ_eq, hρa, hρw⟩
  have hdiff_aw : ¬ SameOrbit ρ a w := by
    intro h
    have hr : T.Reachable a w := hρ_eq ▸ (sameOrbit_iff_reachable hρ a w).mp h
    exact hnr_vw ((SimpleGraph.Adj.reachable hva_T).trans hr)
  have hdiff_vw : ¬ SameOrbit ρ v w := fun h => hdiff_aw ((hρa ▸ SameOrbit.step a).trans h)
  have hdiff_ab : ¬ SameOrbit ρ a b := fun h => hdiff_aw (h.trans (hρw ▸ SameOrbit.step w).symm)
  have hav_nC : s(a, v) ∉ cycleEdgeFinset C := by rw [Sym2.eq_swap]; exact hva_nC
  -- Unified helper to finish any row that inserts vw ∈ C \ T and removes at most {e₁, e₂, e₃} with e₁, e₂ ∉ C!
  have hfinish_with_vw : ∀ (τ : Equiv.Perm V) (hτ : IsCyclePerm τ) (e₁ e₂ e₃ : Sym2 V),
      permGraph hτ ≤ G →
      numCycles (permGraph hτ) < numCycles (permGraph hρ) →
      (permGraph hτ).Adj v w →
      e₁ ∉ cycleEdgeFinset C → e₂ ∉ cycleEdgeFinset C →
      (∀ p q, (permGraph hρ).Adj p q →
        s(p, q) ≠ e₁ → s(p, q) ≠ e₂ → s(p, q) ≠ e₃ → (permGraph hτ).Adj p q) →
      ∃ T' : SimpleGraph V, IsTwoFactor G T' ∧
        numCycles T' < numCycles T ∧
        edgeBeta T.edgeFinset T'.edgeFinset ≤ 3 ∧
        edgeBeta T'.edgeFinset (cycleEdgeFinset C) ≤ edgeBeta T.edgeFinset (cycleEdgeFinset C) := by
    intro τ hτ e₁ e₂ e₃ hleG hnc hvw_τ he1 he2 hkeep
    have hT'_tf : IsTwoFactor G (permGraph hτ) := ⟨hleG, permGraph_degree hτ⟩
    have hT_sdiff : T.edgeFinset \ (permGraph hτ).edgeFinset ⊆ {e₁, e₂, e₃} := by
      intro e he
      rw [Finset.mem_sdiff] at he
      induction e using Sym2.ind with | _ p q =>
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      have hpq : (permGraph hρ).Adj p q := hρ_eq.symm ▸ SimpleGraph.mem_edgeFinset.mp he.1
      exact he.2 (SimpleGraph.mem_edgeFinset.mpr (hkeep p q hpq hnot.1 hnot.2.1 hnot.2.2))
    have hbeta_TT' : edgeBeta T.edgeFinset (permGraph hτ).edgeFinset ≤ 3 := by
      unfold edgeBeta
      calc (T.edgeFinset \ (permGraph hτ).edgeFinset).card
          ≤ ({e₁, e₂, e₃} : Finset (Sym2 V)).card := Finset.card_le_card hT_sdiff
        _ ≤ 3 := by
            have h1 := Finset.card_insert_le e₁ ({e₂, e₃} : Finset (Sym2 V))
            have h2 := Finset.card_insert_le e₂ ({e₃} : Finset (Sym2 V))
            simp at h2; omega
    have hbeta_C : edgeBeta (permGraph hτ).edgeFinset (cycleEdgeFinset C) ≤
        edgeBeta T.edgeFinset (cycleEdgeFinset C) := by
      rw [edgeBeta_symm (S := (permGraph hτ).edgeFinset) (T := cycleEdgeFinset C)
            (by rw [hT'_tf.card_edgeFinset, hcard_C]),
          edgeBeta_symm (S := T.edgeFinset) (T := cycleEdgeFinset C)
            (by rw [hT.card_edgeFinset, hcard_C])]
      unfold edgeBeta
      have hsub : cycleEdgeFinset C \ (permGraph hτ).edgeFinset ⊆
          insert e₃ ((cycleEdgeFinset C \ T.edgeFinset).erase s(v, w)) := by
        intro e he
        rw [Finset.mem_sdiff] at he
        rw [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff]
        by_cases he3 : e = e₃
        · exact Or.inl he3
        · right
          have hne_vw : e ≠ s(v, w) := fun heq =>
            he.2 (heq ▸ SimpleGraph.mem_edgeFinset.mpr hvw_τ)
          refine ⟨hne_vw, he.1, fun hTmem => ?_⟩
          induction e using Sym2.ind with | _ p q =>
          have hpq : (permGraph hρ).Adj p q := hρ_eq.symm ▸ SimpleGraph.mem_edgeFinset.mp hTmem
          have hne1 : s(p, q) ≠ e₁ := fun h => he1 (h ▸ he.1)
          have hne2 : s(p, q) ≠ e₂ := fun h => he2 (h ▸ he.1)
          exact he.2 (SimpleGraph.mem_edgeFinset.mpr (hkeep p q hpq hne1 hne2 he3))
      have hvw_mem : s(v, w) ∈ cycleEdgeFinset C \ T.edgeFinset :=
        Finset.mem_sdiff.mpr ⟨hvw_C, fun h => hvw_nT (SimpleGraph.mem_edgeFinset.mp h)⟩
      calc (cycleEdgeFinset C \ (permGraph hτ).edgeFinset).card
          ≤ (insert e₃ ((cycleEdgeFinset C \ T.edgeFinset).erase s(v, w))).card :=
            Finset.card_le_card hsub
        _ ≤ ((cycleEdgeFinset C \ T.edgeFinset).erase s(v, w)).card + 1 := Finset.card_insert_le _ _
        _ = (cycleEdgeFinset C \ T.edgeFinset).card := by
            rw [Finset.card_erase_of_mem hvw_mem]
            have hpos := Finset.card_pos.mpr ⟨s(v, w), hvw_mem⟩
            omega
    exact ⟨permGraph hτ, hT'_tf, hρ_eq ▸ hnc, hbeta_TT', hbeta_C⟩
  -- Define Y = ρ(N_G(a)) ∩ N_G(b)
  let A_set : Finset V := (G.neighborFinset a).map ρ.toEmbedding
  let B_set : Finset V := G.neighborFinset b
  let Y : Finset V := A_set ∩ B_set
  by_cases hY : Y.Nonempty
  · -- Non-empty Y: pick y ∈ Y and x = ρ.symm y with G.Adj a x and G.Adj b y!
    rcases hY with ⟨y, hy⟩
    rw [Finset.mem_inter] at hy
    have hby_G : G.Adj b y := (SimpleGraph.mem_neighborFinset G b y).mp hy.2
    let x := ρ.symm y
    have hρx : ρ x = y := ρ.apply_symm_apply y
    have hax_G : G.Adj a x := by
      rcases Finset.mem_map.mp hy.1 with ⟨x', hx', hρx'⟩
      change ρ x' = y at hρx'
      have heq : x' = x := ρ.injective (hρx'.trans hρx.symm)
      rw [← heq]
      exact (SimpleGraph.mem_neighborFinset G a x').mp hx'
    have hxa : x ≠ a := (G.ne_of_adj hax_G).symm
    have hyb : y ≠ b := (G.ne_of_adj hby_G).symm
    have hyv : y ≠ v := fun h => hxa (ρ.injective (hρx.trans (h.trans hρa.symm)))
    have hxw : x ≠ w := fun h => hyb (hρx.symm.trans (h ▸ hρw))
    -- Row 1: y = ρ v (so x = v, G.Adj b y)
    by_cases hrow1 : y = ρ v
    · let ρ₁ := revComp ρ v
      have hρ₁ : IsCyclePerm ρ₁ := revComp_isCyclePerm hρ v
      have hρ₁_eq : permGraph hρ₁ = permGraph hρ := revComp_permGraph hρ v
      have hρ₁_y : ρ₁ y = v := by
        dsimp only [ρ₁, revComp, Equiv.coe_fn_mk]
        have hy_orb : SameOrbit ρ v y := hrow1 ▸ SameOrbit.step v
        simp only [hy_orb, ↓reduceIte]
        rw [hrow1, ρ.symm_apply_apply]
      have hρ₁_w : ρ₁ w = b := by
        dsimp only [ρ₁, revComp, Equiv.coe_fn_mk]
        simp only [hdiff_vw, ↓reduceIte, hρw]
      have hdiff1 : ¬ SameOrbit ρ₁ y w := by
        intro h
        have hr := (sameOrbit_iff_reachable hρ₁ y w).mp h
        rw [hρ₁_eq, ← sameOrbit_iff_reachable hρ] at hr
        exact hdiff_vw ((hrow1 ▸ SameOrbit.step v).trans hr)
      let τ := Equiv.swap (ρ₁ y) (ρ₁ w) * ρ₁
      have hτ : IsCyclePerm τ := isCyclePerm_swap_merge hρ₁ hdiff1
      have hτ_y : τ y = b := by simp [τ, hρ₁_w]
      have hτ_w : τ w = v := by simp [τ, hρ₁_y]
      have hτ_other : ∀ p, p ≠ y → p ≠ w → τ p = ρ₁ p := by
        intro p h1 h2
        simp only [τ, Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (ρ₁.injective h)) (fun h => h2 (ρ₁.injective h))
      have hnc : numCycles (permGraph hτ) < numCycles (permGraph hρ) := by
        have hm := numCycles_swap_merge hρ₁ hdiff1 hτ
        rw [hρ₁_eq] at hm; omega
      apply hfinish_with_vw τ hτ s(w, b) s(w, b) s(v, y)
      · intro p q hpq
        have hstep : ∀ r, G.Adj r (τ r) := by
          intro r
          by_cases hry : r = y
          · subst hry; rw [hτ_y]; exact (G.adj_comm _ _).mp hby_G
          · by_cases hrw : r = w
            · subst hrw; rw [hτ_w]; exact (G.adj_comm _ _).mp hvw_G
            · rw [hτ_other r hry hrw]
              exact hT.1 (hρ_eq ▸ hρ₁_eq ▸ permGraph_adj_apply hρ₁ r)
        rcases hpq with rfl | rfl
        · exact hstep p
        · exact (G.adj_comm _ _).mp (hstep q)
      · exact hnc
      · right; exact hτ_w
      · exact hwb_nC
      · exact hwb_nC
      · intro p q hpq hne_wb _ hne_vy
        rw [← hρ₁_eq] at hpq
        have hstep : ∀ r, r ≠ y → r ≠ w → (permGraph hτ).Adj r (ρ₁ r) := by
          intro r h1 h2; left; exact hτ_other r h1 h2
        rcases hpq with rfl | rfl
        · exact hstep p (fun h => hne_vy (by subst h; rw [hρ₁_y, Sym2.eq_swap]))
                        (fun h => hne_wb (by subst h; rw [hρ₁_w]))
        · exact ((permGraph hτ).adj_comm _ _).mp
            (hstep q (fun h => hne_vy (by subst h; rw [hρ₁_y]))
                     (fun h => hne_wb (by subst h; rw [hρ₁_w, Sym2.eq_swap])))
    · -- Row 2: y = w (so ρ x = w, G.Adj a x)
      by_cases hrow2 : y = w
      · let ρ₁ := revComp ρ w
        have hρ₁ : IsCyclePerm ρ₁ := revComp_isCyclePerm hρ w
        have hρ₁_eq : permGraph hρ₁ = permGraph hρ := revComp_permGraph hρ w
        have hρ₁_a : ρ₁ a = v := by
          dsimp only [ρ₁, revComp, Equiv.coe_fn_mk]
          have hna : ¬ SameOrbit ρ w a := fun h => hdiff_aw h.symm
          simp only [hna, ↓reduceIte, hρa]
        have hρ₁_w : ρ₁ w = x := by
          dsimp only [ρ₁, revComp, Equiv.coe_fn_mk]
          simp only [SameOrbit.refl, ↓reduceIte]
          rw [← hrow2, ← hρx, ρ.symm_apply_apply]
        have hdiff1 : ¬ SameOrbit ρ₁ a w := by
          intro h
          have hr := (sameOrbit_iff_reachable hρ₁ a w).mp h
          rw [hρ₁_eq, ← sameOrbit_iff_reachable hρ] at hr
          exact hdiff_aw hr
        let τ := Equiv.swap (ρ₁ a) (ρ₁ w) * ρ₁
        have hτ : IsCyclePerm τ := isCyclePerm_swap_merge hρ₁ hdiff1
        have hτ_a : τ a = x := by simp [τ, hρ₁_w]
        have hτ_w : τ w = v := by simp [τ, hρ₁_a]
        have hτ_other : ∀ p, p ≠ a → p ≠ w → τ p = ρ₁ p := by
          intro p h1 h2
          simp only [τ, Equiv.Perm.mul_apply]
          exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (ρ₁.injective h)) (fun h => h2 (ρ₁.injective h))
        have hnc : numCycles (permGraph hτ) < numCycles (permGraph hρ) := by
          have hm := numCycles_swap_merge hρ₁ hdiff1 hτ
          rw [hρ₁_eq] at hm; omega
        apply hfinish_with_vw τ hτ s(a, v) s(a, v) s(x, w)
        · intro p q hpq
          have hstep : ∀ r, G.Adj r (τ r) := by
            intro r
            by_cases hra : r = a
            · subst hra; rw [hτ_a]; exact hax_G
            · by_cases hrw : r = w
              · subst hrw; rw [hτ_w]; exact (G.adj_comm _ _).mp hvw_G
              · rw [hτ_other r hra hrw]
                exact hT.1 (hρ_eq ▸ hρ₁_eq ▸ permGraph_adj_apply hρ₁ r)
          rcases hpq with rfl | rfl
          · exact hstep p
          · exact (G.adj_comm _ _).mp (hstep q)
        · exact hnc
        · right; exact hτ_w
        · exact hav_nC
        · exact hav_nC
        · intro p q hpq hne_av _ hne_xw
          rw [← hρ₁_eq] at hpq
          have hstep : ∀ r, r ≠ a → r ≠ w → (permGraph hτ).Adj r (ρ₁ r) := by
            intro r h1 h2; left; exact hτ_other r h1 h2
          rcases hpq with rfl | rfl
          · exact hstep p (fun h => hne_av (by subst h; rw [hρ₁_a]))
                          (fun h => hne_xw (by subst h; rw [hρ₁_w, Sym2.eq_swap]))
          · exact ((permGraph hτ).adj_comm _ _).mp
              (hstep q (fun h => hne_av (by subst h; rw [hρ₁_a, Sym2.eq_swap]))
                       (fun h => hne_xw (by subst h; rw [hρ₁_w])))
      · -- Now form the merged permutation ρ_m = Equiv.swap v b * ρ (merges P and Q into P ∪ Q: ρ_m a = b, ρ_m w = v)!
        let ρ_m := Equiv.swap (ρ a) (ρ w) * ρ
        have hρ_m : IsCyclePerm ρ_m := isCyclePerm_swap_merge hρ hdiff_aw
        have hρ_m_a : ρ_m a = b := by simp [ρ_m, hρw]
        have hρ_m_w : ρ_m w = v := by simp [ρ_m, hρa]
        have hρ_m_other : ∀ p, p ≠ a → p ≠ w → ρ_m p = ρ p := by
          intro p h1 h2
          simp only [ρ_m, Equiv.Perm.mul_apply]
          exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (ρ.injective h)) (fun h => h2 (ρ.injective h))
        have hnc_m : numCycles (permGraph hρ_m) + 1 = numCycles (permGraph hρ) :=
          numCycles_swap_merge hρ hdiff_aw hρ_m
        have hρ_m_x : ρ_m x = y := by rw [hρ_m_other x hxa hxw, hρx]
        -- Row 3: y = a or y = ρ b (so G.Adj a b, and ρ_m itself is in G!)
        by_cases hrow3 : y = a ∨ y = ρ b
        · have hab_G : G.Adj a b := by
            rcases hrow3 with rfl | heq
            · exact (G.adj_comm _ _).mp hby_G
            · have hxb : x = b := ρ.injective (hρx.trans heq)
              exact hxb ▸ hax_G
          apply hfinish_with_vw ρ_m hρ_m s(a, v) s(w, b) s(w, b)
          · intro p q hpq
            have hstep : ∀ r, G.Adj r (ρ_m r) := by
              intro r
              by_cases hra : r = a
              · subst hra; rw [hρ_m_a]; exact hab_G
              · by_cases hrw : r = w
                · subst hrw; rw [hρ_m_w]; exact (G.adj_comm _ _).mp hvw_G
                · rw [hρ_m_other r hra hrw]
                  exact hT.1 (hρ_eq ▸ permGraph_adj_apply hρ r)
            rcases hpq with rfl | rfl
            · exact hstep p
            · exact (G.adj_comm _ _).mp (hstep q)
          · omega
          · right; exact hρ_m_w
          · exact hav_nC
          · exact hwb_nC
          · intro p q hpq hne_av hne_wb _
            have hstep : ∀ r, r ≠ a → r ≠ w → (permGraph hρ_m).Adj r (ρ r) := by
              intro r h1 h2; left; exact hρ_m_other r h1 h2
            rcases hpq with rfl | rfl
            · exact hstep p (fun h => hne_av (by subst h; rw [hρa]))
                            (fun h => hne_wb (by subst h; rw [hρw]))
            · exact ((permGraph hρ_m).adj_comm _ _).mp
                (hstep q (fun h => hne_av (by subst h; rw [hρa, Sym2.eq_swap]))
                         (fun h => hne_wb (by subst h; rw [hρw, Sym2.eq_swap])))
        · push Not at hrow3
          have hya : y ≠ a := hrow3.1
          have hxb : x ≠ b := fun h => hrow3.2 (hρx.symm.trans (h ▸ rfl))
          have hxv : x ≠ v := fun h => hrow1 (hρx.symm.trans (h ▸ rfl))
          have hwa : w ≠ a := fun h => hdiff_aw (h ▸ SameOrbit.refl ρ a)
          have hwb : w ≠ b := (hρ.1 w).symm |> fun h => hρw ▸ h
          have hva : v ≠ a := hρa ▸ hρ.1 a
          have hvb : v ≠ b := fun h => hdiff_vw (h ▸ (hρw ▸ SameOrbit.step w).symm)
          -- Split on whether x is in P ∪ Q (SameOrbit ρ_m a x → Row 4 via exists_revArc!)
          -- or in a third cycle R (¬ SameOrbit ρ_m a x → Row 5 via revComp + swap_merge!)
          by_cases hsame_m : SameOrbit ρ_m a x
          · -- Row 4: x, y lie in P ∪ Q → apply exists_revArc to ρ_m at (a, x)!
            rcases exists_revArc hρ_m hsame_m hxa (hρ_m_a ▸ hxb) (hρ_m_x ▸ hya) (hρ_m_a ▸ hρ_m_x ▸ hyb) with
              ⟨τ, hτ, hnum_τ, hle_τ, hkeep_τ⟩
            apply hfinish_with_vw τ hτ s(a, v) s(w, b) s(x, y)
            · intro p q hpq
              rcases hle_τ p q hpq with ⟨hpm, hne_ab⟩ | h1 | h2
              · -- (permGraph hρ_m).Adj p q ∧ s(p, q) ≠ s(a, b) → either s(w, v) or in T ≤ G!
                have hstep_m : ∀ r, r ≠ a → G.Adj r (ρ_m r) := by
                  intro r hra
                  by_cases hrw : r = w
                  · subst hrw; rw [hρ_m_w]; exact (G.adj_comm _ _).mp hvw_G
                  · rw [hρ_m_other r hra hrw]
                    exact hT.1 (hρ_eq ▸ permGraph_adj_apply hρ r)
                rcases hpm with rfl | rfl
                · exact hstep_m p (fun h => hne_ab (by subst h; rfl))
                · exact (G.adj_comm _ _).mp (hstep_m q (fun h => hne_ab (by subst h; exact Sym2.eq_swap)))
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hax_G
                · exact (G.adj_comm _ _).mp hax_G
              · rw [hρ_m_a, hρ_m_x, Sym2.eq_iff] at h2
                rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hby_G
                · exact (G.adj_comm _ _).mp hby_G
            · omega
            · apply hkeep_τ v w
              · right; exact hρ_m_w
              · rw [hρ_m_a]
                intro hsym
                rw [Sym2.eq_iff] at hsym
                rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hva h1
                · exact hwa h2
              · rw [hρ_m_x]
                intro hsym
                rw [Sym2.eq_iff] at hsym
                rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hxv h1.symm
                · exact hyv h1.symm
            · exact hav_nC
            · exact hwb_nC
            · intro p q hpq hne_av hne_wb hne_xy
              have hpm : (permGraph hρ_m).Adj p q := by
                have hstep : ∀ r, r ≠ a → r ≠ w → (permGraph hρ_m).Adj r (ρ r) := by
                  intro r h1 h2; left; exact hρ_m_other r h1 h2
                rcases hpq with rfl | rfl
                · exact hstep p (fun h => hne_av (by subst h; rw [hρa]))
                                (fun h => hne_wb (by subst h; rw [hρw]))
                · exact ((permGraph hρ_m).adj_comm _ _).mp
                    (hstep q (fun h => hne_av (by subst h; rw [hρa, Sym2.eq_swap]))
                             (fun h => hne_wb (by subst h; rw [hρw, Sym2.eq_swap])))
              apply hkeep_τ p q hpm
              · rw [hρ_m_a]
                intro hsym
                have hT_ab : T.Adj a b := hρ_eq ▸ (by
                  rw [Sym2.eq_iff] at hsym
                  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hpq
                  · exact ((permGraph hρ).adj_comm _ _).mp hpq)
                exact hdiff_ab ((sameOrbit_iff_reachable hρ a b).mpr (hρ_eq.symm ▸ SimpleGraph.Adj.reachable hT_ab))
              · rwa [hρ_m_x]
          · -- Row 5: x, y lie in a THIRD cycle R (¬ SameOrbit ρ_m a x) → revComp ρ_m a + swap_merge!
            let ρ₂ := revComp ρ_m a
            have hρ₂ : IsCyclePerm ρ₂ := revComp_isCyclePerm hρ_m a
            have hρ₂_eq : permGraph hρ₂ = permGraph hρ_m := revComp_permGraph hρ_m a
            have hρ₂_b : ρ₂ b = a := by
              dsimp only [ρ₂, revComp, Equiv.coe_fn_mk]
              have hb_orb : SameOrbit ρ_m a b := hρ_m_a ▸ SameOrbit.step a
              simp only [hb_orb, ↓reduceIte]
              rw [← hρ_m_a, ρ_m.symm_apply_apply]
            have hρ₂_x : ρ₂ x = y := by
              dsimp only [ρ₂, revComp, Equiv.coe_fn_mk]
              simp only [hsame_m, ↓reduceIte, hρ_m_x]
            have hdiff2 : ¬ SameOrbit ρ₂ b x := by
              intro h
              have hr := (sameOrbit_iff_reachable hρ₂ b x).mp h
              rw [hρ₂_eq, ← sameOrbit_iff_reachable hρ_m] at hr
              exact hsame_m ((hρ_m_a ▸ SameOrbit.step a).trans hr)
            let τ := Equiv.swap (ρ₂ b) (ρ₂ x) * ρ₂
            have hτ : IsCyclePerm τ := isCyclePerm_swap_merge hρ₂ hdiff2
            have hτ_b : τ b = y := by simp [τ, hρ₂_x]
            have hτ_x : τ x = a := by simp [τ, hρ₂_b]
            have hτ_other : ∀ p, p ≠ b → p ≠ x → τ p = ρ₂ p := by
              intro p h1 h2
              simp only [τ, Equiv.Perm.mul_apply]
              exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (ρ₂.injective h)) (fun h => h2 (ρ₂.injective h))
            have hnc_τ : numCycles (permGraph hτ) + 1 = numCycles (permGraph hρ_m) := by
              have hm := numCycles_swap_merge hρ₂ hdiff2 hτ
              rwa [hρ₂_eq] at hm
            apply hfinish_with_vw τ hτ s(a, v) s(w, b) s(x, y)
            · intro p q hpq
              have hstep : ∀ r, G.Adj r (τ r) := by
                intro r
                by_cases hrb : r = b
                · subst hrb; rw [hτ_b]; exact hby_G
                · by_cases hrx : r = x
                  · subst hrx; rw [hτ_x]; exact (G.adj_comm _ _).mp hax_G
                  · rw [hτ_other r hrb hrx]
                    have hadj_m : (permGraph hρ_m).Adj r (ρ₂ r) := hρ₂_eq ▸ permGraph_adj_apply hρ₂ r
                    -- Cannot be s(a, b) because r ≠ b and ρ₂ r ≠ b (since ρ₂ a = ρ_m⁻¹ a ≠ b? Wait: check!)
                    have hne_ab : s(r, ρ₂ r) ≠ s(a, b) := by
                      intro hsym
                      rw [Sym2.eq_iff] at hsym
                      rcases hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
                      · rw [h1] at h2
                        have hrev_a : ρ₂ a = ρ_m.symm a := by
                          dsimp only [ρ₂, revComp, Equiv.coe_fn_mk]
                          simp only [SameOrbit.refl, ↓reduceIte]
                        rw [hrev_a] at h2
                        have : ρ_m (ρ_m a) = a := by rw [hρ_m_a, ← h2, ρ_m.apply_symm_apply]
                        exact hρ_m.2 a this
                      · exact hrb h1
                    have hstep_m : ∀ u, u ≠ a → G.Adj u (ρ_m u) := by
                      intro u hua
                      by_cases huw : u = w
                      · subst huw; rw [hρ_m_w]; exact (G.adj_comm _ _).mp hvw_G
                      · rw [hρ_m_other u hua huw]; exact hT.1 (hρ_eq ▸ permGraph_adj_apply hρ u)
                    rcases hadj_m with h1 | h2
                    · rw [← h1]; exact hstep_m r (fun h => hne_ab (by subst h; rw [← h1, hρ_m_a]))
                    · have hne_a : ρ₂ r ≠ a := fun h => hrb (h2.symm.trans (h ▸ hρ_m_a))
                      have hadj := hstep_m (ρ₂ r) hne_a
                      rw [h2] at hadj
                      exact (G.adj_comm _ _).mp hadj
              rcases hpq with rfl | rfl
              · exact hstep p
              · exact (G.adj_comm _ _).mp (hstep q)
            · omega
            · -- (permGraph hτ).Adj v w: since ρ₂ v = w and v ≠ b, v ≠ x!
              have hρ₂_v : ρ₂ v = w := by
                have hv_orb : SameOrbit ρ_m a v := by
                  have hw_orb : SameOrbit ρ_m a w := by
                    have hbw : SameOrbit ρ b w := (hρw ▸ SameOrbit.step w).symm
                    have hex_k : ∃ k : ℕ, (ρ ^ k) b = w := hbw
                    let k := Nat.find hex_k
                    have hk_eq : (ρ ^ k) b = w := Nat.find_spec hex_k
                    have hwalk : ∀ r ≤ k, (ρ_m ^ r) b = (ρ ^ r) b := by
                      intro r
                      induction r with
                      | zero => intro _; rfl
                      | succ r ih =>
                        intro hr
                        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega)]
                        apply hρ_m_other
                        · intro h
                          exact hdiff_ab (SameOrbit.symm ⟨r, h⟩)
                        · intro h
                          exact Nat.find_min hex_k (m := r) (by omega) h
                    exact (hρ_m_a ▸ SameOrbit.step a).trans ⟨k, (hwalk k (le_refl k)).trans hk_eq⟩
                  exact hw_orb.trans (hρ_m_w ▸ SameOrbit.step w)
                dsimp only [ρ₂, revComp, Equiv.coe_fn_mk]
                simp only [hv_orb, ↓reduceIte]
                rw [← hρ_m_w, ρ_m.symm_apply_apply]
              left
              rw [hτ_other v hvb hxv.symm, hρ₂_v]
            · exact hav_nC
            · exact hwb_nC
            · intro p q hpq hne_av hne_wb hne_xy
              have hpm : (permGraph hρ_m).Adj p q := by
                have hstep : ∀ r, r ≠ a → r ≠ w → (permGraph hρ_m).Adj r (ρ r) := by
                  intro r h1 h2; left; exact hρ_m_other r h1 h2
                rcases hpq with rfl | rfl
                · exact hstep p (fun h => hne_av (by subst h; rw [hρa]))
                                (fun h => hne_wb (by subst h; rw [hρw]))
                · exact ((permGraph hρ_m).adj_comm _ _).mp
                    (hstep q (fun h => hne_av (by subst h; rw [hρa, Sym2.eq_swap]))
                             (fun h => hne_wb (by subst h; rw [hρw, Sym2.eq_swap])))
              rw [← hρ₂_eq] at hpm
              have hne_ab : s(p, q) ≠ s(a, b) := by
                intro hsym
                have hT_ab : T.Adj a b := hρ_eq ▸ (by
                  rw [Sym2.eq_iff] at hsym
                  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hpq
                  · exact ((permGraph hρ).adj_comm _ _).mp hpq)
                exact hdiff_ab ((sameOrbit_iff_reachable hρ a b).mpr (hρ_eq.symm ▸ SimpleGraph.Adj.reachable hT_ab))
              have hstep : ∀ r, r ≠ b → r ≠ x → (permGraph hτ).Adj r (ρ₂ r) := by
                intro r h1 h2; left; exact hτ_other r h1 h2
              rcases hpm with rfl | rfl
              · exact hstep p (fun h => hne_ab (by subst h; rw [hρ₂_b, Sym2.eq_swap]))
                              (fun h => hne_xy (by subst h; rw [hρ₂_x]))
              · exact ((permGraph hτ).adj_comm _ _).mp
                  (hstep q (fun h => hne_ab (by subst h; rw [hρ₂_b]))
                           (fun h => hne_xy (by subst h; rw [hρ₂_x, Sym2.eq_swap])))
  · -- Row 6: Y = ∅! Dirac forces A_set ∪ B_set = Finset.univ, yielding G.Adj b v and G.Adj a w!
    have hY_emp : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
    have hA_card : A_set.card = G.degree a := by
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    have hB_card : B_set.card = G.degree b := SimpleGraph.card_neighborFinset_eq_degree G b
    have hunion_eq : A_set ∪ B_set = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have hinc := Finset.card_union_add_card_inter A_set B_set
      have hY0 : (A_set ∩ B_set).card = 0 := by
        change A_set ∩ B_set = ∅ at hY_emp
        rw [hY_emp]; exact Finset.card_empty
      have hDa := hD a
      have hDb := hD b
      rw [Finset.card_univ]
      omega
    have hcompl : ∀ j : V, G.Adj a j ∨ G.Adj b (ρ j) := by
      intro j
      have hmem : ρ j ∈ A_set ∪ B_set := by rw [hunion_eq]; exact Finset.mem_univ _
      rw [Finset.mem_union] at hmem
      rcases hmem with hA | hB
      · left
        rcases Finset.mem_map.mp hA with ⟨j', hj', heq⟩
        change ρ j' = ρ j at heq
        have : j' = j := ρ.injective heq
        rw [← this]
        exact (SimpleGraph.mem_neighborFinset G a j').mp hj'
      · right
        exact (SimpleGraph.mem_neighborFinset G b (ρ j)).mp hB
    have hbv_G : G.Adj b v := by
      rcases hcompl a with h | h
      · exact (G.ne_of_adj h rfl).elim
      · rwa [hρa] at h
    have haw_G : G.Adj a w := by
      rcases hcompl w with h | h
      · exact h
      · rw [hρw] at h; exact (G.ne_of_adj h rfl).elim
    -- Reverse Q and swap (ρ₁ a) and (ρ₁ b): τ a = w, τ b = v!
    let ρ₁ := revComp ρ w
    have hρ₁ : IsCyclePerm ρ₁ := revComp_isCyclePerm hρ w
    have hρ₁_eq : permGraph hρ₁ = permGraph hρ := revComp_permGraph hρ w
    have hρ₁_a : ρ₁ a = v := by
      dsimp only [ρ₁, revComp, Equiv.coe_fn_mk]
      have hna : ¬ SameOrbit ρ w a := fun h => hdiff_aw h.symm
      simp only [hna, ↓reduceIte, hρa]
    have hρ₁_b : ρ₁ b = w := by
      dsimp only [ρ₁, revComp, Equiv.coe_fn_mk]
      have hb_orb : SameOrbit ρ w b := hρw ▸ SameOrbit.step w
      simp only [hb_orb, ↓reduceIte]
      rw [← hρw, ρ.symm_apply_apply]
    have hdiff1 : ¬ SameOrbit ρ₁ a b := by
      intro h
      have hr := (sameOrbit_iff_reachable hρ₁ a b).mp h
      rw [hρ₁_eq, ← sameOrbit_iff_reachable hρ] at hr
      exact hdiff_ab hr
    let τ := Equiv.swap (ρ₁ a) (ρ₁ b) * ρ₁
    have hτ : IsCyclePerm τ := isCyclePerm_swap_merge hρ₁ hdiff1
    have hτ_a : τ a = w := by simp [τ, hρ₁_b]
    have hτ_b : τ b = v := by simp [τ, hρ₁_a]
    have hτ_other : ∀ p, p ≠ a → p ≠ b → τ p = ρ₁ p := by
      intro p h1 h2
      simp only [τ, Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (ρ₁.injective h)) (fun h => h2 (ρ₁.injective h))
    have hT'_tf : IsTwoFactor G (permGraph hτ) := by
      refine ⟨fun p q hpq => ?_, permGraph_degree hτ⟩
      have hstep : ∀ r, G.Adj r (τ r) := by
        intro r
        by_cases hra : r = a
        · subst hra; rw [hτ_a]; exact haw_G
        · by_cases hrb : r = b
          · subst hrb; rw [hτ_b]; exact hbv_G
          · rw [hτ_other r hra hrb]
            exact hT.1 (hρ_eq ▸ hρ₁_eq ▸ permGraph_adj_apply hρ₁ r)
      rcases hpq with rfl | rfl
      · exact hstep p
      · exact (G.adj_comm _ _).mp (hstep q)
    have hnc : numCycles (permGraph hτ) < numCycles T := by
      have hm := numCycles_swap_merge hρ₁ hdiff1 hτ
      rw [hρ₁_eq, hρ_eq] at hm; omega
    have hkeep : ∀ p q, (permGraph hρ).Adj p q →
        s(p, q) ≠ s(a, v) → s(p, q) ≠ s(w, b) → (permGraph hτ).Adj p q := by
      intro p q hpq hne_av hne_wb
      rw [← hρ₁_eq] at hpq
      have hstep : ∀ r, r ≠ a → r ≠ b → (permGraph hτ).Adj r (ρ₁ r) := by
        intro r h1 h2; left; exact hτ_other r h1 h2
      rcases hpq with rfl | rfl
      · exact hstep p (fun h => hne_av (by subst h; rw [hρ₁_a]))
                      (fun h => hne_wb (by subst h; rw [hρ₁_b, Sym2.eq_swap]))
      · exact ((permGraph hτ).adj_comm _ _).mp
          (hstep q (fun h => hne_av (by subst h; rw [hρ₁_a, Sym2.eq_swap]))
                   (fun h => hne_wb (by subst h; rw [hρ₁_b])))
    have hT_sdiff : T.edgeFinset \ (permGraph hτ).edgeFinset ⊆ {s(a, v), s(w, b)} := by
      intro e he
      rw [Finset.mem_sdiff] at he
      induction e using Sym2.ind with | _ p q =>
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      have hpq : (permGraph hρ).Adj p q := hρ_eq.symm ▸ SimpleGraph.mem_edgeFinset.mp he.1
      exact he.2 (SimpleGraph.mem_edgeFinset.mpr (hkeep p q hpq hnot.1 hnot.2))
    have hbeta_TT' : edgeBeta T.edgeFinset (permGraph hτ).edgeFinset ≤ 3 := by
      unfold edgeBeta
      calc (T.edgeFinset \ (permGraph hτ).edgeFinset).card
          ≤ ({s(a, v), s(w, b)} : Finset (Sym2 V)).card := Finset.card_le_card hT_sdiff
        _ ≤ 3 := by
            have := Finset.card_insert_le s(a, v) ({s(w, b)} : Finset (Sym2 V))
            simp at this; omega
    have hbeta_C : edgeBeta (permGraph hτ).edgeFinset (cycleEdgeFinset C) ≤
        edgeBeta T.edgeFinset (cycleEdgeFinset C) := by
      rw [edgeBeta_symm (S := (permGraph hτ).edgeFinset) (T := cycleEdgeFinset C)
            (by rw [hT'_tf.card_edgeFinset, hcard_C]),
          edgeBeta_symm (S := T.edgeFinset) (T := cycleEdgeFinset C)
            (by rw [hT.card_edgeFinset, hcard_C])]
      unfold edgeBeta
      apply Finset.card_le_card
      intro e he
      rw [Finset.mem_sdiff] at he ⊢
      refine ⟨he.1, fun hTmem => ?_⟩
      induction e using Sym2.ind with | _ p q =>
      have hpq : (permGraph hρ).Adj p q := hρ_eq.symm ▸ SimpleGraph.mem_edgeFinset.mp hTmem
      have hne1 : s(p, q) ≠ s(a, v) := fun h => hav_nC (h ▸ he.1)
      have hne2 : s(p, q) ≠ s(w, b) := fun h => hwb_nC (h ▸ he.1)
      exact he.2 (SimpleGraph.mem_edgeFinset.mpr (hkeep p q hpq hne1 hne2))
    exact ⟨permGraph hτ, hT'_tf, hnc, hbeta_TT', hbeta_C⟩

/-! ## 3. Iterated Reconnection to a Hamiltonian Cycle (`reconnect_to_hamCycle`) -/

/-- **Iterated KPS Reconnection (`review/MANUSCRITO.md`, §4):**
Every spanning 2-factor `T` of a Dirac graph `G` with a target Hamiltonian cycle `C` can be
reconnected into a Hamiltonian cycle `J` of `G` with:
- `β(T, J) ≤ 3 * (numCycles T - 1)`, and
- `β(J, C) ≤ β(T, C)`. -/
theorem reconnect_to_hamCycle [Fintype V] {G : SimpleGraph V} (hD : IsDirac G)
    {C : List V} (hC : IsHamCycle G C) :
    ∀ (m : ℕ) (T : SimpleGraph V), IsTwoFactor G T → numCycles T - 1 ≤ m →
      ∃ J : List V, IsHamCycle G J ∧
        edgeBeta T.edgeFinset (cycleEdgeFinset J) ≤ 3 * (numCycles T - 1) ∧
        edgeBeta (cycleEdgeFinset J) (cycleEdgeFinset C) ≤
          edgeBeta T.edgeFinset (cycleEdgeFinset C) := by
  have hne : Nonempty V := by
    have hpos : 0 < C.length := by have := hC.2.1; omega
    exact ⟨C[0]'hpos⟩
  intro m
  induction m with
  | zero =>
    intro T hT hm
    have hpos := numCycles_pos T
    have h1 : numCycles T = 1 := by omega
    rcases (numCycles_eq_one_iff hT).mp h1 with ⟨J, hJ, hedge⟩
    refine ⟨J, hJ, ?_, ?_⟩
    · rw [← hedge]; unfold edgeBeta; simp
    · rw [← hedge]
  | succ m ih =>
    intro T hT hm
    by_cases h1 : numCycles T ≤ 1
    · exact ih T hT (by omega)
    · have h2 : 2 ≤ numCycles T := by omega
      rcases reconnect_step hD hC hT h2 with ⟨T', hT', hlt, hbeta_TT', hbeta_T'C⟩
      have hpos' := numCycles_pos T'
      rcases ih T' hT' (by omega) with ⟨J, hJ, hbeta_T'J, hbeta_JC⟩
      refine ⟨J, hJ, ?_, le_trans hbeta_JC hbeta_T'C⟩
      have htri := edgeBeta_triangle T.edgeFinset T'.edgeFinset (cycleEdgeFinset J)
      omega

end Reconnect

end Kazazi

#print axioms Kazazi.isCyclePerm_swap_merge
#print axioms Kazazi.reconnect_step
#print axioms Kazazi.reconnect_to_hamCycle
