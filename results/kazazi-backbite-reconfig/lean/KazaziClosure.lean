import KazaziWindow

/-!
# KazaziClosure: Closing a 5-Edge Window Subgraph into a 2-Factor (§3)

This module formalizes Section 3 of `review/MANUSCRITO.md`:
- `exists_revArc`: single-cycle arc-reversal surgery on a `IsCyclePerm` permutation `σ` cutting
  two edges `a → σ a` and `j → σ j` in the same orbit and re-gluing `a — j` and `(σ a) — (σ j)`,
  preserving `IsCyclePerm` and `numCycles` (reused in `KazaziReconnect.lean` Row 4!).
- `close_long_path` (**Case 3a**, `|V(L)| ≥ 3`, i.e., `¬ D.Adj u z`): inserts virtual edge `uz`
  to obtain a permutation `σ` with `σ u = z`, closes directly if `G.Adj u z`, or applies Dirac
  pigeonhole on `N_G(u) ∩ σ⁻¹(N_G(z))` and closes via `revComp + numCycles_swap_merge` (if `j`
  is in an accompanying cycle) or `exists_revArc` (if `j` is on `L`).
- `reachable_erase_edge_of_deg_two` and `elongate_edge_path` (**Case 3b**, `|V(L)| = 2`, i.e.,
  `D.Adj u z`): finds a target edge `sh ∈ C` leaving `{u, z}` to a cycle `Q`, finds `hb ∈ Q \ C`,
  exchanges `hb` for `sh` to merge `L` and `Q` into a path `L'` with `¬ D'.Adj s' b`,
  `numCycles D' ≤ 2`, `|H \ D'| ≤ 4`, and `|C \ D'| + 3 = β(H, C)`, then invokes Case 3a.
- `exists_twoFactor_descent`: unified §§2–3 theorem producing a spanning 2-factor `T` with
  `β(H, T) + 3 * (numCycles T - 1) ≤ 10` and `β(T, C) < β(H, C)`.
-/

namespace Kazazi

open Classical

section Closure

variable {V : Type*}

/-! ## 1. Reusable Single-Cycle Arc-Reversal Surgery (`exists_revArc`) -/

/-- Minimal positive orbit period of `a` under a permutation `σ : Equiv.Perm V`. -/
noncomputable def permPeriod [Fintype V] (σ : Equiv.Perm V) (a : V) : ℕ :=
  Nat.find (⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩ :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) a = a)

lemma permPeriod_pos [Fintype V] (σ : Equiv.Perm V) (a : V) : 0 < permPeriod σ a :=
  (Nat.find_spec (⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩ :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) a = a)).1

lemma perm_pow_period [Fintype V] (σ : Equiv.Perm V) (a : V) :
    (σ ^ permPeriod σ a) a = a :=
  (Nat.find_spec (⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩ :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) a = a)).2

lemma perm_pow_mod_period [Fintype V] (σ : Equiv.Perm V) (a : V) (n : ℕ) :
    (σ ^ n) a = (σ ^ (n % permPeriod σ a)) a := by
  let m := permPeriod σ a
  have hm : (σ ^ m) a = a := perm_pow_period σ a
  have hmul : ∀ q : ℕ, (σ ^ (m * q)) a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hm, ih]
  conv_lhs => rw [← Nat.div_add_mod n m]
  rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hmul]

lemma perm_pow_inj_period [Fintype V] (σ : Equiv.Perm V) (a : V) {t₁ t₂ : ℕ}
    (h1 : 1 ≤ t₁) (h1' : t₁ ≤ permPeriod σ a) (h2 : 1 ≤ t₂) (h2' : t₂ ≤ permPeriod σ a)
    (heq : (σ ^ t₁) a = (σ ^ t₂) a) : t₁ = t₂ := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this h2 h2' h1 h1' heq.symm (by omega)).symm
  by_contra hne
  have hpos : 0 < t₂ - t₁ := by omega
  have hlt : t₂ - t₁ < permPeriod σ a := by omega
  have hper : (σ ^ (t₂ - t₁)) a = a := by
    apply (σ ^ t₁).injective
    change ((σ ^ t₁) * (σ ^ (t₂ - t₁))) a = (σ ^ t₁) a
    rw [← pow_add, Nat.add_sub_cancel' hle, heq]
  exact Nat.find_min (⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩ :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) a = a) hlt ⟨hpos, hper⟩

/-- **Single-Cycle Arc Reversal (`exists_revArc`):**
Given `hσ : IsCyclePerm σ` and two edges `a → b = σ a` and `j → ℓ = σ j` in the SAME orbit
of `σ`, with `{a, b}` disjoint from `{j, ℓ}`, there exists `τ : Equiv.Perm V` (`hτ : IsCyclePerm τ`)
that replaces `{s(a, b), s(j, ℓ)}` by `{s(a, j), s(b, ℓ)}` (reversing the arc `ℓ … a`) while
keeping the EXACT same orbits and hence `numCycles (permGraph hτ) = numCycles (permGraph hσ)`. -/
theorem exists_revArc [Fintype V] {σ : Equiv.Perm V} (hσ : IsCyclePerm σ) {a j : V}
    (hsame : SameOrbit σ a j)
    (hja : j ≠ a) (hjb : j ≠ σ a) (hℓa : σ j ≠ a) (hℓb : σ j ≠ σ a) :
    ∃ (τ : Equiv.Perm V) (hτ : IsCyclePerm τ),
      numCycles (permGraph hτ) = numCycles (permGraph hσ) ∧
      (∀ u v, (permGraph hτ).Adj u v →
        ((permGraph hσ).Adj u v ∧ s(u, v) ≠ s(a, σ a)) ∨ s(u, v) = s(a, j) ∨ s(u, v) = s(σ a, σ j)) ∧
      (∀ u v, (permGraph hσ).Adj u v →
        s(u, v) ≠ s(a, σ a) → s(u, v) ≠ s(j, σ j) → (permGraph hτ).Adj u v) := by
  let b := σ a
  let ℓ := σ j
  let m := permPeriod σ a
  have hm_pos : 0 < m := permPeriod_pos σ a
  have hm_eq : (σ ^ m) a = a := perm_pow_period σ a
  -- Find k with 1 ≤ k < m and (σ ^ k) a = j
  rcases hsame with ⟨k₀, hk₀⟩
  have hsame_aj : SameOrbit σ a j := ⟨k₀, hk₀⟩
  let k := k₀ % m
  have hk_lt : k < m := Nat.mod_lt k₀ hm_pos
  have hk_eq : (σ ^ k) a = j := by rw [← perm_pow_mod_period σ a k₀]; exact hk₀
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, pow_zero] at hk_eq
    exact hja hk_eq.symm
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have : k = 1 := by omega
    rw [this, pow_one] at hk_eq
    exact hjb hk_eq.symm
  have hℓ_eq : (σ ^ (k + 1)) a = ℓ := by
    rw [pow_succ', Equiv.Perm.mul_apply, hk_eq]
  have hk_le : k + 2 ≤ m := by
    by_contra hgt
    have : k + 1 = m := by omega
    rw [this, hm_eq] at hℓ_eq
    exact hℓa hℓ_eq.symm
  have hm4 : 4 ≤ m := by omega
  -- Define Arc1 = {σ^1 a, ..., σ^k a} and Arc2 = {σ^{k+1} a, ..., σ^m a}
  let InArc1 (v : V) : Prop := ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ (σ ^ t) a = v
  let InArc2 (v : V) : Prop := ∃ t : ℕ, k + 1 ≤ t ∧ t ≤ m ∧ (σ ^ t) a = v
  have hdisj : ∀ v, ¬ (InArc1 v ∧ InArc2 v) := by
    rintro v ⟨⟨t₁, ht1a, ht1b, he1⟩, ⟨t₂, ht2a, ht2b, he2⟩⟩
    have := perm_pow_inj_period σ a ht1a (by omega) (by omega) ht2b (he1.trans he2.symm)
    omega
  have hmem_orb : ∀ v, SameOrbit σ a v ↔ InArc1 v ∨ InArc2 v := by
    intro v
    constructor
    · rintro ⟨r, rfl⟩
      rw [perm_pow_mod_period σ a r]
      let r' := r % m
      have hr' : r' < m := Nat.mod_lt r hm_pos
      by_cases h0 : r' = 0
      · right; refine ⟨m, by omega, le_refl m, ?_⟩
        change (σ ^ m) a = (σ ^ r') a
        rw [h0, pow_zero, hm_eq]; rfl
      · by_cases hle : r' ≤ k
        · left; exact ⟨r', by omega, hle, rfl⟩
        · right; exact ⟨r', by omega, by omega, rfl⟩
    · rintro (⟨t, _, _, rfl⟩ | ⟨t, _, _, rfl⟩) <;> exact ⟨t, rfl⟩
  have hIn2_a : InArc2 a := ⟨m, by omega, le_refl m, hm_eq⟩
  have hIn2_ℓ : InArc2 ℓ := ⟨k + 1, le_refl _, by omega, hℓ_eq⟩
  have hIn1_b : InArc1 b := ⟨1, le_refl 1, by omega, by simp [b]⟩
  have hIn1_j : InArc1 j := ⟨k, hk1, le_refl k, hk_eq⟩
  have ha_ne_b : a ≠ b := (hσ.1 a).symm
  have hj_ne_ℓ : j ≠ ℓ := (hσ.1 j).symm
  -- Helper lemmas for moving along σ and σ.symm inside Arc1 and Arc2
  have hsymm_pow : ∀ t : ℕ, 1 ≤ t → σ.symm ((σ ^ t) a) = (σ ^ (t - 1)) a := by
    intro t ht
    have h1 : (σ ^ t) a = σ ((σ ^ (t - 1)) a) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega]
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [h1, σ.symm_apply_apply]
  have hIn2_step_back : ∀ v, InArc2 v → v ≠ ℓ →
      InArc2 (σ.symm v) ∧ σ.symm v ≠ a ∧ σ.symm v ≠ b := by
    rintro v ⟨t, ht1, ht2, rfl⟩ hne
    have ht_ge : k + 2 ≤ t := by
      by_contra hlt
      have heq : t = k + 1 := by omega
      exact hne (heq ▸ hℓ_eq)
    rw [hsymm_pow t (by omega)]
    have hmem2 : InArc2 ((σ ^ (t - 1)) a) := ⟨t - 1, by omega, by omega, rfl⟩
    refine ⟨hmem2, ?_, ?_⟩
    · intro ha'
      have := perm_pow_inj_period σ a (by omega) (by omega) (by omega) (le_refl m) (ha'.trans hm_eq.symm)
      omega
    · intro hb'
      exact hdisj b ⟨hIn1_b, hb' ▸ hmem2⟩
  have hIn2_step_fwd : ∀ v, InArc2 v → v ≠ a →
      InArc2 (σ v) ∧ σ v ≠ j ∧ σ v ≠ ℓ := by
    rintro v ⟨t, ht1, ht2, rfl⟩ hne
    have ht_lt : t < m := by
      by_contra hge
      have heq : t = m := by omega
      exact hne (heq ▸ hm_eq)
    have hstep : σ ((σ ^ t) a) = (σ ^ (t + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hstep]
    have hmem2 : InArc2 ((σ ^ (t + 1)) a) := ⟨t + 1, by omega, by omega, rfl⟩
    refine ⟨hmem2, ?_, ?_⟩
    · intro hj'
      exact hdisj j ⟨hIn1_j, hj' ▸ hmem2⟩
    · intro hℓ'
      have := perm_pow_inj_period σ a (by omega) (by omega) (by omega) (by omega) (hℓ'.trans hℓ_eq.symm)
      omega
  have hNotIn2_step_fwd : ∀ v, ¬ InArc2 v → v ≠ j →
      ¬ InArc2 (σ v) ∧ σ v ≠ a ∧ σ v ≠ b := by
    intro v hnot2 hnej
    by_cases horb : SameOrbit σ a v
    · have h1 : InArc1 v := ((hmem_orb v).mp horb).resolve_right hnot2
      rcases h1 with ⟨t, ht1, ht2, rfl⟩
      have ht_lt : t < k := by
        by_contra hge
        have heq : t = k := by omega
        exact hnej (heq ▸ hk_eq)
      have hstep : σ ((σ ^ t) a) = (σ ^ (t + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]
      have hmem1 : InArc1 ((σ ^ (t + 1)) a) := ⟨t + 1, by omega, by omega, rfl⟩
      refine ⟨fun h2 => hdisj _ ⟨hmem1, h2⟩, ?_, ?_⟩
      · intro ha'; exact hdisj a ⟨ha' ▸ hmem1, hIn2_a⟩
      · intro hb'
        have := perm_pow_inj_period σ a (by omega) (by omega) (le_refl 1) (by omega)
          (hb'.trans (by simp [b]))
        omega
    · have horb' : ¬ SameOrbit σ a (σ v) := fun h => horb (h.trans (SameOrbit.step v).symm)
      refine ⟨fun h2 => horb' ((hmem_orb _).mpr (Or.inr h2)),
              fun ha' => horb' (ha' ▸ SameOrbit.refl σ a),
              fun hb' => horb' (hb' ▸ SameOrbit.step a)⟩
  have hNotIn2_step_back : ∀ v, ¬ InArc2 v → v ≠ b →
      ¬ InArc2 (σ.symm v) ∧ σ.symm v ≠ j ∧ σ.symm v ≠ ℓ := by
    intro v hnot2 hneb
    by_cases horb : SameOrbit σ a v
    · have h1 : InArc1 v := ((hmem_orb v).mp horb).resolve_right hnot2
      rcases h1 with ⟨t, ht1, ht2, rfl⟩
      have ht_ge : 2 ≤ t := by
        by_contra hlt
        have heq : t = 1 := by omega
        exact hneb (heq ▸ by simp [b])
      rw [hsymm_pow t (by omega)]
      have hmem1 : InArc1 ((σ ^ (t - 1)) a) := ⟨t - 1, by omega, by omega, rfl⟩
      refine ⟨fun h2 => hdisj _ ⟨hmem1, h2⟩, ?_, ?_⟩
      · intro hj'
        have := perm_pow_inj_period σ a (by omega) (by omega) hk1 (by omega) (hj'.trans hk_eq.symm)
        omega
      · intro hℓ'; exact hdisj ℓ ⟨hℓ' ▸ hmem1, hIn2_ℓ⟩
    · have horb' : ¬ SameOrbit σ a (σ.symm v) := fun h => horb (h.trans (SameOrbit.step_symm σ v).symm)
      refine ⟨fun h2 => horb' ((hmem_orb _).mpr (Or.inr h2)),
              fun hj' => horb' (hj' ▸ hsame_aj),
              fun hℓ' => horb' (hℓ' ▸ hsame_aj.trans (SameOrbit.step j))⟩
  -- Define τ explicitly as an Equiv.Perm V
  let τ : Equiv.Perm V := {
    toFun := fun v =>
      if v = j then a
      else if v = ℓ then b
      else if InArc2 v then σ.symm v
      else σ v
    invFun := fun v =>
      if v = a then j
      else if v = b then ℓ
      else if InArc2 v then σ v
      else σ.symm v
    left_inv := fun v => by
      by_cases hvj : v = j
      · subst hvj; simp
      · by_cases hvℓ : v = ℓ
        · subst hvℓ; simp [hvj, ha_ne_b.symm]
        · by_cases hv2 : InArc2 v
          · rcases hIn2_step_back v hv2 hvℓ with ⟨h2', hna, hnb⟩
            simp [hvj, hvℓ, hv2, h2', hna, hnb]
          · rcases hNotIn2_step_fwd v hv2 hvj with ⟨hn2', hna, hnb⟩
            simp [hvj, hvℓ, hv2, hn2', hna, hnb]
    right_inv := fun v => by
      by_cases hva : v = a
      · subst hva; simp
      · by_cases hvb : v = b
        · subst hvb; simp [hva, hj_ne_ℓ.symm]
        · by_cases hv2 : InArc2 v
          · rcases hIn2_step_fwd v hv2 hva with ⟨h2', hnj, hnℓ⟩
            simp [hva, hvb, hv2, h2', hnj, hnℓ]
          · rcases hNotIn2_step_back v hv2 hvb with ⟨hn2', hnj, hnℓ⟩
            simp [hva, hvb, hv2, hn2', hnj, hnℓ]
  }
  -- Explicit orbit parametrization g r = (τ ^ r) b for 0 ≤ r < m
  let g : ℕ → V := fun r => if r < k then (σ ^ (r + 1)) a else (σ ^ (m + k - r)) a
  have hg_pow : ∀ r : ℕ, r < m → (τ ^ r) b = g r := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [g, b, (show 0 < k by omega)]
    | succ r ih =>
      intro hr
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      dsimp only [g, τ, Equiv.coe_fn_mk]
      by_cases hrk : r + 1 < k
      · have hrk' : r < k := by omega
        simp only [hrk, hrk', ↓reduceIte]
        have h1 : InArc1 ((σ ^ (r + 1)) a) := ⟨r + 1, by omega, by omega, rfl⟩
        have hn2 : ¬ InArc2 ((σ ^ (r + 1)) a) := fun h2 => hdisj _ ⟨h1, h2⟩
        have hnj : (σ ^ (r + 1)) a ≠ j := by
          intro h
          have := perm_pow_inj_period σ a (by omega) (by omega) hk1 (by omega) (h.trans hk_eq.symm)
          omega
        have hnℓ : (σ ^ (r + 1)) a ≠ ℓ := fun h => hdisj ℓ ⟨h ▸ h1, hIn2_ℓ⟩
        simp only [hnj, hnℓ, hn2, ↓reduceIte]
        rw [pow_succ' σ (r + 1), Equiv.Perm.mul_apply]
      · by_cases hreq : r + 1 = k
        · have hrk' : r < k := by omega
          simp only [hrk, hrk', ↓reduceIte]
          have hj_cur : (σ ^ (r + 1)) a = j := by rw [hreq, hk_eq]
          simp only [hj_cur, ↓reduceIte]
          have hsub : m + k - (r + 1) = m := by omega
          rw [hsub, hm_eq]
        · have hrk' : ¬ r < k := by omega
          simp only [hrk, hrk', ↓reduceIte]
          have h2 : InArc2 ((σ ^ (m + k - r)) a) := ⟨m + k - r, by omega, by omega, rfl⟩
          have hnj : (σ ^ (m + k - r)) a ≠ j := fun h => hdisj j ⟨hIn1_j, h ▸ h2⟩
          have hnℓ : (σ ^ (m + k - r)) a ≠ ℓ := by
            intro h
            have := perm_pow_inj_period σ a (by omega) (by omega) (by omega) (by omega) (h.trans hℓ_eq.symm)
            omega
          simp only [hnj, hnℓ, h2, ↓reduceIte]
          rw [hsymm_pow (m + k - r) (by omega)]
          have hsub : m + k - r - 1 = m + k - (r + 1) := by omega
          rw [hsub]
  have hτ_period : (τ ^ m) b = b := by
    have hprev : (τ ^ (m - 1)) b = ℓ := by
      rw [hg_pow (m - 1) (by omega)]
      dsimp only [g]
      have hnlt : ¬ m - 1 < k := by omega
      simp only [hnlt, ↓reduceIte]
      have hsub : m + k - (m - 1) = k + 1 := by omega
      rw [hsub, hℓ_eq]
    have hstep : (τ ^ m) b = τ ((τ ^ (m - 1)) b) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hstep, hprev]
    simp [τ, hj_ne_ℓ.symm]
  have hg_inj : ∀ r₁ r₂ : ℕ, r₁ < m → r₂ < m → g r₁ = g r₂ → r₁ = r₂ := by
    intro r₁ r₂ hr1 hr2 heq
    dsimp only [g] at heq
    by_cases h1 : r₁ < k <;> by_cases h2 : r₂ < k
    · simp only [h1, h2, ↓reduceIte] at heq
      have := perm_pow_inj_period σ a (by omega) (by omega) (by omega) (by omega) heq
      omega
    · simp only [h1, h2, ↓reduceIte] at heq
      exfalso
      exact hdisj ((σ ^ (r₁ + 1)) a)
        ⟨⟨r₁ + 1, by omega, by omega, rfl⟩, ⟨m + k - r₂, by omega, by omega, heq.symm⟩⟩
    · simp only [h1, h2, ↓reduceIte] at heq
      exfalso
      exact hdisj ((σ ^ (r₂ + 1)) a)
        ⟨⟨r₂ + 1, by omega, by omega, rfl⟩, ⟨m + k - r₁, by omega, by omega, heq⟩⟩
    · simp only [h1, h2, ↓reduceIte] at heq
      have := perm_pow_inj_period σ a (by omega) (by omega) (by omega) (by omega) heq
      omega
  have hg_surj : ∀ v, SameOrbit σ a v → ∃ r < m, g r = v := by
    intro v hv
    rcases (hmem_orb v).mp hv with ⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩
    · refine ⟨t - 1, by omega, ?_⟩
      dsimp only [g]
      have hlt : t - 1 < k := by omega
      simp only [hlt, ↓reduceIte]
      have : t - 1 + 1 = t := by omega
      rw [this]
    · refine ⟨m + k - t, by omega, ?_⟩
      dsimp only [g]
      have hnlt : ¬ m + k - t < k := by omega
      simp only [hnlt, ↓reduceIte]
      have : m + k - (m + k - t) = t := by omega
      rw [this]
  have hτ_mod : ∀ n : ℕ, (τ ^ n) b = g (n % m) := by
    intro n
    have hmul : ∀ q : ℕ, (τ ^ (m * q)) b = b := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hτ_period, ih]
    conv_lhs => rw [← Nat.div_add_mod n m]
    rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    exact hg_pow (n % m) (Nat.mod_lt n hm_pos)
  have hτ_out : ∀ x, ¬ SameOrbit σ a x → ∀ r : ℕ, (τ ^ r) x = (σ ^ r) x := by
    intro x hx r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      have hxr : ¬ SameOrbit σ a ((σ ^ r) x) := fun h => hx (h.trans ⟨r, rfl⟩ |> fun _ =>
        h.trans (SameOrbit.symm ⟨r, rfl⟩))
      have hnj : (σ ^ r) x ≠ j := fun h => hxr (h ▸ hsame_aj)
      have hnℓ : (σ ^ r) x ≠ ℓ := fun h => hxr (h ▸ hsame_aj.trans (SameOrbit.step j))
      have hn2 : ¬ InArc2 ((σ ^ r) x) := fun h2 => hxr ((hmem_orb _).mpr (Or.inr h2))
      simp [τ, hnj, hnℓ, hn2]
  -- Prove IsCyclePerm τ
  have hτ : IsCyclePerm τ := by
    constructor
    · intro v
      by_cases hv : SameOrbit σ a v
      · rcases hg_surj v hv with ⟨r, hr, rfl⟩
        conv_lhs => rw [← hg_pow r hr]
        rw [← Equiv.Perm.mul_apply, ← pow_succ', hτ_mod]
        intro heq
        have hmod := hg_inj ((r + 1) % m) r (Nat.mod_lt _ hm_pos) hr heq
        by_cases hlt : r + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have : r + 1 = m := by omega
          rw [this, Nat.mod_self] at hmod; omega
      · have h1 := hτ_out v hv 1
        simp only [pow_one] at h1
        rw [h1]; exact hσ.1 v
    · intro v
      by_cases hv : SameOrbit σ a v
      · rcases hg_surj v hv with ⟨r, hr, rfl⟩
        have h2 : τ (τ (g r)) = (τ ^ (r + 2)) b := by
          rw [← hg_pow r hr, show r + 2 = (r + 1) + 1 by omega,
              pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        rw [h2, hτ_mod]
        intro heq
        have hmod := hg_inj ((r + 2) % m) r (Nat.mod_lt _ hm_pos) hr heq
        by_cases hlt : r + 2 < m
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have hsub : (r + 2) % m = r + 2 - m := by
            have hadd : r + 2 = (r + 2 - m) + m := by omega
            conv_lhs => rw [hadd]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega
      · have h2 := hτ_out v hv 2
        simp only [pow_two, Equiv.Perm.mul_apply] at h2
        rw [h2]; exact hσ.2 v
  -- SameOrbit τ x y ↔ SameOrbit σ x y!
  have hsame_orb : ∀ x y : V, SameOrbit τ x y ↔ SameOrbit σ x y := by
    intro x y
    by_cases hx : SameOrbit σ a x
    · rcases hg_surj x hx with ⟨rx, hrx, rfl⟩
      have hτ_bx : SameOrbit τ b (g rx) := ⟨rx, hg_pow rx hrx⟩
      constructor
      · rintro ⟨d, rfl⟩
        have hd : (τ ^ d) (g rx) = g ((rx + d) % m) := by
          rw [← hg_pow rx hrx, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, hτ_mod]
        rw [hd]
        have horb_g : SameOrbit σ a (g ((rx + d) % m)) := by
          dsimp only [g]
          split_ifs
          · exact ⟨(rx + d) % m + 1, rfl⟩
          · exact ⟨m + k - (rx + d) % m, rfl⟩
        exact hx.symm.trans horb_g
      · intro hxy
        rcases hg_surj y (hx.trans hxy) with ⟨ry, hry, rfl⟩
        have hτ_by : SameOrbit τ b (g ry) := ⟨ry, hg_pow ry hry⟩
        exact hτ_bx.symm.trans hτ_by
    · constructor
      · rintro ⟨d, rfl⟩; exact ⟨d, (hτ_out x hx d).symm⟩
      · rintro ⟨d, rfl⟩; exact ⟨d, hτ_out x hx d⟩
  -- Hence numCycles (permGraph hτ) = numCycles (permGraph hσ)!
  have hnum : numCycles (permGraph hτ) = numCycles (permGraph hσ) := by
    unfold numCycles
    refine Fintype.card_congr
      { toFun := SimpleGraph.ConnectedComponent.lift
          (fun v => (permGraph hσ).connectedComponentMk v)
          (fun u v w _ => SimpleGraph.ConnectedComponent.sound
            ((sameOrbit_iff_reachable hσ u v).mp ((hsame_orb u v).mp
              ((sameOrbit_iff_reachable hτ u v).mpr ⟨w⟩))))
        invFun := SimpleGraph.ConnectedComponent.lift
          (fun v => (permGraph hτ).connectedComponentMk v)
          (fun u v w _ => SimpleGraph.ConnectedComponent.sound
            ((sameOrbit_iff_reachable hτ u v).mp ((hsame_orb u v).mpr
              ((sameOrbit_iff_reachable hσ u v).mpr ⟨w⟩))))
        left_inv := fun c => by
          induction c using SimpleGraph.ConnectedComponent.ind with | _ v => rfl
        right_inv := fun c => by
          induction c using SimpleGraph.ConnectedComponent.ind with | _ v => rfl }
  -- Edge bounds
  have hedge_le : ∀ u v, (permGraph hτ).Adj u v →
      ((permGraph hσ).Adj u v ∧ s(u, v) ≠ s(a, b)) ∨ s(u, v) = s(a, j) ∨ s(u, v) = s(b, ℓ) := by
    have hstep : ∀ x, ((permGraph hσ).Adj x (τ x) ∧ s(x, τ x) ≠ s(a, b)) ∨
        s(x, τ x) = s(a, j) ∨ s(x, τ x) = s(b, ℓ) := by
      intro x
      dsimp only [τ, Equiv.coe_fn_mk]
      by_cases hxj : x = j
      · subst hxj; simp [Sym2.eq_swap]
      · by_cases hxℓ : x = ℓ
        · subst hxℓ; simp [hxj, Sym2.eq_swap]
        · by_cases hx2 : InArc2 x
          · simp only [hxj, hxℓ, hx2, ↓reduceIte]
            left
            refine ⟨permGraph_adj_symm_apply hσ x, ?_⟩
            intro hsym
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨rfl, h2⟩ | ⟨rfl, _⟩
            · exact hσ.ne_symm x h2.symm
            · exact hdisj b ⟨hIn1_b, hx2⟩
          · simp only [hxj, hxℓ, hx2, ↓reduceIte]
            left
            refine ⟨permGraph_adj_apply hσ x, ?_⟩
            intro hsym
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨rfl, _⟩ | ⟨rfl, h2⟩
            · exact hx2 hIn2_a
            · exact hσ.2 a h2
    intro u v huv
    rcases huv with rfl | rfl
    · exact hstep u
    · rcases hstep v with ⟨h1, hne⟩ | h2 | h3
      · exact Or.inl ⟨((permGraph hσ).adj_comm _ _).mp h1, by rw [Sym2.eq_swap]; exact hne⟩
      · exact Or.inr (Or.inl (by rw [Sym2.eq_swap]; exact h2))
      · exact Or.inr (Or.inr (by rw [Sym2.eq_swap]; exact h3))
  have hedge_keep : ∀ u v, (permGraph hσ).Adj u v →
      s(u, v) ≠ s(a, b) → s(u, v) ≠ s(j, ℓ) → (permGraph hτ).Adj u v := by
    have hstep : ∀ x, x ≠ a → x ≠ j → (permGraph hτ).Adj x (σ x) := by
      intro x hxa hxj
      by_cases hx2 : InArc2 x
      · rcases hIn2_step_fwd x hx2 hxa with ⟨h2', hnj', hnℓ'⟩
        right
        dsimp only [τ, Equiv.coe_fn_mk]
        simp [hnj', hnℓ', h2']
      · have hxℓ : x ≠ ℓ := fun h => hx2 (h ▸ hIn2_ℓ)
        left
        dsimp only [τ, Equiv.coe_fn_mk]
        simp [hxj, hxℓ, hx2]
    intro u v huv hne1 hne2
    rcases huv with rfl | rfl
    · exact hstep u (fun h => hne1 (by subst h; rfl)) (fun h => hne2 (by subst h; rfl))
    · exact ((permGraph hτ).adj_comm _ _).mp
        (hstep v (fun h => hne1 (by subst h; exact Sym2.eq_swap))
                 (fun h => hne2 (by subst h; exact Sym2.eq_swap)))
  exact ⟨τ, hτ, hnum, hedge_le, hedge_keep⟩

/-! ## 2. Case 3a: Closing a Path `L` with `|V(L)| ≥ 3` (`¬ D.Adj u z`) -/

/-- **Case 3a (`review/MANUSCRITO.md`, §3):**
Any spanning subgraph `D ≤ G` with two distinct degree-1 endpoints `u ≠ z` that are NOT adjacent
in `D` (`¬ D.Adj u z`, i.e., `|V(L)| ≥ 3`) and all other vertices of degree 2 can be closed under
`IsDirac G` into a spanning 2-factor `T` of `G` with:
- `numCycles T ≤ numCycles D`,
- `|H \ T| ≤ |H \ D| + 1`, and
- `|C \ T| ≤ |C \ D| + 1` (hence `β(T, C) ≤ |C \ D| + 1`). -/
theorem close_long_path [Fintype V] {G D : SimpleGraph V} (hD : IsDirac G)
    {H C : List V} (_hH : IsHamCycle G H) (hC : IsHamCycle G C)
    {u z : V} (huz : u ≠ z) (hnadj : ¬ D.Adj u z)
    (hle : D ≤ G) (hdeg_u : D.degree u = 1) (hdeg_z : D.degree z = 1)
    (hdeg_other : ∀ v : V, v ≠ u → v ≠ z → D.degree v = 2) :
    ∃ T : SimpleGraph V, IsTwoFactor G T ∧
      numCycles T ≤ numCycles D ∧
      edgeBeta (cycleEdgeFinset H) T.edgeFinset ≤ (cycleEdgeFinset H \ D.edgeFinset).card + 1 ∧
      edgeBeta T.edgeFinset (cycleEdgeFinset C) ≤ (cycleEdgeFinset C \ D.edgeFinset).card + 1 := by
  -- Build virtual 2-factor D_virt = D + {s(u, z)}
  let E_virt : Finset (Sym2 V) := insert s(u, z) D.edgeFinset
  let D_virt : SimpleGraph V := graphOfFinset E_virt
  have huz_nmem : s(u, z) ∉ D.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hnadj
  have hE_virt_nd : ∀ e ∈ E_virt, ¬ e.IsDiag := by
    intro e he
    rw [Finset.mem_insert] at he
    rcases he with rfl | hmem
    · simp [huz]
    · rw [SimpleGraph.mem_edgeFinset] at hmem; exact D.not_isDiag_of_mem_edgeSet hmem
  have hD_virt_edges : D_virt.edgeFinset = insert s(u, z) D.edgeFinset := by
    dsimp only [D_virt]
    exact graphOfFinset_edgeFinset E_virt hE_virt_nd
  have hD_le_virt : D ≤ D_virt := by
    intro a b hab
    rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hD_virt_edges]
    exact Finset.mem_insert_of_mem (SimpleGraph.mem_edgeFinset.mpr hab)
  have hnc_virt : numCycles D_virt ≤ numCycles D := numCycles_le_of_le hD_le_virt
  have hD_virt_deg : ∀ v : V, D_virt.degree v = 2 := by
    intro v
    have hupd := degree_edge_update D ∅ {s(u, z)} (Finset.empty_subset _)
      (Finset.disjoint_singleton_left.mpr huz_nmem)
      (by intro e he; rw [Finset.mem_singleton] at he; subst he; simp [huz]) v
    have hset : (D.edgeFinset \ ∅) ∪ {s(u, z)} = E_virt := by
      simp [E_virt]
    rw [hset] at hupd
    have hinc_emp : incCount (∅ : Finset (Sym2 V)) v = 0 := by simp [incCount]
    have hinc_uz : incCount ({s(u, z)} : Finset (Sym2 V)) v =
        (if u = v then 1 else 0) + (if z = v then 1 else 0) := incCount_singleton huz v
    rw [hinc_emp, hinc_uz] at hupd
    dsimp only [D_virt]
    by_cases hvu : v = u
    · subst hvu; simp [huz.symm, hdeg_u] at hupd; omega
    · by_cases hvz : v = z
      · subst hvz; simp [huz, hdeg_z] at hupd; omega
      · have h2 := hdeg_other v hvu hvz
        simp [Ne.symm hvu, Ne.symm hvz, h2] at hupd; omega
  have hD_virt_tf : IsTwoFactor ⊤ D_virt := ⟨fun _ _ h => D_virt.ne_of_adj h, hD_virt_deg⟩
  -- Helper to bound edgeBeta H T and edgeBeta T C when D \ {e₀} ⊆ T
  have hcard_C : (cycleEdgeFinset C).card = Fintype.card V := by
    rw [← hamCycleGraph_edgeFinset hC.1.1 hC.2.1]; exact hC.toTwoFactor.card_edgeFinset
  by_cases hGuz : G.Adj u z
  · -- Direct closure: T = D_virt ≤ G!
    have hT_tf : IsTwoFactor G D_virt := by
      refine ⟨fun a b hab => ?_, hD_virt_deg⟩
      have hmem : s(a, b) ∈ D_virt.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
      rw [hD_virt_edges, Finset.mem_insert] at hmem
      rcases hmem with hsym | hDmem
      · rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hGuz
        · exact (G.adj_comm _ _).mp hGuz
      · exact hle (SimpleGraph.mem_edgeFinset.mp hDmem)
    refine ⟨D_virt, hT_tf, hnc_virt, ?_, ?_⟩
    · unfold edgeBeta
      have hsub : cycleEdgeFinset H \ D_virt.edgeFinset ⊆ cycleEdgeFinset H \ D.edgeFinset := by
        rw [hD_virt_edges]
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _)
      exact le_trans (Finset.card_le_card hsub) (Nat.le_succ _)
    · rw [edgeBeta_symm (by rw [hT_tf.card_edgeFinset, hcard_C])]
      unfold edgeBeta
      have hsub : cycleEdgeFinset C \ D_virt.edgeFinset ⊆ cycleEdgeFinset C \ D.edgeFinset := by
        rw [hD_virt_edges]
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _)
      exact le_trans (Finset.card_le_card hsub) (Nat.le_succ _)
  · -- Re-gluing closure (¬ G.Adj u z): orient D_virt as σ with σ u = z!
    rcases hD_virt_tf.exists_cyclePerm with ⟨σ₀, hσ₀, hσ₀_eq⟩
    have huz_virt : (permGraph hσ₀).Adj u z := by
      rw [hσ₀_eq, ← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hD_virt_edges]
      exact Finset.mem_insert_self _ _
    have hex_σ : ∃ (σ : Equiv.Perm V) (hσ : IsCyclePerm σ), permGraph hσ = D_virt ∧ σ u = z := by
      rcases huz_virt with h1 | h2
      · exact ⟨σ₀, hσ₀, hσ₀_eq, h1⟩
      · refine ⟨revComp σ₀ u, revComp_isCyclePerm hσ₀ u, ?_, ?_⟩
        · rw [revComp_permGraph hσ₀ u, hσ₀_eq]
        · dsimp only [revComp, Equiv.coe_fn_mk]
          simp only [SameOrbit.refl, ↓reduceIte]
          rw [← h2, σ₀.symm_apply_apply]
    rcases hex_σ with ⟨σ, hσ, hσ_eq, hσu⟩
    -- Dirac pigeonhole on N_G(u) and σ⁻¹(N_G(z)) inside Finset.univ.erase u!
    let S₁ : Finset V := G.neighborFinset u
    let S₂ : Finset V := (G.neighborFinset z).map σ.symm.toEmbedding
    have hS1_card : S₁.card = G.degree u := SimpleGraph.card_neighborFinset_eq_degree G u
    have hS2_card : S₂.card = G.degree z := by
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    have hS1_sub : S₁ ⊆ Finset.univ.erase u := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hx).symm, Finset.mem_univ x⟩
    have hS2_sub : S₂ ⊆ Finset.univ.erase u := by
      intro x hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hEq
      change σ.symm y = u at hEq
      have hyz : y = z := by
        calc y = σ (σ.symm y) := (σ.apply_symm_apply y).symm
          _ = σ u := by rw [hEq]
          _ = z := hσu
      exact G.ne_of_adj hy hyz.symm
    have hinter_pos : 0 < (S₁ ∩ S₂).card := by
      have hunion_le : (S₁ ∪ S₂).card ≤ (Finset.univ.erase u : Finset V).card :=
        Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
      have herase : (Finset.univ.erase u : Finset V).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have hinc := Finset.card_union_add_card_inter S₁ S₂
      have hDu := hD u
      have hDz := hD z
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    rcases Finset.card_pos.mp hinter_pos with ⟨j, hj⟩
    rw [Finset.mem_inter] at hj
    have huj : G.Adj u j := (SimpleGraph.mem_neighborFinset G u j).mp hj.1
    let ℓ := σ j
    have hzℓ : G.Adj z ℓ := by
      rcases Finset.mem_map.mp hj.2 with ⟨y, hy, hyj⟩
      change σ.symm y = j at hyj
      have hyℓ : y = ℓ := by
        calc y = σ (σ.symm y) := (σ.apply_symm_apply y).symm
          _ = σ j := by rw [hyj]
      rw [← hyℓ]
      exact (SimpleGraph.mem_neighborFinset G z y).mp hy
    have hju : j ≠ u := (G.ne_of_adj huj).symm
    have hjz : j ≠ z := fun h => hGuz (h ▸ huj)
    have hℓz : ℓ ≠ z := (G.ne_of_adj hzℓ).symm
    have hℓu : ℓ ≠ u := fun h => hGuz ((G.adj_comm _ _).mp (h ▸ hzℓ))
    -- Helper: once we have τ with IsCyclePerm τ, numCycles ≤ numCycles D_virt,
    -- edges in D_virt ∪ {uj, zℓ} (with s(u, z) NOT in permGraph hτ? Wait: s(u, z) is NOT needed
    -- to be excluded IF we know permGraph hτ ≤ G; wait, s(u,z) ∉ G so we MUST verify edges of τ are in G!),
    -- and every edge of D except s(j, ℓ) is in permGraph hτ!
    have hfinish : ∀ (τ : Equiv.Perm V) (hτ : IsCyclePerm τ),
        numCycles (permGraph hτ) ≤ numCycles (permGraph hσ) →
        (∀ a b, (permGraph hτ).Adj a b →
          ((permGraph hσ).Adj a b ∧ s(a, b) ≠ s(u, z)) ∨ s(a, b) = s(u, j) ∨ s(a, b) = s(z, ℓ)) →
        (∀ a b, (permGraph hσ).Adj a b → s(a, b) ≠ s(u, z) → s(a, b) ≠ s(j, ℓ) →
          (permGraph hτ).Adj a b) →
        ∃ T : SimpleGraph V, IsTwoFactor G T ∧
          numCycles T ≤ numCycles D ∧
          edgeBeta (cycleEdgeFinset H) T.edgeFinset ≤ (cycleEdgeFinset H \ D.edgeFinset).card + 1 ∧
          edgeBeta T.edgeFinset (cycleEdgeFinset C) ≤ (cycleEdgeFinset C \ D.edgeFinset).card + 1 := by
      intro τ hτ hnc_τ hedge_in hedge_keep
      have hT_tf : IsTwoFactor G (permGraph hτ) := by
        refine ⟨fun a b hab => ?_, permGraph_degree hτ⟩
        rcases hedge_in a b hab with ⟨hσab, hne_uz⟩ | h1 | h2
        · have hmem : s(a, b) ∈ D_virt.edgeFinset := by
            rw [← hσ_eq]; exact SimpleGraph.mem_edgeFinset.mpr hσab
          rw [hD_virt_edges, Finset.mem_insert] at hmem
          exact hle (SimpleGraph.mem_edgeFinset.mp (hmem.resolve_left hne_uz))
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huj
          · exact (G.adj_comm _ _).mp huj
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hzℓ
          · exact (G.adj_comm _ _).mp hzℓ
      have hD_erase : D.edgeFinset.erase s(j, ℓ) ⊆ (permGraph hτ).edgeFinset := by
        intro e he
        rw [Finset.mem_erase] at he
        induction e using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        apply hedge_keep a b
        · rw [hσ_eq]; exact hD_le_virt (SimpleGraph.mem_edgeFinset.mp he.2)
        · intro heq; exact huz_nmem (heq ▸ he.2)
        · exact he.1
      have hsdiff_bound : ∀ S : Finset (Sym2 V),
          (S \ (permGraph hτ).edgeFinset).card ≤ (S \ D.edgeFinset).card + 1 := by
        intro S
        have hsub : S \ (permGraph hτ).edgeFinset ⊆ insert s(j, ℓ) (S \ D.edgeFinset) := by
          intro e he
          rw [Finset.mem_sdiff] at he
          rw [Finset.mem_insert, Finset.mem_sdiff]
          by_cases heq : e = s(j, ℓ)
          · exact Or.inl heq
          · right
            refine ⟨he.1, fun hDmem => he.2 (hD_erase (Finset.mem_erase.mpr ⟨heq, hDmem⟩))⟩
        exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      refine ⟨permGraph hτ, hT_tf, le_trans hnc_τ (hσ_eq ▸ hnc_virt), ?_, ?_⟩
      · exact hsdiff_bound (cycleEdgeFinset H)
      · rw [edgeBeta_symm (by rw [hT_tf.card_edgeFinset, hcard_C])]
        exact hsdiff_bound (cycleEdgeFinset C)
    -- Split on whether j is in u's orbit (on L) or in an accompanying cycle Q!
    by_cases horb : SameOrbit σ u j
    · -- Subcase (ii): j is on L → use exists_revArc!
      rcases exists_revArc hσ horb hju (hσu ▸ hjz) hℓu (hσu ▸ hℓz) with ⟨τ, hτ, hnum, hle_τ, hkeep_τ⟩
      exact hfinish τ hτ (le_of_eq hnum) (by simpa only [hσu] using hle_τ)
        (by simpa only [hσu] using hkeep_τ)
    · -- Subcase (i): j is in an accompanying cycle Q (¬ SameOrbit σ u j) → revComp + swap_merge!
      let σ₁ := revComp σ u
      have hσ₁ : IsCyclePerm σ₁ := revComp_isCyclePerm hσ u
      have hσ₁_eq : permGraph hσ₁ = permGraph hσ := revComp_permGraph hσ u
      have hσ₁_z : σ₁ z = u := by
        dsimp only [σ₁, revComp, Equiv.coe_fn_mk]
        have hz_orb : SameOrbit σ u z := hσu ▸ SameOrbit.step u
        simp only [hz_orb, ↓reduceIte]
        rw [← hσu, σ.symm_apply_apply]
      have hσ₁_j : σ₁ j = ℓ := by
        dsimp only [σ₁, revComp, Equiv.coe_fn_mk]
        simp only [horb, ↓reduceIte]
        rfl
      have hdiff1 : ¬ SameOrbit σ₁ z j := by
        intro h
        have hr : (permGraph hσ₁).Reachable z j := (sameOrbit_iff_reachable hσ₁ z j).mp h
        rw [hσ₁_eq, ← sameOrbit_iff_reachable hσ] at hr
        exact horb ((hσu ▸ SameOrbit.step u).trans hr)
      let τ := Equiv.swap (σ₁ z) (σ₁ j) * σ₁
      have hτ_z : τ z = ℓ := by simp [τ, hσ₁_j]
      have hτ_j : τ j = u := by simp [τ, hσ₁_z]
      have hτ_other : ∀ x, x ≠ z → x ≠ j → τ x = σ₁ x := by
        intro x h1 h2
        simp only [τ, Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (σ₁.injective h)) (fun h => h2 (σ₁.injective h))
      have hσ₁_orb_same : ∀ x y, SameOrbit σ₁ x y ↔ SameOrbit σ x y := by
        intro x y
        rw [sameOrbit_iff_reachable hσ₁, hσ₁_eq, ← sameOrbit_iff_reachable hσ]
      have hτ : IsCyclePerm τ := by
        constructor
        · intro v
          by_cases hvz : v = z
          · subst hvz; rw [hτ_z]; exact hℓz
          · by_cases hvj : v = j
            · subst hvj; rw [hτ_j]; exact hju.symm
            · rw [hτ_other v hvz hvj]; exact hσ₁.1 v
        · intro v
          by_cases hvz : v = z
          · rw [hvz, hτ_z, hτ_other ℓ hℓz (hσ.1 j)]
            intro h
            have h1 : SameOrbit σ ℓ z := (hσ₁_orb_same ℓ z).mp (h ▸ SameOrbit.step ℓ)
            exact horb ((hσu ▸ SameOrbit.step u).trans (h1.symm.trans (SameOrbit.step j).symm))
          · by_cases hvj : v = j
            · rw [hvj, hτ_j, hτ_other u huz hju.symm]
              intro h
              have h1 : SameOrbit σ u j := (hσ₁_orb_same u j).mp (h ▸ SameOrbit.step u)
              exact horb h1
            · rw [hτ_other v hvz hvj]
              by_cases h1 : σ₁ v = z
              · rw [h1, hτ_z]
                intro hℓv
                have : SameOrbit σ u j :=
                  (hσu ▸ SameOrbit.step u).trans
                    (((hσ₁_orb_same v z).mp (h1 ▸ SameOrbit.step v)).symm.trans
                      (hℓv ▸ (SameOrbit.step j).symm))
                exact horb this
              · by_cases h2 : σ₁ v = j
                · rw [h2, hτ_j]
                  intro huv
                  have : SameOrbit σ u j :=
                    huv ▸ ((hσ₁_orb_same v j).mp (h2 ▸ SameOrbit.step v))
                  exact horb this
                · rw [hτ_other (σ₁ v) h1 h2]; exact hσ₁.2 v
      have hnc_τ : numCycles (permGraph hτ) ≤ numCycles (permGraph hσ) := by
        have hm := numCycles_swap_merge hσ₁ hdiff1 hτ
        rw [hσ₁_eq] at hm
        omega
      apply hfinish τ hτ hnc_τ
      · intro a b hab
        have hstep : ∀ x, ((permGraph hσ).Adj x (τ x) ∧ s(x, τ x) ≠ s(u, z)) ∨
            s(x, τ x) = s(u, j) ∨ s(x, τ x) = s(z, ℓ) := by
          intro x
          by_cases hxz : x = z
          · subst hxz; rw [hτ_z]; exact Or.inr (Or.inr rfl)
          · by_cases hxj : x = j
            · subst hxj; rw [hτ_j]; exact Or.inr (Or.inl Sym2.eq_swap)
            · rw [hτ_other x hxz hxj]
              left
              refine ⟨by rw [← hσ₁_eq]; exact permGraph_adj_apply hσ₁ x, ?_⟩
              intro hsym
              rw [Sym2.eq_iff] at hsym
              rcases hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
              · rw [h1] at h2
                have hu_rev : σ₁ u = σ.symm u := by
                  dsimp only [σ₁, revComp, Equiv.coe_fn_mk]
                  simp only [SameOrbit.refl, ↓reduceIte]
                rw [hu_rev] at h2
                have : σ (σ u) = u := by rw [hσu, ← h2, σ.apply_symm_apply]
                exact hσ.2 u this
              · exact hxz h1
        rcases hab with rfl | rfl
        · exact hstep a
        · rcases hstep b with ⟨h1, hne⟩ | h2 | h3
          · exact Or.inl ⟨((permGraph hσ).adj_comm _ _).mp h1, by rw [Sym2.eq_swap]; exact hne⟩
          · exact Or.inr (Or.inl (by rw [Sym2.eq_swap]; exact h2))
          · exact Or.inr (Or.inr (by rw [Sym2.eq_swap]; exact h3))
      · intro a b hab hne_uz hne_jℓ
        rw [← hσ₁_eq] at hab
        have hstep : ∀ x, x ≠ z → x ≠ j → (permGraph hτ).Adj x (σ₁ x) := by
          intro x h1 h2; left; exact hτ_other x h1 h2
        rcases hab with rfl | rfl
        · exact hstep a (fun h => hne_uz (by subst h; rw [hσ₁_z, Sym2.eq_swap]))
                        (fun h => hne_jℓ (by subst h; rw [hσ₁_j]))
        · exact ((permGraph hτ).adj_comm _ _).mp
            (hstep b (fun h => hne_uz (by subst h; rw [hσ₁_z]))
                     (fun h => hne_jℓ (by subst h; rw [hσ₁_j, Sym2.eq_swap])))

/-! ## 3. Case 3b: Elongating a 1-Edge Path (`D.Adj u z`) via Handshaking Lemma -/

/-- Deleting one edge `s(h, b)` from a 2-regular connected component keeps `h` and `b`
reachable (proved cleanly via the handshaking parity lemma on the component of `h`). -/
lemma reachable_delete_edge_of_deg_two [Fintype V] {F : SimpleGraph V} {h b : V}
    (hadj : F.Adj h b) (hdeg2 : ∀ v : V, F.Reachable h v → F.degree v = 2) :
    (graphOfFinset (F.edgeFinset.erase s(h, b))).Reachable h b := by
  let F' : SimpleGraph V := graphOfFinset (F.edgeFinset.erase s(h, b))
  have hF'_edges : F'.edgeFinset = F.edgeFinset.erase s(h, b) := by
    dsimp only [F']
    apply graphOfFinset_edgeFinset
    intro e he
    have hmem := Finset.mem_of_mem_erase he
    rw [SimpleGraph.mem_edgeFinset] at hmem
    exact F.not_isDiag_of_mem_edgeSet hmem
  have hF'_le : F' ≤ F := by
    intro x y hxy
    have hmem : s(x, y) ∈ F'.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    rw [hF'_edges] at hmem
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase hmem)
  have hF'_deg : ∀ v : V,
      F'.degree v + (if h = v then 1 else 0) + (if b = v then 1 else 0) = F.degree v := by
    intro v
    have hhb_mem : s(h, b) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    have hupd := degree_edge_update F {s(h, b)} ∅ (Finset.singleton_subset_iff.mpr hhb_mem)
      (Finset.disjoint_empty_left _) (by simp) v
    have hset : (F.edgeFinset \ {s(h, b)}) ∪ ∅ = F.edgeFinset.erase s(h, b) := by
      ext e; simp [Finset.mem_erase, and_comm]
    rw [hset] at hupd
    have hinc_emp : incCount (∅ : Finset (Sym2 V)) v = 0 := by simp [incCount]
    have hinc_hb := incCount_singleton (F.ne_of_adj hadj) v
    rw [hinc_emp, hinc_hb] at hupd
    dsimp only [F']
    omega
  by_contra hnot
  -- Let S = {v : V | F'.Reachable h v}; induced subgraph F'.induce S has even degree sum,
  -- yet h has degree 1 and all other v ∈ S have degree 2!
  let S : Set V := {v : V | F'.Reachable h v}
  let Hsub : SimpleGraph S := F'.induce S
  have hsum_even := Hsub.sum_degrees_eq_twice_card_edges
  have hdeg_ind : ∀ x : S, Hsub.degree x = F'.degree x.1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwS : w ∈ S := x.2.trans (SimpleGraph.Adj.reachable hw)
      exact ⟨⟨w, hwS⟩, (SimpleGraph.mem_neighborFinset Hsub x ⟨w, hwS⟩).mpr hw, rfl⟩
  have hhS : h ∈ S := SimpleGraph.Reachable.refl h
  have hbS : b ∉ S := hnot
  have hdeg_val : ∀ x : S, Hsub.degree x = if x = ⟨h, hhS⟩ then 1 else 2 := by
    intro x
    rw [hdeg_ind x]
    have hreachF : F.Reachable h x.1 := x.2.map (SimpleGraph.Hom.ofLE hF'_le)
    have h2 : F.degree x.1 = 2 := hdeg2 x.1 hreachF
    have hxb : b ≠ x.1 := fun heq => hbS (heq ▸ x.2)
    have hf := hF'_deg x.1
    by_cases hxh : x = ⟨h, hhS⟩
    · subst hxh
      simp [hxb, h2] at hf ⊢
      omega
    · have hne : h ≠ x.1 := fun heq => hxh (Subtype.ext heq.symm)
      simp [hne, hxb, h2, hxh] at hf ⊢
      omega
  have hpos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨h, hhS⟩⟩
  have hsum_odd : ∑ x : S, Hsub.degree x = 2 * Fintype.card S - 1 := by
    let h_el : S := ⟨h, hhS⟩
    have hrew : ∑ x : S, Hsub.degree x = ∑ x : S, (if x = h_el then 1 else 2) :=
      Finset.sum_congr rfl (fun x _ => hdeg_val x)
    rw [hrew]
    have hsplit := Finset.add_sum_erase Finset.univ (fun x : S => if x = h_el then 1 else 2)
      (Finset.mem_univ h_el)
    simp only [↓reduceIte] at hsplit
    have hrest : ∑ x ∈ Finset.univ.erase h_el, (if x = h_el then 1 else 2) =
        ∑ _x ∈ Finset.univ.erase h_el, (2 : ℕ) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      simp [(Finset.mem_erase.mp hx).1]
    rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ] at hsplit
    omega
  omega

/-- **Unified §§2–3 Descent Theorem (`review/MANUSCRITO.md`, §§2–3):**
Given a Dirac graph `G` and two distinct Hamiltonian cycles `H, C` (`β(H, C) > 0`), there exists
a spanning 2-factor `T` of `G` such that:
- `β(H, T) + 3 * (numCycles T - 1) ≤ 10`, and
- `β(T, C) < β(H, C)`. -/
theorem exists_twoFactor_descent [Fintype V] {G : SimpleGraph V} (hD : IsDirac G)
    {H C : List V} (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hpos : 0 < edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C)) :
    ∃ T : SimpleGraph V, IsTwoFactor G T ∧
      edgeBeta (cycleEdgeFinset H) T.edgeFinset + 3 * (numCycles T - 1) ≤ 10 ∧
      edgeBeta T.edgeFinset (cycleEdgeFinset C) < edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) := by
  rcases exists_short_circuit_or_window hH hC hpos with ⟨T, hT, hbud, hdec⟩ | hw
  · exact ⟨T, hT, by omega, hdec⟩
  · rcases hw with ⟨w⟩
    by_cases huz_adj : w.D.Adj w.u w.z
    · -- Case 3b: |V(L)| = 2 (D.Adj u z) → elongate via target edge sh ∈ C leaving {u, z}!
      have hn3 : 3 ≤ C.length := hC.2.1
      have hC_pos : 0 < C.length := by omega
      -- {w.u, w.z} has size 2 < C.length, so some vertex of C lies outside {w.u, w.z}
      have hex_out : ∃ v₀ : V, v₀ ≠ w.u ∧ v₀ ≠ w.z := by
        have hcard : Fintype.card V = C.length := hC.1.length_eq.symm
        have hcard2 : ({w.u, w.z} : Finset V).card = 2 := Finset.card_pair w.huz
        have hlt : ({w.u, w.z} : Finset V).card < (Finset.univ : Finset V).card := by
          rw [Finset.card_univ]; omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨v₀, _, hv₀⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₀
        exact ⟨v₀, hv₀.1, hv₀.2⟩
      rcases hex_out with ⟨v₀, hv₀u, hv₀z⟩
      -- Walk along C from w.u to find the first step exiting {w.u, w.z}
      rcases List.mem_iff_getElem.mp (hC.1.2.1 w.u) with ⟨i₀, hi₀, hi₀_eq⟩
      rcases List.mem_iff_getElem.mp (hC.1.2.1 v₀) with ⟨j₀, hj₀, hj₀_eq⟩
      have hex_t : ∃ t : ℕ, t < C.length ∧
          C[(i₀ + t) % C.length]'(Nat.mod_lt _ hC_pos) ≠ w.u ∧
          C[(i₀ + t) % C.length]'(Nat.mod_lt _ hC_pos) ≠ w.z := by
        refine ⟨(j₀ + C.length - i₀) % C.length, Nat.mod_lt _ hC_pos, ?_⟩
        have hmod : (i₀ + (j₀ + C.length - i₀) % C.length) % C.length = j₀ := by
          rw [Nat.add_mod_mod]
          have : i₀ + (j₀ + C.length - i₀) = j₀ + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj₀]
        simp only [hmod, hj₀_eq]
        exact ⟨hv₀u, hv₀z⟩
      let t := Nat.find hex_t
      have ht_spec := Nat.find_spec hex_t
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have heq : t = 0 := by omega
        have hzero : C[(i₀ + t) % C.length]'(Nat.mod_lt _ hC_pos) ≠ w.u := ht_spec.2.1
        simp only [heq, Nat.add_zero, Nat.mod_eq_of_lt hi₀, hi₀_eq] at hzero
        exact hzero rfl
      let s := C[(i₀ + (t - 1)) % C.length]'(Nat.mod_lt _ hC_pos)
      let h := C[(i₀ + t) % C.length]'(Nat.mod_lt _ hC_pos)
      have hs_in : s = w.u ∨ s = w.z := by
        have hmin := Nat.find_min hex_t (m := t - 1) (by omega)
        push Not at hmin
        by_contra hnot
        push Not at hnot
        exact hnot.2 (hmin (by omega) hnot.1)
      have hh_out : h ≠ w.u ∧ h ≠ w.z := ht_spec.2
      have hsh_C : s(s, h) ∈ cycleEdgeFinset C := by
        rw [mem_cycleEdgeFinset_iff hC_pos]
        refine ⟨(i₀ + (t - 1)) % C.length, Nat.mod_lt _ hC_pos, ?_⟩
        have hmod : ((i₀ + (t - 1)) % C.length + 1) % C.length = (i₀ + t) % C.length := by
          rw [Nat.mod_add_mod]
          congr 1; omega
        simp only [s, h, hmod]
      -- s' is the other endpoint of L = zu
      let s' := if s = w.u then w.z else w.u
      have hs'_in : s' = w.u ∨ s' = w.z := by
        dsimp only [s']; split_ifs <;> simp
      have hss' : s ≠ s' := by
        dsimp only [s']; rcases hs_in with h1 | h2
        · simp [h1, w.huz]
        · simp [h2, w.huz.symm]
      have hD_nbr_u : w.D.neighborFinset w.u = {w.z} := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          have h1 : (w.D.neighborFinset w.u).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact w.hdeg_u
          have hmem : w.z ∈ w.D.neighborFinset w.u := (SimpleGraph.mem_neighborFinset _ _ _).mpr huz_adj
          rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
          rw [hy, Finset.mem_singleton] at hx hmem
          exact Finset.mem_singleton.mpr (hx.trans hmem.symm)
        · rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, w.hdeg_u]
      have hD_nbr_z : w.D.neighborFinset w.z = {w.u} := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          have h1 : (w.D.neighborFinset w.z).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact w.hdeg_z
          have hmem : w.u ∈ w.D.neighborFinset w.z :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ((w.D.adj_comm _ _).mp huz_adj)
          rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
          rw [hy, Finset.mem_singleton] at hx hmem
          exact Finset.mem_singleton.mpr (hx.trans hmem.symm)
        · rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, w.hdeg_z]
      have hD_nbr_s' : w.D.neighborFinset s' = {s} := by
        ext x
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        rcases hs_in with h1 | h2
        · have hs'z : s' = w.z := by simp [s', h1]
          rw [hs'z, h1, ← SimpleGraph.mem_neighborFinset, hD_nbr_z, Finset.mem_singleton]
        · have hs'u : s' = w.u := by simp [s', h2, w.huz.symm]
          rw [hs'u, h2, ← SimpleGraph.mem_neighborFinset, hD_nbr_u, Finset.mem_singleton]
      have hD_nadj_sh : ¬ w.D.Adj s h := by
        intro hadj
        have hmem : h ∈ w.D.neighborFinset s := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
        rcases hs_in with h1 | h2
        · rw [h1, hD_nbr_u, Finset.mem_singleton] at hmem; exact hh_out.2 hmem
        · rw [h2, hD_nbr_z, Finset.mem_singleton] at hmem; exact hh_out.1 hmem
      have hsh_ne : s ≠ h := by
        rcases hs_in with h1 | h2
        · rw [h1]; exact hh_out.1.symm
        · rw [h2]; exact hh_out.2.symm
      -- At h: deg_D(h) = 2 = deg_C(h) and s ∈ N_C(h) \ N_D(h) ⇒ ∃ b ∈ N_D(h) \ N_C(h)!
      have hex_b : ∃ b : V, w.D.Adj h b ∧ s(h, b) ∉ cycleEdgeFinset C := by
        by_contra hall
        push Not at hall
        have hsub : w.D.neighborFinset h ⊆ (hamCycleGraph C).neighborFinset h := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx ⊢
          exact (hamCycleGraph_adj hC.1.1 hC.2.1 h x).mpr (hall x hx)
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
              w.hdeg_other h hh_out.1 hh_out.2, hC.toTwoFactor.2 h])
        have hs_memC : s ∈ (hamCycleGraph C).neighborFinset h := by
          rw [SimpleGraph.mem_neighborFinset, hamCycleGraph_adj hC.1.1 hC.2.1, Sym2.eq_swap]
          exact hsh_C
        rw [← heq, SimpleGraph.mem_neighborFinset] at hs_memC
        exact hD_nadj_sh ((w.D.adj_comm _ _).mp hs_memC)
      rcases hex_b with ⟨b, hhb_D, hhb_nC⟩
      have hb_out : b ≠ w.u ∧ b ≠ w.z := by
        constructor
        · intro heq
          have hmem : h ∈ w.D.neighborFinset w.u :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (heq ▸ (w.D.adj_comm _ _).mp hhb_D)
          rw [hD_nbr_u, Finset.mem_singleton] at hmem; exact hh_out.2 hmem
        · intro heq
          have hmem : h ∈ w.D.neighborFinset w.z :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (heq ▸ (w.D.adj_comm _ _).mp hhb_D)
          rw [hD_nbr_z, Finset.mem_singleton] at hmem; exact hh_out.1 hmem
      have hs'b : s' ≠ b := by
        rcases hs'_in with h1 | h2
        · rw [h1]; exact hb_out.1.symm
        · rw [h2]; exact hb_out.2.symm
      have hsb : s ≠ b := by
        rcases hs_in with h1 | h2
        · rw [h1]; exact hb_out.1.symm
        · rw [h2]; exact hb_out.2.symm
      have hhb_ne : h ≠ b := w.D.ne_of_adj hhb_D
      -- Build D' = (w.D \ {s(h, b)}) ∪ {s(s, h)}
      let E' : Finset (Sym2 V) := (w.D.edgeFinset \ {s(h, b)}) ∪ {s(s, h)}
      let D' : SimpleGraph V := graphOfFinset E'
      have hhb_memD : s(h, b) ∈ w.D.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hhb_D
      have hsh_nmemD : s(s, h) ∉ w.D.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hD_nadj_sh
      have hD'_edges : D'.edgeFinset = (w.D.edgeFinset \ {s(h, b)}) ∪ {s(s, h)} := by
        dsimp only [D']
        apply graphOfFinset_edgeFinset
        intro e he
        rw [Finset.mem_union] at he
        rcases he with h1 | h2
        · have hmem := (Finset.mem_sdiff.mp h1).1
          rw [SimpleGraph.mem_edgeFinset] at hmem
          exact w.D.not_isDiag_of_mem_edgeSet hmem
        · rw [Finset.mem_singleton] at h2; subst h2; simp [hsh_ne]
      have hD'_le : D' ≤ G := by
        intro x y hxy
        have hmem : s(x, y) ∈ D'.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
        rw [hD'_edges, Finset.mem_union] at hmem
        rcases hmem with h1 | h2
        · exact w.hle (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp h1).1)
        · rw [Finset.mem_singleton] at h2
          exact hC.hamCycleGraph_le ((hamCycleGraph_adj hC.1.1 hC.2.1 x y).mpr (h2 ▸ hsh_C))
      have hD'_deg_formula : ∀ q : V,
          D'.degree q + (if b = q then 1 else 0) = w.D.degree q + (if s = q then 1 else 0) := by
        intro q
        have hupd := degree_edge_update w.D {s(h, b)} {s(s, h)}
          (Finset.singleton_subset_iff.mpr hhb_memD)
          (Finset.disjoint_singleton_left.mpr hsh_nmemD)
          (by intro e he; rw [Finset.mem_singleton] at he; subst he; simp [hsh_ne]) q
        rw [incCount_singleton hhb_ne q, incCount_singleton hsh_ne q] at hupd
        dsimp only [D', E']
        omega
      have hD'_deg_s' : D'.degree s' = 1 := by
        have := hD'_deg_formula s'
        have h1 : w.D.degree s' = 1 := by
          rcases hs'_in with h1 | h2
          · rw [h1]; exact w.hdeg_u
          · rw [h2]; exact w.hdeg_z
        simp [hs'b.symm, hss', h1] at this; omega
      have hD'_deg_b : D'.degree b = 1 := by
        have := hD'_deg_formula b
        have h2 : w.D.degree b = 2 := w.hdeg_other b hb_out.1 hb_out.2
        simp [hsb, h2] at this; omega
      have hD'_deg_other : ∀ q : V, q ≠ s' → q ≠ b → D'.degree q = 2 := by
        intro q hqs' hqb
        have := hD'_deg_formula q
        by_cases hqs : q = s
        · rw [hqs] at this ⊢
          have h1 : w.D.degree s = 1 := by
            rcases hs_in with h1 | h2
            · rw [h1]; exact w.hdeg_u
            · rw [h2]; exact w.hdeg_z
          simp [hsb.symm, h1] at this; omega
        · have hqu : q ≠ w.u := by
            intro h; rcases hs_in with h1 | h2
            · exact hqs (h.trans h1.symm)
            · exact hqs' (h.trans (by simp [s', h2, w.huz.symm]))
          have hqz : q ≠ w.z := by
            intro h; rcases hs_in with h1 | h2
            · exact hqs' (h.trans (by simp [s', h1]))
            · exact hqs (h.trans h2.symm)
          have h2 : w.D.degree q = 2 := w.hdeg_other q hqu hqz
          simp [hqb.symm, Ne.symm hqs, h2] at this; omega
      have hD'_nadj : ¬ D'.Adj s' b := by
        intro hadj
        have hmem : s(s', b) ∈ D'.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
        rw [hD'_edges, Finset.mem_union, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · have hDb : b ∈ w.D.neighborFinset s' :=
            (SimpleGraph.mem_neighborFinset w.D s' b).mpr
              (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp h1).1)
          rw [hD_nbr_s', Finset.mem_singleton] at hDb
          exact hsb hDb.symm
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hss' h1.symm
          · exact hsb h2.symm
      -- Show numCycles D' + 1 ≤ numCycles w.D (hence numCycles D' ≤ 2)!
      have hD'_nc : numCycles D' ≤ 2 := by
        -- First: every vertex reachable from h in w.D lies outside {w.u, w.z}, hence has deg 2!
        have hreach_out : ∀ a v, (a ≠ w.u ∧ a ≠ w.z) → w.D.Reachable a v → v ≠ w.u ∧ v ≠ w.z := by
          rintro a v ha ⟨walk⟩
          induction walk with
          | nil => exact ha
          | @cons x y z hxy _ ih =>
            apply ih
            constructor
            · intro hyeq
              have hxmem : x ∈ w.D.neighborFinset w.u :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr (hyeq ▸ (w.D.adj_comm _ _).mp hxy)
              rw [hD_nbr_u, Finset.mem_singleton] at hxmem
              exact ha.2 hxmem
            · intro hyeq
              have hxmem : x ∈ w.D.neighborFinset w.z :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr (hyeq ▸ (w.D.adj_comm _ _).mp hxy)
              rw [hD_nbr_z, Finset.mem_singleton] at hxmem
              exact ha.1 hxmem
        have hhb_reach_del :
            (graphOfFinset (w.D.edgeFinset.erase s(h, b))).Reachable h b := by
          apply reachable_delete_edge_of_deg_two hhb_D
          intro v hv
          have hout := hreach_out h v hh_out hv
          exact w.hdeg_other v hout.1 hout.2
        have hdel_le_D' : graphOfFinset (w.D.edgeFinset.erase s(h, b)) ≤ D' := by
          intro x y hxy
          rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hD'_edges, Finset.mem_union]
          left
          have hmem : s(x, y) ∈ w.D.edgeFinset.erase s(h, b) := hxy.2
          rw [Finset.mem_erase] at hmem
          exact Finset.mem_sdiff.mpr ⟨hmem.2, Finset.notMem_singleton.mpr hmem.1⟩
        have hhb_reach_D' : D'.Reachable h b := hhb_reach_del.map (SimpleGraph.Hom.ofLE hdel_le_D')
        -- Every w.D-edge is D'-reachable!
        have hD_reach_D' : ∀ x y, w.D.Adj x y → D'.Reachable x y := by
          intro x y hxy
          by_cases heq : s(x, y) = s(h, b)
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hhb_reach_D'
            · exact hhb_reach_D'.symm
          · apply SimpleGraph.Adj.reachable
            rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hD'_edges, Finset.mem_union]
            left
            exact Finset.mem_sdiff.mpr
              ⟨SimpleGraph.mem_edgeFinset.mpr hxy, Finset.notMem_singleton.mpr heq⟩
        have hD_walk_D' : ∀ x y, w.D.Reachable x y → D'.Reachable x y := by
          rintro x y ⟨walk⟩
          induction walk with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hxy _ ih => exact (hD_reach_D' _ _ hxy).trans ih
        -- Map w.D.ConnectedComponent → D'.ConnectedComponent is surjective and merges comp(s) and comp(h)!
        let φ : w.D.ConnectedComponent → D'.ConnectedComponent :=
          SimpleGraph.ConnectedComponent.lift (fun v => D'.connectedComponentMk v)
            (fun x y walk _ => SimpleGraph.ConnectedComponent.sound (hD_walk_D' x y ⟨walk⟩))
        have hsh_D' : D'.Adj s h := by
          rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hD'_edges, Finset.mem_union]
          exact Or.inr (Finset.mem_singleton_self _)
        have hcs_ne_ch : w.D.connectedComponentMk s ≠ w.D.connectedComponentMk h := by
          intro heq
          have hr := (SimpleGraph.ConnectedComponent.exact heq).symm
          have hout := hreach_out h s hh_out hr
          rcases hs_in with h1 | h2
          · exact hout.1 h1
          · exact hout.2 h2
        have hφ_eq : φ (w.D.connectedComponentMk s) = φ (w.D.connectedComponentMk h) :=
          SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hsh_D')
        -- φ restricts to a surjection from (Finset.univ.erase comp(h)) onto Finset.univ!
        have hsurj_er : ∀ c : D'.ConnectedComponent,
            ∃ c₀ ∈ (Finset.univ.erase (w.D.connectedComponentMk h) : Finset w.D.ConnectedComponent),
              φ c₀ = c := by
          intro c
          induction c using SimpleGraph.ConnectedComponent.ind with | _ v =>
          by_cases hvh : w.D.connectedComponentMk v = w.D.connectedComponentMk h
          · refine ⟨w.D.connectedComponentMk s,
              Finset.mem_erase.mpr ⟨hcs_ne_ch, Finset.mem_univ _⟩, ?_⟩
            rw [hφ_eq, ← hvh]; rfl
          · exact ⟨w.D.connectedComponentMk v, Finset.mem_erase.mpr ⟨hvh, Finset.mem_univ _⟩, rfl⟩
        have hcard_le : (Finset.univ : Finset D'.ConnectedComponent).card ≤
            (Finset.univ.erase (w.D.connectedComponentMk h) : Finset w.D.ConnectedComponent).card := by
          have hsub : (Finset.univ : Finset D'.ConnectedComponent) ⊆
              (Finset.univ.erase (w.D.connectedComponentMk h)).image φ := by
            intro c _
            rcases hsurj_er c with ⟨c₀, hc₀, rfl⟩
            exact Finset.mem_image_of_mem φ hc₀
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
        rw [Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard_le
        have hpos_nc : 1 ≤ numCycles w.D := by
          have : Nonempty V := ⟨w.u⟩
          exact numCycles_pos w.D
        unfold numCycles at hpos_nc ⊢
        have hwcomp := w.hcomp
        unfold numCycles at hwcomp
        omega
      -- Edge counts for D': |H \ D'| ≤ 4 and |C \ D'| + 3 = β(H, C)!
      have hH_sdiff : (cycleEdgeFinset H \ D'.edgeFinset).card ≤ 4 := by
        have hsub : cycleEdgeFinset H \ D'.edgeFinset ⊆
            insert s(h, b) (cycleEdgeFinset H \ w.D.edgeFinset) := by
          intro e he
          rw [Finset.mem_sdiff, hD'_edges, Finset.mem_union, not_or] at he
          rw [Finset.mem_insert, Finset.mem_sdiff]
          by_cases heq : e = s(h, b)
          · exact Or.inl heq
          · right
            refine ⟨he.1, fun hDmem => he.2.1 (Finset.mem_sdiff.mpr ⟨hDmem, Finset.notMem_singleton.mpr heq⟩)⟩
        have hle1 := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        have := w.hrem_card
        omega
      have hC_sdiff : (cycleEdgeFinset C \ D'.edgeFinset).card + 3 =
          edgeBeta (cycleEdgeFinset H) (cycleEdgeFinset C) := by
        have heq_set : cycleEdgeFinset C \ D'.edgeFinset =
            (cycleEdgeFinset C \ w.D.edgeFinset).erase s(s, h) := by
          rw [hD'_edges]
          ext e
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase,
            not_or, not_and, not_not]
          constructor
          · rintro ⟨hCmem, h1, hne_sh⟩
            refine ⟨hne_sh, hCmem, fun hDmem => ?_⟩
            have := h1 hDmem
            exact hhb_nC (this ▸ hCmem)
          · rintro ⟨hne_sh, hCmem, hnD⟩
            exact ⟨hCmem, fun hDmem => (hnD hDmem).elim, hne_sh⟩
        have hsh_mem : s(s, h) ∈ cycleEdgeFinset C \ w.D.edgeFinset :=
          Finset.mem_sdiff.mpr ⟨hsh_C, hsh_nmemD⟩
        rw [heq_set, Finset.card_erase_of_mem hsh_mem]
        have hpos_C : 1 ≤ (cycleEdgeFinset C \ w.D.edgeFinset).card :=
          Finset.card_pos.mpr ⟨s(s, h), hsh_mem⟩
        have := w.hC_gain
        omega
      -- Apply Case 3a to D' with endpoints (s', b)!
      rcases close_long_path hD hH hC hs'b hD'_nadj hD'_le hD'_deg_s' hD'_deg_b hD'_deg_other with
        ⟨T, hT, hnc_T, hbeta_HT, hbeta_TC⟩
      refine ⟨T, hT, ?_, ?_⟩
      · omega
      · omega
    · -- Case 3a directly on w.D!
      rcases close_long_path hD hH hC w.huz huz_adj w.hle w.hdeg_u w.hdeg_z w.hdeg_other with
        ⟨T, hT, hnc_T, hbeta_HT, hbeta_TC⟩
      have := w.hcomp
      have := w.hrem_card
      have := w.hC_gain
      refine ⟨T, hT, ?_, ?_⟩
      · omega
      · omega

end Closure

end Kazazi

#print axioms Kazazi.exists_revArc
#print axioms Kazazi.close_long_path
#print axioms Kazazi.reachable_delete_edge_of_deg_two
#print axioms Kazazi.exists_twoFactor_descent
