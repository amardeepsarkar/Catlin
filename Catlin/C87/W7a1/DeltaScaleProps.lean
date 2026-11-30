import Catlin.C87.W7a1.DeltaScale

set_option autoImplicit false

namespace Catlin.C87

/-- [c87:aux:W7a-delta-properties] Positivity, strict order-preserving bounds, immediate-successor
power law, maximum-element evaluation, and downward-induction uniqueness of `δ(Λ)` on `Γ(T)`. -/
theorem deltaScaleProps {n q T : ℕ} (hn : 1 ≤ n) (hT : 2 ≤ T)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ Λ ∈ GammaT n q T,
      0 < deltaScale n q T δ₀ Λ ∧ deltaScale n q T δ₀ Λ ≤ δ₀ ∧ δ₀ < 1) ∧
    (∀ Λ ∈ GammaT n q T, ∀ Λ' ∈ GammaT n q T, Λ < Λ' →
      deltaScale n q T δ₀ Λ ≤ deltaScale n q T δ₀ Λ' ^ deltaExpBase T n ∧
      deltaScale n q T δ₀ Λ' ^ deltaExpBase T n < deltaScale n q T δ₀ Λ') ∧
    (∀ Λ ∈ GammaT n q T, ∀ Λ' ∈ GammaT n q T, Λ < Λ' →
      (∀ X ∈ GammaT n q T, ¬ (Λ < X ∧ X < Λ')) →
      deltaScale n q T δ₀ Λ = deltaScale n q T δ₀ Λ' ^ deltaExpBase T n) ∧
    ((∃ Λ_max, IsGreatest (GammaT n q T) Λ_max ∧ deltaScale n q T δ₀ Λ_max = δ₀) ∧
      ∀ Λ_max, IsGreatest (GammaT n q T) Λ_max → deltaScale n q T δ₀ Λ_max = δ₀) ∧
    (∀ f : _root_.List ℝ → ℝ,
      (∀ Λ_max, IsGreatest (GammaT n q T) Λ_max → f Λ_max = δ₀) →
      (∀ Λ ∈ GammaT n q T, ∀ Λ' ∈ GammaT n q T, Λ < Λ' →
        (∀ X ∈ GammaT n q T, ¬ (Λ < X ∧ X < Λ')) →
        f Λ = f Λ' ^ deltaExpBase T n) →
      ∀ Λ ∈ GammaT n q T, f Λ = deltaScale n q T δ₀ Λ) := by
  -- Step 1: `ϖ^m ≥ 1` and `0 < δ₀ < 1` give `0 < δ₀^(ϖ^m) ≤ δ₀` and `δ₀ < 1`.
  have step1 : ∀ Λ ∈ GammaT n q T,
      0 < deltaScale n q T δ₀ Λ ∧ deltaScale n q T δ₀ Λ ≤ δ₀ ∧ δ₀ < 1 := by
    intro Λ _
    exact ⟨deltaScale_pos hδ₀.1 Λ,
      deltaScale_le_self (by omega) hδ₀.1.le hδ₀.2.le Λ, hδ₀.2⟩
  -- Step 2: By transitivity and irreflexivity of lexicographic `<`, `m(Λ') + 1 ≤ m(Λ)` for `Λ < Λ'`.
  have step2 : ∀ Λ ∈ GammaT n q T, ∀ Λ' ∈ GammaT n q T, Λ < Λ' →
      deltaRank n q T Λ' + 1 ≤ deltaRank n q T Λ := by
    intro Λ _ Λ' hΛ' hlt
    exact deltaRank_add_one_le_of_lt hΛ' hlt
  -- Step 3: From Step 2 and `0 < δ₀ < 1 < ϖ`, `δ(Λ) ≤ δ(Λ')^ϖ < δ(Λ')` whenever `Λ < Λ'`.
  have step3 : ∀ Λ ∈ GammaT n q T, ∀ Λ' ∈ GammaT n q T, Λ < Λ' →
      deltaScale n q T δ₀ Λ ≤ deltaScale n q T δ₀ Λ' ^ deltaExpBase T n ∧
      deltaScale n q T δ₀ Λ' ^ deltaExpBase T n < deltaScale n q T δ₀ Λ' := by
    intro Λ hΛ Λ' hΛ' hlt
    have hrank : deltaRank n q T Λ' + 1 ≤ deltaRank n q T Λ := step2 Λ hΛ Λ' hΛ' hlt
    have hexp : deltaExpBase T n ^ (deltaRank n q T Λ' + 1) ≤
        deltaExpBase T n ^ deltaRank n q T Λ :=
      Nat.pow_le_pow_right (one_le_deltaExpBase (by omega) n) hrank
    have hle : deltaScale n q T δ₀ Λ ≤ deltaScale n q T δ₀ Λ' ^ deltaExpBase T n := by
      calc deltaScale n q T δ₀ Λ
          = δ₀ ^ (deltaExpBase T n ^ deltaRank n q T Λ) := rfl
        _ ≤ δ₀ ^ (deltaExpBase T n ^ (deltaRank n q T Λ' + 1)) :=
            pow_le_pow_of_le_one hδ₀.1.le hδ₀.2.le hexp
        _ = δ₀ ^ (deltaExpBase T n ^ deltaRank n q T Λ' * deltaExpBase T n) := by
            rw [pow_succ]
        _ = deltaScale n q T δ₀ Λ' ^ deltaExpBase T n := by
            rw [pow_mul]; rfl
    have hd'_pos : 0 < deltaScale n q T δ₀ Λ' := (step1 Λ' hΛ').1
    have hd'_lt : deltaScale n q T δ₀ Λ' < 1 :=
      lt_of_le_of_lt (step1 Λ' hΛ').2.1 (step1 Λ' hΛ').2.2
    have hpow_lt : deltaScale n q T δ₀ Λ' ^ deltaExpBase T n < deltaScale n q T δ₀ Λ' := by
      calc deltaScale n q T δ₀ Λ' ^ deltaExpBase T n
          < deltaScale n q T δ₀ Λ' ^ 1 :=
            pow_lt_pow_right_of_lt_one₀ hd'_pos hd'_lt (one_lt_deltaExpBase hT hn)
        _ = deltaScale n q T δ₀ Λ' := pow_one _
    exact ⟨hle, hpow_lt⟩
  -- Step 4: For an immediate successor `Λ'` of `Λ`, linearity gives `m(Λ) = m(Λ') + 1` and `δ(Λ) = δ(Λ')^ϖ`.
  have step4 : ∀ Λ ∈ GammaT n q T, ∀ Λ' ∈ GammaT n q T, Λ < Λ' →
      (∀ X ∈ GammaT n q T, ¬ (Λ < X ∧ X < Λ')) →
      deltaScale n q T δ₀ Λ = deltaScale n q T δ₀ Λ' ^ deltaExpBase T n := by
    intro Λ _ Λ' hΛ' hlt hsucc
    exact deltaScale_eq_pow_of_succ δ₀ hΛ' hlt hsucc
  -- Step 5: `m(Λ_max) = 0` gives `δ(Λ_max) = δ₀` at the greatest element `Λ_max`, and downward induction gives uniqueness.
  have step5 :
      ((∃ Λ_max, IsGreatest (GammaT n q T) Λ_max ∧ deltaScale n q T δ₀ Λ_max = δ₀) ∧
        ∀ Λ_max, IsGreatest (GammaT n q T) Λ_max → deltaScale n q T δ₀ Λ_max = δ₀) ∧
      (∀ f : _root_.List ℝ → ℝ,
        (∀ Λ_max, IsGreatest (GammaT n q T) Λ_max → f Λ_max = δ₀) →
        (∀ Λ ∈ GammaT n q T, ∀ Λ' ∈ GammaT n q T, Λ < Λ' →
          (∀ X ∈ GammaT n q T, ¬ (Λ < X ∧ X < Λ')) →
          f Λ = f Λ' ^ deltaExpBase T n) →
        ∀ Λ ∈ GammaT n q T, f Λ = deltaScale n q T δ₀ Λ) := by
    let S : Finset (_root_.List ℝ) := (GammaT_finite n q T).toFinset
    have hS_ne : S.Nonempty := by
      obtain ⟨Λ₀, hΛ₀⟩ := GammaT_nonempty n q T
      exact ⟨Λ₀, (Set.Finite.mem_toFinset (GammaT_finite n q T)).mpr hΛ₀⟩
    have hmax_isGreatest : IsGreatest (GammaT n q T) (S.max' hS_ne) := by
      refine ⟨(Set.Finite.mem_toFinset (GammaT_finite n q T)).mp (Finset.max'_mem S hS_ne),
        fun X hX => Finset.le_max' S X ((Set.Finite.mem_toFinset (GammaT_finite n q T)).mpr hX)⟩
    have hval_at_max : ∀ Λ_max, IsGreatest (GammaT n q T) Λ_max →
        deltaScale n q T δ₀ Λ_max = δ₀ :=
      fun _ hmax => deltaScale_eq_self_of_max δ₀ hmax.2
    refine ⟨⟨⟨S.max' hS_ne, hmax_isGreatest, hval_at_max _ hmax_isGreatest⟩, hval_at_max⟩, ?_⟩
    intro f hfmax hfstep Λ hΛ
    have huniq := Catlin.Cited.finset_unique_of_max_and_succ hS_ne (f := f)
      (g := deltaScale n q T δ₀)
      (by rw [hfmax _ hmax_isGreatest, hval_at_max _ hmax_isGreatest])
      (fun x hx y hy hxy hsucc hy_eq => by
        have hx' : x ∈ GammaT n q T := (Set.Finite.mem_toFinset (GammaT_finite n q T)).mp hx
        have hy' : y ∈ GammaT n q T := (Set.Finite.mem_toFinset (GammaT_finite n q T)).mp hy
        have hsucc' : ∀ X ∈ GammaT n q T, ¬ (x < X ∧ X < y) := fun X hX =>
          hsucc X ((Set.Finite.mem_toFinset (GammaT_finite n q T)).mpr hX)
        rw [hfstep x hx' y hy' hxy hsucc', hy_eq, step4 x hx' y hy' hxy hsucc'])
    exact huniq Λ ((Set.Finite.mem_toFinset (GammaT_finite n q T)).mpr hΛ)
  exact ⟨step1, step3, step4, step5.1, step5.2⟩

end Catlin.C87
