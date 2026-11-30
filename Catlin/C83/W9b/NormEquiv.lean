import Catlin.C83.W9a.Setting
import Catlin.Standard.DbarTheory.W9Friedrichs

set_option autoImplicit false

open Catlin

namespace Catlin.C83.W9

/-- Squared-norm comparison for one bidegree: constants `c₁ ≤ c₂` with
`c₁ ‖u‖_E² ≤ ‖u‖_g² ≤ c₂ ‖u‖_E²` for every `u` that is a.e. strongly measurable on `Ω`. -/
private theorem normEquiv_sq_aux {n : ℕ} (S : Setting n) (p q : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ u : PQForm n p q,
      MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω) →
        c₁ * S.euclidL2NormSq u ≤ S.l2NormSq u ∧ S.l2NormSq u ≤ c₂ * S.euclidL2NormSq u := by
  have hκ_cont : ContinuousOn S.kappa (closure S.Ω) := S.continuousOn_kappa_closure
  have hκ_pos : ∀ z ∈ closure S.Ω, 0 < S.kappa z := fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz)
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ :=
    Catlin.Standard.DbarTheory.W9Friedrichs.exists_metricL2NormSq_bounds S.isOpen_Ω
      S.isBounded_Ω S.isOpen_Nhd S.closure_sub_Nhd S.smooth_G S.posDef_G hκ_cont hκ_pos p q
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun u hu => ?_⟩
  by_cases hmem : MemL2Form S u
  · exact hbd u hmem
  · -- Not in `L²`: both integrals are `0`.
    have hnotE : ¬ Catlin.Standard.DbarTheory.W9Friedrichs.MemEuclidL2Form S.Ω u := fun h =>
      hmem ((Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form
        S u).mpr h)
    have hu' : MeasureTheory.AEStronglyMeasurable u (S.dVg.restrict S.Ω) :=
      (Catlin.Standard.DbarTheory.W9Friedrichs.aestronglyMeasurable_metricMeasure_iff
        S.isOpen_Ω hκ_cont hκ_pos).mpr hu
    have hN : S.l2NormSq u = 0 := by
      unfold Setting.l2NormSq
      exact MeasureTheory.integral_undef fun h => hmem ⟨hu', h⟩
    have hE : S.euclidL2NormSq u = 0 := by
      unfold Setting.euclidL2NormSq
      exact MeasureTheory.integral_undef fun h => hnotE ⟨hu, h⟩
    rw [hN, hE]
    simp

/-- [c83:aux:W9-norm-equiv] Equivalence `λ_- ‖u‖_E ≤ ‖u‖_g ≤ λ_+ ‖u‖_E` between Euclidean and metric `L²` norms for measurable forms of every bidegree on `Ω`. -/
theorem normEquiv {n : ℕ} (S : Setting n) :
    ∃ lamMinus lamPlus : ℝ,
      0 < lamMinus ∧
      lamMinus ≤ lamPlus ∧
      ∀ (p' q' : ℕ) (u : PQForm n p' q'),
        (MemL2Form S u ↔ MemEuclidL2Form S u) ∧
        ((MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω) ∨
            MeasureTheory.AEStronglyMeasurable u (S.dVg.restrict S.Ω)) →
          lamMinus * S.euclidL2Norm u ≤ S.l2Norm u ∧
            S.l2Norm u ≤ lamPlus * S.euclidL2Norm u) := by
  have hκ_cont : ContinuousOn S.kappa (closure S.Ω) := S.continuousOn_kappa_closure
  have hκ_pos : ∀ z ∈ closure S.Ω, 0 < S.kappa z := fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz)
  -- Step 1: pointwise (hence squared-norm) constants for each bidegree, made uniform over the
  -- finitely many nontrivial bidegrees `p, q ≤ n`.
  choose c₁ c₂ hc₁ hc₁₂ hbd using normEquiv_sq_aux S
  let s : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hs : s.Nonempty := ⟨(0, 0), by simp [s]⟩
  let m : ℝ := s.inf' hs fun x => c₁ x.1 x.2
  let M : ℝ := s.sup' hs fun x => c₂ x.1 x.2
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hs).mpr fun x _ => hc₁ x.1 x.2
  have hm_le : ∀ x ∈ s, m ≤ c₁ x.1 x.2 := fun x hx => Finset.inf'_le _ hx
  have hM_ge : ∀ x ∈ s, c₂ x.1 x.2 ≤ M := fun x hx => Finset.le_sup' (fun x => c₂ x.1 x.2) hx
  have h00 : ((0 : ℕ), (0 : ℕ)) ∈ s := by simp [s]
  have hmM : m ≤ M := (hm_le _ h00).trans ((hc₁₂ 0 0).trans (hM_ge _ h00))
  refine ⟨Real.sqrt m, Real.sqrt M, Real.sqrt_pos.mpr hm_pos, Real.sqrt_le_sqrt hmM,
    fun p' q' u => ⟨?_, fun hmeas => ?_⟩⟩
  · exact Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u
  · -- Step 2: integrate the pointwise bounds.
    have hu : MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω) := by
      rcases hmeas with h | h
      · exact h
      · exact (Catlin.Standard.DbarTheory.W9Friedrichs.aestronglyMeasurable_metricMeasure_iff
          S.isOpen_Ω hκ_cont hκ_pos).mp h
    have hE0 : 0 ≤ S.euclidL2NormSq u := S.euclidL2NormSq_nonneg u
    by_cases hpq : (p', q') ∈ s
    · obtain ⟨h1, h2⟩ := hbd p' q' u hu
      have hlo : m * S.euclidL2NormSq u ≤ S.l2NormSq u :=
        (mul_le_mul_of_nonneg_right (hm_le _ hpq) hE0).trans h1
      have hhi : S.l2NormSq u ≤ M * S.euclidL2NormSq u :=
        h2.trans (mul_le_mul_of_nonneg_right (hM_ge _ hpq) hE0)
      unfold Setting.l2Norm Setting.euclidL2Norm
      rw [← Real.sqrt_mul hm_pos.le, ← Real.sqrt_mul (hm_pos.trans_le hmM).le]
      exact ⟨Real.sqrt_le_sqrt hlo, Real.sqrt_le_sqrt hhi⟩
    · have hu0 : u = 0 := by
        simp only [s, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hpq
        rcases hpq with hp | hq
        · exact PQForm.eq_zero_of_lt_left (by omega) u
        · exact PQForm.eq_zero_of_lt_right (by omega) u
      subst hu0
      have hE : S.euclidL2Norm (0 : PQForm n p' q') = 0 := by
        simp [Setting.euclidL2Norm, Setting.euclidL2NormSq]
      rw [S.l2Norm_zero, hE, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩

end Catlin.C83.W9
