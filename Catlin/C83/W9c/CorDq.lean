import Catlin.C83.W9a.Subelliptic
import Catlin.C83.W9a.NormalizedFamily
import Catlin.C83.W9c.Thm3

set_option autoImplicit false

open Catlin
open scoped ENNReal

namespace Catlin.C83

/-- [c83:aux:W9-Dq] If a subelliptic estimate of order `ε > 0` for `(p,q)`-forms holds near `z₀ ∈ bΩ` and `D ∈ (0, ∞]` has the property that every real `0 < η < D` admits a normalized family of `q`-dimensional manifolds approaching `z₀` with order of contact `≥ η`, then `D ≤ 1 / ε` and `D < ∞`. -/
theorem corDq {n p q : ℕ} (S : W9.Setting n) {ε : ℝ}
    (hsub : W9.subelliptic S p q ε) {D : ENNReal} (hD_pos : 0 < D)
    (hfam : ∀ η : ℝ, 0 < η → ENNReal.ofReal η < D →
      W9.ExistsNormalizedFamily S.z₀ S.Vr S.r q η) :
    D ≤ ENNReal.ofReal (1 / ε) ∧ D < ⊤ := by
  have hε_pos : 0 < ε := hsub.2.2.2.1
  have step1 : ∀ η : ℝ, 0 < η → ENNReal.ofReal η < D → η ≤ 1 / ε := by
    intro η hη_pos hη_lt
    obtain ⟨S_idx, g, C₀, c₀, C₁, hnf⟩ := hfam η hη_pos hη_lt
    exact ((thm3 S hsub).2.1 S_idx g C₀ c₀ C₁ η hnf).1
  have step2 : D ≤ ENNReal.ofReal (1 / ε) ∧ D < ⊤ := by
    have hD_lt_top : D < ⊤ := by
      by_contra hnot
      rw [not_lt, top_le_iff] at hnot
      have hη_pos : 0 < 2 / ε := div_pos two_pos hε_pos
      have hη_lt : ENNReal.ofReal (2 / ε) < D := hnot ▸ ENNReal.ofReal_lt_top
      have hle := step1 (2 / ε) hη_pos hη_lt
      have h_lt : 1 / ε < 2 / ε := div_lt_div_of_pos_right one_lt_two hε_pos
      linarith
    have hD_le : D ≤ ENNReal.ofReal (1 / ε) := by
      by_contra hnot
      rw [not_le] at hnot
      have hD_real_pos : 0 < D.toReal := ENNReal.toReal_pos hD_pos.ne' hD_lt_top.ne
      have hD_eq : D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD_lt_top.ne).symm
      rw [hD_eq] at hnot
      have hlt_real : 1 / ε < D.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hD_real_pos).mp hnot
      let η : ℝ := (1 / ε + D.toReal) / 2
      have hη_gt : 1 / ε < η := by dsimp [η]; linarith
      have hη_pos : 0 < η := lt_trans (one_div_pos.mpr hε_pos) hη_gt
      have hη_lt_real : η < D.toReal := by dsimp [η]; linarith
      have hη_lt : ENNReal.ofReal η < D := by
        rw [hD_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hD_real_pos).mpr hη_lt_real
      have hle := step1 η hη_pos hη_lt
      linarith
    exact ⟨hD_le, hD_lt_top⟩
  exact step2

end Catlin.C83
