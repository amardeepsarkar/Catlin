import Catlin.C83.W9a.Setting
import Catlin.Cited.W9Hormander
import Catlin.Standard.DbarTheory.W9Friedrichs

set_option autoImplicit false

open Catlin

namespace Catlin.C83.W9

/-- Real part of the metric `L²` self-inner product equals the squared `L²` norm. -/
private theorem l2Inner_self_re {n p q : ℕ} {S : Setting n} {u : PQForm n p q}
    (hu : MemL2Form S u) : (S.l2Inner u u).re = S.l2NormSq u := by
  change (∫ z in S.Ω, S.fiberInner z (u z) (u z) ∂S.dVg).re =
    ∫ z in S.Ω, (S.fiberInner z (u z) (u z)).re ∂S.dVg
  exact (Complex.reCLM.integral_comp_comm
    (Catlin.Standard.DbarTheory.W9Friedrichs.setting_integrableOn_fiberInner hu hu)).symm

/-- [c83:aux:W9-coercive] Bounded `∂̄`-solvability with constant `C_K = (λ_+ / λ_-)(1 + D²)` on `ker ∂̄ ⊆ L²_{(p,q)}(Ω)` and resulting `L²` coercivity `‖ψ‖_g ≤ C_K ‖∂̄*_g ψ‖_g` on `ker ∂̄ ∩ Dom(∂̄*_g)`. -/
theorem coercive {n p q : ℕ} (S : Setting n)
    (hp : p ≤ n) (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {lamMinus lamPlus : ℝ} (hlam_pos : 0 < lamMinus) (hlam_le : lamMinus ≤ lamPlus)
    (hlam : ∀ (p' q' : ℕ) (u : PQForm n p' q'),
      (MemL2Form S u ↔ MemEuclidL2Form S u) ∧
      ((MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω) ∨
          MeasureTheory.AEStronglyMeasurable u (S.dVg.restrict S.Ω)) →
        lamMinus * S.euclidL2Norm u ≤ S.l2Norm u ∧
          S.l2Norm u ≤ lamPlus * S.euclidL2Norm u)) :
    let CK : ℝ := (lamPlus / lamMinus) * (1 + S.D ^ 2)
    (∀ ψ : PQForm n p q, IsWeakDbar S ψ 0 →
      ∃ u : PQForm n p (q - 1),
        u ∈ DomDbar S p (q - 1) ∧
          IsWeakDbarPred S u ψ ∧
          S.l2Norm u ≤ CK * S.l2Norm ψ) ∧
    (∀ ψ : PQForm n p q,
      IsWeakDbar S ψ 0 → ψ ∈ DomDbarStar S p q →
        S.l2Norm ψ ≤ CK * S.l2Norm (S.dbarStar ψ)) := by
  dsimp only
  set CK : ℝ := (lamPlus / lamMinus) * (1 + S.D ^ 2)
  have hlamPlus_pos : 0 < lamPlus := lt_of_lt_of_le hlam_pos hlam_le
  have hCK_nonneg : 0 ≤ CK := by
    dsimp only [CK]
    positivity
  have hsolve : ∀ ψ : PQForm n p q, IsWeakDbar S ψ 0 →
      ∃ u : PQForm n p (q - 1),
        u ∈ DomDbar S p (q - 1) ∧
          IsWeakDbarPred S u ψ ∧
          S.l2Norm u ≤ CK * S.l2Norm ψ := by
    intro ψ hψ
    have hpsc : IsPseudoconvex S.Ω :=
      Catlin.Standard.Psh.isPseudoconvex_of_isLeviPseudoconvex S.isOpen_Ω
        S.isBounded_Ω (S.hasSmoothBoundary_Ω.hasCkBoundary 2) S.pseudoconvex_Ω
    have hφ : Catlin.Standard.Psh.IsERealPshOn S.Ω (fun _ => (0 : EReal)) :=
      (Catlin.Standard.Psh.isProperERealPshOn_const_coe S.Ω 0).isERealPshOn
    have hψ_euclid : MemEuclidL2Form S ψ := (hlam p q ψ).1.mp hψ.1
    have hψ_wl2 :
        Catlin.Standard.DbarTheory.Hormander.MemWeightedL2Form S.Ω (fun _ => (0 : EReal)) ψ :=
      Catlin.Standard.DbarTheory.Hormander.memWeightedL2Form_zero_iff.mpr hψ_euclid
    have step1 : ∃ u : PQForm n p (q - 1),
        Catlin.Standard.DbarTheory.Hormander.MemEuclidL2LocForm S.Ω u ∧
        Catlin.Standard.DbarTheory.Hormander.IsDistributionalDbarPred S.Ω u ψ ∧
        (∫⁻ z in S.Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
            EReal.exp (-(0 : EReal))) ≤
          ∫⁻ z in S.Ω, ENNReal.ofReal (‖ψ z‖ ^ 2) * EReal.exp (-(0 : EReal)) :=
      Catlin.Cited.w9Hormander_pred hpsc hφ hp hq_pos hq_le hψ_wl2 hψ.2.2
    have step2 : ∃ u : PQForm n p (q - 1),
        u ∈ DomDbar S p (q - 1) ∧
          IsWeakDbarPred S u ψ ∧
          S.l2Norm u ≤ CK * S.l2Norm ψ := by
      obtain ⟨u, hu_loc, hu_dbar, hle⟩ := step1
      obtain ⟨hu_int, hu_euclid_le⟩ :=
        Catlin.Standard.DbarTheory.Hormander.integrableOn_of_ball_lintegral_le S.isOpen_Ω
          S.D_pos S.Ω_sub_ball hu_loc.1 hψ_euclid.2 hle
      have hu_euclid : MemEuclidL2Form S u := ⟨hu_loc.1, hu_int⟩
      have hu_l2 : MemL2Form S u := (hlam p (q - 1) u).1.mpr hu_euclid
      have hu_weak_pred : IsWeakDbarPred S u ψ := ⟨hu_l2, hψ.1, hu_dbar⟩
      have hu_dom : u ∈ DomDbar S p (q - 1) := by
        cases q with
        | zero => omega
        | succ r => exact ⟨ψ, hu_weak_pred⟩
      have hu_g_le : S.l2Norm u ≤ lamPlus * S.euclidL2Norm u :=
        ((hlam p (q - 1) u).2 (Or.inl hu_loc.1)).2
      have hψ_g_ge : lamMinus * S.euclidL2Norm ψ ≤ S.l2Norm ψ :=
        ((hlam p q ψ).2 (Or.inl hψ_euclid.1)).1
      have hψ_euclid_le : S.euclidL2Norm ψ ≤ S.l2Norm ψ / lamMinus := by
        rw [mul_comm] at hψ_g_ge
        exact (le_div_iff₀ hlam_pos).mpr hψ_g_ge
      have hu_euclid_norm_le : S.euclidL2Norm u ≤ (1 + S.D ^ 2) * S.euclidL2Norm ψ :=
        hu_euclid_le
      have hu_norm : S.l2Norm u ≤ CK * S.l2Norm ψ := by
        calc S.l2Norm u
            ≤ lamPlus * S.euclidL2Norm u := hu_g_le
          _ ≤ lamPlus * ((1 + S.D ^ 2) * S.euclidL2Norm ψ) :=
              mul_le_mul_of_nonneg_left hu_euclid_norm_le hlamPlus_pos.le
          _ ≤ lamPlus * ((1 + S.D ^ 2) * (S.l2Norm ψ / lamMinus)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hψ_euclid_le (by positivity))
                hlamPlus_pos.le
          _ = CK * S.l2Norm ψ := by
              dsimp only [CK]
              ring
      exact ⟨u, hu_dom, hu_weak_pred, hu_norm⟩
    exact step2
  refine ⟨hsolve, ?_⟩
  intro ψ hψ_dbar hψ_star
  have step3 : S.l2Norm ψ ≤ CK * S.l2Norm (S.dbarStar ψ) := by
    obtain ⟨u, _, hu_weak, hu_norm⟩ := hsolve ψ hψ_dbar
    have hdstar := S.dbarStar_spec hψ_star
    obtain ⟨_, hψ_l2, hdstar_rest⟩ := hdstar
    simp only [hq_pos, ↓reduceIte] at hdstar_rest
    obtain ⟨hdstar_l2, hadj⟩ := hdstar_rest
    have hinner : S.l2Inner ψ ψ = S.l2Inner u (S.dbarStar ψ) := hadj u ψ hu_weak
    have hcs_sq : ‖S.l2Inner u (S.dbarStar ψ)‖ ^ 2 ≤
        S.l2NormSq u * S.l2NormSq (S.dbarStar ψ) :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_cauchySchwarz hu_weak.1 hdstar_l2
    have hcs : ‖S.l2Inner u (S.dbarStar ψ)‖ ≤ S.l2Norm u * S.l2Norm (S.dbarStar ψ) := by
      have h1 : ‖S.l2Inner u (S.dbarStar ψ)‖ =
          Real.sqrt (‖S.l2Inner u (S.dbarStar ψ)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      rw [h1]
      calc Real.sqrt (‖S.l2Inner u (S.dbarStar ψ)‖ ^ 2)
          ≤ Real.sqrt (S.l2NormSq u * S.l2NormSq (S.dbarStar ψ)) := Real.sqrt_le_sqrt hcs_sq
        _ = S.l2Norm u * S.l2Norm (S.dbarStar ψ) := by
            rw [Real.sqrt_mul (S.l2NormSq_nonneg u)]
            rfl
    have hsq_le : S.l2Norm ψ ^ 2 ≤ (CK * S.l2Norm (S.dbarStar ψ)) * S.l2Norm ψ := by
      have hsq : S.l2Norm ψ ^ 2 = S.l2NormSq ψ := Real.sq_sqrt (S.l2NormSq_nonneg ψ)
      calc S.l2Norm ψ ^ 2
          = S.l2NormSq ψ := hsq
        _ = (S.l2Inner ψ ψ).re := (l2Inner_self_re hψ_l2).symm
        _ = (S.l2Inner u (S.dbarStar ψ)).re := by rw [hinner]
        _ ≤ ‖S.l2Inner u (S.dbarStar ψ)‖ := Complex.re_le_norm _
        _ ≤ S.l2Norm u * S.l2Norm (S.dbarStar ψ) := hcs
        _ ≤ (CK * S.l2Norm ψ) * S.l2Norm (S.dbarStar ψ) :=
            mul_le_mul_of_nonneg_right hu_norm (S.l2Norm_nonneg _)
        _ = (CK * S.l2Norm (S.dbarStar ψ)) * S.l2Norm ψ := by ring
    by_cases h0 : S.l2Norm ψ = 0
    · rw [h0]
      exact mul_nonneg hCK_nonneg (S.l2Norm_nonneg _)
    · have hpos : 0 < S.l2Norm ψ := lt_of_le_of_ne (S.l2Norm_nonneg ψ) (Ne.symm h0)
      rw [sq] at hsq_le
      exact le_of_mul_le_mul_right hsq_le hpos
  exact step3

end Catlin.C83.W9
