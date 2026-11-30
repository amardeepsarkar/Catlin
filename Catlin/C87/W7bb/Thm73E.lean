import Catlin.C87.W7bb.Thm73Setting
import Catlin.Standard.Holomorphic.Pullback

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-- [c87:aux:W7b-73-E] Polynomial automorphism, head diagonal scaling, tail dependence, `C^T(P̄_4)` norm bound, tail Jacobian bounds, and closed-polydisc image inclusions for `E = Φ ∘ G ∘ Δ_κ` (Clause `(E1)` of Theorem 7.3). -/
theorem thm73E {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ} {R₀ R : ℝ}
    {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys) :
    IsPolyAutomorphism st.E ∧
    st.E 0 = 0 ∧
    (∀ j : Fin n, j.val < v → ∀ z : Cn n,
      st.E z j = (Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j) : ℂ) * z j) ∧
    (∀ j : Fin n, v ≤ j.val →
      (∀ z : Cn n, st.E z j = (st.Dγ : ℂ) * st.G (st.DeltaKappa z) j) ∧
      DependsOnTailFrom st.vIdx (fun z => st.E z j)) ∧
    CTnorm S.T (closedPolydiscR n 4) st.E ≤
      st.C_Gchi * Real.rpow st.γ (1 / (S.T : ℝ)) ∧
    ((∀ j m : Fin n, v ≤ j.val → v ≤ m.val → ∀ z ∈ closedPolydiscR n 4,
        ‖dz j (fun w => st.E w m) z‖ ≤
          st.Dγ * Real.rpow st.κ (1 / st.lam_next) * st.C_Gchi) ∧
      (∀ j m : Fin n, v ≤ j.val → m.val < v → ∀ z : Cn n,
        dz j (fun w => st.E w m) z = 0)) ∧
    (Set.MapsTo st.E (closedPolydiscR n 2)
        (closedPolydiscR n (st.ρ₀ * Real.rpow st.γ (1 / (S.T : ℝ)))) ∧
      closedPolydiscR n (st.ρ₀ * Real.rpow st.γ (1 / (S.T : ℝ))) ⊆
        closedPolydiscR n (Real.rpow st.γ (1 / (S.T : ℝ)) / 2) ∧
      closedPolydiscR n (Real.rpow st.γ (1 / (S.T : ℝ)) / 2) ⊆
        polydiscR n (1 / 2)) := by
  have step1 : IsPolyAutomorphism st.E ∧ st.E 0 = 0 :=
    ⟨st.isPolyAutomorphism_E, st.E_zero⟩
  have step2 : AdmissibleMap st.vIdx st.G :=
    st.admissible_G
  have step3 : ∀ j : Fin n, j.val < v → ∀ z : Cn n,
      st.E z j = (Real.rpow (st.γ * st.κ) (1 / st.tildeWeight j) : ℂ) * z j :=
    fun _ hj z => st.E_apply_lt hj z
  have step4 : ∀ j : Fin n, v ≤ j.val →
      (∀ z : Cn n, st.E z j = (st.Dγ : ℂ) * st.G (st.DeltaKappa z) j) ∧
      DependsOnTailFrom st.vIdx (fun z => st.E z j) :=
    fun _ hj => st.E_apply_ge hj
  have step5 : Set.MapsTo st.DeltaKappa (closedPolydiscR n 4) (closedPolydiscR n 2) :=
    st.DeltaKappa_mapsTo_closedPolydiscR_two.2
  have step6 : ∀ (m : Fin n) (ν : Fin n → ℕ), midxAbs ν ≤ S.T → ∀ z ∈ closedPolydiscR n 4,
      wirt ν 0 (fun w => st.E w m) z =
        (st.phiScale m : ℂ) * (∏ j : Fin n, (st.deltaKappaScale j : ℂ) ^ ν j) *
          wirt ν 0 (fun u => st.G u m) (st.DeltaKappa z) := by
    intro m ν _ z _
    have hE_eq : (fun w => st.E w m) =
        fun w => (st.phiScale m : ℂ) * ((fun u => st.G u m) ∘ st.DeltaKappa) w := rfl
    have hGm_diff : Differentiable ℂ (fun u => st.G u m) :=
      (EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable.comp step2.differentiable
    have hGm_cd : ContDiffOn ℝ ∞ (fun u => st.G u m) Set.univ :=
      hGm_diff.differentiableOn.contDiffOn_real isOpen_univ le_rfl
    have hΔ : ∀ (w : Cn n) (k : Fin n), st.DeltaKappa w k = (st.deltaKappaScale k : ℂ) * w k :=
      fun _ _ => rfl
    rw [hE_eq, wirt_const_mul]
    dsimp only
    rw [Standard.Holomorphic.wirt_comp_of_eq_diagReal hΔ isOpen_univ hGm_cd ν 0 (Set.mem_univ _)]
    simp only [Pi.zero_apply, add_zero]
    rw [← mul_assoc]
  have step7 : ∀ m : Fin n, st.phiScale m ≤ Real.rpow st.γ (1 / (S.T : ℝ)) :=
    st.phiScale_le_rpow_T
  have hG_wirt_le : ∀ (m : Fin n) (ν : Fin n → ℕ), midxAbs ν ≤ S.T →
      ∀ z ∈ closedPolydiscR n 4,
        ‖wirt ν 0 (fun u => st.G u m) (st.DeltaKappa z)‖ ≤ st.C_Gchi := by
    intro m ν hν z hz
    have h1 : ‖wirt ν 0 (fun u => st.G u m) (st.DeltaKappa z)‖ ≤
        CTnorm S.T (closedPolydiscR n 2) st.G :=
      norm_wirt_le_CTnorm_closedPolydiscR step2.differentiable hν (step5 hz)
    have h2 : CTnorm S.T (closedPolydiscR n 2) st.G ≤ st.C_Gchi / (n : ℝ) := st.hG_CTnorm
    have h3 : st.C_Gchi / (n : ℝ) ≤ st.C_Gchi :=
      div_le_self st.C_Gchi_pos.le (by exact_mod_cast S.one_le_n)
    exact h1.trans (h2.trans h3)
  have step8 : CTnorm S.T (closedPolydiscR n 4) st.E ≤
      st.C_Gchi * Real.rpow st.γ (1 / (S.T : ℝ)) := by
    have hRHS_nn : 0 ≤ st.C_Gchi * Real.rpow st.γ (1 / (S.T : ℝ)) :=
      mul_nonneg st.C_Gchi_pos.le (Real.rpow_nonneg st.γ_pos.le _)
    refine CTnorm_le_of_bound hRHS_nn fun m ν hν z hz => ?_
    rw [step6 m ν hν z hz, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (st.phiScale_pos m).le]
    have hphi_le : st.phiScale m ≤ Real.rpow st.γ (1 / (S.T : ℝ)) := step7 m
    have hprod_le : ‖∏ j : Fin n, (st.deltaKappaScale j : ℂ) ^ ν j‖ ≤ 1 := by
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (st.deltaKappaScale_pos j).le]
      have hdk_le : st.deltaKappaScale j ≤ 1 := by
        have h1 := st.deltaKappaScale_le_half_ρ₃ j
        have h2 := st.ρ₃_le_quarter
        linarith
      exact pow_le_one₀ (st.deltaKappaScale_pos j).le hdk_le
    have h12 : st.phiScale m * ‖∏ j : Fin n, (st.deltaKappaScale j : ℂ) ^ ν j‖ ≤
        Real.rpow st.γ (1 / (S.T : ℝ)) := by
      calc st.phiScale m * ‖∏ j : Fin n, (st.deltaKappaScale j : ℂ) ^ ν j‖
          ≤ Real.rpow st.γ (1 / (S.T : ℝ)) * 1 :=
            mul_le_mul hphi_le hprod_le (norm_nonneg _) (Real.rpow_nonneg st.γ_pos.le _)
        _ = Real.rpow st.γ (1 / (S.T : ℝ)) := mul_one _
    calc st.phiScale m * ‖∏ j : Fin n, (st.deltaKappaScale j : ℂ) ^ ν j‖ *
          ‖wirt ν 0 (fun u => st.G u m) (st.DeltaKappa z)‖
        ≤ Real.rpow st.γ (1 / (S.T : ℝ)) * st.C_Gchi :=
          mul_le_mul h12 (hG_wirt_le m ν hν z hz) (norm_nonneg _)
            (Real.rpow_nonneg st.γ_pos.le _)
      _ = st.C_Gchi * Real.rpow st.γ (1 / (S.T : ℝ)) := mul_comm _ _
  have step9 :
      (∀ j m : Fin n, v ≤ j.val → v ≤ m.val → ∀ z ∈ closedPolydiscR n 4,
        ‖dz j (fun w => st.E w m) z‖ ≤
          st.Dγ * Real.rpow st.κ (1 / st.lam_next) * st.C_Gchi) ∧
      (∀ j m : Fin n, v ≤ j.val → m.val < v → ∀ z : Cn n,
        dz j (fun w => st.E w m) z = 0) := by
    refine ⟨fun j m hj hm z hz => ?_, fun j m hj hm z => ?_⟩
    · have hν : midxAbs (unitMidx j) ≤ S.T := by
        simpa [midxAbs_unitMidx] using S.one_le_T
      rw [← wirt_unitMidx_left j (fun w => st.E w m), step6 m (unitMidx j) hν z hz]
      have hm_len : ¬ m.val < sys.Λ.length := by rw [sys.cl_i_len]; omega
      have hphi_m : st.phiScale m = st.Dγ := by
        simp [thm73Setting.phiScale, phiScaleOf, hm_len]
      have hprod : (∏ k : Fin n, (st.deltaKappaScale k : ℂ) ^ unitMidx j k) =
          (Real.rpow st.κ (1 / st.lam_next) : ℂ) := by
        rw [Finset.prod_eq_single j]
        · simp [unitMidx, thm73Setting.deltaKappaScale, st.tildeWeight_of_ge hj]
        · intro k _ hkj
          simp [unitMidx, hkj]
        · intro hj_mem
          exact False.elim (hj_mem (Finset.mem_univ j))
      have hD_nn : 0 ≤ Real.rpow st.κ (1 / st.lam_next) :=
        Real.rpow_nonneg st.κ_pos.le _
      rw [hphi_m, hprod, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg st.Dγ_pos.le, Real.norm_of_nonneg hD_nn]
      exact mul_le_mul_of_nonneg_left (hG_wirt_le m (unitMidx j) hν z hz)
        (mul_nonneg st.Dγ_pos.le hD_nn)
    · have heq : (fun w : Cn n => st.E w m) =
          fun w => (Real.rpow (st.γ * st.κ) (1 / st.tildeWeight m) : ℂ) * w m :=
        funext (step3 m hm)
      have hne : m ≠ j := fun h => by subst h; omega
      simp [heq, dz_const_mul, dz_coord, hne]
  have step10 :
      Set.MapsTo st.E (closedPolydiscR n 2)
        (closedPolydiscR n (st.ρ₀ * Real.rpow st.γ (1 / (S.T : ℝ)))) ∧
      closedPolydiscR n (st.ρ₀ * Real.rpow st.γ (1 / (S.T : ℝ))) ⊆
        closedPolydiscR n (Real.rpow st.γ (1 / (S.T : ℝ)) / 2) ∧
      closedPolydiscR n (Real.rpow st.γ (1 / (S.T : ℝ)) / 2) ⊆
        polydiscR n (1 / 2) :=
    st.E_mapsTo_closedPolydiscR_two
  exact ⟨step1.1, step1.2, step3, step4, step8, step9, step10⟩

end Catlin.C87.W7b
