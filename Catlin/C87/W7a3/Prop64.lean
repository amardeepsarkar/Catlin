import Catlin.C87.W7a2.Candidates
import Catlin.C87.W7a3.DeltaSix
import Catlin.C87.W7a2.Prop53
import Catlin.C87.W7a3.Propagation
import Catlin.C87.W7a1.DerivBounds

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87

private noncomputable def propPrK :
    ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ :=
  Classical.choose propagation

private noncomputable def cstarFn (C : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.Iic N).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le N)⟩ C

private theorem cstarFn_mono (C : ℕ → ℝ) : Monotone (cstarFn C) := by
  intro a b hab
  refine Finset.sup'_le _ _ fun k hk => ?_
  exact Finset.le_sup' C (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans hab))

private theorem cstarFn_congr {C₁ C₂ : ℕ → ℝ} {N : ℕ}
    (h : ∀ k : ℕ, k ≤ N → C₁ k = C₂ k) :
    cstarFn C₁ N = cstarFn C₂ N := by
  unfold cstarFn
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rw [h k (Finset.mem_Iic.mp hk)]
    exact Finset.le_sup' C₂ hk
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rw [← h k (Finset.mem_Iic.mp hk)]
    exact Finset.le_sup' C₁ hk

private noncomputable def mScaleFn (n T : ℕ) (C : ℕ → ℝ) : ℝ :=
  mOfBstar (cstarFn C T + (n : ℝ) + 2)

private noncomputable def k64Fn (n T : ℕ) (c_viii C_x : ℝ) (C : ℕ → ℝ) (N : ℕ) : ℝ :=
  if n = 0 then 0
  else propPrK n T (mScaleFn n T C) c_viii C (fun k => max C_x (cstarFn C k + (n : ℝ) + 2)) N

private theorem midxAbs_add {n : ℕ} (α β : Fin n → ℕ) :
    midxAbs (α + β) = midxAbs α + midxAbs β := by
  simp [midxAbs, Finset.sum_add_distrib]

private theorem sec5_midxAbs_div_T_le {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (ν : Fin n → ℕ) :
    (midxAbs ν : ℝ) / (S.T : ℝ) ≤ H.a ν + (H.b ν : ℝ) / (S.T : ℝ) := by
  unfold midxAbs Sec5Standing.a headWt Sec5Standing.b tailAbs
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i.val < v
  · have hi_len : i.val < H.Λ.length := by rw [H.cl_i_len]; exact hi
    have hnot : ¬ v ≤ i.val := Nat.not_le_of_lt hi
    simp only [hi_len, ↓reduceDIte, hnot, ↓reduceIte, Nat.cast_zero, zero_div, add_zero]
    have hlam_pos : 0 < H.Λ[i.val]'hi_len := entry_pos_of_mem_GammaPrime H.cl_i_mem i.val hi_len
    have hlam_le_T : H.Λ[i.val]'hi_len ≤ (S.T : ℝ) := by
      rcases Nat.eq_zero_or_pos i.val with h0 | hipos
      · have h0' : H.Λ[0]'(by rw [H.cl_i_len]; exact H.one_le_v) = 1 := H.lam_first_eq_one
        have heq : H.Λ[i.val]'hi_len = 1 := by simpa [h0] using h0'
        rw [heq]
        exact_mod_cast S.one_le_T
      · exact (H.cl_i_mem.2.2.2.1 i.val hi_len hipos).2
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlam_pos hlam_le_T
  · have hnot : ¬ i.val < H.Λ.length := by rw [H.cl_i_len]; exact hi
    have hle : v ≤ i.val := Nat.le_of_not_lt hi
    simp [hnot, hle]

private theorem seed_caseA {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) {ε τ : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hδ_pow : S.delta H.Λ ≤ ε ^ deltaExpBase S.T n)
    (α β : Fin n → ℕ) (ha : H.a (α + β) < 1) (hb : H.b (α + β) = 0) :
    ‖wirt α β (cplx H.r1) 0‖ ≤
      B.C_x * (Real.rpow ε (1 - H.a (α + β)) * Real.rpow τ (-(H.b (α + β) : ℝ))) := by
  have hwt_eq : listWt H.Λ (α + β) = H.a (α + β) := by
    rw [listWt_eq_headWt_add_tailAbs H.Λ_ne_nil (α + β)]
    change H.a (α + β) + (tailAbs H.Λ.length (α + β) : ℝ) / H.Λ.getLast H.Λ_ne_nil =
      H.a (α + β)
    rw [← H.b_eq_tailAbs_len, hb]
    simp
  have hwt_lt : listWt H.Λ (α + β) < 1 := by rw [hwt_eq]; exact ha
  have hclx : ‖wirt α β (cplx H.r1) 0‖ ≤
      B.C_x * Real.rpow (S.delta H.Λ) ((1 - H.a (α + β)) / 2) := by
    have h := H.cl_x α β hwt_lt
    rw [hwt_eq] at h
    exact h
  have hhalf_nn : 0 ≤ (1 - H.a (α + β)) / 2 := by linarith
  have h1 : Real.rpow (S.delta H.Λ) ((1 - H.a (α + β)) / 2) ≤
      Real.rpow (ε ^ deltaExpBase S.T n) ((1 - H.a (α + β)) / 2) :=
    Real.rpow_le_rpow (S.delta_pos H.Λ).le hδ_pow hhalf_nn
  have h2 : Real.rpow (ε ^ deltaExpBase S.T n) ((1 - H.a (α + β)) / 2) =
      Real.rpow ε ((deltaExpBase S.T n : ℝ) * ((1 - H.a (α + β)) / 2)) := by
    change (ε ^ deltaExpBase S.T n) ^ ((1 - H.a (α + β)) / 2) =
      ε ^ ((deltaExpBase S.T n : ℝ) * ((1 - H.a (α + β)) / 2))
    rw [← Real.rpow_natCast ε (deltaExpBase S.T n), ← Real.rpow_mul hε_pos.le]
  have hϖ2 : (2 : ℝ) ≤ (deltaExpBase S.T n : ℝ) := by
    have h1lt : 1 < deltaExpBase S.T n := one_lt_deltaExpBase S.two_le_T S.one_le_n
    exact_mod_cast (by omega : 2 ≤ deltaExpBase S.T n)
  have hexp_le : 1 - H.a (α + β) ≤ (deltaExpBase S.T n : ℝ) * ((1 - H.a (α + β)) / 2) := by
    calc 1 - H.a (α + β) = 2 * ((1 - H.a (α + β)) / 2) := by ring
      _ ≤ (deltaExpBase S.T n : ℝ) * ((1 - H.a (α + β)) / 2) :=
          mul_le_mul_of_nonneg_right hϖ2 hhalf_nn
  have h3 : Real.rpow ε ((deltaExpBase S.T n : ℝ) * ((1 - H.a (α + β)) / 2)) ≤
      Real.rpow ε (1 - H.a (α + β)) :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt.le hexp_le
  have hrpow_δ : Real.rpow (S.delta H.Λ) ((1 - H.a (α + β)) / 2) ≤
      Real.rpow ε (1 - H.a (α + β)) :=
    h1.trans (h2 ▸ h3)
  have hDb0 : Real.rpow τ (-(H.b (α + β) : ℝ)) = 1 := by
    rw [hb]; simp
  rw [hDb0, mul_one]
  exact hclx.trans (mul_le_mul_of_nonneg_left hrpow_δ B.C_x_pos.le)

private theorem seed_caseB {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) {ε τ : ℝ} (hε_pos : 0 < ε) (hτ_pos : 0 < τ)
    (hD_eq : H.D ε = ENNReal.ofReal τ)
    (α β : Fin n → ℕ) (ha : H.a (α + β) < 1) (hb : 1 ≤ H.b (α + β))
    (hdeg : midxAbs α + midxAbs β ≤ S.T) :
    ‖wirt α β (cplx H.r1) 0‖ ≤
      Real.rpow ε (1 - H.a (α + β)) * Real.rpow τ (-(H.b (α + β) : ℝ)) := by
  by_cases hc0 : H.c α β = 0
  · change ‖H.c α β‖ ≤ _
    rw [hc0, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hε_pos.le _) (Real.rpow_nonneg hτ_pos.le _)
  · have hp : (α, β) ∈ PsetT n S.T H.Λ H.r1 := by
      refine ⟨hdeg, ha, ?_, hc0⟩
      rw [← H.b_eq_tailAbs_len]
      exact hb
    have hle_env : envelopeT S.T H.Λ H.r1 ε ≤ ENNReal.ofReal (thetaPair H.Λ H.r1 ε α β) :=
      @envelopeT_le_thetaPair_of_mem n S.T H.Λ H.r1 ε (α, β) hp
    change envelopeT S.T H.Λ H.r1 ε = ENNReal.ofReal τ at hD_eq
    rw [hD_eq] at hle_env
    have hθ_pos : 0 < thetaPair H.Λ H.r1 ε α β :=
      @thetaPair_pos_of_mem_PsetT n S.T H.Λ H.r1 ε (α, β) hp hε_pos
    have hD_le_θ : τ ≤ thetaPair H.Λ H.r1 ε α β :=
      (ENNReal.ofReal_le_ofReal_iff hθ_pos.le).mp hle_env
    have hθ_eq : thetaPair H.Λ H.r1 ε α β =
        Real.rpow ε ((1 - H.a (α + β)) / (H.b (α + β) : ℝ)) *
          Real.rpow ‖H.c α β‖ (-(1 / (H.b (α + β) : ℝ))) := by
      unfold thetaPair
      rw [H.b_eq_tailAbs_len]
      rfl
    rw [hθ_eq] at hD_le_θ
    have hb_pos : (0 : ℝ) < (H.b (α + β) : ℝ) := by exact_mod_cast hb
    have hc_pos : 0 < ‖H.c α β‖ := norm_pos_iff.mpr hc0
    have hpow_b : Real.rpow τ (H.b (α + β) : ℝ) ≤
        Real.rpow
          (Real.rpow ε ((1 - H.a (α + β)) / (H.b (α + β) : ℝ)) *
            Real.rpow ‖H.c α β‖ (-(1 / (H.b (α + β) : ℝ))))
          (H.b (α + β) : ℝ) :=
      Real.rpow_le_rpow hτ_pos.le hD_le_θ hb_pos.le
    have hrhs_eq :
        Real.rpow
          (Real.rpow ε ((1 - H.a (α + β)) / (H.b (α + β) : ℝ)) *
            Real.rpow ‖H.c α β‖ (-(1 / (H.b (α + β) : ℝ))))
          (H.b (α + β) : ℝ) =
          Real.rpow ε (1 - H.a (α + β)) * ‖H.c α β‖⁻¹ := by
      change (ε ^ ((1 - H.a (α + β)) / (H.b (α + β) : ℝ)) *
            ‖H.c α β‖ ^ (-(1 / (H.b (α + β) : ℝ)))) ^ (H.b (α + β) : ℝ) =
          ε ^ (1 - H.a (α + β)) * ‖H.c α β‖⁻¹
      rw [Real.mul_rpow (Real.rpow_nonneg hε_pos.le _) (Real.rpow_nonneg hc_pos.le _),
        ← Real.rpow_mul hε_pos.le, ← Real.rpow_mul hc_pos.le,
        div_mul_cancel₀ _ hb_pos.ne', neg_mul, one_div_mul_cancel hb_pos.ne',
        Real.rpow_neg_one]
    rw [hrhs_eq] at hpow_b
    have hDb_pos : 0 < Real.rpow τ (H.b (α + β) : ℝ) := Real.rpow_pos_of_pos hτ_pos _
    have hmul1 : Real.rpow τ (H.b (α + β) : ℝ) * ‖H.c α β‖ ≤ Real.rpow ε (1 - H.a (α + β)) := by
      calc Real.rpow τ (H.b (α + β) : ℝ) * ‖H.c α β‖
          ≤ (Real.rpow ε (1 - H.a (α + β)) * ‖H.c α β‖⁻¹) * ‖H.c α β‖ :=
            mul_le_mul_of_nonneg_right hpow_b hc_pos.le
        _ = Real.rpow ε (1 - H.a (α + β)) * (‖H.c α β‖⁻¹ * ‖H.c α β‖) := by ring
        _ = Real.rpow ε (1 - H.a (α + β)) := by rw [inv_mul_cancel₀ hc_pos.ne', mul_one]
    have hmul2 : ‖H.c α β‖ ≤ Real.rpow ε (1 - H.a (α + β)) / Real.rpow τ (H.b (α + β) : ℝ) :=
      (le_div_iff₀' hDb_pos).mpr hmul1
    have hrp : (Real.rpow τ (H.b (α + β) : ℝ))⁻¹ = Real.rpow τ (-(H.b (α + β) : ℝ)) := by
      change (τ ^ (H.b (α + β) : ℝ))⁻¹ = τ ^ (-(H.b (α + β) : ℝ))
      exact (Real.rpow_neg hτ_pos.le _).symm
    rw [div_eq_mul_inv, hrp] at hmul2
    exact hmul2

private theorem seed_caseC {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) {ε τ : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hτ_pos : 0 < τ) (hτ_le_T : τ ≤ Real.rpow ε (1 / (S.T : ℝ)))
    (α β : Fin n → ℕ) (hdeg_gt : S.T < midxAbs α + midxAbs β) :
    1 ≤ Real.rpow ε (1 - H.a (α + β)) * Real.rpow τ (-(H.b (α + β) : ℝ)) := by
  have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
  have hdeg_div : 1 < (midxAbs (α + β) : ℝ) / (S.T : ℝ) := by
    rw [midxAbs_add]
    have hlt : (S.T : ℝ) < ((midxAbs α + midxAbs β : ℕ) : ℝ) := by exact_mod_cast hdeg_gt
    exact (one_lt_div hT_pos).mpr hlt
  have hwt_gt : 1 < H.a (α + β) + (H.b (α + β) : ℝ) / (S.T : ℝ) :=
    lt_of_lt_of_le hdeg_div (sec5_midxAbs_div_T_le H (α + β))
  have hD_pow_le : τ ^ H.b (α + β) ≤ Real.rpow ε (1 / (S.T : ℝ)) ^ H.b (α + β) :=
    pow_le_pow_left₀ hτ_pos.le hτ_le_T _
  have hD_pow_pos : 0 < τ ^ H.b (α + β) := pow_pos hτ_pos _
  have hDb_ge : Real.rpow ε (-((H.b (α + β) : ℝ) / (S.T : ℝ))) ≤
      Real.rpow τ (-(H.b (α + β) : ℝ)) := by
    have hinv_le : (Real.rpow ε (1 / (S.T : ℝ)) ^ H.b (α + β))⁻¹ ≤ (τ ^ H.b (α + β))⁻¹ :=
      inv_anti₀ hD_pow_pos hD_pow_le
    have hlhs : (Real.rpow ε (1 / (S.T : ℝ)) ^ H.b (α + β))⁻¹ =
        Real.rpow ε (-((H.b (α + β) : ℝ) / (S.T : ℝ))) := by
      change ((ε ^ (1 / (S.T : ℝ))) ^ H.b (α + β))⁻¹ = ε ^ (-((H.b (α + β) : ℝ) / (S.T : ℝ)))
      rw [← Real.rpow_natCast (ε ^ (1 / (S.T : ℝ))), ← Real.rpow_mul hε_pos.le,
        ← Real.rpow_neg hε_pos.le]
      congr 1
      ring
    have hrhs : (τ ^ H.b (α + β))⁻¹ = Real.rpow τ (-(H.b (α + β) : ℝ)) := by
      change (τ ^ H.b (α + β))⁻¹ = τ ^ (-(H.b (α + β) : ℝ))
      rw [Real.rpow_neg hτ_pos.le, Real.rpow_natCast]
    rwa [hlhs, hrhs] at hinv_le
  calc (1 : ℝ) = Real.rpow ε 0 := (Real.rpow_zero ε).symm
    _ ≤ Real.rpow ε (1 - H.a (α + β) - (H.b (α + β) : ℝ) / (S.T : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt.le (by linarith)
    _ = Real.rpow ε (1 - H.a (α + β)) * Real.rpow ε (-((H.b (α + β) : ℝ) / (S.T : ℝ))) := by
        have hadd : 1 - H.a (α + β) - (H.b (α + β) : ℝ) / (S.T : ℝ) =
            (1 - H.a (α + β)) + -((H.b (α + β) : ℝ) / (S.T : ℝ)) := by ring
        rw [hadd]
        exact Real.rpow_add hε_pos _ _
    _ ≤ Real.rpow ε (1 - H.a (α + β)) * Real.rpow τ (-(H.b (α + β) : ℝ)) :=
        mul_le_mul_of_nonneg_left hDb_ge (Real.rpow_nonneg hε_pos.le _)

private theorem seed_caseD {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) {ε τ : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (α β : Fin n → ℕ) (ha_ge : 1 ≤ H.a (α + β)) :
    1 ≤ Real.rpow ε (1 - H.a (α + β)) * Real.rpow τ (-(H.b (α + β) : ℝ)) := by
  have h1 : 1 ≤ Real.rpow ε (1 - H.a (α + β)) := by
    calc (1 : ℝ) = Real.rpow ε 0 := (Real.rpow_zero ε).symm
      _ ≤ Real.rpow ε (1 - H.a (α + β)) :=
          Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt.le (by linarith)
  have h2 : 1 ≤ Real.rpow τ (-(H.b (α + β) : ℝ)) := by
    calc (1 : ℝ) = Real.rpow τ 0 := (Real.rpow_zero τ).symm
      _ ≤ Real.rpow τ (-(H.b (α + β) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le
            (by linarith [Nat.cast_nonneg (α := ℝ) (H.b (α + β))])
  calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
    _ ≤ Real.rpow ε (1 - H.a (α + β)) * Real.rpow τ (-(H.b (α + β) : ℝ)) :=
        mul_le_mul h1 h2 zero_le_one (Real.rpow_nonneg hε_pos.le _)

private theorem seed_bound {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (D : ScaleData S B p v)
    (hD_sys : D.toApproxBoundarySystem = H.toApproxBoundarySystem)
    (hδ_pow : S.delta H.Λ ≤ D.ε ^ deltaExpBase S.T n)
    (hD_eq : H.D D.ε = ENNReal.ofReal D.τ)
    (hτ_le_T : D.τ ≤ Real.rpow D.ε (1 / (S.T : ℝ))) :
    ∀ M : ℕ, cplx D.r1 ∈ ScaledJet D.d M D.ε (max B.C_x (cstarFn B.C M + (n : ℝ) + 2)) := by
  intro M
  let K₁M : ℝ := max B.C_x (cstarFn B.C M + (n : ℝ) + 2)
  have hK1_ge1 : 1 ≤ K₁M := B.one_le_C_x.trans (le_max_left _ _)
  have hK1_nn : 0 ≤ K₁M := zero_le_one.trans hK1_ge1
  refine ScaledJet.cplx_of_contDiffOn D.smooth_r1 isOpen_unitPolydisc
    zero_mem_unitPolydisc fun α β hαβ => ?_
  have hr1_eq : D.r1 = H.r1 := by simp [ScaleData.r1, Sec5Standing.r1, hD_sys]
  have hΛ_eq : D.Λ = H.Λ := by rw [hD_sys]
  have hscale_eq : D.ε * scaleInvProd D.d (α + β) =
      Real.rpow D.ε (1 - H.a (α + β)) * Real.rpow D.τ (-(H.b (α + β) : ℝ)) := by
    rw [D.scaleInvProd_d_eq_rpow (α + β), hΛ_eq]
    change D.ε * (Real.rpow D.ε (-H.a (α + β)) * Real.rpow D.τ (-(H.b (α + β) : ℝ))) = _
    have hε_mul : D.ε * Real.rpow D.ε (-H.a (α + β)) = Real.rpow D.ε (1 - H.a (α + β)) := by
      change D.ε * D.ε ^ (-H.a (α + β)) = D.ε ^ (1 - H.a (α + β))
      calc D.ε * D.ε ^ (-H.a (α + β))
          = D.ε ^ (1 : ℝ) * D.ε ^ (-H.a (α + β)) := by rw [Real.rpow_one]
        _ = D.ε ^ (1 + -H.a (α + β)) := (Real.rpow_add D.ε_pos _ _).symm
        _ = D.ε ^ (1 - H.a (α + β)) := by ring_nf
    rw [← mul_assoc, hε_mul]
  have hbound_ord : ‖wirt α β (cplx D.r1) 0‖ ≤ K₁M := by
    have hdb := (derivBounds D.toApproxBoundarySystem α β zero_mem_unitPolydisc).1
    have hC_le : B.C (midxAbs α + midxAbs β) ≤ cstarFn B.C M := B.le_Cstar hαβ
    have h1 : ‖wirt α β (cplx D.r1) 0‖ ≤ cstarFn B.C M + (n : ℝ) + 2 :=
      hdb.trans (by linarith)
    exact h1.trans (le_max_right _ _)
  rw [hr1_eq]
  by_cases ha : H.a (α + β) < 1
  · by_cases hb : H.b (α + β) = 0
    · have hA := seed_caseA H (τ := D.τ) D.ε_pos D.ε_lt_one hδ_pow α β ha hb
      have hrpow_nn : 0 ≤ Real.rpow D.ε (1 - H.a (α + β)) * Real.rpow D.τ (-(H.b (α + β) : ℝ)) :=
        mul_nonneg (Real.rpow_nonneg D.ε_pos.le _) (Real.rpow_nonneg D.τ_pos.le _)
      calc ‖wirt α β (cplx H.r1) 0‖
          ≤ B.C_x * (Real.rpow D.ε (1 - H.a (α + β)) * Real.rpow D.τ (-(H.b (α + β) : ℝ))) := hA
        _ ≤ K₁M * (Real.rpow D.ε (1 - H.a (α + β)) * Real.rpow D.τ (-(H.b (α + β) : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nn
        _ = K₁M * (D.ε * scaleInvProd D.d (α + β)) := by rw [hscale_eq]
        _ = K₁M * D.ε * scaleInvProd D.d (α + β) := by ring
    · have hb_ge1 : 1 ≤ H.b (α + β) := Nat.one_le_iff_ne_zero.mpr hb
      by_cases hdeg : midxAbs α + midxAbs β ≤ S.T
      · have hB := seed_caseB H D.ε_pos D.τ_pos hD_eq α β ha hb_ge1 hdeg
        have hscale_nn : 0 ≤ D.ε * scaleInvProd D.d (α + β) :=
          mul_nonneg D.ε_pos.le (scaleInvProd_nonneg D.isScaleVec_d.nonneg _)
        calc ‖wirt α β (cplx H.r1) 0‖
            ≤ Real.rpow D.ε (1 - H.a (α + β)) * Real.rpow D.τ (-(H.b (α + β) : ℝ)) := hB
          _ = 1 * (D.ε * scaleInvProd D.d (α + β)) := by rw [one_mul, hscale_eq]
          _ ≤ K₁M * (D.ε * scaleInvProd D.d (α + β)) :=
              mul_le_mul_of_nonneg_right hK1_ge1 hscale_nn
          _ = K₁M * D.ε * scaleInvProd D.d (α + β) := by ring
      · have hC := seed_caseC H D.ε_pos D.ε_lt_one D.τ_pos hτ_le_T α β (Nat.lt_of_not_le hdeg)
        have hge1 : 1 ≤ D.ε * scaleInvProd D.d (α + β) := by rwa [hscale_eq]
        rw [← hr1_eq]
        calc ‖wirt α β (cplx D.r1) 0‖
            ≤ K₁M := hbound_ord
          _ = K₁M * 1 := (mul_one _).symm
          _ ≤ K₁M * (D.ε * scaleInvProd D.d (α + β)) := mul_le_mul_of_nonneg_left hge1 hK1_nn
          _ = K₁M * D.ε * scaleInvProd D.d (α + β) := by ring
  · have hD := seed_caseD H D.ε_pos D.ε_lt_one D.τ_pos D.τ_le_one α β (not_lt.mp ha)
    have hge1 : 1 ≤ D.ε * scaleInvProd D.d (α + β) := by rwa [hscale_eq]
    rw [← hr1_eq]
    calc ‖wirt α β (cplx D.r1) 0‖
        ≤ K₁M := hbound_ord
      _ = K₁M * 1 := (mul_one _).symm
      _ ≤ K₁M * (D.ε * scaleInvProd D.d (α + β)) := mul_le_mul_of_nonneg_left hge1 hK1_nn
      _ = K₁M * D.ε * scaleInvProd D.d (α + β) := by ring

/-- [c87:prop:6.4] Improved two-scale origin Wirtinger derivative bounds `(6.13)`–`(6.14)` at `(δ'', D^{(T)}(δ''))` for all multi-indices `|α| + |β| ≤ N` (Catlin 1987, Proposition 6.4, p. 167). -/
theorem Prop64 :
    ∃ K64 : ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ,
      (∀ n T c_viii C_x C N, 0 ≤ K64 n T c_viii C_x C N) ∧
      (∀ (n T N : ℕ) (c_viii C_x : ℝ) {C₁ C₂ : ℕ → ℝ},
        (∀ k : ℕ, k ≤ N + n * (T + 2) → C₁ k = C₂ k) →
        K64 n T c_viii C_x C₁ N = K64 n T c_viii C_x C₂ N) ∧
      ∀ ⦃n : ℕ⦄ {S : StandingData n} {B : BoundDatum} {p v : ℕ}
        (H : Sec5Standing S B p v),
        S.δ₀ ≤ H.deltaSix →
        ∀ i₀ : Fin H.candCount,
          IsLeast
            {i : Fin H.candCount |
              ∃ hi : i.val + 1 < H.candCount,
                ∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1}
            i₀ →
          let lam_next : ℝ := H.candLam i₀
          let δ'' : ℝ := S.delta (H.Λ ++ [lam_next])
          ∀ N : ℕ,
            (∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
              ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
                ‖wirt α β (cplx (H.rSys i)) 0‖ ≤
                  K64 n S.T B.c_viii B.C_x B.C N *
                    Real.rpow δ'' (listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ))) ∧
            (∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
              ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ N →
                ‖wirt α β ((H.L i).coeff k) 0‖ ≤
                  K64 n S.T B.c_viii B.C_x B.C N *
                    scaleVec n H.Λ δ'' (H.DReal δ'') k *
                    Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) *
                    Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ))) := by
  refine ⟨k64Fn, ?_, ?_, ?_⟩
  · intro n T c_viii C_x C N
    unfold k64Fn
    split_ifs
    · exact le_rfl
    · exact (Classical.choose_spec propagation).1 n T (mScaleFn n T C) c_viii C _ N
  · intro n T N c_viii C_x C₁ C₂ hC
    unfold k64Fn
    split_ifs with hn
    · rfl
    · have hm_eq : mScaleFn n T C₁ = mScaleFn n T C₂ := by
        unfold mScaleFn
        have hcstar : cstarFn C₁ T = cstarFn C₂ T := by
          refine cstarFn_congr fun k hk => hC k ?_
          have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          have hmul : T + 2 ≤ n * (T + 2) := by
            calc T + 2 = 1 * (T + 2) := (one_mul _).symm
              _ ≤ n * (T + 2) := Nat.mul_le_mul_right (T + 2) hn1
          omega
        rw [hcstar]
      rw [hm_eq]
      refine (Classical.choose_spec propagation).2.1 n T N (mScaleFn n T C₂) c_viii fun k hk => ?_
      refine ⟨hC k hk, ?_⟩
      rw [cstarFn_congr fun m hm => hC m (hm.trans hk)]
  · intro n S B p v H hδ₀ i₀ hi₀ lam_next δ'' N
    have hδ₅₁ : S.δ₀ ≤ H.deltaFiveOne :=
      hδ₀.trans (deltaSix_le_deltaFiveOne n S.q S.T B)
    obtain ⟨i₀', hi_succ, hi₀', h53_step1, h53_step2, _, αBar, βBar, h53_456, h53_7⟩ :=
      Prop53 H hδ₅₁
    have hi₀_eq : i₀' = i₀ := le_antisymm (hi₀'.2 hi₀.1) (hi₀.2 hi₀'.1)
    subst i₀'
    have hδ''_pos : 0 < δ'' := h53_step2.1
    have hδ''_lt : δ'' < 1 := S.delta_lt_one (H.Λ ++ [lam_next])
    have hδ''_le_δ' : δ'' ≤ S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]) :=
      (lt_of_le_of_lt h53_step2.2.1 h53_step2.2.2.1).le
    have hδ''_Icc : δ'' ∈ Set.Icc δ'' (S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩])) :=
      ⟨le_rfl, hδ''_le_δ'⟩
    have hσ_bounds := h53_7.1 δ'' hδ''_Icc
    have hτ_pos : 0 < H.DReal δ'' := by
      have hlam_pos : 0 < lam_next :=
        lt_of_lt_of_le (by norm_num) ((two_le_tildeLam H.Λ).trans h53_step1.1)
      have hprod_pos : 0 < H.mT * Real.rpow δ'' (1 / lam_next) :=
        mul_pos H.mT_pos (Real.rpow_pos_of_pos hδ''_pos _)
      exact lt_of_lt_of_le hprod_pos hσ_bounds.1
    have hτ_le : H.DReal δ'' ≤ 1 := hσ_bounds.2.1.trans hσ_bounds.2.2.1
    have htau_ge : v < n → H.mT * Real.rpow δ'' (1 / H.toApproxBoundarySystem.lamV) ≤ H.DReal δ'' := by
      intro _
      have hlamV_pos : 0 < H.toApproxBoundarySystem.lamV := H.toApproxBoundarySystem.lamV_pos
      have hlamV_le : H.toApproxBoundarySystem.lamV ≤ lam_next :=
        H.toApproxBoundarySystem.lamV_le_tildeLam.trans h53_step1.1
      have hinv_le : 1 / lam_next ≤ 1 / H.toApproxBoundarySystem.lamV :=
        one_div_le_one_div_of_le hlamV_pos hlamV_le
      have hrpow_le : Real.rpow δ'' (1 / H.toApproxBoundarySystem.lamV) ≤
          Real.rpow δ'' (1 / lam_next) :=
        Real.rpow_le_rpow_of_exponent_ge hδ''_pos hδ''_lt.le hinv_le
      exact (mul_le_mul_of_nonneg_left hrpow_le H.mT_pos.le).trans hσ_bounds.1
    let D : ScaleData S B p v :=
      ScaleData.ofSystem H.toApproxBoundarySystem δ'' (H.DReal δ'') H.mT
        hδ''_pos hδ''_lt hτ_pos hτ_le H.mT_pos H.mT_le_one htau_ge
    let K₁ : ℕ → ℝ := fun k => max B.C_x (cstarFn B.C k + (n : ℝ) + 2)
    have hK1_mono : Monotone K₁ := fun _ _ hab =>
      max_le_max le_rfl (by linarith [cstarFn_mono B.C hab])
    have hK1_ge1 : ∀ M : ℕ, 1 ≤ K₁ M := fun M => B.one_le_C_x.trans (le_max_left _ _)
    have hD_eq_ofReal : H.D δ'' = ENNReal.ofReal (H.DReal δ'') := by
      have hstep56 := h53_456.2.2.2 δ'' hδ''_Icc
      rw [hstep56.2.1, hstep56.2.2]
    have hr1 : ∀ M : ℕ, cplx D.r1 ∈ ScaledJet D.d M D.ε (K₁ M) :=
      seed_bound H D rfl h53_step2.2.2.2.2 hD_eq_ofReal hσ_bounds.2.1
    have hH4_D :
        p + 2 ≤ v →
          D.ε ≤ epsSixTwo n S.T D.c_tau B.c_viii (K₁ 2) (B.C 0) (B.derivBoundMax n 2) := by
      intro _
      have hK1_2 : K₁ 2 = max B.C_x (B.derivBoundMax n 2) := by
        dsimp [K₁]
        rw [B.derivBoundMax_eq_Cstar_add n 2]
        rfl
      have hc_eq : D.c_tau = B.mScale n S.T := rfl
      rw [hK1_2, hc_eq]
      exact (S.delta_le_δ₀ (H.Λ ++ [lam_next])).trans
        (hδ₀.trans (deltaSix_le_epsSixTwo_mScale n S.q S.T B))
    have hprop := (Classical.choose_spec propagation).2.2 D hK1_mono hK1_ge1 hr1 hH4_D N
    have hn_ne : n ≠ 0 := Nat.ne_of_gt S.n_pos
    have hmT_eq : mScaleFn n S.T B.C = H.mT := by
      change mOfBstar (cstarFn B.C S.T + (n : ℝ) + 2) = B.mScale n S.T
      rw [BoundDatum.mScale, B.derivBoundMax_eq_Cstar_add n S.T]
      rfl
    have hK64_eq :
        k64Fn n S.T B.c_viii B.C_x B.C N = propPrK n S.T D.c_tau B.c_viii B.C K₁ N := by
      unfold k64Fn
      split_ifs with h0
      · exact False.elim (hn_ne h0)
      · rw [hmT_eq]
        rfl
    have hd_lt_eq : ∀ i : Fin n, i.val < v → D.d i = Real.rpow δ'' (listRecip n H.Λ i) := by
      intro i hiv
      have hi_len : i.val < H.Λ.length := by rw [H.cl_i_len]; exact hiv
      rw [D.d_of_lt hiv, listRecip_of_lt H.Λ hi_len, one_div]
      rfl
    refine ⟨fun i hi α β hαβ => ?_, fun i k hi1 hiv α β hαβ => ?_⟩
    · have hiv : i.val < v := by
        rcases hi with h0 | ⟨_, hlt⟩
        · rw [h0]; exact H.one_le_v
        · exact hlt
      have hjet := (hprop.1 i hi).2 α β hαβ
      change ‖wirt α β (cplx (H.rSys i)) 0‖ ≤
        propPrK n S.T D.c_tau B.c_viii B.C K₁ N * D.d i * scaleInvProd D.d (α + β) at hjet
      rw [← hK64_eq, mul_assoc, hd_lt_eq i hiv, D.scaleInvProd_d_eq_rpow (α + β)] at hjet
      change ‖wirt α β (cplx (H.rSys i)) 0‖ ≤
          k64Fn n S.T B.c_viii B.C_x B.C N *
            (Real.rpow δ'' (listRecip n H.Λ i) *
              (Real.rpow δ'' (-H.a (α + β)) * Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)))) at hjet
      have hmul_rpow :
          Real.rpow δ'' (listRecip n H.Λ i) *
              (Real.rpow δ'' (-H.a (α + β)) * Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ))) =
            Real.rpow δ'' (listRecip n H.Λ i - H.a (α + β)) *
              Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)) := by
        have hrp_add :
            Real.rpow δ'' (listRecip n H.Λ i) * Real.rpow δ'' (-H.a (α + β)) =
              Real.rpow δ'' (listRecip n H.Λ i - H.a (α + β)) := by
          change δ'' ^ listRecip n H.Λ i * δ'' ^ (-H.a (α + β)) =
            δ'' ^ (listRecip n H.Λ i - H.a (α + β))
          rw [← Real.rpow_add hδ''_pos, sub_eq_add_neg]
        rw [← mul_assoc, hrp_add]
      rw [hmul_rpow, ← mul_assoc] at hjet
      exact hjet
    · have hjet := (hprop.2 i k hi1 hiv).2 α β hαβ
      change ‖wirt α β ((H.L i).coeff k) 0‖ ≤
        propPrK n S.T D.c_tau B.c_viii B.C K₁ N * (D.d k / D.d i) * scaleInvProd D.d (α + β) at hjet
      rw [← hK64_eq, mul_assoc] at hjet
      have hdk : D.d k = scaleVec n H.Λ δ'' (H.DReal δ'') k := rfl
      have hdi_inv : (D.d i)⁻¹ = Real.rpow δ'' (-listRecip n H.Λ i) := by
        rw [hd_lt_eq i hiv]
        exact (Real.rpow_neg hδ''_pos.le _).symm
      rw [div_eq_mul_inv, hdk, hdi_inv, D.scaleInvProd_d_eq_rpow (α + β)] at hjet
      change ‖wirt α β ((H.L i).coeff k) 0‖ ≤
          k64Fn n S.T B.c_viii B.C_x B.C N *
            ((scaleVec n H.Λ δ'' (H.DReal δ'') k * Real.rpow δ'' (-listRecip n H.Λ i)) *
              (Real.rpow δ'' (-H.a (α + β)) * Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)))) at hjet
      have hmul_rpow :
          (scaleVec n H.Λ δ'' (H.DReal δ'') k * Real.rpow δ'' (-listRecip n H.Λ i)) *
              (Real.rpow δ'' (-H.a (α + β)) * Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ))) =
            scaleVec n H.Λ δ'' (H.DReal δ'') k *
              Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) *
              Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)) := by
        calc (scaleVec n H.Λ δ'' (H.DReal δ'') k * Real.rpow δ'' (-listRecip n H.Λ i)) *
                (Real.rpow δ'' (-H.a (α + β)) * Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)))
            = scaleVec n H.Λ δ'' (H.DReal δ'') k *
                (Real.rpow δ'' (-listRecip n H.Λ i) * Real.rpow δ'' (-H.a (α + β))) *
                Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)) := by ring
          _ = scaleVec n H.Λ δ'' (H.DReal δ'') k *
                Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) *
                Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)) := by
              have hrp_add :
                  Real.rpow δ'' (-listRecip n H.Λ i) * Real.rpow δ'' (-H.a (α + β)) =
                    Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) := by
                change δ'' ^ (-listRecip n H.Λ i) * δ'' ^ (-H.a (α + β)) =
                  δ'' ^ (-listRecip n H.Λ i - H.a (α + β))
                rw [← Real.rpow_add hδ''_pos, sub_eq_add_neg]
              rw [hrp_add]
      rw [hmul_rpow] at hjet
      have hassoc :
          k64Fn n S.T B.c_viii B.C_x B.C N *
              (scaleVec n H.Λ δ'' (H.DReal δ'') k *
                Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) *
                Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ))) =
            k64Fn n S.T B.c_viii B.C_x B.C N *
              scaleVec n H.Λ δ'' (H.DReal δ'') k *
              Real.rpow δ'' (-listRecip n H.Λ i - H.a (α + β)) *
              Real.rpow (H.DReal δ'') (-(H.b (α + β) : ℝ)) := by
        ring
      rwa [hassoc] at hjet

end Catlin.C87
