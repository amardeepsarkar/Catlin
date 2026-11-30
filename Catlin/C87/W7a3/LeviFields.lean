import Catlin.C87.W7a3.ScaleData
import Catlin.C87.W7a1.JetsAtZero
import Catlin.C87.W7a3.ScaledJetCalculus

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- Finite-sum closure for `ScaledJet` with uniform coefficient bound `C`. -/
private theorem scaledJet_sum_const {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j : Fin n, 0 ≤ d j)
    {N : ℕ} {A C : ℝ} {ι : Type*} (s : Finset ι) (g : ι → Cn n → ℂ)
    (hg : ∀ i ∈ s, g i ∈ ScaledJet d N A C) :
    (∑ i ∈ s, g i) ∈ ScaledJet d N A ((s.card : ℝ) * C) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ScaledJet.zero_mem hd N (by simp)
  | @insert a s ha ih =>
    have hcard : ((insert a s).card : ℝ) * C = C + (s.card : ℝ) * C := by
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_insert ha, hcard]
    exact ScaledJet.add
      (hg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

/-- [c87:aux:W7a-levi-fields] Scaled origin jet bounds `a^i_l ∈ 𝓙^N_d(d_l / ε^{1/2}; K_{lf})` for the Levi vector fields `L_2, …, L_{p+1}` when `p ≥ 1` and `r_1 ∈ 𝓙^{N+1}_d(ε; K_1)` (Catlin 1987, (6.5)–(6.6)). -/
theorem leviFields {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (D : ScaleData S B p v) (hp : 1 ≤ p) (N : ℕ) {K₁ : ℝ}
    (hr1 : cplx D.r1 ∈ ScaledJet D.d (N + 1) D.ε K₁) :
    let Krec : ℕ → ℝ := fun m =>
      Nat.rec (1 / (1 : ℝ)) (fun k prev => max prev ((2 : ℝ) ^ (k + 1) * K₁ * prev / (1 : ℝ))) m
    let K_lf : ℝ :=
      (D.c_tau)⁻¹ * B.Cstar N * max 1 ((n : ℝ) * (4 : ℝ) ^ N * Krec N * K₁)
    ∀ (i l : Fin n), 1 ≤ i.val → i.val ≤ p →
      (D.L i).coeff l ∈ ScaledJet D.d N (D.d l / Real.rpow D.ε (1 / 2)) K_lf := by
  intro Krec K_lf
  have hsqrt_pos : 0 < Real.rpow D.ε (1 / 2) := Real.rpow_pos_of_pos D.ε_pos _
  have hsqrt_sq : Real.rpow D.ε (1 / 2) * Real.rpow D.ε (1 / 2) = D.ε := by
    change D.ε ^ ((1 : ℝ) / 2) * D.ε ^ ((1 : ℝ) / 2) = D.ε
    rw [← Real.rpow_add D.ε_pos]
    norm_num
  have hK1_nonneg : 0 ≤ K₁ :=
    nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) (ScaledJet.norm_eval_zero_le hr1)) D.ε_pos
  have h2v : 2 ≤ v := by
    have := D.hpv
    omega
  -- Step 1: `l ≥ 2` (`1 ≤ l.val`): `a^i_l ∈ 𝓙^N_d(1; C^*_N)` by (vii) and `d_l / ε^{1/2} ≥ c_τ`.
  have hstep1 :
      ∀ (i l : Fin n), 1 ≤ i.val → i.val ≤ p → 1 ≤ l.val →
        (D.L i).coeff l ∈
          ScaledJet D.d N (D.d l / Real.rpow D.ε (1 / 2)) ((D.c_tau)⁻¹ * B.Cstar N) := by
    intro i l hi1 hip hl1
    have hiv : i.val < v := lt_of_le_of_lt hip D.hpv
    have h_ord : (D.L i).coeff l ∈ ScaledJet D.d N 1 (B.Cstar N) :=
      D.coeff_mem_ScaledJet i l hi1 hiv N
    have h_scale_lb : D.c_tau * Real.rpow D.ε (1 / 2) ≤ D.d l := by
      by_cases hlv : l.val < v
      · rw [D.d_of_lt hlv]
        have hlam_ge2 : 2 ≤ D.Λ[l.val]'(by rw [D.cl_i_len]; exact hlv) :=
          (D.cl_i_mem.2.2.2.1 l.val (by rw [D.cl_i_len]; exact hlv) hl1).1
        have hexp : 1 / (D.Λ[l.val]'(by rw [D.cl_i_len]; exact hlv)) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hlam_ge2
        have hrpow : Real.rpow D.ε (1 / 2) ≤
            Real.rpow D.ε (1 / (D.Λ[l.val]'(by rw [D.cl_i_len]; exact hlv))) :=
          Real.rpow_le_rpow_of_exponent_ge D.ε_pos D.ε_lt_one.le hexp
        calc D.c_tau * Real.rpow D.ε (1 / 2)
            ≤ 1 * Real.rpow D.ε (1 / 2) :=
              mul_le_mul_of_nonneg_right D.c_tau_le_one hsqrt_pos.le
          _ = Real.rpow D.ε (1 / 2) := one_mul _
          _ ≤ Real.rpow D.ε (1 / (D.Λ[l.val]'(by rw [D.cl_i_len]; exact hlv))) := hrpow
      · have hvl : v ≤ l.val := Nat.le_of_not_lt hlv
        have hvn : v < n := lt_of_le_of_lt hvl l.isLt
        rw [D.d_of_ge hvl]
        have hlamV_ge2 : 2 ≤ D.lamV := by
          change 2 ≤ D.toApproxBoundarySystem.lamV
          rw [D.toApproxBoundarySystem.lamV_eq_getElem]
          exact (D.cl_i_mem.2.2.2.1 (v - 1) (by rw [D.cl_i_len]; omega) (by omega)).1
        have hexp : 1 / D.lamV ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlamV_ge2
        have hrpow : Real.rpow D.ε (1 / 2) ≤ Real.rpow D.ε (1 / D.lamV) :=
          Real.rpow_le_rpow_of_exponent_ge D.ε_pos D.ε_lt_one.le hexp
        calc D.c_tau * Real.rpow D.ε (1 / 2)
            ≤ D.c_tau * Real.rpow D.ε (1 / D.lamV) :=
              mul_le_mul_of_nonneg_left hrpow D.c_tau_pos.le
          _ ≤ D.τ := D.tau_ge_lamV hvn
    have h_div_ge : 1 ≤ (D.c_tau)⁻¹ * (D.d l / Real.rpow D.ε (1 / 2)) := by
      have h1 : D.c_tau ≤ D.d l / Real.rpow D.ε (1 / 2) := (le_div_iff₀ hsqrt_pos).mpr h_scale_lb
      calc (1 : ℝ) = (D.c_tau)⁻¹ * D.c_tau := (inv_mul_cancel₀ D.c_tau_pos.ne').symm
        _ ≤ (D.c_tau)⁻¹ * (D.d l / Real.rpow D.ε (1 / 2)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr D.c_tau_pos.le)
    have hcalc1 := scaledJetCalculus D.isScaleVec_d N one_pos one_pos (B.Cstar_nonneg N) zero_le_one
    have h_mono := hcalc1.1.1 le_rfl h_div_ge le_rfl h_ord
    have hcalc2 := scaledJetCalculus D.isScaleVec_d N
      (div_pos (D.d_pos l) hsqrt_pos) one_pos (B.Cstar_nonneg N) zero_le_one
    rwa [hcalc2.1.2 (inv_pos.mpr D.c_tau_pos)] at h_mono
  -- Step 2: `l = 1` (`l.val = 0`): `L_i r_1 ≡ 0` and `∂_{z_1} r_1(0) = 1` give local formula near `0`.
  have hstep2 :
      ∀ (i : Fin n), 1 ≤ i.val → i.val ≤ p →
        (D.L i).coeff ⟨0, S.n_pos⟩ =ᶠ[nhds (0 : Cn n)]
          -(1 / dz ⟨0, S.n_pos⟩ (cplx D.r1)) *
            ∑ l ∈ Finset.univ.erase ⟨0, S.n_pos⟩, (D.L i).coeff l * dz l (cplx D.r1) := by
    intro i hi1 hip
    have hiv : i.val < v := lt_of_le_of_lt hip D.hpv
    have hf0 : dz ⟨0, S.n_pos⟩ (cplx D.r1) 0 = 1 :=
      (jetsAtZero D.toApproxBoundarySystem).1.2.1
    have hf_cont : ContinuousAt (dz ⟨0, S.n_pos⟩ (cplx D.r1)) 0 :=
      ((ScaledJet.smoothNear hr1).dz ⟨0, S.n_pos⟩).contDiffAt.continuousAt
    have hf_ne : ∀ᶠ z in nhds (0 : Cn n), dz ⟨0, S.n_pos⟩ (cplx D.r1) z ≠ 0 :=
      hf_cont.eventually_ne (by rw [hf0]; exact one_ne_zero)
    filter_upwards [hf_ne, isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with z hfz hz
    have hlt : (⟨0, S.n_pos⟩ : Fin n) < i := hi1
    have happ := D.cl_ix_tang i ⟨0, S.n_pos⟩ hi1 hiv (Or.inl rfl) hlt z hz
    change (D.L i).apply (cplx D.r1) z = 0 at happ
    rw [VField.apply_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, S.n_pos⟩)]
      at happ
    change (D.L i).coeff ⟨0, S.n_pos⟩ z * dz ⟨0, S.n_pos⟩ (cplx D.r1) z +
        ∑ l ∈ Finset.univ.erase ⟨0, S.n_pos⟩, (D.L i).coeff l z * dz l (cplx D.r1) z = 0 at happ
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, Pi.one_apply, Finset.sum_apply]
    have heq : (D.L i).coeff ⟨0, S.n_pos⟩ z * dz ⟨0, S.n_pos⟩ (cplx D.r1) z =
        -(∑ l ∈ Finset.univ.erase ⟨0, S.n_pos⟩, (D.L i).coeff l z * dz l (cplx D.r1) z) :=
      eq_neg_of_add_eq_zero_left happ
    calc (D.L i).coeff ⟨0, S.n_pos⟩ z
        = ((D.L i).coeff ⟨0, S.n_pos⟩ z * dz ⟨0, S.n_pos⟩ (cplx D.r1) z) /
            dz ⟨0, S.n_pos⟩ (cplx D.r1) z := (mul_div_cancel_right₀ _ hfz).symm
      _ = -(∑ l ∈ Finset.univ.erase ⟨0, S.n_pos⟩,
              (D.L i).coeff l z * dz l (cplx D.r1) z) /
            dz ⟨0, S.n_pos⟩ (cplx D.r1) z := by rw [heq]
      _ = -(1 / dz ⟨0, S.n_pos⟩ (cplx D.r1) z) *
            ∑ l ∈ Finset.univ.erase ⟨0, S.n_pos⟩, (D.L i).coeff l z * dz l (cplx D.r1) z := by
          ring
  -- Step 3: `l = 1` jet bound via reciprocal `(∂_{z_1} r_1)^{-1}` and derivatives `∂_{z_l} r_1`.
  have hstep3 :
      ∀ (i : Fin n), 1 ≤ i.val → i.val ≤ p →
        (D.L i).coeff ⟨0, S.n_pos⟩ ∈
          ScaledJet D.d N (D.d ⟨0, S.n_pos⟩ / Real.rpow D.ε (1 / 2)) K_lf := by
    intro i hi1 hip
    have hiv : i.val < v := lt_of_le_of_lt hip D.hpv
    have hcalc_r1 := scaledJetCalculus D.isScaleVec_d N D.ε_pos one_pos hK1_nonneg zero_le_one
    have hf_dz : dz ⟨0, S.n_pos⟩ (cplx D.r1) ∈ ScaledJet D.d N 1 K₁ := by
      have h0 := (hcalc_r1.2.2.2.2.1 ⟨0, S.n_pos⟩ hr1).1
      rwa [D.d_zero, div_self D.ε_pos.ne'] at h0
    have hf0 : dz ⟨0, S.n_pos⟩ (cplx D.r1) 0 = 1 :=
      (jetsAtZero D.toApproxBoundarySystem).1.2.1
    have hf0_norm : (1 : ℝ) * 1 ≤ ‖dz ⟨0, S.n_pos⟩ (cplx D.r1) 0‖ := by
      rw [hf0]
      simp
    have hcalc_one := scaledJetCalculus D.isScaleVec_d N one_pos one_pos hK1_nonneg zero_le_one
    have hrec_raw := (hcalc_one.2.2.2.2.2.2 one_pos hf_dz hf0_norm).2
    have hrec : (1 / dz ⟨0, S.n_pos⟩ (cplx D.r1)) ∈ ScaledJet D.d N 1 (Krec N) := by
      simpa [Krec] using hrec_raw
    have hneg_rec : -(1 / dz ⟨0, S.n_pos⟩ (cplx D.r1)) ∈ ScaledJet D.d N 1 (Krec N) :=
      ScaledJet.neg hrec
    let s : Finset (Fin n) := Finset.univ.erase ⟨0, S.n_pos⟩
    let Cterm : ℝ := (2 : ℝ) ^ N * ((D.c_tau)⁻¹ * B.Cstar N) * K₁
    have hCterm_nn : 0 ≤ Cterm := by
      dsimp [Cterm]
      exact mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (inv_nonneg.mpr D.c_tau_pos.le) (B.Cstar_nonneg N))) hK1_nonneg
    have hterm : ∀ l ∈ s,
        ((D.L i).coeff l * dz l (cplx D.r1)) ∈
          ScaledJet D.d N (Real.rpow D.ε (1 / 2)) Cterm := by
      intro l hl
      have hl1 : 1 ≤ l.val := by
        have hne : l ≠ ⟨0, S.n_pos⟩ := Finset.ne_of_mem_erase hl
        have hne0 : l.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      have ha := hstep1 i l hi1 hip hl1
      have hdr := (hcalc_r1.2.2.2.2.1 l hr1).1
      have hcalc_mul := scaledJetCalculus D.isScaleVec_d N
        (div_pos (D.d_pos l) hsqrt_pos) (div_pos D.ε_pos (D.d_pos l))
        (mul_nonneg (inv_nonneg.mpr D.c_tau_pos.le) (B.Cstar_nonneg N)) hK1_nonneg
      have hmul := hcalc_mul.2.2.2.1 ha hdr
      have hscale : (D.d l / Real.rpow D.ε (1 / 2)) * (D.ε / D.d l) = Real.rpow D.ε (1 / 2) := by
        have hdl : D.d l ≠ 0 := (D.d_pos l).ne'
        have hs : Real.rpow D.ε (1 / 2) ≠ 0 := hsqrt_pos.ne'
        calc (D.d l / Real.rpow D.ε (1 / 2)) * (D.ε / D.d l)
            = D.ε / Real.rpow D.ε (1 / 2) := by field_simp [hdl, hs]
          _ = (Real.rpow D.ε (1 / 2) * Real.rpow D.ε (1 / 2)) / Real.rpow D.ε (1 / 2) := by
              rw [hsqrt_sq]
          _ = Real.rpow D.ε (1 / 2) := mul_div_cancel_right₀ _ hs
      rwa [hscale] at hmul
    have hsum : (∑ l ∈ s, (D.L i).coeff l * dz l (cplx D.r1)) ∈
        ScaledJet D.d N (Real.rpow D.ε (1 / 2)) ((s.card : ℝ) * Cterm) :=
      scaledJet_sum_const D.isScaleVec_d.nonneg s _ hterm
    have hKrec_nn : 0 ≤ Krec N := by
      have hpos : ∀ m, 0 ≤ Krec m := by
        intro m
        induction m with
        | zero => dsimp only [Krec]; norm_num
        | succ k ih =>
          change 0 ≤ max (Krec k) ((2 : ℝ) ^ (k + 1) * K₁ * Krec k / (1 : ℝ))
          exact le_trans ih (le_max_left _ _)
      exact hpos N
    have hsumC_nn : 0 ≤ (s.card : ℝ) * Cterm := mul_nonneg (Nat.cast_nonneg _) hCterm_nn
    have hcalc_prod := scaledJetCalculus D.isScaleVec_d N one_pos hsqrt_pos hKrec_nn hsumC_nn
    have hprod := hcalc_prod.2.2.2.1 hneg_rec hsum
    have hscale0 : 1 * Real.rpow D.ε (1 / 2) = D.d ⟨0, S.n_pos⟩ / Real.rpow D.ε (1 / 2) := by
      calc 1 * Real.rpow D.ε (1 / 2)
          = Real.rpow D.ε (1 / 2) := one_mul _
        _ = (Real.rpow D.ε (1 / 2) * Real.rpow D.ε (1 / 2)) / Real.rpow D.ε (1 / 2) :=
            (mul_div_cancel_right₀ _ hsqrt_pos.ne').symm
        _ = D.d ⟨0, S.n_pos⟩ / Real.rpow D.ε (1 / 2) := by rw [hsqrt_sq, D.d_zero]
    have hK_bound :
        (2 : ℝ) ^ N * Krec N * ((s.card : ℝ) * Cterm) ≤ K_lf := by
      have hcard_le : (s.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ s).trans (by simp)
      have h24 : (2 : ℝ) ^ N * (2 : ℝ) ^ N = (4 : ℝ) ^ N := by
        rw [← mul_pow]
        norm_num
      have hconst_nn : 0 ≤ (D.c_tau)⁻¹ * B.Cstar N :=
        mul_nonneg (inv_nonneg.mpr D.c_tau_pos.le) (B.Cstar_nonneg N)
      have htail_nn : 0 ≤ (4 : ℝ) ^ N * Krec N * K₁ := by positivity
      calc (2 : ℝ) ^ N * Krec N * ((s.card : ℝ) * Cterm)
          = (D.c_tau)⁻¹ * B.Cstar N *
              ((s.card : ℝ) * (((2 : ℝ) ^ N * (2 : ℝ) ^ N) * Krec N * K₁)) := by
            dsimp [Cterm]; ring
        _ = (D.c_tau)⁻¹ * B.Cstar N * ((s.card : ℝ) * (4 : ℝ) ^ N * Krec N * K₁) := by
            rw [h24]; ring
        _ ≤ (D.c_tau)⁻¹ * B.Cstar N * ((n : ℝ) * (4 : ℝ) ^ N * Krec N * K₁) := by
            refine mul_le_mul_of_nonneg_left ?_ hconst_nn
            have h1 : (s.card : ℝ) * ((4 : ℝ) ^ N * Krec N * K₁) ≤
                (n : ℝ) * ((4 : ℝ) ^ N * Krec N * K₁) :=
              mul_le_mul_of_nonneg_right hcard_le htail_nn
            linarith
        _ ≤ K_lf := by
            dsimp only [K_lf]
            exact mul_le_mul_of_nonneg_left (le_max_right _ _) hconst_nn
    have hmono := ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
      (mul_nonneg (by positivity) hsumC_nn)
      (div_nonneg (D.d_nonneg ⟨0, S.n_pos⟩) hsqrt_pos.le)
      hscale0.le hK_bound hprod
    have hsm : SmoothNear ((D.L i).coeff ⟨0, S.n_pos⟩) 0 :=
      SmoothNear.of_contDiffOn
        ((VField.contDiffOn_iff_coeff (D.L i) (unitPolydisc n)).mp
          (D.smooth_Lk i hi1 hiv) ⟨0, S.n_pos⟩)
        isOpen_unitPolydisc zero_mem_unitPolydisc
    exact ScaledJet.congr_of_eventuallyEq hmono hsm (hstep2 i hi1 hip).symm
  intro i l hi1 hip
  by_cases hl : l.val = 0
  · have hl_eq : l = ⟨0, S.n_pos⟩ := Fin.ext hl
    rw [hl_eq]
    exact hstep3 i hi1 hip
  · have hl1 : 1 ≤ l.val := Nat.one_le_iff_ne_zero.mpr hl
    have hK_le : (D.c_tau)⁻¹ * B.Cstar N ≤ K_lf := by
      dsimp only [K_lf]
      exact le_mul_of_one_le_right
        (mul_nonneg (inv_nonneg.mpr D.c_tau_pos.le) (B.Cstar_nonneg N))
        (le_max_left 1 _)
    exact ScaledJet.mono D.isScaleVec_d.nonneg le_rfl
      (mul_nonneg (inv_nonneg.mpr D.c_tau_pos.le) (B.Cstar_nonneg N))
      (div_nonneg (D.d_nonneg l) hsqrt_pos.le)
      le_rfl hK_le (hstep1 i l hi1 hip hl1)

end Catlin.C87
