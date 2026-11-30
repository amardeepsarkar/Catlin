import Catlin.C87.W7ba.InterfaceW7a
import Catlin.C87.W7bb.CTnorm
import Catlin.Cited.LaplaceHadamard

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

private theorem rpow_nat_mul_rpow {x y : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (Real.rpow x y) ^ k = Real.rpow x (y * (k : ℝ)) := by
  change (x ^ y) ^ k = x ^ (y * (k : ℝ))
  rw [← Real.rpow_natCast (x ^ y) k, ← Real.rpow_mul hx]

private theorem dz_comp_tailScaled {n q : ℕ} (hq : q ≤ n) {ψ : Cn n → Cn n}
    {M_tail : ℝ} {u : Cn q}
    (hψ_diff : DifferentiableAt ℂ ψ
      (((M_tail : ℂ)⁻¹) • Catlin.Cited.coordEmbedCLM (tailEmbed hq) u))
    (i : Fin n) (ν : Fin q) :
    dz ν (fun y => ψ (((M_tail : ℂ)⁻¹) • Catlin.Cited.coordEmbedCLM (tailEmbed hq) y) i) u =
      (M_tail : ℂ)⁻¹ *
        dz (Standard.Algebra.tailCol hq ν) (fun w => ψ w i)
          (((M_tail : ℂ)⁻¹) • Catlin.Cited.coordEmbedCLM (tailEmbed hq) u) := by
  let L : Cn q →L[ℂ] Cn n := ((M_tail : ℂ)⁻¹) • Catlin.Cited.coordEmbedCLM (tailEmbed hq)
  let fi : Cn n → ℂ := fun w => ψ w i
  have hfi : DifferentiableAt ℝ fi (L u) :=
    (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiableAt.comp (L u)
      hψ_diff).restrictScalars ℝ)
  change dz ν (fi ∘ L) u = _
  rw [dz_comp_holomorphic hfi L.differentiableAt ν]
  have hL_dz : ∀ k : Fin n,
      dz ν (fun y => L y k) u = (M_tail : ℂ)⁻¹ * (Cn.e (tailEmbed hq ν) : Cn n) k := by
    intro k
    change dzDir (Cn.e ν) (fun y => L y k) u = _
    rw [← fderiv_complex_coord L.differentiableAt (Cn.e ν) k]
    have hL_fderiv : fderiv ℂ L u = L := L.hasFDerivAt.fderiv
    rw [hL_fderiv]
    simp only [L, FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
      Catlin.Cited.coordEmbedCLM_e]
  have htail_eq : tailEmbed hq ν = Standard.Algebra.tailCol hq ν := rfl
  rw [Finset.sum_eq_single (Standard.Algebra.tailCol hq ν)]
  · rw [hL_dz, htail_eq, Cn.e_apply]
    simp only [ite_true, mul_one]
    rw [mul_comm]
    rfl
  · intro k _ hk
    rw [hL_dz, htail_eq, Cn.e_apply]
    simp [hk]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private theorem bddAbove_abs_r_comp_closedPolydisc {n : ℕ} {S : StandingData n}
    {ψ : Cn n → Cn n} (hψ_cont : ContinuousOn ψ (closedPolydiscR n 1))
    (hψ_maps : Set.MapsTo ψ (closedPolydiscR n 1) S.U₀) :
    BddAbove ((fun z => |S.r (ψ z)|) '' closedPolydiscR n 1) := by
  have hr_cont : ContinuousOn S.r S.U₀ := S.isDefiningOn.smooth.continuousOn
  have hcomp : ContinuousOn (fun z => |S.r (ψ z)|) (closedPolydiscR n 1) :=
    (hr_cont.comp hψ_cont hψ_maps).abs
  exact (isCompact_closedPolydiscR (n := n) 1).bddAbove_image hcomp

private theorem dz_cplx_r1_zero {n : ℕ} {S : StandingData n} {ψ : Cn n → Cn n} {Pi : ℝ}
    {r₁ : Cn n → ℝ} (hψ0 : DifferentiableAt ℂ ψ 0) (hψ0_U : ψ 0 ∈ S.U₀)
    (hr₁_eq : ∀ z ∈ unitPolydisc n, r₁ z = Pi⁻¹ * S.r (ψ z)) :
    dz ⟨0, S.n_pos⟩ (cplx r₁) 0 =
      (Pi⁻¹ : ℂ) * ∑ i : Fin n, dz i (cplx S.r) (ψ 0) * dz ⟨0, S.n_pos⟩ (fun w => ψ w i) 0 := by
  have hev : cplx r₁ =ᶠ[nhds (0 : Cn n)]
      (fun z => (Pi⁻¹ : ℂ) * (cplx S.r ∘ ψ) z) := by
    filter_upwards [isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc] with z hz
    simp [cplx, hr₁_eq z hz]
  rw [dz_congr_of_eventuallyEq hev]
  have hr_diff : DifferentiableAt ℝ (cplx S.r) (ψ 0) :=
    ((S.isDefiningOn.smooth.cplx).contDiffAt (S.isOpen_U₀.mem_nhds hψ0_U)).differentiableAt
      (by simp)
  have hcomp_diff : DifferentiableAt ℝ (cplx S.r ∘ ψ) 0 :=
    hr_diff.comp 0 (hψ0.restrictScalars ℝ)
  have h1 : dz ⟨0, S.n_pos⟩ (fun z => (Pi⁻¹ : ℂ) * (cplx S.r ∘ ψ) z) 0 =
      (Pi⁻¹ : ℂ) * dz ⟨0, S.n_pos⟩ (cplx S.r ∘ ψ) 0 :=
    dzDir_const_mul (Pi⁻¹ : ℂ) hcomp_diff (Cn.e ⟨0, S.n_pos⟩)
  rw [h1]
  congr 1
  exact dz_comp_holomorphic hr_diff hψ0 ⟨0, S.n_pos⟩

/-- [c87:aux:W7b-tail-disc] Tail-disc contact lower bound `sup_{M^q_η} |r_1| ≥ η^{T₀ + μ}` on `0 < η ≤ δ(Λ_μ⁺)^{1/(T₀ + μ)}` (repaired Clause `(iv)` of Definition 4.1) via Theorem 3.4 and Laplace–Hadamard minor extraction. -/
theorem tailDisc (n T : ℕ) {C_star c_star c_Pi c34 R_C1 : ℝ}
    (hC_star : 1 ≤ C_star) (hc_star : c_star ∈ Set.Ioc (0 : ℝ) 1)
    (hc_Pi : c_Pi ∈ Set.Ioc (0 : ℝ) 1) (hc34 : 0 < c34) (hR_C1 : 0 ≤ R_C1) :
    ∃ δ_tail : ℝ, 0 < δ_tail ∧
      ∀ (S : StandingData n),
        S.T = T →
        S.δ₀ ≤ δ_tail →
        ∀ {V : Set (Cn n)},
          (let C_cl : ℝ := Real.sqrt ((n * S.q : ℕ) : ℝ) * C_star
           let c_0_star : ℝ :=
             c_star /
               ((Nat.choose n S.q : ℝ) *
                 Real.rpow ((n - S.q : ℕ) : ℝ) (((n - S.q : ℕ) : ℝ) / 2) *
                 C_star ^ (n - S.q))
           ∀ {ζ : Cn n}, ζ ∈ V ∩ frontier S.Ω →
           ∀ {σ : ℝ}, σ ∈ Set.Ioc (0 : ℝ) 1 →
           ∀ {g : Cn S.q → Cn n},
             IsNormalizedManifold σ g C_cl c_0_star →
             Set.MapsTo g (Metric.ball (0 : Cn S.q) σ) S.U₀ →
             g 0 = ζ →
             BddAbove ((fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ) →
             c34 * σ ^ S.T₀ ≤ sSup ((fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ)) →
          (∀ z ∈ S.U₀, ∀ (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ 1 →
            ‖wirt α β (cplx S.r) z‖ ≤ R_C1) →
          ∀ {μ : ℕ} (hμ1 : 1 ≤ μ) (hμd : μ ≤ n - S.q + 1),
          ∀ {Λ : _root_.List ℝ}, Λ.length = μ → Λ ∈ GammaPrime n S.q S.T →
          ∀ {ψ : Cn n → Cn n} {M : Fin n → ℝ} {Pi : ℝ} {r₁ : Cn n → ℝ},
            DifferentiableOn ℂ ψ (unitPolydisc n) →
            ContinuousOn ψ (closedPolydiscR n 1) →
            ψ 0 ∈ V ∩ frontier S.Ω →
            Set.MapsTo ψ (closedPolydiscR n 1) S.U₀ →
            Real.rpow (S.delta (seqPlus S.T Λ)) ((1 : ℝ) / 4) ≤ M ⟨0, S.n_pos⟩ →
            (∀ j : Fin n, M j ≤ 1) →
            (∀ j : Fin n, μ - 1 ≤ j.val →
              M j = M ⟨μ - 1, by have := S.one_le_q; have := S.n_pos; omega⟩) →
            (∀ i j : Fin n, i ≤ j → M i ≤ C_star * M j) →
            (∀ (i j : Fin n), ∀ z ∈ unitPolydisc n,
              ‖dz j (fun w => ψ w i) z‖ ≤ C_star * M j) →
            (∀ z ∈ unitPolydisc n,
              c_star * (∏ j : Fin n, M j) ≤ ‖(Catlin.holJacMatrix ψ z).det‖) →
            0 < Pi →
            c_Pi * Real.rpow (S.delta (seqPlus S.T Λ))
              (((μ - 1 : ℕ) : ℝ) * ((S.T : ℝ) ^ (n + 1))⁻¹) ≤ Pi →
            (∀ z ∈ unitPolydisc n, r₁ z = Pi⁻¹ * S.r (ψ z)) →
            dz ⟨0, S.n_pos⟩ (cplx r₁) 0 = 1 →
            ∀ η ∈ Set.Ioc (0 : ℝ) (Real.rpow (S.delta (seqPlus S.T Λ)) (((S.T₀ + μ : ℕ) : ℝ)⁻¹)),
              η ^ (S.T₀ + μ) ≤
                sSup ((fun z => |r₁ z|) '' Catlin.C87.tailDisc n S.q η) := by
  let C₁ : ℝ := ((max n 1 : ℕ) : ℝ) * (R_C1 + 1) * C_star
  let C₂ : ℝ := C₁ * C_star
  let A : ℝ := c34 * (C₂⁻¹) ^ T * c_Pi ^ T
  let B_const : ℝ := min A 1
  let δ_tail : ℝ := B_const ^ (max T 1)
  have hC₁_ge : 1 ≤ C₁ := by
    have hn1 : (1 : ℝ) ≤ ((max n 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right n 1
    have hR1 : (1 : ℝ) ≤ R_C1 + 1 := by linarith
    have h1 : (1 : ℝ) ≤ ((max n 1 : ℕ) : ℝ) * (R_C1 + 1) := by nlinarith
    dsimp [C₁]
    nlinarith
  have hC₂_ge : 1 ≤ C₂ := by
    dsimp [C₂]
    nlinarith
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂_ge
  have hA_pos : 0 < A :=
    mul_pos (mul_pos hc34 (pow_pos (inv_pos.mpr hC₂_pos) T)) (pow_pos hc_Pi.1 T)
  have hB_pos : 0 < B_const := lt_min hA_pos zero_lt_one
  have hδ_tail_pos : 0 < δ_tail := pow_pos hB_pos (max T 1)
  refine ⟨δ_tail, hδ_tail_pos, ?_⟩
  intro S hST hSδ₀ V hV hR_C1_bd μ hμ1 hμd Λ _hΛ_len _hΛ_mem ψ M Pi r₁
    hψ_holo hψ_cont hψ0_mem hψ_maps hM0_lb hM_ub hM_tail hM_mono hdz_bd hdet_bd
    hPi_pos hPi_lb hr₁_eq hr₁_dz η hη
  let C_cl : ℝ := Real.sqrt ((n * S.q : ℕ) : ℝ) * C_star
  let c_0_star : ℝ :=
    c_star /
      ((Nat.choose n S.q : ℝ) *
        Real.rpow ((n - S.q : ℕ) : ℝ) (((n - S.q : ℕ) : ℝ) / 2) *
        C_star ^ (n - S.q))
  let j_tail : Fin n := ⟨μ - 1, by have := S.one_le_q; have := S.n_pos; omega⟩
  let M_tail : ℝ := M j_tail
  let δ_plus : ℝ := S.delta (seqPlus S.T Λ)
  have hδ_plus_pos : 0 < δ_plus := S.delta_pos _
  have hδ_plus_le_δ₀ : δ_plus ≤ S.δ₀ := S.delta_le_δ₀ _
  have hδ_plus_lt_one : δ_plus < 1 := S.delta_lt_one _
  have hη_le_one : η ≤ 1 :=
    hη.2.trans (Real.rpow_le_one hδ_plus_pos.le hδ_plus_lt_one.le (by positivity))
  -- Step 1: tail columns have scale M_tail ∈ (0, 1], and all M j > 0
  have step1 : (∀ j : Fin n, n - S.q ≤ j.val → M j = M_tail) ∧
      (∀ j : Fin n, 0 < M j) ∧ M_tail ≤ 1 := by
    have hM0_pos : 0 < M ⟨0, S.n_pos⟩ :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hδ_plus_pos _) hM0_lb
    have hC_pos : 0 < C_star := lt_of_lt_of_le zero_lt_one hC_star
    refine ⟨fun j hj => hM_tail j (by omega), fun j => ?_, hM_ub j_tail⟩
    have h0j : M ⟨0, S.n_pos⟩ ≤ C_star * M j :=
      hM_mono ⟨0, S.n_pos⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
    nlinarith
  have hM_tail_pos : 0 < M_tail := step1.2.1 j_tail
  -- Step 2: define G(u) = ψ(0,...,0, u / M_tail) on |u| < ρ := M_tail * η and verify normalization
  let ι : Cn S.q →L[ℂ] Cn n := Catlin.Cited.coordEmbedCLM (tailEmbed S.q_le_n)
  let L : Cn S.q →L[ℂ] Cn n := ((M_tail : ℂ)⁻¹) • ι
  let G : Cn S.q → Cn n := fun u => ψ (L u)
  let ρ : ℝ := M_tail * η
  have hρ_mem : ρ ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨mul_pos hM_tail_pos hη.1, ?_⟩
    calc M_tail * η ≤ 1 * 1 := mul_le_mul step1.2.2 hη_le_one hη.1.le zero_le_one
      _ = 1 := one_mul 1
  have hL_maps : ∀ u ∈ Metric.ball (0 : Cn S.q) ρ, L u ∈ Catlin.C87.tailDisc n S.q η := by
    intro u hu
    have hu_lt : ‖u‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hL_eq : L u = ι (((M_tail : ℂ)⁻¹) • u) := by
      simp [L, ι]
    rw [hL_eq, coordEmbedCLM_tailEmbed_mem_tailDisc_iff S.q_le_n hη.1]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_tail_pos.le]
    calc M_tail⁻¹ * ‖u‖
        < M_tail⁻¹ * (M_tail * η) := mul_lt_mul_of_pos_left hu_lt (inv_pos.mpr hM_tail_pos)
      _ = η := by field_simp
  have hL_unit : ∀ u ∈ Metric.ball (0 : Cn S.q) ρ, L u ∈ unitPolydisc n := fun u hu =>
    tailDisc_subset_unitPolydisc hη.1 hη_le_one (hL_maps u hu)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : Cn S.q) ρ) :=
    hψ_holo.comp L.differentiable.differentiableOn fun u hu => hL_unit u hu
  have step2 : G 0 = ψ 0 ∧
      Set.MapsTo G (Metric.ball (0 : Cn S.q) ρ) S.U₀ ∧
      DifferentiableOn ℂ G (Metric.ball (0 : Cn S.q) ρ) ∧
      ∀ u ∈ Metric.ball (0 : Cn S.q) ρ, ‖fderiv ℂ G u‖ ≤ C_cl := by
    refine ⟨by simp [G],
      fun u hu => hψ_maps (polydiscR_subset_closedPolydiscR 1 (hL_unit u hu)),
      hG_diff, fun u hu => ?_⟩
    have hψw : DifferentiableAt ℂ ψ (L u) :=
      hψ_holo.differentiableAt (isOpen_unitPolydisc.mem_nhds (hL_unit u hu))
    have hGu : DifferentiableAt ℂ G u :=
      hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu)
    have hdz_G : ∀ (i : Fin n) (ν : Fin S.q), ‖dz ν (fun y => G y i) u‖ ≤ C_star := by
      intro i ν
      have hcomp := dz_comp_tailScaled S.q_le_n hψw i ν
      change ‖dz ν (fun y => ψ (((M_tail : ℂ)⁻¹) • ι y) i) u‖ ≤ C_star
      rw [hcomp, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_tail_pos.le]
      have hcol_tail : M (Standard.Algebra.tailCol S.q_le_n ν) = M_tail :=
        step1.1 (Standard.Algebra.tailCol S.q_le_n ν) (by simp)
      have hdz_le : ‖dz (Standard.Algebra.tailCol S.q_le_n ν) (fun w => ψ w i) (L u)‖ ≤
          C_star * M_tail := by
        simpa [hcol_tail] using hdz_bd i (Standard.Algebra.tailCol S.q_le_n ν) (L u) (hL_unit u hu)
      calc M_tail⁻¹ * ‖dz (Standard.Algebra.tailCol S.q_le_n ν) (fun w => ψ w i) (L u)‖
          ≤ M_tail⁻¹ * (C_star * M_tail) :=
            mul_le_mul_of_nonneg_left hdz_le (inv_nonneg.mpr hM_tail_pos.le)
        _ = C_star := by field_simp
    have hnorm := norm_fderiv_complex_le_of_dz_le hGu (le_trans zero_le_one hC_star) hdz_G
    simpa [C_cl, Nat.cast_mul] using hnorm
  -- Step 3: Laplace-Hadamard minor extraction at 0
  have step3 : ∃ idx : Fin S.q → Fin n, StrictMono idx ∧ c_0_star ≤ ‖holJacMinor G 0 idx‖ := by
    have hC_pos : 0 < C_star := lt_of_lt_of_le zero_lt_one hC_star
    obtain ⟨idx, hidx_mono, hidx_le⟩ :=
      Catlin.Cited.laplaceHadamard_exists_scaled_tail_minor S.q_le_n
        (B := Catlin.holJacMatrix ψ 0) (M := M) (M_tail := M_tail)
        (C_star := C_star) (c_star := c_star) hC_pos step1.2.1 step1.1
        (fun i j => by simpa [Catlin.holJacMatrix_apply] using hdz_bd i j 0 zero_mem_unitPolydisc)
        (hdet_bd 0 zero_mem_unitPolydisc)
    have hψ0_diff : DifferentiableAt ℂ ψ 0 :=
      hψ_holo.differentiableAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)
    have hminor_eq : holJacSubmatrix G 0 idx =
        (((M_tail : ℂ)⁻¹ •
          (Catlin.holJacMatrix ψ 0).submatrix id (Standard.Algebra.tailCol S.q_le_n)).submatrix
          idx id) := by
      ext a b
      simp only [holJacSubmatrix_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
        id_eq, Catlin.holJacMatrix_apply]
      have h0 : DifferentiableAt ℂ ψ
          (((M_tail : ℂ)⁻¹) • Catlin.Cited.coordEmbedCLM (tailEmbed S.q_le_n) 0) := by
        simpa using hψ0_diff
      have hcomp := dz_comp_tailScaled S.q_le_n h0 (idx a) b
      simpa [G, L, ι] using hcomp
    refine ⟨idx, hidx_mono, ?_⟩
    simpa [c_0_star, holJacMinor, hminor_eq] using hidx_le
  -- Step 4: Theorem 3.4 lower bound on tailDisc
  have hBdd_closed : BddAbove ((fun z => |S.r (ψ z)|) '' closedPolydiscR n 1) :=
    bddAbove_abs_r_comp_closedPolydisc hψ_cont hψ_maps
  have hBdd_tail : BddAbove ((fun z => |r₁ z|) '' Catlin.C87.tailDisc n S.q η) := by
    obtain ⟨B_r, hB_r⟩ := hBdd_closed
    refine ⟨Pi⁻¹ * B_r, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzu : z ∈ unitPolydisc n := tailDisc_subset_unitPolydisc hη.1 hη_le_one hz
    have hzc : z ∈ closedPolydiscR n 1 := polydiscR_subset_closedPolydiscR 1 hzu
    dsimp only
    rw [hr₁_eq z hzu, abs_mul, abs_of_pos (inv_pos.mpr hPi_pos)]
    exact mul_le_mul_of_nonneg_left (hB_r ⟨z, hzc, rfl⟩) (inv_pos.mpr hPi_pos).le
  have step4 :
      c34 * Pi⁻¹ * M_tail ^ S.T₀ * η ^ S.T₀ ≤
        sSup ((fun z => |r₁ z|) '' Catlin.C87.tailDisc n S.q η) := by
    have hC_cl_pos : 0 < C_cl :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos S.n_pos S.one_le_q)))
        (lt_of_lt_of_le zero_lt_one hC_star)
    have hc0_pos : 0 < c_0_star := by
      have hch : 0 < (Nat.choose n S.q : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos S.q_le_n)
      have hrp : 0 < Real.rpow ((n - S.q : ℕ) : ℝ) (((n - S.q : ℕ) : ℝ) / 2) := by
        by_cases hnq : n - S.q = 0
        · simp [hnq]
        · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnq)) _
      have hCp : 0 < C_star ^ (n - S.q) := pow_pos (lt_of_lt_of_le zero_lt_one hC_star) _
      exact div_pos hc_star.1 (mul_pos (mul_pos hch hrp) hCp)
    have hnormG : IsNormalizedManifold ρ G C_cl c_0_star :=
      { hq_pos := S.one_le_q
        hq_le := S.q_le_n
        σ_pos := hρ_mem.1
        C₀_pos := hC_cl_pos
        c₀_pos := hc0_pos
        holo := step2.2.2.1
        fderiv_le := step2.2.2.2
        exists_minor := step3 }
    have hBdd_G : BddAbove ((fun u => |S.r (G u)|) '' Metric.ball (0 : Cn S.q) ρ) :=
      hBdd_closed.mono (by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨L u, polydiscR_subset_closedPolydiscR 1 (hL_unit u hu), rfl⟩)
    have h34 := hV hψ0_mem hρ_mem hnormG step2.2.1 step2.1 hBdd_G
    have hG_sup_le : sSup ((fun u => |S.r (G u)|) '' Metric.ball (0 : Cn S.q) ρ) ≤
        Pi * sSup ((fun z => |r₁ z|) '' Catlin.C87.tailDisc n S.q η) := by
      refine csSup_le ((Metric.nonempty_ball.mpr hρ_mem.1).image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hLu_tail : L u ∈ Catlin.C87.tailDisc n S.q η := hL_maps u hu
      have hLu_unit : L u ∈ unitPolydisc n := hL_unit u hu
      have hr₁_Lu : |S.r (G u)| = Pi * |r₁ (L u)| := by
        rw [hr₁_eq (L u) hLu_unit, abs_mul, abs_of_pos (inv_pos.mpr hPi_pos), ← mul_assoc,
          mul_inv_cancel₀ hPi_pos.ne', one_mul]
      dsimp only
      rw [hr₁_Lu]
      exact mul_le_mul_of_nonneg_left (le_csSup hBdd_tail ⟨L u, hLu_tail, rfl⟩) hPi_pos.le
    have h34_scaled : Pi⁻¹ * (c34 * ρ ^ S.T₀) ≤
        sSup ((fun z => |r₁ z|) '' Catlin.C87.tailDisc n S.q η) := by
      have h1 := mul_le_mul_of_nonneg_left (h34.trans hG_sup_le) (inv_pos.mpr hPi_pos).le
      simpa [← mul_assoc, inv_mul_cancel₀ hPi_pos.ne'] using h1
    calc c34 * Pi⁻¹ * M_tail ^ S.T₀ * η ^ S.T₀
        = Pi⁻¹ * (c34 * (M_tail * η) ^ S.T₀) := by rw [mul_pow]; ring
      _ ≤ sSup ((fun z => |r₁ z|) '' Catlin.C87.tailDisc n S.q η) := h34_scaled
  -- Step 5: Upper bound on Pi and lower bound on Pi⁻¹ * M_tail ^ S.T₀
  have step5 :
      (C₂⁻¹) ^ S.T₀ * Pi ^ (S.T₀ - 1) ≤ Pi⁻¹ * M_tail ^ S.T₀ := by
    have hψ0_diff : DifferentiableAt ℂ ψ 0 :=
      hψ_holo.differentiableAt (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)
    have hψ0_U : ψ 0 ∈ S.U₀ :=
      hψ_maps (polydiscR_subset_closedPolydiscR 1 zero_mem_unitPolydisc)
    have hdz_sum := dz_cplx_r1_zero hψ0_diff hψ0_U hr₁_eq
    rw [hr₁_dz] at hdz_sum
    have hPi_eq_norm : Pi = ‖∑ i : Fin n, dz i (cplx S.r) (ψ 0) * dz ⟨0, S.n_pos⟩ (fun w => ψ w i) 0‖ := by
      have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
      have hnorm_sum := congrArg norm hdz_sum
      rw [hnorm1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hPi_pos.le] at hnorm_sum
      have hmul := congrArg (fun t => Pi * t) hnorm_sum
      simpa [← mul_assoc, mul_inv_cancel₀ hPi_pos.ne'] using hmul
    have hr_dz_le : ∀ i : Fin n, ‖dz i (cplx S.r) (ψ 0)‖ ≤ R_C1 := by
      intro i
      have hwirt_eq : dz i (cplx S.r) (ψ 0) = wirt (_root_.Pi.single i 1) 0 (cplx S.r) (ψ 0) := by
        have hcr : ContDiffOn ℝ (midxAbs (0 : Fin n → ℕ) + midxAbs (0 : Fin n → ℕ) + 1 : ℕ)
            (cplx S.r) S.U₀ :=
          (S.isDefiningOn.smooth.cplx).of_le (by simp)
        have hdw := Catlin.Standard.Calculus.dz_wirt i hcr S.isOpen_U₀ hψ0_U
        simpa using hdw
      rw [hwirt_eq]
      refine hR_C1_bd (ψ 0) hψ0_U (_root_.Pi.single i 1) 0 ?_
      have hsum1 : midxAbs (_root_.Pi.single i 1) = 1 := by
        unfold midxAbs
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [_root_.Pi.single_eq_of_ne hki]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
      simp [hsum1]
    have hPi_le_M0 : Pi ≤ (n : ℝ) * R_C1 * C_star * M ⟨0, S.n_pos⟩ := by
      rw [hPi_eq_norm]
      calc ‖∑ i : Fin n, dz i (cplx S.r) (ψ 0) * dz ⟨0, S.n_pos⟩ (fun w => ψ w i) 0‖
          ≤ ∑ i : Fin n, ‖dz i (cplx S.r) (ψ 0) * dz ⟨0, S.n_pos⟩ (fun w => ψ w i) 0‖ :=
            norm_sum_le _ _
        _ = ∑ i : Fin n, ‖dz i (cplx S.r) (ψ 0)‖ * ‖dz ⟨0, S.n_pos⟩ (fun w => ψ w i) 0‖ := by
            refine Finset.sum_congr rfl fun i _ => norm_mul _ _
        _ ≤ ∑ _i : Fin n, R_C1 * (C_star * M ⟨0, S.n_pos⟩) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul (hr_dz_le i) (hdz_bd i ⟨0, S.n_pos⟩ 0 zero_mem_unitPolydisc)
              (norm_nonneg _) hR_C1
        _ = (n : ℝ) * R_C1 * C_star * M ⟨0, S.n_pos⟩ := by simp; ring
    have hPi_le_C1 : Pi ≤ C₁ * M ⟨0, S.n_pos⟩ := by
      have hn_le : (n : ℝ) ≤ ((max n 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left n 1
      have hR_le : R_C1 ≤ R_C1 + 1 := by linarith
      have hM0_nn : 0 ≤ M ⟨0, S.n_pos⟩ := (step1.2.1 ⟨0, S.n_pos⟩).le
      have hC_nn : 0 ≤ C_star := by linarith
      have hmul1 : (n : ℝ) * R_C1 ≤ ((max n 1 : ℕ) : ℝ) * (R_C1 + 1) :=
        mul_le_mul hn_le hR_le hR_C1 (by positivity)
      have hmul2 : (n : ℝ) * R_C1 * C_star * M ⟨0, S.n_pos⟩ ≤ C₁ * M ⟨0, S.n_pos⟩ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul1 hC_nn) hM0_nn
      exact hPi_le_M0.trans hmul2
    have hM0_le_tail : M ⟨0, S.n_pos⟩ ≤ C_star * M_tail :=
      hM_mono ⟨0, S.n_pos⟩ j_tail (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hPi_le_C2 : Pi ≤ C₂ * M_tail := by
      have hC1_nn : 0 ≤ C₁ := by linarith
      calc Pi ≤ C₁ * M ⟨0, S.n_pos⟩ := hPi_le_C1
        _ ≤ C₁ * (C_star * M_tail) := mul_le_mul_of_nonneg_left hM0_le_tail hC1_nn
        _ = C₂ * M_tail := by dsimp [C₂]; ring
    have hinv_le : C₂⁻¹ * Pi ≤ M_tail := by
      calc C₂⁻¹ * Pi ≤ C₂⁻¹ * (C₂ * M_tail) := mul_le_mul_of_nonneg_left hPi_le_C2 (inv_pos.mpr hC₂_pos).le
        _ = M_tail := by field_simp
    have hpow_le : (C₂⁻¹ * Pi) ^ S.T₀ ≤ M_tail ^ S.T₀ :=
      pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hC₂_pos).le hPi_pos.le) hinv_le S.T₀
    have hmul_inv := mul_le_mul_of_nonneg_left hpow_le (inv_pos.mpr hPi_pos).le
    have hT0_pos : 1 ≤ S.T₀ := S.one_le_T₀
    have hPi_pow_split : Pi⁻¹ * (C₂⁻¹ * Pi) ^ S.T₀ = (C₂⁻¹) ^ S.T₀ * Pi ^ (S.T₀ - 1) := by
      have hpow_T0 : Pi ^ S.T₀ = Pi ^ (S.T₀ - 1) * Pi := by
        conv_lhs => rw [← Nat.sub_add_cancel hT0_pos, pow_succ]
      rw [mul_pow, hpow_T0]
      field_simp [hPi_pos.ne']
    linarith [hPi_pow_split]
  -- Step 6: Lower bound using c_Pi and δ(Λ_μ⁺)
  have step6 :
      c34 * (C₂⁻¹) ^ T * c_Pi ^ T *
          Real.rpow δ_plus (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹) ≤
        c34 * Pi⁻¹ * M_tail ^ S.T₀ := by
    have hPi_lb' : c_Pi * Real.rpow δ_plus (((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹) ≤ Pi := by
      simpa [hST, δ_plus] using hPi_lb
    have hPi_pow :
        c_Pi ^ (S.T₀ - 1) *
            Real.rpow δ_plus (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹) ≤
          Pi ^ (S.T₀ - 1) := by
      have h1 := pow_le_pow_left₀
        (mul_nonneg hc_Pi.1.le (Real.rpow_nonneg hδ_plus_pos.le _)) hPi_lb' (S.T₀ - 1)
      have hrp_pow :
          (Real.rpow δ_plus (((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹)) ^ (S.T₀ - 1) =
            Real.rpow δ_plus (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹) := by
        rw [rpow_nat_mul_rpow hδ_plus_pos.le]
        congr 1
        ring
      calc c_Pi ^ (S.T₀ - 1) *
              Real.rpow δ_plus (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹)
          = c_Pi ^ (S.T₀ - 1) *
              (Real.rpow δ_plus (((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹)) ^ (S.T₀ - 1) := by
            rw [hrp_pow]
        _ = (c_Pi * Real.rpow δ_plus (((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹)) ^ (S.T₀ - 1) :=
            (mul_pow _ _ _).symm
        _ ≤ Pi ^ (S.T₀ - 1) := h1
    have hT0_le_T : S.T₀ ≤ T := by
      have := S.params.T_eq
      omega
    have hC2inv_le_1 : C₂⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC₂_ge
    have hC2inv_pow : (C₂⁻¹) ^ T ≤ (C₂⁻¹) ^ S.T₀ :=
      pow_le_pow_of_le_one (inv_pos.mpr hC₂_pos).le hC2inv_le_1 hT0_le_T
    have hcPi_pow : c_Pi ^ T ≤ c_Pi ^ (S.T₀ - 1) :=
      pow_le_pow_of_le_one hc_Pi.1.le hc_Pi.2 (by omega)
    have hrp_nn : 0 ≤ Real.rpow δ_plus
        (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹) :=
      Real.rpow_nonneg hδ_plus_pos.le _
    calc c34 * (C₂⁻¹) ^ T * c_Pi ^ T *
            Real.rpow δ_plus (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹)
        = c34 * ((C₂⁻¹) ^ T * (c_Pi ^ T *
            Real.rpow δ_plus (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹))) := by
          ring
      _ ≤ c34 * ((C₂⁻¹) ^ S.T₀ * (c_Pi ^ (S.T₀ - 1) *
            Real.rpow δ_plus (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹))) := by
          refine mul_le_mul_of_nonneg_left ?_ hc34.le
          exact mul_le_mul hC2inv_pow (mul_le_mul_of_nonneg_right hcPi_pow hrp_nn)
            (mul_nonneg (pow_nonneg hc_Pi.1.le _) hrp_nn) (pow_nonneg (inv_pos.mpr hC₂_pos).le _)
      _ ≤ c34 * ((C₂⁻¹) ^ S.T₀ * Pi ^ (S.T₀ - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hc34.le
          exact mul_le_mul_of_nonneg_left hPi_pow (pow_nonneg (inv_pos.mpr hC₂_pos).le _)
      _ ≤ c34 * (Pi⁻¹ * M_tail ^ S.T₀) := mul_le_mul_of_nonneg_left step5 hc34.le
      _ = c34 * Pi⁻¹ * M_tail ^ S.T₀ := by ring
  -- Step 7: Exponent inequality and η^μ bound
  have step7 :
      η ^ μ ≤
        Real.rpow δ_plus ((T : ℝ)⁻¹) *
          Real.rpow δ_plus (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹) := by
    have hη_pow : η ^ μ ≤ Real.rpow δ_plus ((μ : ℝ) / ((S.T₀ + μ : ℕ) : ℝ)) := by
      have h1 := pow_le_pow_left₀ hη.1.le hη.2 μ
      have hrp_pow : (Real.rpow δ_plus (((S.T₀ + μ : ℕ) : ℝ)⁻¹)) ^ μ =
          Real.rpow δ_plus ((μ : ℝ) / ((S.T₀ + μ : ℕ) : ℝ)) := by
        rw [rpow_nat_mul_rpow hδ_plus_pos.le, div_eq_inv_mul, mul_comm]
      exact h1.trans (le_of_eq hrp_pow)
    have hTeq : T = S.T₀ + n := by rw [← hST, S.params.T_eq]
    have hT_pos : (0 : ℝ) < (T : ℝ) := by
      have := S.three_le_T
      exact_mod_cast (by omega : 0 < T)
    have hexp :
        (T : ℝ)⁻¹ + ((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹ ≤
          (μ : ℝ) / ((S.T₀ + μ : ℕ) : ℝ) := by
      have hμ_le_n : μ ≤ n := by
        have := S.one_le_q
        have := S.q_le_n
        omega
      by_cases hμ_eq : μ = 1
      · subst hμ_eq
        simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        rw [← one_div]
        have hden_pos : (0 : ℝ) < ((S.T₀ + 1 : ℕ) : ℝ) := by positivity
        have hle_den_nat : S.T₀ + 1 ≤ T := by linarith [hTeq, S.two_le_n]
        have hle_den : ((S.T₀ + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hle_den_nat
        exact one_div_le_one_div_of_le hden_pos hle_den
      · have hμ2 : 2 ≤ μ := by omega
        have hden_pos : (0 : ℝ) < ((S.T₀ + μ : ℕ) : ℝ) := by positivity
        have h2_div : (2 : ℝ) / (T : ℝ) ≤ (μ : ℝ) / ((S.T₀ + μ : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hT_pos hden_pos]
          have hT0_nn : (0 : ℝ) ≤ (S.T₀ : ℝ) := Nat.cast_nonneg _
          have hμ_real : (2 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ2
          have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S.two_le_n
          have hT_cast : (T : ℝ) = (S.T₀ : ℝ) + (n : ℝ) := by exact_mod_cast hTeq
          have hTm_cast : ((S.T₀ + μ : ℕ) : ℝ) = (S.T₀ : ℝ) + (μ : ℝ) := by push_cast; ring
          rw [hT_cast, hTm_cast]
          nlinarith
        have hrem : ((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹ ≤ (T : ℝ)⁻¹ := by
          have hprod_nat : (S.T₀ - 1) * (μ - 1) ≤ T ^ n := by
            have h1 : S.T₀ - 1 ≤ T := by omega
            have h2 : μ - 1 ≤ T := by omega
            have hT1 : 1 ≤ T := by omega
            calc (S.T₀ - 1) * (μ - 1)
                ≤ T * T := Nat.mul_le_mul h1 h2
              _ = T ^ 2 := (sq T).symm
              _ ≤ T ^ n := Nat.pow_le_pow_right hT1 S.two_le_n
          have hprod_real : ((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) ≤ (T : ℝ) ^ n := by
            exact_mod_cast hprod_nat
          have hTn1_pos : (0 : ℝ) < (T : ℝ) ^ (n + 1) := pow_pos hT_pos (n + 1)
          rw [← div_eq_mul_inv, div_le_iff₀ hTn1_pos]
          calc ((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) ≤ (T : ℝ) ^ n := hprod_real
            _ = (T : ℝ)⁻¹ * (T : ℝ) ^ (n + 1) := by
                rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
        have hTinv_eq : (T : ℝ)⁻¹ + (T : ℝ)⁻¹ = (2 : ℝ) / (T : ℝ) := by ring
        linarith
    have hpow_exp := Real.rpow_le_rpow_of_exponent_ge hδ_plus_pos hδ_plus_lt_one.le hexp
    rw [Real.rpow_add hδ_plus_pos] at hpow_exp
    exact hη_pow.trans hpow_exp
  -- Step 8: Combine Steps 4, 6, 7 and δ(Λ_μ⁺) ≤ δ₀ ≤ δ_tail
  have step8 : η ^ μ ≤ c34 * Pi⁻¹ * M_tail ^ S.T₀ := by
    have hT_ge1 : 1 ≤ T := by
      have := S.one_le_T
      omega
    have hmaxT : max T 1 = T := max_eq_left hT_ge1
    have hδ_le_B : δ_plus ≤ B_const ^ T := by
      have h1 : δ_plus ≤ δ_tail := hδ_plus_le_δ₀.trans hSδ₀
      simpa [δ_tail, hmaxT] using h1
    have hT_pos_real : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_ge1
    have hδ_rpow_le : Real.rpow δ_plus ((T : ℝ)⁻¹) ≤ A := by
      have h1 := Real.rpow_le_rpow hδ_plus_pos.le hδ_le_B (inv_nonneg.mpr hT_pos_real.le)
      have h2 : Real.rpow (B_const ^ T) ((T : ℝ)⁻¹) = B_const := by
        change (B_const ^ T) ^ ((T : ℝ)⁻¹) = B_const
        rw [← Real.rpow_natCast B_const T, ← Real.rpow_mul hB_pos.le,
          mul_inv_cancel₀ hT_pos_real.ne', Real.rpow_one]
      exact (h1.trans (le_of_eq h2)).trans (min_le_left A 1)
    have hrp_nn : 0 ≤ Real.rpow δ_plus
        (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹) :=
      Real.rpow_nonneg hδ_plus_pos.le _
    calc η ^ μ
        ≤ Real.rpow δ_plus ((T : ℝ)⁻¹) *
            Real.rpow δ_plus (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹) :=
          step7
      _ ≤ A *
            Real.rpow δ_plus (((S.T₀ - 1 : ℕ) : ℝ) * ((μ - 1 : ℕ) : ℝ) * ((T : ℝ) ^ (n + 1))⁻¹) :=
          mul_le_mul_of_nonneg_right hδ_rpow_le hrp_nn
      _ ≤ c34 * Pi⁻¹ * M_tail ^ S.T₀ := step6
  calc η ^ (S.T₀ + μ)
      = η ^ S.T₀ * η ^ μ := pow_add η S.T₀ μ
    _ ≤ η ^ S.T₀ * (c34 * Pi⁻¹ * M_tail ^ S.T₀) :=
        mul_le_mul_of_nonneg_left step8 (pow_nonneg hη.1.le S.T₀)
    _ = c34 * Pi⁻¹ * M_tail ^ S.T₀ * η ^ S.T₀ := by ring
    _ ≤ sSup ((fun z => |r₁ z|) '' Catlin.C87.tailDisc n S.q η) := step4

end Catlin.C87.W7b
