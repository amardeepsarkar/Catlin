import Catlin.C87.W7bc.Tower

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

section TowerDomainsHelpers

open scoped ContDiff

private theorem exists_add_single_of_ne_zero {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    ∃ (j : Fin n) (α' : Fin n → ℕ), α = α' + Pi.single j 1 := by
  have hex : ∃ j : Fin n, α j ≠ 0 := not_forall.mp fun h => hα (funext h)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun i => if i = j then α i - 1 else α i, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
    omega
  · simp [Pi.add_apply, hij]

private theorem midxAbs_add_single {n : ℕ} (α : Fin n → ℕ) (j : Fin n) :
    midxAbs (α + Pi.single j 1) = midxAbs α + 1 := by
  simp only [midxAbs, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ↓reduceIte]

private theorem eq_zero_of_midxAbs_eq_zero {n : ℕ} {α : Fin n → ℕ} (h : midxAbs α = 0) :
    α = 0 := by
  funext i
  exact Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun k _ => Nat.zero_le (α k)) (Finset.mem_univ i)).trans_eq h)

private theorem wirt_zero_fn {n : ℕ} (α β : Fin n → ℕ) :
    wirt α β (0 : Cn n → ℂ) = 0 := by
  have hbar : ∀ l : _root_.List (Fin n),
      l.foldr (fun j g => (dzbarDir (Cn.e j))^[β j] g) (0 : Cn n → ℂ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a tail ih =>
      simp only [_root_.List.foldr_cons, ih]
      induction (β a) with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk]
        funext x
        simp [dzbarDir]
  have hhol : ∀ l : _root_.List (Fin n),
      l.foldr (fun j g => (dzDir (Cn.e j))^[α j] g) (0 : Cn n → ℂ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a tail ih =>
      simp only [_root_.List.foldr_cons, ih]
      induction (α a) with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk]
        funext x
        simp [dzDir]
  change (List.finRange n).foldr _ ((List.finRange n).foldr _ (0 : Cn n → ℂ)) = 0
  rw [hbar, hhol]

private theorem wirt_add_univ {n : ℕ} (α : Fin n → ℕ) {f g : Cn n → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (z : Cn n) :
    wirt α 0 (fun w => f w + g w) z = wirt α 0 f z + wirt α 0 g z := by
  have hf_cd : ContDiffOn ℝ (midxAbs α + midxAbs (0 : Fin n → ℕ) : ℕ) f Set.univ :=
    (hf.differentiableOn.contDiffOn_real isOpen_univ le_rfl).of_le (by simp)
  have hg_cd : ContDiffOn ℝ (midxAbs α + midxAbs (0 : Fin n → ℕ) : ℕ) g Set.univ :=
    (hg.differentiableOn.contDiffOn_real isOpen_univ le_rfl).of_le (by simp)
  have hng_cd : ContDiffOn ℝ (midxAbs α + midxAbs (0 : Fin n → ℕ) : ℕ) (fun w => -g w) Set.univ :=
    hg_cd.neg
  have h0_cd : ContDiffOn ℝ (midxAbs α + midxAbs (0 : Fin n → ℕ) : ℕ)
      (fun _ : Cn n => (0 : ℂ)) Set.univ := contDiffOn_const
  have hsub1 := Catlin.Standard.Calculus.wirt_sub (α := α) (β := 0) hf_cd hng_cd
    isOpen_univ (Set.mem_univ z)
  have hsub2 := Catlin.Standard.Calculus.wirt_sub (α := α) (β := 0) h0_cd hg_cd
    isOpen_univ (Set.mem_univ z)
  have h0fn : (fun _ : Cn n => (0 : ℂ)) = (0 : Cn n → ℂ) := rfl
  rw [h0fn, wirt_zero_fn] at hsub2
  have hneg : wirt α 0 (fun w => -g w) z = -wirt α 0 g z := by
    simpa using hsub2
  have hadd_eq : (fun w => f w + g w) = (fun w => f w - (-g w)) := by
    funext w
    simp [sub_neg_eq_add]
  rw [hadd_eq, hsub1, hneg, sub_neg_eq_add]

private theorem wirt_coord_const_bound {n : ℕ} (m : Fin n) :
    ∀ d : ℕ, ∀ ν : Fin n → ℕ, midxAbs ν = d + 1 →
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ w : Cn n, wirt ν 0 (fun y : Cn n => y m) w = c := by
  intro d
  induction d with
  | zero =>
    intro ν hν
    have hν_ne : ν ≠ 0 := fun h => by simp [h, midxAbs] at hν
    obtain ⟨j, ν', rfl⟩ := exists_add_single_of_ne_zero hν_ne
    rw [midxAbs_add_single] at hν
    have hν' : ν' = 0 := eq_zero_of_midxAbs_eq_zero (by omega)
    subst hν'
    have hunit : (0 : Fin n → ℕ) + Pi.single j 1 = unitMidx j := by
      ext k
      simp [unitMidx]
    refine ⟨if m = j then 1 else 0, by split_ifs <;> norm_num, fun w => ?_⟩
    rw [hunit, wirt_unitMidx_left, dz_coord]
  | succ d ih =>
    intro ν hν
    have hν_ne : ν ≠ 0 := fun h => by simp [h, midxAbs] at hν
    obtain ⟨j, ν', rfl⟩ := exists_add_single_of_ne_zero hν_ne
    rw [midxAbs_add_single] at hν
    obtain ⟨c, _, hc⟩ := ih ν' (by omega)
    have hconst_fn : wirt ν' 0 (fun y : Cn n => y m) = fun _ => c := funext hc
    have hcoord_cd : ContDiffOn ℝ (midxAbs ν' + midxAbs (0 : Fin n → ℕ) + 1 : ℕ)
        (fun y : Cn n => y m) Set.univ :=
      ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
    refine ⟨0, by simp, fun w => ?_⟩
    rw [← Catlin.Standard.Calculus.dz_wirt j hcoord_cd isOpen_univ (Set.mem_univ w),
      hconst_fn]
    simp [dz]

private theorem norm_wirt_coord_le {n : ℕ} {μ : Fin n → ℕ} (hμ : 1 ≤ midxAbs μ)
    (m : Fin n) (w : Cn n) :
    ‖wirt μ 0 (fun y : Cn n => y m) w‖ ≤ 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hμ
  obtain ⟨c, hc_le, hc_eq⟩ := wirt_coord_const_bound m d μ hd
  simpa [hc_eq w] using hc_le

private theorem supNorm_apply_zero_le_of_CTnorm_sub_id {n T : ℕ} {ρ B : ℝ}
    (hρ : 0 ≤ ρ) {Θ : Cn n → Cn n} (hΘ : Differentiable ℂ Θ)
    (hnorm : CTnorm T (closedPolydiscR n ρ) (Θ - _root_.id) ≤ B) :
    supNorm (Θ 0) ≤ B := by
  have h0 := (supNorm_sub_id_le_CTnorm_closedPolydiscR T hΘ.continuous
    (zero_mem_closedPolydiscR hρ)).1
  rw [sub_zero] at h0
  exact h0.trans hnorm

private theorem mapsTo_closedPolydiscR_of_CTnorm_sub_id {n T : ℕ} {ρ ρ₀ ρ' ε : ℝ}
    (hρ_le : ρ ≤ ρ₀) (hε_add : ρ + ε ≤ ρ')
    {Θ : Cn n → Cn n} (hΘ : Differentiable ℂ Θ)
    (hnorm : CTnorm T (closedPolydiscR n ρ₀) (Θ - _root_.id) ≤ ε) :
    Set.MapsTo Θ (closedPolydiscR n ρ) (closedPolydiscR n ρ') := by
  intro u hu
  have hu0 : u ∈ closedPolydiscR n ρ₀ := closedPolydiscR_mono hρ_le hu
  have hdisp : supNorm (Θ u - u) ≤ ε :=
    (supNorm_sub_id_le_CTnorm_closedPolydiscR T hΘ.continuous hu0).1.trans hnorm
  intro j
  have hj1 : ‖Θ u j - u j‖ ≤ supNorm (Θ u - u) :=
    Catlin.Cited.norm_coord_le_cnSupNorm (Θ u - u) j
  have hj2 : ‖Θ u j‖ ≤ ‖u j‖ + ‖Θ u j - u j‖ := by
    calc ‖Θ u j‖ = ‖u j + (Θ u j - u j)‖ := by ring_nf
      _ ≤ ‖u j‖ + ‖Θ u j - u j‖ := norm_add_le _ _
  linarith [hu j]

private theorem norm_wirt_le_two_of_CTnorm_sub_id_le_one {n T : ℕ} {ρ : ℝ}
    {Θ : Cn n → Cn n} (hΘ : Differentiable ℂ Θ)
    (hnorm : CTnorm T (closedPolydiscR n ρ) (Θ - _root_.id) ≤ 1)
    {ν : Fin n → ℕ} (hν1 : 1 ≤ midxAbs ν) (hνT : midxAbs ν ≤ T) (m : Fin n)
    {z : Cn n} (hz : z ∈ closedPolydiscR n ρ) :
    ‖wirt ν 0 (fun w => Θ w m) z‖ ≤ 2 := by
  let D : Cn n → Cn n := Θ - _root_.id
  have hD : Differentiable ℂ D := hΘ.sub differentiable_id
  have hDm : Differentiable ℂ (fun w : Cn n => D w m) :=
    (EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable.comp hD
  have hZm : Differentiable ℂ (fun w : Cn n => w m) :=
    (EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiable
  have hsplit : (fun w : Cn n => Θ w m) = fun w : Cn n => D w m + w m := by
    funext w
    exact (sub_add_cancel (Θ w m) (w m)).symm
  rw [hsplit, wirt_add_univ ν hDm hZm z]
  have h1 : ‖wirt ν 0 (fun w => D w m) z‖ ≤ 1 :=
    (norm_wirt_le_CTnorm_closedPolydiscR hD hνT hz).trans hnorm
  have h2 : ‖wirt ν 0 (fun w => w m) z‖ ≤ 1 :=
    norm_wirt_coord_le hν1 m z
  exact (norm_add_le _ _).trans (by linarith)

end TowerDomainsHelpers

/-- [c87:aux:W7b-tower-domains] Origin shift bounds, polydisc mapping inclusions, pure-derivative bounds on `Θ_R` and `Θ_L⁻¹`, and `C¹` / Lipschitz bounds on `H` for any link satisfying `(TW2)` at generation `g` and `(TW4)`. -/
theorem towerDomains {n : ℕ} {S : StandingData n} {g μ : ℕ}
    {Ctow C_E_star κ_star : ℝ} {Λ_μ : _root_.List ℝ}
    {ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv : Cn n → Cn n}
    {lam_next_sys lam_prime γ κ : ℝ} :
    g ≤ NGamma n S.q S.T →
    1 ≤ μ →
    μ ≤ n - S.q →
    Ctow * S.δ₀ ^ 2 ≤ 1 / (4 * ((NGamma n S.q S.T : ℝ) + 1)) →
    C_E_star * Real.rpow S.δ₀ (1 / (S.T : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 3) →
    IsTowerLinkTW2 (NGamma n S.q S.T) S.T g μ Ctow C_E_star κ_star Λ_μ
      ψ_curr ψ_next H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ →
    IsTowerLinkTW4 S Λ_μ lam_next_sys lam_prime γ →
    let N : ℕ := NGamma n S.q S.T
    let L_H : ℝ := 4 * (n : ℝ) ^ 3 * C_E_star * Real.rpow γ (1 / (S.T : ℝ))
    (γ ≤ S.δ₀ ∧
      supNorm (Θ_L 0) ≤ Ctow * γ ^ 2 ∧
      supNorm (Θ_L_inv 0) ≤ Ctow * γ ^ 2 ∧
      supNorm (Θ_R 0) ≤ Ctow * γ ^ 3 ∧
      supNorm (Θ_R_inv 0) ≤ Ctow * γ ^ 3) ∧
    (Set.MapsTo Θ_L (closedPolydiscR n 3) (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) ∧
      Set.MapsTo Θ_L_inv (closedPolydiscR n 3) (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) ∧
      Set.MapsTo Θ_R (closedPolydiscR n 3) (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) ∧
      Set.MapsTo Θ_R_inv (closedPolydiscR n 3) (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) ∧
      closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4)) ⊆ closedPolydiscR n (towerSg N g) ∧
      closedPolydiscR n (towerSg N g) ⊆ closedPolydiscR n 4 ∧
      Set.MapsTo Θ_L (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) ∧
      Set.MapsTo Θ_L_inv (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) ∧
      Set.MapsTo Θ_R (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) ∧
      Set.MapsTo Θ_R_inv (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2))) ∧
    (Set.MapsTo E (closedPolydiscR n 4)
        (closedPolydiscR n (C_E_star * Real.rpow γ (1 / (S.T : ℝ)))) ∧
      closedPolydiscR n (C_E_star * Real.rpow γ (1 / (S.T : ℝ))) ⊆
        closedPolydiscR n (1 / 4)) ∧
    (∀ (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ S.T → ∀ (m : Fin n),
      ∀ z ∈ closedPolydiscR n (towerSg N g),
        ‖wirt ν 0 (fun w => Θ_R w m) z‖ ≤ 2 ∧
        ‖wirt ν 0 (fun w => Θ_L_inv w m) z‖ ≤ 2) ∧
    (Set.MapsTo H (closedPolydiscR n 3) (closedPolydiscR n (1 / 2)) ∧
      C1seminorm (closedPolydiscR n 3) H ≤
        4 * (n : ℝ) ^ 2 * C_E_star * Real.rpow γ (1 / (S.T : ℝ)) ∧
      (∀ u ∈ closedPolydiscR n 3, ∀ w ∈ closedPolydiscR n 3,
        supNorm (H u - H w) ≤ L_H * supNorm (u - w)) ∧
      L_H ≤ 1 / 4) := by
  intro hg _hμ1 _hμ2 hCtow_δ hCE_δ hTW2 hTW4
  dsimp only
  set N : ℕ := NGamma n S.q S.T
  set L_H : ℝ := 4 * (n : ℝ) ^ 3 * C_E_star * Real.rpow γ (1 / (S.T : ℝ))
  have hγ_pos : 0 < γ := hTW4.γ_pos
  have hγ_lt : γ < 1 := hTW4.γ_lt_one
  have hγ_le_δ₀ : γ ≤ S.δ₀ := hTW4.γ_le_δ₀
  have hγ3_le_γ2 : γ ^ 3 ≤ γ ^ 2 := by
    calc γ ^ 3 = γ ^ 2 * γ := by ring
      _ ≤ γ ^ 2 * 1 := mul_le_mul_of_nonneg_left hγ_lt.le (sq_nonneg γ)
      _ = γ ^ 2 := mul_one _
  have hγ2_le_δ₀2 : γ ^ 2 ≤ S.δ₀ ^ 2 :=
    pow_le_pow_left₀ hγ_pos.le hγ_le_δ₀ 2
  have hCtow_nn : 0 ≤ Ctow := by
    have h0 : 0 ≤ Ctow * γ ^ 2 := (CTnorm_nonneg _ _ _).trans hTW2.Θ_L_norm
    exact nonneg_of_mul_nonneg_left h0 (pow_pos hγ_pos 2)
  have hCE_nn : 0 ≤ C_E_star := by
    have h0 : 0 ≤ C_E_star * Real.rpow γ (1 / (S.T : ℝ)) :=
      (CTnorm_nonneg _ _ _).trans hTW2.E_norm
    exact nonneg_of_mul_nonneg_left h0 (Real.rpow_pos_of_pos hγ_pos _)
  have hCtow_γ3_le_γ2 : Ctow * γ ^ 3 ≤ Ctow * γ ^ 2 :=
    mul_le_mul_of_nonneg_left hγ3_le_γ2 hCtow_nn
  have hCtow_γ2_le_inv : Ctow * γ ^ 2 ≤ 1 / (4 * (N : ℝ) + 4) := by
    have h1 : Ctow * γ ^ 2 ≤ Ctow * S.δ₀ ^ 2 :=
      mul_le_mul_of_nonneg_left hγ2_le_δ₀2 hCtow_nn
    have h2 : 1 / (4 * ((N : ℝ) + 1)) = 1 / (4 * (N : ℝ) + 4) := by ring
    linarith [h1.trans hCtow_δ]
  have hinv_le_quarter : 1 / (4 * (N : ℝ) + 4) ≤ 1 / 4 := by
    have hden : (4 : ℝ) ≤ 4 * (N : ℝ) + 4 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hinv_le_one : 1 / (4 * (N : ℝ) + 4) ≤ 1 := by linarith
  have hCE_γ_le_δ₀ : C_E_star * Real.rpow γ (1 / (S.T : ℝ)) ≤
      C_E_star * Real.rpow S.δ₀ (1 / (S.T : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hCE_nn
    exact Real.rpow_le_rpow hγ_pos.le hγ_le_δ₀ (by positivity)
  have hCE_γ_le_thresh : C_E_star * Real.rpow γ (1 / (S.T : ℝ)) ≤ 1 / (16 * (n : ℝ) ^ 3) :=
    hCE_γ_le_δ₀.trans hCE_δ
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S.two_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hthresh_le_quarter : 1 / (16 * (n : ℝ) ^ 3) ≤ 1 / 4 := by
    have hden : (4 : ℝ) ≤ 16 * (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hCE_γ_le_quarter : C_E_star * Real.rpow γ (1 / (S.T : ℝ)) ≤ 1 / 4 :=
    hCE_γ_le_thresh.trans hthresh_le_quarter
  have hSg_ge_inv : 3 + 1 / ((N : ℝ) + 1) ≤ towerSg N g :=
    towerSg_ge_three_add_inv hg
  have hSg_gt3 : 3 < towerSg N g := three_lt_towerSg hg
  have hSg_nn : 0 ≤ towerSg N g := by linarith
  have hSg_le4 : towerSg N g ≤ 4 := towerSg_le_four N g
  have hΘL_diff : Differentiable ℂ Θ_L := hTW2.Θ_L_poly.differentiable
  have hΘL_inv_diff : Differentiable ℂ Θ_L_inv := hTW2.Θ_L_inv_poly.differentiable
  have hΘR_diff : Differentiable ℂ Θ_R := hTW2.Θ_R_poly.differentiable
  have hΘR_inv_diff : Differentiable ℂ Θ_R_inv := hTW2.Θ_R_inv_poly.differentiable
  have hE_diff : Differentiable ℂ E := hTW2.E_poly.differentiable
  have hH_diff : Differentiable ℂ H := by
    rw [hTW2.H_fact]
    exact hΘL_inv_diff.comp (hE_diff.comp hΘR_diff)
  have hΘL_bound : CTnorm S.T (closedPolydiscR n (towerSg N g)) (Θ_L - _root_.id) ≤
      1 / (4 * (N : ℝ) + 4) :=
    hTW2.Θ_L_norm.trans hCtow_γ2_le_inv
  have hΘL_inv_bound : CTnorm S.T (closedPolydiscR n (towerSg N g)) (Θ_L_inv - _root_.id) ≤
      1 / (4 * (N : ℝ) + 4) :=
    hTW2.Θ_L_inv_norm.trans hCtow_γ2_le_inv
  have hΘR_bound : CTnorm S.T (closedPolydiscR n (towerSg N g)) (Θ_R - _root_.id) ≤
      1 / (4 * (N : ℝ) + 4) :=
    hTW2.Θ_R_norm.trans (hCtow_γ3_le_γ2.trans hCtow_γ2_le_inv)
  have hΘR_inv_bound : CTnorm S.T (closedPolydiscR n (towerSg N g)) (Θ_R_inv - _root_.id) ≤
      1 / (4 * (N : ℝ) + 4) :=
    hTW2.Θ_R_inv_norm.trans (hCtow_γ3_le_γ2.trans hCtow_γ2_le_inv)
  -- (a) γ ≤ δ₀ and origin shift bounds
  have ha :
      γ ≤ S.δ₀ ∧
      supNorm (Θ_L 0) ≤ Ctow * γ ^ 2 ∧
      supNorm (Θ_L_inv 0) ≤ Ctow * γ ^ 2 ∧
      supNorm (Θ_R 0) ≤ Ctow * γ ^ 3 ∧
      supNorm (Θ_R_inv 0) ≤ Ctow * γ ^ 3 :=
    ⟨hγ_le_δ₀,
      supNorm_apply_zero_le_of_CTnorm_sub_id hSg_nn hΘL_diff hTW2.Θ_L_norm,
      supNorm_apply_zero_le_of_CTnorm_sub_id hSg_nn hΘL_inv_diff hTW2.Θ_L_inv_norm,
      supNorm_apply_zero_le_of_CTnorm_sub_id hSg_nn hΘR_diff hTW2.Θ_R_norm,
      supNorm_apply_zero_le_of_CTnorm_sub_id hSg_nn hΘR_inv_diff hTW2.Θ_R_inv_norm⟩
  -- (b) Polydisc inclusions and mapping properties of Θ_L^{±1}, Θ_R^{±1}
  have h3_inv_le_Sg : 3 + 1 / (4 * (N : ℝ) + 4) ≤ towerSg N g := by
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hinv_le : 1 / (4 * (N : ℝ) + 4) ≤ 1 / ((N : ℝ) + 1) := by
      have : 4 * (N : ℝ) + 4 = 4 * ((N : ℝ) + 1) := by ring
      rw [this]
      exact one_div_le_one_div_of_le hN_pos (by linarith)
    linarith
  have hquarter_add : (1 / 4 : ℝ) + 1 / (4 * (N : ℝ) + 4) ≤ 1 / 2 := by linarith
  have hquarter_le_Sg : (1 / 4 : ℝ) ≤ towerSg N g := by linarith
  have hΘL_3 : Set.MapsTo Θ_L (closedPolydiscR n 3)
      (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) :=
    mapsTo_closedPolydiscR_of_CTnorm_sub_id hSg_gt3.le le_rfl hΘL_diff hΘL_bound
  have hΘL_inv_3 : Set.MapsTo Θ_L_inv (closedPolydiscR n 3)
      (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) :=
    mapsTo_closedPolydiscR_of_CTnorm_sub_id hSg_gt3.le le_rfl hΘL_inv_diff hΘL_inv_bound
  have hΘR_3 : Set.MapsTo Θ_R (closedPolydiscR n 3)
      (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) :=
    mapsTo_closedPolydiscR_of_CTnorm_sub_id hSg_gt3.le le_rfl hΘR_diff hΘR_bound
  have hΘR_inv_3 : Set.MapsTo Θ_R_inv (closedPolydiscR n 3)
      (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) :=
    mapsTo_closedPolydiscR_of_CTnorm_sub_id hSg_gt3.le le_rfl hΘR_inv_diff hΘR_inv_bound
  have h3_Sg : closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4)) ⊆ closedPolydiscR n (towerSg N g) :=
    closedPolydiscR_mono h3_inv_le_Sg
  have hSg_4 : closedPolydiscR n (towerSg N g) ⊆ closedPolydiscR n 4 :=
    closedPolydiscR_mono hSg_le4
  have hΘL_q : Set.MapsTo Θ_L (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) :=
    mapsTo_closedPolydiscR_of_CTnorm_sub_id hquarter_le_Sg hquarter_add hΘL_diff hΘL_bound
  have hΘL_inv_q : Set.MapsTo Θ_L_inv (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) :=
    mapsTo_closedPolydiscR_of_CTnorm_sub_id hquarter_le_Sg hquarter_add hΘL_inv_diff hΘL_inv_bound
  have hΘR_q : Set.MapsTo Θ_R (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) :=
    mapsTo_closedPolydiscR_of_CTnorm_sub_id hquarter_le_Sg hquarter_add hΘR_diff hΘR_bound
  have hΘR_inv_q : Set.MapsTo Θ_R_inv (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) :=
    mapsTo_closedPolydiscR_of_CTnorm_sub_id hquarter_le_Sg hquarter_add hΘR_inv_diff hΘR_inv_bound
  have hb :
      Set.MapsTo Θ_L (closedPolydiscR n 3) (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) ∧
      Set.MapsTo Θ_L_inv (closedPolydiscR n 3) (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) ∧
      Set.MapsTo Θ_R (closedPolydiscR n 3) (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) ∧
      Set.MapsTo Θ_R_inv (closedPolydiscR n 3) (closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4))) ∧
      closedPolydiscR n (3 + 1 / (4 * (N : ℝ) + 4)) ⊆ closedPolydiscR n (towerSg N g) ∧
      closedPolydiscR n (towerSg N g) ⊆ closedPolydiscR n 4 ∧
      Set.MapsTo Θ_L (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) ∧
      Set.MapsTo Θ_L_inv (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) ∧
      Set.MapsTo Θ_R (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) ∧
      Set.MapsTo Θ_R_inv (closedPolydiscR n (1 / 4)) (closedPolydiscR n (1 / 2)) :=
    ⟨hΘL_3, hΘL_inv_3, hΘR_3, hΘR_inv_3, h3_Sg, hSg_4, hΘL_q, hΘL_inv_q, hΘR_q, hΘR_inv_q⟩
  -- (c) Polydisc mapping property of E
  have hE_maps : Set.MapsTo E (closedPolydiscR n 4)
      (closedPolydiscR n (C_E_star * Real.rpow γ (1 / (S.T : ℝ)))) := by
    intro z hz
    have hsup_le : supNorm (E z) ≤ C_E_star * Real.rpow γ (1 / (S.T : ℝ)) :=
      (supNorm_apply_le_CTnorm S.T (isCompact_closedPolydiscR 4)
        hE_diff.continuous.continuousOn hz).trans hTW2.E_norm
    have hbound_nn : 0 ≤ C_E_star * Real.rpow γ (1 / (S.T : ℝ)) :=
      mul_nonneg hCE_nn (Real.rpow_nonneg hγ_pos.le _)
    exact (mem_closedPolydiscR_iff_supNorm_le hbound_nn).mpr hsup_le
  have hE_sub : closedPolydiscR n (C_E_star * Real.rpow γ (1 / (S.T : ℝ))) ⊆
      closedPolydiscR n (1 / 4) :=
    closedPolydiscR_mono hCE_γ_le_quarter
  have hc :
      Set.MapsTo E (closedPolydiscR n 4)
        (closedPolydiscR n (C_E_star * Real.rpow γ (1 / (S.T : ℝ)))) ∧
      closedPolydiscR n (C_E_star * Real.rpow γ (1 / (S.T : ℝ))) ⊆
        closedPolydiscR n (1 / 4) :=
    ⟨hE_maps, hE_sub⟩
  -- (d) Pure-derivative bounds ≤ 2 for Θ_R and Θ_L⁻¹ on P̄_{S_g}
  have hd :
      ∀ (ν : Fin n → ℕ), 1 ≤ midxAbs ν → midxAbs ν ≤ S.T → ∀ (m : Fin n),
        ∀ z ∈ closedPolydiscR n (towerSg N g),
          ‖wirt ν 0 (fun w => Θ_R w m) z‖ ≤ 2 ∧
          ‖wirt ν 0 (fun w => Θ_L_inv w m) z‖ ≤ 2 := by
    intro ν hν1 hνT m z hz
    exact ⟨norm_wirt_le_two_of_CTnorm_sub_id_le_one hΘR_diff
        (hΘR_bound.trans hinv_le_one) hν1 hνT m hz,
      norm_wirt_le_two_of_CTnorm_sub_id_le_one hΘL_inv_diff
        (hΘL_inv_bound.trans hinv_le_one) hν1 hνT m hz⟩
  -- (e) Mapping, C¹ seminorm, and Lipschitz bounds for H on P̄_3
  have hH_maps : Set.MapsTo H (closedPolydiscR n 3) (closedPolydiscR n (1 / 2)) := by
    intro u hu
    have hΘRu : Θ_R u ∈ closedPolydiscR n 4 := hSg_4 (h3_Sg (hΘR_3 hu))
    have hEΘRu : E (Θ_R u) ∈ closedPolydiscR n (1 / 4) := hE_sub (hE_maps hΘRu)
    rw [hTW2.H_fact]
    exact hΘL_inv_q hEΘRu
  have hH_C1 : C1seminorm (closedPolydiscR n 3) H ≤
      4 * (n : ℝ) ^ 2 * C_E_star * Real.rpow γ (1 / (S.T : ℝ)) := by
    have hE_bound_nn : 0 ≤ C_E_star * Real.rpow γ (1 / (S.T : ℝ)) :=
      mul_nonneg hCE_nn (Real.rpow_nonneg hγ_pos.le _)
    have hM_nn : 0 ≤ 4 * (n : ℝ) ^ 2 * C_E_star * Real.rpow γ (1 / (S.T : ℝ)) := by
      have : 0 ≤ 4 * (n : ℝ) ^ 2 := by positivity
      linarith [mul_nonneg this hE_bound_nn]
    refine C1seminorm_le_of_bound hM_nn fun i j u hu => ?_
    let f₁ : Cn n → ℂ := fun z => Θ_L_inv z i
    have hf₁_diff : Differentiable ℂ f₁ :=
      (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp hΘL_inv_diff
    have hH_comp : (fun w : Cn n => H w i) = (f₁ ∘ E) ∘ Θ_R := by
      funext w
      simp [hTW2.H_fact, f₁]
    have hu_Sg : u ∈ closedPolydiscR n (towerSg N g) :=
      closedPolydiscR_mono hSg_gt3.le hu
    have hΘRu_4 : Θ_R u ∈ closedPolydiscR n 4 := hSg_4 (h3_Sg (hΘR_3 hu))
    have hEΘRu_q : E (Θ_R u) ∈ closedPolydiscR n (1 / 4) := hE_sub (hE_maps hΘRu_4)
    have hEΘRu_Sg : E (Θ_R u) ∈ closedPolydiscR n (towerSg N g) :=
      closedPolydiscR_mono hquarter_le_Sg hEΘRu_q
    have hcomp1 : ∀ l : Fin n,
        dz l (f₁ ∘ E) (Θ_R u) =
          ∑ k : Fin n, dz k f₁ (E (Θ_R u)) * dz l (fun y => E y k) (Θ_R u) :=
      fun l => dz_comp_holomorphic ((hf₁_diff (E (Θ_R u))).restrictScalars ℝ)
        (hE_diff (Θ_R u)) l
    have hΘLinv_deriv : ∀ k : Fin n, ‖dz k f₁ (E (Θ_R u))‖ ≤ 2 := by
      intro k
      have hk1 : 1 ≤ midxAbs (unitMidx k) := by simp
      have hkT : midxAbs (unitMidx k) ≤ S.T := by simpa using S.one_le_T
      have hbd := (hd (unitMidx k) hk1 hkT i (E (Θ_R u)) hEΘRu_Sg).2
      simpa [f₁, wirt_unitMidx_left] using hbd
    have hE_deriv : ∀ l k : Fin n,
        ‖dz l (fun y => E y k) (Θ_R u)‖ ≤ C_E_star * Real.rpow γ (1 / (S.T : ℝ)) := by
      intro l k
      have hlT : midxAbs (unitMidx l) ≤ S.T := by simpa using S.one_le_T
      have hbd := norm_wirt_le_CTnorm_closedPolydiscR hE_diff hlT hΘRu_4 (i := k)
      rw [wirt_unitMidx_left] at hbd
      exact hbd.trans hTW2.E_norm
    have hΘR_deriv : ∀ l : Fin n, ‖dz j (fun y => Θ_R y l) u‖ ≤ 2 := by
      intro l
      have hj1 : 1 ≤ midxAbs (unitMidx j) := by simp
      have hjT : midxAbs (unitMidx j) ≤ S.T := by simpa using S.one_le_T
      have hbd := (hd (unitMidx j) hj1 hjT l u hu_Sg).1
      simpa [wirt_unitMidx_left] using hbd
    rw [hH_comp,
      dz_comp_holomorphic (((hf₁_diff.comp hE_diff) (Θ_R u)).restrictScalars ℝ) (hΘR_diff u) j]
    calc ‖∑ l : Fin n, dz l (f₁ ∘ E) (Θ_R u) * dz j (fun y => Θ_R y l) u‖
        ≤ ∑ l : Fin n, ‖dz l (f₁ ∘ E) (Θ_R u) * dz j (fun y => Θ_R y l) u‖ := norm_sum_le _ _
      _ = ∑ l : Fin n,
            ‖∑ k : Fin n, dz k f₁ (E (Θ_R u)) * dz l (fun y => E y k) (Θ_R u)‖ *
              ‖dz j (fun y => Θ_R y l) u‖ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [norm_mul, hcomp1 l]
      _ ≤ ∑ l : Fin n,
            (∑ k : Fin n, ‖dz k f₁ (E (Θ_R u))‖ * ‖dz l (fun y => E y k) (Θ_R u)‖) *
              ‖dz j (fun y => Θ_R y l) u‖ := by
          refine Finset.sum_le_sum fun l _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖∑ k : Fin n, dz k f₁ (E (Θ_R u)) * dz l (fun y => E y k) (Θ_R u)‖
              ≤ ∑ k : Fin n, ‖dz k f₁ (E (Θ_R u)) * dz l (fun y => E y k) (Θ_R u)‖ :=
                norm_sum_le _ _
            _ = ∑ k : Fin n, ‖dz k f₁ (E (Θ_R u))‖ * ‖dz l (fun y => E y k) (Θ_R u)‖ := by
                refine Finset.sum_congr rfl fun k _ => norm_mul _ _
      _ ≤ ∑ _l : Fin n,
            (∑ _k : Fin n, 2 * (C_E_star * Real.rpow γ (1 / (S.T : ℝ)))) * 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          refine mul_le_mul ?_ (hΘR_deriv l) (norm_nonneg _) ?_
          · refine Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul (hΘLinv_deriv k) (hE_deriv l k) (norm_nonneg _) (by norm_num)
          · refine Finset.sum_nonneg fun _ _ => ?_
            exact mul_nonneg (by norm_num) hE_bound_nn
      _ = 4 * (n : ℝ) ^ 2 * C_E_star * Real.rpow γ (1 / (S.T : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hH_lip : ∀ u ∈ closedPolydiscR n 3, ∀ w ∈ closedPolydiscR n 3,
      supNorm (H u - H w) ≤ L_H * supNorm (u - w) := by
    intro u hu w hw
    calc supNorm (H u - H w)
        ≤ (n : ℝ) * C1seminorm (closedPolydiscR n 3) H * supNorm (u - w) :=
          supNorm_sub_le_C1seminorm_closedPolydiscR hH_diff hu hw
      _ ≤ (n : ℝ) * (4 * (n : ℝ) ^ 2 * C_E_star * Real.rpow γ (1 / (S.T : ℝ))) *
            supNorm (u - w) := by
          refine mul_le_mul_of_nonneg_right ?_ (Catlin.Cited.cnSupNorm_nonneg _)
          exact mul_le_mul_of_nonneg_left hH_C1 (Nat.cast_nonneg n)
      _ = L_H * supNorm (u - w) := by
          dsimp only [L_H]
          ring
  have hLH_le : L_H ≤ 1 / 4 := by
    calc L_H
        = 4 * (n : ℝ) ^ 3 * (C_E_star * Real.rpow γ (1 / (S.T : ℝ))) := by
          dsimp only [L_H]
          ring
      _ ≤ 4 * (n : ℝ) ^ 3 * (1 / (16 * (n : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hCE_γ_le_thresh (by positivity)
      _ = 1 / 4 := by
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp
          ring
  exact ⟨ha, hb, hc, hd, hH_maps, hH_C1, hH_lip, hLH_le⟩

end Catlin.C87.W7b
