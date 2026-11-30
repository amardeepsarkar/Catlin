import Catlin.C87.W6c.Thm34Setting
import Catlin.C87.W6c.FiniteJet
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Cited.QuantitativeInverse
import Catlin.Cited.CauchyEstimates

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.C87.W6

/-! ### Private helpers for Lemma 24.13 (`c87:aux:W6-normal-correction`) -/

private noncomputable def normalEmbedLast {n : ℕ} (i_last : Fin n) : ℂ →L[ℂ] Cn n :=
  ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Cn.e i_last)

private theorem normalEmbedLast_apply {n : ℕ} (i_last : Fin n) (t : ℂ) (i : Fin n) :
    normalEmbedLast i_last t i = if i = i_last then t else 0 := by
  change (t • (Cn.e i_last : Cn n)) i = _
  rw [PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
  split_ifs <;> ring

private theorem normalEmbedLast_norm {n : ℕ} (i_last : Fin n) (t : ℂ) :
    ‖normalEmbedLast i_last t‖ = ‖t‖ := by
  change ‖t • (Cn.e i_last : Cn n)‖ = ‖t‖
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one]

private theorem normalEmbedLast_opNorm_le {n : ℕ} (i_last : Fin n) :
    ‖normalEmbedLast i_last‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
    rw [one_mul, normalEmbedLast_norm]

private noncomputable def normalKeepCLM {n : ℕ} (i_last : Fin n) : Cn n →L[ℂ] Cn n :=
  ContinuousLinearMap.id ℂ (Cn n) -
    (normalEmbedLast i_last).comp (EuclideanSpace.proj i_last : Cn n →L[ℂ] ℂ)

private theorem normalKeepCLM_apply {n : ℕ} (i_last : Fin n) (z : Cn n) (i : Fin n) :
    normalKeepCLM i_last z i = if i = i_last then 0 else z i := by
  change z i - normalEmbedLast i_last (z i_last) i = _
  rw [normalEmbedLast_apply]
  split_ifs with h
  · subst h; ring
  · ring

private noncomputable def normalPhi {n : ℕ} (i_last : Fin n)
    (hw : Cn n → Cn n → ℂ) (w z : Cn n) : Cn n :=
  Cn.mk fun i => if i = i_last then hw w z else z i

private theorem normalPhi_eq {n : ℕ} (i_last : Fin n)
    (hw : Cn n → Cn n → ℂ) (w z : Cn n) :
    normalPhi i_last hw w z =
      normalKeepCLM i_last z + normalEmbedLast i_last (hw w z) := by
  apply Cn.ext
  intro i
  rw [normalPhi, Cn.mk_apply, PiLp.add_apply, normalKeepCLM_apply, normalEmbedLast_apply]
  split_ifs <;> ring

private theorem normalPhi_apply_last {n : ℕ} (i_last : Fin n)
    (hw : Cn n → Cn n → ℂ) (w z : Cn n) :
    normalPhi i_last hw w z i_last = hw w z := by
  simp [normalPhi]

private theorem hasFDerivAt_normalPhi {n : ℕ} (i_last : Fin n)
    {hw : Cn n → Cn n → ℂ} {w z : Cn n} (hf : DifferentiableAt ℂ (hw w) z) :
    HasFDerivAt (normalPhi i_last hw w)
      (normalKeepCLM i_last + (normalEmbedLast i_last).comp (fderiv ℂ (hw w) z)) z := by
  have heq : normalPhi i_last hw w =
      fun u => normalKeepCLM i_last u + normalEmbedLast i_last (hw w u) :=
    funext (normalPhi_eq i_last hw w)
  rw [heq]
  exact ((normalKeepCLM i_last).hasFDerivAt (x := z)).add
    ((normalEmbedLast i_last).hasFDerivAt.comp z hf.hasFDerivAt)

private noncomputable def normalBPhi {n : ℕ} (i_last : Fin n)
    (hw : Cn n → Cn n → ℂ) : Cn n →L[ℂ] Cn n :=
  fderiv ℂ (normalPhi i_last hw 0) 0

private theorem fderiv_complex_eq_dAt {n : ℕ} {f : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℂ f z) (ξ : Cn n) :
    fderiv ℂ f z ξ = dAt f z ξ := by
  rw [dAt_eq_dzDir]
  unfold dzDir
  have hreal : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  have h1 : fderiv ℝ f z ξ = fderiv ℂ f z ξ := by rw [hreal]; rfl
  have h2 : fderiv ℝ f z (Complex.I • ξ) = Complex.I * fderiv ℂ f z ξ := by
    rw [hreal]
    change fderiv ℂ f z (Complex.I • ξ) = _
    rw [map_smul, smul_eq_mul]
  rw [h1, h2]
  have hI : Complex.I * (Complex.I * fderiv ℂ f z ξ) = -fderiv ℂ f z ξ := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [hI]
  ring

private theorem clmInv_norm_pos_of_bijective {n : ℕ} (hn_pos : 0 < n)
    {B : Cn n →L[ℂ] Cn n} (hB : Function.Bijective B) :
    0 < ‖clmInv B‖ := by
  rw [norm_pos_iff]
  intro h0
  let idx₀ : Fin n := ⟨0, hn_pos⟩
  have he₀ : (Cn.e idx₀ : Cn n) ≠ 0 := by
    intro h
    have h1 : (Cn.e idx₀ : Cn n) idx₀ = (0 : Cn n) idx₀ :=
      congrArg (fun v : Cn n => v idx₀) h
    simp at h1
  have happ : B (clmInv B (Cn.e idx₀)) = Cn.e idx₀ := apply_clmInv hB (Cn.e idx₀)
  rw [h0, zero_apply, map_zero] at happ
  exact he₀ happ.symm

private def holMonFn {n : ℕ} (α : Fin n → ℕ) (z : Cn n) : ℂ :=
  ∏ k : Fin n, z k ^ α k

private theorem contDiff_holMonFn {n : ℕ} (α : Fin n → ℕ) :
    ContDiff ℂ ∞ (holMonFn α) := by
  unfold holMonFn
  have h : ∀ s : Finset (Fin n), ContDiff ℂ ∞ (fun z : Cn n => ∏ k ∈ s, z k ^ α k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contDiff_const
    | insert k s hk ih =>
      simp only [Finset.prod_insert hk]
      exact (((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).contDiff).pow (α k)).mul ih
  exact h Finset.univ

private theorem differentiable_holMonFn {n : ℕ} (α : Fin n → ℕ) :
    Differentiable ℂ (holMonFn α) :=
  (contDiff_holMonFn α).differentiable (by simp)

private theorem toFn_eq_sum_midxLe {n D : ℕ} {p : Poly (Fin n)}
    (hp_holo : p.IsHolomorphic) (hp_deg : p.totalDegree ≤ D) (z : Cn n) :
    p.toFn z = ∑ α ∈ midxLe (Fin n) D, Poly.zcoeff p α 0 * holMonFn α z := by
  rw [hp_holo.toFn_eq_sum_support z]
  have hinj : ∀ a ∈ midxLe (Fin n) D, ∀ b ∈ midxLe (Fin n) D,
      Poly.biIdx a 0 = Poly.biIdx b 0 → a = b := by
    intro a _ b _ hab
    ext k
    exact congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl k)) hab
  have hsub : p.support ⊆ (midxLe (Fin n) D).image (fun α => Poly.biIdx α 0) := by
    intro d hd
    let α : Fin n → ℕ := fun k => d (Sum.inl k)
    let β : Fin n → ℕ := fun k => d (Sum.inr k)
    have hd_surj : Poly.biIdx α β = d := Poly.biIdx_surj d
    have hne : Poly.zcoeff p α β ≠ 0 := by
      rw [Poly.zcoeff, hd_surj]
      exact MvPolynomial.mem_support_iff.mp hd
    have hβ : β = 0 := hp_holo α β hne
    have hd_eq : Poly.biIdx α 0 = d := by rw [← hβ, hd_surj]
    refine Finset.mem_image.mpr ⟨α, ?_, hd_eq⟩
    rw [mem_midxLe]
    have hle_deg : d.sum (fun _ e => e) ≤ D := (MvPolynomial.le_totalDegree hd).trans hp_deg
    have hsum_eq : midxAbs α = d.sum (fun _ e => e) := by
      rw [← hd_eq, Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
      simp [Poly.biIdx_inl, Poly.biIdx_inr, midxAbs]
    omega
  have h1 : (∑ d ∈ p.support, p.coeff d * ∏ i : Fin n, z i ^ d (Sum.inl i)) =
      ∑ d ∈ (midxLe (Fin n) D).image (fun α => Poly.biIdx α 0),
        p.coeff d * ∏ i : Fin n, z i ^ d (Sum.inl i) := by
    refine Finset.sum_subset hsub fun d _ hnot => ?_
    have h0 : p.coeff d = 0 := by
      by_contra hc
      exact hnot (MvPolynomial.mem_support_iff.mpr hc)
    rw [h0, zero_mul]
  rw [h1, Finset.sum_image hinj]
  rfl

private theorem fderiv_toFn_eq_sum_midxLe {n D : ℕ} {p : Poly (Fin n)}
    (hp_holo : p.IsHolomorphic) (hp_deg : p.totalDegree ≤ D) (z : Cn n) :
    fderiv ℂ p.toFn z =
      ∑ α ∈ midxLe (Fin n) D, Poly.zcoeff p α 0 • fderiv ℂ (holMonFn α) z := by
  have heq : p.toFn = fun u : Cn n =>
      ∑ α ∈ midxLe (Fin n) D, Poly.zcoeff p α 0 • holMonFn α u := by
    funext u
    simpa [smul_eq_mul] using toFn_eq_sum_midxLe hp_holo hp_deg u
  rw [heq]
  have hfd : HasFDerivAt
      (fun u : Cn n => ∑ α ∈ midxLe (Fin n) D, Poly.zcoeff p α 0 • holMonFn α u)
      (∑ α ∈ midxLe (Fin n) D, Poly.zcoeff p α 0 • fderiv ℂ (holMonFn α) z) z :=
    HasFDerivAt.fun_sum fun α _ =>
      ((differentiable_holMonFn α z).hasFDerivAt).const_smul (Poly.zcoeff p α 0)
  exact hfd.fderiv

private theorem exists_lipschitz_r {n q : ℕ} (S : thm34Setting n q)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_U₀ : Metric.closedBall (0 : Cn n) ρ₁ ⊆ S.U₀) :
    ∃ L_r : ℝ, 0 ≤ L_r ∧
      ∀ ⦃z₁ z₂ : Cn n⦄,
        z₁ ∈ Metric.closedBall (0 : Cn n) ρ₁ →
        z₂ ∈ Metric.closedBall (0 : Cn n) ρ₁ →
        |S.r z₁ - S.r z₂| ≤ L_r * ‖z₁ - z₂‖ := by
  have hfderiv_smooth : ContDiffOn ℝ ∞ (fderiv ℝ S.r) S.U₀ :=
    S.smooth_r.fderiv_of_isOpen S.isOpen_U₀ (by simp)
  have hcont : ContinuousOn (fun z : Cn n => ‖fderiv ℝ S.r z‖)
      (Metric.closedBall (0 : Cn n) ρ₁) :=
    (hfderiv_smooth.continuousOn.mono hρ₁_U₀).norm
  obtain ⟨L_r, hL_r⟩ :=
    (isCompact_closedBall (0 : Cn n) ρ₁).exists_bound_of_continuousOn hcont
  have hL_r_bound : ∀ z ∈ Metric.closedBall (0 : Cn n) ρ₁, ‖fderiv ℝ S.r z‖ ≤ L_r := by
    intro z hz
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hL_r z hz
  have hL_r_nn : 0 ≤ L_r :=
    (norm_nonneg _).trans (hL_r_bound 0 (Metric.mem_closedBall_self hρ₁.le))
  refine ⟨L_r, hL_r_nn, fun z₁ z₂ hz₁ hz₂ => ?_⟩
  have hdiff : ∀ z ∈ Metric.closedBall (0 : Cn n) ρ₁, DifferentiableAt ℝ S.r z := fun z hz =>
    (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds (hρ₁_U₀ hz))).differentiableAt (by simp)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := Metric.closedBall (0 : Cn n) ρ₁) hdiff hL_r_bound
    (convex_closedBall (0 : Cn n) ρ₁) hz₂ hz₁
  simpa [Real.norm_eq_abs] using hmvt

private theorem eq_zero_of_midxAbs_eq_zero {q : ℕ} {α : Fin q → ℕ} (h : midxAbs α = 0) :
    α = 0 := by
  ext j
  rw [Pi.zero_apply]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Nat.zero_le (α k)).mp h j (Finset.mem_univ j)

private noncomputable def normalJetPoly {q : ℕ} (N : ℕ) (f : Cn q → ℂ) : Poly (Fin q) :=
  ∑ α ∈ (midxLe (Fin q) (2 * N)).filter (fun α => 1 ≤ midxAbs α),
    MvPolynomial.C (wirt α 0 f 0 / (midxFact α : ℂ)) * Poly.zmono α 0

private def normalJetConst (q N : ℕ) (C_J : ℝ) : ℝ :=
  C_J * (∑ α ∈ (midxLe (Fin q) (2 * N)).filter (fun α => 1 ≤ midxAbs α),
    (2 : ℝ) ^ midxAbs α) + 1

private theorem normalJetConst_pos (q N : ℕ) {C_J : ℝ} (hC_J : 0 < C_J) :
    0 < normalJetConst q N C_J := by
  unfold normalJetConst
  have hsum : 0 ≤ ∑ α ∈ (midxLe (Fin q) (2 * N)).filter (fun α => 1 ≤ midxAbs α),
      (2 : ℝ) ^ midxAbs α :=
    Finset.sum_nonneg fun α _ => pow_nonneg (by norm_num) (midxAbs α)
  exact add_pos_of_nonneg_of_pos (mul_nonneg hC_J.le hsum) zero_lt_one

private theorem isHolomorphic_normalJetPoly {q : ℕ} (N : ℕ) (f : Cn q → ℂ) :
    Poly.IsHolomorphic (normalJetPoly N f) := by
  classical
  intro α' β' hne
  by_contra hβ'
  apply hne
  unfold normalJetPoly Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [MvPolynomial.coeff_C_mul]
  have hm := Poly.zcoeff_zmono α (0 : Fin q → ℕ) α' β'
  unfold Poly.zcoeff at hm
  have h0ne : (0 : Fin q → ℕ) ≠ β' := Ne.symm hβ'
  simp only [h0ne, and_false, ↓reduceIte] at hm
  rw [hm, mul_zero]

private theorem toFn_normalJetPoly_apply {q : ℕ} (N : ℕ) (f : Cn q → ℂ) (x : Cn q) :
    Poly.toFn (normalJetPoly N f) x =
      ∑ α ∈ (midxLe (Fin q) (2 * N)).filter (fun α => 1 ≤ midxAbs α),
        (wirt α 0 f 0 / (midxFact α : ℂ)) * ∏ j : Fin q, x j ^ α j := by
  unfold normalJetPoly Poly.toFn Poly.zeval
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, MvPolynomial.eval_C]
  congr 1
  have hm := Poly.zeval_mono α (0 : Fin q → ℕ) (fun j => x j)
  unfold Poly.zeval at hm
  simpa using hm

private theorem toFn_normalJetPoly_zero {q : ℕ} (N : ℕ) (f : Cn q → ℂ) :
    Poly.toFn (normalJetPoly N f) 0 = 0 := by
  rw [toFn_normalJetPoly_apply]
  refine Finset.sum_eq_zero fun α hα => ?_
  have hpos : 1 ≤ midxAbs α := (Finset.mem_filter.mp hα).2
  have hex : ∃ j : Fin q, α j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : midxAbs α = 0 := Finset.sum_eq_zero fun j _ => hall j
    omega
  obtain ⟨j, hj⟩ := hex
  have hprod : (∏ k : Fin q, (0 : Cn q) k ^ α k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
  rw [hprod, mul_zero]

private theorem wirt_normalJetPoly_zero {q : ℕ} (N : ℕ) (f : Cn q → ℂ)
    {α : Fin q → ℕ} (hα1 : 1 ≤ midxAbs α) (hαN : midxAbs α ≤ 2 * N) :
    wirt α 0 (Poly.toFn (normalJetPoly N f)) 0 = wirt α 0 f 0 := by
  classical
  rw [wirt_poly_toFn_zero]
  have hmem : α ∈ (midxLe (Fin q) (2 * N)).filter (fun μ => 1 ≤ midxAbs μ) :=
    Finset.mem_filter.mpr ⟨mem_midxLe.mpr hαN, hα1⟩
  have hzcoeff : Poly.zcoeff (normalJetPoly N f) α 0 =
      wirt α 0 f 0 / (midxFact α : ℂ) := by
    unfold normalJetPoly Poly.zcoeff
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
    · rw [MvPolynomial.coeff_C_mul]
      have hm := Poly.zcoeff_zmono α (0 : Fin q → ℕ) α 0
      unfold Poly.zcoeff at hm
      simp only [and_self, ↓reduceIte] at hm
      rw [hm, mul_one]
    · intro μ _ hμα
      rw [MvPolynomial.coeff_C_mul]
      have hm := Poly.zcoeff_zmono μ (0 : Fin q → ℕ) α 0
      unfold Poly.zcoeff at hm
      simp only [hμα, false_and, ↓reduceIte] at hm
      rw [hm, mul_zero]
    · intro hnot
      exact absurd hmem hnot
  have hfact0 : midxFact (0 : Fin q → ℕ) = 1 := by simp [midxFact]
  have hne : (midxFact α : ℂ) ≠ 0 := by exact_mod_cast (midxFact_pos α).ne'
  rw [hzcoeff, hfact0, Nat.cast_one, mul_one, mul_div_cancel₀ _ hne]

private theorem norm_normalJetPoly_and_fderiv_le {q : ℕ} (N : ℕ) {f : Cn q → ℂ}
    {C_J ρ θ : ℝ} (hC_J : 0 < C_J) (hρ : 0 < ρ)
    (hjet : ∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * N →
      ‖wirt α 0 f 0‖ ≤ C_J * ρ ^ ((2 * N : ℝ) + θ - (midxAbs α : ℝ))) :
    (∀ x ∈ Metric.ball (0 : Cn q) ρ,
      ‖Poly.toFn (normalJetPoly N f) x‖ ≤ normalJetConst q N C_J * ρ ^ ((2 * N : ℝ) + θ)) ∧
    (∀ x ∈ Metric.ball (0 : Cn q) ρ,
      ‖fderiv ℂ (Poly.toFn (normalJetPoly N f)) x‖ ≤
        normalJetConst q N C_J * ρ ^ ((2 * N : ℝ) + θ - 1)) := by
  let idxSet := (midxLe (Fin q) (2 * N)).filter (fun α => 1 ≤ midxAbs α)
  have hball_2ρ : ∀ y ∈ Metric.ball (0 : Cn q) (2 * ρ),
      ‖Poly.toFn (normalJetPoly N f) y‖ ≤ normalJetConst q N C_J * ρ ^ ((2 * N : ℝ) + θ) := by
    intro y hy
    have hy_le : ‖y‖ ≤ 2 * ρ := by
      have hlt : dist y 0 < 2 * ρ := Metric.mem_ball.mp hy
      simpa [dist_zero_right] using hlt.le
    rw [toFn_normalJetPoly_apply]
    have hterm : ∀ α ∈ idxSet,
        ‖(wirt α 0 f 0 / (midxFact α : ℂ)) * ∏ j : Fin q, y j ^ α j‖ ≤
          (C_J * (2 : ℝ) ^ midxAbs α) * ρ ^ ((2 * N : ℝ) + θ) := by
      intro α hα
      have hα_mem := Finset.mem_filter.mp hα
      have hαN : midxAbs α ≤ 2 * N := mem_midxLe.mp hα_mem.1
      have hα1 : 1 ≤ midxAbs α := hα_mem.2
      have hcoeff_le : ‖wirt α 0 f 0 / (midxFact α : ℂ)‖ ≤
          C_J * ρ ^ ((2 * N : ℝ) + θ - (midxAbs α : ℝ)) := by
        rw [norm_div, Complex.norm_natCast]
        have h1 : (1 : ℝ) ≤ (midxFact α : ℝ) := by exact_mod_cast midxFact_pos α
        exact (div_le_self (norm_nonneg _) h1).trans (hjet α hα1 hαN)
      have hprod_le : ‖∏ j : Fin q, y j ^ α j‖ ≤
          (2 : ℝ) ^ midxAbs α * ρ ^ (midxAbs α : ℝ) := by
        calc ‖∏ j : Fin q, y j ^ α j‖
            = ∏ j : Fin q, ‖y j‖ ^ α j := by simp [norm_prod]
          _ ≤ ∏ j : Fin q, (2 * ρ) ^ α j := by
              gcongr with j
              exact (PiLp.norm_apply_le y j).trans hy_le
          _ = (2 * ρ) ^ (∑ j : Fin q, α j) := Finset.prod_pow_eq_pow_sum Finset.univ α (2 * ρ)
          _ = (2 : ℝ) ^ midxAbs α * ρ ^ midxAbs α := by rw [ ← midxAbs, mul_pow]
          _ = (2 : ℝ) ^ midxAbs α * ρ ^ (midxAbs α : ℝ) := by rw [Real.rpow_natCast]
      rw [norm_mul]
      calc ‖wirt α 0 f 0 / (midxFact α : ℂ)‖ * ‖∏ j : Fin q, y j ^ α j‖
          ≤ (C_J * ρ ^ ((2 * N : ℝ) + θ - (midxAbs α : ℝ))) *
              ((2 : ℝ) ^ midxAbs α * ρ ^ (midxAbs α : ℝ)) :=
            mul_le_mul hcoeff_le hprod_le (norm_nonneg _)
              (mul_nonneg hC_J.le (Real.rpow_nonneg hρ.le _))
        _ = (C_J * (2 : ℝ) ^ midxAbs α) *
              (ρ ^ ((2 * N : ℝ) + θ - (midxAbs α : ℝ)) * ρ ^ (midxAbs α : ℝ)) := by ring
        _ = (C_J * (2 : ℝ) ^ midxAbs α) * ρ ^ ((2 * N : ℝ) + θ) := by
            rw [← Real.rpow_add hρ]
            congr 2
            ring
    calc ‖∑ α ∈ idxSet, (wirt α 0 f 0 / (midxFact α : ℂ)) * ∏ j : Fin q, y j ^ α j‖
        ≤ ∑ α ∈ idxSet, ‖(wirt α 0 f 0 / (midxFact α : ℂ)) * ∏ j : Fin q, y j ^ α j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ α ∈ idxSet, (C_J * (2 : ℝ) ^ midxAbs α) * ρ ^ ((2 * N : ℝ) + θ) :=
          Finset.sum_le_sum hterm
      _ = (C_J * ∑ α ∈ idxSet, (2 : ℝ) ^ midxAbs α) * ρ ^ ((2 * N : ℝ) + θ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ normalJetConst q N C_J * ρ ^ ((2 * N : ℝ) + θ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hρ.le _)
          unfold normalJetConst
          linarith
  refine ⟨fun x hx => hball_2ρ x (Metric.ball_subset_ball (by linarith) hx), ?_⟩
  intro x hx
  have hx_lt : dist x 0 < ρ := Metric.mem_ball.mp hx
  have hx_2ρ : x ∈ Metric.ball (0 : Cn q) (2 * ρ) :=
    Metric.ball_subset_ball (by linarith) hx
  have hT_diff : DifferentiableOn ℂ (Poly.toFn (normalJetPoly N f))
      (Metric.ball (0 : Cn q) (2 * ρ)) :=
    (isHolomorphic_normalJetPoly N f).differentiable_toFn.differentiableOn
  have hcauchy := Catlin.Cited.cauchyEstimates_fderiv_le_of_ball hT_diff hball_2ρ hx_2ρ
  have hdenom : ρ ≤ 2 * ρ - dist x 0 := by linarith
  have hnum_nn : 0 ≤ normalJetConst q N C_J * ρ ^ ((2 * N : ℝ) + θ) :=
    mul_nonneg (normalJetConst_pos q N hC_J).le (Real.rpow_nonneg hρ.le _)
  calc ‖fderiv ℂ (Poly.toFn (normalJetPoly N f)) x‖
      ≤ (normalJetConst q N C_J * ρ ^ ((2 * N : ℝ) + θ)) / (2 * ρ - dist x 0) := hcauchy
    _ ≤ (normalJetConst q N C_J * ρ ^ ((2 * N : ℝ) + θ)) / ρ :=
        div_le_div_of_nonneg_left hnum_nn hρ hdenom
    _ = normalJetConst q N C_J * (ρ ^ ((2 * N : ℝ) + θ) * ρ ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one, mul_div_assoc, div_eq_mul_inv]
    _ = normalJetConst q N C_J * ρ ^ ((2 * N : ℝ) + θ - 1) := by
        rw [← Real.rpow_add hρ]
        congr 2

private theorem mul_rpow_le_of_le_rpow_inv (N : ℕ) {C R θ ρ : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hθ : 0 < θ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρR : ρ ≤ (R / C) ^ (θ⁻¹)) :
    C * ρ ^ ((2 * N : ℝ) + θ) ≤ R := by
  have hexp : θ ≤ (2 * N : ℝ) + θ := by
    have hN : (0 : ℝ) ≤ (2 * N : ℝ) := mul_nonneg zero_le_two (Nat.cast_nonneg N)
    linarith
  have h1 : ρ ^ ((2 * N : ℝ) + θ) ≤ ρ ^ θ :=
    Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 hexp
  have hRC_pos : 0 < R / C := div_pos hR hC
  have h2 : ρ ^ θ ≤ ((R / C) ^ (θ⁻¹)) ^ θ :=
    Real.rpow_le_rpow hρ0.le hρR hθ.le
  have h3 : ((R / C) ^ (θ⁻¹)) ^ θ = R / C := by
    rw [← Real.rpow_mul hRC_pos.le, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  calc C * ρ ^ ((2 * N : ℝ) + θ)
      ≤ C * ρ ^ θ := mul_le_mul_of_nonneg_left h1 hC.le
    _ ≤ C * (R / C) := mul_le_mul_of_nonneg_left (h2.trans_eq h3) hC.le
    _ = R := mul_div_cancel₀ R hC.ne'

private theorem fderiv_normalCorrection_sub_le {n q : ℕ} (i_last : Fin n)
    {Φ Ψ : Cn n → Cn n} {z₀ : Cn n} {ρ ρ_5 ρ_7 M_Phi M_Ψ C_Ψ C_g : ℝ}
    (hρ_7_pos : 0 < ρ_7) (hM_Phi_nn : 0 ≤ M_Phi) (hM_Ψ_nn : 0 ≤ M_Ψ) (hC_Ψ_nn : 0 ≤ C_Ψ)
    (hΦ_diff : Differentiable ℂ Φ)
    (hΦ_norm : ∀ z ∈ Metric.ball (0 : Cn n) ρ_5, ‖fderiv ℂ Φ z‖ ≤ M_Phi)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.ball z₀ ρ_7))
    (hΨ_left : ∀ z ∈ Metric.ball (0 : Cn n) ρ_5, Ψ (Φ z) = z)
    (hΨ_norm : ∀ y ∈ Metric.ball z₀ ρ_7, ‖fderiv ℂ Ψ y‖ ≤ M_Ψ)
    (hΨ_lip : ∀ y₁ ∈ Metric.ball z₀ (ρ_7 / 2), ∀ y₂ ∈ Metric.ball z₀ (ρ_7 / 2),
      ‖fderiv ℂ Ψ y₁ - fderiv ℂ Ψ y₂‖ ≤ C_Ψ * ‖y₁ - y₂‖)
    {g : Cn q → Cn n} (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) ρ))
    (hg_maps : ∀ x ∈ Metric.ball (0 : Cn q) ρ, g x ∈ Metric.ball (0 : Cn n) ρ_5)
    (hdg : ∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖fderiv ℂ g x‖ ≤ C_g)
    {T : Cn q → ℂ} (hT_diff : Differentiable ℂ T)
    (hu₁ : ∀ x ∈ Metric.ball (0 : Cn q) ρ, Φ (g x) ∈ Metric.ball z₀ (ρ_7 / 2))
    (hu₂ : ∀ x ∈ Metric.ball (0 : Cn q) ρ,
      Φ (g x) - normalEmbedLast i_last (T x) ∈ Metric.ball z₀ (ρ_7 / 2))
    {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) ρ) :
    ‖fderiv ℂ (fun y => Ψ (Φ (g y) - normalEmbedLast i_last (T y))) x - fderiv ℂ g x‖ ≤
      C_Ψ * ‖T x‖ * M_Phi * C_g + M_Ψ * ‖fderiv ℂ T x‖ := by
  let u₁ : Cn q → Cn n := fun y => Φ (g y)
  let u₂ : Cn q → Cn n := fun y => Φ (g y) - normalEmbedLast i_last (T y)
  have hhalf_sub : Metric.ball z₀ (ρ_7 / 2) ⊆ Metric.ball z₀ ρ_7 :=
    Metric.ball_subset_ball (by linarith)
  have hgx_at : DifferentiableAt ℂ g x :=
    hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hu₁_fd : HasFDerivAt u₁ ((fderiv ℂ Φ (g x)).comp (fderiv ℂ g x)) x :=
    (hΦ_diff (g x)).hasFDerivAt.comp x hgx_at.hasFDerivAt
  have hET_fd : HasFDerivAt (fun y => normalEmbedLast i_last (T y))
      ((normalEmbedLast i_last).comp (fderiv ℂ T x)) x :=
    (normalEmbedLast i_last).hasFDerivAt.comp x (hT_diff x).hasFDerivAt
  have hu₂_fd : HasFDerivAt u₂
      ((fderiv ℂ Φ (g x)).comp (fderiv ℂ g x) -
        (normalEmbedLast i_last).comp (fderiv ℂ T x)) x :=
    hu₁_fd.sub hET_fd
  have hΨ_u₁ : DifferentiableAt ℂ Ψ (u₁ x) :=
    hΨ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hhalf_sub (hu₁ x hx)))
  have hΨ_u₂ : DifferentiableAt ℂ Ψ (u₂ x) :=
    hΨ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hhalf_sub (hu₂ x hx)))
  have hg'_fd : HasFDerivAt (fun y => Ψ (u₂ y))
      ((fderiv ℂ Ψ (u₂ x)).comp
        ((fderiv ℂ Φ (g x)).comp (fderiv ℂ g x) -
          (normalEmbedLast i_last).comp (fderiv ℂ T x))) x :=
    hΨ_u₂.hasFDerivAt.comp x hu₂_fd
  have hg_comp_fd : HasFDerivAt (fun y => Ψ (u₁ y))
      ((fderiv ℂ Ψ (u₁ x)).comp ((fderiv ℂ Φ (g x)).comp (fderiv ℂ g x))) x :=
    hΨ_u₁.hasFDerivAt.comp x hu₁_fd
  have hg_ev : (fun y => Ψ (u₁ y)) =ᶠ[𝓝 x] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact hΨ_left (g y) (hg_maps y hy)
  rw [← hg_ev.fderiv_eq, hg'_fd.fderiv, hg_comp_fd.fderiv]
  let A : Cn q →L[ℂ] Cn n := (fderiv ℂ Φ (g x)).comp (fderiv ℂ g x)
  let B : Cn q →L[ℂ] Cn n := (normalEmbedLast i_last).comp (fderiv ℂ T x)
  have hclm_eq :
      (fderiv ℂ Ψ (u₂ x)).comp (A - B) - (fderiv ℂ Ψ (u₁ x)).comp A =
        (fderiv ℂ Ψ (u₂ x) - fderiv ℂ Ψ (u₁ x)).comp A - (fderiv ℂ Ψ (u₂ x)).comp B := by
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel_nf
  rw [hclm_eq]
  have hu_diff : ‖u₂ x - u₁ x‖ = ‖T x‖ := by
    have hsub : u₂ x - u₁ x = -normalEmbedLast i_last (T x) := by
      dsimp [u₁, u₂]
      abel
    rw [hsub, norm_neg, normalEmbedLast_norm]
  have hlip_u : ‖fderiv ℂ Ψ (u₂ x) - fderiv ℂ Ψ (u₁ x)‖ ≤ C_Ψ * ‖T x‖ := by
    simpa [hu_diff] using hΨ_lip (u₂ x) (hu₂ x hx) (u₁ x) (hu₁ x hx)
  have hA_le : ‖A‖ ≤ M_Phi * C_g := by
    calc ‖A‖
        ≤ ‖fderiv ℂ Φ (g x)‖ * ‖fderiv ℂ g x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_Phi * C_g :=
          mul_le_mul (hΦ_norm (g x) (hg_maps x hx)) (hdg x hx) (norm_nonneg _) hM_Phi_nn
  have hB_le : ‖B‖ ≤ ‖fderiv ℂ T x‖ := by
    calc ‖B‖
        ≤ ‖normalEmbedLast i_last‖ * ‖fderiv ℂ T x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖fderiv ℂ T x‖ :=
          mul_le_mul_of_nonneg_right (normalEmbedLast_opNorm_le i_last) (norm_nonneg _)
      _ = ‖fderiv ℂ T x‖ := one_mul _
  have hterm1 : ‖(fderiv ℂ Ψ (u₂ x) - fderiv ℂ Ψ (u₁ x)).comp A‖ ≤
      C_Ψ * ‖T x‖ * M_Phi * C_g := by
    calc ‖(fderiv ℂ Ψ (u₂ x) - fderiv ℂ Ψ (u₁ x)).comp A‖
        ≤ ‖fderiv ℂ Ψ (u₂ x) - fderiv ℂ Ψ (u₁ x)‖ * ‖A‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C_Ψ * ‖T x‖) * (M_Phi * C_g) :=
          mul_le_mul hlip_u hA_le (norm_nonneg _) (mul_nonneg hC_Ψ_nn (norm_nonneg _))
      _ = C_Ψ * ‖T x‖ * M_Phi * C_g := by ring
  have hterm2 : ‖(fderiv ℂ Ψ (u₂ x)).comp B‖ ≤ M_Ψ * ‖fderiv ℂ T x‖ := by
    calc ‖(fderiv ℂ Ψ (u₂ x)).comp B‖
        ≤ ‖fderiv ℂ Ψ (u₂ x)‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_Ψ * ‖fderiv ℂ T x‖ :=
          mul_le_mul (hΨ_norm (u₂ x) (hhalf_sub (hu₂ x hx))) hB_le (norm_nonneg _) hM_Ψ_nn
  exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)

/-- [c87:aux:W6-normal-correction] Under `∂r(0) = c dz_n` (`c ≠ 0`), every polynomial map `g` of degree `< M` with small contact can be perturbed to a holomorphic `g'` annihilating jets of `h_w ∘ g'` up to order `2N`. -/
theorem normalCorrection {n q : ℕ} (S : thm34Setting n q)
    {c : ℂ} (hc : c ≠ 0)
    (hdr : ∀ ξ : Cn n, dAt (cplx S.r) 0 ξ = c * ξ ⟨n - 1, Nat.sub_lt S.n_pos Nat.one_pos⟩)
    {ρ_D C_D : ℝ}
    {h : Cn n → Poly (Fin n)}
    {F G :
      Cn n →
        Fin (((midxLe (Fin n) (2 * S.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card) →
          Poly (Fin n)}
    (hDecomp :
      let d_K : ℕ := ((midxLe (Fin n) (2 * S.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card
      let J : Cn n → Cn n → ℂ := fun w z =>
        Poly.toFn (wirtTaylorPoly (2 * S.K) (cplx S.r) w) (z - w)
      let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h w) z
      let Fw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (F w j) z
      let Gw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (G w j) z
      0 < ρ_D ∧ 0 < C_D ∧
      (∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D,
        Poly.IsHolomorphic (h w) ∧ (h w).totalDegree ≤ 2 * S.K ∧
        (∀ j : Fin d_K, Poly.IsHolomorphic (F w j) ∧ (F w j).totalDegree ≤ 2 * S.K - 1) ∧
        (∀ j : Fin d_K, Poly.IsHolomorphic (G w j) ∧ (G w j).totalDegree ≤ 2 * S.K - 1) ∧
        (∀ z : Cn n,
          J w z = ((S.r w + 2 * (hw w z).re + ‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ z : Cn n, ‖z - w‖ ≤ ρ_D → ‖cplx S.r z - J w z‖ ≤ C_D * ‖z - w‖ ^ (2 * S.K + 1)) ∧
        hw w w = 0 ∧ Fw w w = 0 ∧ Gw w w = 0 ∧
        (∀ ξ : Cn n, dAt (hw w) w ξ = dAt (cplx S.r) w ξ) ∧
        (∀ g : Cn q → Cn n,
          (∃ V : Set (Cn q), IsOpen V ∧ (0 : Cn q) ∈ V ∧ DifferentiableOn ℂ g V) →
          g 0 = w →
          (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.K →
            wirt α 0 (fun x => J w (g x)) 0 = wirt α 0 (fun x => hw w (g x)) 0) ∧
          (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
            midxAbs α + midxAbs β ≤ 2 * S.K →
            wirt α β (fun x => J w (g x)) 0 =
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Fw w (g x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Fw w (g x) j) 0) -
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Gw w (g x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Gw w (g x) j) 0)))) ∧
      (∀ α β : Fin n → ℕ,
        ContinuousOn (fun w => Poly.zcoeff (h w) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (F w j) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (G w j) α β) (Metric.closedBall (0 : Cn n) ρ_D)))
    (M : ℕ) {A' θ : ℝ} (hA' : 0 < A') (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h w) z
    ∃ C_N ρ_N : ℝ, 0 < C_N ∧ 0 < ρ_N ∧
      ∀ ρ ∈ Set.Ioc (0 : ℝ) ρ_N, ∀ g : Cn q → Cn n,
        (∃ p : Fin n → Poly (Fin q),
          (∀ i : Fin n, Poly.IsHolomorphic (p i) ∧ (p i).totalDegree < M) ∧
          ∀ x ∈ Metric.ball (0 : Cn q) ρ, g x = Cn.mk fun i => Poly.toFn (p i) x) →
        g 0 ∈ Metric.ball (0 : Cn n) ρ_N →
        (∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖fderiv ℂ g x‖ ≤ 3 * S.C₀) →
        (∀ x ∈ Metric.ball (0 : Cn q) ρ, |S.r (g x)| ≤ A' * ρ ^ ((2 * S.N : ℝ) + θ)) →
        let w : Cn n := g 0
        ∃ g' : Cn q → Cn n,
          DifferentiableOn ℂ g' (Metric.ball (0 : Cn q) ρ) ∧
          g' 0 = w ∧
          (∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖g' x - g x‖ ≤ C_N * ρ ^ ((2 * S.N : ℝ) + θ)) ∧
          (∀ x ∈ Metric.ball (0 : Cn q) ρ,
            ‖fderiv ℂ g' x - fderiv ℂ g x‖ ≤ C_N * ρ ^ ((2 * S.N : ℝ) + θ - 1)) ∧
          (∀ x ∈ Metric.ball (0 : Cn q) ρ, |S.r (g' x)| ≤ C_N * ρ ^ ((2 * S.N : ℝ) + θ)) ∧
          (∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S.N →
            wirt α 0 (fun x => hw w (g' x)) 0 = 0) := by
  intro hw
  have hρ_D : 0 < ρ_D := hDecomp.1
  have hDecomp_h : ∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D,
      Poly.IsHolomorphic (h w) ∧ (h w).totalDegree ≤ 2 * S.K ∧
      hw w w = 0 ∧ (∀ ξ : Cn n, dAt (hw w) w ξ = dAt (cplx S.r) w ξ) := by
    intro w hw_mem
    have hm := hDecomp.2.2.1 w hw_mem
    exact ⟨hm.1, hm.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1⟩
  have hh_cont : ∀ α β : Fin n → ℕ,
      ContinuousOn (fun w => Poly.zcoeff (h w) α β) (Metric.closedBall (0 : Cn n) ρ_D) :=
    hDecomp.2.2.2.1
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt S.n_pos Nat.one_pos⟩
  -- Step 1: Φ_w(z) := (z_1, …, z_{n-1}, h_w(z)); B_Φ := dΦ_0(0) is invertible since ∂_{z_n} h_0(0) = c ≠ 0.
  have step1 :
      (∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D, Differentiable ℂ (normalPhi i_last hw w)) ∧
      Function.Bijective (normalBPhi i_last hw) ∧
      0 < ‖clmInv (normalBPhi i_last hw)‖ := by
    have hΦ_diff : ∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D,
        Differentiable ℂ (normalPhi i_last hw w) := by
      intro w hw_mem z
      exact (hasFDerivAt_normalPhi i_last
        ((hDecomp_h w hw_mem).1.differentiable_toFn z)).differentiableAt
    have h0_mem : (0 : Cn n) ∈ Metric.closedBall (0 : Cn n) ρ_D :=
      Metric.mem_closedBall_self hρ_D.le
    obtain ⟨hh0_holo, _, _, hdAt0⟩ := hDecomp_h 0 h0_mem
    have hB_eq : normalBPhi i_last hw =
        normalKeepCLM i_last + (normalEmbedLast i_last).comp (fderiv ℂ (hw 0) 0) :=
      (hasFDerivAt_normalPhi i_last (hh0_holo.differentiable_toFn 0)).fderiv
    have hB_apply : ∀ (ξ : Cn n) (i : Fin n),
        normalBPhi i_last hw ξ i = if i = i_last then c * ξ i_last else ξ i := by
      intro ξ i
      rw [hB_eq, add_apply, ContinuousLinearMap.comp_apply,
        fderiv_complex_eq_dAt (hh0_holo.differentiable_toFn 0) ξ, hdAt0 ξ, hdr ξ,
        PiLp.add_apply, normalKeepCLM_apply, normalEmbedLast_apply]
      split_ifs <;> ring
    let B_inv : Cn n →L[ℂ] Cn n :=
      normalKeepCLM i_last +
        c⁻¹ • ((normalEmbedLast i_last).comp (EuclideanSpace.proj i_last : Cn n →L[ℂ] ℂ))
    have hB_inv_apply : ∀ (η : Cn n) (i : Fin n),
        B_inv η i = if i = i_last then c⁻¹ * η i_last else η i := by
      intro η i
      change (normalKeepCLM i_last η + c⁻¹ • normalEmbedLast i_last (η i_last)) i = _
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, normalKeepCLM_apply, normalEmbedLast_apply]
      split_ifs <;> ring
    have hleft : Function.LeftInverse B_inv (normalBPhi i_last hw) := by
      intro ξ
      apply Cn.ext
      intro i
      rw [hB_inv_apply]
      split_ifs with hi
      · subst hi
        rw [hB_apply]
        simp [inv_mul_cancel_left₀ hc]
      · rw [hB_apply]
        simp [hi]
    have hright : Function.RightInverse B_inv (normalBPhi i_last hw) := by
      intro η
      apply Cn.ext
      intro i
      rw [hB_apply]
      split_ifs with hi
      · subst hi
        rw [hB_inv_apply]
        simp [mul_inv_cancel_left₀ hc]
      · rw [hB_inv_apply]
        simp [hi]
    have hBij : Function.Bijective (normalBPhi i_last hw) := ⟨hleft.injective, hright.surjective⟩
    exact ⟨hΦ_diff, hBij, clmInv_norm_pos_of_bijective S.n_pos hBij⟩
  -- Step 2: ∃ ρ_5, ρ_6 > 0 with ‖dΦ_w(z) - B_Φ‖ ≤ (2 ‖B_Φ⁻¹‖)⁻¹ for |w| ≤ ρ_6, |z| < ρ_5.
  have step2 :
      ∃ ρ_5 ρ_6 : ℝ, 0 < ρ_5 ∧ 0 < ρ_6 ∧
        ρ_6 ≤ ρ_D ∧
        Metric.closedBall (0 : Cn n) ρ_5 ⊆ S.U₀ ∧
        ∀ w ∈ Metric.closedBall (0 : Cn n) ρ_6,
          ∀ z ∈ Metric.ball (0 : Cn n) ρ_5,
            ‖fderiv ℂ (normalPhi i_last hw w) z - normalBPhi i_last hw‖ ≤
              (2 * ‖clmInv (normalBPhi i_last hw)‖)⁻¹ := by
    let DPhi_model : Cn n × Cn n → (Cn n →L[ℂ] Cn n) := fun pz =>
      normalKeepCLM i_last +
        (normalEmbedLast i_last).comp
          (∑ α ∈ midxLe (Fin n) (2 * S.K),
            Poly.zcoeff (h pz.1) α 0 • fderiv ℂ (holMonFn α) pz.2)
    have hmodel_eq : ∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D, ∀ z : Cn n,
        fderiv ℂ (normalPhi i_last hw w) z = DPhi_model (w, z) := by
      intro w hw_mem z
      obtain ⟨hhw_holo, hhw_deg, _, _⟩ := hDecomp_h w hw_mem
      rw [(hasFDerivAt_normalPhi i_last (hhw_holo.differentiable_toFn z)).fderiv,
        fderiv_toFn_eq_sum_midxLe hhw_holo hhw_deg z]
    let S_prod : Set (Cn n × Cn n) := Metric.closedBall (0 : Cn n) ρ_D ×ˢ Set.univ
    have hcont_sum : ContinuousOn
        (fun pz : Cn n × Cn n =>
          ∑ α ∈ midxLe (Fin n) (2 * S.K),
            Poly.zcoeff (h pz.1) α 0 • fderiv ℂ (holMonFn α) pz.2) S_prod := by
      refine continuousOn_finsetSum _ fun α _ => ?_
      have hc1 : ContinuousOn (fun pz : Cn n × Cn n => Poly.zcoeff (h pz.1) α 0) S_prod :=
        (hh_cont α 0).comp continuousOn_fst fun _ hpz => hpz.1
      have hc2 : ContinuousOn (fun pz : Cn n × Cn n => fderiv ℂ (holMonFn α) pz.2) S_prod :=
        (((contDiff_holMonFn α).continuous_fderiv (by simp)).comp continuous_snd).continuousOn
      exact hc1.smul hc2
    have hcont_model : ContinuousOn DPhi_model S_prod := by
      have hcompL : Continuous (fun L : Cn n →L[ℂ] ℂ => (normalEmbedLast i_last).comp L) :=
        (ContinuousLinearMap.compL ℂ (Cn n) ℂ (Cn n) (normalEmbedLast i_last)).continuous
      exact continuousOn_const.add (hcompL.comp_continuousOn hcont_sum)
    have hnhds : S_prod ∈ 𝓝 ((0 : Cn n), (0 : Cn n)) := by
      refine Filter.mem_of_superset
        ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
          ⟨Metric.mem_ball_self hρ_D, Set.mem_univ _⟩) ?_
      exact Set.prod_mono Metric.ball_subset_closedBall Set.Subset.rfl
    have hcontAt : ContinuousAt DPhi_model (0, 0) := hcont_model.continuousAt hnhds
    have heps_pos : 0 < (2 * ‖clmInv (normalBPhi i_last hw)‖)⁻¹ :=
      inv_pos.mpr (mul_pos two_pos step1.2.2)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcontAt _ heps_pos
    obtain ⟨r_U, hr_U_pos, hr_U_sub⟩ := Metric.isOpen_iff.mp S.isOpen_U₀ 0 S.zero_mem_U₀
    let ρ_5 : ℝ := min (δ / 2) (r_U / 2)
    let ρ_6 : ℝ := min (δ / 2) ρ_D
    have hρ_5_pos : 0 < ρ_5 := lt_min (half_pos hδ_pos) (half_pos hr_U_pos)
    have hρ_6_pos : 0 < ρ_6 := lt_min (half_pos hδ_pos) hρ_D
    have hρ_6_le_D : ρ_6 ≤ ρ_D := min_le_right _ _
    have hρ_5_U₀ : Metric.closedBall (0 : Cn n) ρ_5 ⊆ S.U₀ := by
      refine Set.Subset.trans ?_ hr_U_sub
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ρ_5 ≤ r_U / 2 := min_le_right _ _
      linarith
    refine ⟨ρ_5, ρ_6, hρ_5_pos, hρ_6_pos, hρ_6_le_D, hρ_5_U₀, ?_⟩
    intro w hw_mem z hz_mem
    have hw_D : w ∈ Metric.closedBall (0 : Cn n) ρ_D :=
      Metric.closedBall_subset_closedBall hρ_6_le_D hw_mem
    have h0_D : (0 : Cn n) ∈ Metric.closedBall (0 : Cn n) ρ_D :=
      Metric.mem_closedBall_self hρ_D.le
    have hdist_lt : dist (w, z) ((0 : Cn n), (0 : Cn n)) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      have hw_le : dist w 0 ≤ ρ_6 := Metric.mem_closedBall.mp hw_mem
      have hz_lt : dist z 0 < ρ_5 := Metric.mem_ball.mp hz_mem
      have h6 : ρ_6 ≤ δ / 2 := min_le_left _ _
      have h5 : ρ_5 ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    have hlt := hδ hdist_lt
    have h00 : DPhi_model (0, 0) = normalBPhi i_last hw :=
      (hmodel_eq 0 h0_D 0).symm
    rw [dist_eq_norm, ← hmodel_eq w hw_D z, h00] at hlt
    exact hlt.le
  obtain ⟨ρ_5, ρ_6, hρ_5_pos, hρ_6_pos, hρ_6_le_D, hρ_5_U₀, hPert⟩ := step2
  let ρ_7 : ℝ := ρ_5 / (2 * ‖clmInv (normalBPhi i_last hw)‖)
  let Ψ : Cn n → Cn n → Cn n :=
    fun w => Function.invFunOn (normalPhi i_last hw w) (Metric.ball (0 : Cn n) ρ_5)
  let C_Ψ : ℝ := 16 * ρ_5 / ρ_7 ^ 2
  -- Step 3: Φ_w is injective on B(0, ρ_5); inverse Ψ_w on B(Φ_w(0), ρ_7) satisfies
  -- ‖dΨ_w‖ ≤ 2 ‖B_Φ⁻¹‖ and ‖dΨ_w(y₁) - dΨ_w(y₂)‖ ≤ C_Ψ ‖y₁ - y₂‖ on B(Φ_w(0), ρ_7 / 2).
  have step3 :
      0 < ρ_7 ∧ 0 < C_Ψ ∧
      ∀ w ∈ Metric.closedBall (0 : Cn n) ρ_6,
        let U_5 : Set (Cn n) := Metric.ball (0 : Cn n) ρ_5
        let V_7 : Set (Cn n) := Metric.ball (normalPhi i_last hw w 0) ρ_7
        let V_half : Set (Cn n) := Metric.ball (normalPhi i_last hw w 0) (ρ_7 / 2)
        Set.InjOn (normalPhi i_last hw w) U_5 ∧
        DifferentiableOn ℂ (Ψ w) V_7 ∧
        Set.MapsTo (Ψ w) V_7 U_5 ∧
        (∀ z ∈ U_5, Ψ w (normalPhi i_last hw w z) = z) ∧
        (∀ y ∈ V_7, normalPhi i_last hw w (Ψ w y) = y) ∧
        (∀ y ∈ V_7, ‖fderiv ℂ (Ψ w) y‖ ≤ 2 * ‖clmInv (normalBPhi i_last hw)‖) ∧
        (∀ y₁ ∈ V_7, ∀ y₂ ∈ V_7,
          ‖Ψ w y₁ - Ψ w y₂‖ ≤ 2 * ‖clmInv (normalBPhi i_last hw)‖ * ‖y₁ - y₂‖) ∧
        (∀ y₁ ∈ V_half, ∀ y₂ ∈ V_half,
          ‖fderiv ℂ (Ψ w) y₁ - fderiv ℂ (Ψ w) y₂‖ ≤ C_Ψ * ‖y₁ - y₂‖) := by
    have hρ_7_pos : 0 < ρ_7 := div_pos hρ_5_pos (mul_pos two_pos step1.2.2)
    have hC_Ψ_pos : 0 < C_Ψ :=
      div_pos (mul_pos (by norm_num) hρ_5_pos) (sq_pos_of_pos hρ_7_pos)
    refine ⟨hρ_7_pos, hC_Ψ_pos, ?_⟩
    intro w hw_mem
    have hw_D : w ∈ Metric.closedBall (0 : Cn n) ρ_D :=
      Metric.closedBall_subset_closedBall hρ_6_le_D hw_mem
    obtain ⟨hInj, _, _, _, hΨ_diff, _, hΨ_maps, _, hΨ_left, hΨ_right, _, _, _, hΨ_norm, _,
      hΨ_lip, _⟩ :=
      Catlin.Cited.quantitativeInverse_bijective step1.2.1
        (step1.1 w hw_D).differentiableOn (hPert w hw_mem)
    have hΨ_bound : ∀ y ∈ Metric.ball (normalPhi i_last hw w 0) ρ_7, ‖Ψ w y‖ ≤ ρ_5 := by
      intro y hy
      have hlt : dist (Ψ w y) 0 < ρ_5 := Metric.mem_ball.mp (hΨ_maps hy)
      simpa [dist_zero_right] using hlt.le
    refine ⟨hInj, hΨ_diff, hΨ_maps, hΨ_left, hΨ_right, hΨ_norm, hΨ_lip, ?_⟩
    intro y₁ hy₁ y₂ hy₂
    exact Catlin.Cited.cauchyEstimates_fderiv_lip_of_norm_le
      hρ_7_pos hΨ_diff hΨ_bound hy₁ hy₂
  have hC' : (1 : ℝ) ≤ 3 * S.C₀ := by linarith [S.one_le_C₀]
  obtain ⟨C_J, ρ_J, hC_J_pos, hρ_J_pos, hJet⟩ :=
    finiteJet S hDecomp M hC' hA' hθ
  obtain ⟨L_r, hL_r_nn, hL_r_lip⟩ := exists_lipschitz_r S hρ_5_pos hρ_5_U₀
  let M_Phi : ℝ := ‖normalBPhi i_last hw‖ + (2 * ‖clmInv (normalBPhi i_last hw)‖)⁻¹
  have hM_Phi_pos : 0 < M_Phi :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) (inv_pos.mpr (mul_pos two_pos step1.2.2))
  let C_T : ℝ := normalJetConst q S.N C_J
  have hC_T_pos : 0 < C_T := normalJetConst_pos q S.N hC_J_pos
  let C_7a : ℝ := 2 * ‖clmInv (normalBPhi i_last hw)‖ * C_T
  let C_7b : ℝ := C_Ψ * C_T * M_Phi * (3 * S.C₀) + 2 * ‖clmInv (normalBPhi i_last hw)‖ * C_T
  let C_8 : ℝ := A' + L_r * C_7a
  let C_N : ℝ := max C_7a (max C_7b C_8)
  have hC_7a_pos : 0 < C_7a := mul_pos (mul_pos two_pos step1.2.2) hC_T_pos
  have hC_N_pos : 0 < C_N := lt_of_lt_of_le hC_7a_pos (le_max_left _ _)
  let K_C₀ : ℝ := 1 + 3 * S.C₀
  have hK_C₀_pos : 0 < K_C₀ := by dsimp [K_C₀]; linarith [S.C₀_pos]
  let ρ_N : ℝ :=
    min 1 (min ρ_J (min ρ_6 (min (ρ_5 / (2 * K_C₀))
      (min (ρ_7 / (8 * M_Phi * K_C₀)) ((ρ_7 / (8 * C_T)) ^ (θ⁻¹))))))
  have hρ_N_pos : 0 < ρ_N := by
    refine lt_min zero_lt_one (lt_min hρ_J_pos (lt_min hρ_6_pos (lt_min ?_ (lt_min ?_ ?_))))
    · exact div_pos hρ_5_pos (mul_pos two_pos hK_C₀_pos)
    · exact div_pos step3.1 (mul_pos (mul_pos (by norm_num) hM_Phi_pos) hK_C₀_pos)
    · exact Real.rpow_pos_of_pos (div_pos step3.1 (mul_pos (by norm_num) hC_T_pos)) (θ⁻¹)
  refine ⟨C_N, ρ_N, hC_N_pos, hρ_N_pos, ?_⟩
  intro ρ hρ g hp_exists hw_ball hdg hrg w
  have hρN_le_1 : ρ_N ≤ 1 := min_le_left _ _
  have hρN_le_J : ρ_N ≤ ρ_J := (min_le_right _ _).trans (min_le_left _ _)
  have hρN_le_6 : ρ_N ≤ ρ_6 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρN_le_5 : ρ_N ≤ ρ_5 / (2 * K_C₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hρN_le_7M : ρ_N ≤ ρ_7 / (8 * M_Phi * K_C₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρN_le_7T : ρ_N ≤ (ρ_7 / (8 * C_T)) ^ (θ⁻¹) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let T : Cn q → ℂ := Poly.toFn (normalJetPoly S.N (fun x => hw w (g x)))
  -- Step 4: T(x) := ∑_{1 ≤ |α| ≤ 2N} ∂^α(h_w ∘ g)(0) x^α / α! satisfies
  -- |T| ≤ C_T ρ^{2N + θ} and ‖dT‖ ≤ C_T ρ^{2N + θ - 1} on B_ρ.
  have step4 :
      Differentiable ℂ T ∧
      T 0 = 0 ∧
      (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.N →
        wirt α 0 T 0 = wirt α 0 (fun x => hw w (g x)) 0) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ,
        ‖T x‖ ≤ C_T * ρ ^ ((2 * S.N : ℝ) + θ)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ,
        ‖fderiv ℂ T x‖ ≤ C_T * ρ ^ ((2 * S.N : ℝ) + θ - 1)) := by
    have hjet_hw : ∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.N →
        ‖wirt α 0 (fun x => hw w (g x)) 0‖ ≤
          C_J * ρ ^ ((2 * S.N : ℝ) + θ - (midxAbs α : ℝ)) :=
      (hJet ρ ⟨hρ.1, hρ.2.trans hρN_le_J⟩ g hp_exists
        (Metric.ball_subset_ball hρN_le_J hw_ball) hdg hrg).2.1
    obtain ⟨hT_norm, hT_fderiv⟩ :=
      norm_normalJetPoly_and_fderiv_le S.N hC_J_pos hρ.1 hjet_hw
    exact ⟨(isHolomorphic_normalJetPoly S.N _).differentiable_toFn,
      toFn_normalJetPoly_zero S.N _,
      fun α hα1 hαN => wirt_normalJetPoly_zero S.N _ hα1 hαN,
      hT_norm, hT_fderiv⟩
  let u₁ : Cn q → Cn n := fun x => normalPhi i_last hw w (g x)
  let u₂ : Cn q → Cn n := fun x => normalPhi i_last hw w (g x) - normalEmbedLast i_last (T x)
  let g' : Cn q → Cn n := fun x => Ψ w (u₂ x)
  -- Step 5: Φ_w(g(x)) and Φ_w(g(x)) - (0, T(x)) lie in B(Φ_w(0), ρ_7 / 2);
  -- g' := Ψ_w(Φ_w ∘ g - (0, T)) is holomorphic on B_ρ.
  have step5 :
      DifferentiableOn ℂ g (Metric.ball (0 : Cn q) ρ) ∧
      w ∈ Metric.closedBall (0 : Cn n) ρ_6 ∧
      w ∈ Metric.ball (0 : Cn n) ρ_5 ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ, g x ∈ Metric.ball (0 : Cn n) ρ_5) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ,
        u₁ x ∈ Metric.ball (normalPhi i_last hw w 0) (ρ_7 / 2)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ,
        u₂ x ∈ Metric.ball (normalPhi i_last hw w 0) (ρ_7 / 2)) ∧
      DifferentiableOn ℂ g' (Metric.ball (0 : Cn q) ρ) := by
    obtain ⟨p, hp_holo, hg_eq⟩ := hp_exists
    let g_poly : Cn q → Cn n := fun y => Cn.mk fun i => Poly.toFn (p i) y
    have hg_poly_diff : Differentiable ℂ g_poly := fun y =>
      differentiableAt_complex_cn_iff.mpr fun i => (hp_holo i).1.differentiable_toFn y
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) ρ) :=
      hg_poly_diff.differentiableOn.congr hg_eq
    have hw_lt : ‖w‖ < ρ_N := by simpa [w, Metric.mem_ball, dist_zero_right] using hw_ball
    have hw_6 : w ∈ Metric.closedBall (0 : Cn n) ρ_6 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hw_lt.le.trans hρN_le_6
    have hw_D : w ∈ Metric.closedBall (0 : Cn n) ρ_D :=
      Metric.closedBall_subset_closedBall hρ_6_le_D hw_6
    have hKC_ρN_le_5 : K_C₀ * ρ_N ≤ ρ_5 / 2 := by
      have h2K_pos : 0 < 2 * K_C₀ := mul_pos two_pos hK_C₀_pos
      calc K_C₀ * ρ_N
          ≤ K_C₀ * (ρ_5 / (2 * K_C₀)) := mul_le_mul_of_nonneg_left hρN_le_5 hK_C₀_pos.le
        _ = (2 * K_C₀) * (ρ_5 / (2 * K_C₀)) / 2 := by ring
        _ = ρ_5 / 2 := by rw [mul_div_cancel₀ ρ_5 h2K_pos.ne']
    have hw_5 : w ∈ Metric.ball (0 : Cn n) ρ_5 := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1_le_K : 1 ≤ K_C₀ := by dsimp [K_C₀]; linarith [S.C₀_pos]
      have hw_le_K : ‖w‖ ≤ K_C₀ * ρ_N := by
        calc ‖w‖ ≤ 1 * ρ_N := by linarith
          _ ≤ K_C₀ * ρ_N := mul_le_mul_of_nonneg_right h1_le_K hρ_N_pos.le
      linarith
    have hg_norm_le : ∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖g x‖ ≤ K_C₀ * ρ_N := by
      intro x hx
      have hmvt : ‖g x - g 0‖ ≤ 3 * S.C₀ * ‖x - 0‖ :=
        (convex_ball (0 : Cn q) ρ).norm_image_sub_le_of_norm_fderiv_le
          (𝕜 := ℂ)
          (fun y hy => hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hy))
          hdg (Metric.mem_ball_self hρ.1) hx
      have hx_le : ‖x‖ ≤ ρ_N := by
        have hx_lt : dist x 0 < ρ := Metric.mem_ball.mp hx
        have hx_ρ : ‖x‖ ≤ ρ := by simpa [dist_zero_right] using hx_lt.le
        exact hx_ρ.trans hρ.2
      have hsub_le : ‖g x - w‖ ≤ 3 * S.C₀ * ρ_N := by
        have h3C_nn : 0 ≤ 3 * S.C₀ := by linarith [S.C₀_pos]
        have hmvt' : ‖g x - w‖ ≤ 3 * S.C₀ * ‖x‖ := by simpa [w] using hmvt
        exact hmvt'.trans (mul_le_mul_of_nonneg_left hx_le h3C_nn)
      have htri : ‖g x‖ ≤ ‖g x - w‖ + ‖w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (g x - w) w
      have hsum : 3 * S.C₀ * ρ_N + ρ_N = K_C₀ * ρ_N := by dsimp [K_C₀]; ring
      linarith
    have hg_5 : ∀ x ∈ Metric.ball (0 : Cn q) ρ, g x ∈ Metric.ball (0 : Cn n) ρ_5 := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hg_norm_le x hx]
    have hΦ_fderiv_le : ∀ z ∈ Metric.ball (0 : Cn n) ρ_5,
        ‖fderiv ℂ (normalPhi i_last hw w) z‖ ≤ M_Phi := by
      intro z hz
      calc ‖fderiv ℂ (normalPhi i_last hw w) z‖
          = ‖normalBPhi i_last hw +
              (fderiv ℂ (normalPhi i_last hw w) z - normalBPhi i_last hw)‖ :=
            congrArg norm (by abel)
        _ ≤ ‖normalBPhi i_last hw‖ +
              ‖fderiv ℂ (normalPhi i_last hw w) z - normalBPhi i_last hw‖ :=
            norm_add_le _ _
        _ ≤ ‖normalBPhi i_last hw‖ + (2 * ‖clmInv (normalBPhi i_last hw)‖)⁻¹ :=
            add_le_add le_rfl (hPert w hw_6 z hz)
    have hΦ_sub_le : ∀ x ∈ Metric.ball (0 : Cn q) ρ,
        ‖normalPhi i_last hw w (g x) - normalPhi i_last hw w 0‖ ≤ ρ_7 / 8 := by
      intro x hx
      have hmvt : ‖normalPhi i_last hw w (g x) - normalPhi i_last hw w 0‖ ≤
          M_Phi * ‖g x - 0‖ :=
        (convex_ball (0 : Cn n) ρ_5).norm_image_sub_le_of_norm_fderiv_le
          (𝕜 := ℂ)
          (fun z _ => step1.1 w hw_D z)
          hΦ_fderiv_le (Metric.mem_ball_self hρ_5_pos) (hg_5 x hx)
      have h8MK_pos : 0 < 8 * M_Phi * K_C₀ :=
        mul_pos (mul_pos (by norm_num) hM_Phi_pos) hK_C₀_pos
      calc ‖normalPhi i_last hw w (g x) - normalPhi i_last hw w 0‖
          ≤ M_Phi * ‖g x‖ := by simpa using hmvt
        _ ≤ M_Phi * (K_C₀ * ρ_N) := mul_le_mul_of_nonneg_left (hg_norm_le x hx) hM_Phi_pos.le
        _ ≤ M_Phi * (K_C₀ * (ρ_7 / (8 * M_Phi * K_C₀))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hρN_le_7M hK_C₀_pos.le) hM_Phi_pos.le
        _ = (8 * M_Phi * K_C₀) * (ρ_7 / (8 * M_Phi * K_C₀)) / 8 := by ring
        _ = ρ_7 / 8 := by rw [mul_div_cancel₀ ρ_7 h8MK_pos.ne']
    have hT_le_7 : C_T * ρ ^ ((2 * S.N : ℝ) + θ) ≤ ρ_7 / 8 := by
      have hρ7_8_pos : 0 < ρ_7 / 8 := div_pos step3.1 (by norm_num)
      have hdiv_eq : (ρ_7 / 8) / C_T = ρ_7 / (8 * C_T) := by ring
      refine mul_rpow_le_of_le_rpow_inv S.N hC_T_pos hρ7_8_pos hθ.1 hρ.1
        (hρ.2.trans hρN_le_1) ?_
      rw [hdiv_eq]
      exact hρ.2.trans hρN_le_7T
    have hu₁_ball : ∀ x ∈ Metric.ball (0 : Cn q) ρ,
        u₁ x ∈ Metric.ball (normalPhi i_last hw w 0) (ρ_7 / 2) := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hΦ_sub_le x hx, step3.1]
    have hu₂_ball : ∀ x ∈ Metric.ball (0 : Cn q) ρ,
        u₂ x ∈ Metric.ball (normalPhi i_last hw w 0) (ρ_7 / 2) := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖u₂ x - normalPhi i_last hw w 0‖ ≤
          ‖normalPhi i_last hw w (g x) - normalPhi i_last hw w 0‖ + ‖T x‖ := by
        have hrew : u₂ x - normalPhi i_last hw w 0 =
            (normalPhi i_last hw w (g x) - normalPhi i_last hw w 0) -
              normalEmbedLast i_last (T x) := by
          dsimp [u₂]
          abel
        rw [hrew]
        exact (norm_sub_le _ _).trans_eq (by rw [normalEmbedLast_norm])
      have hTx : ‖T x‖ ≤ ρ_7 / 8 := (step4.2.2.2.1 x hx).trans hT_le_7
      linarith [hΦ_sub_le x hx, step3.1]
    have hu₂_diff : DifferentiableOn ℂ u₂ (Metric.ball (0 : Cn q) ρ) :=
      (((step1.1 w hw_D).differentiableOn).comp hg_diff (Set.mapsTo_univ _ _)).sub
        (((normalEmbedLast i_last).differentiable.comp step4.1).differentiableOn)
    have hu₂_maps : Set.MapsTo u₂ (Metric.ball (0 : Cn q) ρ)
        (Metric.ball (normalPhi i_last hw w 0) ρ_7) := fun x hx =>
      Metric.ball_subset_ball (half_lt_self step3.1).le (hu₂_ball x hx)
    have hg'_diff : DifferentiableOn ℂ g' (Metric.ball (0 : Cn q) ρ) :=
      (step3.2.2 w hw_6).2.1.comp hu₂_diff hu₂_maps
    exact ⟨hg_diff, hw_6, hw_5, hg_5, hu₁_ball, hu₂_ball, hg'_diff⟩
  -- Step 6: g'(0) = Ψ_w(Φ_w(w)) = w and h_w ∘ g' = (Φ_w ∘ g')_n = h_w ∘ g - T,
  -- whose derivatives of order ≤ 2N vanish at 0 (since h_w(w) = 0).
  have step6 :
      g' 0 = w ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ, hw w (g' x) = hw w (g x) - T x) ∧
      (∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S.N →
        wirt α 0 (fun x => hw w (g' x)) 0 = 0) := by
    have hΨw := step3.2.2 w step5.2.1
    have hg'0 : g' 0 = w := by
      change Ψ w (normalPhi i_last hw w (g 0) - normalEmbedLast i_last (T 0)) = w
      rw [step4.2.1, map_zero, sub_zero]
      exact hΨw.2.2.2.1 w step5.2.2.1
    have hhw_g' : ∀ x ∈ Metric.ball (0 : Cn q) ρ, hw w (g' x) = hw w (g x) - T x := by
      intro x hx
      have hu₂_V7 : u₂ x ∈ Metric.ball (normalPhi i_last hw w 0) ρ_7 :=
        Metric.ball_subset_ball (half_lt_self step3.1).le (step5.2.2.2.2.2.1 x hx)
      have hright := congrArg (fun v : Cn n => v i_last) (hΨw.2.2.2.2.1 (u₂ x) hu₂_V7)
      rw [normalPhi_apply_last] at hright
      have hu₂_last : u₂ x i_last = hw w (g x) - T x := by
        change (normalPhi i_last hw w (g x) - normalEmbedLast i_last (T x)) i_last = _
        rw [PiLp.sub_apply, normalPhi_apply_last, normalEmbedLast_apply]
        simp
      exact hright.trans hu₂_last
    refine ⟨hg'0, hhw_g', ?_⟩
    intro α hαN
    have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) ρ := Metric.mem_ball_self hρ.1
    have hcongr : wirt α 0 (fun x => hw w (g' x)) 0 =
        wirt α 0 (fun x => hw w (g x) - T x) 0 :=
      wirtDir_eqOn_of_isOpen Metric.isOpen_ball Cn.e α 0 hhw_g' h0_mem
    rw [hcongr]
    have hw_D : w ∈ Metric.closedBall (0 : Cn n) ρ_D :=
      Metric.closedBall_subset_closedBall hρ_6_le_D step5.2.1
    have hhwg_holo : DifferentiableOn ℂ (fun x => hw w (g x)) (Metric.ball (0 : Cn q) ρ) :=
      ((hDecomp_h w hw_D).1.differentiable_toFn.differentiableOn).comp
        step5.1 (Set.mapsTo_univ _ _)
    have hhwg_sm : ContDiffOn ℝ (midxAbs α + midxAbs (0 : Fin q → ℕ) : ℕ)
        (fun x => hw w (g x)) (Metric.ball (0 : Cn q) ρ) :=
      (hhwg_holo.contDiffOn_real Metric.isOpen_ball le_rfl).of_le (by simp)
    have hT_sm : ContDiffOn ℝ (midxAbs α + midxAbs (0 : Fin q → ℕ) : ℕ)
        T (Metric.ball (0 : Cn q) ρ) :=
      ((contDiff_poly_toFn _).of_le (by simp)).contDiffOn
    rw [wirt_sub hhwg_sm hT_sm Metric.isOpen_ball h0_mem]
    by_cases hα0 : midxAbs α = 0
    · have rfl_α : α = 0 := eq_zero_of_midxAbs_eq_zero hα0
      subst rfl_α
      simp only [wirt_zero]
      change hw w w - T 0 = 0
      rw [(hDecomp_h w hw_D).2.2.1, step4.2.1, sub_self]
    · have hα1 : 1 ≤ midxAbs α := Nat.one_le_iff_ne_zero.mpr hα0
      rw [step4.2.2.1 α hα1 hαN, sub_self]
  -- Step 7: |g' - g| ≤ 2 ‖B_Φ⁻¹‖ |T| ≤ C_N ρ^{2N + θ} and
  -- ‖dg' - dg‖ ≤ C_Ψ |T| ‖dΦ_w‖ (3 C₀) + 2 ‖B_Φ⁻¹‖ ‖dT‖ ≤ C_N ρ^{2N + θ - 1}.
  have step7 :
      (∀ x ∈ Metric.ball (0 : Cn q) ρ,
        ‖g' x - g x‖ ≤ 2 * ‖clmInv (normalBPhi i_last hw)‖ * ‖T x‖ ∧
        ‖g' x - g x‖ ≤ C_N * ρ ^ ((2 * S.N : ℝ) + θ)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) ρ,
        ‖fderiv ℂ g' x - fderiv ℂ g x‖ ≤ C_N * ρ ^ ((2 * S.N : ℝ) + θ - 1)) := by
    have hΨw := step3.2.2 w step5.2.1
    have hhalf_sub : Metric.ball (normalPhi i_last hw w 0) (ρ_7 / 2) ⊆
        Metric.ball (normalPhi i_last hw w 0) ρ_7 :=
      Metric.ball_subset_ball (half_lt_self step3.1).le
    have hC7a_le : C_7a ≤ C_N := le_max_left _ _
    have hC7b_le : C_7b ≤ C_N := (le_max_left _ _).trans (le_max_right _ _)
    refine ⟨?_, ?_⟩
    · intro x hx
      have hgx_eq : g x = Ψ w (u₁ x) := (hΨw.2.2.2.1 (g x) (step5.2.2.2.1 x hx)).symm
      have hu₁_V7 : u₁ x ∈ Metric.ball (normalPhi i_last hw w 0) ρ_7 :=
        hhalf_sub (step5.2.2.2.2.1 x hx)
      have hu₂_V7 : u₂ x ∈ Metric.ball (normalPhi i_last hw w 0) ρ_7 :=
        hhalf_sub (step5.2.2.2.2.2.1 x hx)
      have hlip := hΨw.2.2.2.2.2.2.1 (u₂ x) hu₂_V7 (u₁ x) hu₁_V7
      have hu_sub : ‖u₂ x - u₁ x‖ = ‖T x‖ := by
        have hrew : u₂ x - u₁ x = -normalEmbedLast i_last (T x) := by
          dsimp [u₁, u₂]
          abel
        rw [hrew, norm_neg, normalEmbedLast_norm]
      have h1 : ‖g' x - g x‖ ≤ 2 * ‖clmInv (normalBPhi i_last hw)‖ * ‖T x‖ := by
        rw [hgx_eq]
        simpa [g', hu_sub] using hlip
      have h2 : ‖g' x - g x‖ ≤ C_N * ρ ^ ((2 * S.N : ℝ) + θ) := by
        calc ‖g' x - g x‖
            ≤ 2 * ‖clmInv (normalBPhi i_last hw)‖ * ‖T x‖ := h1
          _ ≤ 2 * ‖clmInv (normalBPhi i_last hw)‖ * (C_T * ρ ^ ((2 * S.N : ℝ) + θ)) :=
              mul_le_mul_of_nonneg_left (step4.2.2.2.1 x hx)
                (mul_nonneg zero_le_two (norm_nonneg _))
          _ = C_7a * ρ ^ ((2 * S.N : ℝ) + θ) := by dsimp [C_7a]; ring
          _ ≤ C_N * ρ ^ ((2 * S.N : ℝ) + θ) :=
              mul_le_mul_of_nonneg_right hC7a_le (Real.rpow_nonneg hρ.1.le _)
      exact ⟨h1, h2⟩
    · intro x hx
      have hw_D : w ∈ Metric.closedBall (0 : Cn n) ρ_D :=
        Metric.closedBall_subset_closedBall hρ_6_le_D step5.2.1
      have hΦ_fderiv_le : ∀ z ∈ Metric.ball (0 : Cn n) ρ_5,
          ‖fderiv ℂ (normalPhi i_last hw w) z‖ ≤ M_Phi := by
        intro z hz
        calc ‖fderiv ℂ (normalPhi i_last hw w) z‖
            = ‖normalBPhi i_last hw +
                (fderiv ℂ (normalPhi i_last hw w) z - normalBPhi i_last hw)‖ :=
              congrArg norm (by abel)
          _ ≤ ‖normalBPhi i_last hw‖ +
                ‖fderiv ℂ (normalPhi i_last hw w) z - normalBPhi i_last hw‖ :=
              norm_add_le _ _
          _ ≤ ‖normalBPhi i_last hw‖ + (2 * ‖clmInv (normalBPhi i_last hw)‖)⁻¹ :=
              add_le_add le_rfl (hPert w step5.2.1 z hz)
      have hchain := fderiv_normalCorrection_sub_le i_last
        step3.1 hM_Phi_pos.le (mul_nonneg zero_le_two (norm_nonneg _)) step3.2.1.le
        (step1.1 w hw_D) hΦ_fderiv_le hΨw.2.1 hΨw.2.2.2.1 hΨw.2.2.2.2.2.1 hΨw.2.2.2.2.2.2.2
        step5.1 step5.2.2.2.1 hdg step4.1 step5.2.2.2.2.1 step5.2.2.2.2.2.1 hx
      have hrpow_le : ρ ^ ((2 * S.N : ℝ) + θ) ≤ ρ ^ ((2 * S.N : ℝ) + θ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hρ.1 (hρ.2.trans hρN_le_1) (by linarith)
      have hTx_le : ‖T x‖ ≤ C_T * ρ ^ ((2 * S.N : ℝ) + θ - 1) :=
        (step4.2.2.2.1 x hx).trans (mul_le_mul_of_nonneg_left hrpow_le hC_T_pos.le)
      have h3C0_nn : 0 ≤ 3 * S.C₀ := by linarith [S.C₀_pos]
      have hprod_nn : 0 ≤ C_Ψ * (M_Phi * (3 * S.C₀)) :=
        mul_nonneg step3.2.1.le (mul_nonneg hM_Phi_pos.le h3C0_nn)
      have ht1 : C_Ψ * ‖T x‖ * M_Phi * (3 * S.C₀) ≤
          (C_Ψ * C_T * M_Phi * (3 * S.C₀)) * ρ ^ ((2 * S.N : ℝ) + θ - 1) := by
        calc C_Ψ * ‖T x‖ * M_Phi * (3 * S.C₀)
            = (C_Ψ * (M_Phi * (3 * S.C₀))) * ‖T x‖ := by ring
          _ ≤ (C_Ψ * (M_Phi * (3 * S.C₀))) * (C_T * ρ ^ ((2 * S.N : ℝ) + θ - 1)) :=
              mul_le_mul_of_nonneg_left hTx_le hprod_nn
          _ = (C_Ψ * C_T * M_Phi * (3 * S.C₀)) * ρ ^ ((2 * S.N : ℝ) + θ - 1) := by ring
      have ht2 : 2 * ‖clmInv (normalBPhi i_last hw)‖ * ‖fderiv ℂ T x‖ ≤
          (2 * ‖clmInv (normalBPhi i_last hw)‖ * C_T) * ρ ^ ((2 * S.N : ℝ) + θ - 1) := by
        calc 2 * ‖clmInv (normalBPhi i_last hw)‖ * ‖fderiv ℂ T x‖
            ≤ 2 * ‖clmInv (normalBPhi i_last hw)‖ *
                (C_T * ρ ^ ((2 * S.N : ℝ) + θ - 1)) :=
              mul_le_mul_of_nonneg_left (step4.2.2.2.2 x hx)
                (mul_nonneg zero_le_two (norm_nonneg _))
          _ = (2 * ‖clmInv (normalBPhi i_last hw)‖ * C_T) * ρ ^ ((2 * S.N : ℝ) + θ - 1) := by
              ring
      calc ‖fderiv ℂ g' x - fderiv ℂ g x‖
          ≤ C_Ψ * ‖T x‖ * M_Phi * (3 * S.C₀) +
              2 * ‖clmInv (normalBPhi i_last hw)‖ * ‖fderiv ℂ T x‖ := hchain
        _ ≤ C_7b * ρ ^ ((2 * S.N : ℝ) + θ - 1) := by
            have hadd := add_le_add ht1 ht2
            refine hadd.trans_eq ?_
            dsimp [C_7b]
            ring
        _ ≤ C_N * ρ ^ ((2 * S.N : ℝ) + θ - 1) :=
            mul_le_mul_of_nonneg_right hC7b_le (Real.rpow_nonneg hρ.1.le _)
  -- Step 8: |r ∘ g'| ≤ |r ∘ g| + L_r |g' - g| ≤ C_N ρ^{2N + θ}.
  have step8 :
      ∀ x ∈ Metric.ball (0 : Cn q) ρ,
        |S.r (g' x)| ≤ C_N * ρ ^ ((2 * S.N : ℝ) + θ) := by
    have hΨw := step3.2.2 w step5.2.1
    have hC8_le : C_8 ≤ C_N := (le_max_right _ _).trans (le_max_right _ _)
    intro x hx
    have hgx_cb : g x ∈ Metric.closedBall (0 : Cn n) ρ_5 :=
      Metric.ball_subset_closedBall (step5.2.2.2.1 x hx)
    have hu₂_V7 : u₂ x ∈ Metric.ball (normalPhi i_last hw w 0) ρ_7 :=
      Metric.ball_subset_ball (half_lt_self step3.1).le (step5.2.2.2.2.2.1 x hx)
    have hg'x_cb : g' x ∈ Metric.closedBall (0 : Cn n) ρ_5 :=
      Metric.ball_subset_closedBall (hΨw.2.2.1 hu₂_V7)
    have hlip := hL_r_lip hg'x_cb hgx_cb
    have hdiff_7a : ‖g' x - g x‖ ≤ C_7a * ρ ^ ((2 * S.N : ℝ) + θ) := by
      calc ‖g' x - g x‖
          ≤ 2 * ‖clmInv (normalBPhi i_last hw)‖ * ‖T x‖ := (step7.1 x hx).1
        _ ≤ 2 * ‖clmInv (normalBPhi i_last hw)‖ * (C_T * ρ ^ ((2 * S.N : ℝ) + θ)) :=
            mul_le_mul_of_nonneg_left (step4.2.2.2.1 x hx)
              (mul_nonneg zero_le_two (norm_nonneg _))
        _ = C_7a * ρ ^ ((2 * S.N : ℝ) + θ) := by dsimp [C_7a]; ring
    have habs_tri : |S.r (g' x)| ≤ |S.r (g' x) - S.r (g x)| + |S.r (g x)| := by
      simpa using abs_add_le (S.r (g' x) - S.r (g x)) (S.r (g x))
    calc |S.r (g' x)|
        ≤ |S.r (g' x) - S.r (g x)| + |S.r (g x)| := habs_tri
      _ ≤ L_r * ‖g' x - g x‖ + A' * ρ ^ ((2 * S.N : ℝ) + θ) :=
          add_le_add hlip (hrg x hx)
      _ ≤ L_r * (C_7a * ρ ^ ((2 * S.N : ℝ) + θ)) + A' * ρ ^ ((2 * S.N : ℝ) + θ) :=
          add_le_add (mul_le_mul_of_nonneg_left hdiff_7a hL_r_nn) le_rfl
      _ = C_8 * ρ ^ ((2 * S.N : ℝ) + θ) := by dsimp [C_8]; ring
      _ ≤ C_N * ρ ^ ((2 * S.N : ℝ) + θ) :=
          mul_le_mul_of_nonneg_right hC8_le (Real.rpow_nonneg hρ.1.le _)
  exact ⟨g', step5.2.2.2.2.2.2, step6.1, fun x hx => (step7.1 x hx).2, step7.2, step8, step6.2.2⟩

end Catlin.C87.W6
