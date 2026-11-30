import Mathlib
import Catlin.Core.VectorField
import Catlin.Standard.Holomorphic.Leibniz

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C84.W3

private theorem vfield_coeff_differentiableAt {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {L : VField n} (hL : ContDiffOn ℝ 1 L U) {z : Cn n} (hz : z ∈ U) (k : Fin n) :
    DifferentiableAt ℝ (L.coeff k) z := by
  have hk : ContDiffOn ℝ 1 (fun w => (L w).ofLp k) U :=
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hL k
  exact (hk.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero

private theorem dz_differentiableAt_of_c2 {n : ℕ} {f : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) (j : Fin n) :
    DifferentiableAt ℝ (dz j f) z := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Cn.e j)) z :=
    hdf.clm_apply (differentiableAt_const _)
  have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Complex.I • (Cn.e j : Cn n))) z :=
    hdf.clm_apply (differentiableAt_const _)
  unfold dz dzDir
  exact (hd1.sub (hd2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)

private theorem apply_eq_zero_of_eqOn_zero {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (L : VField n) {g : Cn n → ℂ} (hg : ∀ w ∈ U, g w = 0) {z : Cn n} (hz : z ∈ U) :
    L.apply g z = 0 := by
  have heq : g =ᶠ[nhds z] fun _ => (0 : ℂ) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hg w hw
  rw [VField.apply_def]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [dz_congr_of_eventuallyEq heq k]
  simp [dz, dzDir]

private theorem applyBar_eq_zero_of_eqOn_zero {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (L : VField n) {g : Cn n → ℂ} (hg : ∀ w ∈ U, g w = 0) {z : Cn n} (hz : z ∈ U) :
    L.applyBar g z = 0 := by
  have heq : g =ᶠ[nhds z] fun _ => (0 : ℂ) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hg w hw
  rw [VField.applyBar_def]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [dzbar_congr_of_eventuallyEq heq k]
  simp [dzbar, dzbarDir]

private theorem zero_coeff {n : ℕ} (k : Fin n) : (0 : VField n).coeff k = fun _ => 0 := by
  funext u
  simp [VField.coeff]

/-- [c84:aux:W3-cartan] Cartan formula for tangential `(1,0)` vector fields: on an open set `U`
where a real `C^2` function `r` is annihilated by `C^1` `(1,0)` fields `L` and `M`,
`∂r([L, M̄]) = ∂∂̄r(L, M̄)`, `∂r([M̄, L]) = -∂∂̄r(L, M̄)`, `∂r([L, M]) = 0`, and `∂r([L̄, M̄]) = 0`. -/
theorem cartan {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {r : Cn n → ℝ} (hr : ContDiffOn ℝ 2 r U)
    {L M : VField n} (hL : ContDiffOn ℝ 1 L U) (hM : ContDiffOn ℝ 1 M U)
    (hLr : ∀ z ∈ U, L.apply (cplx r) z = 0)
    (hMr : ∀ z ∈ U, M.apply (cplx r) z = 0) :
    ∀ z ∈ U,
      CVField.d (cplx r) ((CVField.ofHol L).bracket (CVField.ofBar M)) z =
        CVField.ddbar (cplx r) (CVField.ofHol L) (CVField.ofBar M) z ∧
      CVField.d (cplx r) ((CVField.ofBar M).bracket (CVField.ofHol L)) z =
        -CVField.ddbar (cplx r) (CVField.ofHol L) (CVField.ofBar M) z ∧
      CVField.d (cplx r) ((CVField.ofHol L).bracket (CVField.ofHol M)) z = 0 ∧
      CVField.d (cplx r) ((CVField.ofBar L).bracket (CVField.ofBar M)) z = 0 := by
  intro z hz
  have hf2 : ContDiffAt ℝ 2 (cplx r) z := hr.cplx.contDiffAt (hU.mem_nhds hz)
  have step1 : ∀ j : Fin n,
      ((CVField.ofHol L).bracket (CVField.ofBar M)).coeff j z = -M.applyBar (L.coeff j) z := by
    intro j
    have hzero : (CVField.ofBar M).coeff j = fun _ => 0 := by
      funext w
      simp [CVField.coeff, CVField.ofBar]
    rw [CVField.bracket_coeff, hzero, CVField.apply_const, zero_sub, CVField.apply_ofBar]
    rfl
  have step2 :
      CVField.d (cplx r) ((CVField.ofHol L).bracket (CVField.ofBar M)) z =
        CVField.ddbar (cplx r) (CVField.ofHol L) (CVField.ofBar M) z := by
    have hd : CVField.d (cplx r) ((CVField.ofHol L).bracket (CVField.ofBar M)) z =
        -∑ j : Fin n, M.applyBar (L.coeff j) z * dz j (cplx r) z := by
      simp only [CVField.d, dAt_def]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : ((CVField.ofHol L).bracket (CVField.ofBar M)).hol z j =
          -M.applyBar (L.coeff j) z := step1 j
      rw [hj]
      ring
    have hML0 : (CVField.ofBar M).apply (L.apply (cplx r)) z = 0 := by
      rw [CVField.apply_ofBar]
      exact applyBar_eq_zero_of_eqOn_zero hU M hLr hz
    have hLeq : L.apply (cplx r) = fun w => ∑ j : Fin n, (L.coeff j * dz j (cplx r)) w := by
      funext w
      rfl
    have hLc_diff : ∀ j : Fin n, DifferentiableAt ℝ (L.coeff j) z :=
      vfield_coeff_differentiableAt hU hL hz
    have hdz_diff : ∀ j : Fin n, DifferentiableAt ℝ (dz j (cplx r)) z :=
      dz_differentiableAt_of_c2 hf2
    rw [hLeq, (CVField.ofBar M).apply_sum Finset.univ (fun j _ => (hLc_diff j).mul (hdz_diff j))]
      at hML0
    have hleib : (∑ j : Fin n, (CVField.ofBar M).apply (L.coeff j * dz j (cplx r)) z) =
        (∑ j : Fin n, M.applyBar (L.coeff j) z * dz j (cplx r) z) +
          ∑ j : Fin n, L.coeff j z * M.applyBar (dz j (cplx r)) z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [CVField.apply_ofBar]
      exact M.applyBar_mul (hLc_diff j) (hdz_diff j)
    rw [hleib] at hML0
    have hsum2 : (∑ j : Fin n, L.coeff j z * M.applyBar (dz j (cplx r)) z) =
        CVField.ddbar (cplx r) (CVField.ofHol L) (CVField.ofBar M) z := by
      rw [CVField.ddbar_ofHol_ofBar, leviAt_def]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [VField.applyBar_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← dz_dzbar_comm hf2 j k, VField.coeff_apply]
      ring
    rw [hd, neg_eq_of_add_eq_zero_right hML0, hsum2]
  have step3 :
      CVField.d (cplx r) ((CVField.ofHol L).bracket (CVField.ofHol M)) z = 0 := by
    have hbr_bar : ((CVField.ofHol L).bracket (CVField.ofHol M)).bar = 0 := by
      funext w
      apply Cn.ext
      intro k
      simp [CVField.bracket, zero_coeff]
    have hd_eq : CVField.d (cplx r) ((CVField.ofHol L).bracket (CVField.ofHol M)) z =
        ((CVField.ofHol L).bracket (CVField.ofHol M)).apply (cplx r) z := by
      have hbr : (CVField.ofHol L).bracket (CVField.ofHol M) =
          CVField.ofHol ((CVField.ofHol L).bracket (CVField.ofHol M)).hol := by
        ext <;> simp [hbr_bar]
      rw [hbr, CVField.d_ofHol, CVField.apply_ofHol]
    have hLdiff : ∀ k, DifferentiableAt ℝ ((CVField.ofHol L).coeff k) z ∧
        DifferentiableAt ℝ ((CVField.ofHol L).coeffBar k) z := by
      intro k
      refine ⟨vfield_coeff_differentiableAt hU hL hz k, ?_⟩
      have h0 : (CVField.ofHol L).coeffBar k = fun _ => 0 := by
        funext u; simp [CVField.coeffBar]
      rw [h0]
      exact differentiableAt_const 0
    have hMdiff : ∀ k, DifferentiableAt ℝ ((CVField.ofHol M).coeff k) z ∧
        DifferentiableAt ℝ ((CVField.ofHol M).coeffBar k) z := by
      intro k
      refine ⟨vfield_coeff_differentiableAt hU hM hz k, ?_⟩
      have h0 : (CVField.ofHol M).coeffBar k = fun _ => 0 := by
        funext u; simp [CVField.coeffBar]
      rw [h0]
      exact differentiableAt_const 0
    rw [hd_eq, CVField.bracket_apply hLdiff hMdiff hf2]
    simp only [CVField.apply_ofHol]
    rw [apply_eq_zero_of_eqOn_zero hU L hMr hz,
      apply_eq_zero_of_eqOn_zero hU M hLr hz, sub_self]
  have step4 :
      CVField.d (cplx r) ((CVField.ofBar M).bracket (CVField.ofHol L)) z =
        -CVField.ddbar (cplx r) (CVField.ofHol L) (CVField.ofBar M) z ∧
      CVField.d (cplx r) ((CVField.ofBar L).bracket (CVField.ofBar M)) z = 0 := by
    refine ⟨?_, ?_⟩
    · have hanti : CVField.d (cplx r) ((CVField.ofBar M).bracket (CVField.ofHol L)) z =
          -CVField.d (cplx r) ((CVField.ofHol L).bracket (CVField.ofBar M)) z := by
        simp only [CVField.d, dAt_def, CVField.bracket, VField.ofCoeff_apply]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hanti, step2]
    · simp [CVField.d, dAt_def, CVField.bracket, zero_coeff]
  exact ⟨step2, step4.1, step3, step4.2⟩

end Catlin.C84.W3
