import Catlin.C87.W8a.Hq
import Catlin.C87.W5a.HqEigen
import Catlin.Cited.CourantFischer

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder

namespace Catlin.C87.W8

private theorem cplx_add {n : ℕ} (lam mu : Cn n → ℝ) :
    cplx (lam + mu) = cplx lam + cplx mu := by
  funext x
  simp [cplx]

private theorem cplx_real_smul {n : ℕ} (α : ℝ) (lam : Cn n → ℝ) :
    cplx (α • lam) = (α : ℂ) • cplx lam := by
  funext x
  simp [cplx, smul_eq_mul]

private theorem differentiableAt_dzbar_of_contDiffOn_two {n : ℕ} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {z : Cn n} (hz : z ∈ U) (b : Fin n) :
    DifferentiableAt ℝ (dzbar b f) z := by
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have h1 : DifferentiableAt ℝ (fun w => fderiv ℝ f w (Cn.e b)) z :=
    hdf.clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun w => fderiv ℝ f w (Complex.I • (Cn.e b : Cn n))) z :=
    hdf.clm_apply (differentiableAt_const _)
  exact (h1.add (h2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)

private theorem leviMatrixAt_add {n : ℕ} {lam mu : Cn n → ℝ} {z : Cn n}
    (hlam : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 lam U)
    (hmu : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 mu U)
    (L : Fin n → Cn n) :
    leviMatrixAt (lam + mu) L z = leviMatrixAt lam L z + leviMatrixAt mu L z := by
  obtain ⟨U₁, hU₁, hzU₁, hlam_cd⟩ := hlam
  obtain ⟨U₂, hU₂, hzU₂, hmu_cd⟩ := hmu
  let U : Set (Cn n) := U₁ ∩ U₂
  have hU : IsOpen U := hU₁.inter hU₂
  have hzU : z ∈ U := ⟨hzU₁, hzU₂⟩
  have hf : ContDiffOn ℝ 2 (cplx lam) U := hlam_cd.cplx.mono Set.inter_subset_left
  have hg : ContDiffOn ℝ 2 (cplx mu) U := hmu_cd.cplx.mono Set.inter_subset_right
  ext j k
  simp only [leviMatrixAt, Matrix.of_apply, Matrix.add_apply, leviAt_def]
  have hterm : ∀ a b : Fin n,
      dz a (dzbar b (cplx (lam + mu))) z =
        dz a (dzbar b (cplx lam)) z + dz a (dzbar b (cplx mu)) z := by
    intro a b
    have hdzbar_eq : dzbar b (cplx (lam + mu)) =ᶠ[nhds z]
        (dzbar b (cplx lam) + dzbar b (cplx mu)) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hzU, fun w hw => ?_⟩
      have hfw : DifferentiableAt ℝ (cplx lam) w :=
        (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hw)
      have hgw : DifferentiableAt ℝ (cplx mu) w :=
        (hg.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hw)
      rw [cplx_add, dzbar_add b hfw hgw]
      rfl
    rw [dz_congr_of_eventuallyEq hdzbar_eq a]
    exact dz_add a
      (differentiableAt_dzbar_of_contDiffOn_two hU hf hzU b)
      (differentiableAt_dzbar_of_contDiffOn_two hU hg hzU b)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hterm a b]
  ring

private theorem leviMatrixAt_smul {n : ℕ} (α : ℝ) (lam : Cn n → ℝ) (z : Cn n) (L : Fin n → Cn n) :
    leviMatrixAt (α • lam) L z = (α : ℂ) • leviMatrixAt lam L z := by
  ext j k
  simp only [leviMatrixAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, leviAt_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hdzbar : dzbar b (cplx (α • lam)) = (α : ℂ) • dzbar b (cplx lam) := by
    funext w
    rw [cplx_real_smul, Pi.smul_apply, dzbar_smul]
    rfl
  rw [hdzbar, dz_smul]
  ring

private theorem HqOfMatrix_add_matrix {n p q : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ)
    (c : FormFiber n p q) :
    HqOfMatrix (A₁ + A₂) c = HqOfMatrix A₁ c + HqOfMatrix A₂ c := by
  simp only [HqOfMatrix_eq_sum_QA, QA_add_matrix, Finset.sum_add_distrib]

private theorem HqOfMatrix_real_smul_matrix {n p q : ℕ} (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (c : FormFiber n p q) :
    HqOfMatrix ((α : ℂ) • A) c = α * HqOfMatrix A c := by
  simp only [HqOfMatrix_eq_sum_QA, QA_real_smul_matrix, ← Finset.mul_sum]

private theorem metricInnerAt_sum_left {n : ℕ} {ι : Type*} (G : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset ι) (f : ι → Cn n) (Y : Cn n) :
    metricInnerAt G (∑ i ∈ s, f i) Y = ∑ i ∈ s, metricInnerAt G (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, metricInnerAt_add_left, ih]

private theorem metricInnerAt_sum_right {n : ℕ} {ι : Type*} (G : Matrix (Fin n) (Fin n) ℂ)
    (X : Cn n) (s : Finset ι) (g : ι → Cn n) :
    metricInnerAt G X (∑ i ∈ s, g i) = ∑ i ∈ s, metricInnerAt G X (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, metricInnerAt_add_right, ih]

private theorem metricNormSqAt_basis_sum {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}
    (hL : IsOrthonormalAt G L) (c : Cn n) :
    metricNormSqAt G (∑ j : Fin n, c j • L j) = ‖c‖ ^ 2 := by
  unfold metricNormSqAt
  rw [metricInnerAt_sum_left]
  have hinner :
      (∑ j : Fin n, metricInnerAt G (c j • L j) (∑ l : Fin n, c l • L l)) =
        ∑ j : Fin n, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [metricInnerAt_smul_left, metricInnerAt_sum_right]
    have hl : (∑ l : Fin n, metricInnerAt G (L j) (c l • L l)) = conj (c j) := by
      rw [Finset.sum_eq_single j]
      · simp [metricInnerAt_smul_right, hL j j]
      · intro l _ hlj
        simp [metricInnerAt_smul_right, hL j l, hlj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [hl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hinner, ← Complex.ofReal_sum, Complex.ofReal_re, PiLp.norm_sq_eq_of_L2]

private theorem hessian_sum_left {n : ℕ} {ι : Type*} (f : Cn n → ℝ) (z : Cn n)
    (s : Finset ι) (v : ι → Cn n) (t : Cn n) :
    hessian f z (∑ i ∈ s, v i) t = ∑ i ∈ s, hessian f z (v i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hessian_add_left, ih]

private theorem hessian_sum_right {n : ℕ} {ι : Type*} (f : Cn n → ℝ) (z : Cn n)
    (v : Cn n) (s : Finset ι) (w : ι → Cn n) :
    hessian f z v (∑ i ∈ s, w i) = ∑ i ∈ s, hessian f z v (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hessian_add_right, ih]

private theorem hessianDiag_basis_sum {n : ℕ} (lam : Cn n → ℝ) (L : Fin n → Cn n) (z c : Cn n) :
    hessianDiag lam z (∑ j : Fin n, c j • L j) =
      (∑ j : Fin n, ∑ l : Fin n, leviMatrixAt lam L z j l * c j * conj (c l)).re := by
  change (hessian lam z (∑ j : Fin n, c j • L j) (∑ l : Fin n, c l • L l)).re = _
  congr 1
  rw [hessian_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hessian_smul_left, hessian_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hessian_smul_right]
  change c j * (conj (c l) * leviMatrixAt lam L z j l) =
    leviMatrixAt lam L z j l * c j * conj (c l)
  ring

/-- [c87:aux:W8-Hq-elementary] Linearity, nonnegative homogeneity, Hessian lower-bound transfer, and rank-one slice nonnegativity for `H_q`. -/
theorem HqElementary {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {z : Cn n} {lam mu : Cn n → ℝ}
    (hlam : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 lam U)
    (hmu : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 mu U)
    {α : ℝ} (hα : 0 ≤ α) :
    ((∀ (p : ℕ) (f : FormFiber n p q),
        Hq G (lam + mu) z f = Hq G lam z f + Hq G mu z f) ∧
      (∀ (p : ℕ) (f : FormFiber n p q),
        Hq G (α • lam) z f = α * Hq G lam z f)) ∧
    (∀ {C : ℝ}, 0 ≤ C →
      (∀ s : Cn n, -C * metricNormSqAt G s ≤ hessianDiag lam z s) →
        HqGe G q lam z (-(q : ℝ) * C)) ∧
    (∀ (v : Cn n) (c : MultiIdx n q → ℂ),
      0 ≤ QA (Matrix.of fun j k => v j * conj (v k)) c) := by
  have _ := hα
  refine ⟨⟨?_, ?_⟩, ?_, fun v c => QA_rankOne_nonneg v c⟩
  · intro p f
    change HqOfMatrix (leviMatrixAt (lam + mu) (canonicalFrame G) z)
        (frameCoeff (canonicalFrame G) f) =
      HqOfMatrix (leviMatrixAt lam (canonicalFrame G) z) (frameCoeff (canonicalFrame G) f) +
        HqOfMatrix (leviMatrixAt mu (canonicalFrame G) z) (frameCoeff (canonicalFrame G) f)
    rw [leviMatrixAt_add hlam hmu, HqOfMatrix_add_matrix]
  · intro p f
    change HqOfMatrix (leviMatrixAt (α • lam) (canonicalFrame G) z)
        (frameCoeff (canonicalFrame G) f) =
      α * HqOfMatrix (leviMatrixAt lam (canonicalFrame G) z) (frameCoeff (canonicalFrame G) f)
    rw [leviMatrixAt_smul, HqOfMatrix_real_smul_matrix]
  · intro C _ hbound
    have hL : IsOrthonormalAt G (canonicalFrame G) := isOrthonormalAt_canonicalFrame hG
    obtain ⟨U, hU, hzU, hlam_cd⟩ := hlam
    have hcplx : ContDiffAt ℝ 2 (cplx lam) z := hlam_cd.cplx.contDiffAt (hU.mem_nhds hzU)
    have hA : (leviMatrixAt lam (canonicalFrame G) z).IsHermitian :=
      isHermitian_leviMatrixAt (fun a b => dz_dzbar_comm hcplx b a) (canonicalFrame G)
    have hmq : -(q : ℝ) * C ≤ sumSmallestEig (leviMatrixAt lam (canonicalFrame G) z) q := by
      have hcf := Catlin.Cited.courantFischer_sumSmallestEig_via_map hA hqn
        (fun c : Cn n => ∑ j : Fin n, c j • canonicalFrame G j)
        (N := fun s => metricNormSqAt G s)
        (Q := fun s => hessianDiag lam z s)
        (metricNormSqAt_basis_sum hL)
        (hessianDiag_basis_sum lam (canonicalFrame G) z)
        (m := -C) hbound
      linarith
    rw [HqGe_iff_degZero hG]
    intro f
    have heig := (Catlin.C87.HqEigen (Nat.zero_le n) hq1 hqn hL ⟨U, hU, hzU, hlam_cd⟩).2.1.1 f
    calc -(q : ℝ) * C * fiberMetricNormSq G f
        ≤ sumSmallestEig (leviMatrixAt lam (canonicalFrame G) z) q * fiberMetricNormSq G f :=
          mul_le_mul_of_nonneg_right hmq (fiberMetricNormSq_nonneg hG f)
      _ ≤ Hq G lam z f := heig

end Catlin.C87.W8
