import Catlin.C87.W5a.AdaptedFrame
import Catlin.C87.W5a.Hq
import Catlin.C87.W5b.FrameBracket
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

private lemma hessianFrame_dz_zero {n : ℕ} (b : Fin n) (z : Cn n) :
    dz b (fun _ : Cn n => (0 : ℂ)) z = 0 := by
  simp [dz, dzDir]

private lemma hessianFrame_bracket_hol {n : ℕ} (X Y : VField n) (z : Cn n) (a : Fin n) :
    ((CVField.ofHol X).bracket (CVField.ofBar Y)).hol z a = -(Y.applyBar (X.coeff a) z) := by
  have h0 : (0 : VField n).coeff a = fun _ => (0 : ℂ) := rfl
  simp only [CVField.bracket, VField.ofCoeff_apply, CVField.ofBar_hol, CVField.ofHol_hol, h0,
    CVField.apply_ofHol, CVField.apply_ofBar, VField.apply_def, hessianFrame_dz_zero, mul_zero,
    Finset.sum_const_zero, zero_sub]

private lemma differentiableAt_fderiv_apply_of_contDiffOn_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {z : E} (hz : z ∈ U)
    (v : E) :
    DifferentiableAt ℝ (fun w => fderiv ℝ f w v) z := by
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  exact hdf.clm_apply (differentiableAt_const v)

private lemma differentiableAt_dz_of_contDiffOn_two {n : ℕ} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {z : Cn n} (hz : z ∈ U) (a : Fin n) :
    DifferentiableAt ℝ (dz a f) z := by
  have h1 := differentiableAt_fderiv_apply_of_contDiffOn_two hU hf hz (Cn.e a)
  have h2 := differentiableAt_fderiv_apply_of_contDiffOn_two hU hf hz (Complex.I • (Cn.e a : Cn n))
  exact (h1.sub (h2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)

private lemma differentiableAt_dzbar_of_contDiffOn_two {n : ℕ} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {z : Cn n} (hz : z ∈ U) (b : Fin n) :
    DifferentiableAt ℝ (dzbar b f) z := by
  have h1 := differentiableAt_fderiv_apply_of_contDiffOn_two hU hf hz (Cn.e b)
  have h2 := differentiableAt_fderiv_apply_of_contDiffOn_two hU hf hz (Complex.I • (Cn.e b : Cn n))
  exact (h1.add (h2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)

private lemma differentiableAt_vfield_coeff {n : ℕ} {X : VField n} {U : Set (Cn n)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) {z : Cn n} (hz : z ∈ U) (a : Fin n) :
    DifferentiableAt ℝ (X.coeff a) z := by
  have hXz : DifferentiableAt ℝ X z :=
    (hX.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  exact ((EuclideanSpace.proj a : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp z hXz

private lemma fderiv_ofReal_comp {n : ℕ} {ψ : ℝ → ℝ} {lam : Cn n → ℝ} {z : Cn n}
    (hψ : DifferentiableAt ℝ ψ (lam z)) (hlam : DifferentiableAt ℝ lam z) (v : Cn n) :
    fderiv ℝ (fun y => (ψ (lam y) : ℂ)) z v =
      ((deriv ψ (lam z) : ℝ) : ℂ) * fderiv ℝ (cplx lam) z v := by
  have h1 : HasFDerivAt (fun y => ψ (lam y)) (deriv ψ (lam z) • fderiv ℝ lam z) z :=
    hψ.hasDerivAt.comp_hasFDerivAt z hlam.hasFDerivAt
  have h2 : HasFDerivAt (fun y => (ψ (lam y) : ℂ))
      ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (deriv ψ (lam z) • fderiv ℝ lam z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (cplx lam) ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (fderiv ℝ lam z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hlam.hasFDerivAt
  rw [h2.fderiv, h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  change ((deriv ψ (lam z) * fderiv ℝ lam z v : ℝ) : ℂ) =
    ((deriv ψ (lam z) : ℝ) : ℂ) * ((fderiv ℝ lam z v : ℝ) : ℂ)
  exact Complex.ofReal_mul _ _

private lemma dz_ofReal_comp {n : ℕ} {ψ : ℝ → ℝ} {lam : Cn n → ℝ} {z : Cn n}
    (hψ : DifferentiableAt ℝ ψ (lam z)) (hlam : DifferentiableAt ℝ lam z) (a : Fin n) :
    dz a (fun y => (ψ (lam y) : ℂ)) z =
      ((deriv ψ (lam z) : ℝ) : ℂ) * dz a (cplx lam) z := by
  simp only [dz, dzDir, fderiv_ofReal_comp hψ hlam]
  ring

private lemma dzbar_ofReal_comp {n : ℕ} {ψ : ℝ → ℝ} {lam : Cn n → ℝ} {z : Cn n}
    (hψ : DifferentiableAt ℝ ψ (lam z)) (hlam : DifferentiableAt ℝ lam z) (b : Fin n) :
    dzbar b (fun y => (ψ (lam y) : ℂ)) z =
      ((deriv ψ (lam z) : ℝ) : ℂ) * dzbar b (cplx lam) z := by
  simp only [dzbar, dzbarDir, fderiv_ofReal_comp hψ hlam]
  ring

/-- [pde:lem:hessian-frame] Complex Hessian identity `∂∂̄f(L, M̄) = M̄(Lf) + ∂f([L, M̄])`, adapted-frame expansion `f_{j k̄} = L̄_k(L_j f) + ∑_m α^m_{jk} L_m f`, and composition chain rule for `θ ∘ λ` and `H_q(θ ∘ λ)(u)`. -/
theorem hessianFrame {n : ℕ} {S : Setting n} {W : Set (Cn n)} {L : Fin n → VField n}
    (hL : AdaptedFrame S W L) {U : Set (Cn n)} (hU_open : IsOpen U) (hUW : U ⊆ W) :
    let α : Fin n → Fin n → Fin n → Cn n → ℂ := fun j k m z =>
      ∑ a : Fin n,
        dualCoframeMatrix L z m a *
          ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z a
    (∀ {f : Cn n → ℂ}, ContDiffOn ℝ 2 f U →
      ∀ {X Y : VField n}, ContDiffOn ℝ 1 X U → ContDiffOn ℝ 1 Y U →
        ∀ z ∈ U,
          CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) z =
            Y.applyBar (X.apply f) z +
              CVField.d f ((CVField.ofHol X).bracket (CVField.ofBar Y)) z) ∧
    (∀ {f : Cn n → ℂ}, ContDiffOn ℝ 2 f U →
      ∀ j k : Fin n, ∀ z ∈ U,
        leviAt f z (L j z) (L k z) =
          (L k).applyBar ((L j).apply f) z + ∑ m : Fin n, α j k m z * (L m).apply f z) ∧
    (∀ {lam : Cn n → ℝ} {θ : ℝ → ℝ}, ContDiffOn ℝ 2 lam U → ContDiff ℝ 2 θ →
      let θ' : ℝ → ℝ := deriv θ
      let θ'' : ℝ → ℝ := deriv (deriv θ)
      (∀ j k : Fin n, ∀ z ∈ U,
        leviMatrixInFrame (θ ∘ lam) L z j k =
          (θ' (lam z) : ℂ) * leviMatrixInFrame lam L z j k +
            (θ'' (lam z) : ℂ) *
              (L j).apply (cplx lam) z * conj ((L k).apply (cplx lam) z)) ∧
      (∀ {p q : ℕ} (u : PQForm n p q), ∀ z ∈ U,
        HqForm (θ ∘ lam) L u z =
          θ' (lam z) * HqForm lam L u z +
            θ'' (lam z) *
              ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
                ‖∑ j : Fin n,
                  (L j).apply (cplx lam) z * formFrameCoeffPrependBar L u I j K z‖ ^ 2)) := by
  intro α
  have step1 : ∀ {f : Cn n → ℂ}, ContDiffOn ℝ 2 f U →
      ∀ {X Y : VField n}, ContDiffOn ℝ 1 X U → ContDiffOn ℝ 1 Y U →
        ∀ z ∈ U,
          Y.applyBar (X.apply f) z =
            ∑ a : Fin n, Y.applyBar (X.coeff a) z * dz a f z +
              CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) z := by
    intro f hf X Y hX _ z hz
    have hf_at : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU_open.mem_nhds hz)
    have hXa : ∀ a : Fin n, DifferentiableAt ℝ (X.coeff a) z :=
      differentiableAt_vfield_coeff hU_open hX hz
    have hdza : ∀ a : Fin n, DifferentiableAt ℝ (dz a f) z :=
      differentiableAt_dz_of_contDiffOn_two hU_open hf hz
    have hprod : ∀ b : Fin n,
        dzbar b (X.apply f) z =
          ∑ a : Fin n, (dzbar b (X.coeff a) z * dz a f z + X z a * dz a (dzbar b f) z) := by
      intro b
      have hsum : X.apply f = fun w => ∑ a : Fin n, X.coeff a w * dz a f w := rfl
      rw [hsum, dzbar_finset_sum (F := fun a w => X.coeff a w * dz a f w)
        Finset.univ (fun a _ => (hXa a).mul (hdza a)) b]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dzbar_mul (hXa a) (hdza a) b, VField.coeff_apply, dz_dzbar_comm hf_at a b]
    simp only [VField.applyBar_def, hprod]
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    simp only [CVField.ddbar_ofHol_ofBar, leviAt_def]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have step2 : ∀ (f : Cn n → ℂ) (X Y : VField n) (z : Cn n),
      CVField.d f ((CVField.ofHol X).bracket (CVField.ofBar Y)) z =
        -(∑ a : Fin n, Y.applyBar (X.coeff a) z * dz a f z) := by
    intro f X Y z
    simp only [CVField.d, dAt_def, hessianFrame_bracket_hol, mul_neg, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have step3 :
      (∀ {f : Cn n → ℂ}, ContDiffOn ℝ 2 f U →
        ∀ {X Y : VField n}, ContDiffOn ℝ 1 X U → ContDiffOn ℝ 1 Y U →
          ∀ z ∈ U,
            CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) z =
              Y.applyBar (X.apply f) z +
                CVField.d f ((CVField.ofHol X).bracket (CVField.ofBar Y)) z) ∧
      (∀ {f : Cn n → ℂ}, ContDiffOn ℝ 2 f U →
        ∀ j k : Fin n, ∀ z ∈ U,
          leviAt f z (L j z) (L k z) =
            (L k).applyBar ((L j).apply f) z + ∑ m : Fin n, α j k m z * (L m).apply f z) := by
    have h1 : ∀ {f : Cn n → ℂ}, ContDiffOn ℝ 2 f U →
        ∀ {X Y : VField n}, ContDiffOn ℝ 1 X U → ContDiffOn ℝ 1 Y U →
          ∀ z ∈ U,
            CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) z =
              Y.applyBar (X.apply f) z +
                CVField.d f ((CVField.ofHol X).bracket (CVField.ofBar Y)) z := by
      intro f hf X Y hX hY z hz
      have hs1 := step1 hf hX hY z hz
      have hs2 := step2 f X Y z
      linear_combination -hs1 - hs2
    refine ⟨h1, ?_⟩
    intro f hf j k z hz
    have hLj : ContDiffOn ℝ 1 (L j) U :=
      ((hL.smooth_L j).mono hUW).of_le (by simp)
    have hLk : ContDiffOn ℝ 1 (L k) U :=
      ((hL.smooth_L k).mono hUW).of_le (by simp)
    have hmain := h1 hf hLj hLk z hz
    rw [CVField.ddbar_ofHol_ofBar] at hmain
    rw [hmain]
    congr 1
    have hbr := (frameBracket hL).2 j k z (hUW hz)
    have hhol : ∀ a : Fin n,
        ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z a =
          ∑ m : Fin n, α j k m z * L m z a := fun a => by
      simpa [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun v : Cn n => v a) hbr.1
    simp only [CVField.d, dAt_def]
    simp_rw [hhol, Finset.mul_sum, VField.apply_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by ring
  have step4 :
      ∀ {lam : Cn n → ℝ} {θ : ℝ → ℝ}, ContDiffOn ℝ 2 lam U → ContDiff ℝ 2 θ →
        let θ' : ℝ → ℝ := deriv θ
        let θ'' : ℝ → ℝ := deriv (deriv θ)
        ∀ j k : Fin n, ∀ z ∈ U,
          leviMatrixInFrame (θ ∘ lam) L z j k =
            (θ' (lam z) : ℂ) * leviMatrixInFrame lam L z j k +
              (θ'' (lam z) : ℂ) *
                (L j).apply (cplx lam) z * conj ((L k).apply (cplx lam) z) := by
    intro lam θ hlam hθ θ' θ'' j k z hz
    have hcplx_lam : ContDiffOn ℝ 2 (cplx lam) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hlam
    have hlam_diff : ∀ y ∈ U, DifferentiableAt ℝ lam y := fun y hy =>
      (hlam.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hy)
    have hθ_diff : Differentiable ℝ θ := hθ.differentiable (by norm_num)
    have hθ'_diff : Differentiable ℝ θ' := hθ.differentiable_deriv_two
    have hcomp_deriv : ∀ a b : Fin n,
        dz a (dzbar b (cplx (θ ∘ lam))) z =
          (θ' (lam z) : ℂ) * dz a (dzbar b (cplx lam)) z +
            (θ'' (lam z) : ℂ) * dz a (cplx lam) z * conj (dz b (cplx lam) z) := by
      intro a b
      have hev : dzbar b (cplx (θ ∘ lam)) =ᶠ[nhds z]
          fun y => (θ' (lam y) : ℂ) * dzbar b (cplx lam) y := by
        filter_upwards [hU_open.mem_nhds hz] with y hy
        exact dzbar_ofReal_comp hθ_diff.differentiableAt (hlam_diff y hy) b
      rw [dz_congr_of_eventuallyEq hev a]
      have h1 : DifferentiableAt ℝ (fun y => (θ' (lam y) : ℂ)) z :=
        Complex.ofRealCLM.differentiableAt.comp z (hθ'_diff.differentiableAt.comp z (hlam_diff z hz))
      have h2 : DifferentiableAt ℝ (dzbar b (cplx lam)) z :=
        differentiableAt_dzbar_of_contDiffOn_two hU_open hcplx_lam hz b
      rw [dz_mul h1 h2 a, dz_ofReal_comp hθ'_diff.differentiableAt (hlam_diff z hz) a,
        dzbar_cplx b lam z]
      ring
    simp only [leviMatrixInFrame, leviMatrixAt, Matrix.of_apply, leviAt_def, VField.apply_def,
      hcomp_deriv]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have step5 :
      ∀ {lam : Cn n → ℝ} {θ : ℝ → ℝ}, ContDiffOn ℝ 2 lam U → ContDiff ℝ 2 θ →
        let θ' : ℝ → ℝ := deriv θ
        let θ'' : ℝ → ℝ := deriv (deriv θ)
        ∀ {p q : ℕ} (u : PQForm n p q), ∀ z ∈ U,
          HqForm (θ ∘ lam) L u z =
            θ' (lam z) * HqForm lam L u z +
              θ'' (lam z) *
                ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
                  ‖∑ j : Fin n,
                    (L j).apply (cplx lam) z * formFrameCoeffPrependBar L u I j K z‖ ^ 2 := by
    intro lam θ hlam hθ θ' θ'' p q u z hz
    have hmat := fun j k => step4 hlam hθ j k z hz
    change (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        leviMatrixInFrame (θ ∘ lam) L z j k * formFrameCoeffPrependBar L u I j K z *
          conj (formFrameCoeffPrependBar L u I k K z)).re =
      θ' (lam z) * (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
          leviMatrixInFrame lam L z j k * formFrameCoeffPrependBar L u I j K z *
            conj (formFrameCoeffPrependBar L u I k K z)).re +
        θ'' (lam z) * ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          ‖∑ j : Fin n, (L j).apply (cplx lam) z * formFrameCoeffPrependBar L u I j K z‖ ^ 2
    simp_rw [hmat, add_mul, Finset.sum_add_distrib]
    rw [Complex.add_re]
    congr 1
    · have hlhs : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
          (θ' (lam z) : ℂ) * leviMatrixInFrame lam L z j k * formFrameCoeffPrependBar L u I j K z *
            conj (formFrameCoeffPrependBar L u I k K z)) =
          (θ' (lam z) : ℂ) * (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
            leviMatrixInFrame lam L z j k * formFrameCoeffPrependBar L u I j K z *
              conj (formFrameCoeffPrependBar L u I k K z)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hlhs, Complex.re_ofReal_mul]
    · have hlhs : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
          (θ'' (lam z) : ℂ) * (L j).apply (cplx lam) z * conj ((L k).apply (cplx lam) z) *
            formFrameCoeffPrependBar L u I j K z * conj (formFrameCoeffPrependBar L u I k K z)) =
          ((θ'' (lam z) * ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
            ‖∑ j : Fin n, (L j).apply (cplx lam) z * formFrameCoeffPrependBar L u I j K z‖ ^ 2 : ℝ) : ℂ) := by
        have hIK : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
            (∑ j : Fin n, ∑ k : Fin n,
              (θ'' (lam z) : ℂ) * (L j).apply (cplx lam) z * conj ((L k).apply (cplx lam) z) *
                formFrameCoeffPrependBar L u I j K z * conj (formFrameCoeffPrependBar L u I k K z)) =
              (θ'' (lam z) : ℂ) *
                ((‖∑ j : Fin n, (L j).apply (cplx lam) z *
                  formFrameCoeffPrependBar L u I j K z‖ ^ 2 : ℝ) : ℂ) := by
          intro I K
          rw [Complex.ofReal_pow, ← Complex.mul_conj']
          simp only [map_sum, map_mul]
          rw [Finset.sum_mul, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hIK, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
      rw [hlhs, Complex.ofReal_re]
  refine ⟨step3.1, step3.2, fun {lam} {θ} hlam hθ => ⟨step4 hlam hθ, step5 hlam hθ⟩⟩

end Catlin.C87
