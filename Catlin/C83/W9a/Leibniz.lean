import Catlin.C83.W9a.AdmissibleSystem
import Catlin.C83.W9a.BidegreeParameter
import Catlin.C83.W9a.FrameDbar
import Catlin.C83.W9a.FrameTheta

set_option autoImplicit false

open scoped ContDiff BigOperators ComplexConjugate
open Catlin

namespace Catlin.C83.W9

section LeibnizHelpers

open Catlin.Standard.Algebra Catlin.Standard.Holomorphic

private lemma lb_ofFrameCoeff_coord {n p q : ℕ} (c : FormFiber n p q) :
    C87.ofFrameCoeff Cn.e c = c := by
  unfold C87.ofFrameCoeff
  rw [C87.frameMatrix_coord, inv_one, C87.map_conj_one, C87.exteriorMap_one]

private lemma lb_ofFrameCoeff_add {n p q : ℕ} (L : Fin n → Cn n) (c₁ c₂ : FormFiber n p q) :
    C87.ofFrameCoeff L (c₁ + c₂) = C87.ofFrameCoeff L c₁ + C87.ofFrameCoeff L c₂ := by
  apply FormFiber.ext
  intro I J
  simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_add,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

private lemma lb_ofFrameCoeff_smul {n p q : ℕ} (L : Fin n → Cn n) (a : ℂ) (c : FormFiber n p q) :
    C87.ofFrameCoeff L (a • c) = a • C87.ofFrameCoeff L c := by
  apply FormFiber.ext
  intro I J
  simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_smul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

private lemma lb_frameCoeff_sub {n p q : ℕ} (L : Fin n → Cn n) (f g : FormFiber n p q) :
    C87.frameCoeff L (f - g) = C87.frameCoeff L f - C87.frameCoeff L g := by
  have hneg : C87.frameCoeff L (-g) = -C87.frameCoeff L g := by
    simpa using C87.frameCoeff_smul L (-1 : ℂ) g
  rw [sub_eq_add_neg, C87.frameCoeff_add, hneg, sub_eq_add_neg]

private lemma lb_dbar_eq_dbarCoord {n p q : ℕ} (S : Setting n) {U : Set (Cn n)} (hU : IsOpen U)
    {v : PQForm n p q} (hv : ContDiffOn ℝ ∞ v U) {z : Cn n} (hz : z ∈ U) :
    S.dbar v z = dbarCoord v z := by
  apply FormFiber.ext
  intro I J
  change koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbarLim S.Ω k.1 (PQForm.coeff v I (MultiIdx.erase J k.1 k.2)) z =
    koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (MultiIdx.erase J k.1 k.2)) z
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [dzbarLim_eq_of_contDiffOn S.isOpen_Ω hU
    (((PQForm.contDiffOn_iff_coeff v U).mp hv _ _).of_le (by simp)) k.1 hz]

private lemma lb_contDiffOn_prependBar {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u sys.Uc)
    (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n (q - 1)) :
    ContDiffOn ℝ ∞ (C87.formFrameCoeffPrependBar sys.L u I j K) sys.Uc := by
  have hfc : ContDiffOn ℝ ∞ (C87.formFrameCoeff sys.L u) sys.Uc :=
    C87.contDiffOn_formFrameCoeff sys.smooth_L hu
  cases q with
  | zero =>
    have h0 : C87.formFrameCoeffPrependBar sys.L u I j K = 0 := by
      funext w
      rfl
    rw [h0]
    exact contDiffOn_const
  | succ r =>
    by_cases hj : j ∈ K.1
    · have h0 : C87.formFrameCoeffPrependBar sys.L u I j K = 0 := by
        funext w
        simp [C87.formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
          prependCoeff_succ, hj]
      rw [h0]
      exact contDiffOn_const
    · have heq : C87.formFrameCoeffPrependBar sys.L u I j K =
          fun w => wedgeSign K.1 j *
            PQForm.coeff (C87.formFrameCoeff sys.L u) I (MultiIdx.insert j K hj) w := by
        funext w
        simp [C87.formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
          prependCoeff_succ, formCoeffExt_of_notMem _ hj]
      rw [heq]
      exact contDiffOn_const.mul ((PQForm.contDiffOn_iff_coeff _ sys.Uc).mp hfc I _)

end LeibnizHelpers

/-- [c83:aux:W9-leibniz] Leibniz rules `∂̄(ζ u) = ζ ∂̄ u + ∂̄ ζ ∧ u` and `ϑ_g(ζ u) = ζ ϑ_g u + 𝔰(ζ) u` on `U_c` for real smooth `ζ` and smooth `(p,q)`-forms `u`, with pointwise bounds `|∂̄ ζ ∧ u|_g ≤ √n |L ζ| |u|_g`, `|𝔰(ζ) u|_g ≤ √q |L ζ| |u|_g`, and `𝔰(ζ²) = 2 ζ 𝔰(ζ)`. -/
theorem leibniz {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p q)
    (ζ : Cn n → ℝ) (hζ : ContDiffOn ℝ ∞ ζ sys.Uc)
    (u : PQForm n p q) (hu : ContDiffOn ℝ ∞ u sys.Uc) :
    let dbarZetaWedge : PQForm n p (q + 1) :=
      fun z => ∑ k : Fin n, dzbar k (cplx ζ) z • C87.createBar Cn.e k (u z)
    let frakS (φ : Cn n → ℝ) : PQForm n p (q - 1) :=
      sys.ofCoeff (PQForm.ofCoeff fun I K z =>
        (-1 : ℂ) ^ (p + 1) *
          ∑ j : Fin n, (sys.L j).apply (cplx φ) z *
            C87.formFrameCoeffPrependBar sys.L u I j K z)
    let normLZeta (z : Cn n) : ℝ :=
      Real.sqrt (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2)
    ∀ z ∈ sys.Uc,
      S.dbar (fun w => (ζ w : ℂ) • u w) z =
        (ζ z : ℂ) • S.dbar u z + dbarZetaWedge z ∧
      S.vartheta (fun w => (ζ w : ℂ) • u w) z =
        (ζ z : ℂ) • S.vartheta u z + frakS ζ z ∧
      (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) =
        (∑ j : Fin n, ‖(sys.L j).applyBar (cplx ζ) z‖ ^ 2) ∧
      S.fiberNorm z (dbarZetaWedge z) ≤
        Real.sqrt (n : ℝ) * normLZeta z * S.fiberNorm z (u z) ∧
      S.fiberNorm z (frakS ζ z) ≤
        Real.sqrt (q : ℝ) * normLZeta z * S.fiberNorm z (u z) ∧
      frakS (fun w => (ζ w) ^ 2) z = ((2 * ζ z : ℝ) : ℂ) • frakS ζ z := by
  intro dbarZetaWedge frakS normLZeta
  let ζu : PQForm n p q := fun w => (ζ w : ℂ) • u w
  have hζc : ContDiffOn ℝ ∞ (cplx ζ) sys.Uc := hζ.cplx
  have hζu : ContDiffOn ℝ ∞ ζu sys.Uc := hζc.smul hu
  have hfc_u : ContDiffOn ℝ ∞ (C87.formFrameCoeff sys.L u) sys.Uc :=
    C87.contDiffOn_formFrameCoeff sys.smooth_L hu
  have hdet_ne : ∀ z ∈ sys.Uc, (C87.frameMatrix fun a => sys.L a z).det ≠ 0 :=
    fun z hz => (sys.orthonormal_L hz).det_frameMatrix_ne_zero
  have hcoeff_smul : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (w : Cn n),
      sys.coeffIJ ζu I J w = (ζ w : ℂ) * sys.coeffIJ u I J w := by
    intro I J w
    change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a w) ((ζ w : ℂ) • u w)) I J =
      (ζ w : ℂ) * FormFiber.coeff (C87.frameCoeff (fun a => sys.L a w) (u w)) I J
    rw [C87.frameCoeff_smul, FormFiber.coeff_smul]
  -- Step 1: ∂̄(ζ u) = ζ ∂̄ u + ∂̄ ζ ∧ u
  have step1 : ∀ z ∈ sys.Uc,
      S.dbar ζu z = (ζ z : ℂ) • S.dbar u z + dbarZetaWedge z := by
    intro z hz
    rw [lb_dbar_eq_dbarCoord S sys.isOpen_Uc hζu hz,
      lb_dbar_eq_dbarCoord S sys.isOpen_Uc hu hz]
    have hleib := Standard.Holomorphic.dbarCoord_smul_form_on sys.isOpen_Uc
      (hζc.of_le (by simp)) (hu.of_le (by simp)) hz
    have hdz : Standard.Holomorphic.dbarCoord (Standard.Holomorphic.scalarForm (cplx ζ)) z =
        ∑ k : Fin n, dzbar k (cplx ζ) z •
          (EuclideanSpace.single ((default : MultiIdx n 0),
            Standard.Holomorphic.multiIdxSingleton k) (1 : ℂ) : FormFiber n 0 1) := by
      apply FormFiber.ext
      intro I J
      have hI : I = default := Subsingleton.elim I default
      subst hI
      obtain ⟨m, rfl⟩ := Standard.Holomorphic.exists_multiIdxSingleton J
      rw [Standard.Holomorphic.dbarCoord_scalarForm_coeff,
        Standard.Algebra.coeff_sum_finset]
      simp only [FormFiber.coeff_smul, Standard.Algebra.coeff_single_formIdx]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk
        have hne : Standard.Holomorphic.multiIdxSingleton m ≠
            Standard.Holomorphic.multiIdxSingleton k :=
          fun h => hk (Standard.Holomorphic.multiIdxSingleton_injective h).symm
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ m))
    have hwedge : Standard.Holomorphic.wedgeZeroOne
        (Standard.Holomorphic.dbarCoord (Standard.Holomorphic.scalarForm (cplx ζ)) z) (u z) =
        dbarZetaWedge z := by
      rw [hdz, Standard.Holomorphic.wedgeZeroOne_sum_left]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Standard.Holomorphic.wedgeZeroOne_smul_left, Standard.Holomorphic.wedgeZeroOne_basis_eq]
      congr 1
      unfold C87.createBar
      rw [C87.frameCoeff_coord, lb_ofFrameCoeff_coord]
      rfl
    rw [hleib, hwedge]
    exact add_comm _ _
  -- Step 2: ϑ_g(ζ u) = ζ ϑ_g u + 𝔰(ζ) u
  have step2 : ∀ z ∈ sys.Uc,
      S.vartheta ζu z = (ζ z : ℂ) • S.vartheta u z + frakS ζ z := by
    intro z hz
    obtain ⟨_, _, hft⟩ := frameTheta S sys hbideg
    have hft_ζu := (hft sys.isOpen_Uc Set.Subset.rfl ζu).1 hζu z hz
    have hft_u := (hft sys.isOpen_Uc Set.Subset.rfl u).1 hu z hz
    dsimp only at hft_ζu hft_u
    rw [hft_ζu, hft_u]
    have hpre_eq : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n (q - 1)),
        C87.formFrameCoeffPrependBar sys.L ζu I j K =
          fun w => cplx ζ w * C87.formFrameCoeffPrependBar sys.L u I j K w := by
      intro I j K
      funext w
      simp only [C87.formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
        C87.formFrameCoeff, ζu, C87.frameCoeff_smul]
      change prependCoeff (fun J => (ζ w : ℂ) *
          FormFiber.coeff (C87.frameCoeff (fun a => sys.L a w) (u w)) I J) j K = _
      rw [prependCoeff_smul]
    have hpre_u_cd : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n (q - 1)),
        ContDiffOn ℝ ∞ (C87.formFrameCoeffPrependBar sys.L u I j K) sys.Uc :=
      fun I j K => lb_contDiffOn_prependBar S sys hu I j K
    have hpre_ζu_cd : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n (q - 1)),
        ContDiffOn ℝ ∞ (C87.formFrameCoeffPrependBar sys.L ζu I j K) sys.Uc := by
      intro I j K
      rw [hpre_eq I j K]
      exact hζc.mul (hpre_u_cd I j K)
    have hdz_u : ∀ (I : MultiIdx n p) (j k : Fin n) (K : MultiIdx n (q - 1)),
        dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) z =
          dz k (C87.formFrameCoeffPrependBar sys.L u I j K) z := fun I j k K =>
      dzLim_eq_of_contDiffOn S.isOpen_Ω sys.isOpen_Uc
        ((hpre_u_cd I j K).of_le (by simp)) k hz
    have hdz_ζu : ∀ (I : MultiIdx n p) (j k : Fin n) (K : MultiIdx n (q - 1)),
        dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L ζu I j K) z =
          dz k (C87.formFrameCoeffPrependBar sys.L ζu I j K) z := fun I j k K =>
      dzLim_eq_of_contDiffOn S.isOpen_Ω sys.isOpen_Uc
        ((hpre_ζu_cd I j K).of_le (by simp)) k hz
    have hL_leib : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n (q - 1)),
        (∑ k : Fin n, sys.L j z k * dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L ζu I j K) z) =
          (sys.L j).apply (cplx ζ) z * C87.formFrameCoeffPrependBar sys.L u I j K z +
            (ζ z : ℂ) * ∑ k : Fin n,
              sys.L j z k * dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) z := by
      intro I j K
      simp_rw [hdz_ζu I j _ K, hdz_u I j _ K, ← VField.apply_def, hpre_eq I j K]
      have hdiff_ζ : DifferentiableAt ℝ (cplx ζ) z :=
        ((hζc.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          (sys.isOpen_Uc.mem_nhds hz)
      have hdiff_u : DifferentiableAt ℝ (C87.formFrameCoeffPrependBar sys.L u I j K) z :=
        (((hpre_u_cd I j K).of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          (sys.isOpen_Uc.mem_nhds hz)
      exact (sys.L j).apply_mul hdiff_ζ hdiff_u
    have hE1_smul :
        sys.ofCoeff (PQForm.ofCoeff fun I K w =>
          ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
            conj (sys.coeffIJ (S.dbarPred (sys.ofCoeff (PQForm.ofCoeff fun I'' K'' _ =>
              if I'' = I ∧ K'' = K then 1 else 0))) I' J' w) *
              sys.coeffIJ ζu I' J' w) z =
        (ζ z : ℂ) •
          sys.ofCoeff (PQForm.ofCoeff fun I K w =>
            ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
              conj (sys.coeffIJ (S.dbarPred (sys.ofCoeff (PQForm.ofCoeff fun I'' K'' _ =>
                if I'' = I ∧ K'' = K then 1 else 0))) I' J' w) *
                sys.coeffIJ u I' J' w) z := by
      change C87.ofFrameCoeff (fun a => sys.L a z) _ =
        (ζ z : ℂ) • C87.ofFrameCoeff (fun a => sys.L a z) _
      rw [← lb_ofFrameCoeff_smul]
      congr 1
      apply FormFiber.ext
      intro I K
      change (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          conj (sys.coeffIJ (S.dbarPred (sys.ofCoeff (PQForm.ofCoeff fun I'' K'' _ =>
            if I'' = I ∧ K'' = K then 1 else 0))) I' J' z) *
            sys.coeffIJ ζu I' J' z) =
        (ζ z : ℂ) * (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          conj (sys.coeffIJ (S.dbarPred (sys.ofCoeff (PQForm.ofCoeff fun I'' K'' _ =>
            if I'' = I ∧ K'' = K then 1 else 0))) I' J' z) *
            sys.coeffIJ u I' J' z)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [hcoeff_smul I' J' z]
      ring
    have hmain_split :
        sys.ofCoeff (PQForm.ofCoeff fun I K w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n,
              ((∑ k : Fin n, sys.L j w k *
                  dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L ζu I j K) w) +
                conj (((sys.tildeKappa (sys.Ψ w))⁻¹ : ℂ) *
                  ∑ i : Fin (2 * n), C87.partialChart i
                    (fun y => sys.bCoeff j i y * (sys.tildeKappa y : ℂ)) (sys.Ψ w)) *
                  C87.formFrameCoeffPrependBar sys.L ζu I j K w)) z =
        (ζ z : ℂ) •
          sys.ofCoeff (PQForm.ofCoeff fun I K w =>
            (-1 : ℂ) ^ (p + 1) *
              ∑ j : Fin n,
                ((∑ k : Fin n, sys.L j w k *
                    dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) w) +
                  conj (((sys.tildeKappa (sys.Ψ w))⁻¹ : ℂ) *
                    ∑ i : Fin (2 * n), C87.partialChart i
                      (fun y => sys.bCoeff j i y * (sys.tildeKappa y : ℂ)) (sys.Ψ w)) *
                    C87.formFrameCoeffPrependBar sys.L u I j K w)) z +
          frakS ζ z := by
      change C87.ofFrameCoeff (fun a => sys.L a z) _ =
        (ζ z : ℂ) • C87.ofFrameCoeff (fun a => sys.L a z) _ +
          C87.ofFrameCoeff (fun a => sys.L a z) _
      rw [← lb_ofFrameCoeff_smul, ← lb_ofFrameCoeff_add]
      congr 1
      apply FormFiber.ext
      intro I K
      change (-1 : ℂ) ^ (p + 1) *
          ∑ j : Fin n,
            ((∑ k : Fin n, sys.L j z k *
                dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L ζu I j K) z) +
              conj (((sys.tildeKappa (sys.Ψ z))⁻¹ : ℂ) *
                ∑ i : Fin (2 * n), C87.partialChart i
                  (fun y => sys.bCoeff j i y * (sys.tildeKappa y : ℂ)) (sys.Ψ z)) *
                C87.formFrameCoeffPrependBar sys.L ζu I j K z) =
        (ζ z : ℂ) * ((-1 : ℂ) ^ (p + 1) *
          ∑ j : Fin n,
            ((∑ k : Fin n, sys.L j z k *
                dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) z) +
              conj (((sys.tildeKappa (sys.Ψ z))⁻¹ : ℂ) *
                ∑ i : Fin (2 * n), C87.partialChart i
                  (fun y => sys.bCoeff j i y * (sys.tildeKappa y : ℂ)) (sys.Ψ z)) *
                C87.formFrameCoeffPrependBar sys.L u I j K z)) +
        (-1 : ℂ) ^ (p + 1) *
          ∑ j : Fin n, (sys.L j).apply (cplx ζ) z *
            C87.formFrameCoeffPrependBar sys.L u I j K z
      have hsum : (∑ j : Fin n,
          ((∑ k : Fin n, sys.L j z k *
              dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L ζu I j K) z) +
            conj (((sys.tildeKappa (sys.Ψ z))⁻¹ : ℂ) *
              ∑ i : Fin (2 * n), C87.partialChart i
                (fun y => sys.bCoeff j i y * (sys.tildeKappa y : ℂ)) (sys.Ψ z)) *
              C87.formFrameCoeffPrependBar sys.L ζu I j K z)) =
          (ζ z : ℂ) * (∑ j : Fin n,
            ((∑ k : Fin n, sys.L j z k *
                dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) z) +
              conj (((sys.tildeKappa (sys.Ψ z))⁻¹ : ℂ) *
                ∑ i : Fin (2 * n), C87.partialChart i
                  (fun y => sys.bCoeff j i y * (sys.tildeKappa y : ℂ)) (sys.Ψ z)) *
                C87.formFrameCoeffPrependBar sys.L u I j K z)) +
          ∑ j : Fin n, (sys.L j).apply (cplx ζ) z *
            C87.formFrameCoeffPrependBar sys.L u I j K z := by
        calc _ = ∑ j : Fin n,
              ((ζ z : ℂ) *
                ((∑ k : Fin n, sys.L j z k *
                    dzLim S.Ω k (C87.formFrameCoeffPrependBar sys.L u I j K) z) +
                  conj (((sys.tildeKappa (sys.Ψ z))⁻¹ : ℂ) *
                    ∑ i : Fin (2 * n), C87.partialChart i
                      (fun y => sys.bCoeff j i y * (sys.tildeKappa y : ℂ)) (sys.Ψ z)) *
                    C87.formFrameCoeffPrependBar sys.L u I j K z) +
                (sys.L j).apply (cplx ζ) z * C87.formFrameCoeffPrependBar sys.L u I j K z) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hL_leib I j K, hpre_eq I j K]
              simp only [cplx_apply]
              ring
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum]
      ring
    rw [hmain_split, hE1_smul, smul_add]
    abel
  -- Step 3: (∂̄ ζ ∧ u)_{IL} = (-1)^p ∑_{j ∈ L} ε(L; j) (L̄_j ζ) u_{I, L \ j}
  have step3 : ∀ z ∈ sys.Uc, ∀ (I : MultiIdx n p) (L : MultiIdx n (q + 1)),
      sys.coeffIJ dbarZetaWedge I L z =
        koszulSign p *
          ∑ j ∈ L.1.attach,
            wedgeSign L.1 j.1 *
              ((sys.L j.1).applyBar (cplx ζ) z *
                sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z) := by
    intro z hz I L
    have hfd_ζu := (frameDbar S sys hbideg sys.isOpen_Uc Set.Subset.rfl ζu).1 hζu z hz
    have hfd_u := (frameDbar S sys hbideg sys.isOpen_Uc Set.Subset.rfl u).1 hu z hz
    have hw_sub : dbarZetaWedge z = S.dbar ζu z - (ζ z : ℂ) • S.dbar u z :=
      eq_sub_of_add_eq' (step1 z hz).symm
    have hcoeff_sub : sys.coeffIJ dbarZetaWedge I L z =
        sys.coeffIJ (S.dbar ζu) I L z - (ζ z : ℂ) * sys.coeffIJ (S.dbar u) I L z := by
      show FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) (dbarZetaWedge z)) I L = _
      rw [hw_sub, lb_frameCoeff_sub, C87.frameCoeff_smul, FormFiber.coeff_sub,
        FormFiber.coeff_smul]
      rfl
    have hE1_eq : sys.coeffIJ (fun w => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          (sys.coeffIJ ζu I' J' w) •
            S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I'' J'' _ =>
              if I'' = I' ∧ J'' = J' then 1 else 0)) w) I L z =
        (ζ z : ℂ) *
          sys.coeffIJ (fun w => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
            (sys.coeffIJ u I' J' w) •
              S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I'' J'' _ =>
                if I'' = I' ∧ J'' = J' then 1 else 0)) w) I L z := by
      have hvec : (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
            (sys.coeffIJ ζu I' J' z) •
              S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I'' J'' _ =>
                if I'' = I' ∧ J'' = J' then 1 else 0)) z) =
          (ζ z : ℂ) • ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
            (sys.coeffIJ u I' J' z) •
              S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I'' J'' _ =>
                if I'' = I' ∧ J'' = J' then 1 else 0)) z := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun I' _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun J' _ => ?_
        rw [hcoeff_smul I' J' z, mul_smul]
      show FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) _) I L =
        (ζ z : ℂ) * FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) _) I L
      dsimp only
      rw [hvec, C87.frameCoeff_smul, FormFiber.coeff_smul]
    have hdiff_ζ : DifferentiableAt ℝ (cplx ζ) z :=
      ((hζc.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
        (sys.isOpen_Uc.mem_nhds hz)
    have happlyBar_leib : ∀ (K : MultiIdx n q) (j : Fin n),
        (sys.L j).applyBar (sys.coeffIJ ζu I K) z =
          (sys.L j).applyBar (cplx ζ) z * sys.coeffIJ u I K z +
            (ζ z : ℂ) * (sys.L j).applyBar (sys.coeffIJ u I K) z := by
      intro K j
      have hdiff_uK : DifferentiableAt ℝ (sys.coeffIJ u I K) z :=
        ((((PQForm.contDiffOn_iff_coeff _ sys.Uc).mp hfc_u I K).of_le (by simp)).differentiableOn
          one_ne_zero).differentiableAt (sys.isOpen_Uc.mem_nhds hz)
      have hfn : sys.coeffIJ ζu I K = cplx ζ * sys.coeffIJ u I K := by
        funext w
        exact hcoeff_smul I K w
      rw [hfn, (sys.L j).applyBar_mul hdiff_ζ hdiff_uK]
    rw [hcoeff_sub, hfd_ζu.2 I L, hfd_u.2 I L, hE1_eq]
    dsimp only
    have hsum_leib :
        (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
          (sys.L j.1).applyBar (sys.coeffIJ ζu I (MultiIdx.erase L j.1 j.2)) z) =
        (∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
          ((sys.L j.1).applyBar (cplx ζ) z *
            sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z)) +
          (ζ z : ℂ) *
            ∑ j ∈ L.1.attach, wedgeSign L.1 j.1 *
              (sys.L j.1).applyBar (sys.coeffIJ u I (MultiIdx.erase L j.1 j.2)) z := by
      calc _ = ∑ j ∈ L.1.attach,
            (wedgeSign L.1 j.1 * ((sys.L j.1).applyBar (cplx ζ) z *
              sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z) +
              (ζ z : ℂ) * (wedgeSign L.1 j.1 *
                (sys.L j.1).applyBar (sys.coeffIJ u I (MultiIdx.erase L j.1 j.2)) z)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [happlyBar_leib (MultiIdx.erase L j.1 j.2) j.1]
            ring
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_leib]
    ring
  -- Step 4: |(∂̄ ζ ∧ u)_{IL}|^2 ≤ |L ζ|^2 ∑_{j ∈ L} |u_{I, L \ j}|^2 and |L̄_j ζ| = |L_j ζ|
  have hbar_norm : ∀ z : Cn n, ∀ j : Fin n,
      ‖(sys.L j).applyBar (cplx ζ) z‖ = ‖(sys.L j).apply (cplx ζ) z‖ := by
    intro z j
    have hconj : conj ((sys.L j).apply (cplx ζ) z) = (sys.L j).applyBar (cplx ζ) z := by
      rw [(sys.L j).conj_apply]
      congr 1
      funext y
      exact Complex.conj_ofReal (ζ y)
    rw [← hconj, Complex.norm_conj]
  have step4_bar : ∀ z ∈ sys.Uc,
      (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) =
        (∑ j : Fin n, ‖(sys.L j).applyBar (cplx ζ) z‖ ^ 2) := by
    intro z _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbar_norm z j]
  have step4 : ∀ z ∈ sys.Uc, ∀ (I : MultiIdx n p) (L : MultiIdx n (q + 1)),
      ‖sys.coeffIJ dbarZetaWedge I L z‖ ^ 2 ≤
        (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
          ∑ j ∈ L.1.attach, ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖ ^ 2 := by
    intro z hz I L
    have hnorm : ‖sys.coeffIJ dbarZetaWedge I L z‖ ≤
        ∑ j ∈ L.1.attach,
          ‖(sys.L j.1).apply (cplx ζ) z‖ *
            ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖ := by
      rw [step3 z hz I L, norm_mul, norm_koszulSign, one_mul]
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, norm_wedgeSign, one_mul, norm_mul, hbar_norm z j.1]
    have hsq : ‖sys.coeffIJ dbarZetaWedge I L z‖ ^ 2 ≤
        (∑ j ∈ L.1.attach,
          ‖(sys.L j.1).apply (cplx ζ) z‖ *
            ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs : (∑ j ∈ L.1.attach,
          ‖(sys.L j.1).apply (cplx ζ) z‖ *
            ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖) ^ 2 ≤
        (∑ j ∈ L.1.attach, ‖(sys.L j.1).apply (cplx ζ) z‖ ^ 2) *
          ∑ j ∈ L.1.attach, ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq L.1.attach
        (fun j => ‖(sys.L j.1).apply (cplx ζ) z‖)
        (fun j => ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖)
    have hle_univ : (∑ j ∈ L.1.attach, ‖(sys.L j.1).apply (cplx ζ) z‖ ^ 2) ≤
        ∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2 := by
      rw [Finset.sum_attach L.1 (fun j => ‖(sys.L j).apply (cplx ζ) z‖ ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
    exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right hle_univ
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  -- Step 5: ∑'_L ∑_{j ∈ L} |u_{I, L \ j}|^2 = (n - q) ∑'_J |u_{IJ}|^2 ≤ n ∑'_J |u_{IJ}|^2
  have step5 : ∀ z ∈ sys.Uc, ∀ (I : MultiIdx n p),
      (∑ L : MultiIdx n (q + 1), ∑ j ∈ L.1.attach,
        ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖ ^ 2) =
          ((n - q : ℕ) : ℝ) * ∑ J : MultiIdx n q, ‖sys.coeffIJ u I J z‖ ^ 2 ∧
      (∑ L : MultiIdx n (q + 1), ∑ j ∈ L.1.attach,
        ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖ ^ 2) ≤
          (n : ℝ) * ∑ J : MultiIdx n q, ‖sys.coeffIJ u I J z‖ ^ 2 := by
    intro z _ I
    have heq : (∑ L : MultiIdx n (q + 1), ∑ j ∈ L.1.attach,
        ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖ ^ 2) =
        ((n - q : ℕ) : ℝ) * ∑ J : MultiIdx n q, ‖sys.coeffIJ u I J z‖ ^ 2 := by
      simpa [nsmul_eq_mul] using
        MultiIdx.sum_erase_eq_sub_smul (n := n) (q := q)
          (fun J : MultiIdx n q => ‖sys.coeffIJ u I J z‖ ^ 2)
    refine ⟨heq, ?_⟩
    rw [heq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n q))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Step 6: |∂̄ ζ ∧ u|_g ≤ √n |L ζ| |u|_g
  have step6 : ∀ z ∈ sys.Uc,
      S.fiberNorm z (dbarZetaWedge z) ≤
        Real.sqrt (n : ℝ) * normLZeta z * S.fiberNorm z (u z) := by
    intro z hz
    have hsq : S.fiberNormSq z (dbarZetaWedge z) ≤
        (n : ℝ) * (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) * S.fiberNormSq z (u z) := by
      rw [sys.fiberNormSq_eq_norm_sq dbarZetaWedge hz, FormFiber.norm_sq_eq,
        sys.fiberNormSq_eq_norm_sq u hz, FormFiber.norm_sq_eq]
      calc (∑ I : MultiIdx n p, ∑ L : MultiIdx n (q + 1),
            ‖sys.coeffIJ dbarZetaWedge I L z‖ ^ 2)
          ≤ ∑ I : MultiIdx n p, ∑ L : MultiIdx n (q + 1),
              (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
                ∑ j ∈ L.1.attach, ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖ ^ 2 :=
            Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun L _ => step4 z hz I L
        _ = (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
              ∑ I : MultiIdx n p, ∑ L : MultiIdx n (q + 1),
                ∑ j ∈ L.1.attach, ‖sys.coeffIJ u I (MultiIdx.erase L j.1 j.2) z‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
        _ ≤ (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
              ∑ I : MultiIdx n p, (n : ℝ) * ∑ J : MultiIdx n q, ‖sys.coeffIJ u I J z‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun I _ => (step5 z hz I).2)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = (n : ℝ) * (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
              ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ‖sys.coeffIJ u I J z‖ ^ 2 := by
            rw [← Finset.mul_sum]
            ring
    have hu_nonneg : 0 ≤ S.fiberNormSq z (u z) := by
      rw [sys.fiberNormSq_eq_norm_sq u hz]
      exact sq_nonneg _
    have hL_nonneg : 0 ≤ ∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    change Real.sqrt (S.fiberNormSq z (dbarZetaWedge z)) ≤
      Real.sqrt (n : ℝ) * normLZeta z * Real.sqrt (S.fiberNormSq z (u z))
    calc Real.sqrt (S.fiberNormSq z (dbarZetaWedge z))
        ≤ Real.sqrt ((n : ℝ) * (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
            S.fiberNormSq z (u z)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((n : ℝ) * (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2)) *
            Real.sqrt (S.fiberNormSq z (u z)) :=
          Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg n) hL_nonneg) _
      _ = Real.sqrt (n : ℝ) * normLZeta z * Real.sqrt (S.fiberNormSq z (u z)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n)]
  -- Step 7: |(𝔰(ζ) u)_{IK}|^2 ≤ |L ζ|^2 ∑_j |u_{I, jK}|^2 and ∑'_K ∑_j |u_{I, jK}|^2 = q ∑'_J |u_{IJ}|^2
  have step7 : ∀ z ∈ sys.Uc,
      (∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
        ‖sys.coeffIJ (frakS ζ) I K z‖ ^ 2 ≤
          (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
            ∑ j : Fin n, ‖C87.formFrameCoeffPrependBar sys.L u I j K z‖ ^ 2) ∧
      (∀ (I : MultiIdx n p),
        (∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
          ‖C87.formFrameCoeffPrependBar sys.L u I j K z‖ ^ 2) =
          (q : ℝ) * ∑ J : MultiIdx n q, ‖sys.coeffIJ u I J z‖ ^ 2) := by
    intro z hz
    refine ⟨fun I K => ?_, fun I => ?_⟩
    · have hcoeff : sys.coeffIJ (frakS ζ) I K z =
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n, (sys.L j).apply (cplx ζ) z *
              C87.formFrameCoeffPrependBar sys.L u I j K z := by
        change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z)
          (C87.ofFrameCoeff (fun a => sys.L a z) _)) I K = _
        rw [C87.frameCoeff_ofFrameCoeff (hdet_ne z hz)]
        rfl
      have hnorm : ‖sys.coeffIJ (frakS ζ) I K z‖ ≤
          ∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ *
            ‖C87.formFrameCoeffPrependBar sys.L u I j K z‖ := by
        rw [hcoeff, norm_mul, show ‖(-1 : ℂ) ^ (p + 1)‖ = 1 by simp, one_mul]
        refine (norm_sum_le _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ => norm_mul _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j => ‖(sys.L j).apply (cplx ζ) z‖)
          (fun j => ‖C87.formFrameCoeffPrependBar sys.L u I j K z‖))
    · exact sum_norm_sq_prependCoeff (FormFiber.coeff (sys.formCoeff u z) I)
  -- Step 8: |𝔰(ζ) u|_g ≤ √q |L ζ| |u|_g and 𝔰(ζ²) = 2 ζ 𝔰(ζ)
  have step8 : ∀ z ∈ sys.Uc,
      S.fiberNorm z (frakS ζ z) ≤
        Real.sqrt (q : ℝ) * normLZeta z * S.fiberNorm z (u z) ∧
      frakS (fun w => (ζ w) ^ 2) z = ((2 * ζ z : ℝ) : ℂ) • frakS ζ z := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have hsq : S.fiberNormSq z (frakS ζ z) ≤
          (q : ℝ) * (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) * S.fiberNormSq z (u z) := by
        rw [sys.fiberNormSq_eq_norm_sq (frakS ζ) hz, FormFiber.norm_sq_eq,
          sys.fiberNormSq_eq_norm_sq u hz, FormFiber.norm_sq_eq]
        calc (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
              ‖sys.coeffIJ (frakS ζ) I K z‖ ^ 2)
            ≤ ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
                (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
                  ∑ j : Fin n, ‖C87.formFrameCoeffPrependBar sys.L u I j K z‖ ^ 2 :=
              Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun K _ => (step7 z hz).1 I K
          _ = (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
                ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
                  ∑ j : Fin n, ‖C87.formFrameCoeffPrependBar sys.L u I j K z‖ ^ 2 := by
              simp_rw [← Finset.mul_sum]
          _ = (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
                ∑ I : MultiIdx n p, (q : ℝ) * ∑ J : MultiIdx n q, ‖sys.coeffIJ u I J z‖ ^ 2 := by
              congr 1
              exact Finset.sum_congr rfl fun I _ => (step7 z hz).2 I
          _ = (q : ℝ) * (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
                ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ‖sys.coeffIJ u I J z‖ ^ 2 := by
              rw [← Finset.mul_sum]
              ring
      have hu_nonneg : 0 ≤ S.fiberNormSq z (u z) := by
        rw [sys.fiberNormSq_eq_norm_sq u hz]
        exact sq_nonneg _
      have hL_nonneg : 0 ≤ ∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      change Real.sqrt (S.fiberNormSq z (frakS ζ z)) ≤
        Real.sqrt (q : ℝ) * normLZeta z * Real.sqrt (S.fiberNormSq z (u z))
      calc Real.sqrt (S.fiberNormSq z (frakS ζ z))
          ≤ Real.sqrt ((q : ℝ) * (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) *
              S.fiberNormSq z (u z)) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt ((q : ℝ) * (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2)) *
              Real.sqrt (S.fiberNormSq z (u z)) :=
            Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg q) hL_nonneg) _
        _ = Real.sqrt (q : ℝ) * normLZeta z * Real.sqrt (S.fiberNormSq z (u z)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg q)]
    · have hdiff_ζ : DifferentiableAt ℝ (cplx ζ) z :=
        ((hζc.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          (sys.isOpen_Uc.mem_nhds hz)
      have hsq_fn : cplx (fun w => (ζ w) ^ 2) = cplx ζ * cplx ζ := by
        funext w
        simp [cplx, sq]
      have hL_sq : ∀ j : Fin n,
          (sys.L j).apply (cplx (fun w => (ζ w) ^ 2)) z =
            ((2 * ζ z : ℝ) : ℂ) * (sys.L j).apply (cplx ζ) z := by
        intro j
        rw [hsq_fn, (sys.L j).apply_mul hdiff_ζ hdiff_ζ]
        simp only [cplx_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      change C87.ofFrameCoeff (fun a => sys.L a z) _ =
        ((2 * ζ z : ℝ) : ℂ) • C87.ofFrameCoeff (fun a => sys.L a z) _
      rw [← lb_ofFrameCoeff_smul]
      congr 1
      apply FormFiber.ext
      intro I K
      change (-1 : ℂ) ^ (p + 1) *
          ∑ j : Fin n, (sys.L j).apply (cplx fun w => (ζ w) ^ 2) z *
            C87.formFrameCoeffPrependBar sys.L u I j K z =
        ((2 * ζ z : ℝ) : ℂ) * ((-1 : ℂ) ^ (p + 1) *
          ∑ j : Fin n, (sys.L j).apply (cplx ζ) z *
            C87.formFrameCoeffPrependBar sys.L u I j K z)
      have hsum_sq :
          (∑ j : Fin n, (sys.L j).apply (cplx (fun w => (ζ w) ^ 2)) z *
              C87.formFrameCoeffPrependBar sys.L u I j K z) =
            ((2 * ζ z : ℝ) : ℂ) *
              ∑ j : Fin n, (sys.L j).apply (cplx ζ) z *
                C87.formFrameCoeffPrependBar sys.L u I j K z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hL_sq j]
        ring
      rw [hsum_sq]
      ring
  intro z hz
  exact ⟨step1 z hz, step2 z hz, step4_bar z hz, step6 z hz, (step8 z hz).1, (step8 z hz).2⟩

end Catlin.C83.W9
