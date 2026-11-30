import Mathlib
import Catlin.C87.W5a.Setting
import Catlin.C87.W5a.FrameCoeff

/-!
# Catlin.C87.W5a.AdaptedFrame

Strongly adapted `(1,0)` frames on open subsets `W ⊆ S.Nhd` (Definition 15.16, Catlin 1987, §2):
* `AdaptedFrame S W L` (`[pde:def:adapted-frame]`): `W ⊆ S.Nhd` is open, `L_1, …, L_n` are smooth
  on `W`, pointwise `g_z`-orthonormal, `L_j r = 0` on `W` for `j ≠ S.normalIdx`, and `L_n r` is
  real and strictly positive on `W`.
* `nu_r S L`: the smooth positive function `ν_r = Re(L_n r) ∈ C^∞(W; (0, ∞))`.
* `dualCoframeMatrix L`: smooth dual coframe matrix `(frameMatrix (L · z))⁻¹` on `W`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder

namespace Catlin.C87

section Adapted

variable {n : ℕ}

/-- Normal derivative function `ν_r(z) = Re(L_n r(z))` associated to `L` (`S.normalIdx = n - 1`). -/
noncomputable def nu_r (S : Setting n) (L : Fin n → VField n) (z : Cn n) : ℝ :=
  ((L S.normalIdx).apply (cplx S.r) z).re

/-- Matrix `(frameMatrix (L · z))⁻¹` of coefficients of the dual `(1,0)` coframe `ω_1, …, ω_n`
in the coordinate coframe `dz_1, …, dz_n` (`ω_b = ∑_i (dualCoframeMatrix L z)_{b, i} dz_i`). -/
noncomputable def dualCoframeMatrix (L : Fin n → VField n) (z : Cn n) :
    Matrix (Fin n) (Fin n) ℂ :=
  (frameMatrix fun j => L j z)⁻¹

/-- [pde:def:adapted-frame] Strongly adapted `(1,0)` frame `L = (L_1, …, L_n)` on an open subset
`W ⊆ S.Nhd`: each `L_j` is `C^∞` on `W`, `(L_1(z), …, L_n(z))` is `g_z`-orthonormal on `W`,
`L_j r = 0` on `W` for `j ≠ S.normalIdx` (`1 ≤ j ≤ n - 1`), and `L_n r` is real and strictly
positive on `W`. -/
structure AdaptedFrame (S : Setting n) (W : Set (Cn n)) (L : Fin n → VField n) : Prop where
  isOpen_W : IsOpen W
  W_sub : W ⊆ S.Nhd
  smooth_L : ∀ j : Fin n, ContDiffOn ℝ ∞ (L j) W
  orthonormal : ∀ z ∈ W, IsOrthonormalAt (S.G z) (fun j => L j z)
  tangential : ∀ j : Fin n, j ≠ S.normalIdx → ∀ z ∈ W, (L j).apply (cplx S.r) z = 0
  normal_im : ∀ z ∈ W, ((L S.normalIdx).apply (cplx S.r) z).im = 0
  normal_pos : ∀ z ∈ W, 0 < ((L S.normalIdx).apply (cplx S.r) z).re

namespace AdaptedFrame

variable {S : Setting n} {W : Set (Cn n)} {L : Fin n → VField n}

/-- Restricting a strongly adapted frame to a smaller open set `W' ⊆ W`. -/
theorem mono (h : AdaptedFrame S W L) {W' : Set (Cn n)} (hW' : IsOpen W') (hsub : W' ⊆ W) :
    AdaptedFrame S W' L where
  isOpen_W := hW'
  W_sub := hsub.trans h.W_sub
  smooth_L j := (h.smooth_L j).mono hsub
  orthonormal z hz := h.orthonormal z (hsub hz)
  tangential j hj z hz := h.tangential j hj z (hsub hz)
  normal_im z hz := h.normal_im z (hsub hz)
  normal_pos z hz := h.normal_pos z (hsub hz)

theorem nu_r_pos (h : AdaptedFrame S W L) {z : Cn n} (hz : z ∈ W) : 0 < nu_r S L z :=
  h.normal_pos z hz

theorem nu_r_ne_zero (h : AdaptedFrame S W L) {z : Cn n} (hz : z ∈ W) : nu_r S L z ≠ 0 :=
  (h.nu_r_pos hz).ne'

theorem apply_normal_eq_nu_r (h : AdaptedFrame S W L) {z : Cn n} (hz : z ∈ W) :
    (L S.normalIdx).apply (cplx S.r) z = (nu_r S L z : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using h.normal_im z hz

/-- Since `S.r` is real-valued, `L̄_j r = conj(L_j r) = 0` on `W` for `j ≠ S.normalIdx`. -/
theorem applyBar_tangential (h : AdaptedFrame S W L) {j : Fin n} (hj : j ≠ S.normalIdx)
    {z : Cn n} (hz : z ∈ W) :
    (L j).applyBar (cplx S.r) z = 0 := by
  have hcplx : (fun w => conj (cplx S.r w)) = cplx S.r := by
    funext w; simp [cplx]
  have hconj := VField.conj_apply (L j) (cplx S.r) z
  rw [hcplx, h.tangential j hj z hz, map_zero] at hconj
  exact hconj.symm

/-- On `W`, `L̄_n r = ν_r > 0` as well. -/
theorem applyBar_normal (h : AdaptedFrame S W L) {z : Cn n} (hz : z ∈ W) :
    (L S.normalIdx).applyBar (cplx S.r) z = (nu_r S L z : ℂ) := by
  have hcplx : (fun w => conj (cplx S.r w)) = cplx S.r := by
    funext w; simp [cplx]
  have hconj := VField.conj_apply (L S.normalIdx) (cplx S.r) z
  rw [hcplx, h.apply_normal_eq_nu_r hz, Complex.conj_ofReal] at hconj
  exact hconj.symm

/-- Smoothness of `ν_r = Re(L_n r)` on `W`. -/
theorem contDiffOn_nu_r (h : AdaptedFrame S W L) :
    ContDiffOn ℝ ∞ (nu_r S L) W := by
  have hLa : ∀ a : Fin n, ContDiffOn ℝ ∞ (fun z => L S.normalIdx z a) W := fun a =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (h.smooth_L S.normalIdx) a
  have hdzr : ∀ a : Fin n, ContDiffOn ℝ ∞ (dz a (cplx S.r)) W := fun a =>
    ((Complex.ofRealCLM.contDiff.comp S.isDef.smooth).contDiffOn).dz h.isOpen_W a
  have happ : ContDiffOn ℝ ∞ ((L S.normalIdx).apply (cplx S.r)) W := by
    have heq : (L S.normalIdx).apply (cplx S.r) =
        fun z => ∑ a : Fin n, L S.normalIdx z a * dz a (cplx S.r) z := by
      funext z; rfl
    rw [heq]
    exact ContDiffOn.sum fun a _ => (hLa a).mul (hdzr a)
  exact Complex.reCLM.contDiff.comp_contDiffOn happ

/-- Smoothness of the dual coframe matrix `(frameMatrix (L · z))⁻¹` on `W`. -/
theorem contDiffOn_dualCoframeMatrix (h : AdaptedFrame S W L) (a i : Fin n) :
    ContDiffOn ℝ ∞ (fun z => dualCoframeMatrix L z a i) W := by
  have hM : ∀ r c : Fin n, ContDiffOn ℝ ∞ (fun z => frameMatrix (fun j => L j z) r c) W :=
    fun r c => (contDiffOn_piLp (𝕜 := ℝ) 2).mp (h.smooth_L c) r
  have hdet : ContDiffOn ℝ ∞ (fun z => (frameMatrix fun j => L j z).det) W := by
    have heq : (fun z => (frameMatrix fun j => L j z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ c : Fin n, frameMatrix (fun j => L j z) (σ c) c := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => hM (σ c) c)
  have hadj : ContDiffOn ℝ ∞ (fun z => (frameMatrix fun j => L j z).adjugate a i) W := by
    have heq : (fun z => (frameMatrix fun j => L j z).adjugate a i) =
        fun z => (Matrix.updateRow (frameMatrix fun j => L j z) i (Pi.single a 1)).det := by
      funext z
      rw [Matrix.adjugate_apply]
    rw [heq]
    have hdet' : (fun z => (Matrix.updateRow (frameMatrix fun j => L j z) i (Pi.single a 1)).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ c : Fin n,
              Matrix.updateRow (frameMatrix fun j => L j z) i (Pi.single a 1) (σ c) c := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet']
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => ?_)
    by_cases hσ : σ c = i
    · simp [hσ, Matrix.updateRow_self, contDiffOn_const]
    · simp [Matrix.updateRow_ne hσ, hM (σ c) c]
  have hinv : (fun z => dualCoframeMatrix L z a i) =
      fun z => ((frameMatrix fun j => L j z).det)⁻¹ *
        (frameMatrix fun j => L j z).adjugate a i := by
    funext z
    simp [dualCoframeMatrix, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv]
  exact (hdet.inv fun z hz => (h.orthonormal z hz).det_frameMatrix_ne_zero).mul hadj

/-- On `W ∩ Ω̄`, a `C^k` form can be recovered from its frame coefficients via `ofFormFrameCoeff`. -/
theorem eqOn_ofFormFrameCoeff_formFrameCoeff {p q : ℕ} (h : AdaptedFrame S W L)
    (u : PQForm n p q) :
    Set.EqOn (ofFormFrameCoeff L (formFrameCoeff L u)) u W := by
  intro z hz
  exact ofFrameCoeff_frameCoeff (h.orthonormal z hz).det_frameMatrix_ne_zero (u z)

end AdaptedFrame

end Adapted

end Catlin.C87
