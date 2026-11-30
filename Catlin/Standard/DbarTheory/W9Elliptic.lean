import Mathlib
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Standard.Mkh.PartAForms
import CConvexGromov.Standard.Mkh.PartAMollify
import CConvexGromov.Paper.S18.Lem_18_23_8
import CConvexGromov.Paper.S18.Lem_18_23_11
import CConvexGromov.Paper.S18.Lem_18_23_23
import CConvexGromov.Paper.S18.Lem_18_23_26
import CConvexGromov.Paper.S18.Lem_18_27_35
import CConvexGromov.Standard.KohnNirenberg.WeakDeriv
import Catlin.Core.Forms
import Catlin.Core.Wirtinger
import Catlin.Standard.Algebra.HermitianExterior
import Catlin.Standard.Holomorphic.ExteriorCalculus
import Catlin.Cited.MatrixInverse

/-!
# Catlin.Standard.DbarTheory.W9Elliptic

Interior elliptic regularity for the first-order elliptic system `∂̄ ⊕ ϑ_g` on open subsets
`U ⊆ ℂⁿ` equipped with a smooth Hermitian metric `g` and smooth positive volume density `κ`
(blueprint `found:W9-elliptic`).
-/

set_option autoImplicit false

open Catlin Catlin.Standard.Algebra Catlin.Standard.Holomorphic
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ComplexOrder BigOperators

namespace Catlin.Standard.DbarTheory.W9Elliptic

/-! ## 1. Definitions, metric sharp/flat, `ϑ₀`, and Euclidean Bochner–Kodaira -/

section Defs

variable {n p q : ℕ}

/-- Scalar smooth compactly supported test function on an open set `U ⊆ ℂⁿ`. -/
def IsTestFnOn (U : Set (Cn n)) (ψ : Cn n → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U

/-- Local `L²` integrability of a `(p,q)`-form on an open set `U ⊆ ℂⁿ` (`v ∈ L²_{(p,q),loc}(U)`). -/
def IsL2LocForm (U : Set (Cn n)) (v : PQForm n p q) : Prop :=
  AEStronglyMeasurable v (volume.restrict U) ∧
    ∀ K : Set (Cn n), IsCompact K → K ⊆ U → IntegrableOn (fun z => ‖v z‖ ^ 2) K volume

/-- Degree `(p, q - 1) → (p, q)` coordinate `∂̄` (definitionally equal to `Catlin.C87.dbarCoordPred`). -/
noncomputable def dbarCoordPred (v : PQForm n p (q - 1)) : PQForm n p q :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (MultiIdx.erasePred J k.1 k.2)) z

/-- Distributional `∂̄ v = f` on an open set `U ⊆ ℂⁿ` (`IsWeakDbar` on `U`). -/
def IsWeakDbarOn (U : Set (Cn n)) (v : PQForm n p q) (f : PQForm n p (q + 1)) : Prop :=
  ∀ (I : MultiIdx n p) (J : MultiIdx n (q + 1)) (ψ : Cn n → ℂ),
    IsTestFnOn U ψ →
      (∫ z in U, PQForm.coeff f I J z * ψ z) =
        -(koszulSign p *
          ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 *
              ∫ z in U, PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z)

/-- Distributional formal adjoint `ϑ_g v = h` on `U ⊆ ℂⁿ` with respect to Hermitian metric `G` and
positive volume density `κ`: `(∂̄ ϕ, v)_{G,κ} = (ϕ, h)_{G,κ}` for all `ϕ ∈ C_c^∞(U, Λ^{p,q-1})`. -/
def IsWeakVarthetaOn (U : Set (Cn n)) (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ)
    (v : PQForm n p q) (h : PQForm n p (q - 1)) : Prop :=
  ∀ ϕ : PQForm n p (q - 1),
    ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ → tsupport ϕ ⊆ U →
      (∫ z in U, exteriorInner (G z) (dbarCoordPred ϕ z) (v z) * (κ z : ℂ)) =
        (∫ z in U, exteriorInner (G z) (ϕ z) (h z) * (κ z : ℂ))

/-- Metric raising map `♯_G : FormFiber n p q → FormFiber n p q` such that
`exteriorInner G f h = orthoInner f (metricSharp G h)`. -/
noncomputable def metricSharp (G : Matrix (Fin n) (Fin n) ℂ) (h : FormFiber n p q) :
    FormFiber n p q :=
  exteriorMap (G⁻¹).transpose G⁻¹ h

/-- Metric lowering map `♭_G : FormFiber n p q → FormFiber n p q`, inverse to `metricSharp G`. -/
noncomputable def metricFlat (G : Matrix (Fin n) (Fin n) ℂ) (c : FormFiber n p q) :
    FormFiber n p q :=
  exteriorMap G.transpose G c

/-- Classical coordinate formal adjoint `ϑ_g` of `∂̄` with respect to metric `G` and smooth positive
volume density `κ`, evaluated via `dz` on `ℂⁿ`. -/
noncomputable def formalAdjointCoord (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ)
    (u : PQForm n p q) : PQForm n p (q - 1) :=
  let tildeH : PQForm n p q := fun z => (κ z : ℂ) • metricSharp (G z) (u z)
  fun z =>
    ((κ z)⁻¹ : ℂ) •
      metricFlat (G z)
        (FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tildeH I k K) z)

/-- Constant-coefficient Euclidean formal adjoint `ϑ₀` of `∂̄` on `(p,q)`-forms. -/
noncomputable def vartheta0 (u : PQForm n p q) : PQForm n p (q - 1) :=
  PQForm.ofCoeff fun I K z =>
    -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar u I k K) z

/-- Degree `(p, q + 1) → (p, q)` companion of `vartheta0`, avoiding `q + 1 - 1` casts. -/
noncomputable def vartheta0Succ (u : PQForm n p (q + 1)) : PQForm n p q :=
  PQForm.ofCoeff fun I K z =>
    -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := q + 1) u I k K) z

/-- The pointwise fiber operator `M(z) = κ(z)⁻¹ ♭_{G(z)}` relating `v` and `ṽ = κ ♯_G v`. -/
noncomputable def MOp (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ) (z : Cn n)
    (f : FormFiber n p q) : FormFiber n p q :=
  ((κ z)⁻¹ : ℂ) • metricFlat (G z) f

/-- Explicit matrix entries of `MOp G κ z` in the canonical basis of `FormFiber n p q`. -/
noncomputable def MMat (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ) (z : Cn n)
    (a b : FormIdx n p q) : ℂ :=
  ((κ z)⁻¹ : ℂ) *
    ((G z).transpose.submatrix b.1.toTuple a.1.toTuple).det *
    ((G z).submatrix b.2.toTuple a.2.toTuple).det

end Defs

section MetricAlgebra

variable {n p q : ℕ}

@[simp] theorem dbarCoordPred_succ {r : ℕ} (v : PQForm n p r) :
    dbarCoordPred (q := r + 1) v = dbarCoord v := rfl

@[simp] theorem dbarCoordPred_zero_deg (v : PQForm n p (0 - 1)) :
    dbarCoordPred (q := 0) v = 0 := by
  apply PQForm.ext
  intro I J
  funext z
  have hJ : J = default := Subsingleton.elim J default
  subst hJ
  change koszulSign p *
    (∑ k ∈ (default : MultiIdx n 0).1.attach,
      wedgeSign (default : MultiIdx n 0).1 k.1 *
        dzbar k.1 (PQForm.coeff v I (MultiIdx.erasePred default k.1 k.2)) z) = 0
  simp

@[simp] theorem vartheta0_succ {r : ℕ} (u : PQForm n p (r + 1)) :
    vartheta0 (q := r + 1) u = vartheta0Succ u := rfl

@[simp] theorem vartheta0_zero_deg (u : PQForm n p 0) :
    vartheta0 (q := 0) u = 0 := by
  apply PQForm.ext
  intro I K
  funext z
  change -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := 0) u I k K) z = 0
  have h0 : ∀ k : Fin n, PQForm.prependBar (q := 0) u I k K = 0 := fun _ => rfl
  simp [h0, dz, dzDir]

@[simp] theorem formalAdjointCoord_zero_deg (G : Cn n → Matrix (Fin n) (Fin n) ℂ)
    (κ : Cn n → ℝ) (u : PQForm n p 0) :
    formalAdjointCoord G κ u = 0 := by
  funext z
  have h0 : ∀ (I : MultiIdx n p) (K : MultiIdx n 0) (k : Fin n),
      PQForm.prependBar (q := 0) (fun w => (κ w : ℂ) • metricSharp (G w) (u w)) I k K = 0 :=
    fun _ _ _ => rfl
  have hinner : (FormFiber.ofCoeff fun I K =>
      -koszulSign p *
        ∑ k : Fin n, dz k (PQForm.prependBar (q := 0)
          (fun w => (κ w : ℂ) • metricSharp (G w) (u w)) I k K) z :
      FormFiber n p (0 - 1)) = 0 := by
    apply FormFiber.ext
    intro I K
    simp only [FormFiber.coeff_ofCoeff, FormFiber.coeff_zero, h0, dz, dzDir]
    simp
  change ((κ z)⁻¹ : ℂ) • metricFlat (G z) _ = 0
  rw [hinner]
  apply FormFiber.ext
  intro I K
  simp [metricFlat, exteriorMap]

@[simp] theorem metricSharp_zero (G : Matrix (Fin n) (Fin n) ℂ) :
    metricSharp G (0 : FormFiber n p q) = 0 := by
  apply FormFiber.ext
  intro I J
  simp [metricSharp, exteriorMap]

@[simp] theorem metricFlat_zero (G : Matrix (Fin n) (Fin n) ℂ) :
    metricFlat G (0 : FormFiber n p q) = 0 := by
  apply FormFiber.ext
  intro I J
  simp [metricFlat, exteriorMap]

@[simp] theorem metricSharp_smul (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (h : FormFiber n p q) :
    metricSharp G (c • h) = c • metricSharp G h := by
  apply FormFiber.ext
  intro I J
  simp [metricSharp, exteriorMap, Finset.mul_sum, mul_left_comm, mul_comm]

@[simp] theorem metricFlat_smul (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (h : FormFiber n p q) :
    metricFlat G (c • h) = c • metricFlat G h := by
  apply FormFiber.ext
  intro I J
  simp [metricFlat, exteriorMap, Finset.mul_sum, mul_left_comm, mul_comm]

theorem metricSharp_add (G : Matrix (Fin n) (Fin n) ℂ) (h₁ h₂ : FormFiber n p q) :
    metricSharp G (h₁ + h₂) = metricSharp G h₁ + metricSharp G h₂ := by
  apply FormFiber.ext
  intro I J
  simp only [metricSharp, exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
  ring

theorem metricFlat_add (G : Matrix (Fin n) (Fin n) ℂ) (h₁ h₂ : FormFiber n p q) :
    metricFlat G (h₁ + h₂) = metricFlat G h₁ + metricFlat G h₂ := by
  apply FormFiber.ext
  intro I J
  simp only [metricFlat, exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
  ring

theorem metricSharp_metricFlat {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det)
    (c : FormFiber n p q) : metricSharp G (metricFlat G c) = c := by
  unfold metricSharp metricFlat
  rw [exteriorMap_comp]
  have h1 : G.transpose * (G⁻¹).transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul G hG, Matrix.transpose_one]
  have h2 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG
  rw [h1, h2, exteriorMap_one]

theorem metricFlat_metricSharp {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det)
    (h : FormFiber n p q) : metricFlat G (metricSharp G h) = h := by
  unfold metricSharp metricFlat
  rw [exteriorMap_comp]
  have h1 : (G⁻¹).transpose * G.transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv G hG, Matrix.transpose_one]
  have h2 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG
  rw [h1, h2, exteriorMap_one]

theorem exteriorInner_eq_orthoInner_metricSharp {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (f h : FormFiber n p q) :
    exteriorInner G f h = orthoInner f (metricSharp G h) := by
  have hGi : (G⁻¹).IsHermitian := by
    change (G⁻¹).conjTranspose = G⁻¹
    rw [Matrix.conjTranspose_nonsing_inv, hG.eq]
  have hGiT : ((G⁻¹).transpose).IsHermitian := by
    ext j k
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrFun (congrFun hGi k) j
  unfold exteriorInner orthoInner metricSharp exteriorMap
  simp only [FormFiber.coeff_ofCoeff, map_sum, map_mul,
    conj_det_submatrix_of_isHermitian hGi, conj_det_submatrix_of_isHermitian hGiT]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J' _ => ?_
  ring

theorem orthoInner_metricFlat_self {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (f : FormFiber n p q) :
    orthoInner f (metricFlat G f) = (exteriorNormSq G (metricFlat G f) : ℂ) := by
  have hdet : IsUnit G.det := by
    have hd := hG.det_pos
    rw [Complex.lt_def] at hd
    exact (Complex.ne_zero_of_re_pos hd.1).isUnit
  have h1 : exteriorInner G (metricFlat G f) (metricFlat G f) =
      orthoInner (metricFlat G f) f := by
    rw [exteriorInner_eq_orthoInner_metricSharp hG.isHermitian, metricSharp_metricFlat hdet]
  have him : (exteriorInner G (metricFlat G f) (metricFlat G f)).im = 0 :=
    exteriorInner_self_im hG.isHermitian _
  have h2 : orthoInner f (metricFlat G f) =
      conj (orthoInner (metricFlat G f) f) := by
    rw [orthoInner_eq_inner, orthoInner_eq_inner, inner_conj_symm]
  rw [h2, ← h1]
  apply Complex.ext
  · simp [exteriorNormSq]
  · simp [him]

theorem coeff_MOp (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ) (z : Cn n)
    (f : FormFiber n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber.coeff (MOp G κ z f) I J =
      ∑ a : FormIdx n p q, MMat G κ z (I, J) a * FormFiber.coeff f a.1 a.2 := by
  unfold MOp metricFlat exteriorMap MMat
  simp only [FormFiber.coeff_smul, FormFiber.coeff_ofCoeff, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
  ring

@[simp] theorem MOp_add (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ) (z : Cn n)
    (f₁ f₂ : FormFiber n p q) :
    MOp G κ z (f₁ + f₂) = MOp G κ z f₁ + MOp G κ z f₂ := by
  unfold MOp
  rw [metricFlat_add, smul_add]

@[simp] theorem MOp_smul (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ) (z : Cn n)
    (c : ℂ) (f : FormFiber n p q) :
    MOp G κ z (c • f) = c • MOp G κ z f := by
  unfold MOp
  rw [metricFlat_smul, smul_comm]

theorem MOp_apply_metricSharp {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det)
    {κ : ℝ} (hκ : κ ≠ 0) (f : FormFiber n p q) :
    ((κ⁻¹ : ℂ) • metricFlat G ((κ : ℂ) • metricSharp G f)) = f := by
  rw [metricFlat_smul, metricFlat_metricSharp hG, smul_smul]
  have h1 : (κ⁻¹ : ℂ) * (κ : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hκ, Complex.ofReal_one]
  rw [h1, one_smul]

theorem contDiffOn_MMat {U : Set (Cn n)} {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    (a b : FormIdx n p q) :
    ContDiffOn ℝ ∞ (fun z => MMat G κ z a b) U := by
  have hκc : ContDiffOn ℝ ∞ (fun z => ((κ z)⁻¹ : ℂ)) U := by
    have h1 := Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hκ.inv fun z hz => (hκ_pos z hz).ne')
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Pi.inv_apply, Complex.ofReal_inv] using h1
  have hd1 : ContDiffOn ℝ ∞ (fun z => ((G z).transpose.submatrix b.1.toTuple a.1.toTuple).det) U :=
    Cited.contDiffOn_matrix_det fun i j => hG (a.1.toTuple j) (b.1.toTuple i)
  have hd2 : ContDiffOn ℝ ∞ (fun z => ((G z).submatrix b.2.toTuple a.2.toTuple).det) U :=
    Cited.contDiffOn_matrix_det fun i j => hG (b.2.toTuple i) (a.2.toTuple j)
  exact (hκc.mul hd1).mul hd2

theorem continuousOn_MOp_apply {U : Set (Cn n)} {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z) :
    ContinuousOn (fun x : Cn n × FormFiber n p q => MOp G κ x.1 x.2) (U ×ˢ Set.univ) := by
  have hpi : ContinuousOn (fun x : Cn n × FormFiber n p q =>
      fun IJ : FormIdx n p q => (MOp G κ x.1 x.2).ofLp IJ) (U ×ˢ Set.univ) := by
    refine continuousOn_pi.mpr fun ⟨I, J⟩ => ?_
    have heq : (fun x : Cn n × FormFiber n p q => (MOp G κ x.1 x.2).ofLp (I, J)) =
        fun x => ∑ a : FormIdx n p q, MMat G κ x.1 (I, J) a * FormFiber.coeff x.2 a.1 a.2 := by
      funext x
      exact coeff_MOp G κ x.1 x.2 I J
    rw [heq]
    refine continuousOn_finsetSum Finset.univ fun a _ => ContinuousOn.mul ?_ ?_
    · exact (contDiffOn_MMat hG hκ hκ_pos (I, J) a).continuousOn.comp continuousOn_fst
        (fun _ hx => hx.1)
    · exact ((EuclideanSpace.proj a : FormFiber n p q →L[ℂ] ℂ).continuous.comp
        continuous_snd).continuousOn
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p q => ℂ)).symm.continuous.comp_continuousOn
    hpi

theorem exists_pos_lower_bound_MOp {U K : Set (Cn n)} (hK : IsCompact K) (hKU : K ⊆ U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ z ∈ K, ∀ f : FormFiber n p q,
        α₀ * ‖f‖ ^ 2 ≤ (orthoInner f (MOp G κ z f)).re := by
  by_cases hsub : Subsingleton (FormFiber n p q)
  · refine ⟨1, zero_lt_one, fun _ _ f => ?_⟩
    have hf0 : f = 0 := Subsingleton.elim f 0
    subst hf0
    simp [orthoInner]
  · have hnt : Nontrivial (FormFiber n p q) := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hKe : K = ∅
    · subst hKe
      exact ⟨1, zero_lt_one, fun _ hz => False.elim hz⟩
    · obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hKe
      obtain ⟨f₀, hf₀⟩ := exists_ne (0 : FormFiber n p q)
      let f₁ : FormFiber n p q := (‖f₀‖⁻¹ : ℝ) • f₀
      have hf₁ : f₁ ∈ Metric.sphere (0 : FormFiber n p q) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf₀)]
      let S := K ×ˢ Metric.sphere (0 : FormFiber n p q) 1
      have hSc : IsCompact S := hK.prod (isCompact_sphere _ _)
      have hSne : S.Nonempty := ⟨(z₀, f₁), hz₀, hf₁⟩
      let φ : Cn n × FormFiber n p q → ℝ := fun x => (orthoInner x.2 (MOp G κ x.1 x.2)).re
      have hMcont : ContinuousOn (fun x : Cn n × FormFiber n p q => MOp G κ x.1 x.2) S :=
        (continuousOn_MOp_apply hG hκ hκ_pos).mono (Set.prod_mono hKU (Set.subset_univ _))
      have hφcont : ContinuousOn φ S := by
        have hsum : (fun x : Cn n × FormFiber n p q => orthoInner x.2 (MOp G κ x.1 x.2)) =
            fun x => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              FormFiber.coeff x.2 I J * conj (FormFiber.coeff (MOp G κ x.1 x.2) I J) := rfl
        refine Complex.continuous_re.comp_continuousOn ?_
        rw [hsum]
        refine continuousOn_finsetSum Finset.univ fun I _ =>
          continuousOn_finsetSum Finset.univ fun J _ => ContinuousOn.mul ?_ ?_
        · exact ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp
            continuous_snd).continuousOn
        · exact Complex.conjCLE.continuous.comp_continuousOn
            ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_continuousOn
              hMcont)
      obtain ⟨⟨zmin, fmin⟩, hmem, hmin⟩ := hSc.exists_isMinOn hSne hφcont
      have hpos : 0 < φ (zmin, fmin) := by
        have hGz : (G zmin).PosDef := hG_pos zmin (hKU hmem.1)
        have hdet : IsUnit (G zmin).det := by
          have hd := hGz.det_pos
          rw [Complex.lt_def] at hd
          exact (Complex.ne_zero_of_re_pos hd.1).isUnit
        have hflat_ne : metricFlat (G zmin) fmin ≠ 0 := by
          intro h0
          have h1 := metricSharp_metricFlat hdet fmin
          rw [h0, metricSharp_zero] at h1
          have hnorm : ‖fmin‖ = 1 := mem_sphere_zero_iff_norm.mp hmem.2
          rw [← h1, norm_zero] at hnorm
          norm_num at hnorm
        have hnorm_pos := exteriorNormSq_pos hGz hflat_ne
        have hκpos := hκ_pos zmin (hKU hmem.1)
        have heq : φ (zmin, fmin) =
            (κ zmin)⁻¹ * exteriorNormSq (G zmin) (metricFlat (G zmin) fmin) := by
          simp only [φ, MOp]
          rw [orthoInner_eq_inner, inner_smul_left]
          have hconj : (starRingEnd ℂ) ((κ zmin : ℂ)⁻¹) = ((κ zmin : ℂ)⁻¹) := by
            rw [← Complex.ofReal_inv, Complex.conj_ofReal]
          have hsym := orthoInner_metricFlat_self hGz fmin
          have hsym' : inner ℂ (metricFlat (G zmin) fmin) fmin =
              (exteriorNormSq (G zmin) (metricFlat (G zmin) fmin) : ℂ) := by
            simpa [orthoInner_eq_inner] using hsym
          rw [hconj, hsym', ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [heq]
        exact mul_pos (inv_pos.mpr hκpos) hnorm_pos
      refine ⟨φ (zmin, fmin), hpos, fun z hz f => ?_⟩
      by_cases hf : f = 0
      · subst hf; simp [orthoInner]
      · have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
        let u : FormFiber n p q := (‖f‖⁻¹ : ℝ) • f
        have hu : u ∈ Metric.sphere (0 : FormFiber n p q) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
        have hzu : (z, u) ∈ S := ⟨hz, hu⟩
        have hle : φ (zmin, fmin) ≤ φ (z, u) := hmin hzu
        have hscale : φ (z, f) = ‖f‖ ^ 2 * φ (z, u) := by
          have hf_eq : f = (‖f‖ : ℂ) • u := by
            change f = (‖f‖ : ℂ) • ((‖f‖⁻¹ : ℝ) • f)
            rw [← Complex.coe_smul (‖f‖⁻¹ : ℝ) f, smul_smul, ← Complex.ofReal_mul,
              mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
          have hM_smul : MOp G κ z ((‖f‖ : ℂ) • u) = (‖f‖ : ℂ) • MOp G κ z u := by
            unfold MOp
            rw [metricFlat_smul, smul_comm]
          conv_lhs => rw [hf_eq]
          simp only [φ, hM_smul, orthoInner_eq_inner]
          rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          have hmul : (‖f‖ : ℂ) * ((‖f‖ : ℂ) * inner ℂ (MOp G κ z u) u) =
              ((‖f‖ ^ 2 : ℝ) : ℂ) * inner ℂ (MOp G κ z u) u := by
            push_cast; ring
          rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        change φ (zmin, fmin) * ‖f‖ ^ 2 ≤ φ (z, f)
        rw [hscale, mul_comm]
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg ‖f‖)

end MetricAlgebra

/-! ## 2. Euclidean Bochner–Kodaira identity and Gårding's inequality -/

section BochnerAndGarding

variable {n p q s : ℕ}

lemma dz_mul {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dz j (fun y => f y * g y) x = dz j f x * g x + f x * dz j g x := by
  simp only [dz_eq_dPartial]
  exact CConvexGromov.Standard.Mkh.dPartial_mul hf hg j

lemma dzbar_mul {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dzbar j (fun y => f y * g y) x = dzbar j f x * g x + f x * dzbar j g x := by
  simp only [dzbar_eq_dbarPartial]
  exact CConvexGromov.Standard.Mkh.dbarPartial_mul hf hg j

lemma dz_dzbar_comm_cn {f : Cn n → ℂ} (hf : ContDiff ℝ 2 f) (j k : Fin n) (x : Cn n) :
    dz j (dzbar k f) x = dzbar k (dz j f) x := by
  have h1 : dzbar k f = CConvexGromov.dbarPartial k f := funext fun y => dzbar_eq_dbarPartial k f y
  have h2 : dz j f = CConvexGromov.dPartial j f := funext fun y => dz_eq_dPartial j f y
  rw [dz_eq_dPartial, dzbar_eq_dbarPartial, h1, h2]
  exact CConvexGromov.dPartial_dbarPartial_comm hf j k x

lemma integral_dzbar_mul_eq_neg {ψ φ : Cn n → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (j : Fin n) :
    (∫ x, dzbar j ψ x * φ x) = -∫ x, ψ x * dzbar j φ x := by
  simp only [dzbar_eq_dbarPartial]
  exact CConvexGromov.integral_dbarPartial_mul_eq_neg isOpen_univ hψ.contDiffOn
    ⟨hφ, hφc, Set.subset_univ _⟩ j

lemma integral_dz_mul_eq_neg {ψ φ : Cn n → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (j : Fin n) :
    (∫ x, dz j ψ x * φ x) = -∫ x, ψ x * dz j φ x := by
  simp only [dz_eq_dPartial]
  exact CConvexGromov.integral_dPartial_mul_eq_neg isOpen_univ hψ.contDiffOn
    ⟨hφ, hφc, Set.subset_univ _⟩ j

lemma inner_dzbar_eq_neg_dz {f g : Cn n → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (j : Fin n) :
    (∫ x, dzbar j f x * conj (g x)) = -∫ x, f x * conj (dz j g x) := by
  have hg' : ContDiff ℝ ∞ (fun x => conj (g x)) := Complex.conjCLE.contDiff.comp hg
  have hgc' : HasCompactSupport (fun x => conj (g x)) := hgc.comp_left (map_zero _)
  have h := integral_dzbar_mul_eq_neg hf hg' hgc' j
  simpa [conj_dz] using h

lemma inner_dz_eq_neg_dzbar {f g : Cn n → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (j : Fin n) :
    (∫ x, dz j f x * conj (g x)) = -∫ x, f x * conj (dzbar j g x) := by
  have hg' : ContDiff ℝ ∞ (fun x => conj (g x)) := Complex.conjCLE.contDiff.comp hg
  have hgc' : HasCompactSupport (fun x => conj (g x)) := hgc.comp_left (map_zero _)
  have h := integral_dz_mul_eq_neg hf hg' hgc' j
  simpa [conj_dzbar] using h

lemma contDiff_coeff {φ : PQForm n p q} {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    ContDiff ℝ k (PQForm.coeff φ I J) :=
  ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hφ

lemma hasCompactSupport_coeff {φ : PQForm n p q} (hφ : HasCompactSupport φ)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    HasCompactSupport (PQForm.coeff φ I J) :=
  hφ.comp_left (map_zero (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ))

lemma tsupport_coeff_subset {φ : PQForm n p q} (I : MultiIdx n p) (J : MultiIdx n q) :
    tsupport (PQForm.coeff φ I J) ⊆ tsupport φ :=
  tsupport_comp_subset (map_zero (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ)) φ

lemma contDiff_dbarCoord {φ : PQForm n p q} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dbarCoord φ) :=
  contDiffOn_univ.mp (contDiffOn_dbarCoord_top isOpen_univ (contDiffOn_univ.mpr hφ))

lemma hasCompactSupport_dbarCoord {φ : PQForm n p q} (hφc : HasCompactSupport φ) :
    HasCompactSupport (dbarCoord φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun z hz => ?_
  by_contra hzn
  apply hz
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (dbarCoord φ) I J z = 0
  rw [dbarCoord_coeff]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
  have hk : z ∉ tsupport (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) :=
    fun hm => hzn (tsupport_coeff_subset _ _ hm)
  have hdz : dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z = 0 := by
    have hf0 : fderiv ℝ (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hk (tsupport_fderiv_subset ℝ hm))
    simp [dzbar, dzbarDir, hf0]
  rw [hdz, mul_zero]

lemma contDiff_vartheta0 {φ : PQForm n p q} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (vartheta0 φ) := by
  have hpi : ContDiff ℝ ∞ (fun z IJ => (vartheta0 φ z).ofLp IJ) := by
    refine contDiff_pi.mpr fun ⟨I, K⟩ => ?_
    change ContDiff ℝ ∞ (fun z => -koszulSign p *
        ∑ k : Fin n, dz k (PQForm.prependBar φ I k K) z)
    refine contDiff_const.mul (ContDiff.sum fun k _ => ?_)
    have hpre : ContDiff ℝ ∞ (PQForm.prependBar φ I k K) := by
      cases q with
      | zero =>
        change ContDiff ℝ ∞ (0 : Cn n → ℂ)
        exact contDiff_const
      | succ r =>
        by_cases hk : k ∈ K.1
        · have heq : PQForm.prependBar (q := r + 1) φ I k K = fun _ => 0 := by
            funext w
            simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
          rw [heq]; exact contDiff_const
        · have heq : PQForm.prependBar (q := r + 1) φ I k K =
              fun w => wedgeSign K.1 k *
                PQForm.coeff φ I (MultiIdx.insert k K hk) w := by
            funext w
            simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
            rw [formCoeffExt_of_notMem _ hk]
            rfl
          rw [heq]
          exact contDiff_const.mul (contDiff_coeff hφ I _)
    exact contDiffOn_univ.mp ((contDiffOn_univ.mpr hpre).dz isOpen_univ k)
  exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p (q - 1) => ℂ)).symm.toContinuousLinearMap.restrictScalars
    ℝ).contDiff.comp hpi

lemma hasCompactSupport_vartheta0 {φ : PQForm n p q} (hφc : HasCompactSupport φ) :
    HasCompactSupport (vartheta0 φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun z hz => ?_
  by_contra hzn
  apply hz
  apply FormFiber.ext
  intro I K
  change -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar φ I k K) z = 0
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
  have hsupp : z ∉ tsupport (PQForm.prependBar φ I k K) := by
    cases q with
    | zero =>
      change z ∉ tsupport (0 : Cn n → ℂ)
      simp
    | succ r =>
      by_cases hk : k ∈ K.1
      · have heq : PQForm.prependBar (q := r + 1) φ I k K = fun _ => 0 := by
          funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        rw [heq]; simp
      · have heq : PQForm.prependBar (q := r + 1) φ I k K =
            fun w => wedgeSign K.1 k * PQForm.coeff φ I (MultiIdx.insert k K hk) w := by
          funext w
          simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
          rw [formCoeffExt_of_notMem _ hk]
          rfl
        rw [heq]
        intro hm
        have hsub : tsupport (fun w => wedgeSign K.1 k * PQForm.coeff φ I (MultiIdx.insert k K hk) w) ⊆
            tsupport (PQForm.coeff φ I (MultiIdx.insert k K hk)) :=
          closure_mono fun w hw h0 => hw (mul_eq_zero_of_right (wedgeSign K.1 k) h0)
        exact hzn (tsupport_coeff_subset _ _ (hsub hm))
  have hf0 : fderiv ℝ (PQForm.prependBar φ I k K) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hsupp (tsupport_fderiv_subset ℝ hm))
  simp [dz, dzDir, hf0]

/-- Adjointness of `dbarCoord` and `vartheta0` on `C_c^∞(ℂⁿ)`:
`∫ ⟨∂̄ φ, ψ⟩_E = ∫ ⟨φ, ϑ₀ ψ⟩_E`. -/
theorem integral_orthoInner_dbarCoord_eq_vartheta0 {φ : PQForm n p s} {ψ : PQForm n p (s + 1)}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (∫ z, orthoInner (dbarCoord φ z) (ψ z)) =
      (∫ z, orthoInner (φ z) (vartheta0Succ ψ z)) := by
  have hintL : ∀ (I : MultiIdx n p) (J : MultiIdx n (s + 1)) (k : Fin n) (hk : k ∈ J.1),
      Integrable (fun z =>
        koszulSign p * wedgeSign J.1 k *
          dzbar k (PQForm.coeff φ I (MultiIdx.erase J k hk)) z *
          conj (PQForm.coeff ψ I J z)) volume := by
    intro I J k hk
    have h1 := ((contDiffOn_univ.mpr (contDiff_coeff hφ I (MultiIdx.erase J k hk))).dzbar
      isOpen_univ k).continuousOn
    have hc : Continuous (fun z => koszulSign p * wedgeSign J.1 k *
        dzbar k (PQForm.coeff φ I (MultiIdx.erase J k hk)) z * conj (PQForm.coeff ψ I J z)) :=
      (continuous_const.mul (continuousOn_univ.mp h1)).mul (Complex.conjCLE.continuous.comp
        (contDiff_coeff hψ I J).continuous)
    exact hc.integrable_of_hasCompactSupport
      ((hasCompactSupport_coeff hψc I J).comp_left (map_zero _)).mul_left
  have hintR : ∀ (I : MultiIdx n p) (K : MultiIdx n s) (k : Fin n),
      Integrable (fun z =>
        PQForm.coeff φ I K z *
          conj (-koszulSign p * dz k (PQForm.prependBar (q := s + 1) ψ I k K) z)) volume := by
    intro I K k
    have hpre : ContDiff ℝ ∞ (PQForm.prependBar (q := s + 1) ψ I k K) := by
      by_cases hk : k ∈ K.1
      · have heq : PQForm.prependBar (q := s + 1) ψ I k K = fun _ => 0 := by
          funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        rw [heq]; exact contDiff_const
      · have heq : PQForm.prependBar (q := s + 1) ψ I k K =
            fun w => wedgeSign K.1 k * PQForm.coeff ψ I (MultiIdx.insert k K hk) w := by
          funext w
          simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
          rw [formCoeffExt_of_notMem _ hk]
          rfl
        rw [heq]; exact contDiff_const.mul (contDiff_coeff hψ I _)
    have hdz := continuousOn_univ.mp ((contDiffOn_univ.mpr hpre).dz isOpen_univ k).continuousOn
    have hc : Continuous (fun z => PQForm.coeff φ I K z *
        conj (-koszulSign p * dz k (PQForm.prependBar (q := s + 1) ψ I k K) z)) :=
      (contDiff_coeff hφ I K).continuous.mul
        (Complex.conjCLE.continuous.comp (continuous_const.mul hdz))
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_coeff hφc I K).mul_right
  have hLHS : (∫ z, orthoInner (dbarCoord φ z) (ψ z)) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n (s + 1), ∑ k ∈ J.1.attach,
        koszulSign p * wedgeSign J.1 k.1 *
          ∫ z, dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z *
            conj (PQForm.coeff ψ I J z) := by
    have heq : (fun z => orthoInner (dbarCoord φ z) (ψ z)) =
        fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n (s + 1), ∑ k ∈ J.1.attach,
          koszulSign p * wedgeSign J.1 k.1 *
            dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z *
            conj (PQForm.coeff ψ I J z) := by
      funext z
      unfold orthoInner
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      change PQForm.coeff (dbarCoord φ) I J z * conj (PQForm.coeff ψ I J z) = _
      rw [dbarCoord_coeff, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq, integral_finsetSum _ fun I _ =>
      integrable_finsetSum _ fun J _ => integrable_finsetSum _ fun k _ => hintL I J k.1 k.2]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [integral_finsetSum _ fun J _ => integrable_finsetSum _ fun k _ => hintL I J k.1 k.2]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [integral_finsetSum _ fun k _ => hintL I J k.1 k.2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => by ring)
  have hRHS : (∫ z, orthoInner (φ z) (vartheta0Succ ψ z)) =
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n s, ∑ k : Fin n,
        (-koszulSign p) *
          ∫ z, PQForm.coeff φ I K z *
            conj (dz k (PQForm.prependBar (q := s + 1) ψ I k K) z) := by
    have heq : (fun z => orthoInner (φ z) (vartheta0Succ ψ z)) =
        fun z => ∑ I : MultiIdx n p, ∑ K : MultiIdx n s, ∑ k : Fin n,
          PQForm.coeff φ I K z *
            conj (-koszulSign p * dz k (PQForm.prependBar (q := s + 1) ψ I k K) z) := by
      funext z
      unfold orthoInner
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
      change PQForm.coeff φ I K z * conj (PQForm.coeff (vartheta0Succ ψ) I K z) = _
      have hvc : PQForm.coeff (vartheta0Succ ψ) I K z =
          -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := s + 1) ψ I k K) z := rfl
      rw [hvc, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        simp only [map_neg, map_mul]
    rw [heq, integral_finsetSum _ fun I _ =>
      integrable_finsetSum _ fun K _ => integrable_finsetSum _ fun k _ => hintR I K k]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [integral_finsetSum _ fun K _ => integrable_finsetSum _ fun k _ => hintR I K k]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [integral_finsetSum _ fun k _ => hintR I K k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [map_neg, map_mul, conj_koszulSign]
    ring
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MultiIdx.sum_attach_eq_sum_insert (n := n) (q := s)
    (fun k J hk => koszulSign p * wedgeSign J.1 k *
      ∫ z, dzbar k (PQForm.coeff φ I (MultiIdx.erase J k hk)) z * conj (PQForm.coeff ψ I J z))]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ K.1
  · have hpre0 : PQForm.prependBar (q := s + 1) ψ I k K = 0 := by
      funext w
      simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
    simp [hk, hpre0, dz, dzDir]
  · rw [dite_eq_left_of_eq_true (eq_true hk)]
    simp only [MultiIdx.erase_insert]
    have hpre : PQForm.prependBar (q := s + 1) ψ I k K =
        fun w => wedgeSign K.1 k * PQForm.coeff ψ I (MultiIdx.insert k K hk) w := by
      funext w
      simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
      rw [formCoeffExt_of_notMem _ hk]
      rfl
    have hdz_pre : ∀ w, dz k (PQForm.prependBar (q := s + 1) ψ I k K) w =
        wedgeSign K.1 k * dz k (PQForm.coeff ψ I (MultiIdx.insert k K hk)) w := fun w => by
      rw [hpre]
      have hd := (contDiff_coeff hψ I (MultiIdx.insert k K hk)).differentiable (by simp) w
      rw [dz_mul (differentiableAt_const _) hd, dz_const, zero_mul, zero_add]
    have hibp := inner_dzbar_eq_neg_dz ((contDiff_coeff hφ I K).of_le (by simp))
      (contDiff_coeff hψ I (MultiIdx.insert k K hk))
      (hasCompactSupport_coeff hψc I (MultiIdx.insert k K hk)) k
    simp_rw [hdz_pre, map_mul, conj_wedgeSign]
    have hws : wedgeSign (MultiIdx.insert k K hk).1 k = wedgeSign K.1 k := by
      change wedgeSign (Insert.insert k K.1) k = wedgeSign K.1 k
      exact wedgeSign_insert_self K.1 k
    rw [hws, hibp]
    have hpull : (∫ z, PQForm.coeff φ I K z *
        (wedgeSign K.1 k * conj (dz k (PQForm.coeff ψ I (MultiIdx.insert k K hk)) z))) =
        wedgeSign K.1 k * ∫ z, PQForm.coeff φ I K z *
          conj (dz k (PQForm.coeff ψ I (MultiIdx.insert k K hk)) z) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [hpull]
    ring

/-- Pointwise Bochner–Kodaira / Box identity on `(p, s)`-forms (`CConvexGromov.Paper.lem_18_23_11`
generalized to arbitrary `p, s : ℕ`, including `s = 0`). -/
theorem dbarCoord_vartheta0_add_vartheta0Succ_dbarCoord {ψ : PQForm n p s}
    (hψ : ContDiff ℝ 2 ψ) (I : MultiIdx n p) (J : MultiIdx n s) (z : Cn n) :
    PQForm.coeff (dbarCoordPred (q := s) (vartheta0 ψ)) I J z +
      PQForm.coeff (vartheta0Succ (dbarCoord ψ)) I J z =
        -∑ k : Fin n, dz k (dzbar k (PQForm.coeff ψ I J)) z := by
  cases s with
  | zero =>
    have hJ : J = default := Subsingleton.elim J default
    subst hJ
    have hv0 : vartheta0 (q := 0) ψ = 0 := vartheta0_zero_deg ψ
    rw [hv0, dbarCoordPred_zero_deg, PQForm.coeff_zero, Pi.zero_apply, zero_add]
    change -koszulSign p * ∑ k : Fin n,
        dz k (PQForm.prependBar (q := 1) (dbarCoord ψ) I k default) z = _
    have hpre : ∀ k : Fin n, PQForm.prependBar (q := 1) (dbarCoord ψ) I k default =
        fun w => koszulSign p * dzbar k (PQForm.coeff ψ I default) w := by
      intro k
      funext w
      have hk : k ∉ (default : MultiIdx n 0).1 := by simp
      simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
        formCoeffExt_of_notMem _ hk]
      change wedgeSign (default : MultiIdx n 0).1 k *
          PQForm.coeff (dbarCoord ψ) I (MultiIdx.insert k (default : MultiIdx n 0) hk) w = _
      rw [dbarCoord_coeff]
      have hws : wedgeSign (default : MultiIdx n 0).1 k = 1 := by simp
      have hws2 : wedgeSign ({k} : Finset (Fin n)) k = 1 := by
        rw [wedgeSign_def]
        have hf : ({k} : Finset (Fin n)).filter (· < k) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun x hx => not_lt_of_ge (Finset.mem_singleton.mp hx ▸ le_rfl)
        simp [hf]
      have hins : (MultiIdx.insert k (default : MultiIdx n 0) hk).1 = {k} := rfl
      have hsum : (∑ m ∈ (MultiIdx.insert k (default : MultiIdx n 0) hk).1.attach,
          wedgeSign (MultiIdx.insert k (default : MultiIdx n 0) hk).1 m.1 *
            dzbar m.1 (PQForm.coeff ψ I (MultiIdx.erase _ m.1 m.2)) w) =
          dzbar k (PQForm.coeff ψ I default) w := by
        have her : ∀ (m : Fin n) (hm : m ∈ (MultiIdx.insert k (default : MultiIdx n 0) hk).1),
            MultiIdx.erase (MultiIdx.insert k (default : MultiIdx n 0) hk) m hm = default :=
          fun _ _ => Subsingleton.elim _ _
        have hws_ins : wedgeSign (MultiIdx.insert k (default : MultiIdx n 0) hk).1 = wedgeSign ({k} : Finset (Fin n)) :=
          congrArg wedgeSign hins
        have h1 : (∑ m ∈ (MultiIdx.insert k (default : MultiIdx n 0) hk).1.attach,
            wedgeSign (MultiIdx.insert k (default : MultiIdx n 0) hk).1 m.1 *
              dzbar m.1 (PQForm.coeff ψ I (MultiIdx.erase _ m.1 m.2)) w) =
            ∑ m ∈ (MultiIdx.insert k (default : MultiIdx n 0) hk).1.attach,
              wedgeSign {k} m.1 * dzbar m.1 (PQForm.coeff ψ I default) w :=
          Finset.sum_congr rfl fun m _ => by rw [her m.1 m.2, hws_ins]
        rw [h1, Finset.sum_attach (MultiIdx.insert k (default : MultiIdx n 0) hk).1
          (fun m => wedgeSign {k} m * dzbar m (PQForm.coeff ψ I default) w),
          hins, Finset.sum_singleton, hws2, one_mul]
      rw [hsum, hws, one_mul]
    have hdz : ∀ k : Fin n,
        dz k (PQForm.prependBar (q := 1) (dbarCoord ψ) I k default) z =
          koszulSign p * dz k (dzbar k (PQForm.coeff ψ I default)) z := by
      intro k
      rw [hpre k]
      have hc1 : ContDiff ℝ 1 (dzbar k (PQForm.coeff ψ I default)) := by
        have heq : dzbar k (PQForm.coeff ψ I default) =
            CConvexGromov.dbarPartial k (PQForm.coeff ψ I default) :=
          funext fun w => dzbar_eq_dbarPartial k _ w
        rw [heq]
        exact CConvexGromov.contDiff_dbarPartial (contDiff_coeff hψ I default) (by norm_num) k
      have hd := (hc1.differentiable one_ne_zero) z
      rw [dz_mul (differentiableAt_const _) hd, dz_const, zero_mul, zero_add]
    simp_rw [hdz, ← Finset.mul_sum]
    have hkk : -koszulSign p * (koszulSign p *
        ∑ k : Fin n, dz k (dzbar k (PQForm.coeff ψ I default)) z) =
        -(koszulSign p * koszulSign p) *
          ∑ k : Fin n, dz k (dzbar k (PQForm.coeff ψ I default)) z := by ring
    rw [hkk, koszulSign_mul_self, neg_one_mul]
  | succ r =>
    let frm : CConvexGromov.Standard.Mkh.CForm n (r + 1) := fun K w => PQForm.coeff ψ I K w
    have hfrm : ∀ K, ContDiff ℝ 2 (frm K) := fun K => contDiff_coeff hψ I K
    have h11 := CConvexGromov.Paper.lem_18_23_11 frm hfrm J z
    have hc1 : ∀ K w, PQForm.coeff (vartheta0 ψ) I K w =
        koszulSign p * CConvexGromov.Standard.Mkh.thetaC frm K w := by
      intro K w
      change -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := r + 1) ψ I k K) w =
        koszulSign p * (-∑ j : Fin n, CConvexGromov.dPartial j (CConvexGromov.Standard.Mkh.cext frm j K) w)
      have hcext : ∀ j : Fin n, PQForm.prependBar (q := r + 1) ψ I j K =
          CConvexGromov.Standard.Mkh.cext frm j K := by
        intro j
        funext y
        simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
          CConvexGromov.Standard.Mkh.cext]
        rfl
      simp_rw [hcext, Catlin.dz_eq_dPartial]
      ring
    have hT1 : PQForm.coeff (dbarCoordPred (q := r + 1) (vartheta0 ψ)) I J z =
        koszulSign p * koszulSign p *
          CConvexGromov.classicalDbarCoeff (CConvexGromov.Standard.Mkh.thetaC frm) J z := by
      change PQForm.coeff (dbarCoord (vartheta0 ψ)) I J z = _
      rw [dbarCoord_coeff]
      have htheta1 : ∀ K, ContDiff ℝ 1 (CConvexGromov.Standard.Mkh.thetaC frm K) := by
        intro K
        change ContDiff ℝ 1 (fun w => -∑ j : Fin n,
            CConvexGromov.dPartial j (CConvexGromov.Standard.Mkh.cext frm j K) w)
        refine ContDiff.neg (ContDiff.sum fun j _ => ?_)
        have hcext : ContDiff ℝ 2 (CConvexGromov.Standard.Mkh.cext frm j K) := by
          by_cases hj : j ∈ K.1
          · have : CConvexGromov.Standard.Mkh.cext frm j K = 0 := by
              funext w; simp [CConvexGromov.Standard.Mkh.cext, CConvexGromov.formCoeffExt, hj]
            rw [this]; exact contDiff_const
          · have : CConvexGromov.Standard.Mkh.cext frm j K =
                fun w => wedgeSign K.1 j * frm (MultiIdx.insert j K hj) w := by
              funext w
              simp only [CConvexGromov.Standard.Mkh.cext, CConvexGromov.formCoeffExt, hj]
              rfl
            rw [this]; exact contDiff_const.mul (hfrm _)
        exact CConvexGromov.contDiff_dPartial hcext (by norm_num) j
      have hdzbar : ∀ k : {x : Fin n // x ∈ J.1},
          dzbar k.1 (PQForm.coeff (vartheta0 ψ) I (MultiIdx.erase J k.1 k.2)) z =
            koszulSign p * dzbar k.1
              (CConvexGromov.Standard.Mkh.thetaC frm (MultiIdx.erase J k.1 k.2)) z := by
        intro k
        have hfn : PQForm.coeff (vartheta0 ψ) I (MultiIdx.erase J k.1 k.2) =
            fun w => koszulSign p *
              CConvexGromov.Standard.Mkh.thetaC frm (MultiIdx.erase J k.1 k.2) w :=
          funext fun w => hc1 _ w
        rw [hfn]
        have hd := ((htheta1 (MultiIdx.erase J k.1 k.2)).differentiable one_ne_zero) z
        rw [dzbar_mul (differentiableAt_const _) hd, dzbar_const, zero_mul, zero_add]
      have hsum_eq : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            dzbar k.1 (PQForm.coeff (vartheta0 ψ) I (MultiIdx.erase J k.1 k.2)) z) =
          ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * (koszulSign p * dzbar k.1
            (CConvexGromov.Standard.Mkh.thetaC frm (MultiIdx.erase J k.1 k.2)) z) :=
        Finset.sum_congr rfl fun k _ => by rw [hdzbar k]
      rw [hsum_eq]
      have hcd : CConvexGromov.classicalDbarCoeff (CConvexGromov.Standard.Mkh.thetaC frm) J z =
          ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            CConvexGromov.dbarPartial k.1
              (CConvexGromov.Standard.Mkh.thetaC frm (MultiIdx.erase J k.1 k.2)) z := rfl
      rw [hcd, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Catlin.dzbar_eq_dbarPartial]
      ring
    have hT2 : PQForm.coeff (vartheta0Succ (dbarCoord ψ)) I J z =
        koszulSign p * koszulSign p *
          CConvexGromov.Standard.Mkh.thetaC (CConvexGromov.classicalDbarCoeff frm) J z := by
      change -koszulSign p * ∑ k : Fin n,
          dz k (PQForm.prependBar (q := r + 1 + 1) (dbarCoord ψ) I k J) z =
        koszulSign p * koszulSign p *
          (-∑ j : Fin n, CConvexGromov.dPartial j
            (CConvexGromov.Standard.Mkh.cext (CConvexGromov.classicalDbarCoeff frm) j J) z)
      have hpre2 : ∀ k : Fin n, PQForm.prependBar (q := r + 1 + 1) (dbarCoord ψ) I k J =
          fun w => koszulSign p *
            CConvexGromov.Standard.Mkh.cext (CConvexGromov.classicalDbarCoeff frm) k J w := by
        intro k
        funext w
        simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
        by_cases hk : k ∈ J.1
        · simp [formCoeffExt_of_mem, CConvexGromov.Standard.Mkh.cext, CConvexGromov.formCoeffExt, hk]
        · simp only [formCoeffExt_of_notMem _ hk, CConvexGromov.Standard.Mkh.cext,
            CConvexGromov.formCoeffExt, hk, ↓reduceDIte]
          have hdbar : PQForm.coeff (dbarCoord ψ) I (MultiIdx.insert k J hk) w =
              koszulSign p * CConvexGromov.classicalDbarCoeff frm (MultiIdx.insert k J hk) w := by
            rw [dbarCoord_coeff]
            simp only [CConvexGromov.classicalDbarCoeff, Catlin.dzbar_eq_dbarPartial, frm]
          change wedgeSign J.1 k * PQForm.coeff (dbarCoord ψ) I (MultiIdx.insert k J hk) w =
            koszulSign p * (wedgeSign J.1 k * CConvexGromov.classicalDbarCoeff frm
              (MultiIdx.insert k J hk) w)
          rw [hdbar]
          ring
      have hcdbar1 : ∀ L : MultiIdx n (r + 2),
          ContDiff ℝ 1 (CConvexGromov.classicalDbarCoeff frm L) :=
        CConvexGromov.Standard.Mkh.contDiff_classicalDbarCoeff hfrm
      have hdz2 : ∀ k : Fin n,
          dz k (PQForm.prependBar (q := r + 1 + 1) (dbarCoord ψ) I k J) z =
            koszulSign p * CConvexGromov.dPartial k
              (CConvexGromov.Standard.Mkh.cext (CConvexGromov.classicalDbarCoeff frm) k J) z := by
        intro k
        rw [hpre2 k]
        have hcext1 : ContDiff ℝ 1
            (CConvexGromov.Standard.Mkh.cext (CConvexGromov.classicalDbarCoeff frm) k J) := by
          by_cases hk : k ∈ J.1
          · have : CConvexGromov.Standard.Mkh.cext (CConvexGromov.classicalDbarCoeff frm) k J = 0 := by
              funext w; simp [CConvexGromov.Standard.Mkh.cext, CConvexGromov.formCoeffExt, hk]
            rw [this]; exact contDiff_const
          · have : CConvexGromov.Standard.Mkh.cext (CConvexGromov.classicalDbarCoeff frm) k J =
                fun w => wedgeSign J.1 k * CConvexGromov.classicalDbarCoeff frm
                  (MultiIdx.insert k J hk) w := by
              funext w
              simp only [CConvexGromov.Standard.Mkh.cext, CConvexGromov.formCoeffExt, hk]
              rfl
            rw [this]; exact contDiff_const.mul (hcdbar1 _)
        have hd := (hcext1.differentiable one_ne_zero) z
        rw [dz_mul (differentiableAt_const _) hd, dz_const, zero_mul, zero_add, Catlin.dz_eq_dPartial]
      simp_rw [hdz2, ← Finset.mul_sum]
      ring
    simp only [hT1, hT2, koszulSign_mul_self, one_mul]
    rw [h11]
    have hdzbar_eq : ∀ x : Fin n, dzbar x (PQForm.coeff ψ I J) =
        CConvexGromov.dbarPartial x (PQForm.coeff ψ I J) :=
      fun x => funext fun w => Catlin.dzbar_eq_dbarPartial x _ w
    simp only [frm, hdzbar_eq, Catlin.dz_eq_dPartial]

private lemma hasCompactSupport_dz {f : Cn n → ℂ} (hfc : HasCompactSupport f) (j : Fin n) :
    HasCompactSupport (dz j f) :=
  (hfc.fderiv ℝ).mono' fun z hz => by
    by_contra hzn
    apply hz
    have hf0 : fderiv ℝ f z = 0 := image_eq_zero_of_notMem_tsupport hzn
    simp [dz, dzDir, hf0]

private lemma hasCompactSupport_dzbar {f : Cn n → ℂ} (hfc : HasCompactSupport f) (j : Fin n) :
    HasCompactSupport (dzbar j f) :=
  (hfc.fderiv ℝ).mono' fun z hz => by
    by_contra hzn
    apply hz
    have hf0 : fderiv ℝ f z = 0 := image_eq_zero_of_notMem_tsupport hzn
    simp [dzbar, dzbarDir, hf0]

private lemma hasCompactSupport_norm_sq {E : Type*} [NormedAddCommGroup E] {f : Cn n → E}
    (hf : HasCompactSupport f) : HasCompactSupport (fun z => ‖f z‖ ^ 2) :=
  hf.mono' fun z hz => by
    by_contra hzn
    apply hz
    change ‖f z‖ ^ 2 = 0
    rw [image_eq_zero_of_notMem_tsupport hzn]
    simp

private lemma integrable_norm_sq_dz {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (k : Fin n) :
    Integrable (fun z => ‖dz k f z‖ ^ 2) volume :=
  ((continuousOn_univ.mp ((contDiffOn_univ.mpr hf).dz isOpen_univ k).continuousOn).norm.pow 2
    ).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq (hasCompactSupport_dz hfc k))

private lemma integrable_norm_sq_dzbar {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (k : Fin n) :
    Integrable (fun z => ‖dzbar k f z‖ ^ 2) volume :=
  ((continuousOn_univ.mp ((contDiffOn_univ.mpr hf).dzbar isOpen_univ k).continuousOn).norm.pow 2
    ).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq (hasCompactSupport_dzbar hfc k))

private lemma norm_sq_formFiber (f : FormFiber n p s) :
    ‖f‖ ^ 2 = ∑ I : MultiIdx n p, ∑ J : MultiIdx n s, ‖FormFiber.coeff f I J‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : FormIdx n p s => ℂ)]
  exact Fintype.sum_prod_type _

private lemma dzbar_add {f g : Cn n → ℂ} {z : Cn n} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (k : Fin n) :
    dzbar k (fun w => f w + g w) z = dzbar k f z + dzbar k g z := by
  have hfd := (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv
  rw [dzbar, dzbarDir, hfd, dzbar, dzbarDir, dzbar, dzbarDir]
  simp only [add_apply]
  ring

private lemma dzbar_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → Cn n → ℂ) {z : Cn n}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) (k : Fin n) :
    dzbar k (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, dzbar k (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hf0 : fderiv ℝ (Function.const (Cn n) (0 : ℂ)) z = 0 := by rw [fderiv_const]; rfl
    change dzbar k (Function.const (Cn n) (0 : ℂ)) z = 0
    simp [dzbar, dzbarDir]
  | insert a s ha ih =>
    have hF' : ∀ i ∈ s, DifferentiableAt ℝ (F i) z := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun w => ∑ i ∈ insert a s, F i w) = fun w => F a w + ∑ i ∈ s, F i w := by
      funext w
      exact Finset.sum_insert ha
    have hda : DifferentiableAt ℝ (F a) z := hF a (Finset.mem_insert_self a s)
    have hds : DifferentiableAt ℝ (fun w => ∑ i ∈ s, F i w) z :=
      DifferentiableAt.fun_sum hF'
    rw [hsum_eq, dzbar_add hda hds k, ih hF', Finset.sum_insert ha]

/-- Euclidean Bochner–Kodaira identity for `C_c^∞(ℂⁿ, Λ^{p,s})` forms:
`∑_{k,I,J} ∫ ∂̄_k φ_{IJ} conj(∂̄_k ψ_{IJ}) = ∫ ⟨∂̄ φ, ∂̄ ψ⟩_E + ∫ ⟨ϑ₀ φ, ϑ₀ ψ⟩_E`. -/
theorem bochner_kodaira_euclid {φ ψ : PQForm n p s}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
      ∫ z, dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)) =
      (∫ z, orthoInner (dbarCoord φ z) (dbarCoord ψ z)) +
        (∫ z, orthoInner (vartheta0 φ z) (vartheta0 ψ z)) := by
  have hint_ibp : ∀ (k : Fin n) (I : MultiIdx n p) (J : MultiIdx n s),
      (∫ z, dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)) =
        -∫ z, PQForm.coeff φ I J z * conj (dz k (dzbar k (PQForm.coeff ψ I J)) z) := by
    intro k I J
    have hdzbar : ContDiff ℝ ∞ (dzbar k (PQForm.coeff ψ I J)) :=
      contDiffOn_univ.mp ((contDiffOn_univ.mpr (contDiff_coeff hψ I J)).dzbar isOpen_univ k)
    have hdzbar_c : HasCompactSupport (dzbar k (PQForm.coeff ψ I J)) :=
      hasCompactSupport_dzbar (hasCompactSupport_coeff hψc I J) k
    exact inner_dzbar_eq_neg_dz ((contDiff_coeff hφ I J).of_le (by simp)) hdzbar hdzbar_c k
  have hint_sum : ∀ (I : MultiIdx n p) (J : MultiIdx n s) (k : Fin n),
      Integrable (fun z => PQForm.coeff φ I J z *
        conj (dz k (dzbar k (PQForm.coeff ψ I J)) z)) volume := by
    intro I J k
    have hdz : ContDiff ℝ ∞ (dz k (dzbar k (PQForm.coeff ψ I J))) :=
      contDiffOn_univ.mp
        (((contDiffOn_univ.mpr (contDiff_coeff hψ I J)).dzbar isOpen_univ k).dz isOpen_univ k)
    have hc : Continuous (fun z => PQForm.coeff φ I J z *
        conj (dz k (dzbar k (PQForm.coeff ψ I J)) z)) :=
      (contDiff_coeff hφ I J).continuous.mul (Complex.conjCLE.continuous.comp hdz.continuous)
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_coeff hφc I J).mul_right
  have hLHS : (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
        ∫ z, dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)) =
      ∫ z, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
        PQForm.coeff φ I J z *
          conj (-∑ k : Fin n, dz k (dzbar k (PQForm.coeff ψ I J)) z) := by
    simp_rw [hint_ibp]
    rw [Finset.sum_comm]
    have h1 : ∀ I : MultiIdx n p,
        (∑ k : Fin n, ∑ J : MultiIdx n s,
          -∫ z, PQForm.coeff φ I J z * conj (dz k (dzbar k (PQForm.coeff ψ I J)) z)) =
        ∑ J : MultiIdx n s, ∑ k : Fin n,
          -∫ z, PQForm.coeff φ I J z * conj (dz k (dzbar k (PQForm.coeff ψ I J)) z) :=
      fun I => Finset.sum_comm
    simp_rw [h1]
    simp only [Finset.sum_neg_distrib]
    simp_rw [← integral_finsetSum _ fun k _ => hint_sum _ _ k,
      ← integral_finsetSum _ fun J _ => integrable_finsetSum _ fun k _ => hint_sum _ J k,
      ← integral_finsetSum _ fun I _ =>
        integrable_finsetSum _ fun J _ => integrable_finsetSum _ fun k _ => hint_sum I J k]
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Finset.sum_neg_distrib, map_neg, map_sum, mul_neg, Finset.mul_sum]
  rw [hLHS]
  have hbox : (fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
        PQForm.coeff φ I J z *
          conj (-∑ k : Fin n, dz k (dzbar k (PQForm.coeff ψ I J)) z)) =
      fun z => orthoInner (φ z) (dbarCoordPred (q := s) (vartheta0 ψ) z) +
        orthoInner (φ z) (vartheta0Succ (dbarCoord ψ) z) := by
    funext z
    unfold orthoInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hpt := dbarCoord_vartheta0_add_vartheta0Succ_dbarCoord (hψ.of_le (by simp)) I J z
    change PQForm.coeff φ I J z * conj (-∑ k : Fin n, dz k (dzbar k (PQForm.coeff ψ I J)) z) =
      PQForm.coeff φ I J z * conj (PQForm.coeff (dbarCoordPred (q := s) (vartheta0 ψ)) I J z) +
      PQForm.coeff φ I J z * conj (PQForm.coeff (vartheta0Succ (dbarCoord ψ)) I J z)
    rw [← hpt, map_add, mul_add]
  have hcd_pred : ContDiff ℝ ∞ (dbarCoordPred (q := s) (vartheta0 ψ)) := by
    cases s with
    | zero =>
      rw [vartheta0_zero_deg, dbarCoordPred_zero_deg]
      exact contDiff_const
    | succ r =>
      exact contDiff_dbarCoord (contDiff_vartheta0 hψ)
  have hiA : Integrable (fun z => orthoInner (φ z) (dbarCoordPred (q := s) (vartheta0 ψ) z)) volume := by
    have hc : Continuous (fun z => orthoInner (φ z) (dbarCoordPred (q := s) (vartheta0 ψ) z)) := by
      unfold orthoInner
      exact continuous_finsetSum Finset.univ fun I _ =>
        continuous_finsetSum Finset.univ fun J _ =>
          (contDiff_coeff hφ I J).continuous.mul
            (Complex.conjCLE.continuous.comp (contDiff_coeff hcd_pred I J).continuous)
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun z hz => ?_
    by_contra hzn
    apply hz
    have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hzn
    simp [orthoInner, hφ0]
  have hiB : Integrable (fun z => orthoInner (φ z) (vartheta0Succ (dbarCoord ψ) z)) volume := by
    have hc : Continuous (fun z => orthoInner (φ z) (vartheta0Succ (dbarCoord ψ) z)) := by
      unfold orthoInner
      exact continuous_finsetSum Finset.univ fun I _ =>
        continuous_finsetSum Finset.univ fun J _ =>
          (contDiff_coeff hφ I J).continuous.mul
            (Complex.conjCLE.continuous.comp
              (contDiff_coeff (contDiff_vartheta0 (contDiff_dbarCoord hψ)) I J).continuous)
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun z hz => ?_
    by_contra hzn
    apply hz
    have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hzn
    simp [orthoInner, hφ0]
  rw [hbox, integral_add hiA hiB]
  have hterm1 : (∫ z, orthoInner (φ z) (dbarCoordPred (q := s) (vartheta0 ψ) z)) =
      ∫ z, orthoInner (vartheta0 φ z) (vartheta0 ψ z) := by
    cases s with
    | zero =>
      rw [dbarCoordPred_zero_deg, vartheta0_zero_deg]
      simp [orthoInner]
    | succ r =>
      have hconj1 : ∀ z, orthoInner (φ z) (dbarCoord (vartheta0 ψ) z) =
          conj (orthoInner (dbarCoord (vartheta0 ψ) z) (φ z)) := fun z => by
        rw [orthoInner_eq_inner, orthoInner_eq_inner, inner_conj_symm]
      have hconj2 : ∀ z, orthoInner (vartheta0 φ z) (vartheta0 ψ z) =
          conj (orthoInner (vartheta0 ψ z) (vartheta0 φ z)) := fun z => by
        rw [orthoInner_eq_inner, orthoInner_eq_inner, inner_conj_symm]
      change (∫ z, orthoInner (φ z) (dbarCoord (vartheta0 ψ) z)) = _
      simp_rw [hconj1, hconj2, integral_conj]
      congr 1
      have hidp := integral_orthoInner_dbarCoord_eq_vartheta0
        (contDiff_vartheta0 hψ) (hasCompactSupport_vartheta0 hψc) hφ hφc
      simpa using hidp
  have hterm2 : (∫ z, orthoInner (φ z) (vartheta0Succ (dbarCoord ψ) z)) =
      ∫ z, orthoInner (dbarCoord φ z) (dbarCoord ψ z) :=
    (integral_orthoInner_dbarCoord_eq_vartheta0 hφ hφc
      (contDiff_dbarCoord hψ) (hasCompactSupport_dbarCoord hψc)).symm
  rw [hterm1, hterm2, add_comm]

/-- For `f ∈ C_c^∞(ℂⁿ)`, `∫ |∂_j f|² = ∫ |∂̄_j f|²` by integration by parts and `[∂_j, ∂̄_j] = 0`. -/
lemma integral_norm_sq_dz_eq_dzbar {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (j : Fin n) :
    (∫ z, ‖dz j f z‖ ^ 2) = ∫ z, ‖dzbar j f z‖ ^ 2 := by
  have hdz : ContDiff ℝ ∞ (dz j f) :=
    contDiffOn_univ.mp ((contDiffOn_univ.mpr hf).dz isOpen_univ j)
  have hdz_c : HasCompactSupport (dz j f) := hasCompactSupport_dz hfc j
  have hdzbar : ContDiff ℝ ∞ (dzbar j f) :=
    contDiffOn_univ.mp ((contDiffOn_univ.mpr hf).dzbar isOpen_univ j)
  have hdzbar_c : HasCompactSupport (dzbar j f) := hasCompactSupport_dzbar hfc j
  have hc_eq : ∀ {g : Cn n → ℂ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ z, ‖g z‖ ^ 2) = (∫ z, g z * conj (g z)).re := by
    intro g hg hgc
    have hint : Integrable (fun z => g z * conj (g z)) volume :=
      (hg.continuous.mul (Complex.conjCLE.continuous.comp hg.continuous)).integrable_of_hasCompactSupport
        hgc.mul_right
    have hre : (∫ z, g z * conj (g z)).re = ∫ z, (g z * conj (g z)).re :=
      (Complex.reCLM.integral_comp_comm hint).symm
    rw [hre]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hc_eq hdz hdz_c, hc_eq hdzbar hdzbar_c]
  have h1 := inner_dz_eq_neg_dzbar (hf.of_le (by simp)) hdz hdz_c j
  have h2 := inner_dzbar_eq_neg_dz (hf.of_le (by simp)) hdzbar hdzbar_c j
  rw [h1, h2]
  have hcomm : (fun z => f z * conj (dzbar j (dz j f) z)) =
      fun z => f z * conj (dz j (dzbar j f) z) := by
    funext z
    rw [dz_dzbar_comm_cn (hf.of_le (by simp)) j j z]
  rw [hcomm]

private lemma norm_sq_cn_eq_sum_re_im (y : Cn n) :
    ‖y‖ ^ 2 = ∑ k : Fin n, ((inner ℝ y (Cn.e k)) ^ 2 + (inner ℝ y (Complex.I • Cn.e k)) ^ 2) := by
  have hcoord : ∀ k : Fin n,
      (inner ℝ y (Cn.e k)) ^ 2 + (inner ℝ y (Complex.I • Cn.e k)) ^ 2 = ‖y k‖ ^ 2 := by
    intro k
    have h1 : inner ℝ y (Cn.e k) = (y k).re := by
      rw [real_inner_comm]
      change (inner ℂ (Cn.e k) y).re = (y k).re
      rw [Cn.e, EuclideanSpace.inner_single_left]
      simp
    have h2 : inner ℝ y (Complex.I • Cn.e k) = (y k).im := by
      rw [real_inner_comm]
      change (inner ℂ (Complex.I • Cn.e k) y).re = (y k).im
      rw [inner_smul_left, Cn.e, EuclideanSpace.inner_single_left]
      simp
    rw [h1, h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simp_rw [hcoord]
  exact PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n => ℂ) y

private lemma norm_sq_fderiv_pair (f : Cn n → ℂ) (z : Cn n) (k : Fin n) :
    ‖fderiv ℝ f z (Cn.e k)‖ ^ 2 + ‖fderiv ℝ f z (Complex.I • Cn.e k)‖ ^ 2 =
      2 * (‖dz k f z‖ ^ 2 + ‖dzbar k f z‖ ^ 2) := by
  have h1 : fderiv ℝ f z (Cn.e k) = dz k f z + dzbar k f z := by
    rw [← dzDir_add_dzbarDir]; rfl
  have h2 : fderiv ℝ f z (Complex.I • Cn.e k) = Complex.I * (dz k f z - dzbar k f z) := by
    have hcalc : ∀ a b : ℂ,
        Complex.I * ((1 / 2 : ℂ) * (a - Complex.I * b) - (1 / 2 : ℂ) * (a + Complex.I * b)) = b := by
      intro a b
      apply Complex.ext <;> (simp; ring)
    simpa [dz, dzbar, dzDir, dzbarDir] using
      (hcalc (fderiv ℝ f z (Cn.e k)) (fderiv ℝ f z (Complex.I • Cn.e k))).symm
  rw [h1, h2, norm_mul, Complex.norm_I, one_mul]
  have hp := parallelogram_law_with_norm ℂ (dz k f z) (dzbar k f z)
  linarith

/-- Sum of squared real directional derivatives along the standard real basis `{e_k, i e_k}` equals
`4 ∑_k ‖∂̄_k f‖²`. -/
lemma sum_norm_sq_coord_fderiv_eq_four_sum_dzbar {f : Cn n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∑ k : Fin n, ((∫ z, ‖fderiv ℝ f z (Cn.e k)‖ ^ 2) +
        ∫ z, ‖fderiv ℝ f z (Complex.I • Cn.e k)‖ ^ 2)) =
      4 * ∑ k : Fin n, ∫ z, ‖dzbar k f z‖ ^ 2 := by
  have hi_v : ∀ v : Cn n, Integrable (fun z => ‖fderiv ℝ f z v‖ ^ 2) volume := by
    intro v
    have hcont : Continuous (fun z => ‖fderiv ℝ f z v‖ ^ 2) :=
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
    have hcs : HasCompactSupport (fun z => ‖fderiv ℝ f z v‖ ^ 2) :=
      (hfc.fderiv ℝ).mono' fun z hz => by
        by_contra hzn
        apply hz
        change ‖fderiv ℝ f z v‖ ^ 2 = 0
        rw [image_eq_zero_of_notMem_tsupport hzn]
        simp
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_add (hi_v (Cn.e k)) (hi_v (Complex.I • Cn.e k))]
  have hfun : (fun z => ‖fderiv ℝ f z (Cn.e k)‖ ^ 2 + ‖fderiv ℝ f z (Complex.I • Cn.e k)‖ ^ 2) =
      fun z => 2 * (‖dz k f z‖ ^ 2 + ‖dzbar k f z‖ ^ 2) :=
    funext fun z => norm_sq_fderiv_pair f z k
  rw [hfun, integral_const_mul, integral_add (integrable_norm_sq_dz hf hfc k)
    (integrable_norm_sq_dzbar hf hfc k), integral_norm_sq_dz_eq_dzbar hf hfc k]
  ring

private lemma orthoInner_le_norm (u w : FormFiber n p s) :
    ‖orthoInner u w‖ ≤ ‖u‖ * ‖w‖ := by
  rw [orthoInner_eq_inner, mul_comm]
  exact norm_inner_le_norm w u

private lemma re_orthoInner_le_norm (u w : FormFiber n p s) :
    (orthoInner u w).re ≤ ‖u‖ * ‖w‖ :=
  (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans (orthoInner_le_norm u w)

private lemma mul_le_peter_paul {a b δ : ℝ} (hδ : 0 < δ) :
    a * b ≤ (δ / 2) * a ^ 2 + (1 / (2 * δ)) * b ^ 2 := by
  have hsq : 0 ≤ (δ * a - b) ^ 2 := sq_nonneg _
  have hd : δ ≠ 0 := hδ.ne'
  have h1 : (2 * δ) * (a * b) ≤ (2 * δ) * ((δ / 2) * a ^ 2 + (1 / (2 * δ)) * b ^ 2) := by
    field_simp
    nlinarith
  exact le_of_mul_le_mul_left h1 (by positivity)

private lemma norm_cn_e_eq_one (k : Fin n) : ‖(Cn.e k : Cn n)‖ = 1 := by
  have hsq : ‖(Cn.e k : Cn n)‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n => ℂ)]
    have hpt : ∀ x : Fin n, ‖(Cn.e k : Cn n) x‖ ^ 2 = if x = k then (1 : ℝ) else 0 := by
      intro x
      change ‖(PiLp.single 2 k (1 : ℂ) : Cn n).ofLp x‖ ^ 2 = _
      rw [PiLp.single_apply]
      split_ifs with h <;> simp
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hpos : 0 < ‖(Cn.e k : Cn n)‖ + 1 := by positivity
  have hfac : (‖(Cn.e k : Cn n)‖ - 1) * (‖(Cn.e k : Cn n)‖ + 1) = 0 := by linarith
  have hsub : ‖(Cn.e k : Cn n)‖ - 1 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
  linarith

private lemma norm_dzbar_le_norm_fderiv (f : Cn n → ℂ) (z : Cn n) (k : Fin n) :
    ‖dzbar k f z‖ ≤ ‖fderiv ℝ f z‖ := by
  have h1 : ‖fderiv ℝ f z (Cn.e k)‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa [norm_cn_e_eq_one k] using (fderiv ℝ f z).le_opNorm (Cn.e k)
  have h2 : ‖fderiv ℝ f z (Complex.I • Cn.e k)‖ ≤ ‖fderiv ℝ f z‖ := by
    have hn : ‖Complex.I • (Cn.e k : Cn n)‖ = 1 := by
      rw [norm_smul, Complex.norm_I, one_mul, norm_cn_e_eq_one k]
    simpa [hn] using (fderiv ℝ f z).le_opNorm (Complex.I • Cn.e k)
  rw [dzbar, dzbarDir, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have htri : ‖fderiv ℝ f z (Cn.e k) + Complex.I * fderiv ℝ f z (Complex.I • Cn.e k)‖ ≤
      ‖fderiv ℝ f z (Cn.e k)‖ + ‖fderiv ℝ f z (Complex.I • Cn.e k)‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, one_mul]
  linarith [norm_nonneg (fderiv ℝ f z)]

private lemma norm_sq_dbarCoord_le (φ : PQForm n p s) (z : Cn n) :
    ‖dbarCoord φ z‖ ^ 2 ≤
      ((Fintype.card (MultiIdx n (s + 1)) : ℝ) * ((s : ℝ) + 1) ^ 2) *
        ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
          ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : FormIdx n p (s + 1) => ℂ), Fintype.sum_prod_type]
  have hterm : ∀ (I : MultiIdx n p) (J : MultiIdx n (s + 1)),
      ‖(dbarCoord φ z).ofLp (I, J)‖ ^ 2 ≤
        ((s : ℝ) + 1) ^ 2 * ∑ k : Fin n, ∑ K : MultiIdx n s,
          ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := by
    intro I J
    have hc : (dbarCoord φ z).ofLp (I, J) = PQForm.coeff (dbarCoord φ) I J z := rfl
    rw [hc, dbarCoord_coeff, norm_mul, norm_koszulSign, one_mul]
    have htri : ‖∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z‖ ≤
        ∑ k ∈ J.1.attach, ‖dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, norm_wedgeSign, one_mul]
    have hsq1 : ‖∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z‖ ^ 2 ≤
        (J.1.attach.card : ℝ) * ∑ k ∈ J.1.attach,
          ‖dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
      exact sq_sum_le_card_mul_sum_sq
    have hcard : (J.1.attach.card : ℝ) = (s : ℝ) + 1 := by
      rw [Finset.card_attach, J.2]
      push_cast
      ring
    have hsub : ∀ k ∈ J.1.attach,
        ‖dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z‖ ^ 2 ≤
          ∑ m : Fin n, ∑ K : MultiIdx n s, ‖dzbar m (PQForm.coeff φ I K) z‖ ^ 2 := by
      intro k _
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun m => ∑ K : MultiIdx n s, ‖dzbar m (PQForm.coeff φ I K) z‖ ^ 2)
        (fun m _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k.1))
      exact Finset.single_le_sum (f := fun K => ‖dzbar k.1 (PQForm.coeff φ I K) z‖ ^ 2)
        (fun K _ => sq_nonneg _) (Finset.mem_univ _)
    have hsum2 : (∑ k ∈ J.1.attach,
        ‖dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z‖ ^ 2) ≤
        ((s : ℝ) + 1) * ∑ m : Fin n, ∑ K : MultiIdx n s,
          ‖dzbar m (PQForm.coeff φ I K) z‖ ^ 2 := by
      refine (Finset.sum_le_sum hsub).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hcard] at hsq1
    refine hsq1.trans ((mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq ?_)
    ring
  have hsumI : ∀ I : MultiIdx n p,
      (∑ J : MultiIdx n (s + 1), ‖(dbarCoord φ z).ofLp (I, J)‖ ^ 2) ≤
        ((Fintype.card (MultiIdx n (s + 1)) : ℝ) * ((s : ℝ) + 1) ^ 2) *
          ∑ k : Fin n, ∑ K : MultiIdx n s, ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := by
    intro I
    refine (Finset.sum_le_sum fun J _ => hterm I J).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  refine (Finset.sum_le_sum fun I _ => hsumI I).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]

private lemma integral_norm_sq_vartheta0_le (φ : PQForm n p s)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ z, ‖vartheta0 φ z‖ ^ 2) ≤
      ((Fintype.card (MultiIdx n (s - 1)) : ℝ) * (n : ℝ) ^ 2) *
        ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2 := by
  cases s with
  | zero =>
    rw [vartheta0_zero_deg]
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    positivity
  | succ r =>
    have hpt : ∀ z : Cn n, ‖vartheta0 (q := r + 1) φ z‖ ^ 2 ≤
        ((Fintype.card (MultiIdx n r) : ℝ) * (n : ℝ) ^ 2) *
          ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1),
            ‖dz k (PQForm.coeff φ I J) z‖ ^ 2 := by
      intro z
      rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : FormIdx n p r => ℂ), Fintype.sum_prod_type]
      have hterm : ∀ (I : MultiIdx n p) (K : MultiIdx n r),
          ‖(vartheta0 (q := r + 1) φ z).ofLp (I, K)‖ ^ 2 ≤
            (n : ℝ) ^ 2 * ∑ k : Fin n, ∑ J : MultiIdx n (r + 1),
              ‖dz k (PQForm.coeff φ I J) z‖ ^ 2 := by
        intro I K
        have hc : (vartheta0 (q := r + 1) φ z).ofLp (I, K) =
            -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := r + 1) φ I k K) z := rfl
        rw [hc, norm_mul, norm_neg, norm_koszulSign, one_mul]
        have htri : ‖∑ k : Fin n, dz k (PQForm.prependBar (q := r + 1) φ I k K) z‖ ≤
            ∑ k : Fin n, ‖dz k (PQForm.prependBar (q := r + 1) φ I k K) z‖ := norm_sum_le _ _
        have hsq1 : ‖∑ k : Fin n, dz k (PQForm.prependBar (q := r + 1) φ I k K) z‖ ^ 2 ≤
            (n : ℝ) * ∑ k : Fin n, ‖dz k (PQForm.prependBar (q := r + 1) φ I k K) z‖ ^ 2 := by
          refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
          simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun k => ‖dz k (PQForm.prependBar (q := r + 1) φ I k K) z‖))
        have hsqk : ∀ k : Fin n,
            ‖dz k (PQForm.prependBar (q := r + 1) φ I k K) z‖ ^ 2 ≤
              ∑ J : MultiIdx n (r + 1), ‖dz k (PQForm.coeff φ I J) z‖ ^ 2 := by
          intro k
          by_cases hk : k ∈ K.1
          · have h0 : PQForm.prependBar (q := r + 1) φ I k K = 0 := by
              funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
            have hf0 : fderiv ℝ (0 : Cn n → ℂ) z = 0 := by
              change fderiv ℝ (Function.const (Cn n) (0 : ℂ)) z = 0
              rw [fderiv_const]
              rfl
            rw [h0, dz, dzDir, hf0]
            simp only [zero_apply, mul_zero, sub_zero, norm_zero]
            rw [zero_pow two_ne_zero]
            exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          · have hpre : PQForm.prependBar (q := r + 1) φ I k K =
                fun w => wedgeSign K.1 k * PQForm.coeff φ I (MultiIdx.insert k K hk) w := by
              funext w
              simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
              rw [formCoeffExt_of_notMem _ hk]
              rfl
            have hdz : dz k (PQForm.prependBar (q := r + 1) φ I k K) z =
                wedgeSign K.1 k * dz k (PQForm.coeff φ I (MultiIdx.insert k K hk)) z := by
              rw [hpre]
              have hd := (contDiff_coeff hφ I (MultiIdx.insert k K hk)).differentiable (by simp) z
              rw [dz_mul (differentiableAt_const _) hd, dz_const, zero_mul, zero_add]
            rw [hdz, norm_mul, norm_wedgeSign, one_mul]
            exact Finset.single_le_sum (fun J _ => sq_nonneg (‖dz k (PQForm.coeff φ I J) z‖))
              (Finset.mem_univ (MultiIdx.insert k K hk))
        refine hsq1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hsqk k)
          (Nat.cast_nonneg n)).trans ?_)
        have hns : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            nlinarith
        exact mul_le_mul_of_nonneg_right hns (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsumI : ∀ I : MultiIdx n p,
          (∑ K : MultiIdx n r, ‖(vartheta0 (q := r + 1) φ z).ofLp (I, K)‖ ^ 2) ≤
            ((Fintype.card (MultiIdx n r) : ℝ) * (n : ℝ) ^ 2) *
              ∑ k : Fin n, ∑ J : MultiIdx n (r + 1), ‖dz k (PQForm.coeff φ I J) z‖ ^ 2 := by
        intro I
        refine (Finset.sum_le_sum fun K _ => hterm I K).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      refine (Finset.sum_le_sum fun I _ => hsumI I).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hvt_cs : HasCompactSupport (vartheta0 (q := r + 1) φ) := hasCompactSupport_vartheta0 hφc
    have hiL : Integrable (fun z => ‖vartheta0 (q := r + 1) φ z‖ ^ 2) volume :=
      ((contDiff_vartheta0 hφ).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_norm_sq hvt_cs)
    have hi_dz : ∀ (k : Fin n) (I : MultiIdx n p) (J : MultiIdx n (r + 1)),
        Integrable (fun z => ‖dz k (PQForm.coeff φ I J) z‖ ^ 2) volume := fun k I J =>
      integrable_norm_sq_dz (contDiff_coeff hφ I J) (hasCompactSupport_coeff hφc I J) k
    have hiR : Integrable (fun z => ((Fintype.card (MultiIdx n r) : ℝ) * (n : ℝ) ^ 2) *
        ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1),
          ‖dz k (PQForm.coeff φ I J) z‖ ^ 2) volume :=
      (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun I _ =>
        integrable_finsetSum _ fun J _ => hi_dz k I J).const_mul _
    refine (integral_mono hiL hiR hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun I _ =>
      integrable_finsetSum _ fun J _ => hi_dz k I J]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hi_dz k I J]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [integral_finsetSum _ fun J _ => hi_dz k I J]
    refine Finset.sum_congr rfl fun J _ => ?_
    exact integral_norm_sq_dz_eq_dzbar (contDiff_coeff hφ I J) (hasCompactSupport_coeff hφc I J) k

private lemma contDiff_apply_MOp {U : Set (Cn n)} (hU : IsOpen U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {φ : PQForm n p s} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ContDiff ℝ ∞ (fun z => MOp G κ z (φ z)) ∧
      HasCompactSupport (fun z => MOp G κ z (φ z)) ∧
      tsupport (fun z => MOp G κ z (φ z)) ⊆ tsupport φ := by
  have hts : tsupport (fun z => MOp G κ z (φ z)) ⊆ tsupport φ := by
    refine closure_minimal (fun z hz => ?_) isClosed_closure
    by_contra hzn
    apply hz
    have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hzn
    simp [MOp, metricFlat_zero, hφ0]
  have hcs : HasCompactSupport (fun z => MOp G κ z (φ z)) :=
    hφc.mono' fun z hz => hts (subset_tsupport _ hz)
  have hcd : ContDiff ℝ ∞ (fun z => MOp G κ z (φ z)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ U
    · have hpi : ContDiffOn ℝ ∞ (fun w IJ => (MOp G κ w (φ w)).ofLp IJ) U := by
        refine contDiffOn_pi.mpr fun ⟨I, J⟩ => ?_
        have heq : (fun w => (MOp G κ w (φ w)).ofLp (I, J)) =
            fun w => ∑ a : FormIdx n p s, MMat G κ w (I, J) a * PQForm.coeff φ a.1 a.2 w := by
          funext w
          exact coeff_MOp G κ w (φ w) I J
        rw [heq]
        exact ContDiffOn.sum fun a _ =>
          (contDiffOn_MMat hG hκ hκ_pos (I, J) a).mul ((contDiff_coeff hφ a.1 a.2).contDiffOn)
      have hcdU : ContDiffOn ℝ ∞ (fun w => MOp G κ w (φ w)) U :=
        ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p s => ℂ)).symm.toContinuousLinearMap.restrictScalars
          ℝ).contDiff.comp_contDiffOn hpi
      exact hcdU.contDiffAt (hU.mem_nhds hzU)
    · have hzn : z ∉ tsupport φ := fun hm => hzU (hφU hm)
      have hev : (fun w => MOp G κ w (φ w)) =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_closure : IsClosed (tsupport φ)).isOpen_compl.mem_nhds hzn]
          with w hw
        have hφ0 : φ w = 0 := image_eq_zero_of_notMem_tsupport hw
        simp [MOp, metricFlat_zero, hφ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact ⟨hcd, hcs, hts⟩

private lemma contDiff_apply_MOp_const (z₀ : Cn n)
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ)
    {φ : PQForm n p s} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun z => MOp G κ z₀ (φ z)) := by
  have hpi : ContDiff ℝ ∞ (fun z IJ => (MOp G κ z₀ (φ z)).ofLp IJ) := by
    refine contDiff_pi.mpr fun ⟨I, J⟩ => ?_
    have heq : (fun z => (MOp G κ z₀ (φ z)).ofLp (I, J)) =
        fun z => ∑ a : FormIdx n p s, MMat G κ z₀ (I, J) a * PQForm.coeff φ a.1 a.2 z := by
      funext z
      exact coeff_MOp G κ z₀ (φ z) I J
    rw [heq]
    exact ContDiff.sum fun a _ => contDiff_const.mul (contDiff_coeff hφ a.1 a.2)
  exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p s => ℂ)).symm.toContinuousLinearMap.restrictScalars
    ℝ).contDiff.comp hpi

private lemma hasCompactSupport_apply_MOp_const (z₀ : Cn n)
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ)
    {φ : PQForm n p s} (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun z => MOp G κ z₀ (φ z)) :=
  hφc.mono' fun z hz => by
    by_contra hzn
    apply hz
    have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hzn
    simp [MOp, metricFlat_zero, hφ0]

private lemma dzbar_apply_MOp_const (z₀ : Cn n)
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ)
    {φ : PQForm n p s} (hφ : ContDiff ℝ ∞ φ)
    (k : Fin n) (I : MultiIdx n p) (J : MultiIdx n s) (z : Cn n) :
    dzbar k (PQForm.coeff (fun w => MOp G κ z₀ (φ w)) I J) z =
      ∑ a : FormIdx n p s, MMat G κ z₀ (I, J) a * dzbar k (PQForm.coeff φ a.1 a.2) z := by
  have heq : PQForm.coeff (fun w => MOp G κ z₀ (φ w)) I J =
      fun w => ∑ a : FormIdx n p s, MMat G κ z₀ (I, J) a * PQForm.coeff φ a.1 a.2 w := by
    funext w
    exact coeff_MOp G κ z₀ (φ w) I J
  rw [heq]
  have hdiff : ∀ a : FormIdx n p s,
      DifferentiableAt ℝ (fun w => MMat G κ z₀ (I, J) a * PQForm.coeff φ a.1 a.2 w) z := by
    intro a
    exact (contDiff_const.mul (contDiff_coeff hφ a.1 a.2)).differentiable (by simp) z
  rw [dzbar_sum Finset.univ _ (fun a _ => hdiff a) k]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdc := (contDiff_coeff hφ a.1 a.2).differentiable (by simp) z
  have hm := dzbar_mul (differentiableAt_const (MMat G κ z₀ (I, J) a)) hdc k
  rw [dzbar_const, zero_mul, zero_add] at hm
  exact hm

private lemma garding_LHS_ge (z₀ : Cn n)
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ) (α₀ : ℝ)
    (hM_pos0 : ∀ f : FormFiber n p s, α₀ * ‖f‖ ^ 2 ≤ (orthoInner f (MOp G κ z₀ f)).re)
    {φ : PQForm n p s} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    α₀ * (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
        ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2) ≤
      (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
        ∫ z, dzbar k (PQForm.coeff φ I J) z *
          conj (dzbar k (PQForm.coeff (fun w => MOp G κ z₀ (φ w)) I J) z)).re := by
  let ψ : PQForm n p s := fun z => MOp G κ z₀ (φ z)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_apply_MOp_const z₀ G κ hφ
  have hψc : HasCompactSupport ψ := hasCompactSupport_apply_MOp_const z₀ G κ hφc
  have hint_term : ∀ (k : Fin n) (I : MultiIdx n p) (J : MultiIdx n s),
      Integrable (fun z => dzbar k (PQForm.coeff φ I J) z *
        conj (dzbar k (PQForm.coeff ψ I J) z)) volume := by
    intro k I J
    have hc1 := continuousOn_univ.mp ((contDiffOn_univ.mpr (contDiff_coeff hφ I J)).dzbar
      isOpen_univ k).continuousOn
    have hc2 := continuousOn_univ.mp ((contDiffOn_univ.mpr (contDiff_coeff hψ I J)).dzbar
      isOpen_univ k).continuousOn
    exact (hc1.mul (Complex.conjCLE.continuous.comp hc2)).integrable_of_hasCompactSupport
      (hasCompactSupport_dzbar (hasCompactSupport_coeff hφc I J) k).mul_right
  have hint_k : ∀ k : Fin n, Integrable (fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
      dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)) volume := fun k =>
    integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_term k I J
  have hpt_eq : ∀ (k : Fin n) (z : Cn n),
      orthoInner (FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z)
        (MOp G κ z₀ (FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z)) =
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z) := by
    intro k z
    unfold orthoInner
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [FormFiber.coeff_ofCoeff, dzbar_apply_MOp_const z₀ G κ hφ k I J z]
    congr 2
    exact coeff_MOp G κ z₀ (FormFiber.ofCoeff fun I' J' => dzbar k (PQForm.coeff φ I' J') z) I J
  have hsum_k : (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
      ∫ z, dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)).re =
      ∑ k : Fin n, ∫ z, (orthoInner
        (FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z)
        (MOp G κ z₀ (FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hre : (∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
        ∫ z, dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)).re =
        Complex.reCLM (∫ z, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)) := by
      change _ = (∫ z, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)).re
      congr 1
      simp_rw [← integral_finsetSum _ fun J _ => hint_term k _ J]
      exact (integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_term k I J).symm
    rw [hre, ← Complex.reCLM.integral_comp_comm (hint_k k)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change Complex.reCLM (∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
      dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)) = _
    rw [← hpt_eq k z]
    rfl
  rw [hsum_k, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hpt : ∀ z : Cn n,
      α₀ * (∑ I : MultiIdx n p, ∑ J : MultiIdx n s, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2) ≤
        (orthoInner (FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z)
          (MOp G κ z₀ (FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z))).re := by
    intro z
    have hnorm : ‖(FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z : FormFiber n p s)‖ ^ 2 =
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n s, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2 := by
      rw [norm_sq_formFiber]
      rfl
    rw [← hnorm]
    exact hM_pos0 _
  have hi_φ : ∀ (I : MultiIdx n p) (J : MultiIdx n s),
      Integrable (fun z => ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2) volume := fun I J =>
    integrable_norm_sq_dzbar (contDiff_coeff hφ I J) (hasCompactSupport_coeff hφc I J) k
  have hiL : Integrable (fun z => α₀ * ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
      ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2) volume :=
    (integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hi_φ I J).const_mul _
  have hiR : Integrable (fun z => (orthoInner
      (FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z)
      (MOp G κ z₀ (FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z))).re) volume := by
    have heq : (fun z => (orthoInner
        (FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z)
        (MOp G κ z₀ (FormFiber.ofCoeff fun I J => dzbar k (PQForm.coeff φ I J) z))).re) =
        fun z => (∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)).re :=
      funext fun z => congrArg Complex.re (hpt_eq k z)
    rw [heq]
    exact Complex.reCLM.integrable_comp (hint_k k)
  have him := integral_mono hiL hiR hpt
  rw [integral_const_mul, integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ =>
    hi_φ I J] at him
  refine le_trans (le_of_eq ?_) him
  congr 1
  exact Finset.sum_congr rfl fun I _ => (integral_finsetSum _ fun J _ => hi_φ I J).symm

private lemma garding_dbar_diff_pt {U : Set (Cn n)} (hU : IsOpen U) (z₀ : Cn n)
    {r r₁ : ℝ} (hr : 0 < r) (hr_le : r ≤ r₁) (hrU : Metric.ball z₀ r ⊆ U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hM_bd1 : ∀ z ∈ Metric.closedBall z₀ r₁, ∀ a b : FormIdx n p s,
      ‖fderiv ℝ (fun w => MMat G κ w a b) z‖ ≤ C₁)
    {φ : PQForm n p s} (hφ : ContDiff ℝ ∞ φ) (hφr : tsupport φ ⊆ Metric.ball z₀ r) (z : Cn n) :
    ‖dbarCoord (fun w => MOp G κ z₀ (φ w) - MOp G κ w (φ w)) z‖ ^ 2 ≤
      (2 * (Fintype.card (MultiIdx n (s + 1)) : ℝ) * ((s : ℝ) + 1) ^ 2 *
          (Fintype.card (FormIdx n p s) : ℝ) ^ 3 * C₁ ^ 2 * (n : ℝ)) * ‖φ z‖ ^ 2 +
        (2 * (Fintype.card (MultiIdx n (s + 1)) : ℝ) * ((s : ℝ) + 1) ^ 2 *
          (Fintype.card (FormIdx n p s) : ℝ) ^ 2 * C₁ ^ 2) * r ^ 2 *
          ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
            ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := by
  let N_idx : ℕ := Fintype.card (FormIdx n p s)
  let N_1 : ℕ := Fintype.card (MultiIdx n (s + 1))
  let M₀ : FormFiber n p s → FormFiber n p s := MOp G κ z₀
  let Mφ : PQForm n p s := fun w => MOp G κ w (φ w)
  by_cases hz : z ∈ Metric.ball z₀ r
  · have hzB : z ∈ Metric.closedBall z₀ r₁ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_le hz)
    have hM_dz : ∀ (k : Fin n) (I : MultiIdx n p) (K : MultiIdx n s),
        ‖dzbar k (PQForm.coeff (fun w => M₀ (φ w) - Mφ w) I K) z‖ ^ 2 ≤
          2 * (N_idx : ℝ) ^ 2 * C₁ ^ 2 * ‖φ z‖ ^ 2 +
          2 * (N_idx : ℝ) * (C₁ * r) ^ 2 * ∑ a : FormIdx n p s,
            ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖ ^ 2 := by
      intro k I K
      have heq_U : ∀ w ∈ U, PQForm.coeff (fun y => M₀ (φ y) - Mφ y) I K w =
          ∑ a : FormIdx n p s,
            (MMat G κ z₀ (I, K) a - MMat G κ w (I, K) a) * PQForm.coeff φ a.1 a.2 w := by
        intro w _
        change FormFiber.coeff (MOp G κ z₀ (φ w)) I K - FormFiber.coeff (MOp G κ w (φ w)) I K = _
        rw [coeff_MOp G κ z₀ (φ w) I K, coeff_MOp G κ w (φ w) I K, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [PQForm.coeff, FormFiber.coeff]
        ring
      have hgerm : PQForm.coeff (fun y => M₀ (φ y) - Mφ y) I K =ᶠ[nhds z]
          fun w => ∑ a : FormIdx n p s,
            (MMat G κ z₀ (I, K) a - MMat G κ w (I, K) a) * PQForm.coeff φ a.1 a.2 w := by
        filter_upwards [hU.mem_nhds (hrU hz)] with w hw
        exact heq_U w hw
      rw [dzbar_congr_of_eventuallyEq hgerm k]
      have hdiff_mat : ∀ a : FormIdx n p s,
          DifferentiableAt ℝ (fun w => MMat G κ z₀ (I, K) a - MMat G κ w (I, K) a) z := fun a =>
        (differentiableAt_const _).sub
          (((contDiffOn_MMat hG hκ hκ_pos (I, K) a).differentiableOn (by simp) z
            (hrU hz)).differentiableAt (hU.mem_nhds (hrU hz)))
      have hdiff_φ : ∀ a : FormIdx n p s,
          DifferentiableAt ℝ (PQForm.coeff φ a.1 a.2) z := fun a =>
        (contDiff_coeff hφ a.1 a.2).differentiable (by simp) z
      have hsum_d : dzbar k (fun w => ∑ a : FormIdx n p s,
            (MMat G κ z₀ (I, K) a - MMat G κ w (I, K) a) * PQForm.coeff φ a.1 a.2 w) z =
          ∑ a : FormIdx n p s,
            ((-dzbar k (fun w => MMat G κ w (I, K) a) z) * PQForm.coeff φ a.1 a.2 z +
              (MMat G κ z₀ (I, K) a - MMat G κ z (I, K) a) *
                dzbar k (PQForm.coeff φ a.1 a.2) z) := by
        rw [dzbar_sum Finset.univ
          (fun a w => (MMat G κ z₀ (I, K) a - MMat G κ w (I, K) a) * PQForm.coeff φ a.1 a.2 w)
          (fun a _ => (hdiff_mat a).mul (hdiff_φ a)) k]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hm := dzbar_mul (hdiff_mat a) (hdiff_φ a) k
        have hsub : dzbar k (fun w => MMat G κ z₀ (I, K) a - MMat G κ w (I, K) a) z =
            -dzbar k (fun w => MMat G κ w (I, K) a) z := by
          have hda := ((contDiffOn_MMat hG hκ hκ_pos (I, K) a).differentiableOn (by simp) z
            (hrU hz)).differentiableAt (hU.mem_nhds (hrU hz))
          rw [dzbar, dzbarDir, dzbar, dzbarDir]
          have hfd := ((hasFDerivAt_const (MMat G κ z₀ (I, K) a) z).fun_sub hda.hasFDerivAt).fderiv
          rw [hfd]
          simp only [zero_sub, neg_apply]
          ring
        rw [← hsub, ← hm]
      rw [hsum_d]
      have hmat_deriv : ∀ a : FormIdx n p s,
          ‖dzbar k (fun w => MMat G κ w (I, K) a) z‖ ≤ C₁ := fun a =>
        (norm_dzbar_le_norm_fderiv (fun w => MMat G κ w (I, K) a) z k).trans (hM_bd1 z hzB (I, K) a)
      have hmat_diff : ∀ a : FormIdx n p s,
          ‖MMat G κ z₀ (I, K) a - MMat G κ z (I, K) a‖ ≤ C₁ * r := by
        intro a
        have hdiff_all : ∀ x ∈ Metric.ball z₀ r,
            DifferentiableAt ℝ (fun w => MMat G κ w (I, K) a) x := fun x hx =>
          ((contDiffOn_MMat hG hκ hκ_pos (I, K) a).differentiableOn (by simp) x
            (hrU hx)).differentiableAt (hU.mem_nhds (hrU hx))
        have hfd_all : ∀ x ∈ Metric.ball z₀ r,
            ‖fderiv ℝ (fun w => MMat G κ w (I, K) a) x‖ ≤ C₁ := fun x hx =>
          hM_bd1 x (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_le hx)) (I, K) a
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_all hfd_all
          (convex_ball z₀ r) hz (Metric.mem_ball_self hr)
        have hd : ‖z₀ - z‖ ≤ r := by
          simpa [dist_comm, dist_eq_norm] using (Metric.mem_ball.mp hz).le
        exact hmv.trans (mul_le_mul_of_nonneg_left hd hC₁)
      have htri : ‖∑ a : FormIdx n p s,
          ((-dzbar k (fun w => MMat G κ w (I, K) a) z) * PQForm.coeff φ a.1 a.2 z +
            (MMat G κ z₀ (I, K) a - MMat G κ z (I, K) a) *
              dzbar k (PQForm.coeff φ a.1 a.2) z)‖ ≤
          ∑ a : FormIdx n p s, (C₁ * ‖φ z‖ + (C₁ * r) * ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_neg]
          have hcφ : ‖PQForm.coeff φ a.1 a.2 z‖ ≤ ‖φ z‖ := PiLp.norm_apply_le (φ z) a
          exact mul_le_mul (hmat_deriv a) hcφ (norm_nonneg _) hC₁
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hmat_diff a) (norm_nonneg _)
      have hsq_s : (∑ a : FormIdx n p s,
          (C₁ * ‖φ z‖ + (C₁ * r) * ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖)) ^ 2 ≤
          (N_idx : ℝ) * ∑ a : FormIdx n p s,
            (C₁ * ‖φ z‖ + (C₁ * r) * ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖) ^ 2 := by
        simpa [N_idx] using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (FormIdx n p s)))
          (f := fun a => C₁ * ‖φ z‖ + (C₁ * r) * ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖))
      have hterm_a : ∀ a : FormIdx n p s,
          (C₁ * ‖φ z‖ + (C₁ * r) * ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖) ^ 2 ≤
            2 * (C₁ ^ 2 * ‖φ z‖ ^ 2) +
              2 * ((C₁ * r) ^ 2 * ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖ ^ 2) := by
        intro a
        nlinarith [sq_nonneg (C₁ * ‖φ z‖ - (C₁ * r) * ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖)]
      refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq_s.trans ?_)
      have hsum_a := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (FormIdx n p s))) => hterm_a a
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum] at hsum_a
      refine (mul_le_mul_of_nonneg_left hsum_a (Nat.cast_nonneg _)).trans_eq ?_
      dsimp only [N_idx]
      ring
    refine (norm_sq_dbarCoord_le (fun w => M₀ (φ w) - Mφ w) z).trans ?_
    have hsum_t : (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
        ‖dzbar k (PQForm.coeff (fun w => M₀ (φ w) - Mφ w) I K) z‖ ^ 2) ≤
        ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
          (2 * (N_idx : ℝ) ^ 2 * C₁ ^ 2 * ‖φ z‖ ^ 2 +
            2 * (N_idx : ℝ) * (C₁ * r) ^ 2 * ∑ a : FormIdx n p s,
              ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖ ^ 2) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun I _ =>
        Finset.sum_le_sum fun K _ => hM_dz k I K
    refine (mul_le_mul_of_nonneg_left hsum_t (by positivity)).trans_eq ?_
    have hconst1 : (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
        (2 * (N_idx : ℝ) ^ 2 * C₁ ^ 2 * ‖φ z‖ ^ 2 +
          2 * (N_idx : ℝ) * (C₁ * r) ^ 2 * ∑ a : FormIdx n p s,
            ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖ ^ 2)) =
        (n : ℝ) * (N_idx : ℝ) * (2 * (N_idx : ℝ) ^ 2 * C₁ ^ 2 * ‖φ z‖ ^ 2) +
          (N_idx : ℝ) * (2 * (N_idx : ℝ) * (C₁ * r) ^ 2) *
            ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
              ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [N_idx, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring
    rw [hconst1]
    dsimp only [N_idx, N_1]
    ring
  · have hzn : z ∉ tsupport (fun w => M₀ (φ w) - Mφ w) := by
      intro hm
      apply hz
      apply hφr
      have hsub : tsupport (fun w => M₀ (φ w) - Mφ w) ⊆ tsupport φ := by
        refine closure_minimal (fun w hw => subset_tsupport φ fun h0 => hw ?_) isClosed_closure
        simp [M₀, Mφ, MOp, metricFlat_zero, h0]
      exact hsub hm
    have hd0 : dbarCoord (fun w => M₀ (φ w) - Mφ w) z = 0 := by
      apply FormFiber.ext
      intro I J
      change PQForm.coeff (dbarCoord (fun w => M₀ (φ w) - Mφ w)) I J z = 0
      rw [dbarCoord_coeff]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
      have hk : z ∉ tsupport (PQForm.coeff (fun w => M₀ (φ w) - Mφ w) I
          (MultiIdx.erase J k.1 k.2)) :=
        fun hm => hzn (tsupport_coeff_subset _ _ hm)
      have hf0 : fderiv ℝ (PQForm.coeff (fun w => M₀ (φ w) - Mφ w) I
          (MultiIdx.erase J k.1 k.2)) z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hk (tsupport_fderiv_subset ℝ hm))
      simp [dzbar, dzbarDir, hf0]
    rw [hd0, norm_zero, zero_pow two_ne_zero]
    positivity

private lemma garding_RHS_dbar_M {U : Set (Cn n)} (hU : IsOpen U) (z₀ : Cn n)
    {r r₁ : ℝ} (hr : 0 < r) (hr_le : r ≤ r₁) (hrU : Metric.ball z₀ r ⊆ U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hM_bd1 : ∀ z ∈ Metric.closedBall z₀ r₁, ∀ a b : FormIdx n p s,
      ‖fderiv ℝ (fun w => MMat G κ w a b) z‖ ≤ C₁)
    {φ : PQForm n p s} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφr : tsupport φ ⊆ Metric.ball z₀ r) :
    (∫ z, ‖dbarCoord (fun w => MOp G κ z₀ (φ w)) z‖ ^ 2) ≤
      2 * (∫ z, ‖dbarCoord (fun w => MOp G κ w (φ w)) z‖ ^ 2) +
        2 * (2 * (Fintype.card (MultiIdx n (s + 1)) : ℝ) * ((s : ℝ) + 1) ^ 2 *
          (Fintype.card (FormIdx n p s) : ℝ) ^ 3 * C₁ ^ 2 * (n : ℝ)) * (∫ z, ‖φ z‖ ^ 2) +
        2 * (2 * (Fintype.card (MultiIdx n (s + 1)) : ℝ) * ((s : ℝ) + 1) ^ 2 *
          (Fintype.card (FormIdx n p s) : ℝ) ^ 2 * C₁ ^ 2) * r ^ 2 *
          ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
            ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2 := by
  let M₀ : FormFiber n p s → FormFiber n p s := MOp G κ z₀
  let ψ : PQForm n p s := fun z => M₀ (φ z)
  let Mφ : PQForm n p s := fun z => MOp G κ z (φ z)
  let C_d0 : ℝ := 2 * (Fintype.card (MultiIdx n (s + 1)) : ℝ) * ((s : ℝ) + 1) ^ 2 *
    (Fintype.card (FormIdx n p s) : ℝ) ^ 3 * C₁ ^ 2 * (n : ℝ)
  let C_d1 : ℝ := 2 * (Fintype.card (MultiIdx n (s + 1)) : ℝ) * ((s : ℝ) + 1) ^ 2 *
    (Fintype.card (FormIdx n p s) : ℝ) ^ 2 * C₁ ^ 2
  have hψ : ContDiff ℝ ∞ ψ := contDiff_apply_MOp_const z₀ G κ hφ
  have hψc : HasCompactSupport ψ := hasCompactSupport_apply_MOp_const z₀ G κ hφc
  have hMφ := contDiff_apply_MOp hU hG hκ hκ_pos hφ hφc (hφr.trans hrU)
  have hlin : ∀ z, dbarCoord ψ z = dbarCoord Mφ z + dbarCoord (fun w => M₀ (φ w) - Mφ w) z := by
    intro z
    apply FormFiber.ext
    intro I J
    change PQForm.coeff (dbarCoord ψ) I J z =
      PQForm.coeff (dbarCoord Mφ) I J z + PQForm.coeff (dbarCoord (fun w => M₀ (φ w) - Mφ w)) I J z
    simp only [dbarCoord_coeff]
    have hdz_add : ∀ k ∈ J.1.attach,
        dzbar k.1 (PQForm.coeff ψ I (MultiIdx.erase J k.1 k.2)) z =
          dzbar k.1 (PQForm.coeff Mφ I (MultiIdx.erase J k.1 k.2)) z +
          dzbar k.1 (PQForm.coeff (fun w => M₀ (φ w) - Mφ w) I (MultiIdx.erase J k.1 k.2)) z := by
      intro k _
      have hdiff1 := (contDiff_coeff hMφ.1 I (MultiIdx.erase J k.1 k.2)).differentiable (by simp) z
      have hdiff2 := (contDiff_coeff (hψ.sub hMφ.1) I (MultiIdx.erase J k.1 k.2)).differentiable (by simp) z
      have heq : PQForm.coeff ψ I (MultiIdx.erase J k.1 k.2) =
          fun w => PQForm.coeff Mφ I (MultiIdx.erase J k.1 k.2) w +
            PQForm.coeff (fun w => M₀ (φ w) - Mφ w) I (MultiIdx.erase J k.1 k.2) w := by
        funext w
        change (M₀ (φ w)).ofLp (I, J.erase k.1 k.2) =
          (Mφ w).ofLp (I, J.erase k.1 k.2) + ((M₀ (φ w)).ofLp (I, J.erase k.1 k.2) - (Mφ w).ofLp (I, J.erase k.1 k.2))
        ring
      rw [heq, dzbar_add hdiff1 hdiff2 k.1]
    have hsum_add : (∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff ψ I (MultiIdx.erase J k.1 k.2)) z) =
        (∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff Mφ I (MultiIdx.erase J k.1 k.2)) z) +
        ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1
            (PQForm.coeff (fun w => M₀ (φ w) - Mφ w) I (MultiIdx.erase J k.1 k.2)) z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hdz_add k hk, mul_add]
    rw [hsum_add, mul_add]
  have hdiff_pt := garding_dbar_diff_pt hU z₀ hr hr_le hrU hG hκ hκ_pos hC₁ hM_bd1 hφ hφr
  have hpt : ∀ z : Cn n, ‖dbarCoord ψ z‖ ^ 2 ≤
      2 * ‖dbarCoord Mφ z‖ ^ 2 +
        2 * (C_d0 * ‖φ z‖ ^ 2 + C_d1 * r ^ 2 * ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
          ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2) := by
    intro z
    rw [hlin z]
    calc ‖dbarCoord Mφ z + dbarCoord (fun w => M₀ (φ w) - Mφ w) z‖ ^ 2
        ≤ (‖dbarCoord Mφ z‖ + ‖dbarCoord (fun w => M₀ (φ w) - Mφ w) z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * ‖dbarCoord Mφ z‖ ^ 2 + 2 * ‖dbarCoord (fun w => M₀ (φ w) - Mφ w) z‖ ^ 2 := by
          nlinarith [sq_nonneg (‖dbarCoord Mφ z‖ - ‖dbarCoord (fun w => M₀ (φ w) - Mφ w) z‖)]
      _ ≤ 2 * ‖dbarCoord Mφ z‖ ^ 2 +
          2 * (C_d0 * ‖φ z‖ ^ 2 + C_d1 * r ^ 2 * ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
            ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hdiff_pt z) zero_le_two)
  have hiL : Integrable (fun z => ‖dbarCoord ψ z‖ ^ 2) volume :=
    ((contDiff_dbarCoord hψ).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hasCompactSupport_dbarCoord hψc))
  have hi_Mφ : Integrable (fun z => ‖dbarCoord Mφ z‖ ^ 2) volume :=
    ((contDiff_dbarCoord hMφ.1).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hasCompactSupport_dbarCoord hMφ.2.1))
  have hi_φ : Integrable (fun z => ‖φ z‖ ^ 2) volume :=
    (hφ.continuous.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq hφc)
  have hint_φ : ∀ (k : Fin n) (I : MultiIdx n p) (K : MultiIdx n s),
      Integrable (fun z => ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2) volume := fun k I K =>
    integrable_norm_sq_dzbar (contDiff_coeff hφ I K) (hasCompactSupport_coeff hφc I K) k
  have hi_dzbar : Integrable (fun z => ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
      ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2) volume :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun I _ =>
      integrable_finsetSum _ fun K _ => hint_φ k I K
  have hi_err : Integrable (fun z => 2 * (C_d0 * ‖φ z‖ ^ 2 + C_d1 * r ^ 2 *
      ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
        ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2)) volume :=
    ((hi_φ.const_mul C_d0).add (hi_dzbar.const_mul (C_d1 * r ^ 2))).const_mul 2
  have hiR : Integrable (fun z => 2 * ‖dbarCoord Mφ z‖ ^ 2 +
      2 * (C_d0 * ‖φ z‖ ^ 2 + C_d1 * r ^ 2 *
        ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
          ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2)) volume :=
    (hi_Mφ.const_mul 2).add hi_err
  refine (integral_mono hiL hiR hpt).trans_eq ?_
  rw [integral_add (hi_Mφ.const_mul 2) hi_err, integral_const_mul, integral_const_mul,
    integral_add (hi_φ.const_mul C_d0) (hi_dzbar.const_mul (C_d1 * r ^ 2)),
    integral_const_mul, integral_const_mul]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun I _ =>
    integrable_finsetSum _ fun K _ => hint_φ k I K]
  have hS : (∑ k : Fin n, ∫ z, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
      ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2) =
      ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
        ∫ z, ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun K _ => hint_φ k I K]
    exact Finset.sum_congr rfl fun I _ => integral_finsetSum _ fun K _ => hint_φ k I K
  rw [hS]
  dsimp only [C_d0, C_d1]
  ring

private lemma garding_RHS_vth_M (z₀ : Cn n)
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ)
    {C₀ : ℝ} (hM_bd0 : ∀ a b : FormIdx n p s, ‖MMat G κ z₀ a b‖ ≤ C₀)
    {φ : PQForm n p s} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ z, ‖vartheta0 (fun w => MOp G κ z₀ (φ w)) z‖ ^ 2) ≤
      ((Fintype.card (MultiIdx n (s - 1)) : ℝ) * (n : ℝ) ^ 2) *
        ((Fintype.card (FormIdx n p s) : ℝ) ^ 2 * C₀ ^ 2) *
        ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2 := by
  let ψ : PQForm n p s := fun z => MOp G κ z₀ (φ z)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_apply_MOp_const z₀ G κ hφ
  have hψc : HasCompactSupport ψ := hasCompactSupport_apply_MOp_const z₀ G κ hφc
  have hvth := integral_norm_sq_vartheta0_le ψ hψ hψc
  let N_idx : ℕ := Fintype.card (FormIdx n p s)
  let C_M0 : ℝ := (N_idx : ℝ) ^ 2 * C₀ ^ 2
  have hdzbar_bound : ∀ (k : Fin n) (z : Cn n),
      (∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
        ‖dzbar k (PQForm.coeff ψ I J) z‖ ^ 2) ≤
        C_M0 * ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
          ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := by
    intro k z
    have hI : ∀ I : MultiIdx n p, ∀ J : MultiIdx n s,
        ‖dzbar k (PQForm.coeff ψ I J) z‖ ^ 2 ≤
          (N_idx : ℝ) * C₀ ^ 2 * ∑ a : FormIdx n p s, ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖ ^ 2 := by
      intro I J
      rw [dzbar_apply_MOp_const z₀ G κ hφ k I J z]
      have htri : ‖∑ a : FormIdx n p s,
          MMat G κ z₀ (I, J) a * dzbar k (PQForm.coeff φ a.1 a.2) z‖ ≤
          ∑ a : FormIdx n p s, C₀ * ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM_bd0 (I, J) a) (norm_nonneg _)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      refine hsq.trans ((sq_sum_le_card_mul_sum_sq).trans ?_)
      rw [Finset.card_univ]
      have hsum_sq : (∑ a : FormIdx n p s, (C₀ * ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖) ^ 2) =
          C₀ ^ 2 * ∑ a : FormIdx n p s, ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hsum_sq]
      have hmul : (Fintype.card (FormIdx n p s) : ℝ) *
          (C₀ ^ 2 * ∑ a : FormIdx n p s, ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖ ^ 2) =
          (N_idx : ℝ) * C₀ ^ 2 * ∑ a : FormIdx n p s, ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖ ^ 2 := by
        dsimp only [N_idx]; ring
      exact hmul.le
    have hsum_IJ : (∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
        ‖dzbar k (PQForm.coeff ψ I J) z‖ ^ 2) ≤
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ((N_idx : ℝ) * C₀ ^ 2 * ∑ a : FormIdx n p s,
            ‖dzbar k (PQForm.coeff φ a.1 a.2) z‖ ^ 2) :=
      Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hI I J
    refine hsum_IJ.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.sum_prod_type]
    dsimp only [C_M0, N_idx]
    simp only [Fintype.card_prod, Nat.cast_mul]
    ring
  have hint_ψ : ∀ (k : Fin n) (I : MultiIdx n p) (J : MultiIdx n s),
      Integrable (fun z => ‖dzbar k (PQForm.coeff ψ I J) z‖ ^ 2) volume := fun k I J =>
    integrable_norm_sq_dzbar (contDiff_coeff hψ I J) (hasCompactSupport_coeff hψc I J) k
  have hint_φ : ∀ (k : Fin n) (I : MultiIdx n p) (K : MultiIdx n s),
      Integrable (fun z => ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2) volume := fun k I K =>
    integrable_norm_sq_dzbar (contDiff_coeff hφ I K) (hasCompactSupport_coeff hφc I K) k
  have hsum_int : (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
      ∫ z, ‖dzbar k (PQForm.coeff ψ I J) z‖ ^ 2) ≤
      C_M0 * ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
        ∫ z, ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := by
    have hk_int : ∀ k : Fin n,
        (∑ I : MultiIdx n p, ∑ J : MultiIdx n s, ∫ z, ‖dzbar k (PQForm.coeff ψ I J) z‖ ^ 2) ≤
          C_M0 * ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
            ∫ z, ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := by
      intro k
      have hL2 : (∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ∫ z, ‖dzbar k (PQForm.coeff ψ I J) z‖ ^ 2) =
          ∫ z, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
            ‖dzbar k (PQForm.coeff ψ I J) z‖ ^ 2 := by
        rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_ψ k I J]
        exact Finset.sum_congr rfl fun I _ => (integral_finsetSum _ fun J _ => hint_ψ k I J).symm
      have hR2 : C_M0 * (∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
          ∫ z, ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2) =
          ∫ z, C_M0 * ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
            ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun I _ =>
          integrable_finsetSum _ fun K _ => hint_φ k I K]
        congr 1
        exact Finset.sum_congr rfl fun I _ => (integral_finsetSum _ fun K _ => hint_φ k I K).symm
      have hi1 : Integrable (fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ‖dzbar k (PQForm.coeff ψ I J) z‖ ^ 2) volume :=
        integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_ψ k I J
      have hi2 : Integrable (fun z => C_M0 * ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
          ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2) volume :=
        (integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun K _ => hint_φ k I K).const_mul _
      rw [hL2, hR2]
      exact integral_mono hi1 hi2 (hdzbar_bound k)
    calc (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ∫ z, ‖dzbar k (PQForm.coeff ψ I J) z‖ ^ 2)
        ≤ ∑ k : Fin n, C_M0 * ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
            ∫ z, ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => hk_int k
      _ = C_M0 * ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
            ∫ z, ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  refine hvth.trans ?_
  refine (mul_le_mul_of_nonneg_left hsum_int (by positivity)).trans_eq ?_
  dsimp only [C_M0, N_idx]
  ring

/-- Local Gårding inequality on a small ball `B(z₀, r) ⊆ U` around `z₀ ∈ U`:
all first `∂̄_k` derivatives (and hence full real gradient) of `φ ∈ C_c^∞(B(z₀, r))` are
controlled in `L²` by `‖∂̄(M(·) φ)‖₂² + ‖ϑ₀ φ‖₂² + ‖φ‖₂²`. -/
theorem garding_ball {U : Set (Cn n)} (hU : IsOpen U) {z₀ : Cn n} (hz₀ : z₀ ∈ U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball z₀ r ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ φ : PQForm n p s, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r →
        (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2) ≤
          C * ((∫ z, ‖dbarCoord (fun w => MOp G κ w (φ w)) z‖ ^ 2) +
            (∫ z, ‖vartheta0 φ z‖ ^ 2) + (∫ z, ‖φ z‖ ^ 2)) := by
  obtain ⟨r₂, hr₂, hr₂U⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r₁ : ℝ := r₂ / 2
  have hr₁ : 0 < r₁ := half_pos hr₂
  let B : Set (Cn n) := Metric.closedBall z₀ r₁
  have hBc : IsCompact B := isCompact_closedBall z₀ r₁
  have hBne : B.Nonempty := ⟨z₀, Metric.mem_closedBall_self hr₁.le⟩
  have hBU : B ⊆ U := fun z hz => hr₂U (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr₂)))
  obtain ⟨α₀, hα₀, hM_pos⟩ := exists_pos_lower_bound_MOp (p := p) (q := s) hBc hBU hG hG_pos hκ hκ_pos
  have hbound : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ z ∈ B, ∀ a b : FormIdx n p s,
        ‖MMat G κ z a b‖ ≤ C₀ ∧ ‖fderiv ℝ (fun w => MMat G κ w a b) z‖ ≤ C₁ := by
    let g : (FormIdx n p s × FormIdx n p s) → Cn n → ℝ :=
      fun ab z => ‖MMat G κ z ab.1 ab.2‖
    let g' : (FormIdx n p s × FormIdx n p s) → Cn n → ℝ :=
      fun ab z => ‖fderiv ℝ (fun w => MMat G κ w ab.1 ab.2) z‖
    have hg_cont : ∀ ab, ContinuousOn (g ab) B := fun ab =>
      ((contDiffOn_MMat hG hκ hκ_pos ab.1 ab.2).continuousOn.mono hBU).norm
    have hfd_cont : ∀ ab : FormIdx n p s × FormIdx n p s,
        ContDiffOn ℝ ∞ (fderiv ℝ (fun w => MMat G κ w ab.1 ab.2)) U := fun ab =>
      (contDiffOn_MMat hG hκ hκ_pos ab.1 ab.2).fderiv_of_isOpen hU (by simp)
    have hg'_cont : ∀ ab, ContinuousOn (g' ab) B := fun ab =>
      ((hfd_cont ab).continuousOn.mono hBU).norm
    let C₀_fn : FormIdx n p s × FormIdx n p s → ℝ :=
      fun ab => g ab (hBc.exists_isMaxOn hBne (hg_cont ab)).choose
    let C₁_fn : FormIdx n p s × FormIdx n p s → ℝ :=
      fun ab => g' ab (hBc.exists_isMaxOn hBne (hg'_cont ab)).choose
    let C₀ : ℝ := ∑ ab, C₀_fn ab
    let C₁ : ℝ := ∑ ab, C₁_fn ab
    have hC₀_nonneg : ∀ ab, 0 ≤ C₀_fn ab := fun _ => norm_nonneg _
    have hC₁_nonneg : ∀ ab, 0 ≤ C₁_fn ab := fun _ => norm_nonneg _
    refine ⟨C₀, C₁, Finset.sum_nonneg fun ab _ => hC₀_nonneg ab,
      Finset.sum_nonneg fun ab _ => hC₁_nonneg ab, fun z hz a b => ⟨?_, ?_⟩⟩
    · have hmax := (hBc.exists_isMaxOn hBne (hg_cont (a, b))).choose_spec.2 hz
      exact hmax.trans (Finset.single_le_sum (fun ab _ => hC₀_nonneg ab) (Finset.mem_univ (a, b)))
    · have hmax := (hBc.exists_isMaxOn hBne (hg'_cont (a, b))).choose_spec.2 hz
      exact hmax.trans (Finset.single_le_sum (fun ab _ => hC₁_nonneg ab) (Finset.mem_univ (a, b)))
  obtain ⟨C₀, C₁, hC₀, hC₁, hM_bd⟩ := hbound
  let N_idx : ℕ := Fintype.card (FormIdx n p s)
  let N_1 : ℕ := Fintype.card (MultiIdx n (s + 1))
  let N_m : ℕ := Fintype.card (MultiIdx n (s - 1))
  let C_db : ℝ := (N_1 : ℝ) * ((s : ℝ) + 1) ^ 2
  let C_vt : ℝ := (N_m : ℝ) * (n : ℝ) ^ 2
  let C_M0 : ℝ := (N_idx : ℝ) ^ 2 * C₀ ^ 2
  let C_d1 : ℝ := 2 * (N_1 : ℝ) * ((s : ℝ) + 1) ^ 2 * (N_idx : ℝ) ^ 2 * C₁ ^ 2
  let C_d0 : ℝ := 2 * (N_1 : ℝ) * ((s : ℝ) + 1) ^ 2 * (N_idx : ℝ) ^ 3 * C₁ ^ 2 * (n : ℝ)
  let δ : ℝ := α₀ / (2 * (C_db + C_vt * C_M0 + 1))
  have hδ : 0 < δ := by positivity
  let A_err : ℝ := C_d1 / δ
  let r : ℝ := min r₁ (Real.sqrt (α₀ / (4 * (A_err + 1))))
  have hr : 0 < r := lt_min hr₁ (Real.sqrt_pos.mpr (by positivity))
  have hr_le : r ≤ r₁ := min_le_left _ _
  have hrU : Metric.ball z₀ r ⊆ U := (Metric.ball_subset_ball hr_le).trans
    (Metric.ball_subset_closedBall.trans hBU)
  have hAr_le : A_err * r ^ 2 ≤ α₀ / 4 := by
    have hr2_le : r ≤ Real.sqrt (α₀ / (4 * (A_err + 1))) := min_le_right _ _
    have hsq : r ^ 2 ≤ α₀ / (4 * (A_err + 1)) := by
      calc r ^ 2 ≤ (Real.sqrt (α₀ / (4 * (A_err + 1)))) ^ 2 :=
            pow_le_pow_left₀ hr.le hr2_le 2
        _ = α₀ / (4 * (A_err + 1)) := Real.sq_sqrt (by positivity)
    have hAe : 0 ≤ A_err := by positivity
    calc A_err * r ^ 2 ≤ A_err * (α₀ / (4 * (A_err + 1))) :=
          mul_le_mul_of_nonneg_left hsq hAe
      _ = (A_err / (A_err + 1)) * (α₀ / 4) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
          ring
      _ ≤ 1 * (α₀ / 4) := mul_le_mul_of_nonneg_right
            ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = α₀ / 4 := one_mul _
  let K_rhs : ℝ := max (1 / δ) (max (1 / (2 * δ)) (C_d0 / δ)) + 1
  have hK_rhs : 0 < K_rhs := by positivity
  refine ⟨r, hr, hrU, K_rhs / (α₀ / 2), by positivity, fun φ hφ hφc hφr => ?_⟩
  let M₀ : FormFiber n p s → FormFiber n p s := MOp G κ z₀
  let ψ : PQForm n p s := fun z => M₀ (φ z)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_apply_MOp_const z₀ G κ hφ
  have hψc : HasCompactSupport ψ := hasCompactSupport_apply_MOp_const z₀ G κ hφc
  have hbk := bochner_kodaira_euclid hφ hφc hψ hψc
  let S_grad : ℝ := ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
    ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2
  let Mφ : PQForm n p s := fun z => MOp G κ z (φ z)
  have hMφ := contDiff_apply_MOp hU hG hκ hκ_pos hφ hφc (hφr.trans hrU)
  have hz0B : z₀ ∈ B := Metric.mem_closedBall_self hr₁.le
  have hLHS_ge : α₀ * S_grad ≤
      (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
        ∫ z, dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)).re :=
    garding_LHS_ge z₀ G κ α₀ (hM_pos z₀ hz0B) hφ hφc
  have hRHS_dbar_M : (∫ z, ‖dbarCoord ψ z‖ ^ 2) ≤
      2 * (∫ z, ‖dbarCoord Mφ z‖ ^ 2) + 2 * C_d0 * (∫ z, ‖φ z‖ ^ 2) + 2 * C_d1 * r ^ 2 * S_grad := by
    simpa only [N_idx, N_1, C_d0, C_d1, S_grad, ψ, M₀, Mφ] using
      garding_RHS_dbar_M hU z₀ hr hr_le hrU hG hκ hκ_pos hC₁ (fun z hz a b => (hM_bd z hz a b).2)
        hφ hφc hφr
  have hRHS_vth_M : (∫ z, ‖vartheta0 ψ z‖ ^ 2) ≤ C_vt * C_M0 * S_grad := by
    simpa only [N_m, N_idx, C_vt, C_M0, S_grad, ψ, M₀] using
      garding_RHS_vth_M z₀ G κ (fun a b => (hM_bd z₀ hz0B a b).1) hφ hφc
  have hRHS_dbar_φ : (∫ z, ‖dbarCoord φ z‖ ^ 2) ≤ C_db * S_grad := by
    have hiL : Integrable (fun z => ‖dbarCoord φ z‖ ^ 2) volume :=
      ((contDiff_dbarCoord hφ).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_norm_sq (hasCompactSupport_dbarCoord hφc))
    have hint_φ : ∀ (k : Fin n) (I : MultiIdx n p) (K : MultiIdx n s),
        Integrable (fun z => ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2) volume := fun k I K =>
      integrable_norm_sq_dzbar (contDiff_coeff hφ I K) (hasCompactSupport_coeff hφc I K) k
    have hiR : Integrable (fun z => C_db * ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n s,
        ‖dzbar k (PQForm.coeff φ I K) z‖ ^ 2) volume :=
      (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun I _ =>
        integrable_finsetSum _ fun K _ => hint_φ k I K).const_mul _
    refine (integral_mono hiL hiR (norm_sq_dbarCoord_le φ)).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun I _ =>
      integrable_finsetSum _ fun K _ => hint_φ k I K]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun K _ => hint_φ k I K]
    exact Finset.sum_congr rfl fun I _ => integral_finsetSum _ fun K _ => hint_φ k I K
  have hbk_re : (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
        ∫ z, dzbar k (PQForm.coeff φ I J) z * conj (dzbar k (PQForm.coeff ψ I J) z)).re =
      (∫ z, orthoInner (dbarCoord φ z) (dbarCoord ψ z)).re +
        (∫ z, orthoInner (vartheta0 φ z) (vartheta0 ψ z)).re := by
    rw [hbk, Complex.add_re]
  have hint_db : Integrable (fun z => orthoInner (dbarCoord φ z) (dbarCoord ψ z)) volume := by
    have hc : Continuous (fun z => orthoInner (dbarCoord φ z) (dbarCoord ψ z)) := by
      unfold orthoInner
      exact continuous_finsetSum Finset.univ fun I _ =>
        continuous_finsetSum Finset.univ fun J _ =>
          (contDiff_coeff (contDiff_dbarCoord hφ) I J).continuous.mul
            (Complex.conjCLE.continuous.comp (contDiff_coeff (contDiff_dbarCoord hψ) I J).continuous)
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_dbarCoord hφc).isCompact
        fun z hz => by
          by_contra hzn
          apply hz
          have h0 : dbarCoord φ z = 0 := image_eq_zero_of_notMem_tsupport hzn
          simp [orthoInner, h0])
  have hint_vt : Integrable (fun z => orthoInner (vartheta0 φ z) (vartheta0 ψ z)) volume := by
    have hc : Continuous (fun z => orthoInner (vartheta0 φ z) (vartheta0 ψ z)) := by
      unfold orthoInner
      exact continuous_finsetSum Finset.univ fun I _ =>
        continuous_finsetSum Finset.univ fun K _ =>
          (contDiff_coeff (contDiff_vartheta0 hφ) I K).continuous.mul
            (Complex.conjCLE.continuous.comp (contDiff_coeff (contDiff_vartheta0 hψ) I K).continuous)
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_vartheta0 hφc).isCompact
        fun z hz => by
          by_contra hzn
          apply hz
          have h0 : vartheta0 φ z = 0 := image_eq_zero_of_notMem_tsupport hzn
          simp [orthoInner, h0])
  have hi_dbφ : Integrable (fun z => ‖dbarCoord φ z‖ ^ 2) volume :=
    ((contDiff_dbarCoord hφ).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hasCompactSupport_dbarCoord hφc))
  have hi_dbψ : Integrable (fun z => ‖dbarCoord ψ z‖ ^ 2) volume :=
    ((contDiff_dbarCoord hψ).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hasCompactSupport_dbarCoord hψc))
  have hi_vtφ : Integrable (fun z => ‖vartheta0 φ z‖ ^ 2) volume :=
    ((contDiff_vartheta0 hφ).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hasCompactSupport_vartheta0 hφc))
  have hi_vtψ : Integrable (fun z => ‖vartheta0 ψ z‖ ^ 2) volume :=
    ((contDiff_vartheta0 hψ).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hasCompactSupport_vartheta0 hψc))
  have hterm_db : (∫ z, orthoInner (dbarCoord φ z) (dbarCoord ψ z)).re ≤
      (δ / 2) * (∫ z, ‖dbarCoord φ z‖ ^ 2) + (1 / (2 * δ)) * (∫ z, ‖dbarCoord ψ z‖ ^ 2) := by
    change Complex.reCLM (∫ z, orthoInner (dbarCoord φ z) (dbarCoord ψ z)) ≤ _
    rw [← Complex.reCLM.integral_comp_comm hint_db]
    have hpt : ∀ z : Cn n, (orthoInner (dbarCoord φ z) (dbarCoord ψ z)).re ≤
        (δ / 2) * ‖dbarCoord φ z‖ ^ 2 + (1 / (2 * δ)) * ‖dbarCoord ψ z‖ ^ 2 := fun z =>
      (re_orthoInner_le_norm _ _).trans (mul_le_peter_paul hδ)
    have hiR : Integrable (fun z => (δ / 2) * ‖dbarCoord φ z‖ ^ 2 +
        (1 / (2 * δ)) * ‖dbarCoord ψ z‖ ^ 2) volume :=
      (hi_dbφ.const_mul _).add (hi_dbψ.const_mul _)
    refine (integral_mono (Complex.reCLM.integrable_comp hint_db) hiR hpt).trans_eq ?_
    rw [integral_add (hi_dbφ.const_mul (δ / 2)) (hi_dbψ.const_mul (1 / (2 * δ))),
      integral_const_mul, integral_const_mul]
  have hterm_vt : (∫ z, orthoInner (vartheta0 φ z) (vartheta0 ψ z)).re ≤
      (δ / 2) * (∫ z, ‖vartheta0 ψ z‖ ^ 2) + (1 / (2 * δ)) * (∫ z, ‖vartheta0 φ z‖ ^ 2) := by
    change Complex.reCLM (∫ z, orthoInner (vartheta0 φ z) (vartheta0 ψ z)) ≤ _
    rw [← Complex.reCLM.integral_comp_comm hint_vt]
    have hpt : ∀ z : Cn n, (orthoInner (vartheta0 φ z) (vartheta0 ψ z)).re ≤
        (δ / 2) * ‖vartheta0 ψ z‖ ^ 2 + (1 / (2 * δ)) * ‖vartheta0 φ z‖ ^ 2 := fun z =>
      (re_orthoInner_le_norm _ _).trans (by rw [mul_comm]; exact mul_le_peter_paul hδ)
    have hiR : Integrable (fun z => (δ / 2) * ‖vartheta0 ψ z‖ ^ 2 +
        (1 / (2 * δ)) * ‖vartheta0 φ z‖ ^ 2) volume :=
      (hi_vtψ.const_mul _).add (hi_vtφ.const_mul _)
    refine (integral_mono (Complex.reCLM.integrable_comp hint_vt) hiR hpt).trans_eq ?_
    rw [integral_add (hi_vtψ.const_mul (δ / 2)) (hi_vtφ.const_mul (1 / (2 * δ))),
      integral_const_mul, integral_const_mul]
  have hbound_RHS : α₀ * S_grad ≤
      ((δ / 2) * (C_db + C_vt * C_M0) + A_err * r ^ 2) * S_grad +
        ((1 / δ) * (∫ z, ‖dbarCoord Mφ z‖ ^ 2) + (1 / (2 * δ)) * (∫ z, ‖vartheta0 φ z‖ ^ 2) +
          (C_d0 / δ) * (∫ z, ‖φ z‖ ^ 2)) := by
    have h1 := hLHS_ge.trans (hbk_re ▸ add_le_add hterm_db hterm_vt)
    have hdb1 : (δ / 2) * (∫ z, ‖dbarCoord φ z‖ ^ 2) ≤ (δ / 2) * (C_db * S_grad) :=
      mul_le_mul_of_nonneg_left hRHS_dbar_φ (by positivity)
    have hdb2 : (1 / (2 * δ)) * (∫ z, ‖dbarCoord ψ z‖ ^ 2) ≤
        (1 / (2 * δ)) * (2 * (∫ z, ‖dbarCoord Mφ z‖ ^ 2) + 2 * C_d0 * (∫ z, ‖φ z‖ ^ 2) +
          2 * C_d1 * r ^ 2 * S_grad) :=
      mul_le_mul_of_nonneg_left hRHS_dbar_M (by positivity)
    have hvt1 : (δ / 2) * (∫ z, ‖vartheta0 ψ z‖ ^ 2) ≤ (δ / 2) * (C_vt * C_M0 * S_grad) :=
      mul_le_mul_of_nonneg_left hRHS_vth_M (by positivity)
    have h2 : ((δ / 2) * (∫ z, ‖dbarCoord φ z‖ ^ 2) + (1 / (2 * δ)) * (∫ z, ‖dbarCoord ψ z‖ ^ 2)) +
        ((δ / 2) * (∫ z, ‖vartheta0 ψ z‖ ^ 2) + (1 / (2 * δ)) * (∫ z, ‖vartheta0 φ z‖ ^ 2)) ≤
        ((δ / 2) * (C_db * S_grad) +
          (1 / (2 * δ)) * (2 * (∫ z, ‖dbarCoord Mφ z‖ ^ 2) + 2 * C_d0 * (∫ z, ‖φ z‖ ^ 2) +
            2 * C_d1 * r ^ 2 * S_grad)) +
        ((δ / 2) * (C_vt * C_M0 * S_grad) + (1 / (2 * δ)) * (∫ z, ‖vartheta0 φ z‖ ^ 2)) :=
      add_le_add (add_le_add hdb1 hdb2) (add_le_add hvt1 le_rfl)
    refine (h1.trans h2).trans_eq ?_
    dsimp only [A_err]
    field_simp
    ring
  have hδ_le : (δ / 2) * (C_db + C_vt * C_M0) ≤ α₀ / 4 := by
    have h1 : (δ / 2) * (C_db + C_vt * C_M0) =
        ((C_db + C_vt * C_M0) / (C_db + C_vt * C_M0 + 1)) * (α₀ / 4) := by
      dsimp only [δ]
      field_simp
      ring
    rw [h1]
    have hdenom : 0 < C_db + C_vt * C_M0 + 1 := by positivity
    have hle1 : (C_db + C_vt * C_M0) / (C_db + C_vt * C_M0 + 1) ≤ 1 :=
      (div_le_one hdenom).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
  have hS_nonneg : 0 ≤ S_grad :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun I _ =>
      Finset.sum_nonneg fun J _ => integral_nonneg fun z => sq_nonneg _
  have hcoef1 : 1 / δ ≤ K_rhs := by linarith [le_max_left (1 / δ) (max (1 / (2 * δ)) (C_d0 / δ))]
  have hcoef2 : 1 / (2 * δ) ≤ K_rhs := by
    linarith [le_trans (le_max_left (1 / (2 * δ)) (C_d0 / δ))
      (le_max_right (1 / δ) (max (1 / (2 * δ)) (C_d0 / δ)))]
  have hcoef3 : C_d0 / δ ≤ K_rhs := by
    linarith [le_trans (le_max_right (1 / (2 * δ)) (C_d0 / δ))
      (le_max_right (1 / δ) (max (1 / (2 * δ)) (C_d0 / δ)))]
  have hi_nn1 : 0 ≤ ∫ z, ‖dbarCoord Mφ z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hi_nn2 : 0 ≤ ∫ z, ‖vartheta0 φ z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hi_nn3 : 0 ≤ ∫ z, ‖φ z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hmain : (α₀ / 2) * S_grad ≤
      K_rhs * ((∫ z, ‖dbarCoord Mφ z‖ ^ 2) + (∫ z, ‖vartheta0 φ z‖ ^ 2) + (∫ z, ‖φ z‖ ^ 2)) := by
    have ha : ((δ / 2) * (C_db + C_vt * C_M0) + A_err * r ^ 2) * S_grad ≤ (α₀ / 2) * S_grad := by
      refine mul_le_mul_of_nonneg_right (by linarith) hS_nonneg
    have hb : (1 / δ) * (∫ z, ‖dbarCoord Mφ z‖ ^ 2) + (1 / (2 * δ)) * (∫ z, ‖vartheta0 φ z‖ ^ 2) +
        (C_d0 / δ) * (∫ z, ‖φ z‖ ^ 2) ≤
        K_rhs * ((∫ z, ‖dbarCoord Mφ z‖ ^ 2) + (∫ z, ‖vartheta0 φ z‖ ^ 2) + (∫ z, ‖φ z‖ ^ 2)) := by
      linarith [mul_le_mul_of_nonneg_right hcoef1 hi_nn1,
        mul_le_mul_of_nonneg_right hcoef2 hi_nn2, mul_le_mul_of_nonneg_right hcoef3 hi_nn3]
    linarith
  have hdiv := div_le_div_of_nonneg_right hmain (by positivity : 0 ≤ α₀ / 2)
  have hα2 : α₀ / 2 ≠ 0 := by linarith
  calc S_grad = (α₀ / 2) * S_grad / (α₀ / 2) := by field_simp
    _ ≤ K_rhs * ((∫ z, ‖dbarCoord Mφ z‖ ^ 2) + (∫ z, ‖vartheta0 φ z‖ ^ 2) +
        (∫ z, ‖φ z‖ ^ 2)) / (α₀ / 2) := hdiv
    _ = K_rhs / (α₀ / 2) *
        ((∫ z, ‖dbarCoord Mφ z‖ ^ 2) + (∫ z, ‖vartheta0 φ z‖ ^ 2) + (∫ z, ‖φ z‖ ^ 2)) := by
      ring

end BochnerAndGarding

/-! ## 3. Mollification, Friedrichs commutator, cutoff weak Leibniz, and H¹ regularity -/

section MollifyAndH1

open CConvexGromov.Standard.Mkh (HasWeakDeriv tavg mollify friedrichsConst
  exists_bump_friedrichsConst_le schur_bound bumpAt contDiff_bumpAt hasCompactSupport_bumpAt
  mollify_eq_integral fderiv_mollify fderiv_bumpAt fderiv_mollify_eq tendsto_mollify
  memLp_two_of_continuous_hasCompactSupport memLp_fderiv_apply hasWeakDeriv_of_contDiff
  hasWeakDeriv_zero eLpNorm_two_sq tavg_bound tavg_ae_integrable
  continuous_dnormed hasCompactSupport_dnormed integrable_dnormed)

variable {n p q s : ℕ}

/-- Real-valued scalar `L²` norm from `MemLp`. -/
private lemma integral_norm_sq_eq_toReal_eLpNorm_sq {v : Cn n → ℂ} (hv : MemLp v 2 volume) :
    (∫ z, ‖v z‖ ^ 2) = (eLpNorm v 2 volume).toReal ^ 2 := by
  have hint : Integrable (fun z => ‖v z‖ ^ 2) volume := by
    simpa using hv.integrable_norm_rpow (by norm_num) (by norm_num)
  have h0 : ∀ z, 0 ≤ ‖v z‖ ^ 2 := fun _ => sq_nonneg _
  have hof : ENNReal.ofReal (∫ z, ‖v z‖ ^ 2) = eLpNorm v 2 volume ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0),
      eLpNorm_two_sq _ _ hv.aestronglyMeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hne : eLpNorm v 2 volume ≠ ⊤ := hv.eLpNorm_lt_top.ne
  calc (∫ z, ‖v z‖ ^ 2) = (ENNReal.ofReal (∫ z, ‖v z‖ ^ 2)).toReal :=
        (ENNReal.toReal_ofReal (integral_nonneg h0)).symm
    _ = (eLpNorm v 2 volume ^ 2).toReal := by rw [hof]
    _ = (eLpNorm v 2 volume).toReal ^ 2 := by rw [ENNReal.toReal_pow]

/-- Bound `eLpNorm v 2 volume` by `ENNReal.ofReal (Real.sqrt C)` from `∫ ‖v‖² ≤ C`. -/
private lemma eLpNorm_two_le_ofReal_sqrt_of_integral_le {v : Cn n → ℂ} (hv : MemLp v 2 volume)
    {C : ℝ} (hC : 0 ≤ C) (hint : (∫ z, ‖v z‖ ^ 2) ≤ C) :
    eLpNorm v 2 volume ≤ ENNReal.ofReal (Real.sqrt C) := by
  have hne : eLpNorm v 2 volume ≠ ⊤ := hv.eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : (eLpNorm v 2 volume).toReal ^ 2 ≤ (Real.sqrt C) ^ 2 := by
    rw [← integral_norm_sq_eq_toReal_eLpNorm_sq hv, Real.sq_sqrt hC]
    exact hint
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm v 2 volume), Real.sqrt_nonneg C]

/-- `∫ ‖v‖² ≤ C²` from `eLpNorm v 2 ≤ ENNReal.ofReal C`. -/
private lemma integral_norm_sq_le_of_eLpNorm_le {v : Cn n → ℂ} (hv : MemLp v 2 volume)
    {C : ℝ} (hC : 0 ≤ C) (he : eLpNorm v 2 volume ≤ ENNReal.ofReal C) :
    (∫ z, ‖v z‖ ^ 2) ≤ C ^ 2 := by
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq hv]
  have h1 : (eLpNorm v 2 volume).toReal ≤ C := ENNReal.toReal_le_of_le_ofReal hC he
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2

/-- Construct `MemLp v 2 volume` from `AEStronglyMeasurable` and `Integrable (fun z => ‖v z‖ ^ 2)`. -/
private lemma memLp_two_of_integrable_norm_sq {v : Cn n → ℂ}
    (hm : AEStronglyMeasurable v volume) (hi : Integrable (fun z => ‖v z‖ ^ 2) volume) :
    MemLp v 2 volume := by
  rw [memLp_iff]
  have hsq : eLpNorm v 2 volume ^ 2 = ENNReal.ofReal (∫ z, ‖v z‖ ^ 2) := by
    rw [eLpNorm_two_sq _ _ hm,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hlt : eLpNorm v 2 volume ^ 2 < ⊤ := by
    rw [hsq]
    exact ENNReal.ofReal_lt_top
  exact (ENNReal.pow_lt_top_iff.mp hlt).resolve_right two_ne_zero

private lemma dzbar_ofReal_eq_conj_dz {f : Cn n → ℝ} {z : Cn n} (hf : DifferentiableAt ℝ f z)
    (k : Fin n) :
    dzbar k (fun y => (f y : ℂ)) z = conj (dz k (fun y => (f y : ℂ)) z) := by
  have hfd : fderiv ℝ (fun y => (f y : ℂ)) z =
      Complex.ofRealCLM.comp (fderiv ℝ f z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simp only [dzbar, dzbarDir, dz, dzDir, hfd, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]
  apply Complex.ext <;> simp

/-- Pointwise relation `vtilde = κ ♯_G v` on `ℂⁿ`. -/
noncomputable def vtilde (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ)
    (v : PQForm n p q) (z : Cn n) : FormFiber n p q :=
  (κ z : ℂ) • metricSharp (G z) (v z)

/-- Explicit matrix entries of `vtilde G κ`. -/
noncomputable def SharpMat (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ) (z : Cn n)
    (a b : FormIdx n p q) : ℂ :=
  (κ z : ℂ) *
    (((G z)⁻¹).transpose.submatrix b.1.toTuple a.1.toTuple).det *
    (((G z)⁻¹).submatrix b.2.toTuple a.2.toTuple).det

private lemma coeff_vtilde (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ)
    (v : PQForm n p q) (z : Cn n) (I : MultiIdx n p) (J : MultiIdx n q) :
    PQForm.coeff (vtilde G κ v) I J z =
      ∑ a : FormIdx n p q, SharpMat G κ z (I, J) a * PQForm.coeff v a.1 a.2 z := by
  change FormFiber.coeff ((κ z : ℂ) • metricSharp (G z) (v z)) I J = _
  unfold metricSharp exteriorMap SharpMat
  simp only [FormFiber.coeff_smul, FormFiber.coeff_ofCoeff, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
  dsimp only [PQForm.coeff, FormFiber.coeff]
  ring

private lemma contDiffOn_SharpMat {U : Set (Cn n)} {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    (hκ : ContDiffOn ℝ ∞ κ U) (a b : FormIdx n p q) :
    ContDiffOn ℝ ∞ (fun z => SharpMat G κ z a b) U := by
  have hdet : ∀ z ∈ U, (G z).det ≠ 0 := fun z hz => by
    have hd := (hG_pos z hz).det_pos
    rw [Complex.lt_def] at hd
    exact Complex.ne_zero_of_re_pos hd.1
  have hGi : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ j k) U := fun j k =>
    Cited.contDiffOn_matrix_inv hG hdet j k
  have hκc : ContDiffOn ℝ ∞ (fun z => (κ z : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hκ
  have hd1 : ContDiffOn ℝ ∞ (fun z => (((G z)⁻¹).transpose.submatrix b.1.toTuple a.1.toTuple).det) U :=
    Cited.contDiffOn_matrix_det fun i j => hGi (a.1.toTuple j) (b.1.toTuple i)
  have hd2 : ContDiffOn ℝ ∞ (fun z => (((G z)⁻¹).submatrix b.2.toTuple a.2.toTuple).det) U :=
    Cited.contDiffOn_matrix_det fun i j => hGi (b.2.toTuple i) (a.2.toTuple j)
  exact (hκc.mul hd1).mul hd2

lemma contDiffOn_isL2LocForm {U : Set (Cn n)} (hU : IsOpen U) {f : PQForm n p q}
    (hf : ContDiffOn ℝ ∞ f U) : IsL2LocForm U f := by
  refine ⟨(hf.continuousOn.aestronglyMeasurable hU.measurableSet), fun K hKc hKU => ?_⟩
  exact ((hf.continuousOn.mono hKU).norm.pow 2).integrableOn_compact hKc

lemma memLp_smul_cutoff_of_isL2LocForm {U : Set (Cn n)} (hU : IsOpen U)
    {v : PQForm n p q} (hv : IsL2LocForm U v) {χ : Cn n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    MemLp (fun z => (χ z : ℂ) * PQForm.coeff v I J z) 2 volume := by
  have hmU : AEStronglyMeasurable (fun z => (χ z : ℂ) * PQForm.coeff v I J z) (volume.restrict U) :=
    ((Complex.ofRealCLM.continuous.comp hχ.continuous).aestronglyMeasurable).mul
      ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
        hv.1)
  have hm : AEStronglyMeasurable (fun z => (χ z : ℂ) * PQForm.coeff v I J z) volume := by
    have hind : Set.indicator U (fun z => (χ z : ℂ) * PQForm.coeff v I J z) =
        fun z => (χ z : ℂ) * PQForm.coeff v I J z := by
      funext z
      by_cases hz : z ∈ U
      · simp [hz]
      · have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hχU h)
        simp [hz, h0]
    rw [← hind]
    exact (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr hmU
  have hχc' : Continuous (fun z => (χ z : ℂ)) := Complex.ofRealCLM.continuous.comp hχ.continuous
  obtain ⟨M, hM⟩ := (hχc.comp_left Complex.ofReal_zero).exists_bound_of_continuous hχc'
  have hK : IsCompact (tsupport χ) := hχc
  have hi_dom : Integrable ((tsupport χ).indicator (fun z => M ^ 2 * ‖v z‖ ^ 2)) volume :=
    IntegrableOn.integrable_indicator ((hv.2 (tsupport χ) hK hχU).const_mul (M ^ 2)) hK.measurableSet
  have hm_sq : AEStronglyMeasurable (fun z => ‖(χ z : ℂ) * PQForm.coeff v I J z‖ ^ 2) volume :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hm
  have hi : Integrable (fun z => ‖(χ z : ℂ) * PQForm.coeff v I J z‖ ^ 2) volume := by
    refine hi_dom.mono hm_sq (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hz : z ∈ tsupport χ
    · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(χ z : ℂ) * PQForm.coeff v I J z‖ ≤ M * ‖v z‖ := by
        rw [norm_mul]
        exact mul_le_mul (hM z) (PiLp.norm_apply_le (v z) (I, J)) (norm_nonneg _)
          ((norm_nonneg _).trans (hM z))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h2.trans_eq (by ring)
    · have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [h0, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero,
        Set.indicator_of_notMem hz, norm_zero]
  exact memLp_two_of_integrable_norm_sq hm hi

lemma memLp_cutoff_coeff_product {U : Set (Cn n)} (hU : IsOpen U)
    {v : PQForm n p q} (hv : IsL2LocForm U v) {c : Cn n → ℂ}
    (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) (hcU : tsupport c ⊆ U)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    MemLp (fun z => c z * PQForm.coeff v I J z) 2 volume := by
  have hmU : AEStronglyMeasurable (fun z => c z * PQForm.coeff v I J z) (volume.restrict U) :=
    hc.continuous.aestronglyMeasurable.mul
      ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
        hv.1)
  have hm : AEStronglyMeasurable (fun z => c z * PQForm.coeff v I J z) volume := by
    have hind : Set.indicator U (fun z => c z * PQForm.coeff v I J z) =
        fun z => c z * PQForm.coeff v I J z := by
      funext z
      by_cases hz : z ∈ U
      · simp [hz]
      · have h0 : c z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hcU h)
        simp [hz, h0]
    rw [← hind]
    exact (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr hmU
  obtain ⟨M, hM⟩ := hcc.exists_bound_of_continuous hc.continuous
  have hK : IsCompact (tsupport c) := hcc
  have hi_dom : Integrable ((tsupport c).indicator (fun z => M ^ 2 * ‖v z‖ ^ 2)) volume :=
    IntegrableOn.integrable_indicator ((hv.2 (tsupport c) hK hcU).const_mul (M ^ 2)) hK.measurableSet
  have hm_sq : AEStronglyMeasurable (fun z => ‖c z * PQForm.coeff v I J z‖ ^ 2) volume :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hm
  have hi : Integrable (fun z => ‖c z * PQForm.coeff v I J z‖ ^ 2) volume := by
    refine hi_dom.mono hm_sq (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hz : z ∈ tsupport c
    · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖c z * PQForm.coeff v I J z‖ ≤ M * ‖v z‖ := by
        rw [norm_mul]
        exact mul_le_mul (hM z) (PiLp.norm_apply_le (v z) (I, J)) (norm_nonneg _)
          ((norm_nonneg _).trans (hM z))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
    · have h0 : c z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [h0, zero_mul, norm_zero, zero_pow two_ne_zero, Set.indicator_of_notMem hz, norm_zero]
  exact memLp_two_of_integrable_norm_sq hm hi

private lemma formFiber_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → FormFiber n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber.coeff (∑ i ∈ s, f i) I J = ∑ i ∈ s, FormFiber.coeff (f i) I J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FormFiber.coeff]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    change FormFiber.coeff (f a + ∑ i ∈ s, f i) I J = _
    change (f a + ∑ i ∈ s, f i).ofLp (I, J) = _
    rw [PiLp.add_apply]
    change FormFiber.coeff (f a) I J + FormFiber.coeff (∑ i ∈ s, f i) I J = _
    rw [ih]

lemma isL2LocForm_vtilde {U : Set (Cn n)} (hU : IsOpen U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    (hκ : ContDiffOn ℝ ∞ κ U)
    {v : PQForm n p q} (hv : IsL2LocForm U v) :
    IsL2LocForm U (vtilde G κ v) := by
  classical
  have hm_pi : ∀ ab : FormIdx n p q,
      AEStronglyMeasurable (fun z => PQForm.coeff (vtilde G κ v) ab.1 ab.2 z)
        (volume.restrict U) := by
    intro ⟨I, J⟩
    have heq : (fun z => PQForm.coeff (vtilde G κ v) I J z) =
        fun z => ∑ a : FormIdx n p q, SharpMat G κ z (I, J) a * PQForm.coeff v a.1 a.2 z :=
      funext fun z => coeff_vtilde G κ v z I J
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (FormIdx n p q)) fun a _ => ?_
    exact ((contDiffOn_SharpMat hG hG_pos hκ (I, J) a).continuousOn.aestronglyMeasurable
      hU.measurableSet).mul
      ((EuclideanSpace.proj a : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
        hv.1)
  let E_basis : FormIdx n p q → FormFiber n p q := fun ab =>
    FormFiber.ofCoeff fun I J => if (I, J) = ab then (1 : ℂ) else 0
  have hm : AEStronglyMeasurable (vtilde G κ v) (volume.restrict U) := by
    have hbasis : vtilde G κ v = fun z =>
        ∑ ab : FormIdx n p q, PQForm.coeff (vtilde G κ v) ab.1 ab.2 z • E_basis ab := by
      funext z
      apply FormFiber.ext
      intro I J
      change PQForm.coeff (vtilde G κ v) I J z = FormFiber.coeff (∑ ab : FormIdx n p q,
        PQForm.coeff (vtilde G κ v) ab.1 ab.2 z • E_basis ab) I J
      rw [formFiber_coeff_sum]
      have hterm : ∀ ab : FormIdx n p q,
          FormFiber.coeff (PQForm.coeff (vtilde G κ v) ab.1 ab.2 z • E_basis ab) I J =
            if ab = (I, J) then PQForm.coeff (vtilde G κ v) I J z else 0 := by
        intro ⟨I', J'⟩
        simp only [FormFiber.coeff_smul, E_basis, FormFiber.coeff_ofCoeff]
        by_cases h : (I', J') = (I, J)
        · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
          simp
        · have h' : (I, J) ≠ (I', J') := fun hc => h hc.symm
          simp [h, h']
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hbasis]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun ab _ =>
      (hm_pi ab).smul_const (E_basis ab)
  refine ⟨hm, fun K hKc hKU => ?_⟩
  by_cases hKe : K = ∅
  · subst hKe; simp
  · obtain ⟨C_s, hC_s⟩ : ∃ C_s : ℝ, 0 ≤ C_s ∧ ∀ z ∈ K, ∀ a b : FormIdx n p q,
        ‖SharpMat G κ z a b‖ ≤ C_s := by
      have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
      let fn : FormIdx n p q × FormIdx n p q → Cn n → ℝ := fun ab z => ‖SharpMat G κ z ab.1 ab.2‖
      have hfn : ∀ ab, ContinuousOn (fn ab) K := fun ab =>
        ((contDiffOn_SharpMat hG hG_pos hκ ab.1 ab.2).continuousOn.mono hKU).norm
      let M_fn : FormIdx n p q × FormIdx n p q → ℝ :=
        fun ab => fn ab (hKc.exists_isMaxOn hKne (hfn ab)).choose
      refine ⟨∑ ab, M_fn ab, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z hz a b => ?_⟩
      exact ((hKc.exists_isMaxOn hKne (hfn (a, b))).choose_spec.2 hz).trans
        (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ (a, b)))
    let N : ℕ := Fintype.card (FormIdx n p q)
    have hm_sq : AEStronglyMeasurable (fun z => ‖vtilde G κ v z‖ ^ 2) (volume.restrict U) :=
      (continuous_norm.pow 2).comp_aestronglyMeasurable hm
    refine ((hv.2 K hKc hKU).const_mul ((N : ℝ) ^ 3 * C_s ^ 2)).mono
      (hm_sq.mono_measure (Measure.restrict_mono hKU le_rfl))
      (ae_restrict_of_forall_mem hKc.measurableSet fun z hz => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : FormIdx n p q => ℂ)]
    have hcoeff : ∀ IJ : FormIdx n p q, ‖(vtilde G κ v z).ofLp IJ‖ ^ 2 ≤
        (N : ℝ) ^ 2 * C_s ^ 2 * ‖v z‖ ^ 2 := by
      intro ⟨I, J⟩
      change ‖PQForm.coeff (vtilde G κ v) I J z‖ ^ 2 ≤ _
      rw [coeff_vtilde]
      have htri : ‖∑ a : FormIdx n p q, SharpMat G κ z (I, J) a * PQForm.coeff v a.1 a.2 z‖ ≤
          ∑ _a : FormIdx n p q, C_s * ‖v z‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hC_s.2 z hz (I, J) a) (PiLp.norm_apply_le (v z) a) (norm_nonneg _) hC_s.1
      have htri2 : (∑ _a : FormIdx n p q, C_s * ‖v z‖) = (N : ℝ) * C_s * ‖v z‖ := by
        simp [N, mul_assoc]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (htri.trans_eq htri2) 2
      exact hsq.trans_eq (by ring)
    refine (Finset.sum_le_sum fun IJ _ => hcoeff IJ).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (N : ℝ) * ((N : ℝ) ^ 2 * C_s ^ 2 * ‖v z‖ ^ 2) = (N : ℝ) ^ 3 * C_s ^ 2 * ‖v z‖ ^ 2
    ring

/-! ### 3a. Global weak `∂̄` and `ϑ₀`, mollification compatibility -/

/-- Global weak `∂̄ u = F` on `ℂⁿ` for `L²` forms `u, F`. -/
def HasWeakDbarGlobal (u : PQForm n p q) (F : PQForm n p (q + 1)) : Prop :=
  (∀ I J, MemLp (PQForm.coeff u I J) 2 volume) ∧
  (∀ I J, MemLp (PQForm.coeff F I J) 2 volume) ∧
  ∀ (I : MultiIdx n p) (J : MultiIdx n (q + 1)) (ψ : Cn n → ℂ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ z, PQForm.coeff F I J z * ψ z) =
        -(koszulSign p *
          ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 *
              ∫ z, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z)

/-- Global weak `ϑ₀ u = H` on `ℂⁿ` for `L²` forms `u, H`. -/
def HasWeakVartheta0Global (u : PQForm n p q) (H : PQForm n p (q - 1)) : Prop :=
  (∀ I J, MemLp (PQForm.coeff u I J) 2 volume) ∧
  (∀ I K, MemLp (PQForm.coeff H I K) 2 volume) ∧
  ∀ ϕ : PQForm n p (q - 1),
    ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
      (∫ z, orthoInner (dbarCoordPred ϕ z) (u z)) =
        (∫ z, orthoInner (ϕ z) (H z))

lemma HasWeakDbarGlobal.congr_ae_left {u u' : PQForm n p q} {F : PQForm n p (q + 1)}
    (h : HasWeakDbarGlobal u F) (hae : ∀ I J, PQForm.coeff u I J =ᵐ[volume] PQForm.coeff u' I J) :
    HasWeakDbarGlobal u' F := by
  refine ⟨fun I J => (h.1 I J).ae_eq (hae I J), h.2.1, fun I J ψ hψ hψc => ?_⟩
  rw [h.2.2 I J ψ hψ hψc]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine integral_congr_ae ((hae I (MultiIdx.erase J k.1 k.2)).mono fun z hz => ?_)
  dsimp only
  rw [hz]

lemma HasWeakDbarGlobal.sub {u₁ u₂ : PQForm n p q} {F₁ F₂ : PQForm n p (q + 1)}
    (h₁ : HasWeakDbarGlobal u₁ F₁) (h₂ : HasWeakDbarGlobal u₂ F₂) :
    HasWeakDbarGlobal (fun z => u₁ z - u₂ z) (fun z => F₁ z - F₂ z) := by
  refine ⟨fun I J => (h₁.1 I J).sub (h₂.1 I J), fun I J => (h₁.2.1 I J).sub (h₂.2.1 I J),
    fun I J ψ hψ hψc => ?_⟩
  have hψ2 : MemLp ψ 2 volume :=
    memLp_two_of_continuous_hasCompactSupport hψ.continuous hψc
  have hdz : ∀ k : Fin n, MemLp (dzbar k ψ) 2 volume := fun k =>
    memLp_two_of_continuous_hasCompactSupport
      (continuousOn_univ.mp ((contDiffOn_univ.mpr hψ).dzbar isOpen_univ k).continuousOn)
      (hasCompactSupport_dzbar hψc k)
  have hiL₁ : Integrable (fun z => PQForm.coeff F₁ I J z * ψ z) volume :=
    (h₁.2.1 I J).integrable_mul hψ2
  have hiL₂ : Integrable (fun z => PQForm.coeff F₂ I J z * ψ z) volume :=
    (h₂.2.1 I J).integrable_mul hψ2
  have hiR₁ : ∀ k ∈ J.1.attach, Integrable
      (fun z => PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) volume :=
    fun k _ => (h₁.1 I _).integrable_mul (hdz k.1)
  have hiR₂ : ∀ k ∈ J.1.attach, Integrable
      (fun z => PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) volume :=
    fun k _ => (h₂.1 I _).integrable_mul (hdz k.1)
  have hL : (∫ z, PQForm.coeff (fun w => F₁ w - F₂ w) I J z * ψ z) =
      (∫ z, PQForm.coeff F₁ I J z * ψ z) - ∫ z, PQForm.coeff F₂ I J z * ψ z := by
    rw [← integral_sub hiL₁ hiL₂]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change ((F₁ z - F₂ z).ofLp (I, J)) * ψ z = _
    dsimp only [PQForm.coeff, FormFiber.coeff, PiLp.sub_apply]
    ring
  have hR : ∀ k ∈ J.1.attach,
      (∫ z, PQForm.coeff (fun w => u₁ w - u₂ w) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        (∫ z, PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) -
          ∫ z, PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
    intro k hk
    rw [← integral_sub (hiR₁ k hk) (hiR₂ k hk)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change ((u₁ z - u₂ z).ofLp (I, MultiIdx.erase J k.1 k.2)) * dzbar k.1 ψ z = _
    dsimp only [PQForm.coeff, FormFiber.coeff, PiLp.sub_apply]
    ring
  have hR' : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z, PQForm.coeff (fun w => u₁ w - u₂ w) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
      ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ((∫ z, PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) -
          ∫ z, PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) :=
    Finset.sum_congr rfl fun k hk => by rw [hR k hk]
  rw [hL, h₁.2.2 I J ψ hψ hψc, h₂.2.2 I J ψ hψ hψc, hR']
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma HasWeakDbarGlobal.classical {u : PQForm n p q} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) :
    HasWeakDbarGlobal u (dbarCoord u) := by
  refine ⟨fun I J => memLp_two_of_continuous_hasCompactSupport
      (contDiff_coeff hu I J).continuous (hasCompactSupport_coeff huc I J),
    fun I J => memLp_two_of_continuous_hasCompactSupport
      (contDiff_coeff (contDiff_dbarCoord hu) I J).continuous
      (hasCompactSupport_coeff (hasCompactSupport_dbarCoord huc) I J),
    fun I J ψ hψ hψc => ?_⟩
  have hint : ∀ k ∈ J.1.attach, Integrable
      (fun z => wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z *
        ψ z) volume := by
    intro k _
    have hc1 := (continuousOn_univ.mp
      ((contDiffOn_univ.mpr (contDiff_coeff hu I (MultiIdx.erase J k.1 k.2))).dzbar
        isOpen_univ k.1).continuousOn)
    exact ((continuous_const.mul hc1).mul hψ.continuous).integrable_of_hasCompactSupport
      hψc.mul_left
  have heq : (fun z => PQForm.coeff (dbarCoord u) I J z * ψ z) =
      fun z => koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z * ψ z := by
    funext z
    rw [dbarCoord_coeff]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq, integral_const_mul, integral_finsetSum _ hint]
  have hterm : ∀ k ∈ J.1.attach,
      (∫ z, wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z *
        ψ z) =
        -(wedgeSign J.1 k.1 *
          ∫ z, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) := by
    intro k _
    have hmul : (fun z => wedgeSign J.1 k.1 *
          dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z * ψ z) =
        fun z => wedgeSign J.1 k.1 *
          (dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z * ψ z) := by
      funext z; ring
    rw [hmul, integral_const_mul,
      integral_dzbar_mul_eq_neg ((contDiff_coeff hu I _).of_le (by simp)) hψ hψc k.1]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  ring

lemma HasWeakVartheta0Global.zero_deg {u : PQForm n p 0} {H : PQForm n p (0 - 1)}
    (hw : HasWeakVartheta0Global (q := 0) u H) (I : MultiIdx n p) (K : MultiIdx n (0 - 1)) :
    PQForm.coeff H I K =ᵐ[volume] 0 := by
  have hloc : LocallyIntegrable (PQForm.coeff H I K) volume :=
    (hw.2.1 I K).locallyIntegrable (by norm_num)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc => ?_
  let ϕ : PQForm n p (0 - 1) := fun z => FormFiber.ofCoeff fun I' K' =>
    if I' = I ∧ K' = K then (g z : ℂ) else 0
  have hϕ : ContDiff ℝ ∞ ϕ := by
    have hpi : ContDiff ℝ ∞ (fun z IK => (ϕ z).ofLp IK) := by
      refine contDiff_pi.mpr fun ⟨I', K'⟩ => ?_
      change ContDiff ℝ ∞ fun z => if I' = I ∧ K' = K then (g z : ℂ) else 0
      by_cases h : I' = I ∧ K' = K
      · simp [h]; exact Complex.ofRealCLM.contDiff.comp hg
      · simp [h]; exact contDiff_const
    exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p (0 - 1) => ℂ)).symm.toContinuousLinearMap.restrictScalars
      ℝ).contDiff.comp hpi
  have hϕc : HasCompactSupport ϕ :=
    (hgc.comp_left Complex.ofReal_zero).mono' fun z hz => by
      by_contra hzn
      apply hz
      have hg0 : g z = 0 := by
        by_contra hne
        exact hzn (subset_tsupport (fun y => (g y : ℂ)) (by simp [hne]))
      apply FormFiber.ext
      intro I' K'
      simp [ϕ, hg0]
  have h0 := hw.2.2 ϕ hϕ hϕc
  simp only [dbarCoordPred_zero_deg, Pi.zero_apply, orthoInner, FormFiber.coeff_zero,
    zero_mul, Finset.sum_const_zero, integral_zero] at h0
  have heq : (fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (0 - 1),
      (ϕ z).coeff I' J' * conj ((H z).coeff I' J')) =
      fun z => (g z : ℂ) * conj (PQForm.coeff H I K z) := by
    funext z
    have hK : K = default := Subsingleton.elim _ _
    change ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (0 - 1),
      (if I' = I ∧ K' = K then (g z : ℂ) else 0) * conj (PQForm.coeff H I' K' z) = _
    simp [PQForm.coeff, hK]
  rw [heq] at h0
  have hconj := congrArg (starRingEnd ℂ) h0
  rw [map_zero, ← integral_conj] at hconj
  have heq2 : (fun z => starRingEnd ℂ ((g z : ℂ) * conj (PQForm.coeff H I K z))) =
      fun z => g z • PQForm.coeff H I K z := by
    funext z
    simp [Complex.real_smul]
  rw [heq2] at hconj
  exact hconj.symm

/-- Coefficientwise mollification of a `(p,q)`-form. -/
noncomputable def mollifyForm (φb : ContDiffBump (0 : Cn n)) (u : PQForm n p q) : PQForm n p q :=
  fun z => FormFiber.ofCoeff fun I J => mollify φb (PQForm.coeff u I J) z

private lemma contDiff_mollifyForm (φb : ContDiffBump (0 : Cn n)) {u : PQForm n p q}
    (hu : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume) :
    ContDiff ℝ ∞ (mollifyForm φb u) := by
  have hpi : ContDiff ℝ ∞ (fun z IJ => (mollifyForm φb u z).ofLp IJ) := by
    refine contDiff_pi.mpr fun ⟨I, J⟩ => ?_
    exact ((CConvexGromov.Paper.lem_18_23_8 (PQForm.coeff u I J) (hu I J)).1 φb).1
  exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p q => ℂ)).symm.toContinuousLinearMap.restrictScalars
    ℝ).contDiff.comp hpi

private lemma dzbar_mollify (φb : ContDiffBump (0 : Cn n)) {h : Cn n → ℂ}
    (hh : MemLp h 2 volume) (k : Fin n) (x : Cn n) :
    dzbar k (mollify φb h) x = -∫ y, h y * dzbar k (bumpAt φb x) y := by
  have hloc : LocallyIntegrable h volume := hh.locallyIntegrable (by norm_num)
  have hb_cd : ContDiff ℝ ∞ (bumpAt φb x) := contDiff_bumpAt φb x
  have hb_cs : HasCompactSupport (bumpAt φb x) := hasCompactSupport_bumpAt φb x
  have hi : ∀ w : Cn n, Integrable (fun y => h y * fderiv ℝ (bumpAt φb x) y w) volume := fun w =>
    hh.integrable_mul (memLp_fderiv_apply (hb_cd.of_le (by simp)) hb_cs w)
  have he : (∫ y, h y * dzbar k (bumpAt φb x) y) =
      (1 / 2 : ℂ) * ((∫ y, h y * fderiv ℝ (bumpAt φb x) y (Cn.e k)) +
        Complex.I * ∫ y, h y * fderiv ℝ (bumpAt φb x) y (Complex.I • Cn.e k)) := by
    calc (∫ y, h y * dzbar k (bumpAt φb x) y)
        = ∫ y, (1 / 2 : ℂ) * (h y * fderiv ℝ (bumpAt φb x) y (Cn.e k) +
            Complex.I * (h y * fderiv ℝ (bumpAt φb x) y (Complex.I • Cn.e k))) :=
          integral_congr_ae (Eventually.of_forall fun y => by
            show h y * dzbar k (bumpAt φb x) y = _
            rw [dzbar, dzbarDir]
            ring)
      _ = (1 / 2 : ℂ) * ∫ y, (h y * fderiv ℝ (bumpAt φb x) y (Cn.e k) +
            Complex.I * (h y * fderiv ℝ (bumpAt φb x) y (Complex.I • Cn.e k))) :=
          integral_const_mul _ _
      _ = _ := by rw [integral_add (hi _) ((hi _).const_mul _), integral_const_mul]
  rw [he]
  show (1 / 2 : ℂ) * (fderiv ℝ (mollify φb h) x (Cn.e k) +
    Complex.I * fderiv ℝ (mollify φb h) x (Complex.I • Cn.e k)) = _
  rw [fderiv_mollify_eq φb hloc, fderiv_mollify_eq φb hloc]
  ring

private lemma dz_mollify (φb : ContDiffBump (0 : Cn n)) {h : Cn n → ℂ}
    (hh : MemLp h 2 volume) (k : Fin n) (x : Cn n) :
    dz k (mollify φb h) x = -∫ y, h y * dz k (bumpAt φb x) y := by
  have hloc : LocallyIntegrable h volume := hh.locallyIntegrable (by norm_num)
  have hb_cd : ContDiff ℝ ∞ (bumpAt φb x) := contDiff_bumpAt φb x
  have hb_cs : HasCompactSupport (bumpAt φb x) := hasCompactSupport_bumpAt φb x
  have hi : ∀ w : Cn n, Integrable (fun y => h y * fderiv ℝ (bumpAt φb x) y w) volume := fun w =>
    hh.integrable_mul (memLp_fderiv_apply (hb_cd.of_le (by simp)) hb_cs w)
  have he : (∫ y, h y * dz k (bumpAt φb x) y) =
      (1 / 2 : ℂ) * ((∫ y, h y * fderiv ℝ (bumpAt φb x) y (Cn.e k)) -
        Complex.I * ∫ y, h y * fderiv ℝ (bumpAt φb x) y (Complex.I • Cn.e k)) := by
    calc (∫ y, h y * dz k (bumpAt φb x) y)
        = ∫ y, (1 / 2 : ℂ) * (h y * fderiv ℝ (bumpAt φb x) y (Cn.e k) -
            Complex.I * (h y * fderiv ℝ (bumpAt φb x) y (Complex.I • Cn.e k))) :=
          integral_congr_ae (Eventually.of_forall fun y => by
            show h y * dz k (bumpAt φb x) y = _
            rw [dz, dzDir]
            ring)
      _ = (1 / 2 : ℂ) * ∫ y, (h y * fderiv ℝ (bumpAt φb x) y (Cn.e k) -
            Complex.I * (h y * fderiv ℝ (bumpAt φb x) y (Complex.I • Cn.e k))) :=
          integral_const_mul _ _
      _ = _ := by rw [integral_sub (hi _) ((hi _).const_mul _), integral_const_mul]
  rw [he]
  show (1 / 2 : ℂ) * (fderiv ℝ (mollify φb h) x (Cn.e k) -
    Complex.I * fderiv ℝ (mollify φb h) x (Complex.I • Cn.e k)) = _
  rw [fderiv_mollify_eq φb hloc, fderiv_mollify_eq φb hloc]
  ring

/-- `∂̄(u * η) = (∂̄u) * η` pointwise when `∂̄u = F` weakly on `ℂⁿ`. -/
lemma dbarCoord_mollifyForm (φb : ContDiffBump (0 : Cn n)) {u : PQForm n p q}
    {F : PQForm n p (q + 1)} (hw : HasWeakDbarGlobal u F) :
    dbarCoord (mollifyForm φb u) = mollifyForm φb F := by
  apply PQForm.ext
  intro I J
  funext x
  change PQForm.coeff (dbarCoord (mollifyForm φb u)) I J x =
    mollify φb (PQForm.coeff F I J) x
  rw [dbarCoord_coeff]
  have hdz : ∀ k ∈ J.1.attach,
      dzbar k.1 (PQForm.coeff (mollifyForm φb u) I (MultiIdx.erase J k.1 k.2)) x =
        -∫ y, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) y * dzbar k.1 (bumpAt φb x) y :=
    fun k _ => dzbar_mollify φb (hw.1 I (MultiIdx.erase J k.1 k.2)) k.1 x
  have hsum_neg : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff (mollifyForm φb u) I (MultiIdx.erase J k.1 k.2)) x) =
      -∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ y, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) y * dzbar k.1 (bumpAt φb x) y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hdz k hk, mul_neg]
  rw [hsum_neg, mul_neg,
    ← hw.2.2 I J (bumpAt φb x) (contDiff_bumpAt φb x) (hasCompactSupport_bumpAt φb x),
    mollify_eq_integral]

/-- `ϑ₀(u * η) = (ϑ₀ u) * η` pointwise when `ϑ₀ u = H` weakly on `ℂⁿ`. -/
lemma vartheta0_mollifyForm (φb : ContDiffBump (0 : Cn n)) {u : PQForm n p q}
    {H : PQForm n p (q - 1)} (hw : HasWeakVartheta0Global u H) :
    vartheta0 (mollifyForm φb u) = mollifyForm φb H := by
  cases q with
  | zero =>
    rw [vartheta0_zero_deg]
    apply PQForm.ext
    intro I K
    funext x
    change (0 : ℂ) = mollify φb (PQForm.coeff H I K) x
    rw [mollify_eq_integral]
    have hae := hw.zero_deg I K
    symm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with y hy
    rw [hy, Pi.zero_apply, zero_mul]
  | succ r =>
    apply PQForm.ext
    intro I K
    funext x
    change PQForm.coeff (vartheta0 (mollifyForm φb u)) I K x =
      mollify φb (PQForm.coeff H I K) x
    have hc : PQForm.coeff (vartheta0 (mollifyForm φb u)) I K x =
        -koszulSign p * ∑ k : Fin n,
          dz k (PQForm.prependBar (q := r + 1) (mollifyForm φb u) I k K) x := rfl
    rw [hc]
    have hpre : ∀ k : Fin n,
        PQForm.prependBar (q := r + 1) (mollifyForm φb u) I k K =
          mollify φb (PQForm.prependBar (q := r + 1) u I k K) := by
      intro k
      funext y
      by_cases hk : k ∈ K.1
      · have hL : PQForm.prependBar (q := r + 1) (mollifyForm φb u) I k K y = 0 := by
          simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        have hR0 : PQForm.prependBar (q := r + 1) u I k K = 0 := by
          funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        rw [hL, hR0, mollify_eq_integral]
        simp
      · have hL : PQForm.prependBar (q := r + 1) (mollifyForm φb u) I k K y =
            wedgeSign K.1 k * mollify φb (PQForm.coeff u I (MultiIdx.insert k K hk)) y := by
          simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
          rw [formCoeffExt_of_notMem _ hk]
          rfl
        have hR : PQForm.prependBar (q := r + 1) u I k K =
            fun w => wedgeSign K.1 k * PQForm.coeff u I (MultiIdx.insert k K hk) w := by
          funext w
          simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
          rw [formCoeffExt_of_notMem _ hk]
          rfl
        rw [hL, hR, mollify_eq_integral, mollify_eq_integral, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => by ring)
    have hmem_pre : ∀ k : Fin n, MemLp (PQForm.prependBar (q := r + 1) u I k K) 2 volume := by
      intro k
      by_cases hk : k ∈ K.1
      · have heq : PQForm.prependBar (q := r + 1) u I k K = 0 := by
          funext y; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        rw [heq]; exact MemLp.zero
      · have heq : PQForm.prependBar (q := r + 1) u I k K =
            fun y => wedgeSign K.1 k * PQForm.coeff u I (MultiIdx.insert k K hk) y := by
          funext y
          simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
          rw [formCoeffExt_of_notMem _ hk]
          rfl
        rw [heq]; exact (hw.1 I (MultiIdx.insert k K hk)).const_mul _
    have hdz_pre : ∀ k : Fin n,
        dz k (PQForm.prependBar (q := r + 1) (mollifyForm φb u) I k K) x =
          -∫ y, PQForm.prependBar (q := r + 1) u I k K y * dz k (bumpAt φb x) y := by
      intro k
      rw [hpre k]
      exact dz_mollify φb (hmem_pre k) k x
    simp only [hdz_pre, Finset.sum_neg_distrib, neg_mul_neg]
    let η : Cn n → ℝ := fun y => φb.normed volume (x - y)
    have hηc : ContDiff ℝ ∞ η :=
      (φb.contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id)
    have hb_eq : bumpAt φb x = fun y => (η y : ℂ) := rfl
    let ϕ : PQForm n p (r + 1 - 1) := fun y => FormFiber.ofCoeff fun I' K' =>
      if I' = I ∧ K' = K then bumpAt φb x y else 0
    have hϕ : ContDiff ℝ ∞ ϕ := by
      have hpi : ContDiff ℝ ∞ (fun y IK => (ϕ y).ofLp IK) := by
        refine contDiff_pi.mpr fun ⟨I', K'⟩ => ?_
        change ContDiff ℝ ∞ fun y => if I' = I ∧ K' = K then bumpAt φb x y else 0
        by_cases h : I' = I ∧ K' = K
        · simp [h]; exact contDiff_bumpAt φb x
        · simp [h]; exact contDiff_const
      exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p (r + 1 - 1) => ℂ)).symm.toContinuousLinearMap.restrictScalars
        ℝ).contDiff.comp hpi
    have hϕc : HasCompactSupport ϕ :=
      (hasCompactSupport_bumpAt φb x).mono' fun y hy => by
        by_contra hzn
        have hb0 : bumpAt φb x y = 0 := image_eq_zero_of_notMem_tsupport hzn
        apply hy
        apply FormFiber.ext
        intro I' K'
        simp [ϕ, hb0]
    have hwϕ := hw.2.2 ϕ hϕ hϕc
    have hRHS_eq : (∫ y, orthoInner (ϕ y) (H y)) = conj (mollify φb (PQForm.coeff H I K) x) := by
      rw [mollify_eq_integral, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      unfold orthoInner
      change (∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (r + 1 - 1),
        (if I' = I ∧ K' = K then bumpAt φb x y else 0) * conj (PQForm.coeff H I' K' y)) = _
      have heq0 : (∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (r + 1 - 1),
          (if I' = I ∧ K' = K then bumpAt φb x y else 0) * conj (PQForm.coeff H I' K' y)) =
          bumpAt φb x y * conj (PQForm.coeff H I K y) := by
        rw [Finset.sum_eq_single I
          (fun I' _ hI' => Finset.sum_eq_zero fun K' _ => by simp [hI'])
          (fun h => absurd (Finset.mem_univ I) h)]
        rw [Finset.sum_eq_single K
          (fun K' _ hK' => by simp [hK'])
          (fun h => absurd (Finset.mem_univ K) h)]
        simp
      rw [heq0]
      dsimp only
      have hconj_b : conj (bumpAt φb x y) = bumpAt φb x y := Complex.conj_ofReal _
      rw [map_mul, hconj_b]
      ring
    have hLHS_int : ∀ (J : MultiIdx n (r + 1)), Integrable
        (fun y => PQForm.coeff (dbarCoordPred (q := r + 1) ϕ) I J y *
          conj (PQForm.coeff u I J y)) volume := by
      intro J
      have hc1 := (contDiff_coeff (contDiff_dbarCoord hϕ) I J).continuous
      have hcs1 := hasCompactSupport_coeff (hasCompactSupport_dbarCoord hϕc) I J
      exact (memLp_two_of_continuous_hasCompactSupport hc1 hcs1).integrable_mul
        ((hw.1 I J).star)
    have hLHS_eq : conj (∫ y, orthoInner (dbarCoordPred (q := r + 1) ϕ y) (u y)) =
        koszulSign p * ∑ k : Fin n,
          ∫ y, PQForm.prependBar (q := r + 1) u I k K y * dz k (bumpAt φb x) y := by
      have hconj_int : conj (∫ y, orthoInner (dbarCoordPred (q := r + 1) ϕ y) (u y)) =
          ∫ y, conj (orthoInner (dbarCoordPred (q := r + 1) ϕ y) (u y)) :=
        integral_conj.symm
      rw [hconj_int]
      have hint_term : ∀ (J : MultiIdx n (r + 1)) (k : {x : Fin n // x ∈ J.1}),
          k ∈ J.1.attach → Integrable
          (fun y => wedgeSign J.1 k.1 *
            (if MultiIdx.erase J k.1 k.2 = K then dz k.1 (bumpAt φb x) y else 0) *
            PQForm.coeff u I J y) volume := by
        intro J k _
        by_cases hk : MultiIdx.erase J k.1 k.2 = K
        · simp only [hk, ↓reduceIte]
          have hc_dz := (continuousOn_univ.mp
            ((contDiffOn_univ.mpr (contDiff_bumpAt φb x)).dz isOpen_univ k.1).continuousOn)
          have hcs_dz := hasCompactSupport_dz (hasCompactSupport_bumpAt φb x) k.1
          exact (memLp_two_of_continuous_hasCompactSupport
            (continuous_const.mul hc_dz) hcs_dz.mul_left).integrable_mul (hw.1 I J)
        · simp [hk]
      have hpt : (fun y => conj (orthoInner (dbarCoordPred (q := r + 1) ϕ y) (u y))) =
          fun y => koszulSign p * ∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 *
              (if MultiIdx.erase J k.1 k.2 = K then dz k.1 (bumpAt φb x) y else 0) *
              PQForm.coeff u I J y := by
        funext y
        unfold orthoInner
        rw [map_sum]
        simp_rw [map_sum]
        have hI0 : ∀ I' : MultiIdx n p, I' ≠ I →
            (∑ J : MultiIdx n (r + 1),
              conj (FormFiber.coeff (dbarCoordPred (q := r + 1) ϕ y) I' J *
                conj (FormFiber.coeff (u y) I' J))) = 0 := by
          intro I' hI'
          refine Finset.sum_eq_zero fun J _ => ?_
          have hc0 : FormFiber.coeff (dbarCoordPred (q := r + 1) ϕ y) I' J = 0 := by
            change PQForm.coeff (dbarCoord ϕ) I' J y = 0
            rw [dbarCoord_coeff]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
            have hz0 : PQForm.coeff ϕ I' (MultiIdx.erase J k.1 k.2) = 0 := by
              funext w; simp [ϕ, hI']
            simp [hz0, dzbar, dzbarDir]
          rw [hc0, zero_mul, map_zero]
        rw [Finset.sum_eq_single I (fun I' _ hI' => hI0 I' hI') (fun h => False.elim (h (Finset.mem_univ I)))]
        simp_rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        change (∑ J : MultiIdx n (r + 1),
            conj (PQForm.coeff (dbarCoordPred (q := r + 1) ϕ) I J y) *
              PQForm.coeff u I J y) = _
        have htermJ : ∀ J : MultiIdx n (r + 1),
            conj (PQForm.coeff (dbarCoordPred (q := r + 1) ϕ) I J y) =
              koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
                (if MultiIdx.erase J k.1 k.2 = K then dz k.1 (bumpAt φb x) y else 0) := by
          intro J
          change conj (PQForm.coeff (dbarCoord ϕ) I J y) = _
          rw [dbarCoord_coeff, map_mul, conj_koszulSign, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, conj_wedgeSign]
          by_cases hk : MultiIdx.erase J k.1 k.2 = K
          · have heq_K : PQForm.coeff ϕ I K = bumpAt φb x := by
              funext w; simp [ϕ]
            simp only [hk, ↓reduceIte]
            rw [heq_K, hb_eq, dzbar_ofReal_eq_conj_dz (hηc.differentiable (by simp) y) k.1]
            simp
          · have heq_k : PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) = 0 := by
              funext w; simp [ϕ, hk]
            simp only [hk, ↓reduceIte]
            rw [heq_k, show (0 : Cn n → ℂ) = fun _ => 0 from rfl]
            simp [dzbar, dzbarDir]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [htermJ J, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [hpt, integral_const_mul, integral_finsetSum _ fun J _ =>
        integrable_finsetSum _ fun k hk => by
          have := hint_term J k hk
          simpa [mul_assoc] using this]
      congr 1
      have hsw : (∑ J : MultiIdx n (r + 1),
          ∫ y, ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            (if MultiIdx.erase J k.1 k.2 = K then dz k.1 (bumpAt φb x) y else 0) *
            PQForm.coeff u I J y) =
          ∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach,
            ∫ y, wedgeSign J.1 k.1 *
              (if MultiIdx.erase J k.1 k.2 = K then dz k.1 (bumpAt φb x) y else 0) *
              PQForm.coeff u I J y :=
        Finset.sum_congr rfl fun J _ => integral_finsetSum _ fun k hk => by
          have := hint_term J k hk
          simpa [mul_assoc] using this
      rw [hsw, MultiIdx.sum_attach_eq_sum_insert (n := n) (q := r)
        (fun k J hk => ∫ y, wedgeSign J.1 k *
          (if MultiIdx.erase J k hk = K then dz k (bumpAt φb x) y else 0) *
          PQForm.coeff u I J y)]
      let Kr : MultiIdx n r := K
      rw [Finset.sum_eq_single Kr]
      · refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ Kr.1
        · have hk' : k ∈ K.1 := hk
          have hpre0 : PQForm.prependBar (q := r + 1) u I k K = 0 := by
            funext y; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk']
          simp only [hk, not_true_eq_false, ↓reduceDIte, hpre0, Pi.zero_apply, zero_mul,
            integral_zero]
        · have hk' : k ∉ K.1 := hk
          have hpre_k : PQForm.prependBar (q := r + 1) u I k K =
              fun y => wedgeSign K.1 k * PQForm.coeff u I (MultiIdx.insert k K hk') y := by
            funext y
            simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
            rw [formCoeffExt_of_notMem _ hk']
            rfl
          have hws : wedgeSign (MultiIdx.insert k K hk').1 k = wedgeSign K.1 k := by
            change wedgeSign (Insert.insert k K.1) k = wedgeSign K.1 k
            exact wedgeSign_insert_self K.1 k
          simp only [hk, not_false_eq_true, ↓reduceDIte, MultiIdx.erase_insert]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only [Kr]
          simp only [↓reduceIte]
          rw [hpre_k, hws]
          ring
      · intro K' _ hK'
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k ∈ K'.1
        · simp only [hk, not_true_eq_false, ↓reduceDIte]
        · have hK'' : (K' : MultiIdx n (r + 1 - 1)) ≠ K := hK'
          simp only [hk, not_false_eq_true, ↓reduceDIte, MultiIdx.erase_insert, hK'', ↓reduceIte,
            mul_zero, zero_mul, integral_zero]
      · intro h; exact False.elim (h (Finset.mem_univ Kr))
    have hconj_w := congrArg (starRingEnd ℂ) hwϕ
    rw [hLHS_eq, hRHS_eq, starRingEnd_self_apply] at hconj_w
    exact hconj_w

/-! ### 3b. Cutoff Weak Leibniz from `IsWeakDbarOn` and `IsWeakVarthetaOn` -/

private lemma memLp_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → Cn n → ℂ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    MemLp (fun z => ∑ i ∈ s, f i z) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Cutoff RHS for `∂̄(χ v) = χ f + (∂̄χ) ∧ v`. -/
noncomputable def cutDbarRHS (χ : Cn n → ℝ) (v : PQForm n p q)
    (f : PQForm n p (q + 1)) : PQForm n p (q + 1) :=
  PQForm.ofCoeff fun I J z =>
    (χ z : ℂ) * PQForm.coeff f I J z +
      koszulSign p *
        ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
            PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z

/-- Cutoff RHS for `ϑ₀(χ u) = χ g - (∂χ) ⌟ u`. -/
noncomputable def cutVartheta0RHS (χ : Cn n → ℝ) (u : PQForm n p q)
    (g : PQForm n p (q - 1)) : PQForm n p (q - 1) :=
  PQForm.ofCoeff fun I K z =>
    (χ z : ℂ) * PQForm.coeff g I K z -
      koszulSign p *
        ∑ k : Fin n,
          dz k (fun y => (χ y : ℂ)) z * PQForm.prependBar u I k K z

lemma hasWeakDbarGlobal_cut {U : Set (Cn n)} (hU : IsOpen U)
    {v : PQForm n p q} {f : PQForm n p (q + 1)}
    (hv : IsL2LocForm U v) (hf : IsL2LocForm U f) (hw : IsWeakDbarOn U v f)
    {χ : Cn n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    HasWeakDbarGlobal (fun z => (χ z : ℂ) • v z) (cutDbarRHS χ v f) := by
  have hχℂ : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hχℂc : HasCompactSupport (fun z => (χ z : ℂ)) := hχc.comp_left Complex.ofReal_zero
  have hχℂU : tsupport (fun z => (χ z : ℂ)) ⊆ U :=
    (closure_mono fun z hz => by simpa using hz).trans hχU
  refine ⟨fun I J => memLp_smul_cutoff_of_isL2LocForm hU hv hχ hχc hχU I J,
    fun I J => ?_, fun I J ψ hψ hψc => ?_⟩
  · have h1 := memLp_smul_cutoff_of_isL2LocForm hU hf hχ hχc hχU I J
    have h2 : MemLp (fun z => koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
          PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z) 2 volume := by
      refine (memLp_finset_sum_fun J.1.attach
        (fun k z => wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
          PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z)
        fun k _ => ?_).const_mul (koszulSign p)
      have hdc : ContDiff ℝ ∞ (fun z => wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z) :=
        contDiff_const.mul (contDiffOn_univ.mp ((contDiffOn_univ.mpr hχℂ).dzbar isOpen_univ k.1))
      have hdcs : HasCompactSupport (fun z => wedgeSign J.1 k.1 *
          dzbar k.1 (fun y => (χ y : ℂ)) z) :=
        (hasCompactSupport_dzbar hχℂc k.1).mul_left
      have hdt : tsupport (fun z => wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z) ⊆ U := by
        refine Set.Subset.trans tsupport_mul_subset_right ?_
        refine Set.Subset.trans (closure_minimal (fun z hz => ?_) (isClosed_tsupport _)) hχℂU
        by_contra hzn
        apply hz
        have hf0 : fderiv ℝ (fun y => (χ y : ℂ)) z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hzn (tsupport_fderiv_subset ℝ hm))
        simp [dzbar, dzbarDir, hf0]
      exact memLp_cutoff_coeff_product hU hv hdc hdcs hdt I (MultiIdx.erase J k.1 k.2)
    change MemLp (fun z => (χ z : ℂ) * PQForm.coeff f I J z + koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
          PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z) 2 volume
    exact h1.add h2
  · have hχψ : IsTestFnOn U (fun z => (χ z : ℂ) * ψ z) :=
      ⟨hχℂ.mul hψ, hψc.mul_left, Set.Subset.trans tsupport_mul_subset_left hχℂU⟩
    have key := hw I J (fun z => (χ z : ℂ) * ψ z) hχψ
    have hint_χf : Integrable (fun z => (χ z : ℂ) * PQForm.coeff f I J z * ψ z) volume := by
      have hm := memLp_smul_cutoff_of_isL2LocForm hU hf hχ hχc hχU I J
      exact hm.integrable_mul (memLp_two_of_continuous_hasCompactSupport hψ.continuous hψc)
    have hint_dχv : ∀ k ∈ J.1.attach, Integrable (fun z => wedgeSign J.1 k.1 *
        dzbar k.1 (fun y => (χ y : ℂ)) z *
          PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z) volume := by
      intro k _
      have hdc : ContDiff ℝ ∞ (fun z => wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z) :=
        contDiff_const.mul (contDiffOn_univ.mp ((contDiffOn_univ.mpr hχℂ).dzbar isOpen_univ k.1))
      have hds : HasCompactSupport (fun z => wedgeSign J.1 k.1 *
          dzbar k.1 (fun y => (χ y : ℂ)) z) :=
        (hasCompactSupport_dzbar hχℂc k.1).mul_left
      have hdt : tsupport (fun z => wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z) ⊆ U := by
        refine Set.Subset.trans tsupport_mul_subset_right ?_
        refine Set.Subset.trans (closure_minimal (fun z hz => ?_) (isClosed_tsupport _)) hχℂU
        by_contra hzn
        apply hz
        have hf0 : fderiv ℝ (fun y => (χ y : ℂ)) z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hzn (tsupport_fderiv_subset ℝ hm))
        simp [dzbar, dzbarDir, hf0]
      have hm' : MemLp (fun z => wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
          PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z) 2 volume :=
        memLp_cutoff_coeff_product hU hv hdc hds hdt I (MultiIdx.erase J k.1 k.2)
      exact hm'.integrable_mul (memLp_two_of_continuous_hasCompactSupport hψ.continuous hψc)
    have hint_χv_dψ : ∀ k ∈ J.1.attach, Integrable
        (fun z => (χ z : ℂ) * PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z)
        volume := by
      intro k _
      have hm := memLp_smul_cutoff_of_isL2LocForm hU hv hχ hχc hχU I (MultiIdx.erase J k.1 k.2)
      have hd := memLp_two_of_continuous_hasCompactSupport
        (continuousOn_univ.mp ((contDiffOn_univ.mpr hψ).dzbar isOpen_univ k.1).continuousOn)
        (hasCompactSupport_dzbar hψc k.1)
      exact hm.integrable_mul hd
    have hset_L : (∫ z in U, PQForm.coeff f I J z * ((χ z : ℂ) * ψ z)) =
        ∫ z, (χ z : ℂ) * PQForm.coeff f I J z * ψ z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U)]
      · refine setIntegral_congr_fun hU.measurableSet fun z _ => ?_
        dsimp only [PQForm.coeff, FormFiber.coeff]
        ring
      · intro z hz
        have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hχU h)
        simp [h0]
    have hset_R : ∀ k ∈ J.1.attach,
        (∫ z in U, PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z *
            dzbar k.1 (fun y => (χ y : ℂ) * ψ y) z) =
          (∫ z, dzbar k.1 (fun y => (χ y : ℂ)) z *
              PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z) +
            ∫ z, (χ z : ℂ) * PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z *
              dzbar k.1 ψ z := by
      intro k hk
      have heq_f : ∀ z, dzbar k.1 (fun y => (χ y : ℂ) * ψ y) z =
          dzbar k.1 (fun y => (χ y : ℂ)) z * ψ z + (χ z : ℂ) * dzbar k.1 ψ z := fun z =>
        dzbar_mul (hχℂ.differentiable (by simp) z) (hψ.differentiable (by simp) z) k.1
      have hcompl : ∀ z ∉ U, PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z *
          dzbar k.1 (fun y => (χ y : ℂ) * ψ y) z = 0 := by
        intro z hz
        have hz' : z ∉ tsupport (fun y => (χ y : ℂ) * ψ y) := fun hm => hz (hχψ.2.2 hm)
        have hf0 : fderiv ℝ (fun y => (χ y : ℂ) * ψ y) z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hz' (tsupport_fderiv_subset ℝ hm))
        simp [dzbar, dzbarDir, hf0]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
      have h1 : Integrable (fun z => dzbar k.1 (fun y => (χ y : ℂ)) z *
          PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z) volume := by
        have h' := (hint_dχv k hk).const_mul (wedgeSign J.1 k.1)
        refine h'.congr (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [show wedgeSign J.1 k.1 * (wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
            PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z) =
            (wedgeSign J.1 k.1 * wedgeSign J.1 k.1) * (dzbar k.1 (fun y => (χ y : ℂ)) z *
              PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z) from by ring,
          wedgeSign_mul_self, one_mul]
      rw [← integral_add h1 (hint_χv_dψ k hk)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [heq_f z]
      ring
    have hL_split : (∫ z, PQForm.coeff (cutDbarRHS χ v f) I J z * ψ z) =
        (∫ z, (χ z : ℂ) * PQForm.coeff f I J z * ψ z) +
          koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            ∫ z, dzbar k.1 (fun y => (χ y : ℂ)) z *
              PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z := by
      have hi1 : Integrable (fun z => koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
            PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z) volume :=
        ((integrable_finsetSum _ fun k hk => hint_dχv k hk).const_mul (koszulSign p)).congr
          (Eventually.of_forall fun _ => rfl)
      have heq_int : (fun z => PQForm.coeff (cutDbarRHS χ v f) I J z * ψ z) =
          fun z => ((χ z : ℂ) * PQForm.coeff f I J z * ψ z) +
            koszulSign p * ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
                PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z := by
        funext z
        change ((χ z : ℂ) * PQForm.coeff f I J z + koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
            PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z) * ψ z = _
        rw [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        congr 2
        funext k
        ring
      rw [heq_int, integral_add hint_χf hi1, integral_const_mul]
      congr 2
      have hpull : (fun z => ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
            PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z) =
          fun z => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            (dzbar k.1 (fun y => (χ y : ℂ)) z *
              PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z) := by
        funext z
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpull, integral_finsetSum _ fun k hk => by
        simpa [mul_assoc] using hint_dχv k hk]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
    have hcoeff_v : ∀ (k : {x : Fin n // x ∈ J.1}) (z : Cn n),
        PQForm.coeff (fun w => (χ w : ℂ) • v w) I (MultiIdx.erase J k.1 k.2) z =
          (χ z : ℂ) * PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z := fun _ _ => rfl
    have hsum_R : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z in U, PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z *
          dzbar k.1 (fun y => (χ y : ℂ) * ψ y) z) =
        ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ((∫ z, dzbar k.1 (fun y => (χ y : ℂ)) z *
              PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * ψ z) +
            ∫ z, (χ z : ℂ) * PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z *
              dzbar k.1 ψ z) :=
      Finset.sum_congr rfl fun k hk => congrArg _ (hset_R k hk)
    rw [hL_split, ← hset_L, key, hsum_R]
    simp only [hcoeff_v, mul_add, Finset.sum_add_distrib]
    ring

private lemma integrable_mul_conj_of_isL2LocForm {U : Set (Cn n)} (hU : IsOpen U)
    {v : PQForm n p q} (hv : IsL2LocForm U v) {c : Cn n → ℂ}
    (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) (hcU : tsupport c ⊆ U)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    Integrable (fun z => c z * conj (PQForm.coeff v I J z)) volume := by
  obtain ⟨χ, hχ, hχc, hχU, _, V, _, hKV, hχ1⟩ :=
    CConvexGromov.Paper.k35_urysohn hcc.isCompact hU hcU
  have hvχ := (memLp_smul_cutoff_of_isL2LocForm hU hv hχ hχc hχU I J).star
  have hc2 := memLp_two_of_continuous_hasCompactSupport hc.continuous hcc
  have heq : (fun z => c z * conj (PQForm.coeff v I J z)) =
      fun z => c z * star ((χ z : ℂ) * PQForm.coeff v I J z) := by
    funext z
    by_cases hz : z ∈ tsupport c
    · rw [hχ1 z (hKV hz), Complex.ofReal_one, one_mul]; rfl
    · have h0 : c z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [h0]
  rw [heq]
  exact hc2.integrable_mul hvχ

private lemma tsupport_dbarCoord_subset {ϕ : PQForm n p q} :
    tsupport (dbarCoord ϕ) ⊆ tsupport ϕ := by
  refine closure_minimal ?_ (isClosed_tsupport ϕ)
  intro z hz
  by_contra hzn
  apply hz
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (dbarCoord ϕ) I J z = 0
  rw [dbarCoord_coeff]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
  have hk : z ∉ tsupport (PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2)) :=
    fun hm => hzn (tsupport_coeff_subset _ _ hm)
  have hf0 : fderiv ℝ (PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2)) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hk (tsupport_fderiv_subset ℝ hm))
  simp [dzbar, dzbarDir, hf0]

lemma hasWeakVartheta0Global_cut {U : Set (Cn n)} (hU : IsOpen U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef) (hκ : ContDiffOn ℝ ∞ κ U)
    {v : PQForm n p q} {h : PQForm n p (q - 1)}
    (hv : IsL2LocForm U v) (hh : IsL2LocForm U h) (hw : IsWeakVarthetaOn U G κ v h)
    {χ : Cn n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    HasWeakVartheta0Global (fun z => (χ z : ℂ) • vtilde G κ v z)
      (cutVartheta0RHS χ (vtilde G κ v) (vtilde G κ h)) := by
  have hvt := isL2LocForm_vtilde hU hG hG_pos hκ hv
  have hht := isL2LocForm_vtilde hU hG hG_pos hκ hh
  have hχℂ : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hχℂc : HasCompactSupport (fun z => (χ z : ℂ)) := hχc.comp_left Complex.ofReal_zero
  have hχℂU : tsupport (fun z => (χ z : ℂ)) ⊆ U :=
    (closure_mono fun z hz => by simpa using hz).trans hχU
  refine ⟨fun I J => memLp_smul_cutoff_of_isL2LocForm hU hvt hχ hχc hχU I J,
    fun I K => ?_, fun ϕ hϕ hϕc => ?_⟩
  · have h1 := memLp_smul_cutoff_of_isL2LocForm hU hht hχ hχc hχU I K
    have h2 : MemLp (fun z => koszulSign p * ∑ k : Fin n,
        dz k (fun y => (χ y : ℂ)) z * PQForm.prependBar (vtilde G κ v) I k K z) 2 volume := by
      refine (memLp_finset_sum_fun Finset.univ
        (fun k z => dz k (fun y => (χ y : ℂ)) z * PQForm.prependBar (vtilde G κ v) I k K z)
        fun k _ => ?_).const_mul (koszulSign p)
      cases q with
      | zero =>
        have heq0 : (fun z => dz k (fun y => (χ y : ℂ)) z *
            PQForm.prependBar (q := 0) (vtilde G κ v) I k K z) = 0 := by
          funext z; simp [PQForm.prependBar, FormFiber.prependBar]
        rw [heq0]; exact MemLp.zero
      | succ r =>
        by_cases hk : k ∈ K.1
        · have heq0 : (fun z => dz k (fun y => (χ y : ℂ)) z *
              PQForm.prependBar (q := r + 1) (vtilde G κ v) I k K z) = 0 := by
            funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
          rw [heq0]; exact MemLp.zero
        · have heq : (fun z => dz k (fun y => (χ y : ℂ)) z *
              PQForm.prependBar (q := r + 1) (vtilde G κ v) I k K z) =
              fun z => (wedgeSign K.1 k * dz k (fun y => (χ y : ℂ)) z) *
                PQForm.coeff (vtilde G κ v) I (MultiIdx.insert k K hk) z := by
            funext z
            simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
            rw [formCoeffExt_of_notMem _ hk]
            change dz k (fun y => (χ y : ℂ)) z * (wedgeSign K.1 k *
              PQForm.coeff (vtilde G κ v) I (MultiIdx.insert k K hk) z) = _
            dsimp only [PQForm.coeff, FormFiber.coeff]
            ring
          rw [heq]
          have hdc : ContDiff ℝ ∞ (fun z => wedgeSign K.1 k * dz k (fun y => (χ y : ℂ)) z) :=
            contDiff_const.mul (contDiffOn_univ.mp ((contDiffOn_univ.mpr hχℂ).dz isOpen_univ k))
          have hds : HasCompactSupport (fun z => wedgeSign K.1 k * dz k (fun y => (χ y : ℂ)) z) :=
            (hasCompactSupport_dz hχℂc k).mul_left
          have hdt : tsupport (fun z => wedgeSign K.1 k * dz k (fun y => (χ y : ℂ)) z) ⊆ U := by
            refine Set.Subset.trans tsupport_mul_subset_right ?_
            refine Set.Subset.trans (closure_minimal (fun z hz => ?_) (isClosed_tsupport _)) hχℂU
            by_contra hzn
            apply hz
            have hf0 : fderiv ℝ (fun y => (χ y : ℂ)) z = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hm => hzn (tsupport_fderiv_subset ℝ hm))
            simp [dz, dzDir, hf0]
          exact memLp_cutoff_coeff_product hU hvt hdc hds hdt I (MultiIdx.insert k K hk)
    change MemLp (fun z => (χ z : ℂ) * PQForm.coeff (vtilde G κ h) I K z - koszulSign p * ∑ k : Fin n,
        dz k (fun y => (χ y : ℂ)) z * PQForm.prependBar (vtilde G κ v) I k K z) 2 volume
    exact h1.sub h2
  · have hχϕ : ContDiff ℝ ∞ (fun z => (χ z : ℂ) • ϕ z) := hχℂ.smul hϕ
    have hχϕc : HasCompactSupport (fun z => (χ z : ℂ) • ϕ z) :=
      HasCompactSupport.of_support_subset_isCompact hϕc fun z hz => by_contra fun hzn =>
        hz (by simp [image_eq_zero_of_notMem_tsupport hzn])
    have hχϕU : tsupport (fun z => (χ z : ℂ) • ϕ z) ⊆ U :=
      (tsupport_smul_subset_left _ _).trans hχℂU
    have key := hw (fun z => (χ z : ℂ) • ϕ z) hχϕ hχϕc hχϕU
    have hL_eq : (∫ z in U, exteriorInner (G z) (dbarCoordPred (fun w => (χ w : ℂ) • ϕ w) z)
          (v z) * (κ z : ℂ)) =
        ∫ z, orthoInner (dbarCoordPred (fun w => (χ w : ℂ) • ϕ w) z) (vtilde G κ v z) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U)]
      · refine setIntegral_congr_fun hU.measurableSet fun z hz => ?_
        rw [exteriorInner_eq_orthoInner_metricSharp (hG_pos z hz).isHermitian]
        unfold orthoInner vtilde
        simp only [FormFiber.coeff_smul, map_mul, Complex.conj_ofReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
      · intro z hz
        have hnz : z ∉ tsupport (fun w => (χ w : ℂ) • ϕ w) := fun hm => hz (hχϕU hm)
        have hd0 : dbarCoordPred (fun w => (χ w : ℂ) • ϕ w) z = 0 := by
          cases q with
          | zero => rw [dbarCoordPred_zero_deg]; rfl
          | succ r =>
            apply FormFiber.ext
            intro I J
            change PQForm.coeff (dbarCoord (fun w => (χ w : ℂ) • ϕ w)) I J z = 0
            rw [dbarCoord_coeff]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
            have hk : z ∉ tsupport (PQForm.coeff (fun w => (χ w : ℂ) • ϕ w) I
                (MultiIdx.erase J k.1 k.2)) := fun hm => hnz (tsupport_coeff_subset _ _ hm)
            have hf0 : fderiv ℝ (PQForm.coeff (fun w => (χ w : ℂ) • ϕ w) I
                (MultiIdx.erase J k.1 k.2)) z = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hm => hk (tsupport_fderiv_subset ℝ hm))
            rw [dzbar, dzbarDir, hf0]
            simp
        rw [hd0]
        simp [orthoInner]
    have hR_eq : (∫ z in U, exteriorInner (G z) ((χ z : ℂ) • ϕ z) (h z) * (κ z : ℂ)) =
        ∫ z, orthoInner ((χ z : ℂ) • ϕ z) (vtilde G κ h z) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U)]
      · refine setIntegral_congr_fun hU.measurableSet fun z hz => ?_
        rw [exteriorInner_eq_orthoInner_metricSharp (hG_pos z hz).isHermitian]
        unfold orthoInner vtilde
        simp only [FormFiber.coeff_smul, map_mul, Complex.conj_ofReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => by ring
      · intro z hz
        have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hχU hm)
        have h0' : (χ z : ℂ) • ϕ z = 0 := by simp [h0]
        rw [h0']
        simp [orthoInner]
    rw [hL_eq, hR_eq] at key
    -- Now compare `(χ z : ℂ) • dbarCoordPred ϕ z` and `dbarCoordPred (χ • ϕ) z`
    cases q with
    | zero =>
      simp only [dbarCoordPred_zero_deg, Pi.zero_apply, orthoInner, FormFiber.coeff_zero,
        zero_mul, Finset.sum_const_zero, integral_zero] at key ⊢
      rw [key]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
      change FormFiber.coeff ((χ z : ℂ) • ϕ z) I K * conj (PQForm.coeff (vtilde G κ h) I K z) =
        PQForm.coeff ϕ I K z * conj (PQForm.coeff (cutVartheta0RHS χ (vtilde G κ v) (vtilde G κ h)) I K z)
      have hcut : PQForm.coeff (cutVartheta0RHS χ (vtilde G κ v) (vtilde G κ h)) I K z =
          (χ z : ℂ) * PQForm.coeff (vtilde G κ h) I K z := by
        change (χ z : ℂ) * PQForm.coeff (vtilde G κ h) I K z - koszulSign p * ∑ k : Fin n,
          dz k (fun y => (χ y : ℂ)) z * PQForm.prependBar (q := 0) (vtilde G κ v) I k K z = _
        have hp0 : ∀ k : Fin n, PQForm.prependBar (q := 0) (vtilde G κ v) I k K z = 0 :=
          fun _ => rfl
        rw [Finset.sum_eq_zero fun k _ => by rw [hp0 k, mul_zero], mul_zero, sub_zero]
      rw [hcut, FormFiber.coeff_smul, map_mul, Complex.conj_ofReal]
      change (χ z : ℂ) * PQForm.coeff ϕ I K z * conj (PQForm.coeff (vtilde G κ h) I K z) = _
      ring
    | succ r =>
      let comm : PQForm n p (r + 1) := PQForm.ofCoeff fun I J z =>
        koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
            PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) z
      have hsplit_db : ∀ z, dbarCoordPred (q := r + 1) (fun w => (χ w : ℂ) • ϕ w) z =
          (χ z : ℂ) • dbarCoordPred (q := r + 1) ϕ z + comm z := by
        intro z
        apply FormFiber.ext
        intro I J
        change PQForm.coeff (dbarCoord (fun w => (χ w : ℂ) • ϕ w)) I J z =
          (χ z : ℂ) * PQForm.coeff (dbarCoord ϕ) I J z + PQForm.coeff comm I J z
        simp only [dbarCoord_coeff]
        have hdz : ∀ k ∈ J.1.attach,
            dzbar k.1 (PQForm.coeff (fun w => (χ w : ℂ) • ϕ w) I (MultiIdx.erase J k.1 k.2)) z =
              (χ z : ℂ) * dzbar k.1 (PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2)) z +
                dzbar k.1 (fun y => (χ y : ℂ)) z *
                  PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) z := by
          intro k _
          have heq : PQForm.coeff (fun w => (χ w : ℂ) • ϕ w) I (MultiIdx.erase J k.1 k.2) =
              fun w => (χ w : ℂ) * PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) w := rfl
          rw [heq]
          exact (dzbar_mul (hχℂ.differentiable (by simp) z)
            ((contDiff_coeff hϕ I _).differentiable (by simp) z) k.1).trans (add_comm _ _)
        have hsplit_sum : (∑ k ∈ J.1.attach, koszulSign p * (wedgeSign J.1 k.1 *
            dzbar k.1 (PQForm.coeff (fun w => (χ w : ℂ) • ϕ w) I (MultiIdx.erase J k.1 k.2)) z)) =
            (∑ k ∈ J.1.attach, koszulSign p * (wedgeSign J.1 k.1 *
              ((χ z : ℂ) * dzbar k.1 (PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2)) z))) +
            (∑ k ∈ J.1.attach, koszulSign p * (wedgeSign J.1 k.1 *
              (dzbar k.1 (fun y => (χ y : ℂ)) z *
                PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) z))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hdz k hk, mul_add, mul_add]
        rw [Finset.mul_sum, hsplit_sum]
        have h1 : (∑ k ∈ J.1.attach, koszulSign p * (wedgeSign J.1 k.1 *
            ((χ z : ℂ) * dzbar k.1 (PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2)) z))) =
            (χ z : ℂ) * (koszulSign p * ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2)) z) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        have h2 : (∑ k ∈ J.1.attach, koszulSign p * (wedgeSign J.1 k.1 *
            (dzbar k.1 (fun y => (χ y : ℂ)) z * PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) z))) =
            PQForm.coeff comm I J z := by
          change _ = koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
              PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) z
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, h2]
      have hcomm_cd : ContDiff ℝ ∞ comm := by
        have hpi : ContDiff ℝ ∞ (fun z IJ => (comm z).ofLp IJ) := by
          refine contDiff_pi.mpr fun ⟨I, J⟩ => ?_
          change ContDiff ℝ ∞ fun z => koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
              PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) z
          refine contDiff_const.mul (ContDiff.sum fun k _ => ?_)
          exact (contDiff_const.mul (contDiffOn_univ.mp
            ((contDiffOn_univ.mpr hχℂ).dzbar isOpen_univ k.1))).mul
            (contDiff_coeff hϕ I _)
        exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p (r + 1) => ℂ)).symm.toContinuousLinearMap.restrictScalars
          ℝ).contDiff.comp hpi
      have hχℂU' : tsupport (fun y => (χ y : ℂ)) ⊆ tsupport χ :=
        closure_mono fun y hy => by simpa using hy
      have hcomm_ts : tsupport comm ⊆ tsupport χ := by
        refine closure_minimal ?_ (isClosed_tsupport χ)
        intro z hz
        by_contra hzn
        apply hz
        apply FormFiber.ext
        intro I J
        change koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
            PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) z = 0
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
        have hzn' : z ∉ tsupport (fun y => (χ y : ℂ)) := fun h => hzn (hχℂU' h)
        have hf0 : fderiv ℝ (fun y => (χ y : ℂ)) z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hzn' (tsupport_fderiv_subset ℝ hm))
        simp [dzbar, dzbarDir, hf0]
      have hcomm_cs : HasCompactSupport comm :=
        HasCompactSupport.of_support_subset_isCompact hχc.isCompact
          ((subset_tsupport _).trans hcomm_ts)
      let commVt : PQForm n p (r + 1 - 1) := PQForm.ofCoeff fun I K z =>
        koszulSign p * ∑ k : Fin n,
          dz k (fun y => (χ y : ℂ)) z * PQForm.prependBar (q := r + 1) (vtilde G κ v) I k K z
      have hcomm_pt : ∀ z, orthoInner (comm z) (vtilde G κ v z) =
          orthoInner (ϕ z) (commVt z) := by
        intro z
        unfold orthoInner
        refine Finset.sum_congr rfl fun I _ => ?_
        have hL_sum : (∑ J : MultiIdx n (r + 1),
            PQForm.coeff comm I J z * conj (PQForm.coeff (vtilde G κ v) I J z)) =
            koszulSign p * ∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
                PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) z *
                conj (PQForm.coeff (vtilde G κ v) I J z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          change (koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              dzbar k.1 (fun y => (χ y : ℂ)) z * PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) z) *
              conj (PQForm.coeff (vtilde G κ v) I J z) = _
          rw [mul_assoc, Finset.sum_mul]
        have hR_sum : (∑ K : MultiIdx n (r + 1 - 1),
            PQForm.coeff ϕ I K z * conj (PQForm.coeff commVt I K z)) =
            koszulSign p * ∑ K : MultiIdx n r, ∑ k : Fin n,
              PQForm.coeff ϕ I K z * dzbar k (fun y => (χ y : ℂ)) z *
                conj (PQForm.prependBar (q := r + 1) (vtilde G κ v) I k K z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ => ?_
          have hc_vt : PQForm.coeff commVt I K z = koszulSign p * ∑ k : Fin n,
              dz k (fun y => (χ y : ℂ)) z *
                PQForm.prependBar (q := r + 1) (vtilde G κ v) I k K z := rfl
          rw [hc_vt, map_mul, conj_koszulSign, map_sum, mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, ← dzbar_ofReal_eq_conj_dz (hχ.differentiable (by simp) z) k]
          ring
        change (∑ J : MultiIdx n (r + 1),
            PQForm.coeff comm I J z * conj (PQForm.coeff (vtilde G κ v) I J z)) =
          ∑ K : MultiIdx n (r + 1 - 1),
            PQForm.coeff ϕ I K z * conj (PQForm.coeff commVt I K z)
        rw [hL_sum, hR_sum, MultiIdx.sum_attach_eq_sum_insert (n := n) (q := r)
          (fun k J hk => wedgeSign J.1 k * dzbar k (fun y => (χ y : ℂ)) z *
            PQForm.coeff ϕ I (MultiIdx.erase J k hk) z * conj (PQForm.coeff (vtilde G κ v) I J z))]
        congr 1
        refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ K.1
        · have hp0 : PQForm.prependBar (q := r + 1) (vtilde G κ v) I k K z = 0 := by
            simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
          simp only [hk, not_true_eq_false, ↓reduceDIte, hp0, map_zero, mul_zero]
        · simp only [hk, not_false_eq_true, ↓reduceDIte, MultiIdx.erase_insert]
          have hpre_k : PQForm.prependBar (q := r + 1) (vtilde G κ v) I k K z =
              wedgeSign K.1 k * PQForm.coeff (vtilde G κ v) I (MultiIdx.insert k K hk) z := by
            simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
            rw [formCoeffExt_of_notMem _ hk]
            rfl
          have hws : wedgeSign (MultiIdx.insert k K hk).1 k = wedgeSign K.1 k := by
            change wedgeSign (Insert.insert k K.1) k = wedgeSign K.1 k
            exact wedgeSign_insert_self K.1 k
          rw [hpre_k, hws, map_mul, conj_wedgeSign]
          ring
      have hi_db_χϕ : Integrable
          (fun z => orthoInner (dbarCoordPred (q := r + 1) (fun w => (χ w : ℂ) • ϕ w) z)
            (vtilde G κ v z)) volume := by
        refine integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => ?_
        exact integrable_mul_conj_of_isL2LocForm hU hvt
          (contDiff_coeff (contDiff_dbarCoord hχϕ) I J)
          (hasCompactSupport_coeff (hasCompactSupport_dbarCoord hχϕc) I J)
          ((tsupport_coeff_subset I J).trans (tsupport_dbarCoord_subset.trans hχϕU)) I J
      have hi_comm : Integrable
          (fun z => orthoInner (comm z) (vtilde G κ v z)) volume := by
        refine integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => ?_
        exact integrable_mul_conj_of_isL2LocForm hU hvt
          (contDiff_coeff hcomm_cd I J) (hasCompactSupport_coeff hcomm_cs I J)
          ((tsupport_coeff_subset I J).trans (hcomm_ts.trans hχU)) I J
      have hi_χϕ_h : Integrable
          (fun z => orthoInner ((fun w => (χ w : ℂ) • ϕ w) z) (vtilde G κ h z)) volume := by
        refine integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun K _ => ?_
        exact integrable_mul_conj_of_isL2LocForm hU hht
          (contDiff_coeff hχϕ I K) (hasCompactSupport_coeff hχϕc I K)
          ((tsupport_coeff_subset I K).trans hχϕU) I K
      have hi_ϕ_commVt : Integrable (fun z => orthoInner (ϕ z) (commVt z)) volume := by
        have hint : (fun z => orthoInner (ϕ z) (commVt z)) =
            fun z => orthoInner (comm z) (vtilde G κ v z) := funext fun z => (hcomm_pt z).symm
        rw [hint]
        exact hi_comm
      have hsub_L : (∫ z, orthoInner (dbarCoordPred (q := r + 1) ϕ z)
            ((χ z : ℂ) • vtilde G κ v z)) =
          (∫ z, orthoInner (dbarCoordPred (q := r + 1) (fun w => (χ w : ℂ) • ϕ w) z)
            (vtilde G κ v z)) -
            ∫ z, orthoInner (comm z) (vtilde G κ v z) := by
        rw [← integral_sub hi_db_χϕ hi_comm]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [hsplit_db z]
        have hadd : orthoInner ((χ z : ℂ) • dbarCoordPred (q := r + 1) ϕ z + comm z)
            (vtilde G κ v z) =
            orthoInner ((χ z : ℂ) • dbarCoordPred (q := r + 1) ϕ z) (vtilde G κ v z) +
              orthoInner (comm z) (vtilde G κ v z) := by
          unfold orthoInner
          simp only [FormFiber.coeff_add, add_mul, Finset.sum_add_distrib]
        rw [hadd]
        have hsmul : orthoInner (dbarCoordPred (q := r + 1) ϕ z) ((χ z : ℂ) • vtilde G κ v z) =
            orthoInner ((χ z : ℂ) • dbarCoordPred (q := r + 1) ϕ z) (vtilde G κ v z) := by
          unfold orthoInner
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
          simp only [FormFiber.coeff_smul, map_mul, Complex.conj_ofReal]
          ring
        rw [hsmul]
        ring
      have hsub_R : (∫ z, orthoInner (ϕ z) (cutVartheta0RHS χ (vtilde G κ v) (vtilde G κ h) z)) =
          (∫ z, orthoInner ((fun w => (χ w : ℂ) • ϕ w) z) (vtilde G κ h z)) -
            ∫ z, orthoInner (ϕ z) (commVt z) := by
        rw [← integral_sub hi_χϕ_h hi_ϕ_commVt]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        unfold orthoInner
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun K _ => ?_
        change PQForm.coeff ϕ I K z *
            conj ((χ z : ℂ) * PQForm.coeff (vtilde G κ h) I K z -
              koszulSign p * ∑ k : Fin n,
                dz k (fun y => (χ y : ℂ)) z * PQForm.prependBar (q := r + 1) (vtilde G κ v) I k K z) =
          ((χ z : ℂ) * PQForm.coeff ϕ I K z) * conj (PQForm.coeff (vtilde G κ h) I K z) -
            PQForm.coeff ϕ I K z * conj (PQForm.coeff commVt I K z)
        have hcv : PQForm.coeff commVt I K z = koszulSign p * ∑ k : Fin n,
            dz k (fun y => (χ y : ℂ)) z * PQForm.prependBar (q := r + 1) (vtilde G κ v) I k K z := rfl
        rw [map_sub, map_mul, Complex.conj_ofReal, ← hcv]
        ring
      rw [hsub_L, hsub_R, key]
      have hint_comm_eq : (∫ z, orthoInner (comm z) (vtilde G κ v z)) =
          ∫ z, orthoInner (ϕ z) (commVt z) :=
        integral_congr_ae (Eventually.of_forall hcomm_pt)
      rw [hint_comm_eq]

/-! ### 3c. Euclidean Friedrichs commutator for `mollify` -/

/-- Classical `fderiv` of `mollify φb h` expressed as `tavg id` with kernel `D_w η`. -/
private lemma fderiv_mollify_eq_tavg (φb : ContDiffBump (0 : Cn n)) {h : Cn n → ℂ}
    (hh : MemLp h 2 volume) (x w : Cn n) :
    fderiv ℝ (mollify φb h) x w =
      tavg (ContinuousLinearMap.id ℝ (Cn n))
        (fun τ => fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ w) h x := by
  rw [fderiv_mollify φb (hh.locallyIntegrable (by norm_num)) x w]
  unfold tavg
  rw [← integral_sub_left_eq_self
    (fun y => (fderiv ℝ (φb.normed (volume : Measure (Cn n))) (x - y) w) • h y) volume x]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp [ContinuousLinearMap.id_apply, sub_sub_cancel]

/-- Commutator of multiplication by bounded Lipschitz `c` with `tavg id k`. -/
theorem commutator_id_kernel_bound {k : Cn n → ℝ} (hkc : Continuous k)
    (hks : HasCompactSupport k) {c : Cn n → ℂ} (hcc : Continuous c) {Ma Λ : ℝ}
    (hc0 : ∀ y, ‖c y‖ ≤ Ma) (hcL : ∀ y z, ‖c y - c z‖ ≤ Λ * ‖y - z‖)
    {v : Cn n → ℂ} (hv : MemLp v 2 volume) :
    eLpNorm (fun y => c y * tavg (ContinuousLinearMap.id ℝ (Cn n)) k v y -
        tavg (ContinuousLinearMap.id ℝ (Cn n)) k (fun z => c z * v z) y) 2 volume ≤
      ENNReal.ofReal (∫ τ, Λ * ‖τ‖ * |k τ|) * eLpNorm v 2 volume := by
  have hk : Integrable k volume := hkc.integrable_of_hasCompactSupport hks
  have hkm : Measurable k := hkc.measurable
  have hcv : MemLp (fun z => c z * v z) 2 volume :=
    MemLp.of_le_mul (c := Ma) hv (hcc.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc0 y) (norm_nonneg _))
  let L : Cn n →L[ℝ] Cn n := ContinuousLinearMap.id ℝ (Cn n)
  let K : Cn n → Cn n → ℂ := fun y τ => (k τ : ℂ) * (c y - c (y - L τ))
  have hKc : Continuous (fun p : Cn n × Cn n => (k p.2 : ℂ) * (c p.1 - c (p.1 - L p.2))) :=
    (Complex.continuous_ofReal.comp (hkc.comp continuous_snd)).mul
      ((hcc.comp continuous_fst).sub
        (hcc.comp (continuous_fst.sub (L.continuous.comp continuous_snd))))
  have hKm : Measurable (Function.uncurry K) := hKc.measurable
  have hκc : Continuous (fun τ : Cn n => Λ * ‖τ‖ * |k τ|) :=
    (continuous_const.mul continuous_norm).mul hkc.abs
  have hκs : HasCompactSupport (fun τ : Cn n => Λ * ‖τ‖ * |k τ|) := by
    refine hks.mono' fun τ hτ => subset_tsupport _ ?_
    intro h0
    apply hτ
    have : k τ = 0 := h0
    simp [this]
  have hκ : Integrable (fun τ : Cn n => Λ * ‖τ‖ * |k τ|) volume :=
    hκc.integrable_of_hasCompactSupport hκs
  have hbound : ∀ y τ, ‖K y τ‖ ≤ Λ * ‖τ‖ * |k τ| := by
    intro y τ
    have h1 : ‖c y - c (y - L τ)‖ ≤ Λ * ‖τ‖ := by
      refine (hcL y (y - L τ)).trans ?_
      simp [L]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hschur := schur_bound L hKm hκ hbound hv
  have hae : (fun y => c y * tavg L k v y - tavg L k (fun z => c z * v z) y)
      =ᵐ[volume] fun y => ∫ τ, K y τ * v (y - L τ) := by
    filter_upwards [tavg_ae_integrable L hkm hk hv,
      tavg_ae_integrable L hkm hk hcv] with y h1 h2
    simp only [tavg]
    rw [← integral_const_mul, ← integral_sub (h1.const_mul (c y)) h2]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [K, Complex.real_smul]
    ring
  rw [eLpNorm_congr_ae hae]
  exact hschur.2

/-- Friedrichs commutator bound in `L²` for `fderiv ℝ (c * J v - J (c * v)) y w`. -/
theorem commutator_mollify_fderiv_bound (φb : ContDiffBump (0 : Cn n))
    {c : Cn n → ℂ} (hc : ContDiff ℝ ∞ c) {Ma Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hc0 : ∀ y, ‖c y‖ ≤ Ma) (hc1 : ∀ y, ‖fderiv ℝ c y‖ ≤ Λ)
    {v : Cn n → ℂ} (hv : MemLp v 2 volume) (w : Cn n) :
    eLpNorm (fun y => fderiv ℝ (fun z => c z * mollify φb v z -
        mollify φb (fun x => c x * v x) z) y w) 2 volume ≤
      ENNReal.ofReal ((1 + friedrichsConst φb) * Λ * ‖w‖) * eLpNorm v 2 volume := by
  have hcv : MemLp (fun z => c z * v z) 2 volume :=
    MemLp.of_le_mul (c := Ma) hv (hc.continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc0 y) (norm_nonneg _))
  have hJv_cd : ContDiff ℝ ∞ (mollify φb v) := ((CConvexGromov.Paper.lem_18_23_8 v hv).1 φb).1
  have hJv : MemLp (mollify φb v) 2 volume ∧ eLpNorm (mollify φb v) 2 volume ≤ eLpNorm v 2 volume :=
    ⟨((CConvexGromov.Paper.lem_18_23_8 v hv).1 φb).2.1,
      ((CConvexGromov.Paper.lem_18_23_8 v hv).1 φb).2.2.1⟩
  have hJcv_cd : ContDiff ℝ ∞ (mollify φb (fun z => c z * v z)) :=
    ((CConvexGromov.Paper.lem_18_23_8 _ hcv).1 φb).1
  have hcL : ∀ y z, ‖c y - c z‖ ≤ Λ * ‖y - z‖ := fun y z =>
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hc.differentiable (by simp) x) (fun x _ => hc1 x) convex_univ (Set.mem_univ z)
      (Set.mem_univ y)
  let kw : Cn n → ℝ := fun τ => fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ w
  have hsplit : (fun y => fderiv ℝ (fun z => c z * mollify φb v z -
        mollify φb (fun x => c x * v x) z) y w) =
      (fun y => (c y * tavg (ContinuousLinearMap.id ℝ (Cn n)) kw v y -
        tavg (ContinuousLinearMap.id ℝ (Cn n)) kw (fun z => c z * v z) y) +
        fderiv ℝ c y w * mollify φb v y) := by
    funext y
    have hdc := (hc.differentiable (by simp) y).hasFDerivAt
    have hdJ := (hJv_cd.differentiable (by simp) y).hasFDerivAt
    have hdJc := (hJcv_cd.differentiable (by simp) y).hasFDerivAt
    have hfd := ((hdc.fun_mul hdJ).fun_sub hdJc).fderiv
    rw [hfd]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_mollify_eq_tavg φb hv y w, fderiv_mollify_eq_tavg φb hcv y w]
    ring
  rw [hsplit]
  have h1 := commutator_id_kernel_bound (continuous_dnormed φb w) (hasCompactSupport_dnormed φb w)
    hc.continuous hc0 hcL hv
  have hdηc : Continuous (fun τ : Cn n => fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ) :=
    (φb.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero
  have hFc : Continuous (fun τ : Cn n => ‖τ‖ * ‖fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ‖) :=
    continuous_norm.mul hdηc.norm
  have hFs : HasCompactSupport
      (fun τ : Cn n => ‖τ‖ * ‖fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ‖) := by
    refine ((φb.hasCompactSupport_normed (μ := (volume : Measure (Cn n)))).fderiv ℝ).mono'
      fun τ hτ => subset_tsupport _ ?_
    intro h0
    apply hτ
    have : fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ = 0 := h0
    simp [this]
  have hFi : Integrable
      (fun τ : Cn n => ‖τ‖ * ‖fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ‖) volume :=
    hFc.integrable_of_hasCompactSupport hFs
  have hκc : Continuous (fun τ : Cn n => Λ * ‖τ‖ * |kw τ|) :=
    (continuous_const.mul continuous_norm).mul (continuous_dnormed φb w).abs
  have hκs : HasCompactSupport (fun τ : Cn n => Λ * ‖τ‖ * |kw τ|) := by
    refine (hasCompactSupport_dnormed φb w).mono' fun τ hτ => subset_tsupport _ ?_
    intro h0
    apply hτ
    have : kw τ = 0 := h0
    simp [this]
  have hint : ∫ τ, Λ * ‖τ‖ * |kw τ| ≤ Λ * ‖w‖ * friedrichsConst φb := by
    have hle : ∫ τ, Λ * ‖τ‖ * |kw τ| ≤
        ∫ τ, Λ * ‖w‖ * (‖τ‖ * ‖fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ‖) := by
      refine integral_mono (hκc.integrable_of_hasCompactSupport hκs) (hFi.const_mul _) fun τ => ?_
      have h2 : |kw τ| ≤ ‖fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ‖ * ‖w‖ :=
        (fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ).le_opNorm w
      calc Λ * ‖τ‖ * |kw τ|
          ≤ Λ * ‖τ‖ * (‖fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hΛ (norm_nonneg _))
        _ = Λ * ‖w‖ * (‖τ‖ * ‖fderiv ℝ (φb.normed (volume : Measure (Cn n))) τ‖) := by ring
    refine hle.trans_eq ?_
    rw [integral_const_mul]
    rfl
  have h1' : eLpNorm (fun y => c y * tavg (ContinuousLinearMap.id ℝ (Cn n)) kw v y -
        tavg (ContinuousLinearMap.id ℝ (Cn n)) kw (fun z => c z * v z) y) 2 volume ≤
      ENNReal.ofReal (Λ * ‖w‖ * friedrichsConst φb) * eLpNorm v 2 volume :=
    h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hint) (by positivity))
  have hdc_cont : Continuous (fun y => fderiv ℝ c y w) :=
    ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h2 : eLpNorm (fun y => fderiv ℝ c y w * mollify φb v y) 2 volume ≤
      ENNReal.ofReal (Λ * ‖w‖) * eLpNorm v 2 volume := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := Λ * ‖w‖) (g := mollify φb v)
      (hdc_cont.aestronglyMeasurable.mul hJv.1.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_) 2).trans
      (mul_le_mul_of_nonneg_left hJv.2 (by positivity))
    change ‖fderiv ℝ c y w * mollify φb v y‖ ≤ Λ * ‖w‖ * ‖mollify φb v y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (((fderiv ℝ c y).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hc1 y) (norm_nonneg _)))
      (norm_nonneg _)
  have hCF0 : 0 ≤ friedrichsConst φb :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hw0 : 0 ≤ Λ * ‖w‖ := mul_nonneg hΛ (norm_nonneg _)
  refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add h1' h2).trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hw0 hCF0) hw0]
  congr 2
  ring

/-- Friedrichs commutator bound in `L²` for `dzbar k (c * J v - J (c * v))`. -/
theorem commutator_mollify_dzbar_bound (φb : ContDiffBump (0 : Cn n))
    {c : Cn n → ℂ} (hc : ContDiff ℝ ∞ c) {Ma Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hc0 : ∀ y, ‖c y‖ ≤ Ma) (hc1 : ∀ y, ‖fderiv ℝ c y‖ ≤ Λ)
    {v : Cn n → ℂ} (hv : MemLp v 2 volume) (k : Fin n) :
    eLpNorm (fun y => dzbar k (fun z => c z * mollify φb v z -
        mollify φb (fun x => c x * v x) z) y) 2 volume ≤
      ENNReal.ofReal ((1 + friedrichsConst φb) * Λ) * eLpNorm v 2 volume := by
  let g : Cn n → ℂ := fun z => c z * mollify φb v z - mollify φb (fun x => c x * v x) z
  have h1 := commutator_mollify_fderiv_bound φb hc hΛ hc0 hc1 hv (Cn.e k)
  have h2 := commutator_mollify_fderiv_bound φb hc hΛ hc0 hc1 hv (Complex.I • Cn.e k)
  have hn1 : ‖(Cn.e k : Cn n)‖ = 1 := norm_cn_e_eq_one k
  have hn2 : ‖(Complex.I • Cn.e k : Cn n)‖ = 1 := by
    rw [norm_smul, Complex.norm_I, one_mul, hn1]
  rw [hn1, mul_one] at h1
  rw [hn2, mul_one] at h2
  have heq : (fun y => dzbar k g y) =
      fun y => (1 / 2 : ℂ) * fderiv ℝ g y (Cn.e k) +
        (Complex.I / 2 : ℂ) * fderiv ℝ g y (Complex.I • Cn.e k) := by
    funext y
    show 1 / 2 * (fderiv ℝ g y (Cn.e k) + Complex.I * fderiv ℝ g y (Complex.I • Cn.e k)) = _
    ring
  rw [heq]
  have hs1 : eLpNorm (fun y => (1 / 2 : ℂ) * fderiv ℝ g y (Cn.e k)) 2 volume =
      ENNReal.ofReal (1 / 2) * eLpNorm (fun y => fderiv ℝ g y (Cn.e k)) 2 volume := by
    change eLpNorm ((1 / 2 : ℂ) • fun y => fderiv ℝ g y (Cn.e k)) 2 volume = _
    rw [eLpNorm_const_smul]
    congr 1
    rw [← ofReal_norm]
    norm_num
  have hs2 : eLpNorm (fun y => (Complex.I / 2 : ℂ) * fderiv ℝ g y (Complex.I • Cn.e k)) 2 volume =
      ENNReal.ofReal (1 / 2) * eLpNorm (fun y => fderiv ℝ g y (Complex.I • Cn.e k)) 2 volume := by
    change eLpNorm ((Complex.I / 2 : ℂ) • fun y => fderiv ℝ g y (Complex.I • Cn.e k)) 2 volume = _
    rw [eLpNorm_const_smul]
    congr 1
    rw [← ofReal_norm, norm_div, Complex.norm_I, Complex.norm_ofNat]
  have hadd := eLpNorm_add_le (f := fun y => (1 / 2 : ℂ) * fderiv ℝ g y (Cn.e k))
    (g := fun y => (Complex.I / 2 : ℂ) * fderiv ℝ g y (Complex.I • Cn.e k))
    (p := 2) (μ := volume) (by norm_num)
  refine hadd.trans ?_
  rw [hs1, hs2]
  have hb1 : ENNReal.ofReal (1 / 2) * eLpNorm (fun y => fderiv ℝ g y (Cn.e k)) 2 volume ≤
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal ((1 + friedrichsConst φb) * Λ) * eLpNorm v 2 volume) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hb2 : ENNReal.ofReal (1 / 2) * eLpNorm (fun y => fderiv ℝ g y (Complex.I • Cn.e k)) 2 volume ≤
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal ((1 + friedrichsConst φb) * Λ) * eLpNorm v 2 volume) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  refine (add_le_add hb1 hb2).trans_eq ?_
  rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-! ### 3d. Single-step `H⁰ → H¹` elliptic boost via Gårding + mollification -/

/-- A form `u` has first-order `L²` weak derivatives in every direction on `ℂⁿ`. -/
def HasWeakReg1 (u : PQForm n p q) : Prop :=
  ∀ (w : Cn n) (I : MultiIdx n p) (J : MultiIdx n q),
    ∃ g : Cn n → ℂ, HasWeakDeriv w (PQForm.coeff u I J) g

private lemma hasWeakDeriv_of_basis_dirs {u : Cn n → ℂ} (hu : MemLp u 2 volume)
    (he : ∀ k : Fin n, ∃ g, HasWeakDeriv (Cn.e k) u g)
    (hi : ∀ k : Fin n, ∃ g, HasWeakDeriv (Complex.I • Cn.e k) u g) :
    ∀ w : Cn n, ∃ g : Cn n → ℂ, HasWeakDeriv w u g := by
  intro w
  have hw_eq : w = ∑ k : Fin n,
      ((w k).re • (Cn.e k : Cn n) + (w k).im • (Complex.I • Cn.e k : Cn n)) := by
    apply PiLp.ext
    intro j
    let L : Cn n →L[ℝ] ℂ := (EuclideanSpace.proj j).restrictScalars ℝ
    change L w = L (∑ k : Fin n,
      ((w k).re • (Cn.e k : Cn n) + (w k).im • (Complex.I • Cn.e k : Cn n)))
    rw [map_sum]
    have hpt : ∀ k : Fin n,
        L ((w k).re • (Cn.e k : Cn n) + (w k).im • (Complex.I • Cn.e k : Cn n)) =
          if j = k then w.ofLp j else 0 := by
      intro k
      rw [map_add, L.map_smul, L.map_smul]
      change (w k).re • (Cn.e k : Cn n).ofLp j +
          (w k).im • (Complex.I • (Cn.e k : Cn n)).ofLp j = _
      have hek : (Cn.e k : Cn n).ofLp j = if j = k then (1 : ℂ) else 0 := by
        change (PiLp.single 2 k (1 : ℂ) : Cn n).ofLp j = _
        rw [PiLp.single_apply]
      have hiek : (Complex.I • (Cn.e k : Cn n)).ofLp j =
          Complex.I * (if j = k then (1 : ℂ) else 0) := by
        change Complex.I * (Cn.e k : Cn n).ofLp j = _
        rw [hek]
      rw [hek, hiek]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, mul_one, Complex.real_smul]
        apply Complex.ext <;> simp
      · simp [hjk]
    rw [Finset.sum_congr rfl fun k _ => hpt k]
    simp
    rfl
  choose ge hge using he
  choose gi hgi using hi
  let gterm : Fin n → Cn n → ℂ := fun k y =>
    ((w k).re : ℂ) * ge k y + ((w k).im : ℂ) * gi k y
  have hterm : ∀ k : Fin n, HasWeakDeriv ((w k).re • (Cn.e k : Cn n) +
      (w k).im • (Complex.I • Cn.e k : Cn n)) u (gterm k) := fun k =>
    ((hge k).smul_dir (w k).re).add_dir ((hgi k).smul_dir (w k).im)
  have hsum : ∀ (S : Finset (Fin n)), ∃ g, HasWeakDeriv
      (∑ k ∈ S, ((w k).re • (Cn.e k : Cn n) + (w k).im • (Complex.I • Cn.e k : Cn n))) u g := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, ⟨hu, MemLp.zero, fun _ _ _ => by simp⟩⟩
    | insert a S ha ih =>
      obtain ⟨gS, hgS⟩ := ih
      rw [Finset.sum_insert ha]
      exact ⟨fun y => gterm a y + gS y, (hterm a).add_dir hgS⟩
  rw [hw_eq]
  exact hsum Finset.univ

private lemma exists_cutoff_MMat {U : Set (Cn n)} (_hU : IsOpen U) {B_op : Set (Cn n)}
    (hB_open : IsOpen B_op) (hBU : B_op ⊆ U) {K : Set (Cn n)} (hK : IsCompact K) (hKB : K ⊆ B_op)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z) :
    ∃ (χ₁ : Cn n → ℝ) (V : Set (Cn n)) (Ma Λ : ℝ),
      ContDiff ℝ ∞ χ₁ ∧ HasCompactSupport χ₁ ∧ tsupport χ₁ ⊆ B_op ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ B_op ∧ (∀ y ∈ V, χ₁ y = 1) ∧ 0 ≤ Ma ∧ 0 ≤ Λ ∧
      (∀ (a b : FormIdx n p q),
        let M₁ : Cn n → ℂ := fun z =>
          @ite ℂ (z ∈ B_op) (Classical.propDecidable _) ((χ₁ z : ℂ) * MMat G κ z a b) 0
        ContDiff ℝ ∞ M₁ ∧ HasCompactSupport M₁ ∧
        (∀ z, ‖M₁ z‖ ≤ Ma) ∧ (∀ z, ‖fderiv ℝ M₁ z‖ ≤ Λ)) := by
  classical
  obtain ⟨χ₁, hχ₁, hχ₁c, hχ₁B, _, V, hV, hKV, hχ₁_val⟩ :=
    CConvexGromov.Paper.k35_urysohn hK hB_open hKB
  have hVB : V ⊆ B_op := fun y hy => by
    have h1 : χ₁ y = 1 := hχ₁_val y hy
    have hs : y ∈ Function.support χ₁ := by simp [h1]
    exact hχ₁B (subset_tsupport χ₁ hs)
  have hM₁_cd : ∀ a b : FormIdx n p q, ContDiff ℝ ∞
      (fun z => if z ∈ B_op then (χ₁ z : ℂ) * MMat G κ z a b else 0) := by
    intro a b
    rw [← contDiffOn_univ]
    have hcover : (Set.univ : Set (Cn n)) ⊆ B_op ∪ (tsupport χ₁)ᶜ := by
      intro z _
      by_cases hz : z ∈ B_op
      · exact Or.inl hz
      · exact Or.inr fun h => hz (hχ₁B h)
    refine (ContDiffOn.mono ?_ hcover)
    refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
    rcases hz with hzB | hzC
    · refine ⟨B_op, hB_open, hzB, ?_⟩
      have hcd : ContDiffOn ℝ ∞ (fun w => (χ₁ w : ℂ) * MMat G κ w a b) B_op :=
        (Complex.ofRealCLM.contDiff.comp hχ₁).contDiffOn.mul
          ((contDiffOn_MMat hG hκ hκ_pos a b).mono hBU)
      exact (hcd.mono Set.inter_subset_right).congr fun w hw => by simp [hw.2]
    · refine ⟨(tsupport χ₁)ᶜ, (isClosed_tsupport χ₁).isOpen_compl, hzC, ?_⟩
      refine (contDiffOn_const (c := (0 : ℂ))).congr fun w hw => ?_
      have h0 : χ₁ w = 0 := image_eq_zero_of_notMem_tsupport hw.2
      by_cases hwB : w ∈ B_op <;> simp [hwB, h0]
  have hM₁_cs : ∀ a b : FormIdx n p q, HasCompactSupport
      (fun z => if z ∈ B_op then (χ₁ z : ℂ) * MMat G κ z a b else 0) := fun a b =>
    hχ₁c.mono' fun z hz => by
      by_contra hzn
      apply hz
      have h0 : χ₁ z = 0 := image_eq_zero_of_notMem_tsupport hzn
      by_cases hzB : z ∈ B_op <;> simp [hzB, h0]
  have hbd : ∀ a b : FormIdx n p q, ∃ M0 M1 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧
      (∀ z, ‖if z ∈ B_op then (χ₁ z : ℂ) * MMat G κ z a b else 0‖ ≤ M0) ∧
      (∀ z, ‖fderiv ℝ (fun w => if w ∈ B_op then (χ₁ w : ℂ) * MMat G κ w a b else 0) z‖ ≤ M1) := by
    intro a b
    obtain ⟨M0, hM0⟩ := (hM₁_cs a b).exists_bound_of_continuous (hM₁_cd a b).continuous
    have hfd_c : Continuous (fderiv ℝ
        (fun w => if w ∈ B_op then (χ₁ w : ℂ) * MMat G κ w a b else 0)) :=
      (hM₁_cd a b).continuous_fderiv (by simp)
    have hfd_cs : HasCompactSupport (fderiv ℝ
        (fun w => if w ∈ B_op then (χ₁ w : ℂ) * MMat G κ w a b else 0)) :=
      (hM₁_cs a b).fderiv ℝ
    obtain ⟨M1, hM1⟩ := hfd_cs.exists_bound_of_continuous hfd_c
    refine ⟨max M0 0, max M1 0, le_max_right _ _, le_max_right _ _,
      fun z => (hM0 z).trans (le_max_left _ _), fun z => (hM1 z).trans (le_max_left _ _)⟩
  choose M0_fn hM0 using hbd
  choose M1_fn hM1 using hM0
  let Ma : ℝ := ∑ ab : FormIdx n p q × FormIdx n p q, M0_fn ab.1 ab.2
  let Λ : ℝ := ∑ ab : FormIdx n p q × FormIdx n p q, M1_fn ab.1 ab.2
  refine ⟨χ₁, V, Ma, Λ, hχ₁, hχ₁c, hχ₁B, hV, hKV, hVB, hχ₁_val,
    Finset.sum_nonneg fun ab _ => (hM1 ab.1 ab.2).1,
    Finset.sum_nonneg fun ab _ => (hM1 ab.1 ab.2).2.1, fun a b => ⟨hM₁_cd a b, hM₁_cs a b,
      fun z => ((hM1 a b).2.2.1 z).trans (Finset.single_le_sum
        (fun ab _ => (hM1 ab.1 ab.2).1) (Finset.mem_univ (a, b))),
      fun z => ((hM1 a b).2.2.2 z).trans (Finset.single_le_sum
        (fun ab _ => (hM1 ab.1 ab.2).2.1) (Finset.mem_univ (a, b)))⟩⟩

private lemma dbarCoord_add {φ ψ : PQForm n p q} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    dbarCoord (fun z => φ z + ψ z) = fun z => dbarCoord φ z + dbarCoord ψ z := by
  apply PQForm.ext
  intro I J
  funext z
  change PQForm.coeff (dbarCoord (fun w => φ w + ψ w)) I J z =
    PQForm.coeff (dbarCoord φ) I J z + PQForm.coeff (dbarCoord ψ) I J z
  simp only [dbarCoord_coeff]
  have hdz : ∀ k ∈ J.1.attach,
      dzbar k.1 (PQForm.coeff (fun w => φ w + ψ w) I (MultiIdx.erase J k.1 k.2)) z =
        dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z +
          dzbar k.1 (PQForm.coeff ψ I (MultiIdx.erase J k.1 k.2)) z := by
    intro k _
    have heq : PQForm.coeff (fun w => φ w + ψ w) I (MultiIdx.erase J k.1 k.2) =
        fun w => PQForm.coeff φ I (MultiIdx.erase J k.1 k.2) w +
          PQForm.coeff ψ I (MultiIdx.erase J k.1 k.2) w := rfl
    rw [heq]
    exact dzbar_add ((contDiff_coeff hφ I _).differentiable (by simp) z)
      ((contDiff_coeff hψ I _).differentiable (by simp) z) k.1
  have hsum : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      dzbar k.1 (PQForm.coeff (fun w => φ w + ψ w) I (MultiIdx.erase J k.1 k.2)) z) =
      (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z) +
      (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff ψ I (MultiIdx.erase J k.1 k.2)) z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hdz k hk, mul_add]
  rw [hsum, mul_add]

open Classical in
/-- **Single-step elliptic boost (`H⁰ → H¹`)**: if `u` is compactly supported inside `K ⊆ B(z₀, r)`
with `M(·) u` having weak `∂̄` in `L²` and `u` having weak `ϑ₀` in `L²`, then every coefficient
of `u` has weak derivatives in all directions. -/
theorem step_garding_mollify {U : Set (Cn n)} (hU : IsOpen U) {z₀ : Cn n} {r : ℝ}
    (_hr : 0 < r) (hrU : Metric.ball z₀ r ⊆ U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {C : ℝ} (hC : 0 < C)
    (hGarding : ∀ φ : PQForm n p s,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r →
        (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2) ≤
          C * ((∫ z, ‖dbarCoord (fun w => MOp G κ w (φ w)) z‖ ^ 2) +
            (∫ z, ‖vartheta0 φ z‖ ^ 2) + (∫ z, ‖φ z‖ ^ 2)))
    {K : Set (Cn n)} (hK : IsCompact K) (hKr : K ⊆ Metric.ball z₀ r)
    {u : PQForm n p s} {F : PQForm n p (s + 1)} {H : PQForm n p (s - 1)}
    (hu_lp : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume)
    (hu_supp : ∀ᵐ z, z ∉ K → u z = 0)
    (hF_lp : ∀ I J, MemLp (PQForm.coeff F I J) 2 volume)
    (hH_lp : ∀ I K', MemLp (PQForm.coeff H I K') 2 volume)
    (hw_dbar : HasWeakDbarGlobal (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) F)
    (hw_vth : HasWeakVartheta0Global u H) :
    HasWeakReg1 u := by
  classical
  by_cases hKe : K = ∅
  · subst hKe
    intro w I J
    refine ⟨fun _ => 0, (hasWeakDeriv_zero w).congr_ae ?_ EventuallyEq.rfl⟩
    filter_upwards [hu_supp] with z hz
    have hu0 : u z = 0 := hz (Set.notMem_empty z)
    dsimp only [PQForm.coeff, FormFiber.coeff]
    rw [hu0]
    rfl
  · obtain ⟨χ₁, V, Ma, Λ, hχ₁, hχ₁c, hχ₁B, hV, hKV, hVB, hχ₁_val, _hMa, hΛ, hM₁_prop⟩ :=
      exists_cutoff_MMat hU Metric.isOpen_ball hrU hK hKr hG hκ hκ_pos (p := p) (q := s)
    let M₁Mat : FormIdx n p s → FormIdx n p s → Cn n → ℂ :=
      fun a b z => if z ∈ Metric.ball z₀ r then (χ₁ z : ℂ) * MMat G κ z a b else 0
    let M₁Op : Cn n → FormFiber n p s → FormFiber n p s :=
      fun z f => FormFiber.ofCoeff fun I J =>
        ∑ a : FormIdx n p s, M₁Mat (I, J) a z * FormFiber.coeff f a.1 a.2
    have hW_ex : ∃ (W : Set (Cn n)) (δ₁ : ℝ), IsCompact W ∧ W ⊆ V ∧ 0 < δ₁ ∧
        ∀ x ∉ W, ∀ y ∈ K, δ₁ ≤ dist x y := by
      have hloc : ∀ y ∈ K, ∃ ρ > 0, Metric.closedBall y (2 * ρ) ⊆ V := by
        intro y hy
        obtain ⟨ρ₂, hρ₂, hρ₂V⟩ := Metric.isOpen_iff.mp hV y (hKV hy)
        refine ⟨ρ₂ / 4, by linarith, ?_⟩
        exact Metric.closedBall_subset_ball (by linarith) |>.trans hρ₂V
      choose ρ hρ_pos hρ_sub using fun y (hy : y ∈ K) => hloc y hy
      have hcov : K ⊆ ⋃ y : K, Metric.ball y.1 (ρ y.1 y.2) := fun y hy =>
        Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hρ_pos y hy)⟩
      obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover
        (fun y : K => Metric.ball y.1 (ρ y.1 y.2)) (fun _ => Metric.isOpen_ball) hcov
      have ht_ne : t.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hKe
        obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (ht_cov hy₀)
        exact ⟨i, hi⟩
      let W : Set (Cn n) := ⋃ i ∈ t, Metric.closedBall i.1 (2 * ρ i.1 i.2)
      let δ₁ : ℝ := t.inf' ht_ne fun i => ρ i.1 i.2
      refine ⟨W, δ₁, t.isCompact_biUnion fun i _ => isCompact_closedBall _ _, ?_,
        ?_, fun x hx y hy => ?_⟩
      · exact Set.iUnion₂_subset fun i _ => hρ_sub i.1 i.2
      · exact (Finset.lt_inf'_iff ht_ne).mpr fun i _ => hρ_pos i.1 i.2
      · obtain ⟨i, hit, hyi⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
        have hxW : x ∉ Metric.closedBall i.1 (2 * ρ i.1 i.2) :=
          fun hmem => hx (Set.mem_iUnion₂.mpr ⟨i, hit, hmem⟩)
        rw [Metric.mem_closedBall, not_le] at hxW
        rw [Metric.mem_ball] at hyi
        have htri := dist_triangle i.1 y x
        rw [dist_comm i.1 x, dist_comm y x, dist_comm i.1 y] at htri
        have hle : δ₁ ≤ ρ i.1 i.2 := Finset.inf'_le _ hit
        linarith
    obtain ⟨W, δ₁, hWc, hWV, hδ₁, hWdist⟩ := hW_ex
    obtain ⟨CF, hCF⟩ := exists_bump_friedrichsConst_le (E := Cn n)
    have hCF0 : 0 ≤ CF := by
      obtain ⟨φ0, _, hle0⟩ := hCF 1 one_pos
      exact (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hle0
    let ε_fn : ℕ → ℝ := fun m => (min 1 (δ₁ / 2)) / (m + 1)
    have hε_pos : ∀ m, 0 < ε_fn m := fun m => by positivity
    choose φs hφs_r hφs_CF using fun m => hCF (ε_fn m) (hε_pos m)
    have hφs_lim : Tendsto (fun m => (φs m).rOut) atTop (𝓝 0) := by
      simp_rw [hφs_r]
      have heq_f : (fun m : ℕ => (min 1 (δ₁ / 2)) / ((m : ℝ) + 1)) =
          fun m : ℕ => (min 1 (δ₁ / 2)) * (1 / ((m : ℝ) + 1)) := funext fun _ => by ring
      rw [heq_f]
      simpa using (tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0)))
    let φ_m : ℕ → PQForm n p s := fun m => mollifyForm (φs m) u
    have hφm_cd : ∀ m, ContDiff ℝ ∞ (φ_m m) := fun m => contDiff_mollifyForm (φs m) hu_lp
    have hmoll_supp_W : ∀ (m : ℕ) {h : Cn n → ℂ}, MemLp h 2 volume →
        (∀ᵐ z, z ∉ K → h z = 0) → ∀ z ∉ W, mollify (φs m) h z = 0 := by
      intro m h hh hsupp z hzW
      refine ((CConvexGromov.Paper.lem_18_23_8 h hh).1 (φs m)).2.2.2.2 K hsupp z fun y hy => ?_
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hdiv : ε_fn m ≤ δ₁ := le_trans (div_le_self (by positivity) hm1)
        (le_trans (min_le_right _ _) (half_le_self hδ₁.le))
      exact (hφs_r m).le.trans (hdiv.trans (hWdist z hzW y hy))
    have hφm_supp : ∀ m z, z ∉ W → φ_m m z = 0 := fun m z hzW => by
      apply FormFiber.ext
      intro I J
      exact hmoll_supp_W m (hu_lp I J)
        (by filter_upwards [hu_supp] with w hw hwn; dsimp only [PQForm.coeff, FormFiber.coeff]; rw [hw hwn]; simp)
        z hzW
    have hφm_ts : ∀ m, tsupport (φ_m m) ⊆ W := fun m =>
      closure_minimal (fun z hz => by_contra fun hzW => hz (hφm_supp m z hzW)) hWc.isClosed
    have hφm_cs : ∀ m, HasCompactSupport (φ_m m) := fun m =>
      HasCompactSupport.of_support_subset_isCompact hWc
        ((subset_tsupport _).trans (hφm_ts m))
    have hφm_ball : ∀ m, tsupport (φ_m m) ⊆ Metric.ball z₀ r := fun m =>
      (hφm_ts m).trans (hWV.trans hVB)
    have hM_eq : ∀ m z, MOp G κ z (φ_m m z) = M₁Op z (φ_m m z) := by
      intro m z
      by_cases hzW : z ∈ W
      · have hzV : z ∈ V := hWV hzW
        have hzB : z ∈ Metric.ball z₀ r := hVB hzV
        apply FormFiber.ext
        intro I J
        change FormFiber.coeff (MOp G κ z (φ_m m z)) I J =
          ∑ a : FormIdx n p s, M₁Mat (I, J) a z * FormFiber.coeff (φ_m m z) a.1 a.2
        rw [coeff_MOp]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [M₁Mat, hzB, ↓reduceIte, hχ₁_val z hzV, Complex.ofReal_one, one_mul]
      · rw [hφm_supp m z hzW]
        apply FormFiber.ext
        intro I J
        rw [coeff_MOp]
        simp [M₁Op]
    let M₁u : PQForm n p s := fun z => M₁Op z (u z)
    have hM₁u_ae : ∀ I J,
        PQForm.coeff (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) I J =ᵐ[volume]
          PQForm.coeff M₁u I J := by
      intro I J
      filter_upwards [hu_supp] with z hz
      by_cases hzK : z ∈ K
      · have hzV : z ∈ V := hKV hzK
        have hzB : z ∈ Metric.ball z₀ r := hVB hzV
        change FormFiber.coeff (if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) I J =
          FormFiber.coeff (M₁Op z (u z)) I J
        simp only [hzB, ↓reduceIte]
        rw [coeff_MOp]
        change _ = ∑ a : FormIdx n p s, M₁Mat (I, J) a z * FormFiber.coeff (u z) a.1 a.2
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [M₁Mat, hzB, ↓reduceIte, hχ₁_val z hzV, Complex.ofReal_one, one_mul]
      · have hu0 : u z = 0 := hz hzK
        change FormFiber.coeff (if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) I J =
          FormFiber.coeff (M₁Op z (u z)) I J
        rw [hu0]
        have hM0 : MOp G κ z (0 : FormFiber n p s) = 0 := by
          unfold MOp; rw [metricFlat_zero, smul_zero]
        have hM10 : M₁Op z 0 = 0 := by apply FormFiber.ext; intro I' J'; simp [M₁Op]
        split_ifs <;> simp [hM0, hM10]
    have hw_M₁u : HasWeakDbarGlobal M₁u F := hw_dbar.congr_ae_left hM₁u_ae
    let N_idx : ℕ := Fintype.card (FormIdx n p s)
    let N_1 : ℕ := Fintype.card (MultiIdx n (s + 1))
    let C_db : ℝ := (N_1 : ℝ) * ((s : ℝ) + 1) ^ 2
    let S_u : ℝ := ∑ a : FormIdx n p s, ∫ z, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2
    let S_F : ℝ := ∑ I : MultiIdx n p, ∑ J : MultiIdx n (s + 1), ∫ z, ‖PQForm.coeff F I J z‖ ^ 2
    let S_H : ℝ := ∑ I : MultiIdx n p, ∑ K' : MultiIdx n (s - 1), ∫ z, ‖PQForm.coeff H I K' z‖ ^ 2
    let K_comm : ℝ :=
      2 * (C_db * ((n : ℝ) * (N_idx : ℝ) ^ 2 * ((1 + CF) * Λ) ^ 2 * S_u)) + 2 * S_F
    have hK_comm_bd : ∀ m, (∫ z, ‖dbarCoord (fun w => MOp G κ w (φ_m m w)) z‖ ^ 2) ≤ K_comm := by
      intro m
      let comm_m : PQForm n p s := fun z => FormFiber.ofCoeff fun I J =>
        ∑ a : FormIdx n p s,
          (M₁Mat (I, J) a z * mollify (φs m) (PQForm.coeff u a.1 a.2) z -
            mollify (φs m) (fun x => M₁Mat (I, J) a x * PQForm.coeff u a.1 a.2 x) z)
      have hM₁u_coeff : ∀ I J z, PQForm.coeff M₁u I J z =
          ∑ a : FormIdx n p s, M₁Mat (I, J) a z * PQForm.coeff u a.1 a.2 z := fun _ _ _ => rfl
      have hmv_lp : ∀ I J a, MemLp (fun x => M₁Mat (I, J) a x * PQForm.coeff u a.1 a.2 x) 2 volume :=
        fun I J a => MemLp.of_le_mul (c := Ma) (hu_lp a.1 a.2)
          ((hM₁_prop (I, J) a).1.continuous.aestronglyMeasurable.mul
            (hu_lp a.1 a.2).aestronglyMeasurable)
          (ae_of_all _ fun y => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((hM₁_prop (I, J) a).2.2.1 y) (norm_nonneg _))
      have hm_sum : ∀ (I : MultiIdx n p) (J : MultiIdx n s) (z : Cn n),
          mollify (φs m) (PQForm.coeff M₁u I J) z =
            ∑ a : FormIdx n p s,
              mollify (φs m) (fun x => M₁Mat (I, J) a x * PQForm.coeff u a.1 a.2 x) z := by
        intro I J z
        simp_rw [mollify_eq_integral, hM₁u_coeff]
        have hi : ∀ a ∈ (Finset.univ : Finset (FormIdx n p s)),
            Integrable (fun y => (M₁Mat (I, J) a y * PQForm.coeff u a.1 a.2 y) *
              bumpAt (φs m) z y) volume := fun a _ =>
          (hmv_lp I J a).integrable_mul (memLp_two_of_continuous_hasCompactSupport
            (contDiff_bumpAt (φs m) z).continuous (hasCompactSupport_bumpAt (φs m) z))
        rw [← integral_finsetSum _ hi]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Finset.sum_mul]
      have hsplit_form : (fun w => MOp G κ w (φ_m m w)) =
          fun w => comm_m w + mollifyForm (φs m) M₁u w := by
        funext z
        rw [hM_eq m z]
        apply FormFiber.ext
        intro I J
        change (∑ a : FormIdx n p s, M₁Mat (I, J) a z * mollify (φs m) (PQForm.coeff u a.1 a.2) z) =
          PQForm.coeff comm_m I J z + mollify (φs m) (PQForm.coeff M₁u I J) z
        rw [hm_sum I J z]
        change _ = (∑ a : FormIdx n p s,
          (M₁Mat (I, J) a z * mollify (φs m) (PQForm.coeff u a.1 a.2) z -
            mollify (φs m) (fun x => M₁Mat (I, J) a x * PQForm.coeff u a.1 a.2 x) z)) +
          ∑ a : FormIdx n p s,
            mollify (φs m) (fun x => M₁Mat (I, J) a x * PQForm.coeff u a.1 a.2 x) z
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hcomm_cd : ContDiff ℝ ∞ comm_m := by
        have hpi : ContDiff ℝ ∞ (fun z IJ => (comm_m z).ofLp IJ) := by
          refine contDiff_pi.mpr fun ⟨I, J⟩ => ContDiff.sum fun a _ => ?_
          exact ((hM₁_prop (I, J) a).1.mul
            ((CConvexGromov.Paper.lem_18_23_8 _ (hu_lp a.1 a.2)).1 (φs m)).1).sub
            ((CConvexGromov.Paper.lem_18_23_8 _ (hmv_lp I J a)).1 (φs m)).1
        exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p s => ℂ)).symm.toContinuousLinearMap.restrictScalars
          ℝ).contDiff.comp hpi
      have hcomm_cs : HasCompactSupport comm_m := by
        refine HasCompactSupport.of_support_subset_isCompact
          (IsCompact.union hχ₁c hWc) fun z hz => ?_
        by_contra hzn
        apply hz
        have hnz1 : z ∉ tsupport χ₁ := fun h => hzn (Or.inl h)
        have hnzW : z ∉ W := fun h => hzn (Or.inr h)
        have hχ0 : χ₁ z = 0 := image_eq_zero_of_notMem_tsupport hnz1
        apply FormFiber.ext
        intro I J
        change (∑ a : FormIdx n p s,
          (M₁Mat (I, J) a z * mollify (φs m) (PQForm.coeff u a.1 a.2) z -
            mollify (φs m) (fun x => M₁Mat (I, J) a x * PQForm.coeff u a.1 a.2 x) z)) = 0
        refine Finset.sum_eq_zero fun a _ => ?_
        have hM10 : M₁Mat (I, J) a z = 0 := by simp [M₁Mat, hχ0]
        have hm0 : mollify (φs m) (fun x => M₁Mat (I, J) a x * PQForm.coeff u a.1 a.2 x) z = 0 := by
          refine hmoll_supp_W m (hmv_lp I J a) ?_ z hnzW
          filter_upwards [hu_supp] with w hw hwn
          dsimp only [PQForm.coeff, FormFiber.coeff]
          rw [hw hwn]
          simp
        rw [hM10, zero_mul, hm0, sub_zero]
      have hJM₁u_cd : ContDiff ℝ ∞ (mollifyForm (φs m) M₁u) :=
        contDiff_mollifyForm (φs m) hw_M₁u.1
      have hJM₁u_cs : HasCompactSupport (mollifyForm (φs m) M₁u) := by
        refine HasCompactSupport.of_support_subset_isCompact hWc fun z hz => ?_
        by_contra hnzW
        apply hz
        apply FormFiber.ext
        intro I J
        refine hmoll_supp_W m (hw_M₁u.1 I J) ?_ z hnzW
        filter_upwards [hu_supp] with w hw hwn
        have hu0 : u w = 0 := hw hwn
        change FormFiber.coeff (M₁Op w (u w)) I J = 0
        rw [hu0]
        simp [M₁Op]
      have hdb_split : ∀ z, dbarCoord (fun w => MOp G κ w (φ_m m w)) z =
          dbarCoord comm_m z + mollifyForm (φs m) F z := by
        intro z
        rw [hsplit_form, dbarCoord_add hcomm_cd hJM₁u_cd, dbarCoord_mollifyForm (φs m) hw_M₁u]
      have hdb_comm : (∫ z, ‖dbarCoord comm_m z‖ ^ 2) ≤
          C_db * ((n : ℝ) * (N_idx : ℝ) ^ 2 * ((1 + CF) * Λ) ^ 2 * S_u) := by
        have hiL : Integrable (fun z => ‖dbarCoord comm_m z‖ ^ 2) volume :=
          ((contDiff_dbarCoord hcomm_cd).continuous.norm.pow 2).integrable_of_hasCompactSupport
            (hasCompactSupport_norm_sq (hasCompactSupport_dbarCoord hcomm_cs))
        have hint_c : ∀ (k : Fin n) (I : MultiIdx n p) (J : MultiIdx n s),
            Integrable (fun z => ‖dzbar k (PQForm.coeff comm_m I J) z‖ ^ 2) volume :=
          fun k I J => integrable_norm_sq_dzbar (contDiff_coeff hcomm_cd I J)
            (hasCompactSupport_coeff hcomm_cs I J) k
        have hiR : Integrable (fun z => C_db * ∑ k : Fin n, ∑ I : MultiIdx n p,
            ∑ J : MultiIdx n s, ‖dzbar k (PQForm.coeff comm_m I J) z‖ ^ 2) volume :=
          (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun I _ =>
            integrable_finsetSum _ fun J _ => hint_c k I J).const_mul _
        have hsum_int : (∫ z, C_db * ∑ k : Fin n, ∑ I : MultiIdx n p,
            ∑ J : MultiIdx n s, ‖dzbar k (PQForm.coeff comm_m I J) z‖ ^ 2) =
            C_db * ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
              ∫ z, ‖dzbar k (PQForm.coeff comm_m I J) z‖ ^ 2 := by
          rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun I _ =>
            integrable_finsetSum _ fun J _ => hint_c k I J]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_c k I J]
          exact Finset.sum_congr rfl fun I _ => integral_finsetSum _ fun J _ => hint_c k I J
        have hnorm_le := (integral_mono hiL hiR (norm_sq_dbarCoord_le comm_m)).trans_eq hsum_int
        refine hnorm_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hterm_kIJ : ∀ (k : Fin n) (I : MultiIdx n p) (J : MultiIdx n s),
            (∫ z, ‖dzbar k (PQForm.coeff comm_m I J) z‖ ^ 2) ≤
              (N_idx : ℝ) * ((1 + CF) * Λ) ^ 2 * S_u := by
          intro k I J
          let f_a : FormIdx n p s → Cn n → ℂ := fun a z =>
            M₁Mat (I, J) a z * mollify (φs m) (PQForm.coeff u a.1 a.2) z -
              mollify (φs m) (fun x => M₁Mat (I, J) a x * PQForm.coeff u a.1 a.2 x) z
          have hf_cd : ∀ a : FormIdx n p s, ContDiff ℝ ∞ (f_a a) := fun a =>
            ((hM₁_prop (I, J) a).1.mul
              ((CConvexGromov.Paper.lem_18_23_8 _ (hu_lp a.1 a.2)).1 (φs m)).1).sub
              ((CConvexGromov.Paper.lem_18_23_8 _ (hmv_lp I J a)).1 (φs m)).1
          have hf_cs : ∀ a : FormIdx n p s, HasCompactSupport (f_a a) := fun a => by
            refine HasCompactSupport.of_support_subset_isCompact (IsCompact.union hχ₁c hWc) fun z hz => ?_
            by_contra hzn
            apply hz
            have hM10 : M₁Mat (I, J) a z = 0 := by
              simp [M₁Mat, image_eq_zero_of_notMem_tsupport fun h => hzn (Or.inl h)]
            have hm0 : mollify (φs m) (fun x => M₁Mat (I, J) a x * PQForm.coeff u a.1 a.2 x) z = 0 := by
              refine hmoll_supp_W m (hmv_lp I J a) ?_ z (fun h => hzn (Or.inr h))
              filter_upwards [hu_supp] with w hw hwn
              dsimp only [PQForm.coeff, FormFiber.coeff]
              rw [hw hwn]
              simp
            dsimp only [f_a]
            rw [hM10, zero_mul, hm0, sub_zero]
          have hdz_sum : ∀ z, dzbar k (PQForm.coeff comm_m I J) z =
              ∑ a : FormIdx n p s, dzbar k (f_a a) z := by
            intro z
            change dzbar k (fun w => ∑ a : FormIdx n p s, f_a a w) z = _
            exact dzbar_sum Finset.univ f_a (fun a _ => (hf_cd a).differentiable (by simp) z) k
          have hpt : ∀ z, ‖dzbar k (PQForm.coeff comm_m I J) z‖ ^ 2 ≤
              (N_idx : ℝ) * ∑ a : FormIdx n p s, ‖dzbar k (f_a a) z‖ ^ 2 := by
            intro z
            rw [hdz_sum z]
            refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
            simpa [N_idx] using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (FormIdx n p s)))
              (f := fun a => ‖dzbar k (f_a a) z‖))
          have hi_fa : ∀ a : FormIdx n p s,
              Integrable (fun z => ‖dzbar k (f_a a) z‖ ^ 2) volume :=
            fun a => integrable_norm_sq_dzbar (hf_cd a) (hf_cs a) k
          have hi_sum : Integrable (fun z => (N_idx : ℝ) * ∑ a : FormIdx n p s,
              ‖dzbar k (f_a a) z‖ ^ 2) volume :=
            (integrable_finsetSum _ fun a _ => hi_fa a).const_mul _
          have hsum_eq : (∫ z, (N_idx : ℝ) * ∑ a : FormIdx n p s, ‖dzbar k (f_a a) z‖ ^ 2) =
              (N_idx : ℝ) * ∑ a : FormIdx n p s, ∫ z, ‖dzbar k (f_a a) z‖ ^ 2 := by
            rw [integral_const_mul, integral_finsetSum _ fun a _ => hi_fa a]
          refine ((integral_mono (hint_c k I J) hi_sum hpt).trans_eq hsum_eq).trans
            ((mul_le_mul_of_nonneg_left (a := (N_idx : ℝ)) ?_ (Nat.cast_nonneg (α := ℝ) N_idx)).trans_eq
              (mul_assoc _ _ _).symm)
          have ha_bd : ∀ a : FormIdx n p s,
              (∫ z, ‖dzbar k (f_a a) z‖ ^ 2) ≤
                ((1 + CF) * Λ) ^ 2 * ∫ z, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2 := by
            intro a
            have hmem : MemLp (fun z => dzbar k (f_a a) z) 2 volume :=
              memLp_two_of_continuous_hasCompactSupport
                (continuousOn_univ.mp ((contDiffOn_univ.mpr (hf_cd a)).dzbar isOpen_univ k).continuousOn)
                (hasCompactSupport_dzbar (hf_cs a) k)
            have hcm := commutator_mollify_dzbar_bound (φs m) (hM₁_prop (I, J) a).1 hΛ
              (hM₁_prop (I, J) a).2.2.1 (hM₁_prop (I, J) a).2.2.2 (hu_lp a.1 a.2) k
            have hcf_le : ENNReal.ofReal ((1 + friedrichsConst (φs m)) * Λ) ≤
                ENNReal.ofReal ((1 + CF) * Λ) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith [hφs_CF m]) hΛ)
            have hcm' : eLpNorm (fun z => dzbar k (f_a a) z) 2 volume ≤
                ENNReal.ofReal ((1 + CF) * Λ * (eLpNorm (PQForm.coeff u a.1 a.2) 2 volume).toReal) := by
              refine (hcm.trans (mul_le_mul_of_nonneg_right hcf_le
                (zero_le : (0 : ENNReal) ≤ _))).trans_eq ?_
              have hne := (hu_lp a.1 a.2).eLpNorm_lt_top.ne
              rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) hΛ), ENNReal.ofReal_toReal hne]
            have hint_sq := integral_norm_sq_le_of_eLpNorm_le hmem
              (mul_nonneg (mul_nonneg (by linarith) hΛ) ENNReal.toReal_nonneg) hcm'
            refine hint_sq.trans_eq ?_
            rw [mul_pow, ← integral_norm_sq_eq_toReal_eLpNorm_sq (hu_lp a.1 a.2)]
          calc (∑ a : FormIdx n p s, ∫ z, ‖dzbar k (f_a a) z‖ ^ 2)
              ≤ ∑ a : FormIdx n p s, ((1 + CF) * Λ) ^ 2 * ∫ z, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2 :=
                Finset.sum_le_sum fun a _ => ha_bd a
            _ = ((1 + CF) * Λ) ^ 2 * S_u := (Finset.mul_sum _ _ _).symm
        calc (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
              ∫ z, ‖dzbar k (PQForm.coeff comm_m I J) z‖ ^ 2)
            ≤ ∑ _k : Fin n, ∑ _I : MultiIdx n p, ∑ _J : MultiIdx n s,
                ((N_idx : ℝ) * ((1 + CF) * Λ) ^ 2 * S_u) :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun I _ =>
                Finset.sum_le_sum fun J _ => hterm_kIJ k I J
          _ = (n : ℝ) * (N_idx : ℝ) ^ 2 * ((1 + CF) * Λ) ^ 2 * S_u := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [show (Fintype.card (MultiIdx n p) : ℝ) * ((Fintype.card (MultiIdx n s) : ℝ) *
                    ((N_idx : ℝ) * ((1 + CF) * Λ) ^ 2 * S_u)) =
                  (N_idx : ℝ) ^ 2 * ((1 + CF) * Λ) ^ 2 * S_u from by
                dsimp only [N_idx]; rw [Fintype.card_prod, Nat.cast_mul]; ring]
              ring
      have hdb_F : (∫ z, ‖mollifyForm (φs m) F z‖ ^ 2) ≤ S_F := by
        have hint_F : ∀ (I : MultiIdx n p) (J : MultiIdx n (s + 1)),
            Integrable (fun z => ‖mollify (φs m) (PQForm.coeff F I J) z‖ ^ 2) volume := by
          intro I J
          have hmem := ((CConvexGromov.Paper.lem_18_23_8 _ (hF_lp I J)).1 (φs m)).2.1
          simpa using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        have hpt_F : ∀ z, ‖mollifyForm (φs m) F z‖ ^ 2 =
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n (s + 1),
              ‖mollify (φs m) (PQForm.coeff F I J) z‖ ^ 2 := fun z => by
          rw [norm_sq_formFiber]; rfl
        simp_rw [hpt_F]
        rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_F I J]
        refine Finset.sum_le_sum fun I _ => ?_
        rw [integral_finsetSum _ fun J _ => hint_F I J]
        refine Finset.sum_le_sum fun J _ => ?_
        have hmem := ((CConvexGromov.Paper.lem_18_23_8 _ (hF_lp I J)).1 (φs m)).2.1
        have hle := ((CConvexGromov.Paper.lem_18_23_8 _ (hF_lp I J)).1 (φs m)).2.2.1
        have h1 := integral_norm_sq_le_of_eLpNorm_le hmem ENNReal.toReal_nonneg
          (hle.trans_eq (ENNReal.ofReal_toReal (hF_lp I J).eLpNorm_lt_top.ne).symm)
        rw [integral_norm_sq_eq_toReal_eLpNorm_sq (hF_lp I J)]
        exact h1
      have hi_c : Integrable (fun z => ‖dbarCoord comm_m z‖ ^ 2) volume :=
        ((contDiff_dbarCoord hcomm_cd).continuous.norm.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_norm_sq (hasCompactSupport_dbarCoord hcomm_cs))
      have hi_f : Integrable (fun z => ‖mollifyForm (φs m) F z‖ ^ 2) volume := by
        have hpt_F : ∀ z, ‖mollifyForm (φs m) F z‖ ^ 2 =
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n (s + 1),
              ‖mollify (φs m) (PQForm.coeff F I J) z‖ ^ 2 := fun z => by
          rw [norm_sq_formFiber]; rfl
        simp_rw [hpt_F]
        refine integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => ?_
        have hmem := ((CConvexGromov.Paper.lem_18_23_8 _ (hF_lp I J)).1 (φs m)).2.1
        simpa using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hi_L : Integrable (fun z => ‖dbarCoord (fun w => MOp G κ w (φ_m m w)) z‖ ^ 2) volume := by
        have hcd_M : ContDiff ℝ ∞ (fun w => MOp G κ w (φ_m m w)) :=
          (contDiff_apply_MOp hU hG hκ hκ_pos (hφm_cd m) (hφm_cs m)
            ((hφm_ball m).trans hrU)).1
        have hcs_M : HasCompactSupport (fun w => MOp G κ w (φ_m m w)) :=
          (contDiff_apply_MOp hU hG hκ hκ_pos (hφm_cd m) (hφm_cs m)
            ((hφm_ball m).trans hrU)).2.1
        exact ((contDiff_dbarCoord hcd_M).continuous.norm.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_norm_sq (hasCompactSupport_dbarCoord hcs_M))
      have hpt_add : ∀ z, ‖dbarCoord (fun w => MOp G κ w (φ_m m w)) z‖ ^ 2 ≤
          2 * ‖dbarCoord comm_m z‖ ^ 2 + 2 * ‖mollifyForm (φs m) F z‖ ^ 2 := fun z => by
        rw [hdb_split z]
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (dbarCoord comm_m z) (mollifyForm (φs m) F z)) 2
        nlinarith [sq_nonneg (‖dbarCoord comm_m z‖ - ‖mollifyForm (φs m) F z‖)]
      have hiR : Integrable (fun z => 2 * ‖dbarCoord comm_m z‖ ^ 2 +
          2 * ‖mollifyForm (φs m) F z‖ ^ 2) volume :=
        (hi_c.const_mul 2).add (hi_f.const_mul 2)
      have hm_le := (integral_mono hi_L hiR hpt_add).trans_eq (by
        rw [integral_add (hi_c.const_mul 2) (hi_f.const_mul 2), integral_const_mul,
          integral_const_mul])
      refine hm_le.trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left hdb_comm zero_le_two)
        (mul_le_mul_of_nonneg_left hdb_F zero_le_two)
    -- Uniform `L²` bounds on `vartheta0 (φ_m m)` and `φ_m m`
    have hK_vth_bd : ∀ m, (∫ z, ‖vartheta0 (φ_m m) z‖ ^ 2) ≤ S_H := by
      intro m
      rw [vartheta0_mollifyForm (φs m) hw_vth]
      have hint_H : ∀ (I : MultiIdx n p) (K' : MultiIdx n (s - 1)),
          Integrable (fun z => ‖mollify (φs m) (PQForm.coeff H I K') z‖ ^ 2) volume := by
        intro I K'
        have hmem := ((CConvexGromov.Paper.lem_18_23_8 _ (hH_lp I K')).1 (φs m)).2.1
        simpa using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hpt_H : ∀ z, ‖mollifyForm (φs m) H z‖ ^ 2 =
          ∑ I : MultiIdx n p, ∑ K' : MultiIdx n (s - 1),
            ‖mollify (φs m) (PQForm.coeff H I K') z‖ ^ 2 := fun z => by
        rw [norm_sq_formFiber]; rfl
      simp_rw [hpt_H]
      rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun K' _ => hint_H I K']
      refine Finset.sum_le_sum fun I _ => ?_
      rw [integral_finsetSum _ fun K' _ => hint_H I K']
      refine Finset.sum_le_sum fun K' _ => ?_
      have hmem := ((CConvexGromov.Paper.lem_18_23_8 _ (hH_lp I K')).1 (φs m)).2.1
      have hle := ((CConvexGromov.Paper.lem_18_23_8 _ (hH_lp I K')).1 (φs m)).2.2.1
      have h1 := integral_norm_sq_le_of_eLpNorm_le hmem ENNReal.toReal_nonneg
        (hle.trans_eq (ENNReal.ofReal_toReal (hH_lp I K').eLpNorm_lt_top.ne).symm)
      rw [integral_norm_sq_eq_toReal_eLpNorm_sq (hH_lp I K')]
      exact h1
    have hK_u_bd : ∀ m, (∫ z, ‖φ_m m z‖ ^ 2) ≤ S_u := by
      intro m
      have hint_u : ∀ (I : MultiIdx n p) (J : MultiIdx n s),
          Integrable (fun z => ‖mollify (φs m) (PQForm.coeff u I J) z‖ ^ 2) volume := by
        intro I J
        have hmem := ((CConvexGromov.Paper.lem_18_23_8 _ (hu_lp I J)).1 (φs m)).2.1
        simpa using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hpt_u : ∀ z, ‖φ_m m z‖ ^ 2 =
          ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
            ‖mollify (φs m) (PQForm.coeff u I J) z‖ ^ 2 := fun z => by
        rw [norm_sq_formFiber]; rfl
      simp_rw [hpt_u]
      rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_u I J]
      have hinner : ∀ I : MultiIdx n p,
          (∫ z, ∑ J : MultiIdx n s, ‖mollify (φs m) (PQForm.coeff u I J) z‖ ^ 2) =
            ∑ J : MultiIdx n s, ∫ z, ‖mollify (φs m) (PQForm.coeff u I J) z‖ ^ 2 :=
        fun I => integral_finsetSum _ fun J _ => hint_u I J
      simp_rw [hinner]
      have hsum_eq : (∑ a : FormIdx n p s,
          ∫ z, ‖mollify (φs m) (PQForm.coeff u a.1 a.2) z‖ ^ 2) =
          ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
            ∫ z, ‖mollify (φs m) (PQForm.coeff u I J) z‖ ^ 2 :=
        Fintype.sum_prod_type _
      rw [← hsum_eq]
      refine Finset.sum_le_sum fun a _ => ?_
      have hmem := ((CConvexGromov.Paper.lem_18_23_8 _ (hu_lp a.1 a.2)).1 (φs m)).2.1
      have hle := ((CConvexGromov.Paper.lem_18_23_8 _ (hu_lp a.1 a.2)).1 (φs m)).2.2.1
      have h1 := integral_norm_sq_le_of_eLpNorm_le hmem ENNReal.toReal_nonneg
        (hle.trans_eq (ENNReal.ofReal_toReal (hu_lp a.1 a.2).eLpNorm_lt_top.ne).symm)
      rw [integral_norm_sq_eq_toReal_eLpNorm_sq (hu_lp a.1 a.2)]
      exact h1
    let K_grad : ℝ := C * (K_comm + S_H + S_u)
    have hK_grad_nn : 0 ≤ K_grad := by positivity
    have hgrad_bd : ∀ (m : ℕ) (I : MultiIdx n p) (J : MultiIdx n s) (k : Fin n),
        (∫ z, ‖fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Cn.e k)‖ ^ 2) ≤ 4 * K_grad ∧
        (∫ z, ‖fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Complex.I • Cn.e k)‖ ^ 2) ≤ 4 * K_grad := by
      intro m I J k
      have hg := hGarding (φ_m m) (hφm_cd m) (hφm_cs m) (hφm_ball m)
      have hg' : (∑ k' : Fin n, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n s,
          ∫ z, ‖dzbar k' (PQForm.coeff (φ_m m) I' J') z‖ ^ 2) ≤ K_grad :=
        hg.trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (hK_comm_bd m) (hK_vth_bd m)) (hK_u_bd m)) hC.le)
      have hIJ_dz : (∑ k' : Fin n, ∫ z, ‖dzbar k' (PQForm.coeff (φ_m m) I J) z‖ ^ 2) ≤ K_grad := by
        have h1 : (∑ k' : Fin n, ∫ z, ‖dzbar k' (PQForm.coeff (φ_m m) I J) z‖ ^ 2) ≤
            ∑ k' : Fin n, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n s,
              ∫ z, ‖dzbar k' (PQForm.coeff (φ_m m) I' J') z‖ ^ 2 := by
          refine Finset.sum_le_sum fun k' _ => ?_
          have hin : (∫ z, ‖dzbar k' (PQForm.coeff (φ_m m) I J) z‖ ^ 2) ≤
              ∑ J' : MultiIdx n s, ∫ z, ‖dzbar k' (PQForm.coeff (φ_m m) I J') z‖ ^ 2 :=
            Finset.single_le_sum (s := Finset.univ)
              (f := fun J' : MultiIdx n s => ∫ z, ‖dzbar k' (PQForm.coeff (φ_m m) I J') z‖ ^ 2)
              (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ J)
          exact hin.trans (Finset.single_le_sum (s := Finset.univ)
            (f := fun I' : MultiIdx n p =>
              ∑ J' : MultiIdx n s, ∫ z, ‖dzbar k' (PQForm.coeff (φ_m m) I' J') z‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
            (Finset.mem_univ I))
        exact h1.trans hg'
      have hfd := sum_norm_sq_coord_fderiv_eq_four_sum_dzbar (contDiff_coeff (hφm_cd m) I J)
        (hasCompactSupport_coeff (hφm_cs m) I J)
      have hsum_fd : (∑ k' : Fin n, ((∫ z, ‖fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Cn.e k')‖ ^ 2) +
          ∫ z, ‖fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Complex.I • Cn.e k')‖ ^ 2)) ≤ 4 * K_grad := by
        rw [hfd]
        linarith
      have hpair : (∫ z, ‖fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Cn.e k)‖ ^ 2) +
          (∫ z, ‖fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Complex.I • Cn.e k)‖ ^ 2) ≤ 4 * K_grad :=
        (Finset.single_le_sum (s := Finset.univ)
          (f := fun k' : Fin n =>
            (∫ z, ‖fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Cn.e k')‖ ^ 2) +
              ∫ z, ‖fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Complex.I • Cn.e k')‖ ^ 2)
          (fun _ _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _)
            (integral_nonneg fun _ => sq_nonneg _)) (Finset.mem_univ k)).trans hsum_fd
      have hi_nn1 : 0 ≤ ∫ z, ‖fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Cn.e k)‖ ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hi_nn2 : 0 ≤ ∫ z, ‖fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Complex.I • Cn.e k)‖ ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      exact ⟨by linarith, by linarith⟩
    -- Closedness of weak derivatives in `L²` (`lem_18_23_23.2.2.2.2.1`)
    intro w I J
    refine hasWeakDeriv_of_basis_dirs (hu_lp I J) ?_ ?_ w
    · intro k
      have hlim : Tendsto (fun m => eLpNorm (fun z => PQForm.coeff (φ_m m) I J z -
          PQForm.coeff u I J z) 2 volume) atTop (𝓝 0) :=
        tendsto_mollify (hu_lp I J) φs hφs_lim
      have hwd : ∀ m, HasWeakDeriv (Cn.e k) (PQForm.coeff (φ_m m) I J)
          (fun z => fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Cn.e k)) := fun m =>
        hasWeakDeriv_of_contDiff ((contDiff_coeff (hφm_cd m) I J).of_le (by simp))
          (hasCompactSupport_coeff (hφm_cs m) I J) (Cn.e k)
      have hbd : ∀ m, eLpNorm (fun z => fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Cn.e k)) 2 volume ≤
          ENNReal.ofReal (Real.sqrt (4 * K_grad)) := fun m =>
        eLpNorm_two_le_ofReal_sqrt_of_integral_le (hwd m).2.1 (by positivity) (hgrad_bd m I J k).1
      obtain ⟨g, hg, _⟩ := (CConvexGromov.Paper.lem_18_23_23 (Cn.e k)).2.2.2.2.1
        (PQForm.coeff u I J) (fun m => PQForm.coeff (φ_m m) I J)
        (fun m z => fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Cn.e k))
        (Real.sqrt (4 * K_grad)) (hu_lp I J) hwd hbd hlim
      exact ⟨g, hg⟩
    · intro k
      have hlim : Tendsto (fun m => eLpNorm (fun z => PQForm.coeff (φ_m m) I J z -
          PQForm.coeff u I J z) 2 volume) atTop (𝓝 0) :=
        tendsto_mollify (hu_lp I J) φs hφs_lim
      have hwd : ∀ m, HasWeakDeriv (Complex.I • Cn.e k) (PQForm.coeff (φ_m m) I J)
          (fun z => fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Complex.I • Cn.e k)) := fun m =>
        hasWeakDeriv_of_contDiff ((contDiff_coeff (hφm_cd m) I J).of_le (by simp))
          (hasCompactSupport_coeff (hφm_cs m) I J) (Complex.I • Cn.e k)
      have hbd : ∀ m, eLpNorm (fun z => fderiv ℝ (PQForm.coeff (φ_m m) I J) z
          (Complex.I • Cn.e k)) 2 volume ≤ ENNReal.ofReal (Real.sqrt (4 * K_grad)) := fun m =>
        eLpNorm_two_le_ofReal_sqrt_of_integral_le (hwd m).2.1 (by positivity) (hgrad_bd m I J k).2
      obtain ⟨g, hg, _⟩ := (CConvexGromov.Paper.lem_18_23_23 (Complex.I • Cn.e k)).2.2.2.2.1
        (PQForm.coeff u I J) (fun m => PQForm.coeff (φ_m m) I J)
        (fun m z => fderiv ℝ (PQForm.coeff (φ_m m) I J) z (Complex.I • Cn.e k))
        (Real.sqrt (4 * K_grad)) (hu_lp I J) hwd hbd hlim
      exact ⟨g, hg⟩

open Classical in
/-- Transfer `HasWeakReg1` across smooth invertible matrix multiplication on a ball. -/
lemma hasWeakReg1_apply_MOp {U : Set (Cn n)} (hU : IsOpen U) {z₀ : Cn n} {r : ℝ}
    (hrU : Metric.ball z₀ r ⊆ U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {K : Set (Cn n)} (hK : IsCompact K) (hKr : K ⊆ Metric.ball z₀ r)
    {u : PQForm n p s} (hu_supp : ∀ z ∉ K, u z = 0) (hu_reg : HasWeakReg1 u) :
    HasWeakReg1 (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) := by
  classical
  obtain ⟨χ₁, V, Ma, Λ, hχ₁, hχ₁c, hχ₁B, hV, hKV, hVB, hχ₁_val, _hMa, _hΛ, hM₁_prop⟩ :=
    exists_cutoff_MMat hU Metric.isOpen_ball hrU hK hKr hG hκ hκ_pos (p := p) (q := s)
  intro w I J
  have hterm : ∀ a : FormIdx n p s, ∃ g : Cn n → ℂ, HasWeakDeriv w
      (fun z => (if z ∈ Metric.ball z₀ r then (χ₁ z : ℂ) * MMat G κ z (I, J) a else 0) *
        PQForm.coeff u a.1 a.2 z) g := by
    intro a
    obtain ⟨ga, hga⟩ := hu_reg w a.1 a.2
    let C0 : ℝ := max Ma Λ
    have hprop := hM₁_prop (I, J) a
    have hhw := (CConvexGromov.Paper.lem_18_23_23 w).2.2.2.2.2.1
      (fun z => if z ∈ Metric.ball z₀ r then (χ₁ z : ℂ) * MMat G κ z (I, J) a else 0)
      (PQForm.coeff u a.1 a.2) ga C0 hprop.1
      (fun z => (hprop.2.2.1 z).trans (le_max_left _ _))
      (fun z => (hprop.2.2.2 z).trans (le_max_right _ _)) hga
    exact ⟨_, hhw⟩
  choose ga hga using hterm
  have hsum : HasWeakDeriv w
      (fun z => ∑ a : FormIdx n p s,
        (if z ∈ Metric.ball z₀ r then (χ₁ z : ℂ) * MMat G κ z (I, J) a else 0) *
          PQForm.coeff u a.1 a.2 z)
      (fun z => ∑ a : FormIdx n p s, ga a z) :=
    CConvexGromov.Standard.Mkh.HasWeakDeriv.sum Finset.univ fun a _ => hga a
  have heq : (fun z => ∑ a : FormIdx n p s,
        (if z ∈ Metric.ball z₀ r then (χ₁ z : ℂ) * MMat G κ z (I, J) a else 0) *
          PQForm.coeff u a.1 a.2 z) =
      PQForm.coeff (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) I J := by
    funext z
    by_cases hzK : z ∈ K
    · have hzV : z ∈ V := hKV hzK
      have hzB : z ∈ Metric.ball z₀ r := hVB hzV
      change ∑ a : FormIdx n p s,
          (if z ∈ Metric.ball z₀ r then (χ₁ z : ℂ) * MMat G κ z (I, J) a else 0) *
            FormFiber.coeff (u z) a.1 a.2 =
          FormFiber.coeff (if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) I J
      simp only [hzB, ↓reduceIte, hχ₁_val z hzV, Complex.ofReal_one, one_mul]
      exact (coeff_MOp G κ z (u z) I J).symm
    · have hu0 : u z = 0 := hu_supp z hzK
      have hM0 : MOp G κ z (0 : FormFiber n p s) = 0 := by
        unfold MOp; rw [metricFlat_zero, smul_zero]
      dsimp only [PQForm.coeff, FormFiber.coeff]
      rw [hu0]
      split_ifs <;> simp [hM0]
  rw [← heq]
  exact ⟨_, hsum⟩

/-- **`H⁰ → H¹` regularity on a Gårding ball**: for any smooth `χ` compactly supported in `B(z₀, r)`,
both `χ • vtilde G κ v` and `χ • v` belong to `H¹(ℂⁿ)`. -/
theorem h1_ball_of_weak {U : Set (Cn n)} (hU : IsOpen U) {z₀ : Cn n} {r : ℝ}
    (hr : 0 < r) (hrU : Metric.ball z₀ r ⊆ U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {C : ℝ} (hC : 0 < C)
    (hGarding : ∀ φ : PQForm n p s,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r →
        (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2) ≤
          C * ((∫ z, ‖dbarCoord (fun w => MOp G κ w (φ w)) z‖ ^ 2) +
            (∫ z, ‖vartheta0 φ z‖ ^ 2) + (∫ z, ‖φ z‖ ^ 2)))
    {v : PQForm n p s} {f : PQForm n p (s + 1)} {h : PQForm n p (s - 1)}
    (hv : IsL2LocForm U v) (hf : IsL2LocForm U f) (hh : IsL2LocForm U h)
    (hw_db : IsWeakDbarOn U v f) (hw_vt : IsWeakVarthetaOn U G κ v h)
    {χ : Cn n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχB : tsupport χ ⊆ Metric.ball z₀ r) :
    HasWeakReg1 (fun z => (χ z : ℂ) • vtilde G κ v z) ∧
      HasWeakReg1 (fun z => (χ z : ℂ) • v z) := by
  classical
  have hχU : tsupport χ ⊆ U := hχB.trans hrU
  have hvt := isL2LocForm_vtilde hU hG hG_pos hκ hv
  let u : PQForm n p s := fun z => (χ z : ℂ) • vtilde G κ v z
  have hu_lp : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume :=
    fun I J => memLp_smul_cutoff_of_isL2LocForm hU hvt hχ hχc hχU I J
  have hu_supp : ∀ z ∉ tsupport χ, u z = 0 := fun z hz => by
    simp [u, image_eq_zero_of_notMem_tsupport hz]
  have hw_dbar_chi := hasWeakDbarGlobal_cut hU hv hf hw_db hχ hχc hχU
  have hw_vth_chi := hasWeakVartheta0Global_cut hU hG hG_pos hκ hv hh hw_vt hχ hχc hχU
  have hM_eq : (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) =
      fun z => (χ z : ℂ) • v z := by
    funext z
    by_cases hz : z ∈ Metric.ball z₀ r
    · have hzU : z ∈ U := hrU hz
      have hdet : IsUnit (G z).det := by
        have hd := (hG_pos z hzU).det_pos
        rw [Complex.lt_def] at hd
        exact (Complex.ne_zero_of_re_pos hd.1).isUnit
      simp only [hz, ↓reduceIte, u]
      rw [MOp_smul]
      congr 1
      exact MOp_apply_metricSharp hdet (hκ_pos z hzU).ne' (v z)
    · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hχB hm)
      simp [hz, hχ0]
  have hw_db_M : HasWeakDbarGlobal (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0)
      (cutDbarRHS χ v f) := by
    rw [hM_eq]
    exact hw_dbar_chi
  have hreg_u := step_garding_mollify hU hr hrU hG hκ hκ_pos hC hGarding hχc hχB
    hu_lp (Eventually.of_forall hu_supp) hw_dbar_chi.2.1 hw_vth_chi.2.1 hw_db_M hw_vth_chi
  have hreg_v := hasWeakReg1_apply_MOp hU hrU hG hκ hκ_pos hχc hχB hu_supp hreg_u
  rw [hM_eq] at hreg_v
  exact ⟨hreg_u, hreg_v⟩

end MollifyAndH1

section HigherOrderH

open MeasureTheory Filter Topology
open CConvexGromov.Standard.Mkh (HasWeakDeriv)
open scoped ContDiff ComplexConjugate

variable {n p q s : ℕ}

/-- Scalar `k`-th order `L²` Sobolev regularity `H^k(ℂⁿ)` defined recursively via `L²` weak
directional derivatives. -/
def HasWeakRegFn : ℕ → (Cn n → ℂ) → Prop
  | 0, f => MemLp f 2 volume
  | k + 1, f =>
      MemLp f 2 volume ∧ ∀ w : Cn n, ∃ g : Cn n → ℂ, HasWeakDeriv w f g ∧ HasWeakRegFn k g

/-- Directional `L²` weak derivative on `(p, q)`-forms (componentwise). -/
def WeakDerivForm (w : Cn n) (u g : PQForm n p q) : Prop :=
  ∀ (I : MultiIdx n p) (J : MultiIdx n q),
    HasWeakDeriv w (PQForm.coeff u I J) (PQForm.coeff g I J)

/-- Higher-order `L²` Sobolev regularity `H^k(ℂⁿ)` on `(p, q)`-forms (componentwise `H^k`). -/
def HasWeakReg (k : ℕ) (u : PQForm n p q) : Prop :=
  ∀ (I : MultiIdx n p) (J : MultiIdx n q), HasWeakRegFn k (PQForm.coeff u I J)

private lemma HasWeakRegFn.memLp {k : ℕ} {f : Cn n → ℂ} (hf : HasWeakRegFn k f) :
    MemLp f 2 volume := by
  cases k with
  | zero => exact hf
  | succ _ => exact hf.1

private lemma HasWeakRegFn.mono_succ {k : ℕ} {f : Cn n → ℂ} (hf : HasWeakRegFn (k + 1) f) :
    HasWeakRegFn k f := by
  induction k generalizing f with
  | zero => exact hf.1
  | succ k ih =>
    refine ⟨hf.1, fun w => ?_⟩
    obtain ⟨g, hwg, hg⟩ := hf.2 w
    exact ⟨g, hwg, ih hg⟩

private lemma HasWeakRegFn.mono {j k : ℕ} (hjk : j ≤ k) {f : Cn n → ℂ} (hf : HasWeakRegFn k f) :
    HasWeakRegFn j f := by
  induction hjk with
  | refl => exact hf
  | step _ ih => exact ih hf.mono_succ

private lemma HasWeakRegFn.congr_ae {k : ℕ} {f f' : Cn n → ℂ} (hae : f =ᵐ[volume] f')
    (hf : HasWeakRegFn k f) : HasWeakRegFn k f' := by
  induction k generalizing f f' with
  | zero => exact (hf : MemLp f 2 volume).ae_eq hae
  | succ k _ih =>
    refine ⟨hf.1.ae_eq hae, fun w => ?_⟩
    obtain ⟨g, hwg, hg⟩ := hf.2 w
    exact ⟨g, hwg.congr_ae hae (EventuallyEq.refl _ _), hg⟩

private lemma hasWeakRegFn_zero (k : ℕ) : HasWeakRegFn k (fun _ : Cn n => (0 : ℂ)) := by
  induction k with
  | zero => exact MemLp.zero
  | succ k ih =>
    exact ⟨MemLp.zero, fun w =>
      ⟨fun _ => 0, CConvexGromov.Standard.Mkh.hasWeakDeriv_zero w, ih⟩⟩

private lemma HasWeakRegFn.add {k : ℕ} {f₁ f₂ : Cn n → ℂ}
    (hf₁ : HasWeakRegFn k f₁) (hf₂ : HasWeakRegFn k f₂) :
    HasWeakRegFn k (fun z => f₁ z + f₂ z) := by
  induction k generalizing f₁ f₂ with
  | zero => exact MemLp.add hf₁ hf₂
  | succ k ih =>
    refine ⟨hf₁.1.add hf₂.1, fun w => ?_⟩
    obtain ⟨g₁, hg₁, hrg₁⟩ := hf₁.2 w
    obtain ⟨g₂, hg₂, hrg₂⟩ := hf₂.2 w
    exact ⟨fun z => g₁ z + g₂ z, hg₁.add hg₂, ih hrg₁ hrg₂⟩

private lemma HasWeakRegFn.const_mul {k : ℕ} (c : ℂ) {f : Cn n → ℂ}
    (hf : HasWeakRegFn k f) : HasWeakRegFn k (fun z => c * f z) := by
  induction k generalizing f with
  | zero => exact MemLp.const_mul hf c
  | succ k ih =>
    refine ⟨hf.1.const_mul c, fun w => ?_⟩
    obtain ⟨g, hg, hrg⟩ := hf.2 w
    exact ⟨fun z => c * g z, hg.const_mul c, ih hrg⟩

private lemma HasWeakRegFn.sub {k : ℕ} {f₁ f₂ : Cn n → ℂ}
    (hf₁ : HasWeakRegFn k f₁) (hf₂ : HasWeakRegFn k f₂) :
    HasWeakRegFn k (fun z => f₁ z - f₂ z) := by
  have h2 := hf₁.add (hf₂.const_mul (-1))
  simpa [sub_eq_add_neg] using h2

private lemma HasWeakRegFn.finset_sum {ι : Type*} (s : Finset ι) {k : ℕ}
    {f : ι → Cn n → ℂ} (hf : ∀ i ∈ s, HasWeakRegFn k (f i)) :
    HasWeakRegFn k (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeakRegFn_zero k
  | insert i s hi ih =>
    have hadd := (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using hadd

private lemma exists_norm_le_of_continuous_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {f : Cn n → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Cn n, ‖f z‖ ≤ C := by
  obtain ⟨M, hM⟩ := hfc.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ tsupport f
  · exact (hM z hz).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
    exact le_max_right _ _

private lemma contDiff_fderiv_apply_infty {a : Cn n → ℂ} (ha : ContDiff ℝ ∞ a) (w : Cn n) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ a z w) :=
  have ha' : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  ha'.clm_apply contDiff_const

private lemma HasWeakRegFn.mul_contDiff_hasCompactSupport {k : ℕ} {a : Cn n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) {f : Cn n → ℂ} (hf : HasWeakRegFn k f) :
    HasWeakRegFn k (fun z => a z * f z) := by
  induction k generalizing a f with
  | zero =>
    obtain ⟨Ma, _, hMa⟩ := exists_norm_le_of_continuous_hasCompactSupport ha.continuous hac
    exact MemLp.of_le_mul (c := Ma) hf
      (ha.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _))
  | succ k ih =>
    obtain ⟨Ma, _, hMa⟩ := exists_norm_le_of_continuous_hasCompactSupport ha.continuous hac
    obtain ⟨Λ, _, hΛ⟩ := exists_norm_le_of_continuous_hasCompactSupport
      (ha.continuous_fderiv (by simp)) (hac.fderiv ℝ)
    have hmem : MemLp (fun z => a z * f z) 2 volume :=
      MemLp.of_le_mul (c := Ma) hf.1
        (ha.continuous.aestronglyMeasurable.mul hf.1.aestronglyMeasurable)
        (ae_of_all _ fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _))
    refine ⟨hmem, fun w => ?_⟩
    obtain ⟨g, hwg, hgk⟩ := hf.2 w
    have hdw_cd : ContDiff ℝ ∞ (fun z => fderiv ℝ a z w) := contDiff_fderiv_apply_infty ha w
    have hdw_cs : HasCompactSupport (fun z => fderiv ℝ a z w) := hac.fderiv_apply ℝ w
    refine ⟨fun z => a z * g z + fderiv ℝ a z w * f z,
      hwg.mul_left ha hMa hΛ,
      (ih ha hac hgk).add (ih hdw_cd hdw_cs hf.mono_succ)⟩

private lemma contDiff_mul_contDiffOn {U : Set (Cn n)} (hU : IsOpen U)
    {a f : Cn n → ℂ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (haU : tsupport a ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun z => a z * f z) ∧ HasCompactSupport (fun z => a z * f z) := by
  have hts : tsupport (fun z => a z * f z) ⊆ tsupport a :=
    closure_mono fun z hz => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hz ⊢
      exact hz.1
  have hcs : HasCompactSupport (fun z => a z * f z) :=
    hac.isCompact.of_isClosed_subset (isClosed_tsupport _) hts
  have hcd : ContDiff ℝ ∞ (fun z => a z * f z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact ha.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hz))
    · have hz_ts : z ∈ (tsupport a)ᶜ := fun hm => hz (haU hm)
      have h_open : IsOpen (tsupport a)ᶜ := (isClosed_tsupport a).isOpen_compl
      have h_ev : (fun y => a y * f y) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [h_open.mem_nhds hz_ts] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h_ev
  exact ⟨hcd, hcs⟩

private lemma hasWeakRegFn_of_contDiff_hasCompactSupport (k : ℕ) {f : Cn n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) : HasWeakRegFn k f := by
  induction k generalizing f with
  | zero =>
    exact CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport hf.continuous hfc
  | succ k ih =>
    refine ⟨CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport hf.continuous hfc,
      fun w => ?_⟩
    refine ⟨fun z => fderiv ℝ f z w,
      CConvexGromov.Standard.Mkh.hasWeakDeriv_of_contDiff (hf.of_le (by simp)) hfc w,
      ih (contDiff_fderiv_apply_infty hf w) (hfc.fderiv_apply ℝ w)⟩

private lemma tsupport_dz_subset (k : Fin n) (g : Cn n → ℂ) :
    tsupport (dz k g) ⊆ tsupport g := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport g)
  by_contra hzg
  apply hz
  have hf0 : fderiv ℝ g z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hzg (tsupport_fderiv_subset ℝ hm))
  simp [dz, dzDir, hf0]

private lemma tsupport_dzbar_subset (k : Fin n) (g : Cn n → ℂ) :
    tsupport (dzbar k g) ⊆ tsupport g := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport g)
  by_contra hzg
  apply hz
  have hf0 : fderiv ℝ g z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hzg (tsupport_fderiv_subset ℝ hm))
  simp [dzbar, dzbarDir, hf0]

private lemma hasWeakReg1_iff_hasWeakReg_one {u : PQForm n p q} :
    HasWeakReg 1 u ↔ HasWeakReg1 u := by
  constructor
  · intro hu w I J
    obtain ⟨g, hwg, _⟩ := (hu I J).2 w
    exact ⟨g, hwg⟩
  · intro hu I J
    refine ⟨(hu 0 I J).choose_spec.memLp_left, fun w => ?_⟩
    obtain ⟨g, hwg⟩ := hu w I J
    exact ⟨g, hwg, hwg.memLp_right⟩

private lemma HasWeakReg.memLp {k : ℕ} {u : PQForm n p q} (hu : HasWeakReg k u)
    (I : MultiIdx n p) (J : MultiIdx n q) : MemLp (PQForm.coeff u I J) 2 volume :=
  (hu I J).memLp

private lemma HasWeakReg.mono_succ {k : ℕ} {u : PQForm n p q} (hu : HasWeakReg (k + 1) u) :
    HasWeakReg k u :=
  fun I J => (hu I J).mono_succ

private lemma HasWeakReg.sub {k : ℕ} {u₁ u₂ : PQForm n p q}
    (hu₁ : HasWeakReg k u₁) (hu₂ : HasWeakReg k u₂) :
    HasWeakReg k (fun z => u₁ z - u₂ z) := by
  intro I J
  have heq : PQForm.coeff (fun z => u₁ z - u₂ z) I J =
      fun z => PQForm.coeff u₁ I J z - PQForm.coeff u₂ I J z := by
    funext z; rfl
  rw [heq]
  exact (hu₁ I J).sub (hu₂ I J)

private lemma isL2LocForm_of_contDiffOn {U : Set (Cn n)} (hU : IsOpen U) {f : PQForm n p q}
    (hf : ContDiffOn ℝ ∞ f U) : IsL2LocForm U f := by
  refine ⟨hf.continuousOn.aestronglyMeasurable hU.measurableSet, fun K hK hKU => ?_⟩
  exact ((hf.continuousOn.norm.pow 2).mono hKU).integrableOn_compact hK

private noncomputable def fderivForm (w : Cn n) (φ : PQForm n p q) : PQForm n p q :=
  fun z => FormFiber.ofCoeff fun I J => fderiv ℝ (PQForm.coeff φ I J) z w

private lemma coeff_fderivForm (w : Cn n) (φ : PQForm n p q) (I : MultiIdx n p)
    (J : MultiIdx n q) (z : Cn n) :
    PQForm.coeff (fderivForm w φ) I J z = fderiv ℝ (PQForm.coeff φ I J) z w := by
  change FormFiber.coeff (FormFiber.ofCoeff fun I' J' => fderiv ℝ (PQForm.coeff φ I' J') z w) I J = _
  rw [FormFiber.coeff_ofCoeff]

private lemma contDiff_fderivForm (w : Cn n) {φ : PQForm n p q} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fderivForm w φ) := by
  rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
  intro I J
  rw [contDiffOn_univ]
  have hcoeff : PQForm.coeff (fderivForm w φ) I J =
      fun z => fderiv ℝ (PQForm.coeff φ I J) z w := by
    funext z; exact coeff_fderivForm w φ I J z
  rw [hcoeff]
  exact contDiff_fderiv_apply_infty (contDiff_coeff hφ I J) w

private lemma hasCompactSupport_fderivForm (w : Cn n) {φ : PQForm n p q}
    (hφc : HasCompactSupport φ) : HasCompactSupport (fderivForm w φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun z hz => ?_
  by_contra hzn
  apply hz
  apply FormFiber.ext
  intro I J
  rw [show FormFiber.coeff (fderivForm w φ z) I J = PQForm.coeff (fderivForm w φ) I J z from rfl,
    coeff_fderivForm]
  have hts : tsupport (PQForm.coeff φ I J) ⊆ tsupport φ :=
    closure_mono fun y hy => by
      intro h0
      apply hy
      change FormFiber.coeff (φ y) I J = 0
      rw [h0]
      simp
  have hf0 : fderiv ℝ (PQForm.coeff φ I J) z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm => hzn (hts (tsupport_fderiv_subset ℝ hm))
  simp [hf0]

private lemma dzbar_fderiv (k : Fin n) {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (w x : Cn n) :
    dzbar k (fun y => fderiv ℝ f y w) x = fderiv ℝ (dzbar k f) x w := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hdf : ∀ v : Cn n, Differentiable ℝ (fun y => fderiv ℝ f y v) := fun v =>
    ((contDiff_fderiv_apply_infty hf v).differentiable (by simp))
  have hexp : fderiv ℝ (dzbar k f) x w =
      (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ f y (Cn.e k)) x w +
        Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • Cn.e k)) x w) := by
    have hd1 := (hdf (Cn.e k) x).hasFDerivAt
    have hd2 := (hdf (Complex.I • Cn.e k) x).hasFDerivAt
    have hcomb := (hd1.add (hd2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
    have hdz_eq : dzbar k f = fun y => (1 / 2 : ℂ) *
        (fderiv ℝ f y (Cn.e k) + Complex.I * fderiv ℝ f y (Complex.I • Cn.e k)) := rfl
    rw [hdz_eq]
    have hval := congrArg (fun L : Cn n →L[ℝ] ℂ => L w) hcomb.fderiv
    simpa [mul_add] using hval
  rw [hexp]
  unfold dzbar dzbarDir
  rw [CConvexGromov.fderiv_swap hf2 x w (Cn.e k),
    CConvexGromov.fderiv_swap hf2 x w (Complex.I • Cn.e k)]

private lemma contDiff_dbarCoordPred {φ : PQForm n p (q - 1)} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dbarCoordPred (q := q) φ) := by
  rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
  intro I J
  rw [contDiffOn_univ]
  have hce : PQForm.coeff (dbarCoordPred (q := q) φ) I J = fun z =>
      koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2)) z := rfl
  rw [hce]
  refine contDiff_const.mul (ContDiff.sum fun k _ => ?_)
  exact contDiff_const.mul
    (contDiffOn_univ.mp ((contDiffOn_univ.mpr (contDiff_coeff hφ I
      (MultiIdx.erasePred J k.1 k.2))).dzbar isOpen_univ k.1))

private lemma hasCompactSupport_dbarCoordPred {φ : PQForm n p (q - 1)}
    (hφc : HasCompactSupport φ) : HasCompactSupport (dbarCoordPred (q := q) φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun z hz => ?_
  by_contra hzn
  apply hz
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (dbarCoordPred (q := q) φ) I J z = 0
  have hdz0 : ∀ k ∈ J.1.attach,
      dzbar k.1 (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2)) z = 0 := fun k _ => by
    have hts : tsupport (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2)) ⊆ tsupport φ :=
      closure_mono fun y hy => by
        intro h0
        apply hy
        change FormFiber.coeff (φ y) I (MultiIdx.erasePred J k.1 k.2) = 0
        rw [h0]; simp
    have hnf : z ∉ tsupport (dzbar k.1 (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2))) :=
      fun hm => hzn (hts (tsupport_dzbar_subset k.1 _ hm))
    exact image_eq_zero_of_notMem_tsupport hnf
  change koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2)) z = 0
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk => by rw [hdz0 k hk, mul_zero])

private lemma dbarCoordPred_fderivForm (w : Cn n) {φ : PQForm n p (q - 1)}
    (hφ : ContDiff ℝ ∞ φ) :
    dbarCoordPred (q := q) (fderivForm w φ) = fderivForm w (dbarCoordPred (q := q) φ) := by
  funext z
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (dbarCoordPred (q := q) (fderivForm w φ)) I J z =
    PQForm.coeff (fderivForm w (dbarCoordPred (q := q) φ)) I J z
  rw [coeff_fderivForm]
  have hdiff : ∀ k ∈ J.1.attach, DifferentiableAt ℝ
      (fun y => wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2)) y) z := fun k _ => by
    have hcd := (contDiffOn_univ.mp ((contDiffOn_univ.mpr (contDiff_coeff hφ I
      (MultiIdx.erasePred J k.1 k.2))).dzbar isOpen_univ k.1)).differentiable (by simp) z
    exact hcd.const_mul _
  have hsum_d : DifferentiableAt ℝ
      (fun y => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2)) y) z :=
    DifferentiableAt.fun_sum hdiff
  have hd_eq : PQForm.coeff (dbarCoordPred (q := q) φ) I J =
      fun y => koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2)) y := rfl
  rw [hd_eq, CConvexGromov.fderiv_const_mul_apply _ hsum_d w, fderiv_fun_sum hdiff]
  change koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff (fderivForm w φ) I (MultiIdx.erasePred J k.1 k.2)) z =
    koszulSign p * (∑ k ∈ J.1.attach,
      fderiv ℝ (fun y => wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2)) y) z) w
  rw [sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdz_diff : DifferentiableAt ℝ
      (dzbar k.1 (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2))) z :=
    (contDiffOn_univ.mp ((contDiffOn_univ.mpr (contDiff_coeff hφ I
      (MultiIdx.erasePred J k.1 k.2))).dzbar isOpen_univ k.1)).differentiable (by simp) z
  rw [CConvexGromov.fderiv_const_mul_apply _ hdz_diff w,
    ← dzbar_fderiv k.1 (contDiff_coeff hφ I (MultiIdx.erasePred J k.1 k.2)) w z]
  have hcf_eq : PQForm.coeff (fderivForm w φ) I (MultiIdx.erasePred J k.1 k.2) =
      fun y => fderiv ℝ (PQForm.coeff φ I (MultiIdx.erasePred J k.1 k.2)) y w := by
    funext y; exact coeff_fderivForm w φ I (MultiIdx.erasePred J k.1 k.2) y
  rw [hcf_eq]

private lemma hasWeakDbarGlobal_sub' {u₁ u₂ : PQForm n p q}
    {F₁ F₂ : PQForm n p (q + 1)}
    (h₁ : HasWeakDbarGlobal u₁ F₁) (h₂ : HasWeakDbarGlobal u₂ F₂) :
    HasWeakDbarGlobal (fun z => u₁ z - u₂ z) (fun z => F₁ z - F₂ z) := by
  refine ⟨fun I J => ?_, fun I J => ?_, fun I J ψ hψ hψc => ?_⟩
  · change MemLp (fun z => PQForm.coeff u₁ I J z - PQForm.coeff u₂ I J z) 2 volume
    exact (h₁.1 I J).sub (h₂.1 I J)
  · change MemLp (fun z => PQForm.coeff F₁ I J z - PQForm.coeff F₂ I J z) 2 volume
    exact (h₁.2.1 I J).sub (h₂.2.1 I J)
  · have hψ2 : MemLp ψ 2 volume :=
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport hψ.continuous hψc
    have hdψ : ∀ k : Fin n, MemLp (dzbar k ψ) 2 volume := fun k =>
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        (contDiffOn_univ.mp ((contDiffOn_univ.mpr hψ).dzbar isOpen_univ k)).continuous
        (hasCompactSupport_dzbar hψc k)
    have hiF1 : Integrable (fun z => PQForm.coeff F₁ I J z * ψ z) volume :=
      (h₁.2.1 I J).integrable_mul hψ2
    have hiF2 : Integrable (fun z => PQForm.coeff F₂ I J z * ψ z) volume :=
      (h₂.2.1 I J).integrable_mul hψ2
    have hL : (∫ z, PQForm.coeff (fun z => F₁ z - F₂ z) I J z * ψ z) =
        (∫ z, PQForm.coeff F₁ I J z * ψ z) - ∫ z, PQForm.coeff F₂ I J z * ψ z := by
      rw [← integral_sub hiF1 hiF2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change (PQForm.coeff F₁ I J z - PQForm.coeff F₂ I J z) * ψ z = _
      ring
    have hR : ∀ k ∈ J.1.attach,
        (∫ z, PQForm.coeff (fun z => u₁ z - u₂ z) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
          (∫ z, PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) -
            ∫ z, PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := fun k _ => by
      have hiu1 : Integrable (fun z =>
          PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) volume :=
        (h₁.1 I (MultiIdx.erase J k.1 k.2)).integrable_mul (hdψ k.1)
      have hiu2 : Integrable (fun z =>
          PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) volume :=
        (h₂.1 I (MultiIdx.erase J k.1 k.2)).integrable_mul (hdψ k.1)
      rw [← integral_sub hiu1 hiu2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change (PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z -
        PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z) * dzbar k.1 ψ z = _
      ring
    rw [hL, h₁.2.2 I J ψ hψ hψc, h₂.2.2 I J ψ hψ hψc]
    have hsum_sub :
        (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ z, PQForm.coeff (fun z => u₁ z - u₂ z) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ z, PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) -
        (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ z, PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hR k hk, mul_sub]
    rw [hsum_sub]
    ring

private lemma exists_hasWeakDbarGlobal_of_hasWeakReg_succ {j : ℕ} {u : PQForm n p s}
    (hu : HasWeakReg (j + 1) u) :
    ∃ F : PQForm n p (s + 1), HasWeakDbarGlobal u F ∧ HasWeakReg j F := by
  classical
  have hre : ∀ (I : MultiIdx n p) (J' : MultiIdx n s) (k : Fin n),
      ∃ g : Cn n → ℂ, HasWeakDeriv (Cn.e k) (PQForm.coeff u I J') g ∧ HasWeakRegFn j g :=
    fun I J' k => (hu I J').2 (Cn.e k)
  have him : ∀ (I : MultiIdx n p) (J' : MultiIdx n s) (k : Fin n),
      ∃ g : Cn n → ℂ, HasWeakDeriv (Complex.I • Cn.e k) (PQForm.coeff u I J') g ∧
        HasWeakRegFn j g :=
    fun I J' k => (hu I J').2 (Complex.I • Cn.e k)
  let gre : MultiIdx n p → MultiIdx n s → Fin n → Cn n → ℂ :=
    fun I J' k => (hre I J' k).choose
  let gim : MultiIdx n p → MultiIdx n s → Fin n → Cn n → ℂ :=
    fun I J' k => (him I J' k).choose
  have hgre_spec : ∀ I J' k, HasWeakDeriv (Cn.e k) (PQForm.coeff u I J') (gre I J' k) ∧
      HasWeakRegFn j (gre I J' k) := fun I J' k => (hre I J' k).choose_spec
  have hgim_spec : ∀ I J' k,
      HasWeakDeriv (Complex.I • Cn.e k) (PQForm.coeff u I J') (gim I J' k) ∧
        HasWeakRegFn j (gim I J' k) := fun I J' k => (him I J' k).choose_spec
  let dzbarW : Fin n → MultiIdx n p → MultiIdx n s → Cn n → ℂ := fun k I J' z =>
    (1 / 2 : ℂ) * (gre I J' k z + Complex.I * gim I J' k z)
  let F : PQForm n p (s + 1) := fun z => FormFiber.ofCoeff fun I J =>
    koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      dzbarW k.1 I (MultiIdx.erase J k.1 k.2) z
  have hdz_reg : ∀ k I J', HasWeakRegFn j (dzbarW k I J') := fun k I J' =>
    ((hgre_spec I J' k).2.add ((hgim_spec I J' k).2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hF_reg : HasWeakReg j F := by
    intro I J
    have hcoeff : PQForm.coeff F I J = fun z =>
        koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          dzbarW k.1 I (MultiIdx.erase J k.1 k.2) z := by
      funext z; rfl
    rw [hcoeff]
    refine HasWeakRegFn.const_mul _ (HasWeakRegFn.finset_sum _ fun k _ => ?_)
    exact (hdz_reg k.1 I (MultiIdx.erase J k.1 k.2)).const_mul _
  refine ⟨F, ⟨fun I J' => hu.memLp I J', fun I J => hF_reg.memLp I J, fun I J ψ hψ hψc => ?_⟩,
    hF_reg⟩
  have hψ2 : MemLp ψ 2 volume :=
    CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport hψ.continuous hψc
  have hdz_ibp : ∀ (k : Fin n) (J' : MultiIdx n s),
      (∫ z, dzbarW k I J' z * ψ z) = -∫ z, PQForm.coeff u I J' z * dzbar k ψ z := by
    intro k J'
    have h1 := (hgre_spec I J' k).1.2.2 ψ hψ hψc
    have h2 := (hgim_spec I J' k).1.2.2 ψ hψ hψc
    have hi1 : Integrable (fun z => gre I J' k z * ψ z) volume :=
      (hgre_spec I J' k).1.2.1.integrable_mul hψ2
    have hi2 : Integrable (fun z => (Complex.I * gim I J' k z) * ψ z) volume :=
      ((hgim_spec I J' k).1.2.1.const_mul Complex.I).integrable_mul hψ2
    have hm1 : MemLp (fun z => fderiv ℝ ψ z (Cn.e k)) 2 volume :=
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hψc.fderiv_apply ℝ _)
    have hm2 : MemLp (fun z => fderiv ℝ ψ z (Complex.I • Cn.e k)) 2 volume :=
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hψc.fderiv_apply ℝ _)
    have hj1 : Integrable (fun z => PQForm.coeff u I J' z * fderiv ℝ ψ z (Cn.e k)) volume :=
      (hu.memLp I J').integrable_mul hm1
    have hj2 : Integrable (fun z =>
        Complex.I * (PQForm.coeff u I J' z * fderiv ℝ ψ z (Complex.I • Cn.e k))) volume :=
      (((hu.memLp I J').integrable_mul hm2).const_mul Complex.I)
    have hL : (∫ z, dzbarW k I J' z * ψ z) = (1 / 2 : ℂ) *
        ((∫ z, gre I J' k z * ψ z) + Complex.I * ∫ z, gim I J' k z * ψ z) := by
      trans (1 / 2 : ℂ) * ∫ z, (gre I J' k z * ψ z + (Complex.I * gim I J' k z) * ψ z)
      · rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [dzbarW]; ring
      · have hi2' : (∫ z, (Complex.I * gim I J' k z) * ψ z) =
            Complex.I * ∫ z, gim I J' k z * ψ z := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z => by ring)
        rw [integral_add hi1 hi2, hi2']
    have hR : (∫ z, PQForm.coeff u I J' z * dzbar k ψ z) = (1 / 2 : ℂ) *
        ((∫ z, PQForm.coeff u I J' z * fderiv ℝ ψ z (Cn.e k)) +
          Complex.I * ∫ z, PQForm.coeff u I J' z * fderiv ℝ ψ z (Complex.I • Cn.e k)) := by
      trans (1 / 2 : ℂ) * ∫ z, (PQForm.coeff u I J' z * fderiv ℝ ψ z (Cn.e k) +
          Complex.I * (PQForm.coeff u I J' z * fderiv ℝ ψ z (Complex.I • Cn.e k)))
      · rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [dzbar, dzbarDir]; ring
      · rw [integral_add hj1 hj2, integral_const_mul]
    rw [hL, hR, h1, h2]
    ring
  have hi_term : ∀ k ∈ J.1.attach, Integrable (fun z => wedgeSign J.1 k.1 *
      (dzbarW k.1 I (MultiIdx.erase J k.1 k.2) z * ψ z)) volume := fun k _ =>
    (((hdz_reg k.1 I (MultiIdx.erase J k.1 k.2)).memLp.integrable_mul hψ2).const_mul _)
  trans (koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      ∫ z, dzbarW k.1 I (MultiIdx.erase J k.1 k.2) z * ψ z)
  · trans koszulSign p * ∫ z, ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        (dzbarW k.1 I (MultiIdx.erase J k.1 k.2) z * ψ z)
    · rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change (koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          dzbarW k.1 I (MultiIdx.erase J k.1 k.2) z) * ψ z = _
      rw [mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    · rw [integral_finsetSum _ hi_term]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
  · rw [← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdz_ibp k.1 (MultiIdx.erase J k.1 k.2), mul_neg]

open Classical in
/-- Higher-order interior regularity step on a Gårding ball: if `u ∈ H^j` (with compact support in
`K ⊆ B(z₀, r)`) solves `∂̄(M u) = F ∈ H^j` and `ϑ₀ u = H ∈ H^j`, then `u ∈ H^{j+1}`. -/
theorem step_higher {U : Set (Cn n)} (hU : IsOpen U) {z₀ : Cn n} {r : ℝ}
    (hr : 0 < r) (hrU : Metric.ball z₀ r ⊆ U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {C : ℝ} (hC : 0 < C)
    (hGarding : ∀ φ : PQForm n p s,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r →
        (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2) ≤
          C * ((∫ z, ‖dbarCoord (fun w => MOp G κ w (φ w)) z‖ ^ 2) +
            (∫ z, ‖vartheta0 φ z‖ ^ 2) + (∫ z, ‖φ z‖ ^ 2)))
    {K : Set (Cn n)} (hK : IsCompact K) (hKr : K ⊆ Metric.ball z₀ r)
    (j : ℕ) :
    ∀ (u : PQForm n p s) (F : PQForm n p (s + 1)) (H : PQForm n p (s - 1)),
      (∀ᵐ z, z ∉ K → u z = 0) →
      HasWeakReg j u → HasWeakReg j F → HasWeakReg j H →
      HasWeakDbarGlobal (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) F →
      HasWeakVartheta0Global u H →
      HasWeakReg (j + 1) u := by
  induction j with
  | zero =>
    intro u F H hu_supp hu_reg hF_reg hH_reg hw_db hw_vt
    rw [hasWeakReg1_iff_hasWeakReg_one]
    exact step_garding_mollify hU hr hrU hG hκ hκ_pos hC hGarding hK hKr
      (fun I J => hu_reg.memLp I J) hu_supp (fun I J => hF_reg.memLp I J)
      (fun I K' => hH_reg.memLp I K') hw_db hw_vt
  | succ j ih =>
    intro u F H hu_supp hu_reg hF_reg hH_reg hw_db hw_vt I J
    refine ⟨(hu_reg I J).memLp, fun w => ?_⟩
    have hg_ex : ∀ I' J', ∃ g_c : Cn n → ℂ,
        HasWeakDeriv w (PQForm.coeff u I' J') g_c ∧ HasWeakRegFn j g_c :=
      fun I' J' => (hu_reg I' J').2 w
    let g : PQForm n p s := fun z => FormFiber.ofCoeff fun I' J' => (hg_ex I' J').choose z
    have hwg : WeakDerivForm w u g := fun I' J' => (hg_ex I' J').choose_spec.1
    have hg_reg : HasWeakReg j g := fun I' J' => (hg_ex I' J').choose_spec.2
    have hg_supp : ∀ᵐ z, z ∉ K → g z = 0 := by
      have hcomp : ∀ a : FormIdx n p s, ∀ᵐ z, z ∈ Kᶜ → PQForm.coeff g a.1 a.2 z = 0 := by
        intro a
        refine (hwg a.1 a.2).ae_eq_zero_of_isOpen hK.isClosed.isOpen_compl ?_
        filter_upwards [hu_supp] with z hz hzn
        change FormFiber.coeff (u z) a.1 a.2 = 0
        rw [hz hzn]; simp
      filter_upwards [ae_all_iff.mpr hcomp] with z hz hzn
      apply FormFiber.ext
      intro I' J'
      exact hz (I', J') hzn
    have hHw_ex : ∀ I' K', ∃ Hw_c : Cn n → ℂ,
        HasWeakDeriv w (PQForm.coeff H I' K') Hw_c ∧ HasWeakRegFn j Hw_c :=
      fun I' K' => (hH_reg I' K').2 w
    let H_w : PQForm n p (s - 1) := fun z => FormFiber.ofCoeff fun I' K' => (hHw_ex I' K').choose z
    have hwH : WeakDerivForm w H H_w := fun I' K' => (hHw_ex I' K').choose_spec.1
    have hHw_reg : HasWeakReg j H_w := fun I' K' => (hHw_ex I' K').choose_spec.2
    have hFw_ex : ∀ I' J', ∃ Fw_c : Cn n → ℂ,
        HasWeakDeriv w (PQForm.coeff F I' J') Fw_c ∧ HasWeakRegFn j Fw_c :=
      fun I' J' => (hF_reg I' J').2 w
    let F_w : PQForm n p (s + 1) := fun z => FormFiber.ofCoeff fun I' J' => (hFw_ex I' J').choose z
    have hwF : WeakDerivForm w F F_w := fun I' J' => (hFw_ex I' J').choose_spec.1
    have hFw_reg : HasWeakReg j F_w := fun I' J' => (hFw_ex I' J').choose_spec.2
    have hw_vt_g : HasWeakVartheta0Global g H_w := by
      refine ⟨fun I' J' => hg_reg.memLp I' J', fun I' K' => hHw_reg.memLp I' K',
        fun ϕ hϕ hϕc => ?_⟩
      let Dϕ : PQForm n p (s - 1) := fderivForm w ϕ
      have hDϕ_cd : ContDiff ℝ ∞ Dϕ := contDiff_fderivForm w hϕ
      have hDϕ_cs : HasCompactSupport Dϕ := hasCompactSupport_fderivForm w hϕc
      have hdϕ_cd : ContDiff ℝ ∞ (dbarCoordPred (q := s) ϕ) :=
        contDiff_dbarCoordPred hϕ
      have hdϕ_cs : HasCompactSupport (dbarCoordPred (q := s) ϕ) :=
        hasCompactSupport_dbarCoordPred hϕc
      have hcl_eq : dbarCoordPred (q := s) Dϕ = fderivForm w (dbarCoordPred (q := s) ϕ) :=
        dbarCoordPred_fderivForm w hϕ
      have hLHS : (∫ z, orthoInner (dbarCoordPred (q := s) ϕ z) (g z)) =
          -∫ z, orthoInner (dbarCoordPred (q := s) Dϕ z) (u z) := by
        have hiL : ∀ I' J', Integrable (fun z =>
            PQForm.coeff (dbarCoordPred (q := s) ϕ) I' J' z *
              conj (PQForm.coeff g I' J' z)) volume := fun I' J' =>
          (CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
            (contDiff_coeff hdϕ_cd I' J').continuous (hasCompactSupport_coeff hdϕ_cs I' J')).integrable_mul
            ((hg_reg.memLp I' J').star)
        have hdD_cd := contDiff_dbarCoordPred hDϕ_cd
        have hdD_cs := hasCompactSupport_dbarCoordPred hDϕ_cs
        have hiR : ∀ I' J', Integrable (fun z =>
            PQForm.coeff (dbarCoordPred (q := s) Dϕ) I' J' z *
              conj (PQForm.coeff u I' J' z)) volume := fun I' J' =>
          (CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
            (contDiff_coeff hdD_cd I' J').continuous (hasCompactSupport_coeff hdD_cs I' J')).integrable_mul
            ((hu_reg.memLp I' J').star)
        have hsumL : (∫ z, orthoInner (dbarCoordPred (q := s) ϕ z) (g z)) =
            ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n s,
              ∫ z, PQForm.coeff (dbarCoordPred (q := s) ϕ) I' J' z *
                conj (PQForm.coeff g I' J' z) := by
          unfold orthoInner
          change (∫ z, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n s,
              PQForm.coeff (dbarCoordPred (q := s) ϕ) I' J' z *
                conj (PQForm.coeff g I' J' z)) = _
          rw [integral_finsetSum _ fun I' _ => integrable_finsetSum _ fun J' _ => hiL I' J']
          exact Finset.sum_congr rfl fun I' _ => integral_finsetSum _ fun J' _ => hiL I' J'
        have hsumR : (∫ z, orthoInner (dbarCoordPred (q := s) Dϕ z) (u z)) =
            ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n s,
              ∫ z, PQForm.coeff (dbarCoordPred (q := s) Dϕ) I' J' z *
                conj (PQForm.coeff u I' J' z) := by
          unfold orthoInner
          change (∫ z, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n s,
              PQForm.coeff (dbarCoordPred (q := s) Dϕ) I' J' z *
                conj (PQForm.coeff u I' J' z)) = _
          rw [integral_finsetSum _ fun I' _ => integrable_finsetSum _ fun J' _ => hiR I' J']
          exact Finset.sum_congr rfl fun I' _ => integral_finsetSum _ fun J' _ => hiR I' J'
        rw [hsumL, hsumR, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun I' _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun J' _ => ?_
        have hstar := (hwg I' J').star.2.2
          (PQForm.coeff (dbarCoordPred (q := s) ϕ) I' J')
          (contDiff_coeff hdϕ_cd I' J') (hasCompactSupport_coeff hdϕ_cs I' J')
        simp only [Complex.star_def] at hstar
        have hswap_int : (∫ z, conj (PQForm.coeff g I' J' z) *
            PQForm.coeff (dbarCoordPred (q := s) ϕ) I' J' z) =
            ∫ z, PQForm.coeff (dbarCoordPred (q := s) ϕ) I' J' z *
              conj (PQForm.coeff g I' J' z) :=
          integral_congr_ae (Eventually.of_forall fun z => by ring)
        have hswap_d : (∫ z, conj (PQForm.coeff u I' J' z) *
            fderiv ℝ (PQForm.coeff (dbarCoordPred (q := s) ϕ) I' J') z w) =
            ∫ z, PQForm.coeff (dbarCoordPred (q := s) Dϕ) I' J' z *
              conj (PQForm.coeff u I' J' z) := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [hcl_eq, coeff_fderivForm]
          ring
        rw [← hswap_int, ← hswap_d]
        linear_combination hstar
      have hRHS : (∫ z, orthoInner (ϕ z) (H_w z)) =
          -∫ z, orthoInner (Dϕ z) (H z) := by
        have hiL : ∀ I' K', Integrable (fun z =>
            PQForm.coeff ϕ I' K' z * conj (PQForm.coeff H_w I' K' z)) volume := fun I' K' =>
          (CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
            (contDiff_coeff hϕ I' K').continuous (hasCompactSupport_coeff hϕc I' K')).integrable_mul
            ((hHw_reg.memLp I' K').star)
        have hiR : ∀ I' K', Integrable (fun z =>
            PQForm.coeff Dϕ I' K' z * conj (PQForm.coeff H I' K' z)) volume := fun I' K' =>
          (CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
            (contDiff_coeff hDϕ_cd I' K').continuous (hasCompactSupport_coeff hDϕ_cs I' K')).integrable_mul
            ((hH_reg.memLp I' K').star)
        have hsumL : (∫ z, orthoInner (ϕ z) (H_w z)) =
            ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (s - 1),
              ∫ z, PQForm.coeff ϕ I' K' z * conj (PQForm.coeff H_w I' K' z) := by
          unfold orthoInner
          change (∫ z, ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (s - 1),
              PQForm.coeff ϕ I' K' z * conj (PQForm.coeff H_w I' K' z)) = _
          rw [integral_finsetSum _ fun I' _ => integrable_finsetSum _ fun K' _ => hiL I' K']
          exact Finset.sum_congr rfl fun I' _ => integral_finsetSum _ fun K' _ => hiL I' K'
        have hsumR : (∫ z, orthoInner (Dϕ z) (H z)) =
            ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (s - 1),
              ∫ z, PQForm.coeff Dϕ I' K' z * conj (PQForm.coeff H I' K' z) := by
          unfold orthoInner
          change (∫ z, ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (s - 1),
              PQForm.coeff Dϕ I' K' z * conj (PQForm.coeff H I' K' z)) = _
          rw [integral_finsetSum _ fun I' _ => integrable_finsetSum _ fun K' _ => hiR I' K']
          exact Finset.sum_congr rfl fun I' _ => integral_finsetSum _ fun K' _ => hiR I' K'
        rw [hsumL, hsumR, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun I' _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun K' _ => ?_
        have hstar := (hwH I' K').star.2.2
          (PQForm.coeff ϕ I' K') (contDiff_coeff hϕ I' K') (hasCompactSupport_coeff hϕc I' K')
        simp only [Complex.star_def] at hstar
        have hswap_int : (∫ z, conj (PQForm.coeff H_w I' K' z) * PQForm.coeff ϕ I' K' z) =
            ∫ z, PQForm.coeff ϕ I' K' z * conj (PQForm.coeff H_w I' K' z) :=
          integral_congr_ae (Eventually.of_forall fun z => by ring)
        have hswap_d : (∫ z, conj (PQForm.coeff H I' K' z) *
            fderiv ℝ (PQForm.coeff ϕ I' K') z w) =
            ∫ z, PQForm.coeff Dϕ I' K' z * conj (PQForm.coeff H I' K' z) := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          change _ = PQForm.coeff (fderivForm w ϕ) I' K' z * conj (PQForm.coeff H I' K' z)
          rw [coeff_fderivForm]
          ring
        rw [← hswap_int, ← hswap_d]
        linear_combination hstar
      rw [hLHS, hRHS, hw_vt.2.2 Dϕ hDϕ_cd hDϕ_cs]
    obtain ⟨χ₁, V, Ma, Λ, _hχ₁, _hχ₁c, _hχ₁B, _hV, hKV, hVB, hχ₁_val, _hMa, _hΛ, hM₁_prop⟩ :=
      exists_cutoff_MMat hU Metric.isOpen_ball hrU hK hKr hG hκ hκ_pos (p := p) (q := s)
    let M₁Mat : FormIdx n p s → FormIdx n p s → Cn n → ℂ := fun a b z =>
      if z ∈ Metric.ball z₀ r then (χ₁ z : ℂ) * MMat G κ z a b else 0
    let M₁Op : Cn n → FormFiber n p s → FormFiber n p s := fun z f =>
      FormFiber.ofCoeff fun I' J' => ∑ a : FormIdx n p s, M₁Mat (I', J') a z * FormFiber.coeff f a.1 a.2
    let M₁u : PQForm n p s := fun z => M₁Op z (u z)
    let M₁g : PQForm n p s := fun z => M₁Op z (g z)
    let comm_u : PQForm n p s := fun z => FormFiber.ofCoeff fun I' J' =>
      ∑ a : FormIdx n p s, fderiv ℝ (M₁Mat (I', J') a) z w * PQForm.coeff u a.1 a.2 z
    have hM₁_supp_eq : ∀ {qform : PQForm n p s},
        (∀ᵐ z, z ∉ K → qform z = 0) →
        ∀ I' J', PQForm.coeff (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (qform z) else 0) I' J' =ᵐ[volume]
          PQForm.coeff (fun z => M₁Op z (qform z)) I' J' := by
      intro qform hqsupp I' J'
      filter_upwards [hqsupp] with z hz
      by_cases hzK : z ∈ K
      · have hzV : z ∈ V := hKV hzK
        have hzB : z ∈ Metric.ball z₀ r := hVB hzV
        change FormFiber.coeff (if z ∈ Metric.ball z₀ r then MOp G κ z (qform z) else 0) I' J' =
          FormFiber.coeff (M₁Op z (qform z)) I' J'
        simp only [hzB, ↓reduceIte]
        rw [coeff_MOp]
        change _ = ∑ a : FormIdx n p s, M₁Mat (I', J') a z * FormFiber.coeff (qform z) a.1 a.2
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [M₁Mat, hzB, ↓reduceIte, hχ₁_val z hzV, Complex.ofReal_one, one_mul]
      · have hq0 : qform z = 0 := hz hzK
        change FormFiber.coeff (if z ∈ Metric.ball z₀ r then MOp G κ z (qform z) else 0) I' J' =
          FormFiber.coeff (M₁Op z (qform z)) I' J'
        rw [hq0]
        have hM0 : MOp G κ z (0 : FormFiber n p s) = 0 := by
          unfold MOp; rw [metricFlat_zero, smul_zero]
        have hM10 : M₁Op z 0 = 0 := by apply FormFiber.ext; intro I'' J''; simp [M₁Op]
        split_ifs <;> simp [hM0, hM10]
    have hw_M₁u : HasWeakDbarGlobal M₁u F :=
      hw_db.congr_ae_left (hM₁_supp_eq hu_supp)
    have hM₁u_w : WeakDerivForm w M₁u (fun z => M₁g z + comm_u z) := by
      intro I' J'
      have hterm : ∀ a : FormIdx n p s, HasWeakDeriv w
          (fun z => M₁Mat (I', J') a z * PQForm.coeff u a.1 a.2 z)
          (fun z => M₁Mat (I', J') a z * PQForm.coeff g a.1 a.2 z +
            fderiv ℝ (M₁Mat (I', J') a) z w * PQForm.coeff u a.1 a.2 z) := fun a =>
        (hwg a.1 a.2).mul_left (hM₁_prop (I', J') a).1
          (hM₁_prop (I', J') a).2.2.1 (hM₁_prop (I', J') a).2.2.2
      have hsum := CConvexGromov.Standard.Mkh.HasWeakDeriv.sum Finset.univ fun a _ => hterm a
      have hsum_add : (fun z => ∑ a : FormIdx n p s,
          (M₁Mat (I', J') a z * PQForm.coeff g a.1 a.2 z +
            fderiv ℝ (M₁Mat (I', J') a) z w * PQForm.coeff u a.1 a.2 z)) =
          PQForm.coeff (fun z => M₁g z + comm_u z) I' J' := by
        funext z
        change _ = FormFiber.coeff (M₁g z) I' J' + FormFiber.coeff (comm_u z) I' J'
        rw [Finset.sum_add_distrib]
        rfl
      have hL_eq : (fun z => ∑ a : FormIdx n p s,
          M₁Mat (I', J') a z * PQForm.coeff u a.1 a.2 z) = PQForm.coeff M₁u I' J' := by
        funext z; rfl
      rw [hL_eq, hsum_add] at hsum
      exact hsum
    have hcomm_reg : HasWeakReg (j + 1) comm_u := by
      intro I' J'
      have hce : PQForm.coeff comm_u I' J' = fun z => ∑ a : FormIdx n p s,
          fderiv ℝ (M₁Mat (I', J') a) z w * PQForm.coeff u a.1 a.2 z := by
        funext z; rfl
      rw [hce]
      refine HasWeakRegFn.finset_sum _ fun a _ => ?_
      exact (hu_reg a.1 a.2).mul_contDiff_hasCompactSupport
        (contDiff_fderiv_apply_infty (hM₁_prop (I', J') a).1 w)
        ((hM₁_prop (I', J') a).2.1.fderiv_apply ℝ w)
    obtain ⟨dbar_comm, hw_dcomm, hdcomm_reg⟩ :=
      exists_hasWeakDbarGlobal_of_hasWeakReg_succ hcomm_reg
    have hw_sum_db : HasWeakDbarGlobal (fun z => M₁g z + comm_u z) F_w := by
      refine ⟨fun I' J' => (hM₁u_w I' J').2.1, fun I' J' => hFw_reg.memLp I' J',
        fun I' J' ψ hψ hψc => ?_⟩
      let Dψ : Cn n → ℂ := fun z => fderiv ℝ ψ z w
      have hDψ_cd : ContDiff ℝ ∞ Dψ := contDiff_fderiv_apply_infty hψ w
      have hDψ_cs : HasCompactSupport Dψ := hψc.fderiv_apply ℝ w
      have hF_w_int := (hwF I' J').2.2 ψ hψ hψc
      have hM₁_Dψ := hw_M₁u.2.2 I' J' Dψ hDψ_cd hDψ_cs
      have hterm_k : ∀ k ∈ J'.1.attach,
          (∫ z, PQForm.coeff (fun z => M₁g z + comm_u z) I' (MultiIdx.erase J' k.1 k.2) z *
            dzbar k.1 ψ z) =
          -(∫ z, PQForm.coeff M₁u I' (MultiIdx.erase J' k.1 k.2) z * dzbar k.1 Dψ z) := by
        intro k _
        have hdzψ_cd : ContDiff ℝ ∞ (dzbar k.1 ψ) :=
          contDiffOn_univ.mp ((contDiffOn_univ.mpr hψ).dzbar isOpen_univ k.1)
        have hdzψ_cs : HasCompactSupport (dzbar k.1 ψ) := hasCompactSupport_dzbar hψc k.1
        have hkey := (hM₁u_w I' (MultiIdx.erase J' k.1 k.2)).2.2 (dzbar k.1 ψ) hdzψ_cd hdzψ_cs
        have hcl : ∀ y, fderiv ℝ (dzbar k.1 ψ) y w = dzbar k.1 Dψ y := fun y =>
          (dzbar_fderiv k.1 hψ w y).symm
        simp_rw [hcl] at hkey
        linear_combination hkey
      rw [show (∫ z, PQForm.coeff F_w I' J' z * ψ z) = -(∫ z, PQForm.coeff F I' J' z * Dψ z) by
          linear_combination hF_w_int]
      rw [hM₁_Dψ]
      have hsum_eq :
          (∑ k ∈ J'.1.attach, wedgeSign J'.1 k.1 *
            ∫ z, PQForm.coeff (fun z => M₁g z + comm_u z) I' (MultiIdx.erase J' k.1 k.2) z *
              dzbar k.1 ψ z) =
          -(∑ k ∈ J'.1.attach, wedgeSign J'.1 k.1 *
            ∫ z, PQForm.coeff M₁u I' (MultiIdx.erase J' k.1 k.2) z * dzbar k.1 Dψ z) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hterm_k k hk]
        ring
      rw [hsum_eq]
      ring
    have hw_M₁g_db : HasWeakDbarGlobal M₁g (fun z => F_w z - dbar_comm z) := by
      have hsub := hasWeakDbarGlobal_sub' hw_sum_db hw_dcomm
      refine hsub.congr_ae_left fun I' J' => Eventually.of_forall fun z => ?_
      change FormFiber.coeff (M₁g z + comm_u z - comm_u z) I' J' = FormFiber.coeff (M₁g z) I' J'
      simp
    have hw_g_db : HasWeakDbarGlobal (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (g z) else 0)
        (fun z => F_w z - dbar_comm z) :=
      hw_M₁g_db.congr_ae_left fun I' J' => (hM₁_supp_eq hg_supp I' J').symm
    have hg_succ : HasWeakReg (j + 1) g :=
      ih g (fun z => F_w z - dbar_comm z) H_w hg_supp hg_reg
        (hFw_reg.sub hdcomm_reg) hHw_reg hw_g_db hw_vt_g
    exact ⟨PQForm.coeff g I J, hwg I J, hg_succ I J⟩

open Classical in
/-- All-order `H^k` interior regularity on a Gårding ball: for any `k : ℕ` and any cutoff `χ ∈ C_c^∞(B(z₀, r))`,
`χ • v` belongs to `H^k(ℂⁿ)`. -/
theorem hk_ball_of_weak {U : Set (Cn n)} (hU : IsOpen U) {z₀ : Cn n} {r : ℝ}
    (hr : 0 < r) (hrU : Metric.ball z₀ r ⊆ U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {C : ℝ} (hC : 0 < C)
    (hGarding : ∀ φ : PQForm n p s,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r →
        (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n s,
          ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2) ≤
          C * ((∫ z, ‖dbarCoord (fun w => MOp G κ w (φ w)) z‖ ^ 2) +
            (∫ z, ‖vartheta0 φ z‖ ^ 2) + (∫ z, ‖φ z‖ ^ 2)))
    {v : PQForm n p s} {f : PQForm n p (s + 1)} {h : PQForm n p (s - 1)}
    (hv : IsL2LocForm U v) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (hw_db : IsWeakDbarOn U v f) (hw_vt : IsWeakVarthetaOn U G κ v h)
    (k : ℕ) :
    ∀ χ : Cn n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Metric.ball z₀ r →
      HasWeakReg k (fun z => (χ z : ℂ) • v z) := by
  have hf_loc : IsL2LocForm U f := isL2LocForm_of_contDiffOn hU hf
  have hh_loc : IsL2LocForm U h := isL2LocForm_of_contDiffOn hU hh
  have hf_coeff : ∀ I J, ContDiffOn ℝ ∞ (PQForm.coeff f I J) U :=
    (PQForm.contDiffOn_iff_coeff f U).mp hf
  have hh_coeff : ∀ I K', ContDiffOn ℝ ∞ (PQForm.coeff h I K') U :=
    (PQForm.contDiffOn_iff_coeff h U).mp hh
  induction k with
  | zero =>
    intro χ hχ hχc hχB I J
    exact memLp_smul_cutoff_of_isL2LocForm hU hv hχ hχc (hχB.trans hrU) I J
  | succ k ih =>
    intro χ hχ hχc hχB
    have hχU : tsupport χ ⊆ U := hχB.trans hrU
    have hχℂ : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
    have hχℂc : HasCompactSupport (fun z => (χ z : ℂ)) := hχc.comp_left Complex.ofReal_zero
    have hχℂU : tsupport (fun z => (χ z : ℂ)) ⊆ U :=
      (closure_mono fun z hz => by simpa using hz).trans hχU
    obtain ⟨η, hη, hηc, hηB, _, V, hV, hχV, hη_val⟩ :=
      CConvexGromov.Paper.k35_urysohn hχc.isCompact Metric.isOpen_ball hχB
    have hvη_reg : HasWeakReg k (fun z => (η z : ℂ) • v z) := ih η hη hηc hηB
    let u : PQForm n p s := fun z => (χ z : ℂ) • vtilde G κ v z
    have hu_supp : ∀ z ∉ tsupport χ, u z = 0 := fun z hz => by
      simp [u, image_eq_zero_of_notMem_tsupport hz]
    have hvt_cutoff : ∀ {a : Cn n → ℂ}, ContDiff ℝ ∞ a → HasCompactSupport a →
        tsupport a ⊆ tsupport χ → ∀ I J',
        HasWeakRegFn k (fun z => a z * PQForm.coeff (vtilde G κ v) I J' z) := by
      intro a ha hac haχ I J'
      have haU : tsupport a ⊆ U := haχ.trans hχU
      have heq : (fun z => a z * PQForm.coeff (vtilde G κ v) I J' z) =
          fun z => ∑ b : FormIdx n p s,
            (a z * SharpMat G κ z (I, J') b) *
              PQForm.coeff (fun w => (η w : ℂ) • v w) b.1 b.2 z := by
        funext z
        by_cases hz : z ∈ tsupport a
        · have hzV : z ∈ V := hχV (haχ hz)
          rw [coeff_vtilde, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [PQForm.coeff, FormFiber.coeff]
          change _ = (a z * SharpMat G κ z (I, J') b) * ((η z : ℂ) * (v z).ofLp (b.1, b.2))
          rw [hη_val z hzV, Complex.ofReal_one, one_mul]
          ring
        · have ha0 : a z = 0 := image_eq_zero_of_notMem_tsupport hz
          simp [ha0]
      rw [heq]
      refine HasWeakRegFn.finset_sum _ fun b _ => ?_
      have ⟨hcd, hcs⟩ := contDiff_mul_contDiffOn hU ha hac haU
        (contDiffOn_SharpMat hG hG_pos hκ (I, J') b)
      exact (hvη_reg b.1 b.2).mul_contDiff_hasCompactSupport hcd hcs
    have hu_reg : HasWeakReg k u := by
      intro I J
      have hts_eq : tsupport (fun z => (χ z : ℂ)) ⊆ tsupport χ :=
        closure_mono fun z hz => by simpa using hz
      exact hvt_cutoff hχℂ hχℂc hts_eq I J
    have hF_reg : HasWeakReg k (cutDbarRHS χ v f) := by
      intro I J
      have hce : PQForm.coeff (cutDbarRHS χ v f) I J = fun z =>
          (χ z : ℂ) * PQForm.coeff f I J z + koszulSign p * ∑ m ∈ J.1.attach,
            (wedgeSign J.1 m.1 * dzbar m.1 (fun y => (χ y : ℂ)) z) *
              PQForm.coeff (fun w => (η w : ℂ) • v w) I (MultiIdx.erase J m.1 m.2) z := by
        funext z
        change (χ z : ℂ) * PQForm.coeff f I J z + koszulSign p * ∑ m ∈ J.1.attach,
            wedgeSign J.1 m.1 * dzbar m.1 (fun y => (χ y : ℂ)) z *
              PQForm.coeff v I (MultiIdx.erase J m.1 m.2) z = _
        congr 2
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hz : z ∈ tsupport (dzbar m.1 (fun y => (χ y : ℂ)))
        · have hzV : z ∈ V := hχV (closure_mono (fun y hy => by simpa using hy)
              (tsupport_dzbar_subset m.1 _ hz))
          dsimp only [PQForm.coeff, FormFiber.coeff]
          change _ = _ * ((η z : ℂ) * (v z).ofLp (I, MultiIdx.erase J m.1 m.2))
          rw [hη_val z hzV, Complex.ofReal_one, one_mul]
        · have hdz0 : dzbar m.1 (fun y => (χ y : ℂ)) z = 0 := image_eq_zero_of_notMem_tsupport hz
          simp [hdz0]
      rw [hce]
      have ⟨hcf_cd, hcf_cs⟩ := contDiff_mul_contDiffOn hU hχℂ hχℂc hχℂU (hf_coeff I J)
      refine (hasWeakRegFn_of_contDiff_hasCompactSupport k hcf_cd hcf_cs).add
        (HasWeakRegFn.const_mul _ (HasWeakRegFn.finset_sum _ fun m _ => ?_))
      have hdz_cd : ContDiff ℝ ∞ (fun z => wedgeSign J.1 m.1 * dzbar m.1 (fun y => (χ y : ℂ)) z) :=
        contDiff_const.mul (contDiffOn_univ.mp ((contDiffOn_univ.mpr hχℂ).dzbar isOpen_univ m.1))
      have hdz_cs : HasCompactSupport
          (fun z => wedgeSign J.1 m.1 * dzbar m.1 (fun y => (χ y : ℂ)) z) :=
        (hasCompactSupport_dzbar hχℂc m.1).mul_left
      exact (hvη_reg I (MultiIdx.erase J m.1 m.2)).mul_contDiff_hasCompactSupport hdz_cd hdz_cs
    have hH_reg : HasWeakReg k (cutVartheta0RHS χ (vtilde G κ v) (vtilde G κ h)) := by
      intro I K'
      have hce : PQForm.coeff (cutVartheta0RHS χ (vtilde G κ v) (vtilde G κ h)) I K' = fun z =>
          ∑ b : FormIdx n p (s - 1),
            ((χ z : ℂ) * (SharpMat G κ z (I, K') b * PQForm.coeff h b.1 b.2 z)) -
          koszulSign p * ∑ m : Fin n,
            dz m (fun y => (χ y : ℂ)) z * PQForm.prependBar (vtilde G κ v) I m K' z := by
        funext z
        change (χ z : ℂ) * PQForm.coeff (vtilde G κ h) I K' z - _ = _
        rw [coeff_vtilde, Finset.mul_sum]
      rw [hce]
      refine HasWeakRegFn.sub (HasWeakRegFn.finset_sum _ fun b _ => ?_)
        (HasWeakRegFn.const_mul _ (HasWeakRegFn.finset_sum _ fun m _ => ?_))
      · have hsm_cd : ContDiffOn ℝ ∞
            (fun z => SharpMat G κ z (I, K') b * PQForm.coeff h b.1 b.2 z) U :=
          (contDiffOn_SharpMat hG hG_pos hκ (I, K') b).mul (hh_coeff b.1 b.2)
        have ⟨hcd, hcs⟩ := contDiff_mul_contDiffOn hU hχℂ hχℂc hχℂU hsm_cd
        exact hasWeakRegFn_of_contDiff_hasCompactSupport k hcd hcs
      · by_cases hs : 1 ≤ s
        · by_cases hm : m ∈ K'.1
          · have hz_eq : (fun z => dz m (fun y => (χ y : ℂ)) z *
                PQForm.prependBar (vtilde G κ v) I m K' z) = fun _ => 0 := by
              funext z
              simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_of_mem, hm]
            rw [hz_eq]
            exact hasWeakRegFn_zero k
          · have hdz_eq : (fun z => dz m (fun y => (χ y : ℂ)) z *
                PQForm.prependBar (vtilde G κ v) I m K' z) = fun z =>
                (wedgeSign K'.1 m * dz m (fun y => (χ y : ℂ)) z) *
                  PQForm.coeff (vtilde G κ v) I (MultiIdx.insertPred hs m K' hm) z := by
              funext z
              simp only [PQForm.prependBar_apply, FormFiber.prependBar,
                prependCoeff_of_notMem hs _ hm]
              change _ * (_ * PQForm.coeff (vtilde G κ v) I (MultiIdx.insertPred hs m K' hm) z) = _
              ring
            rw [hdz_eq]
            have hdz_cd : ContDiff ℝ ∞ (fun z => wedgeSign K'.1 m * dz m (fun y => (χ y : ℂ)) z) :=
              contDiff_const.mul (contDiffOn_univ.mp ((contDiffOn_univ.mpr hχℂ).dz isOpen_univ m))
            have hdz_cs : HasCompactSupport
                (fun z => wedgeSign K'.1 m * dz m (fun y => (χ y : ℂ)) z) :=
              (hasCompactSupport_dz hχℂc m).mul_left
            have hdz_ts : tsupport (fun z => wedgeSign K'.1 m * dz m (fun y => (χ y : ℂ)) z) ⊆
                tsupport χ := by
              refine (closure_mono fun z hz => by
                simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hz ⊢
                exact hz.2).trans ((tsupport_dz_subset m _).trans
                  (closure_mono fun z hz => by simpa using hz))
            exact hvt_cutoff hdz_cd hdz_cs hdz_ts I (MultiIdx.insertPred hs m K' hm)
        · have hz_eq : (fun z => dz m (fun y => (χ y : ℂ)) z *
              PQForm.prependBar (vtilde G κ v) I m K' z) = fun _ => 0 := by
            funext z
            simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff, hs]
          rw [hz_eq]
          exact hasWeakRegFn_zero k
    have hM_eq : (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) =
        fun z => (χ z : ℂ) • v z := by
      funext z
      by_cases hz : z ∈ Metric.ball z₀ r
      · have hzU : z ∈ U := hrU hz
        have hdet : IsUnit (G z).det := by
          have hd := (hG_pos z hzU).det_pos
          rw [Complex.lt_def] at hd
          exact (Complex.ne_zero_of_re_pos hd.1).isUnit
        simp only [hz, ↓reduceIte, u]
        rw [MOp_smul]
        congr 1
        exact MOp_apply_metricSharp hdet (hκ_pos z hzU).ne' (v z)
      · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hχB hm)
        simp [hz, hχ0]
    have hw_dbar_chi := hasWeakDbarGlobal_cut hU hv hf_loc hw_db hχ hχc hχU
    have hw_vth_chi := hasWeakVartheta0Global_cut hU hG hG_pos hκ hv hh_loc hw_vt hχ hχc hχU
    have hw_db_M : HasWeakDbarGlobal (fun z => if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0)
        (cutDbarRHS χ v f) := by
      rw [hM_eq]; exact hw_dbar_chi
    have hu_succ := step_higher hU hr hrU hG hκ hκ_pos hC hGarding hχc.isCompact hχB k u
      (cutDbarRHS χ v f) (cutVartheta0RHS χ (vtilde G κ v) (vtilde G κ h))
      (Eventually.of_forall hu_supp) hu_reg hF_reg hH_reg hw_db_M hw_vth_chi
    obtain ⟨χ₁, V₁, _Ma, _Λ, _hχ₁, _hχ₁c, _hχ₁B, _hV₁, hKV₁, hV₁B, hχ₁_val, _hMa, _hΛ, hM₁_prop⟩ :=
      exists_cutoff_MMat hU Metric.isOpen_ball hrU hχc.isCompact hχB hG hκ hκ_pos (p := p) (q := s)
    intro I J
    have heq_v : PQForm.coeff (fun z => (χ z : ℂ) • v z) I J = fun z =>
        ∑ a : FormIdx n p s,
          (if z ∈ Metric.ball z₀ r then (χ₁ z : ℂ) * MMat G κ z (I, J) a else 0) *
            PQForm.coeff u a.1 a.2 z := by
      funext z
      rw [← hM_eq]
      by_cases hzK : z ∈ tsupport χ
      · have hzV₁ : z ∈ V₁ := hKV₁ hzK
        have hzB : z ∈ Metric.ball z₀ r := hV₁B hzV₁
        change FormFiber.coeff (if z ∈ Metric.ball z₀ r then MOp G κ z (u z) else 0) I J = _
        simp only [hzB, ↓reduceIte, hχ₁_val z hzV₁, Complex.ofReal_one, one_mul]
        exact coeff_MOp G κ z (u z) I J
      · have hu0 : u z = 0 := hu_supp z hzK
        have hM0 : MOp G κ z (0 : FormFiber n p s) = 0 := by
          unfold MOp; rw [metricFlat_zero, smul_zero]
        dsimp only [PQForm.coeff, FormFiber.coeff]
        rw [hu0]
        split_ifs <;> simp [hM0]
    rw [heq_v]
    refine HasWeakRegFn.finset_sum _ fun a _ => ?_
    exact (hu_succ a.1 a.2).mul_contDiff_hasCompactSupport
      (hM₁_prop (I, J) a).1 (hM₁_prop (I, J) a).2.1

end HigherOrderH

section SobolevAndElliptic

open MeasureTheory Filter Topology
open CConvexGromov.Standard.Mkh (HasWeakDeriv)
open scoped ContDiff ComplexConjugate FourierTransform TemperedDistribution RealInnerProductSpace

variable {n p q s : ℕ}

private lemma finrank_real_cn_eq (m : ℕ) : Module.finrank ℝ (Cn m) = 2 * m := by
  have hℂ : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  rw [((EuclideanSpace.equiv (Fin m) ℂ).toLinearEquiv.restrictScalars ℝ).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hℂ]
  ring

private lemma inner_cn_e_re (k : Fin n) (ξ : Cn n) :
    (inner ℂ (Cn.e k) ξ).re = (ξ k).re := by
  have h : inner ℂ (Cn.e k) ξ = ξ k := by
    simp [Cn.e, EuclideanSpace.inner_single_left]
  rw [h]

private lemma inner_I_smul_cn_e_re (k : Fin n) (ξ : Cn n) :
    (inner ℂ (Complex.I • Cn.e k) ξ).re = (ξ k).im := by
  have h : inner ℂ (Complex.I • Cn.e k) ξ = -Complex.I * ξ k := by
    rw [inner_smul_left]
    simp [Cn.e, EuclideanSpace.inner_single_left]
  rw [h]
  simp [Complex.mul_re]

private lemma norm_sq_cn_eq_sum_re_inner (ξ : Cn n) :
    ‖ξ‖ ^ 2 = ∑ k : Fin n, (((inner ℂ (Cn.e k) ξ).re) ^ 2 +
      ((inner ℂ (Complex.I • Cn.e k) ξ).re) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_cn_e_re, inner_I_smul_cn_e_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma real_pow_le_one_add_sq_pow {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    x ^ N ≤ (1 + x ^ 2) ^ N := by
  refine pow_le_pow_left₀ hx ?_ N
  rcases le_total x 1 with h | h
  · exact h.trans (le_add_of_nonneg_right (sq_nonneg x))
  · calc x = x * 1 := (mul_one x).symm
      _ ≤ x * x := mul_le_mul_of_nonneg_left h hx
      _ = x ^ 2 := (sq x).symm
      _ ≤ 1 + x ^ 2 := le_add_of_nonneg_left zero_le_one

/-- Sobolev embedding `H^∞(ℂⁿ) ⊆ C^∞(ℂⁿ)`: every function in `H^k(ℂⁿ)` for all `k : ℕ` agrees
a.e. with a `C^∞` function `ℂⁿ → ℂ`. -/
theorem smooth_of_forall_hasWeakRegFn {u : Cn n → ℂ} (hu : ∀ k : ℕ, HasWeakRegFn k u) :
    ∃ uSmooth : Cn n → ℂ, ContDiff ℝ ∞ uSmooth ∧ u =ᵐ[volume] uSmooth := by
  classical
  have hu₀ : MemLp u 2 volume := (hu 0).memLp
  let u_Lp : CConvexGromov.L2Fn n := hu₀.toLp u
  let F : Cn n → ℂ := ((𝓕 u_Lp : CConvexGromov.L2Fn n) : Cn n → ℂ)
  have hF_lp : MemLp F 2 volume := Lp.memLp (𝓕 u_Lp)
  have hiter : ∀ (w : Cn n) (m : ℕ) (f : Cn n → ℂ) (hf : HasWeakRegFn m f),
      ∃ Fw : CConvexGromov.L2Fn n,
        ((Fw : Cn n → ℂ) =ᵐ[volume] fun ξ =>
          (2 * Real.pi * Complex.I * ((inner ℂ w ξ).re : ℂ)) ^ m *
            ((𝓕 (hf.memLp.toLp f) : CConvexGromov.L2Fn n) : Cn n → ℂ) ξ) := by
    intro w m
    induction m with
    | zero =>
      intro f hf
      refine ⟨𝓕 (hf.memLp.toLp f), Eventually.of_forall fun ξ => ?_⟩
      simp
    | succ m ih =>
      intro f hf
      obtain ⟨g, hwg, hgk⟩ := hf.2 w
      have hwk : CConvexGromov.Standard.KohnNirenberg.IsWeakDeriv w (hf.memLp.toLp f)
          (hgk.memLp.toLp g) := by
        intro φ hφ hφc
        have h1 : (∫ x, (hf.memLp.toLp f : Cn n → ℂ) x * fderiv ℝ φ x w) =
            ∫ x, f x * fderiv ℝ φ x w := by
          refine integral_congr_ae ?_
          filter_upwards [hf.memLp.coeFn_toLp] with x hx
          rw [hx]
        have h2 : (∫ x, (hgk.memLp.toLp g : Cn n → ℂ) x * φ x) = ∫ x, g x * φ x := by
          refine integral_congr_ae ?_
          filter_upwards [hgk.memLp.coeFn_toLp] with x hx
          rw [hx]
        rw [h1, h2]
        exact hwg.2.2 φ hφ hφc
      have hfour := CConvexGromov.Standard.KohnNirenberg.IsWeakDeriv.fourier_ae_eq hwk
      obtain ⟨Fw, hFw⟩ := ih g hgk
      refine ⟨Fw, ?_⟩
      filter_upwards [hFw, hfour] with ξ h1 h2
      rw [h1, h2, pow_succ']
      ring
  have h_weight_L2 : ∀ M : ℕ, MemLp (fun ξ : Cn n => (1 + ‖ξ‖ ^ 2) ^ M * ‖F ξ‖) 2 volume := by
    intro M
    have h_aesm : AEStronglyMeasurable (fun ξ : Cn n => (1 + ‖ξ‖ ^ 2) ^ M * ‖F ξ‖) volume :=
      ((continuous_const.add (continuous_norm.pow 2)).pow M).aestronglyMeasurable.mul
        hF_lp.aestronglyMeasurable.norm
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have heq : (fun ξ : Cn n => (1 + ‖ξ‖ ^ 2) ^ M * ‖F ξ‖) = fun ξ => ‖F ξ‖ := by
        funext ξ
        have hξ0 : ξ = 0 := Cn.ext fun k => Fin.elim0 (hn0 ▸ k)
        simp [hξ0]
      rw [heq]
      exact hF_lp.norm
    · let dirs : Fin n ⊕ Fin n → Cn n := Sum.elim Cn.e (fun k => Complex.I • Cn.e k)
      have hbasis_lp : ∀ b : Fin n ⊕ Fin n, ∃ Fb : CConvexGromov.L2Fn n,
          (fun ξ : Cn n => ((inner ℂ (dirs b) ξ).re) ^ (2 * M) * ‖F ξ‖) =ᵐ[volume]
            fun ξ => ((2 * Real.pi) ^ (2 * M))⁻¹ * ‖(Fb : Cn n → ℂ) ξ‖ := by
        intro b
        obtain ⟨Fb, hFb⟩ := hiter (dirs b) (2 * M) u (hu (2 * M))
        refine ⟨Fb, ?_⟩
        filter_upwards [hFb] with ξ hξ
        have hpi : (2 * Real.pi) ^ (2 * M) ≠ 0 := pow_ne_zero _ (by positivity)
        have hnorm : ‖(Fb : Cn n → ℂ) ξ‖ =
            (2 * Real.pi) ^ (2 * M) * ((inner ℂ (dirs b) ξ).re) ^ (2 * M) * ‖F ξ‖ := by
          rw [hξ, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul]
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          have hpi_n : ‖(Real.pi : ℂ)‖ = Real.pi := by
            rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          have hre_n : ‖(((inner ℂ (dirs b) ξ).re : ℝ) : ℂ)‖ ^ (2 * M) =
              ((inner ℂ (dirs b) ξ).re) ^ (2 * M) := by
            rw [Complex.norm_real, Real.norm_eq_abs, (even_two_mul M).pow_abs]
          rw [h2, hpi_n, Complex.norm_I, mul_one, mul_pow, mul_pow, hre_n]
        rw [hnorm]
        field_simp [hpi]
      choose Fb hFb using hbasis_lp
      let H_bd : Cn n → ℝ := fun ξ =>
        (2 : ℝ) ^ M * (‖F ξ‖ + (2 * (n : ℝ)) ^ M *
          ∑ b : Fin n ⊕ Fin n, ((2 * Real.pi) ^ (2 * M))⁻¹ * ‖(Fb b : Cn n → ℂ) ξ‖)
      have hsum_lp : MemLp (fun ξ : Cn n =>
          ∑ b : Fin n ⊕ Fin n, ((2 * Real.pi) ^ (2 * M))⁻¹ * ‖(Fb b : Cn n → ℂ) ξ‖) 2 volume :=
        memLp_finsetSum Finset.univ fun b _ =>
          (Lp.memLp (Fb b)).norm.const_mul ((2 * Real.pi) ^ (2 * M))⁻¹
      have hH_lp : MemLp H_bd 2 volume :=
        (hF_lp.norm.add (hsum_lp.const_mul ((2 * (n : ℝ)) ^ M))).const_mul ((2 : ℝ) ^ M)
      refine hH_lp.mono' h_aesm ?_
      have h_all : ∀ᵐ ξ : Cn n ∂volume, ∀ b : Fin n ⊕ Fin n,
          ((inner ℂ (dirs b) ξ).re) ^ (2 * M) * ‖F ξ‖ =
            ((2 * Real.pi) ^ (2 * M))⁻¹ * ‖(Fb b : Cn n → ℂ) ξ‖ :=
        ae_all_iff.mpr hFb
      filter_upwards [h_all] with ξ hξ_b
      have hnn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ M * ‖F ξ‖ := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hsum_sq : ‖ξ‖ ^ 2 = ∑ b : Fin n ⊕ Fin n, ((inner ℂ (dirs b) ξ).re) ^ 2 := by
        rw [norm_sq_cn_eq_sum_re_inner ξ, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        rfl
      have hne_s : (Finset.univ : Finset (Fin n ⊕ Fin n)).Nonempty :=
        ⟨Sum.inl ⟨0, hn_pos⟩, Finset.mem_univ _⟩
      obtain ⟨b₀, _, hb₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n ⊕ Fin n))
        (fun b => ((inner ℂ (dirs b) ξ).re) ^ 2) hne_s
      have hsq_le : ‖ξ‖ ^ 2 ≤ (2 * (n : ℝ)) * ((inner ℂ (dirs b₀) ξ).re) ^ 2 := by
        rw [hsum_sq]
        calc ∑ b : Fin n ⊕ Fin n, ((inner ℂ (dirs b) ξ).re) ^ 2
            ≤ ∑ _b : Fin n ⊕ Fin n, ((inner ℂ (dirs b₀) ξ).re) ^ 2 :=
              Finset.sum_le_sum fun b _ => hb₀_max b (Finset.mem_univ b)
          _ = (Fintype.card (Fin n ⊕ Fin n) : ℝ) * ((inner ℂ (dirs b₀) ξ).re) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (2 * (n : ℝ)) * ((inner ℂ (dirs b₀) ξ).re) ^ 2 := by
              simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]; ring
      have hpow_sq_le : (‖ξ‖ ^ 2) ^ M ≤
          (2 * (n : ℝ)) ^ M * ∑ b : Fin n ⊕ Fin n, ((inner ℂ (dirs b) ξ).re) ^ (2 * M) := by
        calc (‖ξ‖ ^ 2) ^ M
            ≤ ((2 * (n : ℝ)) * ((inner ℂ (dirs b₀) ξ).re) ^ 2) ^ M :=
              pow_le_pow_left₀ (sq_nonneg _) hsq_le M
          _ = (2 * (n : ℝ)) ^ M * (((inner ℂ (dirs b₀) ξ).re) ^ 2) ^ M := mul_pow _ _ _
          _ = (2 * (n : ℝ)) ^ M * ((inner ℂ (dirs b₀) ξ).re) ^ (2 * M) := by rw [← pow_mul, mul_comm 2 M]
          _ ≤ (2 * (n : ℝ)) ^ M * ∑ b : Fin n ⊕ Fin n, ((inner ℂ (dirs b) ξ).re) ^ (2 * M) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Finset.single_le_sum
                (f := fun b => ((inner ℂ (dirs b) ξ).re) ^ (2 * M))
                (fun b _ => ?_) (Finset.mem_univ b₀)
              rw [mul_comm 2 M, pow_mul]
              positivity
      have h1add_le : (1 + ‖ξ‖ ^ 2) ^ M ≤ (2 : ℝ) ^ M * (1 + (‖ξ‖ ^ 2) ^ M) := by
        rcases le_total (‖ξ‖ ^ 2) 1 with h1 | h1
        · calc (1 + ‖ξ‖ ^ 2) ^ M ≤ (1 + 1 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
            _ = (2 : ℝ) ^ M * 1 := by norm_num
            _ ≤ (2 : ℝ) ^ M * (1 + (‖ξ‖ ^ 2) ^ M) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                linarith [pow_nonneg (sq_nonneg ‖ξ‖) M]
        · calc (1 + ‖ξ‖ ^ 2) ^ M ≤ (‖ξ‖ ^ 2 + ‖ξ‖ ^ 2) ^ M :=
              pow_le_pow_left₀ (by positivity) (by linarith) M
            _ = (2 * ‖ξ‖ ^ 2) ^ M := by ring_nf
            _ = (2 : ℝ) ^ M * (‖ξ‖ ^ 2) ^ M := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ M * (1 + (‖ξ‖ ^ 2) ^ M) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                linarith
      calc (1 + ‖ξ‖ ^ 2) ^ M * ‖F ξ‖
          ≤ (2 : ℝ) ^ M * (1 + (‖ξ‖ ^ 2) ^ M) * ‖F ξ‖ :=
            mul_le_mul_of_nonneg_right h1add_le (norm_nonneg _)
        _ ≤ (2 : ℝ) ^ M * (1 + (2 * (n : ℝ)) ^ M * ∑ b, ((inner ℂ (dirs b) ξ).re) ^ (2 * M)) * ‖F ξ‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow_sq_le) (by positivity)) (norm_nonneg _)
        _ = (2 : ℝ) ^ M * (‖F ξ‖ + (2 * (n : ℝ)) ^ M * ∑ b, ((inner ℂ (dirs b) ξ).re) ^ (2 * M) * ‖F ξ‖) := by
            rw [mul_assoc ((2 : ℝ) ^ M)]
            congr 1
            rw [add_mul, one_mul, mul_assoc ((2 * (n : ℝ)) ^ M), Finset.sum_mul]
        _ = H_bd ξ := by
            dsimp only [H_bd]
            congr 3
            refine Finset.sum_congr rfl fun b _ => ?_
            exact hξ_b b
  have h_L1 : ∀ N : ℕ, Integrable (fun ξ : Cn n => ‖ξ‖ ^ N * ‖F ξ‖) volume := by
    intro N
    let w : Cn n → ℝ := fun ξ => ((1 : ℝ) + ‖ξ‖ ^ 2) ^ (-((n : ℝ) + 1))
    have hw_cont : Continuous w :=
      (continuous_const.add (continuous_norm.pow 2)).rpow continuous_const
        (fun ξ => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
    have hw_sq_int : Integrable (fun ξ : Cn n => (w ξ) ^ 2) volume := by
      have hlt : (Module.finrank ℝ (Cn n) : ℝ) < 4 * (n : ℝ) + 4 := by
        rw [finrank_real_cn_eq n]
        push_cast
        linarith
      have hir := integrable_rpow_neg_one_add_norm_sq (E := Cn n) (μ := volume) hlt
      refine hir.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only [w]
      rw [← Real.rpow_natCast (((1 : ℝ) + ‖ξ‖ ^ 2) ^ (-((n : ℝ) + 1))) 2,
        ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hw_lp : MemLp w 2 volume :=
      (memLp_two_iff_integrable_sq hw_cont.aestronglyMeasurable).mpr hw_sq_int
    let M : ℕ := N + n + 1
    have hg_lp : MemLp (fun ξ : Cn n => (1 + ‖ξ‖ ^ 2) ^ M * ‖F ξ‖) 2 volume := h_weight_L2 M
    have hwg_int : Integrable (fun ξ : Cn n => w ξ * ((1 + ‖ξ‖ ^ 2) ^ M * ‖F ξ‖)) volume :=
      hw_lp.integrable_mul hg_lp
    have h_aesm : AEStronglyMeasurable (fun ξ : Cn n => ‖ξ‖ ^ N * ‖F ξ‖) volume :=
      (continuous_norm.pow N).aestronglyMeasurable.mul hF_lp.aestronglyMeasurable.norm
    refine hwg_int.mono' h_aesm (Eventually.of_forall fun ξ => ?_)
    have hnn : 0 ≤ ‖ξ‖ ^ N * ‖F ξ‖ := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hpow_comb : w ξ * (1 + ‖ξ‖ ^ 2) ^ M = (1 + ‖ξ‖ ^ 2) ^ N := by
      dsimp only [w, M]
      rw [← Real.rpow_natCast (1 + ‖ξ‖ ^ 2) (N + n + 1),
        ← Real.rpow_add (by positivity : 0 < (1 : ℝ) + ‖ξ‖ ^ 2),
        ← Real.rpow_natCast (1 + ‖ξ‖ ^ 2) N]
      congr 1
      push_cast
      ring
    calc ‖ξ‖ ^ N * ‖F ξ‖
        ≤ (1 + ‖ξ‖ ^ 2) ^ N * ‖F ξ‖ :=
          mul_le_mul_of_nonneg_right (real_pow_le_one_add_sq_pow (norm_nonneg _) N) (norm_nonneg _)
      _ = w ξ * ((1 + ‖ξ‖ ^ 2) ^ M * ‖F ξ‖) := by
          rw [← hpow_comb, mul_assoc]
  let uSmooth : Cn n → ℂ := fun x => 𝓕 F (-x)
  have huSm_cd : ContDiff ℝ ∞ uSmooth := by
    have hcdF : ContDiff ℝ ∞ (𝓕 F) :=
      Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun k _ => h_L1 k
    exact hcdF.comp contDiff_neg
  refine ⟨uSmooth, huSm_cd, ?_⟩
  refine ae_eq_of_integral_contDiff_smul_eq (hu₀.locallyIntegrable (by norm_num))
    huSm_cd.continuous.locallyIntegrable fun g hg hgc => ?_
  let ψ : SchwartzMap (Cn n) ℂ :=
    (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hF_int : Integrable F volume :=
    (by simpa using h_L1 0 : Integrable (fun ξ => ‖F ξ‖) volume).mono'
      hF_lp.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)
  have hL : (∫ x, g x • u x) = (MeasureTheory.Lp.toTemperedDistribution u_Lp) ψ := by
    rw [MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hu₀.coeFn_toLp] with x hx
    rw [hx]
    change g x • u x = (g x : ℂ) • u x
    rw [Complex.real_smul, smul_eq_mul]
  have hTD : (MeasureTheory.Lp.toTemperedDistribution u_Lp) ψ =
      ∫ ξ, F ξ * (𝓕⁻ (ψ : Cn n → ℂ) ξ) := by
    have hinv : 𝓕⁻ (𝓕 u_Lp) = u_Lp := by simp
    have h1 : (MeasureTheory.Lp.toTemperedDistribution u_Lp) ψ =
        (𝓕⁻ (MeasureTheory.Lp.toTemperedDistribution (𝓕 u_Lp))) ψ := by
      conv_lhs => rw [← hinv]
      rw [← MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq (𝓕 u_Lp)]
    rw [h1, TemperedDistribution.fourierInv_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [SchwartzMap.fourierInv_coe, smul_eq_mul, mul_comm]
  have hFubini : (∫ ξ, F ξ * (𝓕⁻ (ψ : Cn n → ℂ) ξ)) = ∫ x, 𝓕⁻ F x * ψ x := by
    have hflip : (-innerₗ (Cn n)).flip = -innerₗ (Cn n) := by
      ext x y
      simp [real_inner_comm]
    have h_raw := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := -innerₗ (Cn n)) Real.continuous_fourierChar continuous_inner.neg hF_int ψ.integrable
    have h_lhs : (∫ ξ, (VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (Cn n)) F ξ) •
        (ψ : Cn n → ℂ) ξ) = ∫ x, 𝓕⁻ F x * ψ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      change 𝓕⁻ F x • ψ x = 𝓕⁻ F x * ψ x
      rw [smul_eq_mul]
    have h_rhs : (∫ x, F x • VectorFourier.fourierIntegral Real.fourierChar volume
        (-innerₗ (Cn n)).flip (ψ : Cn n → ℂ) x) = ∫ ξ, F ξ * (𝓕⁻ (ψ : Cn n → ℂ) ξ) := by
      rw [hflip]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      change F ξ • 𝓕⁻ (ψ : Cn n → ℂ) ξ = F ξ * 𝓕⁻ (ψ : Cn n → ℂ) ξ
      rw [smul_eq_mul]
    rw [h_lhs, h_rhs] at h_raw
    exact h_raw.symm
  have hR : (∫ x, 𝓕⁻ F x * ψ x) = ∫ x, g x • uSmooth x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.fourierInv_eq_fourier_neg]
    change uSmooth x * (g x : ℂ) = g x • uSmooth x
    rw [Complex.real_smul, mul_comm]
  rw [hL, hTD, hFubini, hR]

private lemma hasWeakDbarGlobal_of_contDiff_hasCompactSupport {u : PQForm n p q}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    HasWeakDbarGlobal u (dbarCoord u) := by
  refine ⟨fun I J' => CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
      (contDiff_coeff hu I J').continuous (hasCompactSupport_coeff huc I J'),
    fun I J => CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
      (contDiff_coeff (contDiff_dbarCoord hu) I J).continuous
      (hasCompactSupport_coeff (hasCompactSupport_dbarCoord huc) I J),
    fun I J ψ hψ hψc => ?_⟩
  have hψ2 : MemLp ψ 2 volume :=
    CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport hψ.continuous hψc
  have hdψ : ∀ k : Fin n, MemLp (dzbar k ψ) 2 volume := fun k =>
    CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
      (contDiffOn_univ.mp ((contDiffOn_univ.mpr hψ).dzbar isOpen_univ k)).continuous
      (hasCompactSupport_dzbar hψc k)
  have hdz_ibp : ∀ (k : Fin n) {a : Cn n → ℂ}, ContDiff ℝ ∞ a → HasCompactSupport a →
      (∫ z, dzbar k a z * ψ z) = -∫ z, a z * dzbar k ψ z := by
    intro k a ha hac
    have h1 := (CConvexGromov.Standard.Mkh.hasWeakDeriv_of_contDiff
      (ha.of_le (by simp)) hac (Cn.e k)).2.2 ψ hψ hψc
    have h2 := (CConvexGromov.Standard.Mkh.hasWeakDeriv_of_contDiff
      (ha.of_le (by simp)) hac (Complex.I • Cn.e k)).2.2 ψ hψ hψc
    have ha2 : MemLp a 2 volume :=
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport ha.continuous hac
    have hda1 : MemLp (fun z => fderiv ℝ a z (Cn.e k)) 2 volume :=
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (hac.fderiv_apply ℝ _)
    have hda2 : MemLp (fun z => fderiv ℝ a z (Complex.I • Cn.e k)) 2 volume :=
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (hac.fderiv_apply ℝ _)
    have hdψ1 : MemLp (fun z => fderiv ℝ ψ z (Cn.e k)) 2 volume :=
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hψc.fderiv_apply ℝ _)
    have hdψ2 : MemLp (fun z => fderiv ℝ ψ z (Complex.I • Cn.e k)) 2 volume :=
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hψc.fderiv_apply ℝ _)
    have hL : (∫ z, dzbar k a z * ψ z) = (1 / 2 : ℂ) *
        ((∫ z, fderiv ℝ a z (Cn.e k) * ψ z) +
          Complex.I * ∫ z, fderiv ℝ a z (Complex.I • Cn.e k) * ψ z) := by
      have hi1 : Integrable (fun z => fderiv ℝ a z (Cn.e k) * ψ z) volume := hda1.integrable_mul hψ2
      have hi2 : Integrable (fun z => (Complex.I * fderiv ℝ a z (Complex.I • Cn.e k)) * ψ z) volume :=
        (hda2.const_mul Complex.I).integrable_mul hψ2
      have hi2' : (∫ z, (Complex.I * fderiv ℝ a z (Complex.I • Cn.e k)) * ψ z) =
          Complex.I * ∫ z, fderiv ℝ a z (Complex.I • Cn.e k) * ψ z := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => by ring)
      trans (1 / 2 : ℂ) * ∫ z, (fderiv ℝ a z (Cn.e k) * ψ z +
          (Complex.I * fderiv ℝ a z (Complex.I • Cn.e k)) * ψ z)
      · rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [dzbar, dzbarDir]; ring
      · rw [integral_add hi1 hi2, hi2']
    have hR : (∫ z, a z * dzbar k ψ z) = (1 / 2 : ℂ) *
        ((∫ z, a z * fderiv ℝ ψ z (Cn.e k)) +
          Complex.I * ∫ z, a z * fderiv ℝ ψ z (Complex.I • Cn.e k)) := by
      have hi1 : Integrable (fun z => a z * fderiv ℝ ψ z (Cn.e k)) volume := ha2.integrable_mul hdψ1
      have hi2 : Integrable (fun z => Complex.I * (a z * fderiv ℝ ψ z (Complex.I • Cn.e k))) volume :=
        (ha2.integrable_mul hdψ2).const_mul Complex.I
      trans (1 / 2 : ℂ) * ∫ z, (a z * fderiv ℝ ψ z (Cn.e k) +
          Complex.I * (a z * fderiv ℝ ψ z (Complex.I • Cn.e k)))
      · rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [dzbar, dzbarDir]; ring
      · rw [integral_add hi1 hi2, integral_const_mul]
    rw [hL, hR]
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * Complex.I * h2
  have hi_k : ∀ k ∈ J.1.attach, Integrable (fun z => wedgeSign J.1 k.1 *
      (dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z * ψ z)) volume := fun k _ => by
    have hdz := CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
      (contDiffOn_univ.mp ((contDiffOn_univ.mpr (contDiff_coeff hu I
        (MultiIdx.erase J k.1 k.2))).dzbar isOpen_univ k.1)).continuous
      (hasCompactSupport_dzbar (hasCompactSupport_coeff huc I (MultiIdx.erase J k.1 k.2)) k.1)
    exact (hdz.integrable_mul hψ2).const_mul _
  trans koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      ∫ z, dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z * ψ z
  · trans koszulSign p * ∫ z, ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        (dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z * ψ z)
    · rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change PQForm.coeff (dbarCoord u) I J z * ψ z = _
      rw [dbarCoord_coeff, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    · rw [integral_finsetSum _ hi_k]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
  · rw [← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdz_ibp k.1 (contDiff_coeff hu I (MultiIdx.erase J k.1 k.2))
      (hasCompactSupport_coeff huc I (MultiIdx.erase J k.1 k.2)), mul_neg]

private lemma hasWeakDbarGlobal_unique {u : PQForm n p q} {F₁ F₂ : PQForm n p (q + 1)}
    (h₁ : HasWeakDbarGlobal u F₁) (h₂ : HasWeakDbarGlobal u F₂) :
    ∀ I J, PQForm.coeff F₁ I J =ᵐ[volume] PQForm.coeff F₂ I J := by
  intro I J
  have hloc : LocallyIntegrable (fun z => PQForm.coeff F₁ I J z - PQForm.coeff F₂ I J z) volume :=
    ((h₁.2.1 I J).sub (h₂.2.1 I J)).locallyIntegrable (by norm_num)
  have key : ∀ᵐ z ∂(volume : Measure (Cn n)),
      PQForm.coeff F₁ I J z - PQForm.coeff F₂ I J z = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ρ hρ hρc => ?_
    have hψ : ContDiff ℝ ∞ (fun z => (ρ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
    have hψc : HasCompactSupport (fun z => (ρ z : ℂ)) := hρc.comp_left Complex.ofReal_zero
    have hψ2 : MemLp (fun z => (ρ z : ℂ)) 2 volume :=
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport hψ.continuous hψc
    have heq : (∫ z, PQForm.coeff F₁ I J z * (ρ z : ℂ)) =
        ∫ z, PQForm.coeff F₂ I J z * (ρ z : ℂ) := by
      rw [h₁.2.2 I J _ hψ hψc, h₂.2.2 I J _ hψ hψc]
    have hsub : (∫ z, ρ z • (PQForm.coeff F₁ I J z - PQForm.coeff F₂ I J z)) =
        (∫ z, PQForm.coeff F₁ I J z * (ρ z : ℂ)) - ∫ z, PQForm.coeff F₂ I J z * (ρ z : ℂ) := by
      have hi1 : Integrable (fun z => PQForm.coeff F₁ I J z * (ρ z : ℂ)) volume :=
        (h₁.2.1 I J).integrable_mul hψ2
      have hi2 : Integrable (fun z => PQForm.coeff F₂ I J z * (ρ z : ℂ)) volume :=
        (h₂.2.1 I J).integrable_mul hψ2
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Complex.real_smul]; ring
    rw [hsub, heq, sub_self]
  filter_upwards [key] with z hz using sub_eq_zero.mp hz

private lemma hasWeakVartheta0Global_of_contDiff_hasCompactSupport {u : PQForm n p q}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    HasWeakVartheta0Global u (vartheta0 u) := by
  have hvt_cd : ContDiff ℝ ∞ (vartheta0 u) := by
    rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
    intro I K
    rw [contDiffOn_univ]
    have hce : PQForm.coeff (vartheta0 u) I K = fun z =>
        -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar u I k K) z := rfl
    rw [hce]
    refine contDiff_const.mul (ContDiff.sum fun k _ => ?_)
    have hpre_cd : ContDiff ℝ ∞ (PQForm.prependBar u I k K) := by
      by_cases hq : 1 ≤ q
      · by_cases hk : k ∈ K.1
        · have hz0 : PQForm.prependBar u I k K = 0 := by
            funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_of_mem, hk]
          rw [hz0]; exact contDiff_const
        · have heq : PQForm.prependBar u I k K = fun z =>
              wedgeSign K.1 k * PQForm.coeff u I (MultiIdx.insertPred hq k K hk) z := by
            funext z
            simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_of_notMem hq _ hk]
          rw [heq]
          exact contDiff_const.mul (contDiff_coeff hu I (MultiIdx.insertPred hq k K hk))
      · have hz0 : PQForm.prependBar u I k K = 0 := by
          funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff, hq]
        rw [hz0]; exact contDiff_const
    exact contDiffOn_univ.mp ((contDiffOn_univ.mpr hpre_cd).dz isOpen_univ k)
  have hvt_cs : HasCompactSupport (vartheta0 u) := by
    refine HasCompactSupport.of_support_subset_isCompact huc.isCompact fun z hz => ?_
    by_contra hzn
    apply hz
    apply FormFiber.ext
    intro I K
    change -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar u I k K) z = 0
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    have hts : tsupport (PQForm.prependBar u I k K) ⊆ tsupport u :=
      closure_mono fun y hy => by
        intro h0; apply hy
        change FormFiber.prependBar (u y) I k K = 0
        rw [h0]
        cases q with
        | zero => simp [FormFiber.prependBar, prependCoeff_zero]
        | succ r =>
          by_cases hk : k ∈ K.1
          · simp [FormFiber.prependBar, prependCoeff_succ, hk]
          · simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hk]
    exact image_eq_zero_of_notMem_tsupport fun hm => hzn (hts (tsupport_dz_subset k _ hm))
  refine ⟨fun I J => CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
      (contDiff_coeff hu I J).continuous (hasCompactSupport_coeff huc I J),
    fun I K => CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
      (contDiff_coeff hvt_cd I K).continuous (hasCompactSupport_coeff hvt_cs I K),
    fun ϕ hϕ hϕc => ?_⟩
  rcases q with _ | r
  · have hLHS0 : (fun z => orthoInner (dbarCoordPred (q := 0) ϕ z) (u z)) = 0 := by
      funext z
      have h0 : dbarCoordPred (q := 0) ϕ z = 0 := by
        apply FormFiber.ext; intro I J
        have hJe : J.1 = ∅ := Finset.card_eq_zero.mp J.2
        change koszulSign p * ∑ k ∈ J.1.attach, _ = 0
        rw [Finset.sum_eq_zero (fun k _ => False.elim (by simpa [hJe] using k.2)), mul_zero]
      rw [h0]; simp [orthoInner]
    have hRHS0 : (fun z => orthoInner (ϕ z) (vartheta0 (q := 0) u z)) = 0 := by
      funext z
      have h0 : vartheta0 (q := 0) u z = 0 := by
        apply FormFiber.ext; intro I K
        have hpre0 : ∀ k : Fin n, PQForm.prependBar (q := 0) u I k K = 0 := fun k => by
          funext y; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_zero]
        change -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := 0) u I k K) z = 0
        simp [hpre0, dz, dzDir]
      rw [h0]; simp [orthoInner]
    rw [hLHS0, hRHS0]
  · have hscalar_ibp : ∀ (k : Fin n) {a b : Cn n → ℂ},
        ContDiff ℝ ∞ a → HasCompactSupport a → ContDiff ℝ ∞ b → HasCompactSupport b →
        (∫ z, dzbar k a z * conj (b z)) = -∫ z, a z * conj (dz k b z) := by
      intro k a b ha hac hb hbc
      have hbc_cd : ContDiff ℝ ∞ (fun z => conj (b z)) := Complex.conjCLE.contDiff.comp hb
      have hbc_cs : HasCompactSupport (fun z => conj (b z)) := hbc.comp_left (map_zero _)
      have ha2 : MemLp a 2 volume :=
        CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport ha.continuous hac
      have hbc2 : MemLp (fun z => conj (b z)) 2 volume :=
        CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport hbc_cd.continuous hbc_cs
      have h1 := (CConvexGromov.Standard.Mkh.hasWeakDeriv_of_contDiff
        (ha.of_le (by simp)) hac (Cn.e k)).2.2 (fun z => conj (b z)) hbc_cd hbc_cs
      have h2 := (CConvexGromov.Standard.Mkh.hasWeakDeriv_of_contDiff
        (ha.of_le (by simp)) hac (Complex.I • Cn.e k)).2.2 (fun z => conj (b z)) hbc_cd hbc_cs
      have hda1 : MemLp (fun z => fderiv ℝ a z (Cn.e k)) 2 volume :=
        CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
          ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (hac.fderiv_apply ℝ _)
      have hda2 : MemLp (fun z => fderiv ℝ a z (Complex.I • Cn.e k)) 2 volume :=
        CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
          ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (hac.fderiv_apply ℝ _)
      have hdbc1 : MemLp (fun z => fderiv ℝ (fun y => conj (b y)) z (Cn.e k)) 2 volume :=
        CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
          ((hbc_cd.continuous_fderiv (by simp)).clm_apply continuous_const) (hbc_cs.fderiv_apply ℝ _)
      have hdbc2 : MemLp (fun z => fderiv ℝ (fun y => conj (b y)) z (Complex.I • Cn.e k)) 2 volume :=
        CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
          ((hbc_cd.continuous_fderiv (by simp)).clm_apply continuous_const) (hbc_cs.fderiv_apply ℝ _)
      have hL : (∫ z, dzbar k a z * conj (b z)) = (1 / 2 : ℂ) *
          ((∫ z, fderiv ℝ a z (Cn.e k) * conj (b z)) +
            Complex.I * ∫ z, fderiv ℝ a z (Complex.I • Cn.e k) * conj (b z)) := by
        have hi1 : Integrable (fun z => fderiv ℝ a z (Cn.e k) * conj (b z)) volume :=
          hda1.integrable_mul hbc2
        have hi2 : Integrable (fun z => (Complex.I * fderiv ℝ a z (Complex.I • Cn.e k)) * conj (b z)) volume :=
          (hda2.const_mul Complex.I).integrable_mul hbc2
        have hi2' : (∫ z, (Complex.I * fderiv ℝ a z (Complex.I • Cn.e k)) * conj (b z)) =
            Complex.I * ∫ z, fderiv ℝ a z (Complex.I • Cn.e k) * conj (b z) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z => by ring)
        trans (1 / 2 : ℂ) * ∫ z, (fderiv ℝ a z (Cn.e k) * conj (b z) +
            (Complex.I * fderiv ℝ a z (Complex.I • Cn.e k)) * conj (b z))
        · rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [dzbar, dzbarDir]; ring
        · rw [integral_add hi1 hi2, hi2']
      have hR : (∫ z, a z * conj (dz k b z)) = (1 / 2 : ℂ) *
          ((∫ z, a z * fderiv ℝ (fun y => conj (b y)) z (Cn.e k)) +
            Complex.I * ∫ z, a z * fderiv ℝ (fun y => conj (b y)) z (Complex.I • Cn.e k)) := by
        have hi1 : Integrable (fun z => a z * fderiv ℝ (fun y => conj (b y)) z (Cn.e k)) volume :=
          ha2.integrable_mul hdbc1
        have hi2 : Integrable (fun z =>
            Complex.I * (a z * fderiv ℝ (fun y => conj (b y)) z (Complex.I • Cn.e k))) volume :=
          (ha2.integrable_mul hdbc2).const_mul Complex.I
        trans (1 / 2 : ℂ) * ∫ z, (a z * fderiv ℝ (fun y => conj (b y)) z (Cn.e k) +
            Complex.I * (a z * fderiv ℝ (fun y => conj (b y)) z (Complex.I • Cn.e k)))
        · rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          have hcj : conj (dz k b z) = dzbar k (fun y => conj (b y)) z :=
            Catlin.conj_dzDir (Cn.e k) b z
          rw [hcj]
          simp only [dzbar, dzbarDir]; ring
        · rw [integral_add hi1 hi2, integral_const_mul]
      rw [hL, hR]
      linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * Complex.I * h2
    let ϕ' : PQForm n p r := ϕ
    have hϕ' : ContDiff ℝ ∞ ϕ' := hϕ
    have hϕ'c : HasCompactSupport ϕ' := hϕc
    have hdϕ_cd := contDiff_dbarCoord hϕ'
    have hdϕ_cs := hasCompactSupport_dbarCoord hϕ'c
    have hiL : ∀ I J, Integrable (fun z =>
        PQForm.coeff (dbarCoord ϕ') I J z * conj (PQForm.coeff u I J z)) volume := fun I J =>
      (CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        (contDiff_coeff hdϕ_cd I J).continuous (hasCompactSupport_coeff hdϕ_cs I J)).integrable_mul
        (CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
          (contDiff_coeff hu I J).continuous (hasCompactSupport_coeff huc I J)).star
    have hiR : ∀ I K, Integrable (fun z =>
        PQForm.coeff ϕ' I K z * conj (PQForm.coeff (vartheta0 (q := r + 1) u) I K z)) volume :=
      fun I K =>
      (CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        (contDiff_coeff hϕ' I K).continuous (hasCompactSupport_coeff hϕ'c I K)).integrable_mul
        (CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
          (contDiff_coeff hvt_cd I K).continuous (hasCompactSupport_coeff hvt_cs I K)).star
    have hsumL : (∫ z, orthoInner (dbarCoordPred (q := r + 1) ϕ' z) (u z)) =
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1),
          ∫ z, PQForm.coeff (dbarCoord ϕ') I J z * conj (PQForm.coeff u I J z) := by
      unfold orthoInner
      change (∫ z, ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1),
          PQForm.coeff (dbarCoord ϕ') I J z * conj (PQForm.coeff u I J z)) = _
      rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hiL I J]
      exact Finset.sum_congr rfl fun I _ => integral_finsetSum _ fun J _ => hiL I J
    have hsumR : (∫ z, orthoInner (ϕ' z) (vartheta0 (q := r + 1) u z)) =
        ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
          ∫ z, PQForm.coeff ϕ' I K z * conj (PQForm.coeff (vartheta0 (q := r + 1) u) I K z) := by
      unfold orthoInner
      change (∫ z, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
          PQForm.coeff ϕ' I K z * conj (PQForm.coeff (vartheta0 (q := r + 1) u) I K z)) = _
      rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun K _ => hiR I K]
      exact Finset.sum_congr rfl fun I _ => integral_finsetSum _ fun K _ => hiR I K
    rw [show (∫ z, orthoInner (dbarCoordPred (q := r + 1) ϕ z) (u z)) =
        ∫ z, orthoInner (dbarCoordPred (q := r + 1) ϕ' z) (u z) from rfl,
      show (∫ z, orthoInner (ϕ z) (vartheta0 (q := r + 1) u z)) =
        ∫ z, orthoInner (ϕ' z) (vartheta0 (q := r + 1) u z) from rfl,
      hsumL, hsumR]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hi_termL : ∀ (J : MultiIdx n (r + 1)), ∀ k ∈ J.1.attach,
        Integrable (fun z => wedgeSign J.1 k.1 *
          (dzbar k.1 (PQForm.coeff ϕ' I (MultiIdx.erase J k.1 k.2)) z *
            conj (PQForm.coeff u I J z))) volume := fun J k _ => by
      have h1 := CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        (contDiffOn_univ.mp ((contDiffOn_univ.mpr (contDiff_coeff hϕ' I
          (MultiIdx.erase J k.1 k.2))).dzbar isOpen_univ k.1)).continuous
        (hasCompactSupport_dzbar (hasCompactSupport_coeff hϕ'c I (MultiIdx.erase J k.1 k.2)) k.1)
      have h2 := (CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        (contDiff_coeff hu I J).continuous (hasCompactSupport_coeff huc I J)).star
      exact (h1.integrable_mul h2).const_mul _
    have hL_I : (∑ J : MultiIdx n (r + 1),
          ∫ z, PQForm.coeff (dbarCoord ϕ') I J z * conj (PQForm.coeff u I J z)) =
        koszulSign p * ∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * ∫ z, dzbar k.1 (PQForm.coeff ϕ' I (MultiIdx.erase J k.1 k.2)) z *
            conj (PQForm.coeff u I J z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      trans koszulSign p * ∫ z, ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          (dzbar k.1 (PQForm.coeff ϕ' I (MultiIdx.erase J k.1 k.2)) z *
            conj (PQForm.coeff u I J z))
      · rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [dbarCoord_coeff, mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      · rw [integral_finsetSum _ (hi_termL J)]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
    have hR_I : (∑ K : MultiIdx n r,
          ∫ z, PQForm.coeff ϕ' I K z * conj (PQForm.coeff (vartheta0 (q := r + 1) u) I K z)) =
        -koszulSign p * ∑ K : MultiIdx n r, ∑ k : Fin n,
          ∫ z, PQForm.coeff ϕ' I K z *
            conj (dz k (PQForm.prependBar (q := r + 1) u I k K) z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      have hc_pre : ∀ k : Fin n, ContDiff ℝ ∞ (PQForm.prependBar (q := r + 1) u I k K) ∧
          HasCompactSupport (PQForm.prependBar (q := r + 1) u I k K) := fun k => by
        by_cases hk : k ∈ K.1
        · have hz0 : PQForm.prependBar (q := r + 1) u I k K = 0 := by
            funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
          rw [hz0]; exact ⟨contDiff_const, HasCompactSupport.zero⟩
        · have heq : PQForm.prependBar (q := r + 1) u I k K = fun z =>
              wedgeSign K.1 k * PQForm.coeff u I (MultiIdx.insert k K hk) z := by
            funext z
            simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
              formCoeffExt_of_notMem _ hk]
          rw [heq]
          exact ⟨contDiff_const.mul (contDiff_coeff hu I (MultiIdx.insert k K hk)),
            (hasCompactSupport_coeff huc I (MultiIdx.insert k K hk)).mul_left⟩
      have hi_k : ∀ k : Fin n, Integrable (fun z => PQForm.coeff ϕ' I K z *
          conj (dz k (PQForm.prependBar (q := r + 1) u I k K) z)) volume := fun k => by
        have h1 := CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
          (contDiff_coeff hϕ' I K).continuous (hasCompactSupport_coeff hϕ'c I K)
        have h2 := (CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
          (contDiffOn_univ.mp ((contDiffOn_univ.mpr (hc_pre k).1).dz isOpen_univ k)).continuous
          (hasCompactSupport_dz (hc_pre k).2 k)).star
        exact h1.integrable_mul h2
      trans (-koszulSign p) * ∫ z, ∑ k : Fin n, PQForm.coeff ϕ' I K z *
          conj (dz k (PQForm.prependBar (q := r + 1) u I k K) z)
      · rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        have hc_vt : PQForm.coeff (vartheta0 (q := r + 1) u) I K z =
            -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := r + 1) u I k K) z := rfl
        rw [hc_vt, map_mul, map_neg, conj_koszulSign, map_sum]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · rw [integral_finsetSum _ fun k _ => hi_k k]
    rw [hL_I, hR_I, MultiIdx.sum_attach_eq_sum_insert (n := n) (q := r)
      (fun k J hk => wedgeSign J.1 k *
        ∫ z, dzbar k (PQForm.coeff ϕ' I (MultiIdx.erase J k hk)) z * conj (PQForm.coeff u I J z))]
    rw [neg_mul, ← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ K.1
    · have hp0 : PQForm.prependBar (q := r + 1) u I k K = 0 := by
        funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
      simp only [hk, not_true_eq_false, ↓reduceDIte, hp0]
      simp [dz, dzDir]
    · simp only [hk, not_false_eq_true, ↓reduceDIte, MultiIdx.erase_insert]
      have hws : wedgeSign (MultiIdx.insert k K hk).1 k = wedgeSign K.1 k := by
        change wedgeSign (Insert.insert k K.1) k = wedgeSign K.1 k
        exact wedgeSign_insert_self K.1 k
      have hpre_k : PQForm.prependBar (q := r + 1) u I k K = fun z =>
          wedgeSign K.1 k * PQForm.coeff u I (MultiIdx.insert k K hk) z := by
        funext z
        simp only [PQForm.prependBar_apply, FormFiber.prependBar, prependCoeff_succ,
          formCoeffExt_of_notMem _ hk]
        rfl
      have hdz_cm : dz k (fun z => wedgeSign K.1 k *
            PQForm.coeff u I (MultiIdx.insert k K hk) z) =
          fun z => wedgeSign K.1 k * dz k (PQForm.coeff u I (MultiIdx.insert k K hk)) z := by
        funext z
        have hd := (contDiff_coeff hu I (MultiIdx.insert k K hk)).differentiable (by simp) z
        simp only [dz, dzDir, CConvexGromov.fderiv_const_mul_apply _ hd]
        ring
      rw [hws, hpre_k, hdz_cm]
      have hibp := hscalar_ibp k (contDiff_coeff hϕ' I K) (hasCompactSupport_coeff hϕ'c I K)
        (contDiff_coeff hu I (MultiIdx.insert k K hk))
        (hasCompactSupport_coeff huc I (MultiIdx.insert k K hk))
      have hconj_pull : (∫ z, PQForm.coeff ϕ' I K z *
            conj (wedgeSign K.1 k * dz k (PQForm.coeff u I (MultiIdx.insert k K hk)) z)) =
          wedgeSign K.1 k * ∫ z, PQForm.coeff ϕ' I K z *
            conj (dz k (PQForm.coeff u I (MultiIdx.insert k K hk)) z) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [map_mul, conj_wedgeSign]
        ring
      rw [hconj_pull, hibp]
      ring

private lemma hasWeakVartheta0Global_unique {u : PQForm n p q} {H₁ H₂ : PQForm n p (q - 1)}
    (h₁ : HasWeakVartheta0Global u H₁) (h₂ : HasWeakVartheta0Global u H₂) :
    ∀ I K, PQForm.coeff H₁ I K =ᵐ[volume] PQForm.coeff H₂ I K := by
  intro I K
  have hloc : LocallyIntegrable (fun z =>
      conj (PQForm.coeff H₁ I K z - PQForm.coeff H₂ I K z)) volume :=
    ((h₁.2.1 I K).sub (h₂.2.1 I K)).star.locallyIntegrable (by norm_num)
  have key : ∀ᵐ z ∂(volume : Measure (Cn n)),
      conj (PQForm.coeff H₁ I K z - PQForm.coeff H₂ I K z) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ρ hρ hρc => ?_
    let ϕ : PQForm n p (q - 1) := fun z => FormFiber.ofCoeff fun I' K' =>
      if I' = I ∧ K' = K then (ρ z : ℂ) else 0
    have hϕ : ContDiff ℝ ∞ ϕ := by
      rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
      intro I' K'
      rw [contDiffOn_univ]
      have hce : PQForm.coeff ϕ I' K' = fun z => if I' = I ∧ K' = K then (ρ z : ℂ) else 0 := rfl
      rw [hce]
      split_ifs
      · exact Complex.ofRealCLM.contDiff.comp hρ
      · exact contDiff_const
    have hϕc : HasCompactSupport ϕ := by
      refine HasCompactSupport.of_support_subset_isCompact hρc.isCompact fun z hz => ?_
      by_contra hzn
      apply hz
      apply FormFiber.ext
      intro I' K'
      have hρ0 : ρ z = 0 := image_eq_zero_of_notMem_tsupport hzn
      change (if I' = I ∧ K' = K then (ρ z : ℂ) else 0) = 0
      simp [hρ0]
    have h1 := h₁.2.2 ϕ hϕ hϕc
    have h2 := h₂.2.2 ϕ hϕ hϕc
    have heq : (∫ z, orthoInner (ϕ z) (H₁ z)) = ∫ z, orthoInner (ϕ z) (H₂ z) := by
      rw [← h1, ← h2]
    have hpt : ∀ (H : PQForm n p (q - 1)) z,
        orthoInner (ϕ z) (H z) = (ρ z : ℂ) * conj (PQForm.coeff H I K z) := fun H z => by
      unfold orthoInner
      rw [Finset.sum_eq_single I (fun I' _ hI' => Finset.sum_eq_zero fun K' _ => by
            change (if I' = I ∧ K' = K then (ρ z : ℂ) else 0) * _ = 0
            simp [hI'])
          (fun h => False.elim (h (Finset.mem_univ I)))]
      rw [Finset.sum_eq_single K (fun K' _ hK' => by
            change (if I = I ∧ K' = K then (ρ z : ℂ) else 0) * _ = 0
            simp [hK'])
          (fun h => False.elim (h (Finset.mem_univ K)))]
      change (if I = I ∧ K = K then (ρ z : ℂ) else 0) * conj (PQForm.coeff H I K z) = _
      simp
    simp_rw [hpt] at heq
    have hρ2 : MemLp (fun z => (ρ z : ℂ)) 2 volume :=
      CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport
        (Complex.ofRealCLM.contDiff.comp hρ).continuous (hρc.comp_left Complex.ofReal_zero)
    have hsub : (∫ z, ρ z • conj (PQForm.coeff H₁ I K z - PQForm.coeff H₂ I K z)) =
        (∫ z, (ρ z : ℂ) * conj (PQForm.coeff H₁ I K z)) -
          ∫ z, (ρ z : ℂ) * conj (PQForm.coeff H₂ I K z) := by
      have hi1 : Integrable (fun z => (ρ z : ℂ) * conj (PQForm.coeff H₁ I K z)) volume :=
        hρ2.integrable_mul (h₁.2.1 I K).star
      have hi2 : Integrable (fun z => (ρ z : ℂ) * conj (PQForm.coeff H₂ I K z)) volume :=
        hρ2.integrable_mul (h₂.2.1 I K).star
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Complex.real_smul, map_sub]
      ring
    rw [hsub, heq, sub_self]
  filter_upwards [key] with z hz
  have hc0 : conj (PQForm.coeff H₁ I K z - PQForm.coeff H₂ I K z) = 0 := hz
  have hz' := congrArg conj hc0
  rw [Complex.conj_conj, map_zero] at hz'
  exact sub_eq_zero.mp hz'

open Classical in
/-- **Interior elliptic regularity (`found:W9-elliptic`)**: on an open set `U ⊆ ℂⁿ` with smooth
Hermitian metric `G` (positive definite everywhere on `U`) and smooth positive density `κ`,
if `v ∈ L²_loc(U)` solves `∂̄ v = f` and `ϑ_g v = h` distributionally on `U` with `f, h ∈ C^∞(U)`,
then `v` agrees a.e. on `U` with a `C^∞(U)` form `v'` satisfying `dbarCoord v' = f` and
`formalAdjointCoord G κ v' = h` pointwise everywhere on `U`. -/
theorem ellipticInterior {U : Set (Cn n)} (hU : IsOpen U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ} {κ : Cn n → ℝ}
    (hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {v : PQForm n p s} {f : PQForm n p (s + 1)} {h : PQForm n p (s - 1)}
    (hv : IsL2LocForm U v) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (hw_db : IsWeakDbarOn U v f) (hw_vt : IsWeakVarthetaOn U G κ v h) :
    ∃ v' : PQForm n p s, (∀ᵐ z ∂(volume.restrict U), v' z = v z) ∧
      ContDiffOn ℝ ∞ v' U ∧
      (∀ z ∈ U, dbarCoord v' z = f z ∧ formalAdjointCoord G κ v' z = h z) := by
  have hlocal : ∀ z₀ ∈ U, ∃ (W : Set (Cn n)) (w : PQForm n p s),
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ w ∧ (∀ᵐ z, z ∈ W → w z = v z) := by
    intro z₀ hz₀
    obtain ⟨r, hr, hrU, C, hC, hGarding⟩ :=
      garding_ball hU hz₀ hG hG_pos hκ hκ_pos (p := p) (s := s)
    obtain ⟨χ, hχ, hχc, hχB, _, V, hV, hz₀V, hχ_val⟩ :=
      CConvexGromov.Paper.k35_urysohn isCompact_singleton Metric.isOpen_ball
        (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr))
    have hhk : ∀ k : ℕ, HasWeakReg k (fun z => (χ z : ℂ) • v z) := fun k =>
      hk_ball_of_weak hU hr hrU hG hG_pos hκ hκ_pos hC hGarding hv hf hh hw_db hw_vt k χ hχ hχc hχB
    have hsm : ∀ a : FormIdx n p s, ∃ w_a : Cn n → ℂ,
        ContDiff ℝ ∞ w_a ∧ PQForm.coeff (fun z => (χ z : ℂ) • v z) a.1 a.2 =ᵐ[volume] w_a :=
      fun a => smooth_of_forall_hasWeakRegFn fun k => hhk k a.1 a.2
    let w : PQForm n p s := fun z => FormFiber.ofCoeff fun I J => (hsm (I, J)).choose z
    have hw_cd : ContDiff ℝ ∞ w := by
      rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
      intro I J
      rw [contDiffOn_univ]
      have hce : PQForm.coeff w I J = (hsm (I, J)).choose := by funext z; rfl
      rw [hce]
      exact (hsm (I, J)).choose_spec.1
    have hW_open : IsOpen (V ∩ Metric.ball z₀ r) := hV.inter Metric.isOpen_ball
    have hz₀W : z₀ ∈ V ∩ Metric.ball z₀ r := ⟨hz₀V (Set.mem_singleton z₀), Metric.mem_ball_self hr⟩
    have hWU : V ∩ Metric.ball z₀ r ⊆ U := Set.inter_subset_right.trans hrU
    have hw_ae : ∀ᵐ z, z ∈ V ∩ Metric.ball z₀ r → w z = v z := by
      have hall : ∀ᵐ z, ∀ a : FormIdx n p s,
          PQForm.coeff (fun z => (χ z : ℂ) • v z) a.1 a.2 z = (hsm a).choose z :=
        ae_all_iff.mpr fun a => (hsm a).choose_spec.2
      filter_upwards [hall] with z hz hzW
      apply FormFiber.ext
      intro I J
      have hc := (hz (I, J)).symm
      have hχ1 : χ z = 1 := hχ_val z hzW.1
      dsimp only [w]
      change FormFiber.coeff (FormFiber.ofCoeff _) I J = _
      rw [FormFiber.coeff_ofCoeff]
      simpa [hχ1] using hc
    exact ⟨V ∩ Metric.ball z₀ r, w, hW_open, hz₀W, hWU, hw_cd, hw_ae⟩
  choose W_loc w_loc hW_open hz_W hWU hw_cd hw_ae using hlocal
  let v' : PQForm n p s := fun z => if hz : z ∈ U then w_loc z hz z else 0
  have hv'_loc : ∀ (z₀ : Cn n) (hz₀ : z₀ ∈ U) (y : Cn n),
      y ∈ W_loc z₀ hz₀ → v' y = w_loc z₀ hz₀ y := by
    intro z₀ hz₀ y hyW
    have hyU : y ∈ U := hWU z₀ hz₀ hyW
    let O : Set (Cn n) := W_loc z₀ hz₀ ∩ W_loc y hyU
    have hO_open : IsOpen O := (hW_open z₀ hz₀).inter (hW_open y hyU)
    have hyO : y ∈ O := ⟨hyW, hz_W y hyU⟩
    have hae_O : w_loc z₀ hz₀ =ᵐ[volume.restrict O] w_loc y hyU := by
      rw [EventuallyEq, ae_restrict_iff' hO_open.measurableSet]
      filter_upwards [hw_ae z₀ hz₀, hw_ae y hyU] with z hz1 hz2 hzO
      rw [hz1 hzO.1, hz2 hzO.2]
    have heqOn := Measure.eqOn_open_of_ae_eq hae_O hO_open
      (hw_cd z₀ hz₀).continuous.continuousOn (hw_cd y hyU).continuous.continuousOn
    have hpt := heqOn hyO
    simp only [v', hyU, ↓reduceDIte]
    exact hpt.symm
  have hv'_cd : ContDiffOn ℝ ∞ v' U := by
    refine contDiffOn_of_locally_contDiffOn fun z₀ hz₀ => ?_
    refine ⟨W_loc z₀ hz₀, hW_open z₀ hz₀, hz_W z₀ hz₀, ?_⟩
    exact (hw_cd z₀ hz₀).contDiffOn.congr fun y hy => hv'_loc z₀ hz₀ y hy.2
  have hv'_ae : ∀ᵐ z ∂(volume.restrict U), v' z = v z := by
    rw [ae_restrict_iff' hU.measurableSet]
    let fam : {z : Cn n // z ∈ U} → Set (Cn n) := fun p => W_loc p.1 p.2
    obtain ⟨T, hTc, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable fam fun p => hW_open p.1 p.2
    have hU_sub : U ⊆ ⋃ p ∈ T, fam p := by
      rw [hT_eq]
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hz_W z hz⟩
    have h_ae_T : ∀ᵐ z, ∀ p : T, z ∈ fam p.1 → v' z = v z := by
      have : Countable T := hTc.to_subtype
      refine ae_all_iff.mpr fun p => ?_
      filter_upwards [hw_ae p.1.1 p.1.2] with z hz hzp
      rw [hv'_loc p.1.1 p.1.2 z hzp, hz hzp]
    filter_upwards [h_ae_T] with z hz hzU
    obtain ⟨p, hpT, hzp⟩ := Set.mem_iUnion₂.mp (hU_sub hzU)
    exact hz ⟨p, hpT⟩ hzp
  refine ⟨v', hv'_ae, hv'_cd, fun z₀ hz₀ => ?_⟩
  have hf_loc : IsL2LocForm U f := isL2LocForm_of_contDiffOn hU hf
  have hh_loc : IsL2LocForm U h := isL2LocForm_of_contDiffOn hU hh
  obtain ⟨χ, hχ, hχc, hχU, _, V, hV, hz₀V, hχ_val⟩ :=
    CConvexGromov.Paper.k35_urysohn isCompact_singleton hU (Set.singleton_subset_iff.mpr hz₀)
  have hχℂ : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hχℂc : HasCompactSupport (fun z => (χ z : ℂ)) := hχc.comp_left Complex.ofReal_zero
  have hχℂU : tsupport (fun z => (χ z : ℂ)) ⊆ U :=
    (closure_mono fun z hz => by simpa using hz).trans hχU
  have hVO_open : IsOpen (V ∩ U) := hV.inter hU
  have hz₀_VO : z₀ ∈ V ∩ U := ⟨hz₀V (Set.mem_singleton z₀), hz₀⟩
  have hdb_eq : dbarCoord v' z₀ = f z₀ := by
    let u_χ : PQForm n p s := fun z => (χ z : ℂ) • v' z
    have hu_χ_cd : ContDiff ℝ ∞ u_χ := by
      rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
      intro I J
      rw [contDiffOn_univ]
      have ⟨hcd, _⟩ := contDiff_mul_contDiffOn hU hχℂ hχℂc hχℂU
        ((PQForm.contDiffOn_iff_coeff v' U).mp hv'_cd I J)
      exact hcd
    have hu_χ_cs : HasCompactSupport u_χ :=
      HasCompactSupport.of_support_subset_isCompact hχc.isCompact fun z hz => by
        by_contra hzn
        apply hz
        simp [u_χ, image_eq_zero_of_notMem_tsupport hzn]
    have hw1 : HasWeakDbarGlobal u_χ (dbarCoord u_χ) :=
      hasWeakDbarGlobal_of_contDiff_hasCompactSupport hu_χ_cd hu_χ_cs
    have hw2_v := hasWeakDbarGlobal_cut hU hv hf_loc hw_db hχ hχc hχU
    have hu_ae : ∀ I J, PQForm.coeff (fun z => (χ z : ℂ) • v z) I J =ᵐ[volume]
        PQForm.coeff u_χ I J := by
      intro I J
      have hae_v : ∀ᵐ z, z ∈ U → v' z = v z := by
        rw [← ae_restrict_iff' hU.measurableSet]; exact hv'_ae
      filter_upwards [hae_v] with z hz
      by_cases hzU : z ∈ U
      · change (χ z : ℂ) * FormFiber.coeff (v z) I J = (χ z : ℂ) * FormFiber.coeff (v' z) I J
        rw [hz hzU]
      · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzU (hχU hm)
        change (χ z : ℂ) * FormFiber.coeff (v z) I J = (χ z : ℂ) * FormFiber.coeff (v' z) I J
        simp [hχ0]
    have hw2 : HasWeakDbarGlobal u_χ (cutDbarRHS χ v f) := hw2_v.congr_ae_left hu_ae
    have h_ae_coeff := hasWeakDbarGlobal_unique hw1 hw2
    apply FormFiber.ext
    intro I J
    have hae_VO : PQForm.coeff (dbarCoord v') I J =ᵐ[volume.restrict (V ∩ U)] PQForm.coeff f I J := by
      rw [EventuallyEq, ae_restrict_iff' hVO_open.measurableSet]
      filter_upwards [h_ae_coeff I J] with z hz hzVO
      have hv_eq : u_χ =ᶠ[𝓝 z] v' := by
        filter_upwards [hVO_open.mem_nhds hzVO] with y hy
        simp [u_χ, hχ_val y hy.1]
      have hdz_eq : ∀ (k : Fin n) (K' : MultiIdx n s),
          dzbar k (PQForm.coeff u_χ I K') z = dzbar k (PQForm.coeff v' I K') z := fun k K' => by
        have hcf_ev : PQForm.coeff u_χ I K' =ᶠ[𝓝 z] PQForm.coeff v' I K' := by
          filter_upwards [hv_eq] with y hy
          change FormFiber.coeff (u_χ y) I K' = FormFiber.coeff (v' y) I K'
          rw [hy]
        simp only [dzbar, dzbarDir, hcf_ev.fderiv_eq]
      have hdb_z : PQForm.coeff (dbarCoord u_χ) I J z = PQForm.coeff (dbarCoord v') I J z := by
        rw [dbarCoord_coeff, dbarCoord_coeff]
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [hdz_eq k.1 (MultiIdx.erase J k.1 k.2)]
      have hcut_z : PQForm.coeff (cutDbarRHS χ v f) I J z = PQForm.coeff f I J z := by
        have hχ_ev : (fun y => (χ y : ℂ)) =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
          filter_upwards [hV.mem_nhds hzVO.1] with y hy; simp [hχ_val y hy]
        have hdz0 : ∀ k : Fin n, dzbar k (fun y => (χ y : ℂ)) z = 0 := fun k => by
          have hf0 : fderiv ℝ (fun y => (χ y : ℂ)) z = 0 := by
            rw [hχ_ev.fderiv_eq]; simp
          simp [dzbar, dzbarDir, hf0]
        change (χ z : ℂ) * PQForm.coeff f I J z + koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 (fun y => (χ y : ℂ)) z *
              PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z = PQForm.coeff f I J z
        simp [hχ_val z hzVO.1, hdz0]
      rw [← hdb_z, hz, hcut_z]
    have hdb_cont : ContinuousOn (PQForm.coeff (dbarCoord v') I J) (V ∩ U) := by
      have hdb_cd : ContDiffOn ℝ ∞ (dbarCoord v') (V ∩ U) := by
        rw [PQForm.contDiffOn_iff_coeff]
        intro I' J'
        have hce : PQForm.coeff (dbarCoord v') I' J' = fun z =>
            koszulSign p * ∑ k ∈ J'.1.attach, wedgeSign J'.1 k.1 *
              dzbar k.1 (PQForm.coeff v' I' (MultiIdx.erase J' k.1 k.2)) z := by
          funext z; exact dbarCoord_coeff v' I' J' z
        rw [hce]
        refine contDiffOn_const.mul (ContDiffOn.sum fun k _ => ?_)
        exact contDiffOn_const.mul
          ((((PQForm.contDiffOn_iff_coeff v' U).mp hv'_cd I'
            (MultiIdx.erase J' k.1 k.2)).mono Set.inter_subset_right).dzbar hVO_open k.1)
      exact ((PQForm.contDiffOn_iff_coeff (dbarCoord v') (V ∩ U)).mp hdb_cd I J).continuousOn
    have hf_cont : ContinuousOn (PQForm.coeff f I J) (V ∩ U) :=
      (((PQForm.contDiffOn_iff_coeff f U).mp hf I J).mono Set.inter_subset_right).continuousOn
    exact Measure.eqOn_open_of_ae_eq hae_VO hVO_open hdb_cont hf_cont hz₀_VO
  have hvt_eq : formalAdjointCoord G κ v' z₀ = h z₀ := by
    let u_χ : PQForm n p s := fun z => (χ z : ℂ) • vtilde G κ v' z
    have hu_χ_cd : ContDiff ℝ ∞ u_χ := by
      rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
      intro I J
      rw [contDiffOn_univ]
      have hce : PQForm.coeff u_χ I J = fun z => ∑ b : FormIdx n p s,
          ((χ z : ℂ) * SharpMat G κ z (I, J) b) * PQForm.coeff v' b.1 b.2 z := by
        funext z
        change (χ z : ℂ) * PQForm.coeff (vtilde G κ v') I J z = _
        rw [coeff_vtilde, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have hce2 : PQForm.coeff u_χ I J = fun z => ∑ b : FormIdx n p s,
          (χ z : ℂ) * (SharpMat G κ z (I, J) b * PQForm.coeff v' b.1 b.2 z) := by
        funext z; rw [hce]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hce2]
      refine ContDiff.sum fun b _ => ?_
      have hprod_cd : ContDiffOn ℝ ∞
          (fun z => SharpMat G κ z (I, J) b * PQForm.coeff v' b.1 b.2 z) U :=
        (contDiffOn_SharpMat hG hG_pos hκ (I, J) b).mul
          ((PQForm.contDiffOn_iff_coeff v' U).mp hv'_cd b.1 b.2)
      exact (contDiff_mul_contDiffOn hU hχℂ hχℂc hχℂU hprod_cd).1
    have hu_χ_cs : HasCompactSupport u_χ :=
      HasCompactSupport.of_support_subset_isCompact hχc.isCompact fun z hz => by
        by_contra hzn
        apply hz
        simp [u_χ, image_eq_zero_of_notMem_tsupport hzn]
    have hw1 : HasWeakVartheta0Global u_χ (vartheta0 u_χ) :=
      hasWeakVartheta0Global_of_contDiff_hasCompactSupport hu_χ_cd hu_χ_cs
    have hw2_v := hasWeakVartheta0Global_cut hU hG hG_pos hκ hv hh_loc hw_vt hχ hχc hχU
    have hu_ae : ∀ I J, PQForm.coeff (fun z => (χ z : ℂ) • vtilde G κ v z) I J =ᵐ[volume]
        PQForm.coeff u_χ I J := by
      intro I J
      have hae_v : ∀ᵐ z, z ∈ U → v' z = v z := by
        rw [← ae_restrict_iff' hU.measurableSet]; exact hv'_ae
      filter_upwards [hae_v] with z hz
      by_cases hzU : z ∈ U
      · change (χ z : ℂ) * FormFiber.coeff (vtilde G κ v z) I J =
          (χ z : ℂ) * FormFiber.coeff (vtilde G κ v' z) I J
        dsimp only [vtilde]
        rw [hz hzU]
      · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzU (hχU hm)
        change (χ z : ℂ) * FormFiber.coeff (vtilde G κ v z) I J =
          (χ z : ℂ) * FormFiber.coeff (vtilde G κ v' z) I J
        simp [hχ0]
    have hw2 : HasWeakVartheta0Global u_χ (cutVartheta0RHS χ (vtilde G κ v) (vtilde G κ h)) := by
      refine ⟨fun I J => hw2_v.1 I J |>.ae_eq (hu_ae I J), hw2_v.2.1, fun ϕ hϕ hϕc => ?_⟩
      rw [← hw2_v.2.2 ϕ hϕ hϕc]
      refine integral_congr_ae ?_
      have hall : ∀ᵐ z, ∀ a : FormIdx n p s,
          PQForm.coeff (fun z => (χ z : ℂ) • vtilde G κ v z) a.1 a.2 z =
            PQForm.coeff u_χ a.1 a.2 z :=
        ae_all_iff.mpr fun a => hu_ae a.1 a.2
      filter_upwards [hall] with z hz
      have heq_z : (χ z : ℂ) • vtilde G κ v z = u_χ z := by
        apply FormFiber.ext; intro I J; exact hz (I, J)
      rw [heq_z]
    have h_ae_coeff := hasWeakVartheta0Global_unique hw1 hw2
    have hvt_cd_VO : ContDiffOn ℝ ∞ (vtilde G κ v') (V ∩ U) := by
      rw [PQForm.contDiffOn_iff_coeff]
      intro I J
      have hce : PQForm.coeff (vtilde G κ v') I J = fun z => ∑ b : FormIdx n p s,
          SharpMat G κ z (I, J) b * PQForm.coeff v' b.1 b.2 z := by
        funext z; exact coeff_vtilde G κ v' z I J
      rw [hce]
      refine ContDiffOn.sum fun b _ => ?_
      exact ((contDiffOn_SharpMat hG hG_pos hκ (I, J) b).mono Set.inter_subset_right).mul
        (((PQForm.contDiffOn_iff_coeff v' U).mp hv'_cd b.1 b.2).mono Set.inter_subset_right)
    have hvt_v'_eq : vartheta0 (vtilde G κ v') z₀ = vtilde G κ h z₀ := by
      apply FormFiber.ext
      intro I K
      have hae_VO : PQForm.coeff (vartheta0 (vtilde G κ v')) I K =ᵐ[volume.restrict (V ∩ U)]
          PQForm.coeff (vtilde G κ h) I K := by
        rw [EventuallyEq, ae_restrict_iff' hVO_open.measurableSet]
        filter_upwards [h_ae_coeff I K] with z hz hzVO
        have hv_eq : u_χ =ᶠ[𝓝 z] vtilde G κ v' := by
          filter_upwards [hVO_open.mem_nhds hzVO] with y hy
          simp [u_χ, hχ_val y hy.1]
        have hdz_eq : ∀ k : Fin n, dz k (PQForm.prependBar u_χ I k K) z =
            dz k (PQForm.prependBar (vtilde G κ v') I k K) z := fun k => by
          have hcf_ev : PQForm.prependBar u_χ I k K =ᶠ[𝓝 z]
              PQForm.prependBar (vtilde G κ v') I k K := by
            filter_upwards [hv_eq] with y hy
            simp only [PQForm.prependBar_apply, hy]
          simp only [dz, dzDir, hcf_ev.fderiv_eq]
        have hvt_z : PQForm.coeff (vartheta0 u_χ) I K z =
            PQForm.coeff (vartheta0 (vtilde G κ v')) I K z := by
          change -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar u_χ I k K) z =
            -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (vtilde G κ v') I k K) z
          congr 1; refine Finset.sum_congr rfl fun k _ => hdz_eq k
        have hcut_z : PQForm.coeff (cutVartheta0RHS χ (vtilde G κ v) (vtilde G κ h)) I K z =
            PQForm.coeff (vtilde G κ h) I K z := by
          have hχ_ev : (fun y => (χ y : ℂ)) =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
            filter_upwards [hV.mem_nhds hzVO.1] with y hy; simp [hχ_val y hy]
          have hdz0 : ∀ k : Fin n, dz k (fun y => (χ y : ℂ)) z = 0 := fun k => by
            have hf0 : fderiv ℝ (fun y => (χ y : ℂ)) z = 0 := by
              rw [hχ_ev.fderiv_eq]; simp
            simp [dz, dzDir, hf0]
          change (χ z : ℂ) * PQForm.coeff (vtilde G κ h) I K z - koszulSign p * ∑ k : Fin n,
              dz k (fun y => (χ y : ℂ)) z * PQForm.prependBar (vtilde G κ v) I k K z =
            PQForm.coeff (vtilde G κ h) I K z
          simp [hχ_val z hzVO.1, hdz0]
        rw [← hvt_z, hz, hcut_z]
      have hvth_cont : ContinuousOn (PQForm.coeff (vartheta0 (vtilde G κ v')) I K) (V ∩ U) := by
        have hce : PQForm.coeff (vartheta0 (vtilde G κ v')) I K = fun z =>
            -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (vtilde G κ v') I k K) z := rfl
        rw [hce]
        have hcd_sum : ContDiffOn ℝ ∞ (fun z =>
            -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (vtilde G κ v') I k K) z)
            (V ∩ U) := by
          refine contDiffOn_const.mul (ContDiffOn.sum fun k _ => ?_)
          have hpre_cd : ContDiffOn ℝ ∞ (PQForm.prependBar (vtilde G κ v') I k K) (V ∩ U) := by
            by_cases hs : 1 ≤ s
            · by_cases hk : k ∈ K.1
              · have hz0 : PQForm.prependBar (vtilde G κ v') I k K = 0 := by
                  funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_of_mem, hk]
                rw [hz0]; exact contDiffOn_const
              · have heq : PQForm.prependBar (vtilde G κ v') I k K = fun z =>
                    wedgeSign K.1 k *
                      PQForm.coeff (vtilde G κ v') I (MultiIdx.insertPred hs k K hk) z := by
                  funext z
                  simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_of_notMem hs _ hk]
                rw [heq]
                exact contDiffOn_const.mul
                  ((PQForm.contDiffOn_iff_coeff (vtilde G κ v') (V ∩ U)).mp hvt_cd_VO I
                    (MultiIdx.insertPred hs k K hk))
            · have hz0 : PQForm.prependBar (vtilde G κ v') I k K = 0 := by
                funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff, hs]
              rw [hz0]; exact contDiffOn_const
          exact hpre_cd.dz hVO_open k
        exact hcd_sum.continuousOn
      have hvh_cont : ContinuousOn (PQForm.coeff (vtilde G κ h) I K) (V ∩ U) := by
        have hce : PQForm.coeff (vtilde G κ h) I K = fun z => ∑ b : FormIdx n p (s - 1),
            SharpMat G κ z (I, K) b * PQForm.coeff h b.1 b.2 z := by
          funext z; exact coeff_vtilde G κ h z I K
        rw [hce]
        exact (ContDiffOn.sum fun b _ =>
          ((contDiffOn_SharpMat hG hG_pos hκ (I, K) b).mono Set.inter_subset_right).mul
            (((PQForm.contDiffOn_iff_coeff h U).mp hh b.1 b.2).mono
              Set.inter_subset_right)).continuousOn
      exact Measure.eqOn_open_of_ae_eq hae_VO hVO_open hvth_cont hvh_cont hz₀_VO
    have hfa_eq : formalAdjointCoord G κ v' z₀ = MOp G κ z₀ (vartheta0 (vtilde G κ v') z₀) := by
      rfl
    rw [hfa_eq, hvt_v'_eq]
    have hdet : IsUnit (G z₀).det := by
      have hd := (hG_pos z₀ hz₀).det_pos
      rw [Complex.lt_def] at hd
      exact (Complex.ne_zero_of_re_pos hd.1).isUnit
    exact MOp_apply_metricSharp hdet (hκ_pos z₀ hz₀).ne' (h z₀)
  exact ⟨hdb_eq, hvt_eq⟩

end SobolevAndElliptic

end Catlin.Standard.DbarTheory.W9Elliptic
