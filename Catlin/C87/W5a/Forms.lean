import Mathlib
import Catlin.Core.Forms
import Catlin.C87.W5a.Setting
import Catlin.C87.W5a.SmoothUpToBoundary

/-!
# Catlin.C87.W5a.Forms

`(p,q)`-forms and their metric and `L²` inner products (Definition 15.4, Catlin 1987, p. 134):
* `Forms n p q`: `(p,q)`-forms `PQForm n p q` in coordinate basis `dz_I ∧ dz̄_J` (`[c87:def:W5-forms]`).
* `FormCkUpToBoundary`, `FormSmoothUpToBoundary`: componentwise `C^k(U ∩ Ω̄, Λ^{p,q})` regularity,
  proved equivalent to `CkUpToBoundary k Ω U u` on the vector-valued map `u`.
* `fiberMetricInner G f h`: induced Hermitian inner product `⟨f, h⟩_g` on `Λ^{p,q}_z`, `ℂ`-linear
  in `f` and conjugate-linear in `h`, given constructively by Cauchy–Binet minors of `G⁻¹`.
* `Setting.l2Inner`, `Setting.l2NormSq`, `Setting.l2Norm`, `Setting.weightedInner`,
  `Setting.weightedNormSq`, `Setting.weightedNorm`, scalar counterparts, and `MemL2Form`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder ENNReal

namespace Catlin.C87

/-- [c87:def:W5-forms] Space of `(p,q)`-forms `u = ∑' u^E_{I,J} dz_I ∧ dz̄_J` on `ℂⁿ`, with
total Euclidean coordinate coefficient functions `u^E_{I,J}` (`Catlin.PQForm n p q`). -/
abbrev Forms (n p q : ℕ) : Type :=
  PQForm n p q

/-! ## Regularity of `(p,q)`-forms up to the boundary -/

section FormRegularity

variable {n p q : ℕ}

/-- Componentwise `C^k(U ∩ Ω̄, Λ^{p,q})` regularity: every Euclidean coefficient `u^E_{I,J}` lies
in `C^k(U ∩ Ω̄)`. -/
def FormCkUpToBoundary (k : WithTop ℕ∞) (Ω U : Set (Cn n)) (u : PQForm n p q) : Prop :=
  ∀ (I : MultiIdx n p) (J : MultiIdx n q), CkUpToBoundary k Ω U (PQForm.coeff u I J)

/-- Componentwise `C^∞(U ∩ Ω̄, Λ^{p,q})` regularity. -/
def FormSmoothUpToBoundary (Ω U : Set (Cn n)) (u : PQForm n p q) : Prop :=
  FormCkUpToBoundary ∞ Ω U u

/-- Componentwise regularity `FormCkUpToBoundary` is equivalent to vector-valued `CkUpToBoundary`
for `u : Cn n → FormFiber n p q`. -/
theorem formCkUpToBoundary_iff (k : WithTop ℕ∞) (Ω U : Set (Cn n)) (u : PQForm n p q) :
    FormCkUpToBoundary k Ω U u ↔ CkUpToBoundary k Ω U u := by
  constructor
  · intro h
    classical
    choose U' g hU' hsub hg heq using fun IJ : FormIdx n p q => h IJ.1 IJ.2
    refine ⟨⋂ IJ : FormIdx n p q, U' IJ, PQForm.ofCoeff (fun I J => g (I, J)),
      isOpen_iInter_of_finite hU', Set.subset_iInter hsub, ?_, ?_⟩
    · rw [show ContDiffOn ℝ k (PQForm.ofCoeff fun I J => g (I, J)) (⋂ IJ, U' IJ) ↔
          ∀ IJ : FormIdx n p q, ContDiffOn ℝ k (g IJ) (⋂ IJ', U' IJ') from
        contDiffOn_piLp (𝕜 := ℝ) 2]
      intro IJ
      exact (hg IJ).mono (Set.iInter_subset U' IJ)
    · intro z hz
      exact FormFiber.ext fun I J => heq (I, J) hz
  · rintro ⟨U', g, hU', hsub, hg, heq⟩ I J
    have hgIJ : ContDiffOn ℝ k (PQForm.coeff g I J) U' :=
      (contDiffOn_piLp (𝕜 := ℝ) 2).mp hg (I, J)
    exact ⟨U', PQForm.coeff g I J, hU', hsub, hgIJ,
      fun z hz => congrArg (fun f : FormFiber n p q => f (I, J)) (heq hz)⟩

theorem formSmoothUpToBoundary_iff (Ω U : Set (Cn n)) (u : PQForm n p q) :
    FormSmoothUpToBoundary Ω U u ↔ SmoothUpToBoundary Ω U u :=
  formCkUpToBoundary_iff ∞ Ω U u

end FormRegularity

/-! ## Induced Hermitian inner product `⟨·, ·⟩_g` on `Λ^{p,q}_z` -/

section FiberMetric

variable {n p q : ℕ}

/-- Pointwise Hermitian inner product `⟨f, h⟩_g` on `Λ^{p,q}_z` induced by a metric matrix `G` on
`T^{1,0}_z`, **linear in the first slot `f`** and conjugate-linear in `h`.
In coordinates `dz_I ∧ dz̄_J`, `⟨dz_i, dz_{i'}⟩_g = (G⁻¹)_{i',i} = (G⁻¹)ᵀ_{i,i'}` and
`⟨dz̄_j, dz̄_{j'}⟩_g = (G⁻¹)_{j,j'}`. -/
noncomputable def fiberMetricInner (G : Matrix (Fin n) (Fin n) ℂ)
    (f h : FormFiber n p q) : ℂ :=
  ∑ I : MultiIdx n p, ∑ I' : MultiIdx n p, ∑ J : MultiIdx n q, ∑ J' : MultiIdx n q,
    ((G⁻¹).transpose.submatrix I.toTuple I'.toTuple).det *
      ((G⁻¹).submatrix J.toTuple J'.toTuple).det *
      FormFiber.coeff f I J * conj (FormFiber.coeff h I' J')

/-- Squared metric norm `|f|_g^2 = Re⟨f, f⟩_g` on `Λ^{p,q}_z`. -/
noncomputable def fiberMetricNormSq (G : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) : ℝ :=
  (fiberMetricInner G f f).re

/-- Metric norm `|f|_g = √(|f|_g^2)` on `Λ^{p,q}_z`. -/
noncomputable def fiberMetricNorm (G : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) : ℝ :=
  Real.sqrt (fiberMetricNormSq G f)

@[simp] theorem fiberMetricInner_zero_left (G : Matrix (Fin n) (Fin n) ℂ) (h : FormFiber n p q) :
    fiberMetricInner G 0 h = 0 := by
  simp [fiberMetricInner]

@[simp] theorem fiberMetricInner_zero_right (G : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) :
    fiberMetricInner G f 0 = 0 := by
  simp [fiberMetricInner]

@[simp] theorem fiberMetricNormSq_zero (G : Matrix (Fin n) (Fin n) ℂ) :
    fiberMetricNormSq G (0 : FormFiber n p q) = 0 := by
  simp [fiberMetricNormSq]

theorem fiberMetricInner_add_left (G : Matrix (Fin n) (Fin n) ℂ) (f₁ f₂ h : FormFiber n p q) :
    fiberMetricInner G (f₁ + f₂) h = fiberMetricInner G f₁ h + fiberMetricInner G f₂ h := by
  simp only [fiberMetricInner, FormFiber.coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ =>
    Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
  ring

theorem fiberMetricInner_sub_left (G : Matrix (Fin n) (Fin n) ℂ) (f₁ f₂ h : FormFiber n p q) :
    fiberMetricInner G (f₁ - f₂) h = fiberMetricInner G f₁ h - fiberMetricInner G f₂ h := by
  simp only [fiberMetricInner, FormFiber.coeff_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ =>
    Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
  ring

theorem fiberMetricInner_add_right (G : Matrix (Fin n) (Fin n) ℂ) (f h₁ h₂ : FormFiber n p q) :
    fiberMetricInner G f (h₁ + h₂) = fiberMetricInner G f h₁ + fiberMetricInner G f h₂ := by
  simp only [fiberMetricInner, FormFiber.coeff_add, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ =>
    Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
  ring

theorem fiberMetricInner_sub_right (G : Matrix (Fin n) (Fin n) ℂ) (f h₁ h₂ : FormFiber n p q) :
    fiberMetricInner G f (h₁ - h₂) = fiberMetricInner G f h₁ - fiberMetricInner G f h₂ := by
  simp only [fiberMetricInner, FormFiber.coeff_sub, map_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ =>
    Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
  ring

theorem fiberMetricInner_smul_left (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (f h : FormFiber n p q) :
    fiberMetricInner G (c • f) h = c * fiberMetricInner G f h := by
  simp only [fiberMetricInner, FormFiber.coeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ =>
    Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
  ring

theorem fiberMetricInner_smul_right (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (f h : FormFiber n p q) :
    fiberMetricInner G f (c • h) = conj c * fiberMetricInner G f h := by
  simp only [fiberMetricInner, FormFiber.coeff_smul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ =>
    Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
  ring

theorem conj_det_submatrix_of_isHermitian {r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (I I' : MultiIdx n r) :
    conj ((A.submatrix I.toTuple I'.toTuple).det) = (A.submatrix I'.toTuple I.toTuple).det := by
  have hd : star ((A.submatrix I.toTuple I'.toTuple).det) =
      ((A.submatrix I.toTuple I'.toTuple).conjTranspose).det :=
    (Matrix.det_conjTranspose (A.submatrix I.toTuple I'.toTuple)).symm
  rw [← RCLike.star_def, hd, Matrix.conjTranspose_submatrix, hA.eq]

/-- Conjugate symmetry `⟨h, f⟩_g = conj ⟨f, h⟩_g` whenever `G` is Hermitian. -/
theorem fiberMetricInner_symm {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (f h : FormFiber n p q) :
    fiberMetricInner G h f = conj (fiberMetricInner G f h) := by
  have hGi : (G⁻¹).IsHermitian := by
    change (G⁻¹).conjTranspose = G⁻¹
    rw [Matrix.conjTranspose_nonsing_inv, hG.eq]
  have hGiT : ((G⁻¹).transpose).IsHermitian := by
    ext j k
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrFun (congrFun hGi k) j
  unfold fiberMetricInner
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    conj_det_submatrix_of_isHermitian hGi, conj_det_submatrix_of_isHermitian hGiT]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J' _ => Finset.sum_congr rfl fun J _ => ?_
  ring

theorem fiberMetricInner_self_im {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (f : FormFiber n p q) :
    (fiberMetricInner G f f).im = 0 := by
  have h := congrArg Complex.im (fiberMetricInner_symm hG f f)
  simp only [Complex.conj_im] at h
  linarith

theorem fiberMetricInner_self_eq_normSq {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (f : FormFiber n p q) :
    fiberMetricInner G f f = (fiberMetricNormSq G f : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using fiberMetricInner_self_im hG f

/-- Minor of the `n × n` identity matrix on strictly increasing multi-indices `I, I'` is `δ_{I, I'}`. -/
theorem det_submatrix_one_toTuple {r : ℕ} (I I' : MultiIdx n r) :
    ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix I.toTuple I'.toTuple).det =
      if I = I' then 1 else 0 := by
  by_cases hII : I = I'
  · subst hII
    simp only [↓reduceIte]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).submatrix I.toTuple I.toTuple = 1 := by
      ext a b
      simp [Matrix.one_apply, I.injective_toTuple.eq_iff]
    rw [h1, Matrix.det_one]
  · simp only [hII, ↓reduceIte]
    have hnot_sub : ¬ (I.1 ⊆ I'.1) := by
      intro hsub
      apply hII
      apply MultiIdx.ext
      exact Finset.eq_of_subset_of_card_le hsub (by rw [I.2, I'.2])
    obtain ⟨x, hxI, hxI'⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨a, rfl⟩ := (I.mem_iff_exists_toTuple x).mp hxI
    apply Matrix.det_eq_zero_of_row_eq_zero a
    intro b
    have hne : I.toTuple a ≠ I'.toTuple b := fun heq => hxI' (heq ▸ I'.toTuple_mem b)
    simp [hne]

/-- At the Euclidean metric `G = 1`, `fiberMetricInner 1 f h = ∑_{I,J} f_{I,J} conj(h_{I,J})`. -/
@[simp] theorem fiberMetricInner_one (f h : FormFiber n p q) :
    fiberMetricInner (1 : Matrix (Fin n) (Fin n) ℂ) f h =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        FormFiber.coeff f I J * conj (FormFiber.coeff h I J) := by
  unfold fiberMetricInner
  simp only [inv_one, Matrix.transpose_one, det_submatrix_one_toTuple]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Fintype.sum_eq_single I (fun I' hI' => by simp [Ne.symm hI'])]
  simp only [↓reduceIte, one_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Fintype.sum_eq_single J (fun J' hJ' => by simp [Ne.symm hJ'])]
  simp

@[simp] theorem fiberMetricNormSq_one (f : FormFiber n p q) :
    fiberMetricNormSq (1 : Matrix (Fin n) (Fin n) ℂ) f = ‖f‖ ^ 2 := by
  rw [fiberMetricNormSq, fiberMetricInner_one, FormFiber.norm_sq_eq]
  have h : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      FormFiber.coeff f I J * conj (FormFiber.coeff f I J)) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ((‖FormFiber.coeff f I J‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h]
  simp only [← Complex.ofReal_sum, Complex.ofReal_re]

/-- On `(0,0)`-forms, `fiberMetricInner G f h = f_{∅,∅} conj(h_{∅,∅})` independently of `G`. -/
@[simp] theorem fiberMetricInner_zero_zero (G : Matrix (Fin n) (Fin n) ℂ)
    (f h : FormFiber n 0 0) :
    fiberMetricInner G f h =
      FormFiber.coeff f default default * conj (FormFiber.coeff h default default) := by
  unfold fiberMetricInner
  rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  have hd1 : (((G⁻¹).transpose.submatrix (default : MultiIdx n 0).toTuple
      (default : MultiIdx n 0).toTuple).det) = 1 := Matrix.det_isEmpty
  have hd2 : (((G⁻¹).submatrix (default : MultiIdx n 0).toTuple
      (default : MultiIdx n 0).toTuple).det) = 1 := Matrix.det_isEmpty
  rw [hd1, hd2, one_mul, one_mul]

end FiberMetric

/-! ## `L²` inner products, weighted norms, and `L²_{(p,q)}(Ω)` on `Setting` -/

namespace Setting

variable {n : ℕ} (S : Setting n)

/-- Pointwise induced metric inner product `⟨f, h⟩_{g_z}` on `Λ^{p,q}_z`. -/
noncomputable def fiberInner {p q : ℕ} (z : Cn n) (f h : FormFiber n p q) : ℂ :=
  fiberMetricInner (S.G z) f h

/-- Pointwise squared metric norm `|f|_{g_z}^2` on `Λ^{p,q}_z`. -/
noncomputable def fiberNormSq {p q : ℕ} (z : Cn n) (f : FormFiber n p q) : ℝ :=
  fiberMetricNormSq (S.G z) f

/-- Pointwise metric norm `|f|_{g_z}` on `Λ^{p,q}_z`. -/
noncomputable def fiberNorm {p q : ℕ} (z : Cn n) (f : FormFiber n p q) : ℝ :=
  fiberMetricNorm (S.G z) f

/-- Unweighted `L²` inner product `(u, v) = ∫_Ω ⟨u, v⟩_g dV_g`, linear in `u`. -/
noncomputable def l2Inner {p q : ℕ} (u v : PQForm n p q) : ℂ :=
  ∫ z in S.Ω, S.fiberInner z (u z) (v z) ∂S.dVg

/-- Unweighted `L²` squared norm `‖u‖² = ∫_Ω |u|_g^2 dV_g`. -/
noncomputable def l2NormSq {p q : ℕ} (u : PQForm n p q) : ℝ :=
  ∫ z in S.Ω, S.fiberNormSq z (u z) ∂S.dVg

/-- Unweighted `L²` norm `‖u‖ = √(‖u‖²)`. -/
noncomputable def l2Norm {p q : ℕ} (u : PQForm n p q) : ℝ :=
  Real.sqrt (S.l2NormSq u)

/-- Weighted `L²` inner product `(u, v)_φ = ∫_Ω ⟨u, v⟩_g e^{-φ} dV_g`, linear in `u`. -/
noncomputable def weightedInner {p q : ℕ} (φ : Cn n → ℝ) (u v : PQForm n p q) : ℂ :=
  ∫ z in S.Ω, S.fiberInner z (u z) (v z) * (Real.exp (-φ z) : ℂ) ∂S.dVg

/-- Weighted `L²` squared norm `‖u‖_φ² = ∫_Ω |u|_g^2 e^{-φ} dV_g`. -/
noncomputable def weightedNormSq {p q : ℕ} (φ : Cn n → ℝ) (u : PQForm n p q) : ℝ :=
  ∫ z in S.Ω, S.fiberNormSq z (u z) * Real.exp (-φ z) ∂S.dVg

/-- Weighted `L²` norm `‖u‖_φ = √(‖u‖_φ²)`. -/
noncomputable def weightedNorm {p q : ℕ} (φ : Cn n → ℝ) (u : PQForm n p q) : ℝ :=
  Real.sqrt (S.weightedNormSq φ u)

/-- Scalar `L²` inner product `(f, h) = ∫_Ω f conj(h) dV_g`, linear in `f`. -/
noncomputable def scalarInner (f h : Cn n → ℂ) : ℂ :=
  ∫ z in S.Ω, f z * conj (h z) ∂S.dVg

/-- Scalar `L²` squared norm `‖f‖² = ∫_Ω ‖f‖² dV_g`. -/
noncomputable def scalarNormSq (f : Cn n → ℂ) : ℝ :=
  ∫ z in S.Ω, ‖f z‖ ^ 2 ∂S.dVg

/-- Scalar weighted `L²` inner product `(f, h)_φ = ∫_Ω f conj(h) e^{-φ} dV_g`. -/
noncomputable def scalarWeightedInner (φ : Cn n → ℝ) (f h : Cn n → ℂ) : ℂ :=
  ∫ z in S.Ω, f z * conj (h z) * (Real.exp (-φ z) : ℂ) ∂S.dVg

/-- Scalar weighted `L²` squared norm `‖f‖_φ² = ∫_Ω ‖f‖² e^{-φ} dV_g`. -/
noncomputable def scalarWeightedNormSq (φ : Cn n → ℝ) (f : Cn n → ℂ) : ℝ :=
  ∫ z in S.Ω, ‖f z‖ ^ 2 * Real.exp (-φ z) ∂S.dVg

@[simp] theorem l2Inner_zero_left {p q : ℕ} (v : PQForm n p q) :
    S.l2Inner 0 v = 0 := by
  simp [l2Inner, fiberInner]

@[simp] theorem l2Inner_zero_right {p q : ℕ} (u : PQForm n p q) :
    S.l2Inner u 0 = 0 := by
  simp [l2Inner, fiberInner]

@[simp] theorem l2NormSq_zero {p q : ℕ} :
    S.l2NormSq (0 : PQForm n p q) = 0 := by
  simp [l2NormSq, fiberNormSq]

theorem l2Inner_smul_left {p q : ℕ} (c : ℂ) (u v : PQForm n p q) :
    S.l2Inner (c • u) v = c * S.l2Inner u v := by
  unfold l2Inner fiberInner
  have h : (fun z => fiberMetricInner (S.G z) ((c • u) z) (v z)) =
      fun z => c * fiberMetricInner (S.G z) (u z) (v z) := by
    funext z
    exact fiberMetricInner_smul_left (S.G z) c (u z) (v z)
  rw [h, MeasureTheory.integral_const_mul]

theorem l2Inner_smul_right {p q : ℕ} (c : ℂ) (u v : PQForm n p q) :
    S.l2Inner u (c • v) = conj c * S.l2Inner u v := by
  unfold l2Inner fiberInner
  have h : (fun z => fiberMetricInner (S.G z) (u z) ((c • v) z)) =
      fun z => conj c * fiberMetricInner (S.G z) (u z) (v z) := by
    funext z
    exact fiberMetricInner_smul_right (S.G z) c (u z) (v z)
  rw [h, MeasureTheory.integral_const_mul]

theorem l2Inner_symm {p q : ℕ} (u v : PQForm n p q) :
    S.l2Inner v u = conj (S.l2Inner u v) := by
  unfold l2Inner fiberInner
  rw [← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  exact fiberMetricInner_symm (S.isHermitian_G (S.sub_Nhd hz)) (u z) (v z)

@[simp] theorem weightedInner_zero_weight {p q : ℕ} (u v : PQForm n p q) :
    S.weightedInner 0 u v = S.l2Inner u v := by
  simp [weightedInner, l2Inner]

@[simp] theorem weightedNormSq_zero_weight {p q : ℕ} (u : PQForm n p q) :
    S.weightedNormSq 0 u = S.l2NormSq u := by
  simp [weightedNormSq, l2NormSq]

/-- `S.dVg (closure S.Ω) < ⊤` because `closure S.Ω` is compact and `S.kappa` is continuous there. -/
theorem dVg_closure_lt_top : S.dVg (closure S.Ω) < ⊤ := by
  by_cases hne : (closure S.Ω).Nonempty
  · obtain ⟨M, hM⟩ := (S.isCompact_closure.image_of_continuousOn S.continuousOn_kappa_closure).bddAbove
    have hle : S.dVg (closure S.Ω) ≤
        ENNReal.ofReal (max M 0) * MeasureTheory.volume (closure S.Ω) := by
      rw [dVg, MeasureTheory.withDensity_apply _ isClosed_closure.measurableSet]
      calc (∫⁻ z in closure S.Ω, ENNReal.ofReal (S.kappa z))
          ≤ ∫⁻ _ in closure S.Ω, ENNReal.ofReal (max M 0) := by
            refine MeasureTheory.setLIntegral_mono' isClosed_closure.measurableSet fun z hz => ?_
            exact ENNReal.ofReal_le_ofReal ((hM ⟨z, hz, rfl⟩).trans (le_max_left M 0))
        _ = ENNReal.ofReal (max M 0) * MeasureTheory.volume (closure S.Ω) := by
            rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top S.isCompact_closure.measure_lt_top)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, MeasureTheory.measure_empty]
    exact ENNReal.zero_lt_top

theorem dVg_lt_top : S.dVg S.Ω < ⊤ :=
  lt_of_le_of_lt (MeasureTheory.measure_mono subset_closure) S.dVg_closure_lt_top

/-- Any continuous map on `closure S.Ω` into a normed space is integrable on `S.Ω` wrt `S.dVg`. -/
theorem integrableOn_of_continuousOn_closure {E : Type*} [NormedAddCommGroup E]
    {f : Cn n → E} (hf : ContinuousOn f (closure S.Ω)) :
    MeasureTheory.IntegrableOn f S.Ω S.dVg := by
  have hcl : MeasureTheory.IntegrableOn f (closure S.Ω) S.dVg := by
    by_cases hne : (closure S.Ω).Nonempty
    · obtain ⟨B, hB⟩ := (S.isCompact_closure.image_of_continuousOn hf.norm).bddAbove
      have : MeasureTheory.IsFiniteMeasure (S.dVg.restrict (closure S.Ω)) :=
        ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact S.dVg_closure_lt_top⟩
      exact MeasureTheory.Integrable.of_bound
        (hf.aestronglyMeasurable isClosed_closure.measurableSet) B
        (Filter.eventually_of_mem (MeasureTheory.self_mem_ae_restrict isClosed_closure.measurableSet)
          fun z hz => hB ⟨z, hz, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact MeasureTheory.integrableOn_empty
  exact hcl.mono_set subset_closure

/-- Smoothness of `(G z)⁻¹` entries on `S.Nhd` via Cramer's adjugate formula `G⁻¹ = det(G)⁻¹ • adj(G)`. -/
theorem contDiffOn_inv_G (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ j k) S.Nhd := by
  have hadj : ContDiffOn ℝ ∞ (fun z => (S.G z).adjugate j k) S.Nhd := by
    have heq : (fun z => (S.G z).adjugate j k) =
        fun z => (Matrix.updateRow (S.G z) k (Pi.single j 1)).det := by
      funext z
      rw [Matrix.adjugate_apply]
    rw [heq]
    have hdet : (fun z => (Matrix.updateRow (S.G z) k (Pi.single j 1)).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin n, Matrix.updateRow (S.G z) k (Pi.single j 1) (σ i) i := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => ?_)
    by_cases hσ : σ i = k
    · simp [hσ, Matrix.updateRow_self, contDiffOn_const]
    · simp [Matrix.updateRow_ne hσ, S.smooth_G (σ i) i]
  have hinv_eq : (fun z => (S.G z)⁻¹ j k) =
      fun z => ((S.G z).det)⁻¹ * (S.G z).adjugate j k := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv_eq]
  exact (S.contDiffOn_det_G.inv fun z hz => S.det_G_ne_zero hz).mul hadj

theorem continuousOn_fiberInner_of_continuousOn {p q : ℕ} {u v : PQForm n p q}
    (hu : ContinuousOn u (closure S.Ω)) (hv : ContinuousOn v (closure S.Ω)) :
    ContinuousOn (fun z => S.fiberInner z (u z) (v z)) (closure S.Ω) := by
  unfold fiberInner fiberMetricInner
  refine continuousOn_finsetSum Finset.univ fun I _ =>
    continuousOn_finsetSum Finset.univ fun I' _ =>
    continuousOn_finsetSum Finset.univ fun J _ =>
    continuousOn_finsetSum Finset.univ fun J' _ => ?_
  have hdet1 : ContinuousOn
      (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) (closure S.Ω) := by
    have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Fin p, (S.G z)⁻¹ (I'.toTuple a) (I.toTuple (σ a)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun a _ =>
        ((S.contDiffOn_inv_G _ _).mono S.closure_sub).continuousOn)
  have hdet2 : ContinuousOn
      (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det) (closure S.Ω) := by
    have heq : (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ b : Fin q, (S.G z)⁻¹ (J.toTuple (σ b)) (J'.toTuple b) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun b _ =>
        ((S.contDiffOn_inv_G _ _).mono S.closure_sub).continuousOn)
  have huIJ : ContinuousOn (PQForm.coeff u I J) (closure S.Ω) :=
    ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_continuousOn hu)
  have hvIJ : ContinuousOn (fun z => conj (PQForm.coeff v I' J' z)) (closure S.Ω) :=
    Complex.conjCLE.continuous.comp_continuousOn
      ((EuclideanSpace.proj (I', J') : FormFiber n p q →L[ℂ] ℂ).continuous.comp_continuousOn hv)
  exact ((hdet1.mul hdet2).mul huIJ).mul hvIJ

theorem integrableOn_fiberInner_of_ckOnClosure {p q : ℕ} {u v : PQForm n p q}
    (hu : CkOnClosure 0 S.Ω u) (hv : CkOnClosure 0 S.Ω v) :
    MeasureTheory.IntegrableOn (fun z => S.fiberInner z (u z) (v z)) S.Ω S.dVg :=
  S.integrableOn_of_continuousOn_closure
    (S.continuousOn_fiberInner_of_continuousOn hu.continuousOn hv.continuousOn)

theorem l2Inner_add_left_of_ckOnClosure {p q : ℕ} {u₁ u₂ v : PQForm n p q}
    (hu₁ : CkOnClosure 0 S.Ω u₁) (hu₂ : CkOnClosure 0 S.Ω u₂) (hv : CkOnClosure 0 S.Ω v) :
    S.l2Inner (u₁ + u₂) v = S.l2Inner u₁ v + S.l2Inner u₂ v := by
  unfold l2Inner
  have hfn : (fun z => S.fiberInner z ((u₁ + u₂) z) (v z)) =
      (fun z => S.fiberInner z (u₁ z) (v z)) + (fun z => S.fiberInner z (u₂ z) (v z)) := by
    funext z
    exact fiberMetricInner_add_left (S.G z) (u₁ z) (u₂ z) (v z)
  rw [hfn]
  exact MeasureTheory.integral_add (S.integrableOn_fiberInner_of_ckOnClosure hu₁ hv)
    (S.integrableOn_fiberInner_of_ckOnClosure hu₂ hv)

end Setting

/-- Membership of a `(p,q)`-form `u` in `L²_{(p,q)}(Ω, dV_g)`: strong measurability on `(Ω, dV_g)`
and finite metric `L²` integral `∫_Ω |u|_g^2 dV_g < ∞`. -/
def MemL2Form {n p q : ℕ} (S : Setting n) (u : PQForm n p q) : Prop :=
  MeasureTheory.AEStronglyMeasurable u (S.dVg.restrict S.Ω) ∧
    MeasureTheory.IntegrableOn (fun z => S.fiberNormSq z (u z)) S.Ω S.dVg

@[simp] theorem MemL2Form.zero {n p q : ℕ} (S : Setting n) :
    MemL2Form S (0 : PQForm n p q) := by
  refine ⟨MeasureTheory.aestronglyMeasurable_const, ?_⟩
  simp [Setting.fiberNormSq]

theorem MemL2Form.of_ckOnClosure {n p q : ℕ} (S : Setting n) {u : PQForm n p q}
    (hu : CkOnClosure 0 S.Ω u) : MemL2Form S u := by
  refine ⟨(hu.continuousOn.mono subset_closure).aestronglyMeasurable S.isOpen_Ω.measurableSet, ?_⟩
  exact S.integrableOn_of_continuousOn_closure
    (Complex.reCLM.continuous.comp_continuousOn
      (S.continuousOn_fiberInner_of_continuousOn hu.continuousOn hu.continuousOn))

end Catlin.C87
