import Mathlib
import Catlin.Core.Domain

/-!
# Catlin.Standard.Algebra.GramSchmidt

Hermitian Gram–Schmidt orthonormalization with smooth (`C^r`, in particular `C^∞`) parametric
dependence, supporting `Catlin.Cited.gramSchmidt` (`found:gram-schmidt`), `Catlin.C87.existsBoundaryChart`
(`pde:lem:chart-exists`), and `Catlin.C83.W9.normalCoords` (`c83:aux:W9-normal-coords`).

## Main definitions and results

* `hermInner`, `hermNormSq`, `hermNorm`: pointwise Hermitian inner product
  `g(X, Y) = ∑_{j,k} G_{jk} X^j conj(Y^k)` (`ℂ`-linear in `X`, conjugate-linear in `Y`) and norm
  `|X|_g = √(Re g(X, X))` on `Cn n` — definitionally (`rfl`) equal to `Catlin.C87.metricInnerAt`,
  `Catlin.C87.metricNormSqAt`, and `Catlin.C87.metricNormAt`.
* `gramSchmidtTildeAt`, `gramSchmidtNormedAt`: unnormalized and normalized Gram–Schmidt vectors
  `Ỹ_k := X_k - ∑_{i < k} g(X_k, Y_i) • Y_i` and `Y_k := |Ỹ_k|_g⁻¹ • Ỹ_k` on any well-founded
  locally finite bounded-below linear order `ι` (in particular `Fin m`), proved `G`-orthonormal
  with positive denominators `|Ỹ_k|_g > 0` and identical prefix and full spans when `G.PosDef` and
  `LinearIndependent ℂ X`.
* `gramSchmidtTildeAt_one_eq_gramSchmidt`, `gramSchmidtNormedAt_one_eq_gramSchmidtNormed`: exact
  agreement at `G = 1` with Mathlib's `InnerProductSpace.gramSchmidt` and `gramSchmidtNormed`.
* `contDiffOn_gramSchmidtTildeAt`, `contDiffOn_gramSchmidtNormedAt`: `C^r` (`r : WithTop ℕ∞`,
  including `r = ∞`) parametric smoothness of `z ↦ Ỹ_k(z)` and `z ↦ Y_k(z)` for any `C^r` positive
  definite Hermitian matrix family `G` and `C^r` pointwise linearly independent vectors `X`.
* `gramSchmidtTildeField`, `gramSchmidtField`, `exists_strongly_adapted_frame_ball`,
  `exists_unitary_col_eq`: `(1,0)` vector-field wrappers, strongly adapted boundary-frame
  construction on a ball (`pde:lem:chart-exists` Steps 1–4), covector-metric inverse-transpose
  bridges, and unitary column completion (`c83:aux:W9-normal-coords` Steps 1 & 10).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder BigOperators

namespace Catlin.Standard.Algebra

/-! ## 1. Pointwise Hermitian inner product and norm on `Cn n` -/

section HermMetric

variable {n : ℕ}

/-- Pointwise Hermitian inner product `g(X, Y) = ∑_{j,k} G_{jk} X^j conj(Y^k)` on `ℂⁿ`,
`ℂ`-linear in `X` and conjugate-linear in `Y` (definitionally equal to
`Catlin.C87.metricInnerAt G X Y`). -/
def hermInner (G : Matrix (Fin n) (Fin n) ℂ) (X Y : Cn n) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n, G j k * X j * conj (Y k)

/-- Squared pointwise Hermitian norm `|X|_g² = Re(g(X, X))` (definitionally equal to
`Catlin.C87.metricNormSqAt G X`). -/
def hermNormSq (G : Matrix (Fin n) (Fin n) ℂ) (X : Cn n) : ℝ :=
  (hermInner G X X).re

/-- Pointwise Hermitian norm `|X|_g = √(Re(g(X, X)))` (definitionally equal to
`Catlin.C87.metricNormAt G X`). -/
noncomputable def hermNorm (G : Matrix (Fin n) (Fin n) ℂ) (X : Cn n) : ℝ :=
  Real.sqrt (hermNormSq G X)

@[simp] theorem hermInner_zero_left (G : Matrix (Fin n) (Fin n) ℂ) (Y : Cn n) :
    hermInner G 0 Y = 0 := by
  simp [hermInner]

@[simp] theorem hermInner_zero_right (G : Matrix (Fin n) (Fin n) ℂ) (X : Cn n) :
    hermInner G X 0 = 0 := by
  simp [hermInner]

@[simp] theorem hermNormSq_zero (G : Matrix (Fin n) (Fin n) ℂ) :
    hermNormSq G 0 = 0 := by
  simp [hermNormSq]

@[simp] theorem hermNorm_zero (G : Matrix (Fin n) (Fin n) ℂ) :
    hermNorm G 0 = 0 := by
  simp [hermNorm]

theorem hermInner_add_left (G : Matrix (Fin n) (Fin n) ℂ) (X₁ X₂ Y : Cn n) :
    hermInner G (X₁ + X₂) Y = hermInner G X₁ Y + hermInner G X₂ Y := by
  simp only [hermInner, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem hermInner_add_right (G : Matrix (Fin n) (Fin n) ℂ) (X Y₁ Y₂ : Cn n) :
    hermInner G X (Y₁ + Y₂) = hermInner G X Y₁ + hermInner G X Y₂ := by
  simp only [hermInner, PiLp.add_apply, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem hermInner_neg_left (G : Matrix (Fin n) (Fin n) ℂ) (X Y : Cn n) :
    hermInner G (-X) Y = -hermInner G X Y := by
  simp only [hermInner, PiLp.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem hermInner_neg_right (G : Matrix (Fin n) (Fin n) ℂ) (X Y : Cn n) :
    hermInner G X (-Y) = -hermInner G X Y := by
  simp only [hermInner, PiLp.neg_apply, map_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem hermInner_sub_left (G : Matrix (Fin n) (Fin n) ℂ) (X₁ X₂ Y : Cn n) :
    hermInner G (X₁ - X₂) Y = hermInner G X₁ Y - hermInner G X₂ Y := by
  rw [sub_eq_add_neg, hermInner_add_left, hermInner_neg_left, sub_eq_add_neg]

theorem hermInner_sub_right (G : Matrix (Fin n) (Fin n) ℂ) (X Y₁ Y₂ : Cn n) :
    hermInner G X (Y₁ - Y₂) = hermInner G X Y₁ - hermInner G X Y₂ := by
  rw [sub_eq_add_neg, hermInner_add_right, hermInner_neg_right, sub_eq_add_neg]

theorem hermInner_smul_left (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (X Y : Cn n) :
    hermInner G (c • X) Y = c * hermInner G X Y := by
  simp only [hermInner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem hermInner_smul_right (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (X Y : Cn n) :
    hermInner G X (c • Y) = conj c * hermInner G X Y := by
  simp only [hermInner, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem hermInner_sum_left {α : Type*} (G : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset α) (f : α → Cn n) (Y : Cn n) :
    hermInner G (∑ i ∈ s, f i) Y = ∑ i ∈ s, hermInner G (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hermInner_add_left, ih]

theorem hermInner_sum_right {α : Type*} (G : Matrix (Fin n) (Fin n) ℂ)
    (X : Cn n) (s : Finset α) (f : α → Cn n) :
    hermInner G X (∑ i ∈ s, f i) = ∑ i ∈ s, hermInner G X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hermInner_add_right, ih]

theorem hermInner_symm {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) (X Y : Cn n) :
    hermInner G Y X = conj (hermInner G X Y) := by
  unfold hermInner
  rw [map_sum]
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hjk : G k j = conj (G j k) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hG k) j).symm
  rw [hjk]
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

theorem hermInner_self_im {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) (X : Cn n) :
    (hermInner G X X).im = 0 := by
  have h := congrArg Complex.im (hermInner_symm hG X X)
  simp only [Complex.conj_im] at h
  linarith

theorem hermInner_self_eq_ofReal {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) (X : Cn n) :
    hermInner G X X = (hermNormSq G X : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using hermInner_self_im hG X

@[simp] theorem hermInner_one (X Y : Cn n) :
    hermInner (1 : Matrix (Fin n) (Fin n) ℂ) X Y = ∑ j : Fin n, X j * conj (Y j) := by
  unfold hermInner
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single j]
  · simp
  · intro k hk
    simp [Matrix.one_apply_ne' hk]

theorem hermInner_one_eq_inner (X Y : Cn n) :
    hermInner (1 : Matrix (Fin n) (Fin n) ℂ) X Y = inner ℂ Y X := by
  rw [hermInner_one, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [RCLike.inner_apply]

@[simp] theorem hermNormSq_one (X : Cn n) :
    hermNormSq (1 : Matrix (Fin n) (Fin n) ℂ) X = ‖X‖ ^ 2 := by
  rw [hermNormSq, hermInner_one, PiLp.norm_sq_eq_of_L2]
  have h : (∑ j : Fin n, X j * conj (X j)) = ∑ j : Fin n, ((‖X j‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, ← Complex.ofReal_sum, Complex.ofReal_re]

@[simp] theorem hermNorm_one (X : Cn n) :
    hermNorm (1 : Matrix (Fin n) (Fin n) ℂ) X = ‖X‖ := by
  rw [hermNorm, hermNormSq_one, Real.sqrt_sq (norm_nonneg X)]

theorem hermInner_self_eq_dotProduct (G : Matrix (Fin n) (Fin n) ℂ) (X : Cn n) :
    hermInner G X X = dotProduct (star (star X.ofLp)) (G.mulVec (star X.ofLp)) := by
  rw [star_star]
  simp only [hermInner, Matrix.mulVec, dotProduct, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem hermNormSq_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) {X : Cn n}
    (hX : X ≠ 0) : 0 < hermNormSq G X := by
  have hy : star X.ofLp ≠ 0 := by
    intro h0
    apply hX
    apply Cn.ext
    intro j
    have hj := congrFun (congrArg star h0) j
    simpa using hj
  have hpos := hG.dotProduct_mulVec_pos hy
  rw [Complex.lt_def] at hpos
  unfold hermNormSq
  rw [hermInner_self_eq_dotProduct G X]
  simpa using hpos.1

theorem hermNormSq_nonneg {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) (X : Cn n) :
    0 ≤ hermNormSq G X := by
  by_cases hX : X = 0
  · subst hX; simp
  · exact (hermNormSq_pos hG hX).le

theorem hermNorm_nonneg (G : Matrix (Fin n) (Fin n) ℂ) (X : Cn n) :
    0 ≤ hermNorm G X :=
  Real.sqrt_nonneg _

theorem hermNorm_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) {X : Cn n}
    (hX : X ≠ 0) : 0 < hermNorm G X :=
  Real.sqrt_pos.mpr (hermNormSq_pos hG hX)

theorem sq_hermNorm {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) (X : Cn n) :
    hermNorm G X ^ 2 = hermNormSq G X :=
  Real.sq_sqrt (hermNormSq_nonneg hG X)

theorem hermNorm_eq_zero_iff {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) (X : Cn n) :
    hermNorm G X = 0 ↔ X = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact (hermNorm_pos hG hne).ne' h0
  · rintro rfl
    exact hermNorm_zero G

theorem hermInner_smul_inv_hermNorm_self {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : Cn n} (hX : X ≠ 0) :
    hermInner G (((hermNorm G X : ℂ)⁻¹) • X) (((hermNorm G X : ℂ)⁻¹) • X) = 1 := by
  have hpos : 0 < hermNorm G X := hermNorm_pos hG hX
  have hne : (hermNorm G X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [hermInner_smul_left, hermInner_smul_right, hermInner_self_eq_ofReal hG.isHermitian,
    ← sq_hermNorm hG X]
  simp only [map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow]
  field_simp [hne]

theorem det_ne_zero_of_posDef {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    G.det ≠ 0 := by
  have hd : (0 : ℂ) < G.det := hG.det_pos
  rw [Complex.lt_def] at hd
  intro h0
  rw [h0] at hd
  exact lt_irrefl (0 : ℝ) hd.1

/-- If `G` is Hermitian positive definite, then the induced covector metric matrix `(G⁻¹)ᵀ` is
also Hermitian positive definite. -/
theorem posDef_inv_transpose {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    (G⁻¹).transpose.PosDef := by
  have hdet : IsUnit G.det := (det_ne_zero_of_posDef hG).isUnit
  have hG_mul_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hdet
  have hinv_herm : (G⁻¹).IsHermitian := by
    have h1 : (G⁻¹).conjTranspose * G = 1 := by
      have hc := congrArg Matrix.conjTranspose hG_mul_inv
      rwa [Matrix.conjTranspose_mul, hG.isHermitian.eq, Matrix.conjTranspose_one] at hc
    calc (G⁻¹).conjTranspose
        = (G⁻¹).conjTranspose * (G * G⁻¹) := by rw [hG_mul_inv, Matrix.mul_one]
      _ = ((G⁻¹).conjTranspose * G) * G⁻¹ := by rw [Matrix.mul_assoc]
      _ = G⁻¹ := by rw [h1, Matrix.one_mul]
  have htr_herm : (G⁻¹).transpose.IsHermitian := by
    ext i j
    have hij := congrFun (congrFun hinv_herm j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hij
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨htr_herm, ?_⟩
  intro x hx
  let y : Fin n → ℂ := G⁻¹.mulVec (star x)
  have hGy : G.mulVec y = star x := by
    simp [y, Matrix.mulVec_mulVec, hG_mul_inv]
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    have hsx : star x = 0 := by rw [← hGy, hy0, Matrix.mulVec_zero]
    simpa using congrArg star hsx
  have htr_mul : (G⁻¹).transpose.mulVec x = star y := by
    ext i
    have hyi : y i = ∑ j : Fin n, G⁻¹ i j * conj (x j) := by
      simp [y, Matrix.mulVec, dotProduct]
    have hinv_ji : ∀ j : Fin n, G⁻¹ j i = conj (G⁻¹ i j) := fun j => by
      have h := congrFun (congrFun hinv_herm j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    calc ((G⁻¹).transpose.mulVec x) i
        = ∑ j : Fin n, G⁻¹ j i * x j := by simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      _ = ∑ j : Fin n, conj (G⁻¹ i j) * conj (conj (x j)) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hinv_ji j, Complex.conj_conj]
      _ = conj (y i) := by rw [hyi, map_sum]; simp [map_mul]
  have hdot : dotProduct (star x) ((G⁻¹).transpose.mulVec x) = dotProduct (star y) (G.mulVec y) := by
    rw [htr_mul, ← hGy]
    simp [dotProduct, mul_comm]
  rw [hdot]
  exact hG.dotProduct_mulVec_pos hy

end HermMetric

/-! ## 2. Pointwise Gram–Schmidt orthonormalization -/

section PointwiseGramSchmidt

variable {n : ℕ} {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

attribute [local instance] IsWellOrder.toHasWellFounded

/-- Normalized Gram–Schmidt vectors `Y_k := |Ỹ_k|_g⁻¹ • Ỹ_k` on `ℂⁿ` with respect to the
Hermitian matrix `G`, where `Ỹ_k := X_k - ∑_{i < k} g(X_k, Y_i) • Y_i`. -/
noncomputable def gramSchmidtNormedAt [WellFoundedLT ι]
    (G : Matrix (Fin n) (Fin n) ℂ) (X : ι → Cn n) (k : ι) :
    Cn n :=
  let yTilde : Cn n :=
    X k - ∑ i : Finset.Iio k,
      hermInner G (X k) (gramSchmidtNormedAt G X i.1) • gramSchmidtNormedAt G X i.1
  ((hermNorm G yTilde : ℂ)⁻¹) • yTilde
termination_by k
decreasing_by exact Finset.mem_Iio.mp i.2

variable [WellFoundedLT ι]

/-- Unnormalized Gram–Schmidt vectors `Ỹ_k := X_k - ∑_{i < k} g(X_k, Y_i) • Y_i` on `ℂⁿ`
with respect to the Hermitian matrix `G`. -/
noncomputable def gramSchmidtTildeAt (G : Matrix (Fin n) (Fin n) ℂ) (X : ι → Cn n) (k : ι) :
    Cn n :=
  X k - ∑ i ∈ Finset.Iio k,
    hermInner G (X k) (gramSchmidtNormedAt G X i) • gramSchmidtNormedAt G X i

theorem gramSchmidtTildeAt_def (G : Matrix (Fin n) (Fin n) ℂ) (X : ι → Cn n) (k : ι) :
    gramSchmidtTildeAt G X k =
      X k - ∑ i ∈ Finset.Iio k,
        hermInner G (X k) (gramSchmidtNormedAt G X i) • gramSchmidtNormedAt G X i :=
  rfl

theorem gramSchmidtNormedAt_def (G : Matrix (Fin n) (Fin n) ℂ) (X : ι → Cn n) (k : ι) :
    gramSchmidtNormedAt G X k =
      ((hermNorm G (gramSchmidtTildeAt G X k) : ℂ)⁻¹) • gramSchmidtTildeAt G X k := by
  have ht : gramSchmidtTildeAt G X k =
      X k - ∑ i : Finset.Iio k,
        hermInner G (X k) (gramSchmidtNormedAt G X i.1) • gramSchmidtNormedAt G X i.1 := by
    rw [gramSchmidtTildeAt_def, ← Finset.sum_attach, Finset.attach_eq_univ]
  rw [ht, gramSchmidtNormedAt]

theorem gramSchmidtTildeAt_bot {κ : Type*} [LinearOrder κ] [LocallyFiniteOrder κ] [OrderBot κ]
    [WellFoundedLT κ] (G : Matrix (Fin n) (Fin n) ℂ) (X : κ → Cn n) :
    gramSchmidtTildeAt G X ⊥ = X ⊥ := by
  rw [gramSchmidtTildeAt_def, Finset.Iio_eq_Ico, Finset.Ico_self, Finset.sum_empty, sub_zero]

theorem gramSchmidtNormedAt_bot {κ : Type*} [LinearOrder κ] [LocallyFiniteOrder κ] [OrderBot κ]
    [WellFoundedLT κ] (G : Matrix (Fin n) (Fin n) ℂ) (X : κ → Cn n) :
    gramSchmidtNormedAt G X ⊥ = ((hermNorm G (X ⊥) : ℂ)⁻¹) • X ⊥ := by
  rw [gramSchmidtNormedAt_def, gramSchmidtTildeAt_bot]

/-- Unconditional upward span inclusion: `Y_i` and `Ỹ_i` lie in `span ℂ (X '' Set.Iic k)`
whenever `i ≤ k`. -/
theorem gramSchmidtTildeAt_and_normedAt_mem_span_Iic
    (G : Matrix (Fin n) (Fin n) ℂ) (X : ι → Cn n) (k : ι) :
    (∀ i ≤ k, gramSchmidtTildeAt G X i ∈ Submodule.span ℂ (X '' Set.Iic k)) ∧
      (∀ i ≤ k, gramSchmidtNormedAt G X i ∈ Submodule.span ℂ (X '' Set.Iic k)) := by
  apply wellFounded_lt.induction k
  intro k ih
  have htilde : ∀ i ≤ k, gramSchmidtTildeAt G X i ∈ Submodule.span ℂ (X '' Set.Iic k) := by
    intro i hik
    rw [gramSchmidtTildeAt_def]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨i, hik, rfl⟩) ?_
    refine Submodule.sum_mem _ fun j hj => ?_
    have hji : j < i := Finset.mem_Iio.mp hj
    have hjk : j < k := lt_of_lt_of_le hji hik
    have hmem : gramSchmidtNormedAt G X j ∈ Submodule.span ℂ (X '' Set.Iic j) :=
      (ih j hjk).2 j le_rfl
    exact Submodule.smul_mem _ _
      (Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hjk.le)) hmem)
  refine ⟨htilde, fun i hik => ?_⟩
  rw [gramSchmidtNormedAt_def]
  exact Submodule.smul_mem _ _ (htilde i hik)

theorem gramSchmidtTildeAt_mem_span_Iic (G : Matrix (Fin n) (Fin n) ℂ) (X : ι → Cn n)
    {i k : ι} (hik : i ≤ k) :
    gramSchmidtTildeAt G X i ∈ Submodule.span ℂ (X '' Set.Iic k) :=
  (gramSchmidtTildeAt_and_normedAt_mem_span_Iic G X k).1 i hik

theorem gramSchmidtNormedAt_mem_span_Iic (G : Matrix (Fin n) (Fin n) ℂ) (X : ι → Cn n)
    {i k : ι} (hik : i ≤ k) :
    gramSchmidtNormedAt G X i ∈ Submodule.span ℂ (X '' Set.Iic k) :=
  (gramSchmidtTildeAt_and_normedAt_mem_span_Iic G X k).2 i hik

theorem gramSchmidtNormedAt_mem_span_Iio (G : Matrix (Fin n) (Fin n) ℂ) (X : ι → Cn n)
    {i k : ι} (hik : i < k) :
    gramSchmidtNormedAt G X i ∈ Submodule.span ℂ (X '' Set.Iio k) :=
  Submodule.span_mono (Set.image_mono (fun _ hj => lt_of_le_of_lt hj hik))
    (gramSchmidtNormedAt_mem_span_Iic G X le_rfl)

/-- If `X` is `ℂ`-linearly independent, every unnormalized Gram–Schmidt vector `Ỹ_k` is nonzero
(for *any* matrix `G`). -/
theorem gramSchmidtTildeAt_ne_zero (G : Matrix (Fin n) (Fin n) ℂ) {X : ι → Cn n}
    (hX : LinearIndependent ℂ X) (k : ι) :
    gramSchmidtTildeAt G X k ≠ 0 := by
  intro h0
  have hXk : X k =
      ∑ i ∈ Finset.Iio k, hermInner G (X k) (gramSchmidtNormedAt G X i) • gramSchmidtNormedAt G X i :=
    sub_eq_zero.mp (gramSchmidtTildeAt_def G X k ▸ h0)
  have hmem : X k ∈ Submodule.span ℂ (X '' Set.Iio k) := by
    rw [hXk]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (gramSchmidtNormedAt_mem_span_Iio G X (Finset.mem_Iio.mp hi))
  exact LinearIndependent.notMem_span_image hX (Set.self_notMem_Iio (a := k)) hmem

/-- Positivity of the Gram–Schmidt norm denominator `|Ỹ_k|_g > 0` when `G.PosDef` and
`LinearIndependent ℂ X`. -/
theorem hermNorm_gramSchmidtTildeAt_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) (k : ι) :
    0 < hermNorm G (gramSchmidtTildeAt G X k) :=
  hermNorm_pos hG (gramSchmidtTildeAt_ne_zero G hX k)

theorem hermNormSq_gramSchmidtTildeAt_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) (k : ι) :
    0 < hermNormSq G (gramSchmidtTildeAt G X k) :=
  hermNormSq_pos hG (gramSchmidtTildeAt_ne_zero G hX k)

theorem smul_gramSchmidtNormedAt {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) (k : ι) :
    (hermNorm G (gramSchmidtTildeAt G X k) : ℂ) • gramSchmidtNormedAt G X k =
      gramSchmidtTildeAt G X k := by
  have hne : (hermNorm G (gramSchmidtTildeAt G X k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hermNorm_gramSchmidtTildeAt_pos hG hX k).ne'
  rw [gramSchmidtNormedAt_def, smul_smul, mul_inv_cancel₀ hne, one_smul]

theorem gramSchmidtNormedAt_ne_zero {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) (k : ι) :
    gramSchmidtNormedAt G X k ≠ 0 := by
  intro h0
  have := smul_gramSchmidtNormedAt hG hX k
  rw [h0, smul_zero] at this
  exact gramSchmidtTildeAt_ne_zero G hX k this.symm

theorem mem_span_gramSchmidtNormedAt_Iic {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) {i k : ι} (hik : i ≤ k) :
    X i ∈ Submodule.span ℂ (gramSchmidtNormedAt G X '' Set.Iic k) := by
  have hdecomp : X i =
      (hermNorm G (gramSchmidtTildeAt G X i) : ℂ) • gramSchmidtNormedAt G X i +
        ∑ j ∈ Finset.Iio i,
          hermInner G (X i) (gramSchmidtNormedAt G X j) • gramSchmidtNormedAt G X j := by
    rw [smul_gramSchmidtNormedAt hG hX i, gramSchmidtTildeAt_def, sub_add_cancel]
  rw [hdecomp]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hik, rfl⟩)) ?_
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjk : j ≤ k := (Finset.mem_Iio.mp hj).le.trans hik
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjk, rfl⟩)

/-- Equality of prefix spans `span ℂ {Y_i : i ≤ k} = span ℂ {X_i : i ≤ k}`. -/
theorem span_gramSchmidtNormedAt_Iic {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) (k : ι) :
    Submodule.span ℂ (gramSchmidtNormedAt G X '' Set.Iic k) =
      Submodule.span ℂ (X '' Set.Iic k) :=
  Submodule.span_eq_span
    (Set.image_subset_iff.mpr fun _ hi => gramSchmidtNormedAt_mem_span_Iic G X hi)
    (Set.image_subset_iff.mpr fun _ hi => mem_span_gramSchmidtNormedAt_Iic hG hX hi)

/-- Equality of strict-prefix spans `span ℂ {Y_i : i < k} = span ℂ {X_i : i < k}`. -/
theorem span_gramSchmidtNormedAt_Iio {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) (k : ι) :
    Submodule.span ℂ (gramSchmidtNormedAt G X '' Set.Iio k) =
      Submodule.span ℂ (X '' Set.Iio k) := by
  refine Submodule.span_eq_span (Set.image_subset_iff.mpr fun i hi => ?_)
    (Set.image_subset_iff.mpr fun i hi => ?_)
  · exact gramSchmidtNormedAt_mem_span_Iio G X hi
  · exact Submodule.span_mono (Set.image_mono (fun _ hj => lt_of_le_of_lt hj hi))
      (mem_span_gramSchmidtNormedAt_Iic hG hX (le_refl i))

/-- Equality of full spans `span ℂ (range Y) = span ℂ (range X)`. -/
theorem span_gramSchmidtNormedAt_range {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) :
    Submodule.span ℂ (Set.range (gramSchmidtNormedAt G X)) =
      Submodule.span ℂ (Set.range X) := by
  refine Submodule.span_eq_span (Set.range_subset_iff.mpr fun k => ?_)
    (Set.range_subset_iff.mpr fun k => ?_)
  · exact Submodule.span_mono (Set.image_subset_range X _)
      (gramSchmidtNormedAt_mem_span_Iic G X (le_refl k))
  · exact Submodule.span_mono (Set.image_subset_range (gramSchmidtNormedAt G X) _)
      (mem_span_gramSchmidtNormedAt_Iic hG hX (le_refl k))

/-- Unit `G`-length `g(Y_k, Y_k) = 1` of each normalized Gram–Schmidt vector. -/
theorem hermInner_gramSchmidtNormedAt_self {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) (k : ι) :
    hermInner G (gramSchmidtNormedAt G X k) (gramSchmidtNormedAt G X k) = 1 := by
  rw [gramSchmidtNormedAt_def]
  exact hermInner_smul_inv_hermNorm_self hG (gramSchmidtTildeAt_ne_zero G hX k)

/-- Mutual `G`-orthogonality `g(Y_j, Y_k) = 0` (`j ≠ k`) of normalized Gram–Schmidt vectors. -/
theorem hermInner_gramSchmidtNormedAt_of_ne {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) {j k : ι} (hjk : j ≠ k) :
    hermInner G (gramSchmidtNormedAt G X j) (gramSchmidtNormedAt G X k) = 0 := by
  suffices hlt : ∀ b a : ι, a < b →
      hermInner G (gramSchmidtNormedAt G X b) (gramSchmidtNormedAt G X a) = 0 by
    rcases hjk.lt_or_gt with hlt_jk | hgt_jk
    · rw [hermInner_symm hG.isHermitian, hlt k j hlt_jk, map_zero]
    · exact hlt j k hgt_jk
  intro b
  apply wellFounded_lt.induction b
  intro b ih a hab
  have htilde_orth : hermInner G (gramSchmidtTildeAt G X b) (gramSchmidtNormedAt G X a) = 0 := by
    rw [gramSchmidtTildeAt_def, hermInner_sub_left, hermInner_sum_left]
    have hsum : (∑ i ∈ Finset.Iio b,
        hermInner G (hermInner G (X b) (gramSchmidtNormedAt G X i) • gramSchmidtNormedAt G X i)
          (gramSchmidtNormedAt G X a)) =
        hermInner G (X b) (gramSchmidtNormedAt G X a) := by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_Iio.mpr hab)]
      · rw [hermInner_smul_left, hermInner_gramSchmidtNormedAt_self hG hX a, mul_one]
      · intro i hib hia
        rw [hermInner_smul_left]
        have hia_zero :
            hermInner G (gramSchmidtNormedAt G X i) (gramSchmidtNormedAt G X a) = 0 := by
          rcases hia.lt_or_gt with hia_lt | hai_lt
          · rw [hermInner_symm hG.isHermitian, ih a hab i hia_lt, map_zero]
          · exact ih i (Finset.mem_Iio.mp hib) a hai_lt
        rw [hia_zero, mul_zero]
    rw [hsum, sub_self]
  rw [gramSchmidtNormedAt_def, hermInner_smul_left, htilde_orth, mul_zero]

/-- Kronecker-delta `G`-orthonormality `g(Y_j, Y_k) = δ_{jk}` of normalized Gram–Schmidt vectors
(for `ι = Fin n`, definitionally equal to `Catlin.C87.IsOrthonormalAt G (gramSchmidtNormedAt G X)`). -/
theorem hermInner_gramSchmidtNormedAt [DecidableEq ι] {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosDef) {X : ι → Cn n} (hX : LinearIndependent ℂ X) (j k : ι) :
    hermInner G (gramSchmidtNormedAt G X j) (gramSchmidtNormedAt G X k) =
      if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp [hermInner_gramSchmidtNormedAt_self hG hX j]
  · simp [hjk, hermInner_gramSchmidtNormedAt_of_ne hG hX hjk]

/-- `G`-orthonormality implies `ℂ`-linear independence of `gramSchmidtNormedAt G X`. -/
theorem linearIndependent_gramSchmidtNormedAt {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : ι → Cn n} (hX : LinearIndependent ℂ X) :
    LinearIndependent ℂ (gramSchmidtNormedAt G X) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h0 := congrArg (fun v => hermInner G v (gramSchmidtNormedAt G X i)) hc
  rw [hermInner_zero_left, hermInner_sum_left] at h0
  rw [Finset.sum_eq_single_of_mem i hi] at h0
  · simpa [hermInner_smul_left, hermInner_gramSchmidtNormedAt_self hG hX i] using h0
  · intro j _ hji
    simp [hermInner_smul_left, hermInner_gramSchmidtNormedAt_of_ne hG hX hji]

/-- Upper-triangular property `g(X_i, Y_k) = 0` for `i < k`. -/
theorem hermInner_gramSchmidtNormedAt_inv_triangular {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosDef) {X : ι → Cn n} (hX : LinearIndependent ℂ X) {i k : ι} (hik : i < k) :
    hermInner G (X i) (gramSchmidtNormedAt G X k) = 0 := by
  have hdecomp : X i =
      (hermNorm G (gramSchmidtTildeAt G X i) : ℂ) • gramSchmidtNormedAt G X i +
        ∑ j ∈ Finset.Iio i,
          hermInner G (X i) (gramSchmidtNormedAt G X j) • gramSchmidtNormedAt G X j := by
    rw [smul_gramSchmidtNormedAt hG hX i, gramSchmidtTildeAt_def, sub_add_cancel]
  rw [hdecomp, hermInner_add_left, hermInner_smul_left,
    hermInner_gramSchmidtNormedAt_of_ne hG hX hik.ne, mul_zero, zero_add, hermInner_sum_left]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hermInner_smul_left,
    hermInner_gramSchmidtNormedAt_of_ne hG hX ((Finset.mem_Iio.mp hj).trans hik).ne, mul_zero]

/-- Exact unconditional agreement at `G = 1` with Mathlib's `InnerProductSpace.gramSchmidt` and
`InnerProductSpace.gramSchmidtNormed` on `Cn n = EuclideanSpace ℂ (Fin n)`. -/
theorem gramSchmidtAt_one_eq_mathlib (X : ι → Cn n) (k : ι) :
    gramSchmidtTildeAt (1 : Matrix (Fin n) (Fin n) ℂ) X k =
        InnerProductSpace.gramSchmidt ℂ X k ∧
      gramSchmidtNormedAt (1 : Matrix (Fin n) (Fin n) ℂ) X k =
        InnerProductSpace.gramSchmidtNormed ℂ X k := by
  apply wellFounded_lt.induction k
  intro k ih
  have htilde : gramSchmidtTildeAt (1 : Matrix (Fin n) (Fin n) ℂ) X k =
      InnerProductSpace.gramSchmidt ℂ X k := by
    rw [gramSchmidtTildeAt_def, InnerProductSpace.gramSchmidt_def]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_Iio.mp hi
    obtain ⟨_, ihN⟩ := ih i hik
    rw [ihN, Submodule.starProjection_singleton, InnerProductSpace.gramSchmidtNormed,
      hermInner_one_eq_inner]
    set u : Cn n := InnerProductSpace.gramSchmidt ℂ X i
    by_cases hu : u = 0
    · simp [hu]
    · rw [inner_smul_left, map_inv₀, RCLike.conj_ofReal, smul_smul, RCLike.ofReal_eq_complex_ofReal]
      push_cast
      congr 1
      ring
  refine ⟨htilde, ?_⟩
  rw [gramSchmidtNormedAt_def, htilde, hermNorm_one, InnerProductSpace.gramSchmidtNormed,
    RCLike.ofReal_eq_complex_ofReal]

theorem gramSchmidtTildeAt_one_eq_gramSchmidt (X : ι → Cn n) (k : ι) :
    gramSchmidtTildeAt (1 : Matrix (Fin n) (Fin n) ℂ) X k =
      InnerProductSpace.gramSchmidt ℂ X k :=
  (gramSchmidtAt_one_eq_mathlib X k).1

theorem gramSchmidtNormedAt_one_eq_gramSchmidtNormed (X : ι → Cn n) (k : ι) :
    gramSchmidtNormedAt (1 : Matrix (Fin n) (Fin n) ℂ) X k =
      InnerProductSpace.gramSchmidtNormed ℂ X k :=
  (gramSchmidtAt_one_eq_mathlib X k).2

/-- Structural `Fin.snoc` characterization: any sequence of finite tuples `gs : (m : ℕ) → Fin m → Cn n`
satisfying the `Fin.snoc` Gram–Schmidt step (such as `Catlin.C83.W9.gramSchmidtAux` with
`H = (G⁻¹)ᵀ`) agrees pointwise with `gramSchmidtNormedAt H (fun j : Fin m => v j.val)`. -/
theorem gramSchmidt_snoc_eq (H : Matrix (Fin n) (Fin n) ℂ) (v : ℕ → Cn n)
    (gs : (m : ℕ) → Fin m → Cn n)
    (hstep : ∀ k : ℕ,
      let prev := gs k
      let u : Cn n := v k - ∑ j : Fin k, hermInner H (v k) (prev j) • prev j
      gs (k + 1) = Fin.snoc prev (((hermNorm H u : ℂ)⁻¹) • u)) :
    ∀ (m : ℕ) (i : Fin m),
      gs m i = gramSchmidtNormedAt H (fun j : Fin m => v j.val) i := by
  have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (i : Fin m₁),
      gramSchmidtNormedAt H (fun j : Fin m₂ => v j.val) (Fin.castLE h i) =
        gramSchmidtNormedAt H (fun j : Fin m₁ => v j.val) i := by
    intro m₁ m₂ h i
    apply wellFounded_lt.induction i
    intro i ih
    rw [gramSchmidtNormedAt_def, gramSchmidtNormedAt_def]
    suffices ht : gramSchmidtTildeAt H (fun j : Fin m₂ => v j.val) (Fin.castLE h i) =
        gramSchmidtTildeAt H (fun j : Fin m₁ => v j.val) i by
      rw [ht]
    rw [gramSchmidtTildeAt_def, gramSchmidtTildeAt_def]
    congr 1
    have hmap : Finset.Iio (Fin.castLE h i) = (Finset.Iio i).map (Fin.castLEEmb h) := by
      ext x
      simp only [Finset.mem_Iio, Finset.mem_map, Fin.castLEEmb_apply, Fin.lt_def,
        Fin.val_castLE]
      constructor
      · intro hx
        exact ⟨⟨x.val, hx.trans i.isLt⟩, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hai : a < i := Finset.mem_Iio.mp ha
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, ih a hai]
  intro m
  induction m with
  | zero =>
    intro i
    exact i.elim0
  | succ k ih =>
    intro i
    rw [hstep k]
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      rw [gramSchmidtNormedAt_def, gramSchmidtTildeAt_def]
      have hlast : Finset.Iio (Fin.last k) = Finset.univ.map Fin.castSuccEmb := by
        ext x
        simp only [Finset.mem_Iio, Fin.lt_def, Fin.val_last, Finset.mem_map, Finset.mem_univ,
          true_and, Fin.castSuccEmb_apply]
        constructor
        · intro hx
          exact ⟨⟨x.val, hx⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          exact j.isLt
      have hut : (v k - ∑ j : Fin k, hermInner H (v k) (gs k j) • gs k j) =
          (fun j : Fin (k + 1) => v j.val) (Fin.last k) -
            ∑ x ∈ Finset.Iio (Fin.last k),
              hermInner H ((fun j : Fin (k + 1) => v j.val) (Fin.last k))
                (gramSchmidtNormedAt H (fun j : Fin (k + 1) => v j.val) x) •
                gramSchmidtNormedAt H (fun j : Fin (k + 1) => v j.val) x := by
        rw [hlast, Finset.sum_map]
        simp only [Fin.val_last, Fin.castSuccEmb_apply]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : gs k j =
            gramSchmidtNormedAt H (fun l : Fin (k + 1) => v l.val) j.castSucc := by
          rw [ih j]
          exact (hcast (Nat.le_succ k) j).symm
        rw [hj]
      rw [hut]
    | cast j =>
      rw [Fin.snoc_castSucc, ih j]
      exact (hcast (Nat.le_succ k) j).symm

end PointwiseGramSchmidt

/-! ## 3. Smooth (`C^r`, in particular `C^∞`) parametric dependence -/

section SmoothGramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem contDiffOn_hermInner {r : WithTop ℕ∞} {U : Set E}
    {G : E → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ a b : Fin n, ContDiffOn ℝ r (fun z => G z a b) U)
    {X Y : E → Cn n} (hX : ContDiffOn ℝ r X U) (hY : ContDiffOn ℝ r Y U) :
    ContDiffOn ℝ r (fun z => hermInner (G z) (X z) (Y z)) U := by
  have hXa : ∀ a : Fin n, ContDiffOn ℝ r (fun z => X z a) U :=
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hX
  have hYb : ∀ b : Fin n, ContDiffOn ℝ r (fun z => conj (Y z b)) U := fun b =>
    Complex.conjCLE.contDiff.comp_contDiffOn ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hY b)
  unfold hermInner
  exact ContDiffOn.sum fun a _ =>
    ContDiffOn.sum fun b _ => ((hG a b).mul (hXa a)).mul (hYb b)

theorem contDiffOn_hermNormSq {r : WithTop ℕ∞} {U : Set E}
    {G : E → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ a b : Fin n, ContDiffOn ℝ r (fun z => G z a b) U)
    {X : E → Cn n} (hX : ContDiffOn ℝ r X U) :
    ContDiffOn ℝ r (fun z => hermNormSq (G z) (X z)) U :=
  Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_hermInner hG hX hX)

theorem contDiffOn_hermNorm {r : WithTop ℕ∞} {U : Set E}
    {G : E → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ a b : Fin n, ContDiffOn ℝ r (fun z => G z a b) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    {X : E → Cn n} (hX : ContDiffOn ℝ r X U) (hX_ne : ∀ z ∈ U, X z ≠ 0) :
    ContDiffOn ℝ r (fun z => hermNorm (G z) (X z)) U :=
  (contDiffOn_hermNormSq hG hX).sqrt fun z hz => (hermNormSq_pos (hG_pos z hz) (hX_ne z hz)).ne'

theorem contDiffOn_complex_smul {r : WithTop ℕ∞} {U : Set E}
    {c : E → ℂ} {X : E → Cn n}
    (hc : ContDiffOn ℝ r c U) (hX : ContDiffOn ℝ r X U) :
    ContDiffOn ℝ r (fun z => c z • X z) U :=
  (contDiffOn_piLp (𝕜 := ℝ) 2).mpr fun a =>
    hc.mul ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hX a)

/-- Joint `C^r` smoothness on `U` of both `z ↦ gramSchmidtTildeAt (G z) (X · z) k` and
`z ↦ gramSchmidtNormedAt (G z) (X · z) k` under `C^r` positive definite metric `G` and `C^r`
pointwise linearly independent vectors `X`. -/
theorem contDiffOn_gramSchmidtTildeAt_and_normedAt
    {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    {r : WithTop ℕ∞} {U : Set E}
    {G : E → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ a b : Fin n, ContDiffOn ℝ r (fun z => G z a b) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    {X : ι → E → Cn n}
    (hX : ∀ k : ι, ContDiffOn ℝ r (X k) U)
    (hX_lin : ∀ z ∈ U, LinearIndependent ℂ (fun k => X k z))
    (k : ι) :
    ContDiffOn ℝ r (fun z => gramSchmidtTildeAt (G z) (fun i => X i z) k) U ∧
      ContDiffOn ℝ r (fun z => gramSchmidtNormedAt (G z) (fun i => X i z) k) U := by
  apply wellFounded_lt.induction k
  intro k ih
  have htilde : ContDiffOn ℝ r (fun z => gramSchmidtTildeAt (G z) (fun i => X i z) k) U := by
    have heq : (fun z => gramSchmidtTildeAt (G z) (fun i => X i z) k) =
        fun z => X k z - ∑ i ∈ Finset.Iio k,
          hermInner (G z) (X k z) (gramSchmidtNormedAt (G z) (fun j => X j z) i) •
            gramSchmidtNormedAt (G z) (fun j => X j z) i := by
      funext z
      exact gramSchmidtTildeAt_def (G z) (fun i => X i z) k
    rw [heq]
    refine (hX k).sub (ContDiffOn.sum fun i hi => ?_)
    have hik : i < k := Finset.mem_Iio.mp hi
    have hYi : ContDiffOn ℝ r (fun z => gramSchmidtNormedAt (G z) (fun j => X j z) i) U :=
      (ih i hik).2
    exact contDiffOn_complex_smul (contDiffOn_hermInner hG (hX k) hYi) hYi
  have hnorm : ContDiffOn ℝ r
      (fun z => hermNorm (G z) (gramSchmidtTildeAt (G z) (fun i => X i z) k)) U :=
    contDiffOn_hermNorm hG hG_pos htilde fun z hz =>
      gramSchmidtTildeAt_ne_zero (G z) (hX_lin z hz) k
  have hnorm_cplx : ContDiffOn ℝ r
      (fun z => (hermNorm (G z) (gramSchmidtTildeAt (G z) (fun i => X i z) k) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hnorm
  have hinv : ContDiffOn ℝ r
      (fun z => ((hermNorm (G z) (gramSchmidtTildeAt (G z) (fun i => X i z) k) : ℂ))⁻¹) U :=
    hnorm_cplx.inv fun z hz =>
      Complex.ofReal_ne_zero.mpr
        (hermNorm_gramSchmidtTildeAt_pos (hG_pos z hz) (hX_lin z hz) k).ne'
  have hnormed : ContDiffOn ℝ r (fun z => gramSchmidtNormedAt (G z) (fun i => X i z) k) U := by
    have heq : (fun z => gramSchmidtNormedAt (G z) (fun i => X i z) k) =
        fun z => ((hermNorm (G z) (gramSchmidtTildeAt (G z) (fun i => X i z) k) : ℂ))⁻¹ •
          gramSchmidtTildeAt (G z) (fun i => X i z) k := by
      funext z
      exact gramSchmidtNormedAt_def (G z) (fun i => X i z) k
    rw [heq]
    exact contDiffOn_complex_smul hinv htilde
  exact ⟨htilde, hnormed⟩

theorem contDiffOn_gramSchmidtTildeAt
    {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    {r : WithTop ℕ∞} {U : Set E}
    {G : E → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ a b : Fin n, ContDiffOn ℝ r (fun z => G z a b) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    {X : ι → E → Cn n}
    (hX : ∀ k : ι, ContDiffOn ℝ r (X k) U)
    (hX_lin : ∀ z ∈ U, LinearIndependent ℂ (fun k => X k z))
    (k : ι) :
    ContDiffOn ℝ r (fun z => gramSchmidtTildeAt (G z) (fun i => X i z) k) U :=
  (contDiffOn_gramSchmidtTildeAt_and_normedAt hG hG_pos hX hX_lin k).1

theorem contDiffOn_gramSchmidtNormedAt
    {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    {r : WithTop ℕ∞} {U : Set E}
    {G : E → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ a b : Fin n, ContDiffOn ℝ r (fun z => G z a b) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    {X : ι → E → Cn n}
    (hX : ∀ k : ι, ContDiffOn ℝ r (X k) U)
    (hX_lin : ∀ z ∈ U, LinearIndependent ℂ (fun k => X k z))
    (k : ι) :
    ContDiffOn ℝ r (fun z => gramSchmidtNormedAt (G z) (fun i => X i z) k) U :=
  (contDiffOn_gramSchmidtTildeAt_and_normedAt hG hG_pos hX hX_lin k).2

/-- Entrywise `C^r` smoothness of `z ↦ (G z)⁻¹ a b` when `G` has `C^r` entries and `(G z).det ≠ 0`
on `U`. -/
theorem contDiffOn_matrix_inv_entry {r : WithTop ℕ∞} {U : Set E}
    {G : E → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ a b : Fin n, ContDiffOn ℝ r (fun z => G z a b) U)
    (hdet : ∀ z ∈ U, (G z).det ≠ 0) (a b : Fin n) :
    ContDiffOn ℝ r (fun z => (G z)⁻¹ a b) U := by
  have hdet_fn : ∀ {M : E → Matrix (Fin n) (Fin n) ℂ},
      (∀ i j : Fin n, ContDiffOn ℝ r (fun z => M z i j) U) →
      ContDiffOn ℝ r (fun z => (M z).det) U := by
    intro M hM
    have heq : (fun z => (M z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M z (σ i) i := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM (σ i) i)
  have hadj : ContDiffOn ℝ r (fun z => (G z).adjugate a b) U := by
    have heq : (fun z => (G z).adjugate a b) =
        fun z => ((G z).updateRow b (Pi.single a 1)).det := by
      funext z
      exact Matrix.adjugate_apply (G z) a b
    rw [heq]
    refine hdet_fn fun i j => ?_
    by_cases hi : i = b
    · subst hi
      simpa only [Matrix.updateRow_self] using contDiffOn_const
    · simpa only [Matrix.updateRow_ne hi] using hG i j
  have hinv_eq : (fun z => (G z)⁻¹ a b) =
      fun z => ((G z).det)⁻¹ * (G z).adjugate a b := by
    funext z
    simp [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv_eq]
  exact ((hdet_fn hG).inv hdet).mul hadj

/-- `C^r` smoothness of covector Gram–Schmidt `gramSchmidtNormedAt ((G z)⁻¹)ᵀ` on `U`
(directly serving `Catlin.C83.W9.stdCoframe` in `c83:aux:W9-normal-coords`). -/
theorem contDiffOn_gramSchmidtNormedAt_inv_transpose
    {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    {r : WithTop ℕ∞} {U : Set E}
    {G : E → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ a b : Fin n, ContDiffOn ℝ r (fun z => G z a b) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    {X : ι → E → Cn n}
    (hX : ∀ k : ι, ContDiffOn ℝ r (X k) U)
    (hX_lin : ∀ z ∈ U, LinearIndependent ℂ (fun k => X k z))
    (k : ι) :
    ContDiffOn ℝ r (fun z => gramSchmidtNormedAt ((G z)⁻¹).transpose (fun i => X i z) k) U :=
  contDiffOn_gramSchmidtNormedAt
    (fun a b => contDiffOn_matrix_inv_entry hG (fun z hz => det_ne_zero_of_posDef (hG_pos z hz)) b a)
    (fun z hz => posDef_inv_transpose (hG_pos z hz))
    hX hX_lin k

end SmoothGramSchmidt

/-! ## 4. `(1,0)` Vector-Field Wrappers, Strongly Adapted Boundary Frames, and Unitary Columns -/

section VectorFieldAndAdapted

variable {n m : ℕ}

/-- Section-level unnormalized Gram–Schmidt `(1,0)` vector fields
`Ỹ_k(z) := X_k(z) - ∑_{i < k} g_z(X_k(z), Y_i(z)) • Y_i(z)`. -/
noncomputable def gramSchmidtTildeField
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (X : Fin m → VField n) (k : Fin m) : VField n :=
  fun z => gramSchmidtTildeAt (G z) (fun i => X i z) k

/-- Section-level normalized Gram–Schmidt `(1,0)` vector fields
`Y_k(z) := |Ỹ_k(z)|_{g_z}⁻¹ • Ỹ_k(z)`. -/
noncomputable def gramSchmidtField
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (X : Fin m → VField n) (k : Fin m) : VField n :=
  fun z => gramSchmidtNormedAt (G z) (fun i => X i z) k

/-- Pointwise `(1,0)` differential `ξ ↦ dAt f z ξ` as a `ℂ`-linear functional `Cn n →ₗ[ℂ] ℂ`. -/
noncomputable def dAtLinearMap (f : Cn n → ℂ) (z : Cn n) : Cn n →ₗ[ℂ] ℂ where
  toFun ξ := dAt f z ξ
  map_add' ξ η := by
    simp only [dAt_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ξ := by
    simp only [dAt_def, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

theorem vfield_apply_eq_dAt (L : VField n) (f : Cn n → ℂ) (z : Cn n) :
    L.apply f z = dAt f z (L z) := by
  simp only [VField.apply_def, dAt_def]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- If `X_0, …, X_{m-1}` annihilate `f` at `z`, then every Gram–Schmidt field
`gramSchmidtField G X k` also annihilates `f` at `z`. -/
theorem gramSchmidtField_apply_eq_zero (G : Cn n → Matrix (Fin n) (Fin n) ℂ)
    (X : Fin m → VField n) (f : Cn n → ℂ) {z : Cn n}
    (hXf : ∀ i : Fin m, (X i).apply f z = 0) (k : Fin m) :
    (gramSchmidtField G X k).apply f z = 0 := by
  rw [vfield_apply_eq_dAt]
  change dAtLinearMap f z (gramSchmidtNormedAt (G z) (fun i => X i z) k) = 0
  have hmem : gramSchmidtNormedAt (G z) (fun i => X i z) k ∈
      Submodule.span ℂ ((fun i => X i z) '' Set.Iic k) :=
    gramSchmidtNormedAt_mem_span_Iic (G z) (fun i => X i z) (le_refl k)
  have hker : Submodule.span ℂ ((fun i => X i z) '' Set.Iic k) ≤ LinearMap.ker (dAtLinearMap f z) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩
    change dAt f z (X i z) = 0
    rw [← vfield_apply_eq_dAt]
    exact hXf i
  exact hker hmem

/-- Step 1 of `pde:lem:chart-exists`: if `r : Cn n → ℝ` has `fderiv ℝ r z₀ ≠ 0`, then
`∂r(z₀) ≠ 0`, i.e. `dz p (cplx r) z₀ ≠ 0` for some `p : Fin n`. -/
theorem exists_dz_cplx_ne_zero_of_fderiv_ne_zero {r : Cn n → ℝ} {z₀ : Cn n}
    (hdr : fderiv ℝ r z₀ ≠ 0) :
    ∃ p : Fin n, dz p (cplx r) z₀ ≠ 0 := by
  by_contra hall
  simp only [not_exists, Classical.not_not] at hall
  have hr_diff : DifferentiableAt ℝ r z₀ := by
    by_contra hnd
    exact hdr (fderiv_zero_of_not_differentiableAt hnd)
  have hcplx_fderiv : HasFDerivAt (cplx r) (Complex.ofRealCLM.comp (fderiv ℝ r z₀)) z₀ :=
    Complex.ofRealCLM.hasFDerivAt.comp z₀ hr_diff.hasFDerivAt
  have hbar : ∀ p : Fin n, dzbar p (cplx r) z₀ = 0 := by
    intro p
    have hc : (fun y => conj (cplx r y)) = cplx r := by
      funext y; simp [cplx]
    have hconj := conj_dz p (cplx r) z₀
    rw [hc, hall p, map_zero] at hconj
    exact hconj.symm
  apply hdr
  ext v
  have hv0 : fderiv ℝ (cplx r) z₀ v = 0 := by
    rw [← dzDir_add_dzbarDir v (cplx r) z₀, dzDir_eq_sum, dzbarDir_eq_sum]
    simp [hall, hbar]
  rw [hcplx_fderiv.fderiv] at hv0
  simpa using congrArg Complex.re hv0

/-- Order-preserving index skip `Fin (n - 1) → Fin n` omitting `p : Fin n`. -/
def skipFinIdx {n : ℕ} (p : Fin n) (i : Fin (n - 1)) : Fin n :=
  if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFinIdx_ne {n : ℕ} (p : Fin n) (i : Fin (n - 1)) :
    skipFinIdx p i ≠ p := by
  unfold skipFinIdx
  split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp only at this <;> omega

theorem skipFinIdx_injective {n : ℕ} (p : Fin n) :
    Function.Injective (skipFinIdx p) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  unfold skipFinIdx at hv
  split_ifs at hv with hi hj hj <;> exact Fin.ext (by dsimp only at hv; omega)

theorem exists_skipFinIdx_eq {n : ℕ} {p q : Fin n} (hpq : q ≠ p) :
    ∃ i : Fin (n - 1), skipFinIdx p i = q := by
  have hval : q.val ≠ p.val := fun h => hpq (Fin.ext h)
  by_cases hlt : q.val < p.val
  · refine ⟨⟨q.val, by omega⟩, ?_⟩
    simp [skipFinIdx, hlt]
  · refine ⟨⟨q.val - 1, by omega⟩, ?_⟩
    have hgt : p.val < q.val := by omega
    have hnot : ¬ (q.val - 1 < p.val) := by omega
    simp only [skipFinIdx, hnot, ↓reduceIte]
    exact Fin.ext (by dsimp only; omega)

/-- Step 3 span characterization: if `m + 1 = n`, `dz p (cplx r) z ≠ 0`, and `X : Fin m → VField n`
is pointwise linearly independent at `z` with `(X i).apply (cplx r) z = 0`, then
`gramSchmidtField G X · z` spans `holTangent r z` (`ker ∂r(z) ∩ T^{1,0}_z`) when `(G z).PosDef`. -/
theorem span_gramSchmidtField_eq_holTangent {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    {X : Fin m → VField n} {r : Cn n → ℝ} {z : Cn n}
    (hm : m + 1 = n) (hG : (G z).PosDef)
    (hdr : ∃ p : Fin n, dz p (cplx r) z ≠ 0)
    (hX_lin : LinearIndependent ℂ (fun i => X i z))
    (hX_tan : ∀ i : Fin m, (X i).apply (cplx r) z = 0) :
    Submodule.span ℂ (Set.range fun i => gramSchmidtField G X i z) = holTangent r z := by
  change Submodule.span ℂ (Set.range (gramSchmidtNormedAt (G z) (fun i => X i z))) = holTangent r z
  rw [span_gramSchmidtNormedAt_range hG hX_lin]
  have hsub : Submodule.span ℂ (Set.range fun i => X i z) ≤ holTangent r z := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change dAt (cplx r) z (X i z) = 0
    rw [← vfield_apply_eq_dAt]
    exact hX_tan i
  obtain ⟨p, hp⟩ := hdr
  have hker : holTangent r z = LinearMap.ker (dAtLinearMap (cplx r) z) := rfl
  have hsurj : Function.Surjective (dAtLinearMap (cplx r) z) := by
    intro c
    refine ⟨(c / dz p (cplx r) z) • Cn.e p, ?_⟩
    change dAt (cplx r) z ((c / dz p (cplx r) z) • Cn.e p) = c
    rw [dAt_def, Fintype.sum_eq_single p]
    · simp [Cn.e]
      exact mul_div_cancel₀ c hp
    · intro k hkp
      simp [Cn.e, hkp]
  have hdim_ker : Module.finrank ℂ (holTangent r z) = m := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (dAtLinearMap (cplx r) z)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin, ← hker] at hrk
    omega
  have hdim_span : Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => X i z)) = m := by
    rw [finrank_span_eq_card hX_lin, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hsub (by rw [hdim_span, hdim_ker])

/-- Complete Steps 1–4 construction for `pde:lem:chart-exists`: given `1 ≤ n`, an open set
`O ⊆ Cn n`, `z₀ ∈ O`, `r : Cn n → ℝ` smooth on `O` with `fderiv ℝ r z₀ ≠ 0`, and a smooth
positive definite Hermitian metric `G` on `O`, there exist `ρ > 0` with
`Metric.ball z₀ ρ ⊆ O` and a `C^∞` `(1,0)` frame `L : Fin n → VField n` on `Metric.ball z₀ ρ`
that is pointwise `G`-orthonormal, annihilates `cplx r` in indices `< n - 1` (with tangential
span equal to `holTangent r z`), and has `((L ⟨n - 1, _⟩).apply (cplx r) z).im = 0` and
`0 < ((L ⟨n - 1, _⟩).apply (cplx r) z).re`. -/
theorem exists_strongly_adapted_frame_ball (hn : 1 ≤ n)
    {O : Set (Cn n)} (hO : IsOpen O) {z₀ : Cn n} (hz₀ : z₀ ∈ O)
    {r : Cn n → ℝ} (hr : ContDiffOn ℝ ∞ r O) (hdr : fderiv ℝ r z₀ ≠ 0)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => G z a b) O)
    (hG_pos : ∀ z ∈ O, (G z).PosDef) :
    let normalIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    ∃ (ρ : ℝ) (L : Fin n → VField n),
      0 < ρ ∧
      Metric.ball z₀ ρ ⊆ O ∧
      (∀ j : Fin n, ContDiffOn ℝ ∞ (L j) (Metric.ball z₀ ρ)) ∧
      (∀ z ∈ Metric.ball z₀ ρ, ∀ a b : Fin n,
        hermInner (G z) (L a z) (L b z) = if a = b then 1 else 0) ∧
      (∀ j : Fin n, j ≠ normalIdx → ∀ z ∈ Metric.ball z₀ ρ,
        (L j).apply (cplx r) z = 0) ∧
      (∀ z ∈ Metric.ball z₀ ρ, ((L normalIdx).apply (cplx r) z).im = 0) ∧
      (∀ z ∈ Metric.ball z₀ ρ, 0 < ((L normalIdx).apply (cplx r) z).re) ∧
      (∀ z ∈ Metric.ball z₀ ρ,
        Submodule.span ℂ (Set.range fun i : Fin (n - 1) => L ⟨i.val, by omega⟩ z) =
          holTangent r z) := by
  dsimp only
  set normalIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  -- Step 1: pick p with ∂_{z_p} r(z₀) ≠ 0
  obtain ⟨p, hp0⟩ := exists_dz_cplx_ne_zero_of_fderiv_ne_zero hdr
  have hdz_smooth : ∀ k : Fin n, ContDiffOn ℝ ∞ (dz k (cplx r)) O := fun k =>
    hr.cplx.dz hO k
  -- Step 2: open ball B = ball z₀ ρ ⊆ O where ∂_{z_p} r(z) ≠ 0
  have hopen_nz : IsOpen {z ∈ O | dz p (cplx r) z ≠ 0} := by
    have hcont : ContinuousOn (dz p (cplx r)) O := (hdz_smooth p).continuousOn
    exact hcont.isOpen_inter_preimage hO isOpen_compl_singleton
  obtain ⟨ρ, hρ_pos, hB_sub_nz⟩ := Metric.isOpen_iff.mp hopen_nz z₀ ⟨hz₀, hp0⟩
  set B : Set (Cn n) := Metric.ball z₀ ρ
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_sub_O : B ⊆ O := fun z hz => (hB_sub_nz hz).1
  have hp_nz : ∀ z ∈ B, dz p (cplx r) z ≠ 0 := fun z hz => (hB_sub_nz hz).2
  -- Tangential raw vector fields X̃_i = ∂_{skip p i} - (r_{skip p i} / r_p) ∂_p
  let Xtilde : Fin (n - 1) → VField n := fun i z =>
    Cn.e (skipFinIdx p i) - (dz (skipFinIdx p i) (cplx r) z / dz p (cplx r) z) • Cn.e p
  have hXtilde_smooth : ∀ i : Fin (n - 1), ContDiffOn ℝ ∞ (Xtilde i) B := by
    intro i
    have hdiv : ContDiffOn ℝ ∞ (fun z => dz (skipFinIdx p i) (cplx r) z / dz p (cplx r) z) B := by
      simp_rw [div_eq_mul_inv]
      exact ((hdz_smooth (skipFinIdx p i)).mono hB_sub_O).mul
        (((hdz_smooth p).mono hB_sub_O).inv hp_nz)
    exact (contDiffOn_const (𝕜 := ℝ)).sub
      (contDiffOn_complex_smul hdiv (contDiffOn_const (𝕜 := ℝ)))
  have hXtilde_lin : ∀ z ∈ B, LinearIndependent ℂ (fun i => Xtilde i z) := by
    intro z _
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval := congrArg (fun v : Cn n => v (skipFinIdx p i)) hc
    simp only [PiLp.zero_apply] at hval
    have hsum_eval : (∑ j : Fin (n - 1), c j • Xtilde j z) (skipFinIdx p i) = c i := by
      have hcoord : ∀ j : Fin (n - 1),
          (Xtilde j z) (skipFinIdx p i) = if j = i then 1 else 0 := by
        intro j
        have hip : skipFinIdx p i ≠ p := skipFinIdx_ne p i
        by_cases hji : j = i
        · subst hji
          simp [Xtilde, Cn.e, hip]
        · have hne_idx : skipFinIdx p i ≠ skipFinIdx p j := fun h => hji (skipFinIdx_injective p h.symm)
          simp [Xtilde, Cn.e, hip, hne_idx, hji]
      have hval_sum : (∑ j : Fin (n - 1), c j • Xtilde j z) (skipFinIdx p i) =
          ∑ j : Fin (n - 1), c j * (Xtilde j z) (skipFinIdx p i) := by
        change (WithLp.equiv 2 (Fin n → ℂ) (∑ j : Fin (n - 1), c j • Xtilde j z)) (skipFinIdx p i) = _
        simp
      rw [hval_sum]
      simp_rw [hcoord]
      simp
    rwa [hsum_eval] at hval
  have hXtilde_tan : ∀ i : Fin (n - 1), ∀ z ∈ B, (Xtilde i).apply (cplx r) z = 0 := by
    intro i z hz
    rw [VField.apply_def]
    have hterm : ∀ k : Fin n,
        Xtilde i z k * dz k (cplx r) z =
          (if k = skipFinIdx p i then dz (skipFinIdx p i) (cplx r) z else 0) -
            (if k = p then (dz (skipFinIdx p i) (cplx r) z / dz p (cplx r) z) * dz p (cplx r) z else 0) := by
      intro k
      by_cases hk1 : k = skipFinIdx p i
      · subst hk1
        have hne : skipFinIdx p i ≠ p := skipFinIdx_ne p i
        simp [Xtilde, Cn.e, hne]
      · by_cases hk2 : k = p
        · subst hk2
          simp [Xtilde, Cn.e, hk1]
        · simp [Xtilde, Cn.e, hk1, hk2]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    simp [div_mul_cancel₀ _ (hp_nz z hz)]
  -- Step 3: apply Gram–Schmidt to Xtilde on B
  let Y : Fin (n - 1) → VField n := gramSchmidtField G Xtilde
  have hG_smooth_B : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => G z a b) B :=
    fun a b => (hG_smooth a b).mono hB_sub_O
  have hG_pos_B : ∀ z ∈ B, (G z).PosDef := fun z hz => hG_pos z (hB_sub_O hz)
  have hY_smooth : ∀ i : Fin (n - 1), ContDiffOn ℝ ∞ (Y i) B := fun i =>
    contDiffOn_gramSchmidtNormedAt hG_smooth_B hG_pos_B hXtilde_smooth hXtilde_lin i
  have hY_orth : ∀ z ∈ B, ∀ i j : Fin (n - 1),
      hermInner (G z) (Y i z) (Y j z) = if i = j then 1 else 0 := fun z hz i j =>
    hermInner_gramSchmidtNormedAt (hG_pos_B z hz) (hXtilde_lin z hz) i j
  have hY_tan : ∀ i : Fin (n - 1), ∀ z ∈ B, (Y i).apply (cplx r) z = 0 := fun i z hz =>
    gramSchmidtField_apply_eq_zero G Xtilde (cplx r) (fun j => hXtilde_tan j z hz) i
  have hY_span : ∀ z ∈ B,
      Submodule.span ℂ (Set.range fun i : Fin (n - 1) => Y i z) = holTangent r z := fun z hz =>
    span_gramSchmidtField_eq_holTangent (Nat.sub_add_cancel hn) (hG_pos_B z hz)
      ⟨p, hp_nz z hz⟩ (hXtilde_lin z hz) (fun i => hXtilde_tan i z hz)
  -- Step 4: Riesz normal field N(z)_k = conj ((G(z)⁻¹ ∇r(z))_k) and normalization L_n = N / |N|_g
  let gradR : Cn n → Fin n → ℂ := fun z j => dz j (cplx r) z
  let N : VField n := fun z => Cn.mk fun k => conj (((G z)⁻¹.mulVec (gradR z)) k)
  have hN_riesz : ∀ z ∈ B, ∀ X : Cn n,
      hermInner (G z) X (N z) = ∑ j : Fin n, X j * dz j (cplx r) z := by
    intro z hz X
    have hdet : IsUnit (G z).det := (det_ne_zero_of_posDef (hG_pos_B z hz)).isUnit
    have hG_inv : G z * (G z)⁻¹ = 1 := Matrix.mul_nonsing_inv (G z) hdet
    have hconjN : (fun k : Fin n => conj (N z k)) = (G z)⁻¹.mulVec (gradR z) := by
      funext k
      simp [N]
    have hGmul : ∀ j : Fin n, ∑ k : Fin n, G z j k * conj (N z k) = dz j (cplx r) z := by
      intro j
      calc ∑ k : Fin n, G z j k * conj (N z k)
          = (G z).mulVec (fun k => conj (N z k)) j := rfl
        _ = ((G z).mulVec ((G z)⁻¹.mulVec (gradR z))) j := by rw [hconjN]
        _ = ((G z * (G z)⁻¹).mulVec (gradR z)) j := by rw [Matrix.mulVec_mulVec]
        _ = gradR z j := by rw [hG_inv, Matrix.one_mulVec]
    unfold hermInner
    calc ∑ j : Fin n, ∑ k : Fin n, G z j k * X j * conj (N z k)
        = ∑ j : Fin n, X j * (∑ k : Fin n, G z j k * conj (N z k)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin n, X j * dz j (cplx r) z := by
          refine Finset.sum_congr rfl fun j _ => by rw [hGmul j]
  have hN_ne : ∀ z ∈ B, N z ≠ 0 := by
    intro z hz hN0
    have h := hN_riesz z hz (Cn.e p)
    rw [hN0, hermInner_zero_right, Fintype.sum_eq_single p] at h
    · simp [Cn.e] at h
      exact hp_nz z hz h.symm
    · intro j hjp
      simp [Cn.e, hjp]
  have hN_smooth : ContDiffOn ℝ ∞ N B := by
    rw [VField.contDiffOn_iff_coeff]
    intro k
    have heq : N.coeff k = fun z => ∑ j : Fin n, conj ((G z)⁻¹ k j * dz j (cplx r) z) := by
      funext z
      simp [VField.coeff, N, gradR, Matrix.mulVec, dotProduct, map_sum]
    rw [heq]
    refine ContDiffOn.sum fun j _ => Complex.conjCLE.contDiff.comp_contDiffOn ?_
    exact (contDiffOn_matrix_inv_entry hG_smooth_B
      (fun z hz => det_ne_zero_of_posDef (hG_pos_B z hz)) k j).mul
      ((hdz_smooth j).mono hB_sub_O)
  let Ln : VField n := fun z => ((hermNorm (G z) (N z) : ℂ)⁻¹) • N z
  have hLn_smooth : ContDiffOn ℝ ∞ Ln B := by
    have hn_smooth : ContDiffOn ℝ ∞ (fun z => hermNorm (G z) (N z)) B :=
      contDiffOn_hermNorm hG_smooth_B hG_pos_B hN_smooth hN_ne
    have hinv : ContDiffOn ℝ ∞ (fun z => ((hermNorm (G z) (N z) : ℂ))⁻¹) B :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hn_smooth).inv fun z hz =>
        Complex.ofReal_ne_zero.mpr (hermNorm_pos (hG_pos_B z hz) (hN_ne z hz)).ne'
    exact contDiffOn_complex_smul hinv hN_smooth
  have hLn_apply : ∀ z ∈ B, Ln.apply (cplx r) z = (hermNorm (G z) (N z) : ℂ) := by
    intro z hz
    have hpos : 0 < hermNorm (G z) (N z) := hermNorm_pos (hG_pos_B z hz) (hN_ne z hz)
    have hne : (hermNorm (G z) (N z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [VField.apply_def, ← hN_riesz z hz (Ln z)]
    dsimp only [Ln]
    rw [hermInner_smul_left, hermInner_self_eq_ofReal (hG_pos_B z hz).isHermitian,
      ← sq_hermNorm (hG_pos_B z hz) (N z), Complex.ofReal_pow]
    field_simp [hne]
  -- Assemble full adapted frame L_0, …, L_{n-1}
  let L : Fin n → VField n := fun j =>
    if hj : j.val < n - 1 then Y ⟨j.val, hj⟩ else Ln
  have hL_lt : ∀ (i : Fin (n - 1)), L ⟨i.val, by omega⟩ = Y i := by
    intro i
    simp [L, i.isLt]
  have hL_norm : L normalIdx = Ln := by
    simp [L, normalIdx]
  refine ⟨ρ, L, hρ_pos, hB_sub_O, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.val < n - 1
    · simpa [L, hj] using hY_smooth ⟨j.val, hj⟩
    · simpa [L, hj] using hLn_smooth
  · intro z hz a b
    by_cases ha : a.val < n - 1
    · by_cases hb : b.val < n - 1
      · have hab_iff : (⟨a.val, ha⟩ : Fin (n - 1)) = ⟨b.val, hb⟩ ↔ a = b := by
          constructor
          · intro h; exact Fin.ext (congrArg (Fin.val (n := n - 1)) h)
          · intro h; subst h; rfl
        simpa [L, ha, hb, hab_iff] using hY_orth z hz ⟨a.val, ha⟩ ⟨b.val, hb⟩
      · have hab : a ≠ b := fun h => hb (h ▸ ha)
        simp only [L, ha, hb, ↓reduceDIte, hab, ↓reduceIte]
        dsimp only [Ln]
        rw [hermInner_smul_right, hN_riesz z hz (Y ⟨a.val, ha⟩ z),
          ← VField.apply_def, hY_tan ⟨a.val, ha⟩ z hz, mul_zero]
    · by_cases hb : b.val < n - 1
      · have hab : a ≠ b := fun h => ha (h ▸ hb)
        simp only [L, ha, hb, ↓reduceDIte, hab, ↓reduceIte]
        rw [hermInner_symm (hG_pos_B z hz).isHermitian]
        dsimp only [Ln]
        rw [hermInner_smul_right, hN_riesz z hz (Y ⟨b.val, hb⟩ z),
          ← VField.apply_def, hY_tan ⟨b.val, hb⟩ z hz, mul_zero, map_zero]
      · have hab : a = b := Fin.ext (by omega)
        subst hab
        simp only [L, ha, ↓reduceDIte, ↓reduceIte]
        exact hermInner_smul_inv_hermNorm_self (hG_pos_B z hz) (hN_ne z hz)
  · intro j hj z hz
    have hj_lt : j.val < n - 1 := by
      have hv : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
      omega
    simpa [L, hj_lt] using hY_tan ⟨j.val, hj_lt⟩ z hz
  · intro z hz
    rw [hL_norm, hLn_apply z hz, Complex.ofReal_im]
  · intro z hz
    rw [hL_norm, hLn_apply z hz, Complex.ofReal_re]
    exact hermNorm_pos (hG_pos_B z hz) (hN_ne z hz)
  · intro z hz
    simp_rw [hL_lt]
    exact hY_span z hz

/-- Unitary column completion via Euclidean Gram–Schmidt (`c83:aux:W9-normal-coords` Step 1):
given any unit vector `u ∈ Cn n` (`‖u‖ = 1`) and index `idx : Fin n`, there is a unitary matrix
`U ∈ Matrix.unitaryGroup (Fin n) ℂ` whose `idx`-th column is `u`, i.e.
`Cn.mk (U.mulVec (Cn.e idx).ofLp) = u` (`∀ i : Fin n, U i idx = u i`). -/
theorem exists_unitary_col_eq {u : Cn n} (hu : ‖u‖ = 1) (idx : Fin n) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
      (∀ i : Fin n, U i idx = u i) ∧ Cn.mk (U.mulVec (Cn.e idx).ofLp) = u := by
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu
  let s : Set (Cn n) := {u}
  have hs_lin : LinearIndepOn ℂ id s := by
    change LinearIndependent ℂ (fun x : s => (x : Cn n))
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨x, hx⟩
    have hxu : x = u := Set.mem_singleton_iff.mp hx
    subst x
    have hsum : (∑ i : s, c i • (i : Cn n)) = c ⟨u, rfl⟩ • u := by
      rw [Finset.sum_eq_single ⟨u, rfl⟩]
      · intro b _ hb
        exfalso
        apply hb
        exact Subtype.ext (Set.mem_singleton_iff.mp b.2)
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hsum] at hc
    exact (smul_eq_zero.mp hc).resolve_right hu_ne
  let bExt := Module.Basis.extend hs_lin
  have hu_mem : u ∈ hs_lin.extend (Set.subset_univ s) :=
    hs_lin.subset_extend (Set.subset_univ s) (Set.mem_singleton u)
  have hcard : Fintype.card (hs_lin.extend (Set.subset_univ s)) = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis bExt, finrank_euclideanSpace_fin, Fintype.card_fin]
  let e0 : hs_lin.extend (Set.subset_univ s) ≃ Fin n :=
    Fintype.equivOfCardEq hcard
  let z0 : Fin n := ⟨0, Nat.zero_lt_of_lt idx.isLt⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap (e0 ⟨u, hu_mem⟩) z0
  let e : Fin n ≃ hs_lin.extend (Set.subset_univ s) := (e0.trans σ).symm
  have he0_sub : e z0 = ⟨u, hu_mem⟩ := by
    change e0.symm (σ.symm z0) = ⟨u, hu_mem⟩
    simp [σ]
  let B : Module.Basis (Fin n) ℂ (Cn n) := bExt.reindex e.symm
  have hB0 : B z0 = u := by
    have hb : B z0 = bExt (e z0) := by simp [B]
    rw [hb, he0_sub]
    simp [bExt]
  let Y : Fin n → Cn n := gramSchmidtNormedAt (1 : Matrix (Fin n) (Fin n) ℂ) B
  have hG1 : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef := Matrix.PosDef.one
  have hY_orth : ∀ a b : Fin n, hermInner 1 (Y a) (Y b) = if a = b then 1 else 0 :=
    fun a b => hermInner_gramSchmidtNormedAt hG1 B.linearIndependent a b
  have hIio0 : Finset.Iio z0 = ∅ := by
    ext x
    simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt, Fin.le_def, z0]
    exact Nat.zero_le x.val
  have hY0 : Y z0 = u := by
    change gramSchmidtNormedAt (1 : Matrix (Fin n) (Fin n) ℂ) B z0 = u
    rw [gramSchmidtNormedAt_def, gramSchmidtTildeAt_def, hIio0, Finset.sum_empty, sub_zero,
      hB0, hermNorm_one, hu]
    simp
  let τ : Equiv.Perm (Fin n) := Equiv.swap z0 idx
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Y (τ j) i
  have hU_star_mul : U.conjTranspose * U = 1 := by
    ext a b
    have horth := hY_orth (τ b) (τ a)
    rw [hermInner_one] at horth
    have hsum : (U.conjTranspose * U) a b = ∑ i : Fin n, Y (τ b) i * conj (Y (τ a) i) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def]
      simp [U, mul_comm]
    rw [hsum, horth, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : τ b ≠ τ a := fun h => hab (τ.injective h).symm
      simp [hab, hne]
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr hU_star_mul
  have hU_col : ∀ i : Fin n, U i idx = u i := by
    intro i
    simp [U, τ, hY0]
  refine ⟨U, hU_unit, hU_col, ?_⟩
  apply Cn.ext
  intro i
  simp only [Matrix.mulVec, dotProduct]
  change ∑ j : Fin n, U i j * (Cn.e idx : Cn n) j = u i
  rw [Fintype.sum_eq_single idx]
  · simp [Cn.e, hU_col i]
  · intro j hj
    simp [Cn.e, hj]

end VectorFieldAndAdapted

end Catlin.Standard.Algebra
