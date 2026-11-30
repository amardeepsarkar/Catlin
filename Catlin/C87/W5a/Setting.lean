import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Wirtinger
import Catlin.Core.VectorField
import Catlin.Core.Hermitian
import Catlin.Core.Domain

/-!
# Catlin.C87.W5a.Setting

Standing setting for the `W5` chapters (Catlin 1987, §§1–2, pp. 131, 134):
* `Setting n`: bundled domain `Ω ⊂ ℂⁿ` (`n ≥ 1`, bounded, open), global smooth defining function `r`,
  open neighbourhood `Nhd ⊇ closure Ω`, and entrywise smooth positive definite Hermitian metric
  matrix `G` on `Nhd`.
* `metricInnerAt`, `metricNormSqAt`, `metricNormAt`: pointwise Hermitian inner product
  `g_z(X, Y) = ∑_{j,k} G_{jk}(z) X^j conj(Y^k)` on `T^{1,0}_z` (linear in `X`, conjugate-linear in `Y`).
* `metricDensity`, `Setting.kappa`, `Setting.dVg`: volume density `κ_g = Re(det G)` and volume measure
  `dV_g = κ_g dλ` (`volume.withDensity`).
* `japaneseBracket ξ = √(1 + ‖ξ‖²)`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder

namespace Catlin.C87

/-- [c87:conv:W5-setting] Standing domain, global defining function, and smooth Hermitian metric
for Catlin 1987, §§1–2. -/
structure Setting (n : ℕ) where
  /-- Dimension `n ≥ 1`. -/
  hn : 1 ≤ n
  /-- Bounded open domain `Ω ⊂ ℂⁿ`. -/
  Ω : Set (Cn n)
  isOpen_Ω : IsOpen Ω
  isBounded_Ω : Bornology.IsBounded Ω
  /-- Global smooth defining function `r : ℂⁿ → ℝ` with `Ω = {r < 0}` and `bΩ = {r = 0}`. -/
  r : Cn n → ℝ
  isDef : IsDefiningFunction Ω r
  /-- Open neighbourhood `Nhd ⊇ closure Ω` carrying the smooth Hermitian metric `G`. -/
  Nhd : Set (Cn n)
  isOpen_Nhd : IsOpen Nhd
  closure_sub : closure Ω ⊆ Nhd
  /-- Hermitian metric matrix `G(z) = (G_{jk}(z))_{j,k}` on `T^{1,0}_z`. -/
  G : Cn n → Matrix (Fin n) (Fin n) ℂ
  smooth_G : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd
  posDef_G : ∀ z ∈ Nhd, (G z).PosDef

/-! ## Pointwise Hermitian metric on `T^{1,0}_z` -/

/-- Pointwise Hermitian inner product `g(X, Y) = ∑_{j,k} G_{jk} X^j conj(Y^k)` on `ℂⁿ`,
`ℂ`-linear in `X` and conjugate-linear in `Y`. -/
def metricInnerAt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (X Y : Cn n) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n, G j k * X j * conj (Y k)

/-- Squared pointwise metric norm `g(X, X).re`. -/
def metricNormSqAt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (X : Cn n) : ℝ :=
  (metricInnerAt G X X).re

/-- Pointwise metric norm `√(g(X, X).re)`. -/
noncomputable def metricNormAt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (X : Cn n) : ℝ :=
  Real.sqrt (metricNormSqAt G X)

/-- Metric volume density `κ_g = Re(det G)` (`= det G > 0` when `G` is positive definite). -/
noncomputable def metricDensity {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  G.det.re

/-- Japanese bracket `⟨ξ⟩ = (1 + ‖ξ‖²)^{1/2}` on any normed additive group. -/
noncomputable def japaneseBracket {E : Type*} [NormedAddCommGroup E] (ξ : E) : ℝ :=
  Real.sqrt (1 + ‖ξ‖ ^ 2)

section MetricAlgebra

variable {n : ℕ}

@[simp] theorem metricInnerAt_zero_left (G : Matrix (Fin n) (Fin n) ℂ) (Y : Cn n) :
    metricInnerAt G 0 Y = 0 := by
  simp [metricInnerAt]

@[simp] theorem metricInnerAt_zero_right (G : Matrix (Fin n) (Fin n) ℂ) (X : Cn n) :
    metricInnerAt G X 0 = 0 := by
  simp [metricInnerAt]

theorem metricInnerAt_add_left (G : Matrix (Fin n) (Fin n) ℂ) (X₁ X₂ Y : Cn n) :
    metricInnerAt G (X₁ + X₂) Y = metricInnerAt G X₁ Y + metricInnerAt G X₂ Y := by
  simp only [metricInnerAt, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem metricInnerAt_add_right (G : Matrix (Fin n) (Fin n) ℂ) (X Y₁ Y₂ : Cn n) :
    metricInnerAt G X (Y₁ + Y₂) = metricInnerAt G X Y₁ + metricInnerAt G X Y₂ := by
  simp only [metricInnerAt, PiLp.add_apply, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem metricInnerAt_smul_left (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (X Y : Cn n) :
    metricInnerAt G (c • X) Y = c * metricInnerAt G X Y := by
  simp only [metricInnerAt, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem metricInnerAt_smul_right (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (X Y : Cn n) :
    metricInnerAt G X (c • Y) = conj c * metricInnerAt G X Y := by
  simp only [metricInnerAt, PiLp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem metricInnerAt_symm {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) (X Y : Cn n) :
    metricInnerAt G Y X = conj (metricInnerAt G X Y) := by
  unfold metricInnerAt
  rw [map_sum]
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hjk : G k j = conj (G j k) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hG k) j).symm
  rw [hjk]
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

theorem metricInnerAt_self_im {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) (X : Cn n) :
    (metricInnerAt G X X).im = 0 := by
  have h := congrArg Complex.im (metricInnerAt_symm hG X X)
  simp only [Complex.conj_im] at h
  linarith

@[simp] theorem metricInnerAt_one (X Y : Cn n) :
    metricInnerAt (1 : Matrix (Fin n) (Fin n) ℂ) X Y = ∑ j : Fin n, X j * conj (Y j) := by
  unfold metricInnerAt
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single j]
  · simp
  · intro k hk
    simp [Matrix.one_apply_ne' hk]

@[simp] theorem metricNormSqAt_one (X : Cn n) :
    metricNormSqAt (1 : Matrix (Fin n) (Fin n) ℂ) X = ‖X‖ ^ 2 := by
  rw [metricNormSqAt, metricInnerAt_one, PiLp.norm_sq_eq_of_L2]
  have h : (∑ j : Fin n, X j * conj (X j)) = ∑ j : Fin n, ((‖X j‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Connection between `metricInnerAt G X X` and Mathlib's quadratic form `star y ⬝ᵥ (G *ᵥ y)`
at `y = star X.ofLp`. -/
theorem metricInnerAt_self_eq_dotProduct (G : Matrix (Fin n) (Fin n) ℂ) (X : Cn n) :
    metricInnerAt G X X = dotProduct (star (star X.ofLp)) (G.mulVec (star X.ofLp)) := by
  rw [star_star]
  simp only [metricInnerAt, Matrix.mulVec, dotProduct, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem metricNormSqAt_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) {X : Cn n}
    (hX : X ≠ 0) : 0 < metricNormSqAt G X := by
  have hy : star X.ofLp ≠ 0 := by
    intro h0
    apply hX
    apply Cn.ext
    intro j
    have hj := congrFun (congrArg star h0) j
    simpa using hj
  have hpos := hG.dotProduct_mulVec_pos hy
  rw [Complex.lt_def] at hpos
  unfold metricNormSqAt
  rw [metricInnerAt_self_eq_dotProduct G X]
  simpa using hpos.1

theorem metricNormSqAt_nonneg {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) (X : Cn n) :
    0 ≤ metricNormSqAt G X := by
  by_cases hX : X = 0
  · subst hX; simp [metricNormSqAt]
  · exact (metricNormSqAt_pos hG hX).le

theorem metricDensity_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    0 < metricDensity G := by
  have hd : (0 : ℂ) < G.det := hG.det_pos
  rw [Complex.lt_def] at hd
  simpa [metricDensity] using hd.1

theorem det_eq_metricDensity {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    G.det = (metricDensity G : ℂ) := by
  have hd : (0 : ℂ) < G.det := hG.det_pos
  rw [Complex.lt_def] at hd
  apply Complex.ext
  · rfl
  · simpa using hd.2.symm

@[simp] theorem metricDensity_one : metricDensity (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp [metricDensity]

end MetricAlgebra

/-! ## Japanese bracket API -/

section JapaneseBracket

variable {E : Type*} [NormedAddCommGroup E]

theorem one_le_sq_japaneseBracket_arg (ξ : E) : 1 ≤ 1 + ‖ξ‖ ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg ‖ξ‖)

@[simp] theorem sq_japaneseBracket (ξ : E) : japaneseBracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_japaneseBracket (ξ : E) : 1 ≤ japaneseBracket ξ := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (one_le_sq_japaneseBracket_arg ξ)

theorem japaneseBracket_pos (ξ : E) : 0 < japaneseBracket ξ :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket ξ)

theorem norm_le_japaneseBracket (ξ : E) : ‖ξ‖ ≤ japaneseBracket ξ := by
  calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
    _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)

@[simp] theorem japaneseBracket_zero : japaneseBracket (0 : E) = 1 := by
  simp [japaneseBracket]

@[simp] theorem japaneseBracket_neg (ξ : E) : japaneseBracket (-ξ) = japaneseBracket ξ := by
  simp [japaneseBracket]

end JapaneseBracket

/-! ## Derived objects and API on `Setting` -/

namespace Setting

variable {n : ℕ} (S : Setting n)

/-- The `0`-based normal index `⟨n - 1, _⟩ : Fin n` corresponding to blueprint index `n`. -/
def normalIdx : Fin n :=
  ⟨n - 1, Nat.sub_lt S.hn Nat.one_pos⟩

@[simp] theorem val_normalIdx : S.normalIdx.val = n - 1 := rfl

theorem lt_normalIdx_iff (j : Fin n) : j.val < n - 1 ↔ j ≠ S.normalIdx := by
  have hj := j.isLt
  constructor
  · intro hlt h; subst h; exact Nat.lt_irrefl _ hlt
  · intro hne
    have hv : j.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
    omega

/-- Pointwise Hermitian metric `g_z(X, Y)` of `S` at `z`. -/
def metricAt (z : Cn n) (X Y : Cn n) : ℂ :=
  metricInnerAt (S.G z) X Y

/-- Pointwise squared norm `|X|_{g_z}^2` of `X ∈ T^{1,0}_z`. -/
def metricNormSq (z : Cn n) (X : Cn n) : ℝ :=
  metricNormSqAt (S.G z) X

/-- Volume density `κ_g(z) = Re(det G(z))` of `S`. -/
noncomputable def kappa (z : Cn n) : ℝ :=
  metricDensity (S.G z)

/-- Volume measure `dV_g = κ_g dλ` (`volume.withDensity`). -/
noncomputable def dVg : MeasureTheory.Measure (Cn n) :=
  MeasureTheory.volume.withDensity fun z => ENNReal.ofReal (S.kappa z)

theorem isCompact_closure : IsCompact (closure S.Ω) :=
  S.isBounded_Ω.isCompact_closure

theorem sub_Nhd : S.Ω ⊆ S.Nhd :=
  subset_closure.trans S.closure_sub

theorem frontier_sub_Nhd : frontier S.Ω ⊆ S.Nhd :=
  frontier_subset_closure.trans S.closure_sub

/-- On `Setting n`, `closure S.Ω = {z | S.r z ≤ 0}`. -/
theorem mem_closure_iff (z : Cn n) : z ∈ closure S.Ω ↔ S.r z ≤ 0 := by
  rw [closure_eq_interior_union_frontier, S.isOpen_Ω.interior_eq, Set.mem_union,
    S.isDef.mem_iff, S.isDef.frontier_iff, le_iff_lt_or_eq]

theorem isHermitian_G {z : Cn n} (hz : z ∈ S.Nhd) : (S.G z).IsHermitian :=
  (S.posDef_G z hz).isHermitian

theorem kappa_pos {z : Cn n} (hz : z ∈ S.Nhd) : 0 < S.kappa z :=
  metricDensity_pos (S.posDef_G z hz)

theorem det_G_eq_kappa {z : Cn n} (hz : z ∈ S.Nhd) : (S.G z).det = (S.kappa z : ℂ) :=
  det_eq_metricDensity (S.posDef_G z hz)

theorem det_G_ne_zero {z : Cn n} (hz : z ∈ S.Nhd) : (S.G z).det ≠ 0 := by
  rw [S.det_G_eq_kappa hz]
  exact Complex.ofReal_ne_zero.mpr (S.kappa_pos hz).ne'

theorem isUnit_det_G {z : Cn n} (hz : z ∈ S.Nhd) : IsUnit (S.G z).det :=
  (S.det_G_ne_zero hz).isUnit

theorem isUnit_G {z : Cn n} (hz : z ∈ S.Nhd) : IsUnit (S.G z) :=
  (Matrix.isUnit_iff_isUnit_det (S.G z)).mpr (S.isUnit_det_G hz)

/-- Smoothness of `z ↦ det (S.G z)` on `S.Nhd`. -/
theorem contDiffOn_det_G : ContDiffOn ℝ ∞ (fun z => (S.G z).det) S.Nhd := by
  have heq : (fun z => (S.G z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, S.G z (σ i) i := by
    funext z
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (contDiffOn_prod fun i _ => S.smooth_G (σ i) i)

/-- Smoothness of the volume density `κ_g` on `S.Nhd`. -/
theorem contDiffOn_kappa : ContDiffOn ℝ ∞ S.kappa S.Nhd :=
  Complex.reCLM.contDiff.comp_contDiffOn S.contDiffOn_det_G

theorem continuousOn_kappa_closure : ContinuousOn S.kappa (closure S.Ω) :=
  (S.contDiffOn_kappa.mono S.closure_sub).continuousOn

end Setting

end Catlin.C87
