import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Algebra.MatrixSqrt

Positive square root of positive semidefinite and positive definite Hermitian complex matrices,
openness of the positive definite cone inside the real vector space of Hermitian matrices,
continuity on the positive semidefinite cone, real-analyticity (`AnalyticOnNhd ℝ`) and `C^k`
smoothness on the positive definite cone, and sesquilinear / `Cn` norm-squared / compact-shift
identities.

Used by `Catlin.Cited.matrixSqrt` (`found:matrix-sqrt`) and downstream Taylor decomposition in
`Catlin.C87.W6.decomp` (`c87:aux:W6-decomp`).
-/

set_option autoImplicit false

open Catlin
open scoped ComplexOrder ComplexConjugate ContDiff Matrix Topology

namespace Catlin.Standard.Algebra

/-! ### 1. Positive square root `matrixPosSqrt` and algebraic properties -/

open scoped MatrixOrder in
/-- The positive semidefinite square root `P^{1/2}` of a complex square matrix `P`, defined via
Mathlib's non-unital continuous functional calculus `CFC.sqrt P`. It equals `0` if `P` is not
positive semidefinite, and is the unique positive semidefinite matrix `Q` satisfying `Q * Q = P`
(equivalently `Qᴴ * Q = P`) when `P.PosSemidef`. -/
noncomputable def matrixPosSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  CFC.sqrt P

open scoped MatrixOrder in
@[simp]
theorem matrixPosSqrt_eq_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) : matrixPosSqrt P = CFC.sqrt P := rfl

section Algebraic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder in
@[simp]
theorem matrixPosSqrt_zero : matrixPosSqrt (0 : Matrix ι ι ℂ) = 0 :=
  CFC.sqrt_zero

open scoped MatrixOrder in
/-- For every matrix `P`, `matrixPosSqrt P` is positive semidefinite. -/
theorem matrixPosSqrt_posSemidef (P : Matrix ι ι ℂ) : (matrixPosSqrt P).PosSemidef :=
  Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)

/-- For every matrix `P`, `matrixPosSqrt P` is Hermitian (`(matrixPosSqrt P)ᴴ = matrixPosSqrt P`). -/
theorem matrixPosSqrt_isHermitian (P : Matrix ι ι ℂ) : (matrixPosSqrt P).IsHermitian :=
  (matrixPosSqrt_posSemidef P).isHermitian

@[simp]
theorem conjTranspose_matrixPosSqrt (P : Matrix ι ι ℂ) :
    (matrixPosSqrt P)ᴴ = matrixPosSqrt P :=
  (matrixPosSqrt_isHermitian P).eq

open scoped MatrixOrder in
theorem matrixPosSqrt_of_not_posSemidef {P : Matrix ι ι ℂ} (h : ¬P.PosSemidef) :
    matrixPosSqrt P = 0 :=
  CFC.sqrt_of_not_nonneg (mt Matrix.LE.le.posSemidef h)

open scoped MatrixOrder in
/-- If `P` is positive semidefinite, then `matrixPosSqrt P * matrixPosSqrt P = P`. -/
theorem matrixPosSqrt_mul_self {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    matrixPosSqrt P * matrixPosSqrt P = P :=
  CFC.sqrt_mul_sqrt_self P hP.nonneg

/-- If `P` is positive semidefinite, then `(matrixPosSqrt P)ᴴ * matrixPosSqrt P = P`. -/
theorem conjTranspose_matrixPosSqrt_mul_self {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    (matrixPosSqrt P)ᴴ * matrixPosSqrt P = P := by
  rw [conjTranspose_matrixPosSqrt, matrixPosSqrt_mul_self hP]

/-- If `P` is positive semidefinite, then `matrixPosSqrt P * (matrixPosSqrt P)ᴴ = P`. -/
theorem matrixPosSqrt_mul_conjTranspose_self {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    matrixPosSqrt P * (matrixPosSqrt P)ᴴ = P := by
  rw [conjTranspose_matrixPosSqrt, matrixPosSqrt_mul_self hP]

open scoped MatrixOrder in
/-- For a positive semidefinite matrix `Q`, `matrixPosSqrt (Q * Q) = Q`. -/
theorem matrixPosSqrt_mul_self_eq_self {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) :
    matrixPosSqrt (Q * Q) = Q :=
  CFC.sqrt_mul_self Q hQ.nonneg

/-- For a positive semidefinite matrix `Q`, `matrixPosSqrt (Qᴴ * Q) = Q`. -/
theorem matrixPosSqrt_conjTranspose_mul_self_eq_self {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) :
    matrixPosSqrt (Qᴴ * Q) = Q := by
  rw [hQ.isHermitian.eq, matrixPosSqrt_mul_self_eq_self hQ]

/-- Uniqueness of the positive semidefinite square root (`Q * Q = P` form). -/
theorem matrixPosSqrt_unique {P Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) (hsq : Q * Q = P) :
    Q = matrixPosSqrt P := by
  rw [← hsq, matrixPosSqrt_mul_self_eq_self hQ]

/-- Uniqueness of the positive semidefinite square root (`Qᴴ * Q = P` form). -/
theorem matrixPosSqrt_unique_conjTranspose {P Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef)
    (hsq : Qᴴ * Q = P) : Q = matrixPosSqrt P := by
  rw [← hsq, matrixPosSqrt_conjTranspose_mul_self_eq_self hQ]

open scoped MatrixOrder in
theorem matrixPosSqrt_eq_iff {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    matrixPosSqrt P = Q ↔ Q * Q = P :=
  CFC.sqrt_eq_iff P Q hP.nonneg hQ.nonneg

@[simp]
theorem matrixPosSqrt_one : matrixPosSqrt (1 : Matrix ι ι ℂ) = 1 :=
  (matrixPosSqrt_unique Matrix.PosSemidef.one (one_mul 1)).symm

/-- If `P` is positive definite, then `matrixPosSqrt P` is invertible (`IsUnit`). -/
theorem matrixPosSqrt_isUnit {P : Matrix ι ι ℂ} (hP : P.PosDef) :
    IsUnit (matrixPosSqrt P) := by
  have hdet_prod : (matrixPosSqrt P).det * (matrixPosSqrt P).det = P.det := by
    rw [← Matrix.det_mul, matrixPosSqrt_mul_self hP.posSemidef]
  have hdet_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [← hdet_prod] at hdet_unit
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet_unit)

open scoped MatrixOrder in
/-- If `P` is positive definite, then `matrixPosSqrt P` is positive definite. -/
theorem matrixPosSqrt_posDef {P : Matrix ι ι ℂ} (hP : P.PosDef) :
    (matrixPosSqrt P).PosDef :=
  ((matrixPosSqrt_posSemidef P).posDef_iff_isUnit).mpr (matrixPosSqrt_isUnit hP)

open scoped MatrixOrder in
/-- For positive semidefinite `P`, `matrixPosSqrt P` is positive definite iff `P` is. -/
theorem matrixPosSqrt_posDef_iff {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    (matrixPosSqrt P).PosDef ↔ P.PosDef := by
  refine ⟨fun hQ => ?_, matrixPosSqrt_posDef⟩
  rw [hP.posDef_iff_isUnit, ← matrixPosSqrt_mul_self hP]
  exact hQ.isUnit.mul hQ.isUnit

/-- Positive real scaling of `matrixPosSqrt`: `((c : ℂ) • P)^{1/2} = √c • P^{1/2}` for `c ≥ 0`. -/
theorem matrixPosSqrt_smul {P : Matrix ι ι ℂ} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    matrixPosSqrt ((c : ℂ) • P) = (Real.sqrt c : ℂ) • matrixPosSqrt P := by
  set Q : Matrix ι ι ℂ := (Real.sqrt c : ℂ) • matrixPosSqrt P
  have hQ_herm : Q.IsHermitian := by
    change ((Real.sqrt c : ℂ) • matrixPosSqrt P)ᴴ = (Real.sqrt c : ℂ) • matrixPosSqrt P
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      conjTranspose_matrixPosSqrt]
  have hQ_psd : Q.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQ_herm fun x => ?_
    have hmul : Q *ᵥ x = (Real.sqrt c : ℂ) • (matrixPosSqrt P *ᵥ x) :=
      Matrix.smul_mulVec (Real.sqrt c : ℂ) (matrixPosSqrt P) x
    have hsc_nonneg : (0 : ℂ) ≤ (Real.sqrt c : ℂ) :=
      RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg c)
    rw [hmul, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hsc_nonneg ((matrixPosSqrt_posSemidef P).dotProduct_mulVec_nonneg x)
  have hQ_sq : Q * Q = (c : ℂ) • P := by
    change ((Real.sqrt c : ℂ) • matrixPosSqrt P) * ((Real.sqrt c : ℂ) • matrixPosSqrt P) =
      (c : ℂ) • P
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, matrixPosSqrt_mul_self hP]
    congr 1
    exact_mod_cast Real.mul_self_sqrt hc
  exact (matrixPosSqrt_unique hQ_psd hQ_sq).symm

end Algebraic

/-! ### 2. Entrywise continuity and openness of the positive definite Hermitian cone -/

section TopologyAndOpenness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuity on a set into `Matrix m n α` is equivalent to entrywise continuity on that set. -/
theorem continuousOn_matrix_iff {X m n α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    {F : X → Matrix m n α} {s : Set X} :
    ContinuousOn F s ↔ ∀ (i : m) (j : n), ContinuousOn (fun x => F x i j) s := by
  constructor
  · intro hF i j
    have hij : Continuous (fun M : Matrix m n α => M i j) := by fun_prop
    exact hij.comp_continuousOn hF
  · intro hF
    exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hF i j

/-- Global continuity into `Matrix m n α` is equivalent to entrywise continuity. -/
theorem continuous_matrix_iff {X m n α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    {F : X → Matrix m n α} :
    Continuous F ↔ ∀ (i : m) (j : n), Continuous (fun x => F x i j) := by
  simp_rw [← continuousOn_univ]
  exact continuousOn_matrix_iff

omit [DecidableEq ι] in
/-- There is an open subset `U ⊆ Matrix ι ι ℂ` (defined by strict positivity of the real part of
the quadratic form on the compact unit sphere of `EuclideanSpace ℂ ι`) whose intersection with the
Hermitian matrices is precisely the set of positive definite matrices. -/
theorem exists_isOpen_posDef_iff :
    ∃ U : Set (Matrix ι ι ℂ), IsOpen U ∧
      ∀ M : Matrix ι ι ℂ, M.IsHermitian → (M.PosDef ↔ M ∈ U) := by
  let S : Set (EuclideanSpace ℂ ι) := Metric.sphere 0 1
  let q : Matrix ι ι ℂ × EuclideanSpace ℂ ι → ℝ :=
    fun p => (star p.2.ofLp ⬝ᵥ (p.1 *ᵥ p.2.ofLp)).re
  have hq_cont : Continuous q := by
    change Continuous (fun p : Matrix ι ι ℂ × EuclideanSpace ℂ ι =>
      (∑ i : ι, conj (p.2.ofLp i) * ∑ j : ι, p.1 i j * p.2.ofLp j).re)
    have hofLp : Continuous (fun p : Matrix ι ι ℂ × EuclideanSpace ℂ ι => p.2.ofLp) :=
      (PiLp.continuous_ofLp 2 (fun _ : ι => ℂ)).comp continuous_snd
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)
    refine Continuous.mul (Complex.continuous_conj.comp ((continuous_apply i).comp hofLp)) ?_
    refine continuous_finsetSum _ fun j _ => ?_
    have hMij : Continuous (fun p : Matrix ι ι ℂ × EuclideanSpace ℂ ι => p.1 i j) := by fun_prop
    exact hMij.mul ((continuous_apply j).comp hofLp)
  have hopen_pair : IsOpen {p : Matrix ι ι ℂ × EuclideanSpace ℂ ι | 0 < q p} :=
    isOpen_lt continuous_const hq_cont
  have hU_open : IsOpen {M : Matrix ι ι ℂ | ∀ v ∈ S, 0 < q (M, v)} := by
    rw [isOpen_iff_mem_nhds]
    intro M₀ hM₀
    have hsub : ({M₀} : Set (Matrix ι ι ℂ)) ×ˢ S ⊆ {p | 0 < q p} := by
      intro p hp
      have h1 : p.1 = M₀ := Set.mem_singleton_iff.mp hp.1
      change 0 < q (p.1, p.2)
      rw [h1]
      exact hM₀ p.2 hp.2
    obtain ⟨u, w, hu_open, _, hM₀_u, hS_w, huv⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1)
        hopen_pair hsub
    refine Filter.mem_of_superset (hu_open.mem_nhds (hM₀_u (Set.mem_singleton M₀))) ?_
    intro M hM v hv
    exact huv ⟨hM, hS_w hv⟩
  refine ⟨{M : Matrix ι ι ℂ | ∀ v ∈ S, 0 < q (M, v)}, hU_open, fun M hM => ⟨?_, ?_⟩⟩
  · intro hPos v hv
    have hv_norm : ‖v‖ = 1 := by simpa [S] using hv
    have hv_ne : v.ofLp ≠ 0 := by
      intro h0
      have : v = 0 := (WithLp.equiv 2 (ι → ℂ)).injective h0
      simp [this] at hv_norm
    exact hPos.re_dotProduct_pos hv_ne
  · intro hMv
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun x hx => ?_
    let w : EuclideanSpace ℂ ι := WithLp.toLp 2 x
    have hw_ne : w ≠ 0 := fun h0 => hx (congrArg WithLp.ofLp h0)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let c : ℝ := ‖w‖⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hw_pos
    let v : EuclideanSpace ℂ ι := c • w
    have hvS : v ∈ S := by
      simp [S, v, c, norm_smul, Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ hw_pos.ne']
    have hpos_v : 0 < q (M, v) := hMv v hvS
    have hq_scale : q (M, v) = c ^ 2 * (star x ⬝ᵥ (M *ᵥ x)).re := by
      have hv_eq : v.ofLp = (c : ℂ) • x := by
        ext i
        simp [v, w, Algebra.smul_def]
      have hdot : star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) =
          ((c ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ (M *ᵥ x)) := by
        rw [hv_eq, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
        push_cast
        ring
      dsimp [q]
      rw [hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hq_scale] at hpos_v
    have hre_pos : 0 < (star x ⬝ᵥ (M *ᵥ x)).re :=
      pos_of_mul_pos_right hpos_v (sq_nonneg c)
    have him_zero : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
      have hconj : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) :=
        hM.star_dotProduct_mulVec_comm x x
      have := congrArg Complex.im hconj
      simp only [RCLike.star_def, Complex.conj_im] at this
      linarith
    rw [Complex.lt_def]
    exact ⟨by simpa using hre_pos, by simpa using him_zero.symm⟩

omit [DecidableEq ι] in
/-- In the subspace `{M : Matrix ι ι ℂ // M.IsHermitian}`, the positive definite matrices form an
open set. -/
theorem isOpen_posDef_hermitianSubtype :
    IsOpen {P : {M : Matrix ι ι ℂ // M.IsHermitian} | P.1.PosDef} := by
  obtain ⟨U, hU_open, hU_iff⟩ := exists_isOpen_posDef_iff (ι := ι)
  have h_eq : {P : {M : Matrix ι ι ℂ // M.IsHermitian} | P.1.PosDef} = Subtype.val ⁻¹' U := by
    ext P
    exact hU_iff P.1 P.2
  rw [h_eq]
  exact hU_open.preimage continuous_subtype_val

omit [DecidableEq ι] in
/-- In `selfAdjoint (Matrix ι ι ℂ)`, the positive definite matrices form an open set. -/
theorem isOpen_posDef_selfAdjoint :
    IsOpen {P : selfAdjoint (Matrix ι ι ℂ) | (P : Matrix ι ι ℂ).PosDef} := by
  obtain ⟨U, hU_open, hU_iff⟩ := exists_isOpen_posDef_iff (ι := ι)
  have h_eq : {P : selfAdjoint (Matrix ι ι ℂ) | (P : Matrix ι ι ℂ).PosDef} = Subtype.val ⁻¹' U := by
    ext P
    exact hU_iff P.1 P.2
  rw [h_eq]
  exact hU_open.preimage continuous_subtype_val

omit [DecidableEq ι] in
/-- If `M : X → Matrix ι ι ℂ` is continuous and Hermitian on an open set `V`, then
`{x ∈ V | (M x).PosDef}` is open. -/
theorem isOpen_posDef_of_continuousOn_isHermitian {X : Type*} [TopologicalSpace X]
    {V : Set X} (hV : IsOpen V) {M : X → Matrix ι ι ℂ}
    (hM_cont : ContinuousOn M V) (hM_herm : ∀ x ∈ V, (M x).IsHermitian) :
    IsOpen {x ∈ V | (M x).PosDef} := by
  obtain ⟨U, hU_open, hU_iff⟩ := exists_isOpen_posDef_iff (ι := ι)
  have h_eq : {x ∈ V | (M x).PosDef} = V ∩ M ⁻¹' U := by
    ext x
    change (x ∈ V ∧ (M x).PosDef) ↔ (x ∈ V ∧ M x ∈ U)
    exact and_congr_right fun hx => hU_iff (M x) (hM_herm x hx)
  rw [h_eq]
  exact hM_cont.isOpen_inter_preimage hV hU_open

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- `matrixPosSqrt` is continuous on the closed cone `{P : Matrix ι ι ℂ | P.PosSemidef}`. -/
theorem continuousOn_matrixPosSqrt_posSemidef :
    ContinuousOn (matrixPosSqrt (ι := ι)) {P : Matrix ι ι ℂ | P.PosSemidef} := by
  have h_eq : {P : Matrix ι ι ℂ | P.PosSemidef} = {P : Matrix ι ι ℂ | 0 ≤ P} := by
    ext P
    exact Matrix.nonneg_iff_posSemidef.symm
  rw [h_eq]
  exact CFC.continuousOn_sqrt

/-- `matrixPosSqrt` is continuous on `{P : Matrix ι ι ℂ | P.PosDef}`. -/
theorem continuousOn_matrixPosSqrt_posDef :
    ContinuousOn (matrixPosSqrt (ι := ι)) {P : Matrix ι ι ℂ | P.PosDef} :=
  continuousOn_matrixPosSqrt_posSemidef.mono fun _ hP => hP.posSemidef

/-- Entrywise continuity of `x ↦ matrixPosSqrt (M x)` on any set `s` where `M x` is positive
semidefinite and entrywise continuous. -/
theorem continuousOn_matrixPosSqrt_entry {X : Type*} [TopologicalSpace X] {s : Set X}
    {M : X → Matrix ι ι ℂ} (hM_psd : ∀ x ∈ s, (M x).PosSemidef)
    (hM_cont : ∀ i j : ι, ContinuousOn (fun x => M x i j) s) (i j : ι) :
    ContinuousOn (fun x => matrixPosSqrt (M x) i j) s := by
  have hM : ContinuousOn M s := continuousOn_matrix_iff.mpr hM_cont
  have hcomp : ContinuousOn (fun x => matrixPosSqrt (M x)) s :=
    continuousOn_matrixPosSqrt_posSemidef.comp hM hM_psd
  exact (continuousOn_matrix_iff.mp hcomp) i j

end TopologyAndOpenness

/-! ### 3. Real-analyticity (`AnalyticOnNhd ℝ`) and smoothness (`ContDiffOn ℝ`) -/

section RealAnalytic

open scoped Matrix.Norms.L2Operator

/-- The real Banach subspace `↥(selfAdjoint.submodule ℝ (Matrix ι ι ℂ))` of Hermitian `ι × ι`
complex matrices (equipped with the `L2Operator` norm, whose underlying topology agrees
definitionally with the standard product topology on `Matrix ι ι ℂ`). -/
noncomputable abbrev HermitianMatSub (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Submodule ℝ (Matrix ι ι ℂ) :=
  selfAdjoint.submodule ℝ (Matrix ι ι ℂ)

/-- The real Banach space of `d × d` Hermitian complex matrices. -/
noncomputable abbrev HermitianMat (d : ℕ) : Type := ↥(HermitianMatSub (Fin d))

/-- The positive square root viewed as a map `↥(HermitianMatSub ι) → ↥(HermitianMatSub ι)`. -/
noncomputable def matrixPosSqrtHerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ↥(HermitianMatSub ι)) : ↥(HermitianMatSub ι) :=
  ⟨matrixPosSqrt P.1, (matrixPosSqrt_isHermitian P.1).isSelfAdjoint⟩

@[simp]
theorem matrixPosSqrtHerm_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ↥(HermitianMatSub ι)) :
    (matrixPosSqrtHerm P : Matrix ι ι ℂ) = matrixPosSqrt P.1 := rfl

/-- In `↥(HermitianMatSub ι)`, the positive definite matrices form an open cone. -/
theorem isOpen_posDef_hermitianMatSub {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsOpen {P : ↥(HermitianMatSub ι) | (P : Matrix ι ι ℂ).PosDef} := by
  obtain ⟨U, hU_open, hU_iff⟩ := exists_isOpen_posDef_iff (ι := ι)
  have h_eq : {P : ↥(HermitianMatSub ι) | (P : Matrix ι ι ℂ).PosDef} = Subtype.val ⁻¹' U := by
    ext P
    exact hU_iff P.1 P.2
  rw [h_eq]
  exact hU_open.preimage continuous_subtype_val

/-- In `HermitianMat d`, the positive definite matrices form an open cone. -/
theorem isOpen_posDef_hermitianMat (d : ℕ) :
    IsOpen {P : HermitianMat d | (P : Matrix (Fin d) (Fin d) ℂ).PosDef} :=
  isOpen_posDef_hermitianMatSub (ι := Fin d)

private lemma isSelfAdjoint_symmMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : ↥(HermitianMatSub ι)) :
    IsSelfAdjoint ((X : Matrix ι ι ℂ) * Y.1 + Y.1 * X.1) := by
  have hX : IsSelfAdjoint X.1 := X.2
  have hY : IsSelfAdjoint Y.1 := Y.2
  rw [isSelfAdjoint_iff, star_add, star_mul, star_mul, hX.star_eq, hY.star_eq, add_comm]

private noncomputable def symmMulLin (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ↥(HermitianMatSub ι) →ₗ[ℝ] ↥(HermitianMatSub ι) →ₗ[ℝ] ↥(HermitianMatSub ι) where
  toFun X :=
    { toFun := fun Y => ⟨X.1 * Y.1 + Y.1 * X.1, isSelfAdjoint_symmMul X Y⟩
      map_add' := fun Y₁ Y₂ => Subtype.ext <| by
        simp only [Submodule.coe_add, mul_add, add_mul]
        abel
      map_smul' := fun r Y => Subtype.ext <| by
        change X.1 * (r • Y.1) + (r • Y.1) * X.1 = r • (X.1 * Y.1 + Y.1 * X.1)
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add] }
  map_add' X₁ X₂ := LinearMap.ext fun Y => Subtype.ext <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
      mul_add, add_mul]
    abel
  map_smul' r X := LinearMap.ext fun Y => Subtype.ext <| by
    change (r • X.1) * Y.1 + Y.1 * (r • X.1) = r • (X.1 * Y.1 + Y.1 * X.1)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]

private noncomputable def symmMulCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ↥(HermitianMatSub ι) →L[ℝ] ↥(HermitianMatSub ι) →L[ℝ] ↥(HermitianMatSub ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (symmMulLin ι X).toContinuousLinearMap
      map_add' := fun X₁ X₂ => ContinuousLinearMap.ext fun Y => by
        simp [LinearMap.toContinuousLinearMap]
      map_smul' := fun r X => ContinuousLinearMap.ext fun Y => by
        simp [LinearMap.toContinuousLinearMap] }

private noncomputable def sqHerm (ι : Type*) [Fintype ι] [DecidableEq ι]
    (X : ↥(HermitianMatSub ι)) : ↥(HermitianMatSub ι) :=
  (2⁻¹ : ℝ) • symmMulCLM ι X X

private lemma sqHerm_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ↥(HermitianMatSub ι)) :
    (sqHerm ι X : Matrix ι ι ℂ) = X.1 * X.1 := by
  change (2⁻¹ : ℝ) • (X.1 * X.1 + X.1 * X.1) = X.1 * X.1
  rw [← two_smul ℝ (X.1 * X.1), smul_smul]
  norm_num

private lemma sylvester_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₀ : ↥(HermitianMatSub ι)} (hX₀ : X₀.1.PosDef) :
    Function.Injective (symmMulCLM ι X₀) := by
  intro Y₁ Y₂ h12
  have hdiff : symmMulCLM ι X₀ (Y₁ - Y₂) = 0 := by rw [map_sub, h12, sub_self]
  set Y : ↥(HermitianMatSub ι) := Y₁ - Y₂
  suffices hY0 : Y = 0 by exact sub_eq_zero.mp hY0
  have hsum : X₀.1 * Y.1 + Y.1 * X₀.1 = 0 := congrArg Subtype.val hdiff
  have hmul : (X₀.1 * Y.1) * Y.1 + (Y.1 * X₀.1) * Y.1 = 0 := by
    rw [← add_mul, hsum, zero_mul]
  have htr : ((X₀.1 * Y.1) * Y.1).trace + ((Y.1 * X₀.1) * Y.1).trace = 0 := by
    rw [← Matrix.trace_add, hmul, Matrix.trace_zero]
  have htr_eq : ((X₀.1 * Y.1) * Y.1).trace = ((Y.1 * X₀.1) * Y.1).trace := by
    rw [Matrix.trace_mul_comm (X₀.1 * Y.1) Y.1, mul_assoc]
  rw [htr_eq] at htr
  have htr_zero : ((Y.1 * X₀.1) * Y.1).trace = 0 := by
    have h2 : (2 : ℂ) * ((Y.1 * X₀.1) * Y.1).trace = 0 := by
      rwa [two_mul]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hY_herm : Y.1ᴴ = Y.1 := Y.2
  have hre_sum : ∑ i : ι,
      (star (fun j => conj (Y.1 i j)) ⬝ᵥ (X₀.1 *ᵥ (fun j => conj (Y.1 i j)))).re = 0 := by
    have hdiag : ∀ i : ι,
        ((Y.1 * X₀.1) * Y.1) i i =
          star (fun j => conj (Y.1 i j)) ⬝ᵥ (X₀.1 *ᵥ (fun j => conj (Y.1 i j))) := by
      intro i
      simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hYik : Y.1 k i = conj (Y.1 i k) := by
        have := congrFun (congrFun hY_herm k) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hYik]
      ring
    have htr_re : (((Y.1 * X₀.1) * Y.1).trace).re = 0 := by simp [htr_zero]
    have htr_sum : ((Y.1 * X₀.1) * Y.1).trace = ∑ i : ι, ((Y.1 * X₀.1) * Y.1) i i := rfl
    rw [htr_sum] at htr_re
    simp_rw [hdiag] at htr_re
    simpa [Complex.re_sum] using htr_re
  have hrow_zero : ∀ i : ι, (fun j => conj (Y.1 i j)) = 0 := by
    intro i
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      hX₀.posSemidef.re_dotProduct_nonneg (fun j => conj (Y.1 k j))).mp hre_sum i (Finset.mem_univ i)
    by_contra hne
    exact (hX₀.re_dotProduct_pos hne).ne' hall
  apply Subtype.ext
  ext i j
  have hij := congrFun (hrow_zero i) j
  simpa using congrArg conj hij

private lemma analyticAt_sqHerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X₀ : ↥(HermitianMatSub ι)) :
    AnalyticAt ℝ (sqHerm ι) X₀ := by
  let diagCLM : ↥(HermitianMatSub ι) →L[ℝ] ↥(HermitianMatSub ι) × ↥(HermitianMatSub ι) :=
    (ContinuousLinearMap.id ℝ ↥(HermitianMatSub ι)).prod
      (ContinuousLinearMap.id ℝ ↥(HermitianMatSub ι))
  have hbil : AnalyticAt ℝ (fun p : ↥(HermitianMatSub ι) × ↥(HermitianMatSub ι) =>
      symmMulCLM ι p.1 p.2) (diagCLM X₀) :=
    (symmMulCLM ι).analyticAt_bilinear (diagCLM X₀)
  exact (hbil.comp (diagCLM.analyticAt X₀)).const_smul (c := (2⁻¹ : ℝ))

private lemma hasStrictFDerivAt_sqHerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X₀ : ↥(HermitianMatSub ι)) :
    HasStrictFDerivAt (sqHerm ι) (symmMulCLM ι X₀) X₀ := by
  let diagCLM : ↥(HermitianMatSub ι) →L[ℝ] ↥(HermitianMatSub ι) × ↥(HermitianMatSub ι) :=
    (ContinuousLinearMap.id ℝ ↥(HermitianMatSub ι)).prod
      (ContinuousLinearMap.id ℝ ↥(HermitianMatSub ι))
  have hbil := (symmMulCLM ι).isBoundedBilinearMap.hasStrictFDerivAt (diagCLM X₀)
  have hcomp := (hbil.comp X₀ diagCLM.hasStrictFDerivAt).const_smul (2⁻¹ : ℝ)
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun Y => Subtype.ext ?_
  change (2⁻¹ : ℝ) • ((symmMulCLM ι X₀ Y).1 + (symmMulCLM ι Y X₀).1) = (symmMulCLM ι X₀ Y).1
  have hsymm : (symmMulCLM ι Y X₀).1 = (symmMulCLM ι X₀ Y).1 := by
    change Y.1 * X₀.1 + X₀.1 * Y.1 = X₀.1 * Y.1 + Y.1 * X₀.1
    exact add_comm _ _
  rw [hsymm, ← two_smul ℝ (symmMulCLM ι X₀ Y).1, smul_smul]
  norm_num

/-- On the open cone `{P : ↥(HermitianMatSub ι) | P.1.PosDef}`, the positive square root
`matrixPosSqrtHerm` is real-analytic (`AnalyticOnNhd ℝ`). -/
theorem analyticOnNhd_matrixPosSqrt_hermitianMatSub {ι : Type*} [Fintype ι] [DecidableEq ι] :
    AnalyticOnNhd ℝ (matrixPosSqrtHerm (ι := ι))
      {P : ↥(HermitianMatSub ι) | (P : Matrix ι ι ℂ).PosDef} := by
  intro P₀ hP₀
  let X₀ : ↥(HermitianMatSub ι) := matrixPosSqrtHerm P₀
  have hX₀_sq : X₀.1 * X₀.1 = P₀.1 := matrixPosSqrt_mul_self hP₀.posSemidef
  have hX₀_pos : X₀.1.PosDef := matrixPosSqrt_posDef hP₀
  have hinj : Function.Injective (symmMulCLM ι X₀) := sylvester_injective hX₀_pos
  have hbij : Function.Bijective (symmMulCLM ι X₀) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : ↥(HermitianMatSub ι) ≃L[ℝ] ↥(HermitianMatSub ι) :=
    (LinearEquiv.ofBijective (symmMulCLM ι X₀).toLinearMap hbij).toContinuousLinearEquiv
  have he_coe : (e : ↥(HermitianMatSub ι) →L[ℝ] ↥(HermitianMatSub ι)) = symmMulCLM ι X₀ := by
    ext Y
    rfl
  have hstrict : HasStrictFDerivAt (sqHerm ι)
      (e : ↥(HermitianMatSub ι) →L[ℝ] ↥(HermitianMatSub ι)) X₀ := by
    rw [he_coe]
    exact hasStrictFDerivAt_sqHerm X₀
  let R : OpenPartialHomeomorph ↥(HermitianMatSub ι) ↥(HermitianMatSub ι) :=
    hstrict.toOpenPartialHomeomorph (sqHerm ι)
  have hX₀_mem : X₀ ∈ R.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hRX₀ : R X₀ = P₀ := by
    change sqHerm ι X₀ = P₀
    exact Subtype.ext ((sqHerm_coe X₀).trans hX₀_sq)
  have hsymm_ana : AnalyticAt ℝ R.symm P₀ := by
    rw [← hRX₀]
    exact R.analyticAt_symm' hX₀_mem (analyticAt_sqHerm X₀) hstrict.hasFDerivAt.fderiv
  have hPosOpen : IsOpen {P : ↥(HermitianMatSub ι) | (P : Matrix ι ι ℂ).PosDef} :=
    isOpen_posDef_hermitianMatSub
  have hcont_sqrt : ContinuousAt (matrixPosSqrtHerm (ι := ι)) P₀ := by
    have hcontOn_val : ContinuousOn (fun P : ↥(HermitianMatSub ι) => matrixPosSqrt P.1)
        {P : ↥(HermitianMatSub ι) | (P : Matrix ι ι ℂ).PosDef} :=
      continuousOn_matrixPosSqrt_posDef.comp continuous_subtype_val.continuousOn fun _ hP => hP
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (hcontOn_val.continuousAt (hPosOpen.mem_nhds hP₀))
  have hP₀_target : P₀ ∈ R.target := hRX₀ ▸ R.map_source hX₀_mem
  have hev_source : ∀ᶠ P in 𝓝 P₀, matrixPosSqrtHerm P ∈ R.source :=
    hcont_sqrt.preimage_mem_nhds (R.open_source.mem_nhds hX₀_mem)
  refine hsymm_ana.congr ?_
  filter_upwards [hPosOpen.mem_nhds hP₀, R.open_target.mem_nhds hP₀_target, hev_source]
    with P hP _ hPs
  have hRP : R (matrixPosSqrtHerm P) = P := by
    change sqHerm ι (matrixPosSqrtHerm P) = P
    exact Subtype.ext ((sqHerm_coe (matrixPosSqrtHerm P)).trans
      (matrixPosSqrt_mul_self hP.posSemidef))
  calc R.symm P = R.symm (R (matrixPosSqrtHerm P)) := by rw [hRP]
    _ = matrixPosSqrtHerm P := R.left_inv hPs

/-- Real-analyticity (`AnalyticOnNhd ℝ`) of `matrixPosSqrtHerm` on the open cone of positive
definite Hermitian `d × d` matrices. -/
theorem analyticOnNhd_matrixPosSqrt_hermitianMat (d : ℕ) :
    AnalyticOnNhd ℝ (matrixPosSqrtHerm (ι := Fin d))
      {P : HermitianMat d | (P : Matrix (Fin d) (Fin d) ℂ).PosDef} :=
  analyticOnNhd_matrixPosSqrt_hermitianMatSub (ι := Fin d)

private noncomputable def hermSingleCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ℂ →L[ℝ] ↥(HermitianMatSub ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c =>
        ⟨(2⁻¹ : ℝ) • (Matrix.single i j c + (Matrix.single i j c)ᴴ), by
          show IsSelfAdjoint ((2⁻¹ : ℝ) • (Matrix.single i j c + (Matrix.single i j c)ᴴ))
          rw [isSelfAdjoint_iff, star_smul, star_trivial,
            Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
            Matrix.conjTranspose_conjTranspose, add_comm]⟩
      map_add' := fun c₁ c₂ => Subtype.ext <| by
        simp only [Submodule.coe_add, Matrix.single_add, Matrix.conjTranspose_add]
        rw [← smul_add]
        congr 1
        abel
      map_smul' := fun r c => Subtype.ext <| by
        change (2⁻¹ : ℝ) • (Matrix.single i j ((r : ℂ) * c) + (Matrix.single i j ((r : ℂ) * c))ᴴ) =
          r • ((2⁻¹ : ℝ) • (Matrix.single i j c + (Matrix.single i j c)ᴴ))
        have hsingle : Matrix.single i j ((r : ℂ) * c) = r • Matrix.single i j c := by
          ext a b
          by_cases h : i = a ∧ j = b
          · simp [Matrix.single, h, Algebra.smul_def]
          · simp [Matrix.single, h]
        rw [hsingle, Matrix.conjTranspose_smul, TrivialStar.star_trivial, ← smul_add, smul_comm] }

private noncomputable def hermEntryCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ↥(HermitianMatSub ι) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => H.1 i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma hermSingleCLM_coe {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (c : ℂ) :
    (hermSingleCLM i j c : Matrix ι ι ℂ) =
      (2⁻¹ : ℝ) • (Matrix.single i j c + (Matrix.single i j c)ᴴ) := rfl

private lemma sum_hermSingleCLM_eq_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ((∑ i : ι, ∑ j : ι, hermSingleCLM i j (M i j) : ↥(HermitianMatSub ι)) : Matrix ι ι ℂ) = M := by
  simp only [AddSubmonoidClass.coe_finsetSum, hermSingleCLM_coe]
  simp_rw [← Finset.smul_sum, Finset.sum_add_distrib]
  have hsum1 : (∑ i : ι, ∑ j : ι, Matrix.single i j (M i j)) = M :=
    (Matrix.matrix_eq_sum_single M).symm
  have hsum2 : (∑ i : ι, ∑ j : ι, (Matrix.single i j (M i j))ᴴ) = M := by
    have hct : (∑ i : ι, ∑ j : ι, (Matrix.single i j (M i j))ᴴ) =
        (∑ i : ι, ∑ j : ι, Matrix.single i j (M i j))ᴴ := by
      simp only [Matrix.conjTranspose_sum]
    rw [hct, hsum1, hM.eq]
  rw [hsum1, hsum2, ← two_smul ℝ M, smul_smul]
  norm_num

end RealAnalytic

/-! ### 4. Norm-free composition real-analyticity and `C^k` smoothness -/

section CompositionRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma analyticAt_finset_sum {α : Type*} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (s : Finset α) {f : α → E → F} {x : E}
    (hf : ∀ a ∈ s, AnalyticAt ℝ (f a) x) :
    AnalyticAt ℝ (fun y => ∑ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using analyticAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

open scoped Matrix.Norms.L2Operator in
/-- If `P : E → Matrix ι ι ℂ` is positive definite and entrywise real-analytic (`AnalyticOnNhd ℝ`)
on an open set `U ⊆ E`, then every entry `x ↦ matrixPosSqrt (P x) i j` is real-analytic on `U`. -/
theorem analyticOnNhd_matrixPosSqrt_entry {U : Set E} (hU : IsOpen U)
    {P : E → Matrix ι ι ℂ} (hP_pos : ∀ x ∈ U, (P x).PosDef)
    (hP_ana : ∀ i j : ι, AnalyticOnNhd ℝ (fun x => P x i j) U) (i j : ι) :
    AnalyticOnNhd ℝ (fun x => matrixPosSqrt (P x) i j) U := by
  let liftP : E → ↥(HermitianMatSub ι) :=
    fun x => ∑ a : ι, ∑ b : ι, hermSingleCLM a b (P x a b)
  have hlift_ana : AnalyticOnNhd ℝ liftP U := by
    intro x hx
    refine analyticAt_finset_sum Finset.univ fun a _ =>
      analyticAt_finset_sum Finset.univ fun b _ => ?_
    exact AnalyticAt.comp (g := hermSingleCLM a b) (f := fun y => P y a b)
      ((hermSingleCLM a b).analyticAt (P x a b)) (hP_ana a b x hx)
  intro x₀ hx₀
  have hlift_eq : ∀ x ∈ U, (liftP x : Matrix ι ι ℂ) = P x := fun x hx =>
    sum_hermSingleCLM_eq_of_isHermitian (hP_pos x hx).isHermitian
  have hlift_pos : (liftP x₀ : Matrix ι ι ℂ).PosDef := by
    rw [hlift_eq x₀ hx₀]
    exact hP_pos x₀ hx₀
  have hsqrt_ana : AnalyticAt ℝ (matrixPosSqrtHerm (ι := ι)) (liftP x₀) :=
    analyticOnNhd_matrixPosSqrt_hermitianMatSub (liftP x₀) hlift_pos
  have hcomp_ana : AnalyticAt ℝ (fun x => hermEntryCLM i j (matrixPosSqrtHerm (liftP x))) x₀ :=
    ((hermEntryCLM i j).analyticAt _).comp (hsqrt_ana.comp (hlift_ana x₀ hx₀))
  refine hcomp_ana.congr ?_
  filter_upwards [hU.mem_nhds hx₀] with x hx
  change matrixPosSqrt (liftP x).1 i j = matrixPosSqrt (P x) i j
  rw [hlift_eq x hx]

open scoped Matrix.Norms.L2Operator in
/-- If `P : E → Matrix ι ι ℂ` is positive definite and entrywise `C^k` (`ContDiffOn ℝ k`) on a set
`U ⊆ E`, then every entry `x ↦ matrixPosSqrt (P x) i j` is `C^k` on `U` (for any `k : WithTop ℕ∞`,
including `∞` and `ω`). -/
theorem contDiffOn_matrixPosSqrt_entry {k : WithTop ℕ∞} {U : Set E}
    {P : E → Matrix ι ι ℂ} (hP_pos : ∀ x ∈ U, (P x).PosDef)
    (hP_smooth : ∀ i j : ι, ContDiffOn ℝ k (fun x => P x i j) U) (i j : ι) :
    ContDiffOn ℝ k (fun x => matrixPosSqrt (P x) i j) U := by
  let liftP : E → ↥(HermitianMatSub ι) :=
    fun x => ∑ a : ι, ∑ b : ι, hermSingleCLM a b (P x a b)
  have hlift_smooth : ContDiffOn ℝ k liftP U :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (hermSingleCLM a b).contDiff.comp_contDiffOn (hP_smooth a b)
  have hlift_eq : ∀ x ∈ U, (liftP x : Matrix ι ι ℂ) = P x := fun x hx =>
    sum_hermSingleCLM_eq_of_isHermitian (hP_pos x hx).isHermitian
  have hmaps : Set.MapsTo liftP U {H : ↥(HermitianMatSub ι) | (H : Matrix ι ι ℂ).PosDef} := by
    intro x hx
    change (liftP x : Matrix ι ι ℂ).PosDef
    rw [hlift_eq x hx]
    exact hP_pos x hx
  have hsqrt_smooth : ContDiffOn ℝ k (matrixPosSqrtHerm (ι := ι))
      {H : ↥(HermitianMatSub ι) | (H : Matrix ι ι ℂ).PosDef} :=
    (analyticOnNhd_matrixPosSqrt_hermitianMatSub (ι := ι)).contDiffOn
      isOpen_posDef_hermitianMatSub.uniqueDiffOn
  have hcomp : ContDiffOn ℝ k (fun x => hermEntryCLM i j (matrixPosSqrtHerm (liftP x))) U :=
    (hermEntryCLM i j).contDiff.comp_contDiffOn (hsqrt_smooth.comp hlift_smooth hmaps)
  refine hcomp.congr fun x hx => ?_
  change matrixPosSqrt (P x) i j = matrixPosSqrt (liftP x).1 i j
  rw [hlift_eq x hx]

end CompositionRegularity

/-! ### 5. Sesquilinear, `Cn` norm-squared, and compact positive-shift helpers -/

section SesquilinearAndShift

/-- Polarization / Hermitian inner-product identity for `matrixPosSqrt`:
if `P` is positive semidefinite, then
`∑ j, (P^{1/2} u)_j * conj((P^{1/2} v)_j) = ∑ j, ∑ k, P_{jk} u_k conj(v_j)`. -/
theorem matrixPosSqrt_hermInner_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (u v : ι → ℂ) :
    (∑ j : ι, (matrixPosSqrt P *ᵥ u) j * conj ((matrixPosSqrt P *ᵥ v) j)) =
      ∑ j : ι, ∑ k : ι, P j k * u k * conj (v j) := by
  set Q := matrixPosSqrt P
  have hQ_sq : Qᴴ * Q = P := conjTranspose_matrixPosSqrt_mul_self hP
  calc
    (∑ j : ι, (Q *ᵥ u) j * conj ((Q *ᵥ v) j))
        = star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ u) := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = star v ⬝ᵥ ((Qᴴ * Q) *ᵥ u) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec]
    _ = star v ⬝ᵥ (P *ᵥ u) := by rw [hQ_sq]
    _ = ∑ j : ι, ∑ k : ι, P j k * u k * conj (v j) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- `Cn d` norm-squared identity for `matrixPosSqrt`:
if `P : Matrix (Fin d) (Fin d) ℂ` is positive semidefinite, then
`((‖Cn.mk (matrixPosSqrt P *ᵥ v)‖ ^ 2 : ℝ) : ℂ) = ∑ j, ∑ k, P_{jk} v_k conj(v_j)`. -/
theorem matrixPosSqrt_cn_norm_sq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosSemidef) (v : Fin d → ℂ) :
    ((‖Cn.mk (matrixPosSqrt P *ᵥ v)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin d, ∑ k : Fin d, P j k * v k * conj (v j) := by
  have hnorm : ‖Cn.mk (matrixPosSqrt P *ᵥ v)‖ ^ 2 =
      ∑ j : Fin d, ‖(matrixPosSqrt P *ᵥ v) j‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (Cn.mk (matrixPosSqrt P *ᵥ v))
  have hsum : ((‖Cn.mk (matrixPosSqrt P *ᵥ v)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin d, (matrixPosSqrt P *ᵥ v) j * conj ((matrixPosSqrt P *ᵥ v) j) := by
    rw [hnorm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [hsum]
  exact matrixPosSqrt_hermInner_mulVec hP v v

/-- On any compact set `K`, a continuous Hermitian matrix family `M : α → Matrix ι ι ℂ` admits a
positive scalar shift `L > 0` such that `M w + (L : ℂ) • 1` is positive definite for all `w ∈ K`. -/
theorem exists_pos_shift_posDef_of_isCompact {α ι : Type*} [TopologicalSpace α]
    [Fintype ι] [DecidableEq ι] {K : Set α} (hK : IsCompact K)
    {M : α → Matrix ι ι ℂ} (hM_herm : ∀ w ∈ K, (M w).IsHermitian)
    (hM_cont : ∀ i j : ι, ContinuousOn (fun w => M w i j) K) :
    ∃ L : ℝ, 0 < L ∧ ∀ w ∈ K, (M w + (L : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  let S : Set (EuclideanSpace ℂ ι) := Metric.sphere 0 1
  have hKS : IsCompact (K ×ˢ S) := hK.prod (isCompact_sphere 0 1)
  let q : α × EuclideanSpace ℂ ι → ℝ :=
    fun p => (star p.2.ofLp ⬝ᵥ (M p.1 *ᵥ p.2.ofLp)).re
  have hq_cont : ContinuousOn q (K ×ˢ S) := by
    change ContinuousOn (fun p : α × EuclideanSpace ℂ ι =>
      (∑ i : ι, conj (p.2.ofLp i) * ∑ j : ι, M p.1 i j * p.2.ofLp j).re) (K ×ˢ S)
    have hofLp : ContinuousOn (fun p : α × EuclideanSpace ℂ ι => p.2.ofLp) (K ×ˢ S) :=
      ((PiLp.continuous_ofLp 2 (fun _ : ι => ℂ)).comp continuous_snd).continuousOn
    refine Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun i _ => ?_)
    refine ContinuousOn.mul (Complex.continuous_conj.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hofLp)) ?_
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hMij : ContinuousOn (fun p : α × EuclideanSpace ℂ ι => M p.1 i j) (K ×ˢ S) :=
      (hM_cont i j).comp continuous_fst.continuousOn fun p hp => hp.1
    exact hMij.mul ((continuous_apply j).comp_continuousOn hofLp)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ p ∈ K ×ˢ S, B ≤ q p := by
    by_cases hne : (K ×ˢ S).Nonempty
    · obtain ⟨p₀, _, hp_min⟩ := hKS.exists_isMinOn hne hq_cont
      exact ⟨q p₀, fun p hp => hp_min hp⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun p hp => by rw [hne] at hp; exact False.elim hp⟩
  let L : ℝ := max 1 (1 - B)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 - B))
  refine ⟨L, hL_pos, fun w hw => ?_⟩
  have hshift_herm : (M w + (L : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    refine (hM_herm w hw).add ?_
    change ((L : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = (L : ℂ) • (1 : Matrix ι ι ℂ)
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hshift_herm fun x hx => ?_
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have hu_ne : u ≠ 0 := fun h0 => hx (congrArg WithLp.ofLp h0)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let c : ℝ := ‖u‖⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hu_pos
  let v : EuclideanSpace ℂ ι := c • u
  have hvS : v ∈ S := by
    simp [S, v, c, norm_smul, Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ hu_pos.ne']
  have hqv_ge : B ≤ q (w, v) := hB (w, v) ⟨hw, hvS⟩
  have hv_sq : (star v.ofLp ⬝ᵥ v.ofLp).re = 1 := by
    have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
      have hv1 : ‖v‖ = 1 := by simpa [S] using hvS
      rw [hv1, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hv_norm_sq
    have hdot_v : (star v.ofLp ⬝ᵥ v.ofLp).re = ∑ i : ι, ‖v.ofLp i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact hdot_v.trans hv_norm_sq
  have hshift_v : 0 < (star v.ofLp ⬝ᵥ ((M w + (L : ℂ) • 1) *ᵥ v.ofLp)).re := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hv_sq, mul_one]
    have hL_ge : 1 - B ≤ L := le_max_right 1 (1 - B)
    change 0 < q (w, v) + L
    linarith
  have hscale : (star v.ofLp ⬝ᵥ ((M w + (L : ℂ) • 1) *ᵥ v.ofLp)).re =
      c ^ 2 * (star x ⬝ᵥ ((M w + (L : ℂ) • 1) *ᵥ x)).re := by
    have hv_eq : v.ofLp = (c : ℂ) • x := by
      ext i
      simp [v, u, Algebra.smul_def]
    have hdot : star v.ofLp ⬝ᵥ ((M w + (L : ℂ) • 1) *ᵥ v.ofLp) =
        ((c ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ ((M w + (L : ℂ) • 1) *ᵥ x)) := by
      rw [hv_eq, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    rw [hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hscale] at hshift_v
  have hre_pos : 0 < (star x ⬝ᵥ ((M w + (L : ℂ) • 1) *ᵥ x)).re :=
    pos_of_mul_pos_right hshift_v (sq_nonneg c)
  have him_zero : (star x ⬝ᵥ ((M w + (L : ℂ) • 1) *ᵥ x)).im = 0 := by
    have hconj := hshift_herm.star_dotProduct_mulVec_comm x x
    have := congrArg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at this
    linarith
  rw [Complex.lt_def]
  exact ⟨by simpa using hre_pos, by simpa using him_zero.symm⟩

/-- Difference-of-squares decomposition of a continuous Hermitian matrix family `M` on a compact
set `K` via `S w := matrixPosSqrt (M w + (L : ℂ) • 1)` and scalar `√L`, directly serving Steps 3,
4, and 7 of `Catlin.C87.W6.decomp` (`c87:aux:W6-decomp`). -/
theorem exists_pos_shift_matrixPosSqrt_decomp {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {d : ℕ}
    {M : α → Matrix (Fin d) (Fin d) ℂ}
    (hM_herm : ∀ w ∈ K, (M w).IsHermitian)
    (hM_cont : ∀ i j : Fin d, ContinuousOn (fun w => M w i j) K) :
    ∃ L : ℝ, 0 < L ∧
      let S : α → Matrix (Fin d) (Fin d) ℂ :=
        fun w => matrixPosSqrt (M w + (L : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
      (∀ w ∈ K, (M w + (L : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef ∧
        (S w).PosDef ∧ (S w)ᴴ * S w = M w + (L : ℂ) • 1) ∧
      (∀ i j : Fin d, ContinuousOn (fun w => S w i j) K) ∧
      (∀ w ∈ K, ∀ u v : Fin d → ℂ,
        (∑ j : Fin d, (S w *ᵥ u) j * conj ((S w *ᵥ v) j)) -
          (∑ j : Fin d, ((Real.sqrt L : ℂ) * u j) * conj ((Real.sqrt L : ℂ) * v j)) =
            ∑ j : Fin d, ∑ k : Fin d, M w j k * u k * conj (v j)) ∧
      (∀ w ∈ K, ∀ v : Fin d → ℂ,
        ((‖Cn.mk (S w *ᵥ v)‖ ^ 2 -
          ‖Cn.mk (fun j => (Real.sqrt L : ℂ) * v j)‖ ^ 2 : ℝ) : ℂ) =
            ∑ j : Fin d, ∑ k : Fin d, M w j k * v k * conj (v j)) := by
  obtain ⟨L, hL_pos, hP_pos⟩ := exists_pos_shift_posDef_of_isCompact hK hM_herm hM_cont
  refine ⟨L, hL_pos, ?_⟩
  intro S
  have hP_cont : ∀ i j : Fin d,
      ContinuousOn (fun w => (M w + (L : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j) K := by
    intro i j
    exact (hM_cont i j).add continuousOn_const
  have hsesq : ∀ w ∈ K, ∀ u v : Fin d → ℂ,
      (∑ j : Fin d, (S w *ᵥ u) j * conj ((S w *ᵥ v) j)) -
        (∑ j : Fin d, ((Real.sqrt L : ℂ) * u j) * conj ((Real.sqrt L : ℂ) * v j)) =
          ∑ j : Fin d, ∑ k : Fin d, M w j k * u k * conj (v j) := by
    intro w hw u v
    have h1 := matrixPosSqrt_hermInner_mulVec (hP_pos w hw).posSemidef u v
    change (∑ j : Fin d, (S w *ᵥ u) j * conj ((S w *ᵥ v) j)) = _ at h1
    rw [h1]
    have hsqrt_sq : (Real.sqrt L : ℂ) * conj (Real.sqrt L : ℂ) = (L : ℂ) := by
      rw [Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt hL_pos.le
    have hdiag : (∑ j : Fin d, ∑ k : Fin d,
        ((M w + (L : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) j k * u k * conj (v j))) =
        (∑ j : Fin d, ∑ k : Fin d, M w j k * u k * conj (v j)) +
          ∑ j : Fin d, (L : ℂ) * u j * conj (v j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h_one : (∑ k : Fin d, ((L : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) j k * u k * conj (v j)) =
          (L : ℂ) * u j * conj (v j) := by
        simp [Matrix.one_apply]
      rw [← h_one, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.add_apply]
      ring
    have hG : (∑ j : Fin d, ((Real.sqrt L : ℂ) * u j) * conj ((Real.sqrt L : ℂ) * v j)) =
        ∑ j : Fin d, (L : ℂ) * u j * conj (v j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      calc ((Real.sqrt L : ℂ) * u j) * (conj (Real.sqrt L : ℂ) * conj (v j))
          = ((Real.sqrt L : ℂ) * conj (Real.sqrt L : ℂ)) * u j * conj (v j) := by ring
        _ = (L : ℂ) * u j * conj (v j) := by rw [hsqrt_sq]
    rw [hdiag, hG, add_sub_cancel_right]
  refine ⟨?_, ?_, hsesq, ?_⟩
  · intro w hw
    have hw_pos := hP_pos w hw
    exact ⟨hw_pos, matrixPosSqrt_posDef hw_pos,
      conjTranspose_matrixPosSqrt_mul_self hw_pos.posSemidef⟩
  · intro i j
    exact continuousOn_matrixPosSqrt_entry (fun w hw => (hP_pos w hw).posSemidef) hP_cont i j
  · intro w hw v
    have hnormF : ((‖Cn.mk (S w *ᵥ v)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin d, (S w *ᵥ v) j * conj ((S w *ᵥ v) j) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ((‖(S w *ᵥ v) j‖ ^ 2 : ℝ) : ℂ) = _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hnormG : ((‖Cn.mk (fun j => (Real.sqrt L : ℂ) * v j)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin d, ((Real.sqrt L : ℂ) * v j) * conj ((Real.sqrt L : ℂ) * v j) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ((‖(Real.sqrt L : ℂ) * v j‖ ^ 2 : ℝ) : ℂ) = _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [Complex.ofReal_sub, hnormF, hnormG]
    exact hsesq w hw v v

end SesquilinearAndShift

end Catlin.Standard.Algebra
