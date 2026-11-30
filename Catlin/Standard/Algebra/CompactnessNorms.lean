import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Poly
import Catlin.Core.Wirtinger
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Polynomials.PolyIdentity
import Catlin.Standard.Calculus.Taylor

/-!
# Catlin.Standard.Algebra.CompactnessNorms

Compactness of the unitary group (both as `Matrix.unitaryGroup` and as complex linear isometry
equivalences `Cn d ≃ₗᵢ[ℂ] Cn d`), sequential compactness of bounded matrix sequences and finite
index families, finite-dimensionality of bounded-degree polynomial spaces in `(x, x̄)`, equivalence
of the `L^∞(B(0, 1))` supremum norm with coefficient norms, rescaled Wirtinger jet bounds on
`B(0, ρ)`, and bounded-degree polynomial composition in `(x, x̄)`.

This module provides the shared foundation for the textbook leaf `found:compactness-norms`
(`Catlin.Cited.compactnessNorms` in `Catlin/Cited/CompactnessNorms.lean`) and its downstream
callers in Chapter W6c (`c87:aux:W6-finite-jet`, `c87:prop:W6-reduction`, `c87:prop:W6-331`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin

namespace Catlin.Standard.Algebra

/-! ### 1. Compactness of `Matrix.unitaryGroup` and finite-dimensional matrix subsequences -/

section MatrixUnitary

/-- The unitary group `U(ι) = Matrix.unitaryGroup ι ℂ` is closed in `Matrix ι ι ℂ`. -/
theorem isClosed_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsClosed (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) :=
  isClosed_unitary

/-- The unitary group `U(ι) = Matrix.unitaryGroup ι ℂ` is compact in `Matrix ι ι ℂ`. -/
theorem isCompact_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsCompact (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  open scoped Matrix.Norms.Elementwise in
  have hsub : (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) ⊆
      Metric.closedBall (0 : Matrix ι ι ℂ) 1 := by
    intro U hU
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hU
  exact Metric.isCompact_of_isClosed_isBounded isClosed_unitaryGroup
    (Metric.isBounded_closedBall.subset hsub)

/-- Subtype compactness of `Matrix.unitaryGroup ι ℂ`. -/
theorem compactSpace_unitaryGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CompactSpace (Matrix.unitaryGroup ι ℂ) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup

/-- Every sequence in `Matrix.unitaryGroup ι ℂ` has a convergent subsequence with unitary limit. -/
theorem tendsto_subseq_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ℕ → Matrix ι ι ℂ} (hU : ∀ k : ℕ, U k ∈ Matrix.unitaryGroup ι ℂ) :
    ∃ U₀ ∈ Matrix.unitaryGroup ι ℂ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (U ∘ φ) Filter.atTop (𝓝 U₀) := by
  have : FirstCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℂ))
  exact isCompact_unitaryGroup.tendsto_subseq hU

/-- `clmMatrix : (Cn m →L[ℂ] Cn n) → Matrix (Fin n) (Fin m) ℂ` is continuous. -/
theorem continuous_clmMatrix {m n : ℕ} :
    Continuous (clmMatrix : (Cn m →L[ℂ] Cn n) → Matrix (Fin n) (Fin m) ℂ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hproj : Continuous (fun v : Cn n => v i) := (EuclideanSpace.proj i).continuous
  have happly : Continuous (fun A : Cn m →L[ℂ] Cn n => A (Cn.e j)) :=
    (ContinuousLinearMap.apply ℂ (Cn n) (Cn.e j)).continuous
  exact hproj.comp happly

/-- `matrixToCLM : Matrix (Fin n) (Fin m) ℂ → (Cn m →L[ℂ] Cn n)` is continuous. -/
theorem continuous_matrixToCLM {m n : ℕ} :
    Continuous (matrixToCLM : Matrix (Fin n) (Fin m) ℂ → (Cn m →L[ℂ] Cn n)) := by
  open scoped Matrix.Norms.Elementwise in
  let L : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (Cn m →L[ℂ] Cn n) :=
    { toFun := matrixToCLM
      map_add' := fun M₁ M₂ => by
        ext v i
        simp only [add_apply, PiLp.add_apply, matrixToCLM_apply,
          Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext v i
        simp only [smul_apply, PiLp.smul_apply, smul_eq_mul,
          matrixToCLM_apply, Matrix.smul_apply, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  exact L.continuous_of_finiteDimensional

/-- Convergence of continuous linear maps on `Cn` implies convergence of their matrices. -/
theorem tendsto_clmMatrix_of_tendsto {m n : ℕ}
    {A_seq : ℕ → Cn m →L[ℂ] Cn n} {A₀ : Cn m →L[ℂ] Cn n}
    (h : Filter.Tendsto A_seq Filter.atTop (𝓝 A₀)) :
    Filter.Tendsto (fun k => clmMatrix (A_seq k)) Filter.atTop (𝓝 (clmMatrix A₀)) :=
  continuous_clmMatrix.continuousAt.tendsto.comp h

/-- Convergence of matrices implies operator-norm convergence of `matrixToCLM`. -/
theorem tendsto_matrixToCLM_of_tendsto {m n : ℕ}
    {M_seq : ℕ → Matrix (Fin n) (Fin m) ℂ} {M₀ : Matrix (Fin n) (Fin m) ℂ}
    (h : Filter.Tendsto M_seq Filter.atTop (𝓝 M₀)) :
    Filter.Tendsto (fun k => matrixToCLM (M_seq k)) Filter.atTop (𝓝 (matrixToCLM M₀)) :=
  continuous_matrixToCLM.continuousAt.tendsto.comp h

/-- Sequential compactness of operator-norm bounded sequences in `Cn m →L[ℂ] Cn n`. -/
theorem tendsto_subseq_clm_of_norm_le {m n : ℕ}
    {A : ℕ → Cn m →L[ℂ] Cn n} {C : ℝ} (hA : ∀ k : ℕ, ‖A k‖ ≤ C) :
    ∃ (A₀ : Cn m →L[ℂ] Cn n) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Filter.Tendsto (A ∘ φ) Filter.atTop (𝓝 A₀) ∧
      ‖A₀‖ ≤ C := by
  have hmem : ∀ k : ℕ, A k ∈ Metric.closedBall (0 : Cn m →L[ℂ] Cn n) C := fun k => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hA k
  obtain ⟨A₀, hA₀_mem, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : Cn m →L[ℂ] Cn n) C).tendsto_subseq hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hA₀_mem
  exact ⟨A₀, φ, hφ, hlim, hA₀_mem⟩

/-- Sequential compactness of matrix sequences with bounded operator norm `‖matrixToCLM (M k)‖ ≤ C`
(directly serving Step 4 of `c87:prop:W6-reduction`). -/
theorem tendsto_subseq_matrix_of_norm_clm_le {m n : ℕ}
    {M : ℕ → Matrix (Fin n) (Fin m) ℂ} {C : ℝ}
    (hM : ∀ k : ℕ, ‖matrixToCLM (M k)‖ ≤ C) :
    ∃ (A : Matrix (Fin n) (Fin m) ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Filter.Tendsto (fun k => M (φ k)) Filter.atTop (𝓝 A) ∧
      ‖matrixToCLM A‖ ≤ C := by
  obtain ⟨A₀, φ, hφ, hlim, hnorm⟩ := tendsto_subseq_clm_of_norm_le hM
  refine ⟨clmMatrix A₀, φ, hφ, ?_, ?_⟩
  · have hmat := tendsto_clmMatrix_of_tendsto hlim
    simpa only [Function.comp_def, clmMatrix_matrixToCLM] using hmat
  · rwa [matrixToCLM_clmMatrix]

/-- Pigeonhole subsequence: every sequence in a finite type has a constant subsequence
(serving minor-index stabilization in `c87:prop:W6-reduction` Step 4). -/
theorem exists_const_subseq_finite {α : Type*} [Finite α] (x : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a := by
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber x
  have hinf : (x ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  refine ⟨y, Nat.nth (fun n => x n = y), Nat.nth_strictMono hinf, fun k => ?_⟩
  exact Nat.nth_mem_of_infinite hinf k

end MatrixUnitary

/-! ### 2. Unitary linear isometry equivalences `Cn d ≃ₗᵢ[ℂ] Cn d` -/

section UnitaryEquiv

private theorem inner_cn_e {d : ℕ} (i j : Fin d) :
    inner ℂ (Cn.e i : Cn d) (Cn.e j : Cn d) = if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hki
    simp [hki]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- The matrix of a unitary equivalence `U : Cn d ≃ₗᵢ[ℂ] Cn d` belongs to
`Matrix.unitaryGroup (Fin d) ℂ`. -/
theorem clmMatrix_unitary_mem {d : ℕ} (U : Cn d ≃ₗᵢ[ℂ] Cn d) :
    clmMatrix U.toLinearIsometry.toContinuousLinearMap ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  let L : Cn d →L[ℂ] Cn d := U.toLinearIsometry.toContinuousLinearMap
  let L_inv : Cn d →L[ℂ] Cn d := U.symm.toLinearIsometry.toContinuousLinearMap
  let M : Matrix (Fin d) (Fin d) ℂ := clmMatrix L
  let N : Matrix (Fin d) (Fin d) ℂ := clmMatrix L_inv
  have hstar_mul : star M * M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply, M,
      clmMatrix_apply]
    have h_inner : ∑ k : Fin d, conj (L (Cn.e i) k) * L (Cn.e j) k =
        inner ℂ (U (Cn.e i)) (U (Cn.e j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [L, mul_comm]
    rw [h_inner, U.inner_map_map, inner_cn_e]
  have hMN : M * N = 1 := by
    have hcomp : L.comp L_inv = ContinuousLinearMap.id ℂ (Cn d) := by
      ext v i
      exact congrArg (fun w : Cn d => w i) (U.apply_symm_apply v)
    rw [← clmMatrix_comp, hcomp, clmMatrix_id]
  have hN_eq : star M = N := by
    calc star M = star M * 1 := (mul_one _).symm
      _ = star M * (M * N) := by rw [hMN]
      _ = (star M * M) * N := (mul_assoc _ _ _).symm
      _ = N := by rw [hstar_mul, one_mul]
  rw [Matrix.mem_unitaryGroup_iff]
  rw [hN_eq]
  exact hMN

private theorem complex_mul_conj_eq_norm_sq (z : ℂ) :
    z * conj z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- If `M ∈ Matrix.unitaryGroup (Fin d) ℂ`, then `matrixToCLM M` preserves the Euclidean norm
on `Cn d`. -/
theorem norm_matrixToCLM_unitary {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin d) ℂ) (v : Cn d) :
    ‖matrixToCLM M v‖ = ‖v‖ := by
  have hstar_mul : star M * M = 1 := (Matrix.mem_unitaryGroup_iff').mp hM
  have hsqC : ((‖matrixToCLM M v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    push_cast
    simp_rw [← complex_mul_conj_eq_norm_sq, matrixToCLM_apply, map_sum, map_mul]
    have h1 :
        ∑ i : Fin d, (∑ j : Fin d, M i j * v j) * (∑ k : Fin d, conj (M i k) * conj (v k)) =
          ∑ j : Fin d, ∑ k : Fin d, v j * conj (v k) * (star M * M) k j := by
      calc
        ∑ i : Fin d, (∑ j : Fin d, M i j * v j) * (∑ k : Fin d, conj (M i k) * conj (v k))
            = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
                (M i j * v j) * (conj (M i k) * conj (v k)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d,
              (M i j * v j) * (conj (M i k) * conj (v k)) := Finset.sum_comm
        _ = ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d,
              (M i j * v j) * (conj (M i k) * conj (v k)) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j : Fin d, ∑ k : Fin d, v j * conj (v k) * (star M * M) k j := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [hstar_mul, Matrix.one_apply_eq, mul_one]
    · intro k _ hkj
      have h0 : (star M * M) k j = 0 := by
        rw [hstar_mul, Matrix.one_apply_ne hkj]
      rw [h0, mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hsqR : ‖matrixToCLM M v‖ ^ 2 = ‖v‖ ^ 2 := Complex.ofReal_inj.mp hsqC
  nlinarith [norm_nonneg (matrixToCLM M v), norm_nonneg v]

/-- Construct a unitary linear isometry equivalence `Cn d ≃ₗᵢ[ℂ] Cn d` from a unitary matrix
`M ∈ Matrix.unitaryGroup (Fin d) ℂ`. -/
noncomputable def linearIsometryEquivOfUnitaryMatrix {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    Cn d ≃ₗᵢ[ℂ] Cn d where
  toLinearEquiv :=
    { toLinearMap := (matrixToCLM M).toLinearMap
      invFun := matrixToCLM (star M)
      left_inv := fun v => by
        have hcomp : (matrixToCLM (star M)).comp (matrixToCLM M) =
            ContinuousLinearMap.id ℂ (Cn d) := by
          apply Function.Injective.eq_iff (f := clmMatrix)
            (fun X Y hXY => by rw [← matrixToCLM_clmMatrix X, hXY, matrixToCLM_clmMatrix]) |>.mp
          rw [clmMatrix_comp, clmMatrix_matrixToCLM, clmMatrix_matrixToCLM,
            (Matrix.mem_unitaryGroup_iff').mp hM, clmMatrix_id]
        exact congrArg (fun A : Cn d →L[ℂ] Cn d => A v) hcomp
      right_inv := fun v => by
        have hcomp : (matrixToCLM M).comp (matrixToCLM (star M)) =
            ContinuousLinearMap.id ℂ (Cn d) := by
          apply Function.Injective.eq_iff (f := clmMatrix)
            (fun X Y hXY => by rw [← matrixToCLM_clmMatrix X, hXY, matrixToCLM_clmMatrix]) |>.mp
          rw [clmMatrix_comp, clmMatrix_matrixToCLM, clmMatrix_matrixToCLM,
            (Matrix.mem_unitaryGroup_iff).mp hM, clmMatrix_id]
        exact congrArg (fun A : Cn d →L[ℂ] Cn d => A v) hcomp }
  norm_map' := norm_matrixToCLM_unitary hM

@[simp] theorem toCLM_linearIsometryEquivOfUnitaryMatrix {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    (linearIsometryEquivOfUnitaryMatrix M hM).toLinearIsometry.toContinuousLinearMap =
      matrixToCLM M := by
  ext v i
  rfl

@[simp] theorem clmMatrix_linearIsometryEquivOfUnitaryMatrix {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    clmMatrix (linearIsometryEquivOfUnitaryMatrix M hM).toLinearIsometry.toContinuousLinearMap =
      M := by
  rw [toCLM_linearIsometryEquivOfUnitaryMatrix, clmMatrix_matrixToCLM]

@[simp] theorem linearIsometryEquivOfUnitaryMatrix_clmMatrix {d : ℕ}
    (U : Cn d ≃ₗᵢ[ℂ] Cn d) :
    linearIsometryEquivOfUnitaryMatrix
      (clmMatrix U.toLinearIsometry.toContinuousLinearMap) (clmMatrix_unitary_mem U) = U := by
  ext v i
  exact congrArg (fun A : Cn d →L[ℂ] Cn d => A v i)
    (matrixToCLM_clmMatrix U.toLinearIsometry.toContinuousLinearMap)

/-- The image of `Cn d ≃ₗᵢ[ℂ] Cn d` inside `Cn d →L[ℂ] Cn d` equals
`matrixToCLM '' Matrix.unitaryGroup (Fin d) ℂ`. -/
theorem range_unitaryLinearIsometryEquiv_eq (d : ℕ) :
    Set.range (fun U : Cn d ≃ₗᵢ[ℂ] Cn d => U.toLinearIsometry.toContinuousLinearMap) =
      matrixToCLM '' (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  ext A
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨clmMatrix U.toLinearIsometry.toContinuousLinearMap, clmMatrix_unitary_mem U,
      matrixToCLM_clmMatrix _⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨linearIsometryEquivOfUnitaryMatrix M hM,
      toCLM_linearIsometryEquivOfUnitaryMatrix M hM⟩

/-- The set of unitary operators `U : Cn d ≃ₗᵢ[ℂ] Cn d` inside `Cn d →L[ℂ] Cn d` is compact. -/
theorem isCompact_range_unitaryLinearIsometryEquiv (d : ℕ) :
    IsCompact (Set.range fun U : Cn d ≃ₗᵢ[ℂ] Cn d =>
      U.toLinearIsometry.toContinuousLinearMap) := by
  rw [range_unitaryLinearIsometryEquiv_eq]
  exact isCompact_unitaryGroup.image continuous_matrixToCLM

/-- The set of unitary operators `U : Cn d ≃ₗᵢ[ℂ] Cn d` inside `Cn d →L[ℂ] Cn d` is closed. -/
theorem isClosed_range_unitaryLinearIsometryEquiv (d : ℕ) :
    IsClosed (Set.range fun U : Cn d ≃ₗᵢ[ℂ] Cn d =>
      U.toLinearIsometry.toContinuousLinearMap) :=
  (isCompact_range_unitaryLinearIsometryEquiv d).isClosed

/-- Sequential compactness of `Cn d ≃ₗᵢ[ℂ] Cn d` in operator norm: every sequence of unitary
equivalences on `Cn d` admits a strictly increasing subsequence converging in `Cn d →L[ℂ] Cn d`
to a unitary equivalence `U₀ : Cn d ≃ₗᵢ[ℂ] Cn d` (directly serving `c87:prop:W6-331`). -/
theorem tendsto_subseq_unitaryLinearIsometryEquiv {d : ℕ}
    (U_seq : ℕ → (Cn d ≃ₗᵢ[ℂ] Cn d)) :
    ∃ (U₀ : Cn d ≃ₗᵢ[ℂ] Cn d) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Filter.Tendsto (fun k => (U_seq (φ k)).toLinearIsometry.toContinuousLinearMap)
        Filter.atTop (𝓝 U₀.toLinearIsometry.toContinuousLinearMap) := by
  have hmem : ∀ k : ℕ, (U_seq k).toLinearIsometry.toContinuousLinearMap ∈
      Set.range (fun U : Cn d ≃ₗᵢ[ℂ] Cn d => U.toLinearIsometry.toContinuousLinearMap) :=
    fun k => ⟨U_seq k, rfl⟩
  obtain ⟨A₀, ⟨U₀, rfl⟩, φ, hφ, hlim⟩ :=
    (isCompact_range_unitaryLinearIsometryEquiv d).tendsto_subseq hmem
  exact ⟨U₀, φ, hφ, hlim⟩

end UnitaryEquiv

/-! ### 3. Bounded-degree polynomial spaces `polyDegLe`, norm equivalence, and rescaled jets -/

section PolynomialNorms

/-- The `ℂ`-submodule `𝒫_{q, d}` of complex polynomials in `(x, x̄)` (`x ∈ ℂ^q`) of total degree
`≤ d`. -/
noncomputable abbrev polyDegLe (q d : ℕ) : Submodule ℂ (Poly (Fin q)) :=
  MvPolynomial.restrictTotalDegree (Fin q ⊕ Fin q) ℂ d

@[simp] theorem mem_polyDegLe_iff {q d : ℕ} {p : Poly (Fin q)} :
    p ∈ polyDegLe q d ↔ p.totalDegree ≤ d :=
  MvPolynomial.mem_restrictTotalDegree (Fin q ⊕ Fin q) d p

/-- `polyDegLe q d` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_polyDegLe (q d : ℕ) :
    FiniteDimensional ℂ (polyDegLe q d) :=
  inferInstance

/-- `polyDegLe q d` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_real_polyDegLe (q d : ℕ) :
    FiniteDimensional ℝ (polyDegLe q d) :=
  FiniteDimensional.trans ℝ ℂ (polyDegLe q d)

private theorem mem_biMidxLe_iff {q d : ℕ} {α β : Fin q → ℕ} :
    (α, β) ∈ Catlin.Standard.Calculus.biMidxLe q d ↔ midxAbs α + midxAbs β ≤ d := by
  simp only [Catlin.Standard.Calculus.biMidxLe, Finset.mem_filter, Finset.mem_product,
    Catlin.Standard.Calculus.mem_midxLe]
  exact ⟨fun h => h.2,
    fun h => ⟨⟨(Nat.le_add_right _ _).trans h, (Nat.le_add_left _ _).trans h⟩, h⟩⟩

/-- Sum of exponents `(biIdx α β).sum (fun _ k => k) = |α| + |β|`. -/
theorem sum_biIdx {q : ℕ} (α β : Fin q → ℕ) :
    ((Poly.biIdx α β).sum fun _ k => k) = midxAbs α + midxAbs β := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  rfl

/-- If `p.totalDegree < |α| + |β|`, then `Poly.zcoeff p α β = 0`. -/
theorem zcoeff_eq_zero_of_totalDegree_lt {q : ℕ} {p : Poly (Fin q)} {α β : Fin q → ℕ}
    (hlt : p.totalDegree < midxAbs α + midxAbs β) :
    Poly.zcoeff p α β = 0 := by
  by_contra hne
  have hmem : Poly.biIdx α β ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : ((Poly.biIdx α β).sum fun _ k => k) ≤ p.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  rw [sum_biIdx] at hle
  omega

/-- If `p.totalDegree < |α| + |β|`, then `wirt α β (Poly.toFn p) 0 = 0`. -/
theorem wirt_toFn_zero_of_totalDegree_lt {q : ℕ} {p : Poly (Fin q)} {α β : Fin q → ℕ}
    (hlt : p.totalDegree < midxAbs α + midxAbs β) :
    wirt α β (Poly.toFn p) 0 = 0 := by
  rw [Poly.wirt_toFn_zero, zcoeff_eq_zero_of_totalDegree_lt hlt, zero_mul]

/-- Explicit monomial expansion of `Poly.toFn p x` over `biMidxLe q d` when `p.totalDegree ≤ d`. -/
theorem toFn_eq_sum_biMidxLe {q d : ℕ} {p : Poly (Fin q)} (hp : p.totalDegree ≤ d) (x : Cn q) :
    Poly.toFn p x =
      ∑ ab ∈ Catlin.Standard.Calculus.biMidxLe q d,
        Poly.zcoeff p ab.1 ab.2 * ((∏ i : Fin q, x i ^ ab.1 i) * ∏ i : Fin q, conj (x i) ^ ab.2 i) := by
  change MvPolynomial.eval (Sum.elim (fun j : Fin q => x j) fun j => conj (x j)) p = _
  rw [MvPolynomial.eval_eq']
  let e : ((Fin q → ℕ) × (Fin q → ℕ)) ≃ ((Fin q ⊕ Fin q) →₀ ℕ) :=
    ((Equiv.sumArrowEquivProdArrow (Fin q) (Fin q) ℕ).symm.trans Finsupp.equivFunOnFinite.symm)
  have hsub : p.support ⊆ (Catlin.Standard.Calculus.biMidxLe q d).map e.toEmbedding := by
    intro m hm
    rw [Finset.mem_map]
    refine ⟨e.symm m, ?_, e.apply_symm_apply m⟩
    have hm_eq : Poly.biIdx (e.symm m).1 (e.symm m).2 = m := e.apply_symm_apply m
    have hdeg : midxAbs (e.symm m).1 + midxAbs (e.symm m).2 ≤ d := by
      rw [← sum_biIdx, hm_eq]
      exact (MvPolynomial.le_totalDegree hm).trans hp
    exact mem_biMidxLe_iff.mpr hdeg
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun ab _ => ?_
    change p.coeff (Poly.biIdx ab.1 ab.2) * _ = Poly.zcoeff p ab.1 ab.2 * _
    congr 1
    rw [Fintype.prod_sum_type]
    rfl
  · intro m _ hm_not
    by_contra hne
    have hcoeff_ne : p.coeff m ≠ 0 := left_ne_zero_of_mul hne
    exact hm_not (MvPolynomial.mem_support_iff.mpr hcoeff_ne)

/-- `Poly.toFn p` is continuous on `Cn q`. -/
theorem continuous_toFn {q : ℕ} (p : Poly (Fin q)) : Continuous (Poly.toFn p) :=
  (Poly.contDiff_toFn_real (k := (⊤ : WithTop ℕ∞)) p).continuous

/-- For `ρ > 0`, the norm image of `Poly.toFn p` on `Metric.ball 0 ρ` is nonempty. -/
theorem nonempty_image_norm_toFn_ball {q : ℕ} (p : Poly (Fin q)) {ρ : ℝ} (hρ : 0 < ρ) :
    ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) ρ).Nonempty :=
  ⟨‖Poly.toFn p 0‖, 0, Metric.mem_ball_self hρ, rfl⟩

/-- On any ball `Metric.ball 0 ρ`, `‖Poly.toFn p ·‖` is bounded above. -/
theorem bddAbove_image_norm_toFn_ball {q : ℕ} (p : Poly (Fin q)) (ρ : ℝ) :
    BddAbove ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) ρ) :=
  ((isCompact_closedBall (0 : Cn q) ρ).image (continuous_toFn p).norm).bddAbove.mono
    (Set.image_mono Metric.ball_subset_closedBall)

/-- On any closed ball `Metric.closedBall 0 ρ`, `‖Poly.toFn p ·‖` is bounded above. -/
theorem bddAbove_image_norm_toFn_closedBall {q : ℕ} (p : Poly (Fin q)) (ρ : ℝ) :
    BddAbove ((fun x => ‖Poly.toFn p x‖) '' Metric.closedBall (0 : Cn q) ρ) :=
  ((isCompact_closedBall (0 : Cn q) ρ).image (continuous_toFn p).norm).bddAbove

/-- For `ρ > 0`, `sSup_{B(0, ρ)} ‖p‖` equals `sSup_{\bar B(0, ρ)} ‖p‖` (for all `q : ℕ`, including
`q = 0`). -/
theorem sSup_norm_toFn_ball_eq_closedBall {q : ℕ} (p : Poly (Fin q)) {ρ : ℝ} (hρ : 0 < ρ) :
    sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) ρ) =
      sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.closedBall (0 : Cn q) ρ) := by
  have hle1 : sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) ρ) ≤
      sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.closedBall (0 : Cn q) ρ) :=
    csSup_le_csSup (bddAbove_image_norm_toFn_closedBall p ρ)
      (nonempty_image_norm_toFn_ball p hρ)
      (Set.image_mono Metric.ball_subset_closedBall)
  have hle2 : sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.closedBall (0 : Cn q) ρ) ≤
      sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) ρ) := by
    refine csSup_le ⟨‖Poly.toFn p 0‖, 0, Metric.mem_closedBall_self hρ.le, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    let M : ℝ := sSup ((fun y => ‖Poly.toFn p y‖) '' Metric.ball (0 : Cn q) ρ)
    have hx_cl : x ∈ closure (Metric.ball (0 : Cn q) ρ) := by
      rwa [closure_ball (0 : Cn q) hρ.ne']
    have hclosed : IsClosed {y : Cn q | ‖Poly.toFn p y‖ ≤ M} :=
      isClosed_le (continuous_toFn p).norm continuous_const
    have hsub : Metric.ball (0 : Cn q) ρ ⊆ {y : Cn q | ‖Poly.toFn p y‖ ≤ M} := fun y hy =>
      le_csSup (bddAbove_image_norm_toFn_ball p ρ) ⟨y, hy, rfl⟩
    exact closure_minimal hsub hclosed hx_cl
  exact le_antisymm hle1 hle2

/-- For `ρ > 0`, `0 ≤ sSup_{B(0, ρ)} ‖Poly.toFn p‖`. -/
theorem sSup_norm_toFn_ball_nonneg {q : ℕ} (p : Poly (Fin q)) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) ρ) :=
  (norm_nonneg (Poly.toFn p 0)).trans
    (le_csSup (bddAbove_image_norm_toFn_ball p ρ) ⟨0, Metric.mem_ball_self hρ, rfl⟩)

/-- Pointwise bound on `Metric.ball 0 ρ` (`ρ > 0`) bounds `sSup_{B(0, ρ)} ‖Poly.toFn p‖`. -/
theorem sSup_norm_toFn_ball_le_of_forall {q : ℕ} (p : Poly (Fin q)) {ρ B : ℝ} (hρ : 0 < ρ)
    (hB : ∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖Poly.toFn p x‖ ≤ B) :
    sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) ρ) ≤ B := by
  refine csSup_le (nonempty_image_norm_toFn_ball p hρ) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hB x hx

/-- `ℂ`-linear restriction map sending `p ∈ polyDegLe q d` to `Poly.toFn p` in
`C(Metric.closedBall (0 : Cn q) 1, ℂ)`. -/
private noncomputable def polyToContMap (q d : ℕ) :
    polyDegLe q d →ₗ[ℂ] C(Metric.closedBall (0 : Cn q) 1, ℂ) where
  toFun p := ⟨fun x => Poly.toFn p.1 x.1, (continuous_toFn p.1).comp continuous_subtype_val⟩
  map_add' p₁ p₂ := by
    ext x
    change Poly.zeval (p₁.1 + p₂.1) _ = Poly.zeval p₁.1 _ + Poly.zeval p₂.1 _
    exact Poly.zeval_add p₁.1 p₂.1 _
  map_smul' c p := by
    ext x
    change Poly.zeval (c • p.1) _ = c * Poly.zeval p.1 _
    have hsmul : c • p.1 = MvPolynomial.C c * p.1 := (MvPolynomial.smul_eq_C_mul p.1 c)
    rw [hsmul, Poly.zeval_mul, Poly.zeval_C]

private theorem polyToContMap_injective (q d : ℕ) :
    Function.Injective (polyToContMap q d) := by
  intro p₁ p₂ h
  apply Subtype.ext
  have hzero : p₁.1 - p₂.1 = 0 := by
    refine Poly.eq_zero_of_toFn_eqOn_zero (U := Metric.ball (0 : Cn q) 1)
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩ fun x hx => ?_
    have hx' : x ∈ Metric.closedBall (0 : Cn q) 1 := Metric.ball_subset_closedBall hx
    have hpt : polyToContMap q d p₁ ⟨x, hx'⟩ = polyToContMap q d p₂ ⟨x, hx'⟩ :=
      congrArg (fun f : C(Metric.closedBall (0 : Cn q) 1, ℂ) => f ⟨x, hx'⟩) h
    have hsub : p₁.1 - p₂.1 = p₁.1 + (-1 : ℂ) • p₂.1 := by
      rw [neg_one_smul, sub_eq_add_neg]
    change Poly.zeval (p₁.1 - p₂.1) _ = 0
    rw [hsub, Poly.zeval_add, MvPolynomial.smul_eq_C_mul, Poly.zeval_mul, Poly.zeval_C]
    change Poly.toFn p₁.1 x + (-1 : ℂ) * Poly.toFn p₂.1 x = 0
    change Poly.toFn p₁.1 x = Poly.toFn p₂.1 x at hpt
    rw [hpt]
    ring
  exact sub_eq_zero.mp hzero

private theorem norm_polyToContMap_eq_sSup (q d : ℕ) (p : polyDegLe q d) :
    ‖polyToContMap q d p‖ =
      sSup ((fun x => ‖Poly.toFn p.1 x‖) '' Metric.ball (0 : Cn q) 1) := by
  rw [sSup_norm_toFn_ball_eq_closedBall p.1 zero_lt_one]
  apply le_antisymm
  · have hnn : 0 ≤ sSup ((fun x => ‖Poly.toFn p.1 x‖) '' Metric.closedBall (0 : Cn q) 1) :=
      (norm_nonneg (Poly.toFn p.1 0)).trans
        (le_csSup (bddAbove_image_norm_toFn_closedBall p.1 1)
          ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
    rw [ContinuousMap.norm_le _ hnn]
    rintro ⟨x, hx⟩
    exact le_csSup (bddAbove_image_norm_toFn_closedBall p.1 1) ⟨x, hx, rfl⟩
  · refine csSup_le ⟨‖Poly.toFn p.1 0‖, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ContinuousMap.norm_coe_le_norm (polyToContMap q d p) ⟨x, hx⟩

/-- Every `ℂ`-linear map from `polyDegLe q d` to a complex normed space `F` is bounded with respect
to `sSup_{B(0, 1)} ‖Poly.toFn p‖` (via `LinearMap.continuous_of_finiteDimensional` and compactness
of the unit sphere in a `ℂ`-basis model `Cn m ≃ₗ[ℂ] polyDegLe q d`). -/
theorem exists_linear_bound_by_sSup_ball_one {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℂ F] (q d : ℕ) (L : polyDegLe q d →ₗ[ℂ] F) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : Poly (Fin q), ∀ hp : p.totalDegree ≤ d,
        ‖L ⟨p, mem_polyDegLe_iff.mpr hp⟩‖ ≤
          C * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) := by
  let m : ℕ := Module.finrank ℂ (polyDegLe q d)
  let e_b : Cn m ≃ₗ[ℂ] polyDegLe q d :=
    (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.equiv
      (Module.finBasis ℂ (polyDegLe q d)) (Equiv.refl (Fin m))
  by_cases hm : m = 0
  · refine ⟨1, zero_lt_one, fun p hp => ?_⟩
    let pm : polyDegLe q d := ⟨p, mem_polyDegLe_iff.mpr hp⟩
    have hv0 : e_b.symm pm = 0 := by
      apply Cn.ext
      intro j
      exact False.elim (Nat.not_lt_zero j.val (hm ▸ j.isLt))
    have hpm0 : pm = 0 := by
      rw [← e_b.apply_symm_apply pm, hv0, map_zero]
    change ‖L pm‖ ≤ 1 * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1)
    rw [hpm0, map_zero, norm_zero, one_mul]
    exact sSup_norm_toFn_ball_nonneg p zero_lt_one
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let S : Set (Cn m) := Metric.sphere (0 : Cn m) 1
    have hS_comp : IsCompact S := isCompact_sphere (0 : Cn m) 1
    have hS_ne : S.Nonempty := ⟨Cn.e ⟨0, hm_pos⟩, by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(Cn.e ⟨0, hm_pos⟩ : Cn m)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, hm_pos⟩]
        · simp
        · intro k _ hk; simp [hk]
        · intro h0; exact False.elim (h0 (Finset.mem_univ _))
      nlinarith [norm_nonneg (Cn.e ⟨0, hm_pos⟩ : Cn m)]⟩
    let psi : Cn m →ₗ[ℂ] C(Metric.closedBall (0 : Cn q) 1, ℂ) :=
      (polyToContMap q d).comp e_b.toLinearMap
    let lam : Cn m →ₗ[ℂ] F := L.comp e_b.toLinearMap
    have hpsi_cont : Continuous (fun v : Cn m => ‖psi v‖) :=
      continuous_norm.comp psi.continuous_of_finiteDimensional
    have hlam_cont : Continuous (fun v : Cn m => ‖lam v‖) :=
      continuous_norm.comp lam.continuous_of_finiteDimensional
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hS_comp.exists_isMinOn hS_ne hpsi_cont.continuousOn
    obtain ⟨v₁, _, hv₁_max⟩ := hS_comp.exists_isMaxOn hS_ne hlam_cont.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hv₀_mem
    have hpsi_v₀_pos : 0 < ‖psi v₀‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 => ?_)
      have hpsi0 : psi v₀ = 0 := norm_eq_zero.mp h0
      have heb0 : e_b v₀ = 0 := polyToContMap_injective q d (by simpa [psi] using hpsi0)
      have hv0_eq : v₀ = 0 := e_b.injective (heb0.trans (map_zero e_b).symm)
      rw [hv0_eq, norm_zero] at hv₀_norm
      exact zero_ne_one hv₀_norm
    let C : ℝ := max (‖lam v₁‖ / ‖psi v₀‖) 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    refine ⟨C, hC_pos, fun p hp => ?_⟩
    let pm : polyDegLe q d := ⟨p, mem_polyDegLe_iff.mpr hp⟩
    let v : Cn m := e_b.symm pm
    have hev : e_b v = pm := e_b.apply_symm_apply pm
    have hpsi_eq : ‖psi v‖ = sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) := by
      change ‖polyToContMap q d (e_b v)‖ = _
      rw [hev, norm_polyToContMap_eq_sSup]
    have hlam_eq : lam v = L pm := by
      change L (e_b v) = L pm
      rw [hev]
    rw [← hlam_eq, ← hpsi_eq]
    by_cases hv : v = 0
    · rw [hv, map_zero, map_zero, norm_zero, norm_zero, mul_zero]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let c : ℂ := (‖v‖ : ℂ)
      have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      let u : Cn m := c⁻¹ • v
      have hu_mem : u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv]
        have hc_norm : ‖c‖ = ‖v‖ := by
          dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
        rw [hc_norm, inv_mul_cancel₀ hv_pos.ne']
      have hv_recover : v = c • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      have hlam_u : ‖lam u‖ ≤ ‖lam v₁‖ := hv₁_max hu_mem
      have hpsi_u : ‖psi v₀‖ ≤ ‖psi u‖ := hv₀_min hu_mem
      have hlam_v : ‖lam v‖ = ‖v‖ * ‖lam u‖ := by
        conv_lhs => rw [hv_recover]
        rw [map_smul, norm_smul]
        dsimp [c]
        rw [Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      have hpsi_v : ‖psi v‖ = ‖v‖ * ‖psi u‖ := by
        conv_lhs => rw [hv_recover]
        rw [map_smul, norm_smul]
        dsimp [c]
        rw [Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      have hstep1 : ‖lam u‖ ≤ (‖lam v₁‖ / ‖psi v₀‖) * ‖psi u‖ := by
        calc ‖lam u‖ ≤ ‖lam v₁‖ := hlam_u
          _ = (‖lam v₁‖ / ‖psi v₀‖) * ‖psi v₀‖ := (div_mul_cancel₀ _ hpsi_v₀_pos.ne').symm
          _ ≤ (‖lam v₁‖ / ‖psi v₀‖) * ‖psi u‖ :=
              mul_le_mul_of_nonneg_left hpsi_u (div_nonneg (norm_nonneg _) hpsi_v₀_pos.le)
      have hstep2 : ‖lam u‖ ≤ C * ‖psi u‖ :=
        hstep1.trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _))
      rw [hlam_v, hpsi_v]
      calc ‖v‖ * ‖lam u‖ ≤ ‖v‖ * (C * ‖psi u‖) := mul_le_mul_of_nonneg_left hstep2 hv_pos.le
        _ = C * (‖v‖ * ‖psi u‖) := by ring

private theorem norm_coord_le_norm {q : ℕ} (x : Cn q) (i : Fin q) : ‖x i‖ ≤ ‖x‖ := by
  have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun j : Fin q => ‖x j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i), norm_nonneg x]

private theorem prod_real_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s')
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s')
    have hs0 : 0 ≤ ∏ i ∈ s', f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s', f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Two-sided equivalence of the `L^∞(B(0, 1))` supremum norm and the `ℓ^1` coefficient norm on
`polyDegLe q d`. -/
theorem norm_equiv_polyDegLe (q d : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p : Poly (Fin q), p.totalDegree ≤ d →
        c₁ * (∑ ab ∈ Catlin.Standard.Calculus.biMidxLe q d, ‖Poly.zcoeff p ab.1 ab.2‖) ≤
          sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) ∧
        sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) ≤
          c₂ * (∑ ab ∈ Catlin.Standard.Calculus.biMidxLe q d, ‖Poly.zcoeff p ab.1 ab.2‖) := by
  have h_each : ∀ ab : (Fin q → ℕ) × (Fin q → ℕ),
      ∃ C : ℝ, 0 < C ∧ ∀ p : Poly (Fin q), p.totalDegree ≤ d →
        ‖Poly.zcoeff p ab.1 ab.2‖ ≤
          C * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) := fun ab => by
    let L : polyDegLe q d →ₗ[ℂ] ℂ :=
      (MvPolynomial.lcoeff ℂ (Poly.biIdx ab.1 ab.2)).comp (polyDegLe q d).subtype
    obtain ⟨C, hC, hbound⟩ := exists_linear_bound_by_sSup_ball_one q d L
    exact ⟨C, hC, fun p hp => hbound p hp⟩
  choose C_ab hC_ab_pos hC_ab_le using h_each
  let S_idx := Catlin.Standard.Calculus.biMidxLe q d
  let M : ℝ := (∑ ab ∈ S_idx, C_ab ab) + 1
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ ab ∈ S_idx, C_ab ab :=
      Finset.sum_nonneg fun ab _ => (hC_ab_pos ab).le
    linarith
  refine ⟨M⁻¹, 1, inv_pos.mpr hM_pos, zero_lt_one, fun p hp => ⟨?_, ?_⟩⟩
  · let S_val : ℝ := ∑ ab ∈ S_idx, ‖Poly.zcoeff p ab.1 ab.2‖
    let B_val : ℝ := sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1)
    have hsum : S_val ≤ M * B_val := by
      calc S_val
          ≤ ∑ ab ∈ S_idx, C_ab ab * B_val :=
            Finset.sum_le_sum fun ab _ => hC_ab_le ab p hp
        _ = (∑ ab ∈ S_idx, C_ab ab) * B_val := by rw [Finset.sum_mul]
        _ ≤ M * B_val :=
            mul_le_mul_of_nonneg_right (by dsimp [M]; linarith)
              (sSup_norm_toFn_ball_nonneg p zero_lt_one)
    calc M⁻¹ * S_val ≤ M⁻¹ * (M * B_val) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM_pos.le)
      _ = B_val := inv_mul_cancel_left₀ hM_pos.ne' B_val
  · rw [one_mul]
    refine sSup_norm_toFn_ball_le_of_forall p zero_lt_one fun x hx => ?_
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [toFn_eq_sum_biMidxLe hp x]
    refine (norm_sum_le S_idx _).trans (Finset.sum_le_sum fun ab _ => ?_)
    rw [norm_mul, norm_mul, norm_prod, norm_prod]
    have hx_coord : ∀ i : Fin q, ‖x i‖ ≤ 1 := fun i =>
      (norm_coord_le_norm x i).trans hx.le
    have hp1 : ∏ i : Fin q, ‖x i ^ ab.1 i‖ ≤ 1 :=
      prod_real_le_one Finset.univ (fun i => ‖x i ^ ab.1 i‖) (fun _ _ => norm_nonneg _)
        fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx_coord i)
    have hp2 : ∏ i : Fin q, ‖conj (x i) ^ ab.2 i‖ ≤ 1 :=
      prod_real_le_one Finset.univ (fun i => ‖conj (x i) ^ ab.2 i‖) (fun _ _ => norm_nonneg _)
        fun i _ => by rw [norm_pow, RCLike.norm_conj]; exact pow_le_one₀ (norm_nonneg _) (hx_coord i)
    have hp1_nn : 0 ≤ ∏ i : Fin q, ‖x i ^ ab.1 i‖ :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hp2_nn : 0 ≤ ∏ i : Fin q, ‖conj (x i) ^ ab.2 i‖ :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hprod_le : (∏ i : Fin q, ‖x i ^ ab.1 i‖) * (∏ i : Fin q, ‖conj (x i) ^ ab.2 i‖) ≤ 1 := by
      nlinarith
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le

private theorem bound_term_of_sum_bound {ι : Type*} {s : Finset ι} {f : ι → ℝ} {c B : ℝ}
    (hc : 0 < c) (hf : ∀ x ∈ s, 0 ≤ f x) (hsum : c * (∑ x ∈ s, f x) ≤ B)
    {a : ι} (ha : a ∈ s) :
    f a ≤ c⁻¹ * B := by
  have h1 : f a ≤ ∑ x ∈ s, f x := Finset.single_le_sum hf ha
  calc f a ≤ ∑ x ∈ s, f x := h1
    _ = c⁻¹ * (c * ∑ x ∈ s, f x) := (inv_mul_cancel_left₀ hc.ne' _).symm
    _ ≤ c⁻¹ * B := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le)

private theorem prod_nat_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (M : ℕ)
    (hf : ∀ i ∈ s, f i ≤ M) :
    (∏ i ∈ s, f i) ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Nat.mul_le_mul (hf a (Finset.mem_insert_self a s'))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Uniform coefficient bound on `polyDegLe q d` in terms of `sSup_{B(0, 1)} ‖Poly.toFn p‖`
(valid for ALL multi-indices `α, β : Fin q → ℕ`, since higher coefficients vanish). -/
theorem exists_zcoeff_le_sSup_ball_one (q d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Poly (Fin q)), p.totalDegree ≤ d →
        ∀ α β : Fin q → ℕ,
          ‖Poly.zcoeff p α β‖ ≤
            C * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) := by
  obtain ⟨c₁, _, hc₁, _, hequiv⟩ := norm_equiv_polyDegLe q d
  refine ⟨c₁⁻¹, inv_pos.mpr hc₁, fun p hp α β => ?_⟩
  by_cases hdeg : midxAbs α + midxAbs β ≤ d
  · exact bound_term_of_sum_bound hc₁ (fun _ _ => norm_nonneg _)
      (hequiv p hp).1 (mem_biMidxLe_iff.mpr hdeg)
  · have hlt : p.totalDegree < midxAbs α + midxAbs β :=
      lt_of_le_of_lt hp (Nat.lt_of_not_ge hdeg)
    rw [zcoeff_eq_zero_of_totalDegree_lt hlt, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc₁.le) (sSup_norm_toFn_ball_nonneg p zero_lt_one)

/-- Blueprint `found:compactness-norms`(b) per multi-index `(α, β)`: for every `d, q : ℕ` and
`α, β : Fin q → ℕ`, there is `C > 0` bounding `‖wirt α β (Poly.toFn p) 0‖` by
`C * sSup_{B(0, 1)} ‖Poly.toFn p‖` for all `p ∈ 𝒫_d`. -/
theorem exists_wirt_le_sSup_ball_one (q d : ℕ) (α β : Fin q → ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : Poly (Fin q), p.totalDegree ≤ d →
        ‖wirt α β (Poly.toFn p) 0‖ ≤
          C * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) := by
  obtain ⟨C₀, hC₀, hzcoeff⟩ := exists_zcoeff_le_sSup_ball_one q d
  let F : ℝ := (midxFact α : ℝ) * (midxFact β : ℝ)
  have hF_pos : 0 < F := by
    dsimp [F, midxFact]
    positivity
  refine ⟨C₀ * F, mul_pos hC₀ hF_pos, fun p hp => ?_⟩
  rw [Poly.wirt_toFn_zero, norm_mul, norm_mul]
  have hfa : ‖(midxFact α : ℂ)‖ = (midxFact α : ℝ) := by simp
  have hfb : ‖(midxFact β : ℂ)‖ = (midxFact β : ℝ) := by simp
  rw [hfa, hfb]
  calc ‖Poly.zcoeff p α β‖ * ((midxFact α : ℝ) * (midxFact β : ℝ))
      ≤ (C₀ * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1)) * F :=
        mul_le_mul_of_nonneg_right (hzcoeff p hp α β) hF_pos.le
    _ = (C₀ * F) * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) := by ring

/-- Uniform-in-`(α, β)` Wirtinger bound on `B(0, 1)` for `p.totalDegree ≤ d`: since Wirtinger
derivatives of order `> d` vanish at `0`, a single constant `C > 0` depending only on `(q, d)`
bounds `‖wirt α β (Poly.toFn p) 0‖` for ALL `α, β : Fin q → ℕ`. -/
theorem exists_uniform_wirt_le_sSup_ball_one (q d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : Poly (Fin q), p.totalDegree ≤ d →
        ∀ α β : Fin q → ℕ,
          ‖wirt α β (Poly.toFn p) 0‖ ≤
            C * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) := by
  obtain ⟨C₀, hC₀, hzcoeff⟩ := exists_zcoeff_le_sSup_ball_one q d
  let F_max : ℝ := ((d.factorial : ℝ) ^ q) * ((d.factorial : ℝ) ^ q)
  have hF_max_pos : 0 < F_max := by positivity
  refine ⟨C₀ * F_max, mul_pos hC₀ hF_max_pos, fun p hp α β => ?_⟩
  by_cases hdeg : midxAbs α + midxAbs β ≤ d
  · rw [Poly.wirt_toFn_zero, norm_mul, norm_mul]
    have hfa : ‖(midxFact α : ℂ)‖ = (midxFact α : ℝ) := by simp
    have hfb : ‖(midxFact β : ℂ)‖ = (midxFact β : ℝ) := by simp
    rw [hfa, hfb]
    have hfact_le : ∀ γ : Fin q → ℕ, midxAbs γ ≤ d → (midxFact γ : ℝ) ≤ (d.factorial : ℝ) ^ q := by
      intro γ hγ
      have hnat : midxFact γ ≤ d.factorial ^ q := by
        simpa [midxFact] using prod_nat_le_pow Finset.univ (fun i : Fin q => (γ i).factorial)
          d.factorial fun i _ => Nat.factorial_le
            ((Finset.single_le_sum (fun j _ => Nat.zero_le (γ j)) (Finset.mem_univ i)).trans hγ)
      exact_mod_cast hnat
    have hα_le : (midxFact α : ℝ) ≤ (d.factorial : ℝ) ^ q :=
      hfact_le α ((Nat.le_add_right _ _).trans hdeg)
    have hβ_le : (midxFact β : ℝ) ≤ (d.factorial : ℝ) ^ q :=
      hfact_le β ((Nat.le_add_left _ _).trans hdeg)
    have hprod_le : (midxFact α : ℝ) * (midxFact β : ℝ) ≤ F_max :=
      mul_le_mul hα_le hβ_le (Nat.cast_nonneg _) (by positivity)
    calc ‖Poly.zcoeff p α β‖ * ((midxFact α : ℝ) * (midxFact β : ℝ))
        ≤ (C₀ * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1)) * F_max :=
          mul_le_mul (hzcoeff p hp α β) hprod_le (by positivity)
            (mul_nonneg hC₀.le (sSup_norm_toFn_ball_nonneg p zero_lt_one))
      _ = (C₀ * F_max) * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) := by ring
  · rw [wirt_toFn_zero_of_totalDegree_lt (hp.trans_lt (Nat.lt_of_not_ge hdeg)), norm_zero]
    exact mul_nonneg (mul_pos hC₀ hF_max_pos).le (sSup_norm_toFn_ball_nonneg p zero_lt_one)

/-- Real iterated Fréchet derivative bound at `0` on `polyDegLe q d`: for every `q, d, k : ℕ`,
there is `C > 0` such that `‖iteratedFDeriv ℝ k (Poly.toFn p) 0‖ ≤ C * sSup_{B(0, 1)} ‖Poly.toFn p‖`
for all `p` of total degree `≤ d`. -/
theorem exists_iteratedFDeriv_le_sSup_ball_one (q d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : Poly (Fin q), p.totalDegree ≤ d →
        ‖iteratedFDeriv ℝ k (Poly.toFn p) 0‖ ≤
          C * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) := by
  let L : polyDegLe q d →ₗ[ℂ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Cn q) ℂ :=
    { toFun := fun p => iteratedFDeriv ℝ k (Poly.toFn p.1) 0
      map_add' := fun p₁ p₂ => by
        have hfun : Poly.toFn (p₁ + p₂ : polyDegLe q d).1 = Poly.toFn p₁.1 + Poly.toFn p₂.1 := by
          ext x
          exact Poly.zeval_add p₁.1 p₂.1 _
        rw [hfun]
        exact iteratedFDeriv_add_apply (Poly.contDiff_toFn_real p₁.1).contDiffAt
          (Poly.contDiff_toFn_real p₂.1).contDiffAt
      map_smul' := fun c p => by
        have hfun : Poly.toFn (c • p : polyDegLe q d).1 = c • Poly.toFn p.1 := by
          ext x
          change Poly.zeval (c • p.1) _ = c * Poly.zeval p.1 _
          rw [MvPolynomial.smul_eq_C_mul, Poly.zeval_mul, Poly.zeval_C]
        rw [hfun, RingHom.id_apply]
        exact iteratedFDeriv_const_smul_apply (Poly.contDiff_toFn_real p.1).contDiffAt }
  exact exists_linear_bound_by_sSup_ball_one q d L

/-! #### Formal radial scaling `scalePoly` and rescaled `B(0, ρ)` Wirtinger bounds -/

/-- Formal radial scaling `p_r(y, ȳ) := p(r y, r ȳ)` for real `r : ℝ`. -/
noncomputable def scalePoly {q : ℕ} (r : ℝ) (p : Poly (Fin q)) : Poly (Fin q) :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m * (r : ℂ) ^ (m.sum fun _ k => k))

theorem coeff_scalePoly {q : ℕ} (r : ℝ) (p : Poly (Fin q)) (m : (Fin q ⊕ Fin q) →₀ ℕ) :
    (scalePoly r p).coeff m = p.coeff m * (r : ℂ) ^ (m.sum fun _ k => k) := by
  classical
  simp only [scalePoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm']
    · intro hnot
      exact False.elim (hnot hm)
  · have hp0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hp0, zero_mul, Finset.sum_eq_zero]
    intro m' hm'
    have hne : m' ≠ m := fun h => hm (h ▸ hm')
    simp [hne]

theorem zcoeff_scalePoly {q : ℕ} (r : ℝ) (p : Poly (Fin q)) (α β : Fin q → ℕ) :
    Poly.zcoeff (scalePoly r p) α β =
      Poly.zcoeff p α β * (r : ℂ) ^ (midxAbs α + midxAbs β) := by
  change (scalePoly r p).coeff (Poly.biIdx α β) = p.coeff (Poly.biIdx α β) * _
  rw [coeff_scalePoly, sum_biIdx]

theorem totalDegree_scalePoly_le {q : ℕ} (r : ℝ) (p : Poly (Fin q)) :
    (scalePoly r p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hne : (scalePoly r p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_scalePoly] at hne
  have hp_ne : p.coeff m ≠ 0 := left_ne_zero_of_mul hne
  exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hp_ne)

private theorem finset_prod_pow {ι : Type*} (s : Finset ι) (a : ℂ) (f : ι → ℕ) :
    (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add, ih]

theorem toFn_scalePoly {q : ℕ} (r : ℝ) (p : Poly (Fin q)) (y : Cn q) :
    Poly.toFn (scalePoly r p) y = Poly.toFn p (r • y) := by
  classical
  let vy : Fin q ⊕ Fin q → ℂ := Sum.elim (fun j : Fin q => y j) fun j => conj (y j)
  let vry : Fin q ⊕ Fin q → ℂ :=
    Sum.elim (fun j : Fin q => (r • y) j) fun j => conj ((r • y) j)
  change MvPolynomial.eval vy (scalePoly r p) = MvPolynomial.eval vry p
  simp only [scalePoly, map_sum, MvPolynomial.eval_monomial]
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hterm : ∀ x : Fin q ⊕ Fin q, vry x = (r : ℂ) * vy x := by
    rintro (j | j)
    · simp [vry, vy, PiLp.smul_apply, Complex.real_smul]
    · simp [vry, vy, PiLp.smul_apply, Complex.real_smul]
  have hprod : (∏ i : Fin q ⊕ Fin q, vry i ^ m i) =
      ((r : ℂ) ^ (m.sum fun _ k => k)) * ∏ i : Fin q ⊕ Fin q, vy i ^ m i := by
    simp_rw [hterm, mul_pow]
    rw [Finset.prod_mul_distrib, finset_prod_pow]
    congr 2
    exact (Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)).symm
  rw [hprod]
  ring

/-- Local equality of two functions on an open set `U ⊆ Cn q` implies equality of all their
iterated Wirtinger derivatives `wirt α β` on `U`. -/
theorem wirt_eqOn_of_isOpen {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {f g : Cn q → ℂ} (hfg : Set.EqOn f g U) (α β : Fin q → ℕ) :
    Set.EqOn (wirt α β f) (wirt α β g) U := by
  have hiter : ∀ (D : (Cn q → ℂ) → Cn q → ℂ),
      (∀ {f₁ f₂ : Cn q → ℂ}, Set.EqOn f₁ f₂ U → Set.EqOn (D f₁) (D f₂) U) →
      ∀ (k : ℕ) {f₁ f₂ : Cn q → ℂ}, Set.EqOn f₁ f₂ U → Set.EqOn (D^[k] f₁) (D^[k] f₂) U := by
    intro D hD k
    induction k with
    | zero => intro f₁ f₂ h; exact h
    | succ k ih =>
      intro f₁ f₂ h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hD (ih h)
  have hfold : ∀ (D : Fin q → (Cn q → ℂ) → Cn q → ℂ),
      (∀ j : Fin q, ∀ {f₁ f₂ : Cn q → ℂ}, Set.EqOn f₁ f₂ U → Set.EqOn (D j f₁) (D j f₂) U) →
      ∀ (l : List (Fin q)) (exp : Fin q → ℕ) {f₁ f₂ : Cn q → ℂ},
        Set.EqOn f₁ f₂ U →
        Set.EqOn (l.foldr (fun j h => (D j)^[exp j] h) f₁)
          (l.foldr (fun j h => (D j)^[exp j] h) f₂) U := by
    intro D hD l exp
    induction l with
    | nil => intro f₁ f₂ h; exact h
    | cons a l' ih =>
      intro f₁ f₂ h
      simp only [List.foldr_cons]
      exact hiter (D a) (hD a) (exp a) (ih h)
  have hdz : ∀ j : Fin q, ∀ {f₁ f₂ : Cn q → ℂ},
      Set.EqOn f₁ f₂ U → Set.EqOn (dz j f₁) (dz j f₂) U := fun j _ _ h x hx =>
    dz_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h) j
  have hdzbar : ∀ j : Fin q, ∀ {f₁ f₂ : Cn q → ℂ},
      Set.EqOn f₁ f₂ U → Set.EqOn (dzbar j f₁) (dzbar j f₂) U := fun j _ _ h x hx =>
    dzbar_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h) j
  change Set.EqOn ((List.finRange q).foldr (fun j h => (dz j)^[α j] h) _)
    ((List.finRange q).foldr (fun j h => (dz j)^[α j] h) _) U
  exact hfold dz hdz (List.finRange q) α (hfold dzbar hdzbar (List.finRange q) β hfg)

/-- Germ invariance of `wirt α β` at a point `x₀ : Cn q`. -/
theorem wirt_congr_of_eventuallyEq {q : ℕ} {f g : Cn q → ℂ} {x₀ : Cn q}
    (h : f =ᶠ[𝓝 x₀] g) (α β : Fin q → ℕ) :
    wirt α β f x₀ = wirt α β g x₀ := by
  obtain ⟨U, hsub, hU, hx₀⟩ := mem_nhds_iff.mp h
  exact wirt_eqOn_of_isOpen hU hsub α β hx₀

/-- Rescaled finite-jet bound on `B^q(0, ρ)` (Step 4 of `c87:aux:W6-finite-jet`): for every
`q, d : ℕ`, there is `C > 0` such that for any `ρ > 0`, any `B : ℝ`, any `p : Poly (Fin q)` with
`p.totalDegree ≤ d`, and any `f : Cn q → ℂ` agreeing with `Poly.toFn p` on `Metric.ball 0 ρ` and
satisfying `∀ x ∈ Metric.ball 0 ρ, ‖f x‖ ≤ B`, one has for all `α, β : Fin q → ℕ`:
`ρ ^ (midxAbs α + midxAbs β) * ‖wirt α β f 0‖ ≤ C * B` and
`‖wirt α β f 0‖ ≤ C * B * ρ ^ (- (midxAbs α : ℝ) - (midxAbs β : ℝ))`. -/
theorem exists_wirt_le_on_ball_radius (q d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ρ B : ℝ}, 0 < ρ →
        ∀ (p : Poly (Fin q)), p.totalDegree ≤ d →
          ∀ (f : Cn q → ℂ),
            (∀ x ∈ Metric.ball (0 : Cn q) ρ, f x = Poly.toFn p x) →
            (∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖f x‖ ≤ B) →
            ∀ α β : Fin q → ℕ,
              ρ ^ (midxAbs α + midxAbs β) * ‖wirt α β f 0‖ ≤ C * B ∧
              ‖wirt α β f 0‖ ≤ C * B * ρ ^ (-(midxAbs α : ℝ) - (midxAbs β : ℝ)) := by
  obtain ⟨C, hC, hwirt1⟩ := exists_uniform_wirt_le_sSup_ball_one q d
  refine ⟨C, hC, fun {ρ B} hρ p hp f hfp hfB α β => ?_⟩
  have hwirt_eq : wirt α β f 0 = wirt α β (Poly.toFn p) 0 :=
    wirt_eqOn_of_isOpen Metric.isOpen_ball hfp α β (Metric.mem_ball_self hρ)
  rw [hwirt_eq]
  have hp_scale_deg : (scalePoly ρ p).totalDegree ≤ d :=
    (totalDegree_scalePoly_le ρ p).trans hp
  have hsSup_le : sSup ((fun y => ‖Poly.toFn (scalePoly ρ p) y‖) '' Metric.ball (0 : Cn q) 1) ≤ B := by
    refine sSup_norm_toFn_ball_le_of_forall (scalePoly ρ p) zero_lt_one fun y hy => ?_
    rw [toFn_scalePoly]
    have hry : ρ • y ∈ Metric.ball (0 : Cn q) ρ := by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ hy
    rw [← hfp (ρ • y) hry]
    exact hfB (ρ • y) hry
  have hscale_wirt : wirt α β (Poly.toFn (scalePoly ρ p)) 0 =
      (ρ : ℂ) ^ (midxAbs α + midxAbs β) * wirt α β (Poly.toFn p) 0 := by
    rw [Poly.wirt_toFn_zero, Poly.wirt_toFn_zero, zcoeff_scalePoly]
    ring
  have hnorm_scale : ‖wirt α β (Poly.toFn (scalePoly ρ p)) 0‖ =
      ρ ^ (midxAbs α + midxAbs β) * ‖wirt α β (Poly.toFn p) 0‖ := by
    rw [hscale_wirt, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hmain : ρ ^ (midxAbs α + midxAbs β) * ‖wirt α β (Poly.toFn p) 0‖ ≤ C * B := by
    rw [← hnorm_scale]
    exact (hwirt1 (scalePoly ρ p) hp_scale_deg α β).trans
      (mul_le_mul_of_nonneg_left hsSup_le hC.le)
  refine ⟨hmain, ?_⟩
  have hpow_pos : 0 < ρ ^ (midxAbs α + midxAbs β) := pow_pos hρ _
  have hrpow_eq : (ρ ^ (midxAbs α + midxAbs β))⁻¹ =
      ρ ^ (-(midxAbs α : ℝ) - (midxAbs β : ℝ)) := by
    have hexp : -(midxAbs α : ℝ) - (midxAbs β : ℝ) = -(((midxAbs α + midxAbs β : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hexp, Real.rpow_neg hρ.le, Real.rpow_natCast]
  calc ‖wirt α β (Poly.toFn p) 0‖
      = (ρ ^ (midxAbs α + midxAbs β) * ‖wirt α β (Poly.toFn p) 0‖) *
          (ρ ^ (midxAbs α + midxAbs β))⁻¹ := by
        rw [mul_comm, inv_mul_cancel_left₀ hpow_pos.ne']
    _ ≤ (C * B) * (ρ ^ (midxAbs α + midxAbs β))⁻¹ :=
        mul_le_mul_of_nonneg_right hmain (inv_nonneg.mpr hpow_pos.le)
    _ = C * B * ρ ^ (-(midxAbs α : ℝ) - (midxAbs β : ℝ)) := by
        rw [hrpow_eq]

/-! #### Polynomial composition in `(x, x̄)` with degree bound -/

/-- Formal substitution `Q(P(x, x̄), conj(P(x, x̄)))` of an `n`-tuple `P : Fin n → Poly (Fin q)`
into `Q : Poly (Fin n)` (serving Step 3 of `c87:aux:W6-finite-jet`). -/
noncomputable def compPoly {n q : ℕ} (Q : Poly (Fin n)) (P : Fin n → Poly (Fin q)) :
    Poly (Fin q) :=
  MvPolynomial.eval₂ MvPolynomial.C (Sum.elim P fun i => Poly.conjPoly (P i)) Q

/-- `Poly.toFn (compPoly Q P) x = Poly.toFn Q (Cn.mk fun i => Poly.toFn (P i) x)`. -/
theorem toFn_compPoly {n q : ℕ} (Q : Poly (Fin n)) (P : Fin n → Poly (Fin q)) (x : Cn q) :
    Poly.toFn (compPoly Q P) x = Poly.toFn Q (Cn.mk fun i => Poly.toFn (P i) x) := by
  let v : Fin q ⊕ Fin q → ℂ := Sum.elim (fun j : Fin q => x j) fun j => conj (x j)
  let w : Fin n ⊕ Fin n → ℂ :=
    Sum.elim (fun i : Fin n => Poly.toFn (P i) x) fun i => conj (Poly.toFn (P i) x)
  change MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C _ Q) = MvPolynomial.eval w Q
  rw [MvPolynomial.eval_eval₂]
  have hc : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℂ := by
    ext c
    exact MvPolynomial.eval_C c
  have hf : (fun s : Fin n ⊕ Fin n =>
      MvPolynomial.eval v (Sum.elim P (fun i => Poly.conjPoly (P i)) s)) = w := by
    funext s
    rcases s with i | i
    · rfl
    · exact Poly.toFn_conjPoly (P i) x
  rw [hc, hf]
  rfl

private theorem totalDegree_conjPoly_le {q : ℕ} (p : Poly (Fin q)) :
    (Poly.conjPoly p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hne : (Poly.conjPoly p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  let α : Fin q → ℕ := fun i => m (Sum.inl i)
  let β : Fin q → ℕ := fun i => m (Sum.inr i)
  have hm_eq : Poly.biIdx α β = m := Poly.biIdx_surj m
  rw [← hm_eq] at hne
  change Poly.zcoeff (Poly.conjPoly p) α β ≠ 0 at hne
  rw [Poly.zcoeff_conjPoly] at hne
  have hp_ne : p.coeff (Poly.biIdx β α) ≠ 0 := fun h0 => hne (by
    change conj (p.coeff (Poly.biIdx β α)) = 0
    rw [h0, map_zero])
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hp_ne)
  rw [← hm_eq, sum_biIdx]
  rw [sum_biIdx] at hle
  omega

/-- If `Q.totalDegree ≤ D` and every `(P i).totalDegree ≤ m`, then
`(compPoly Q P).totalDegree ≤ D * m`. -/
theorem totalDegree_compPoly_le {n q D m : ℕ} {Q : Poly (Fin n)} {P : Fin n → Poly (Fin q)}
    (hQ : Q.totalDegree ≤ D) (hP : ∀ i : Fin n, (P i).totalDegree ≤ m) :
    (compPoly Q P).totalDegree ≤ D * m := by
  classical
  have hvar : ∀ s : Fin n ⊕ Fin n,
      (Sum.elim P (fun i => Poly.conjPoly (P i)) s).totalDegree ≤ m := by
    rintro (i | i)
    · exact hP i
    · exact (totalDegree_conjPoly_le (P i)).trans (hP i)
  dsimp [compPoly, MvPolynomial.eval₂]
  rw [Finsupp.sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hsum : ∑ s ∈ d.support,
      ((Sum.elim P (fun i => Poly.conjPoly (P i)) s) ^ d s).totalDegree ≤
        ∑ s ∈ d.support, d s * m := by
    refine Finset.sum_le_sum fun s _ => ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    exact Nat.mul_le_mul_left (d s) (hvar s)
  refine hsum.trans ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right m ((MvPolynomial.le_totalDegree hd).trans hQ)

end PolynomialNorms

end Catlin.Standard.Algebra
