import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Hermitian
import Catlin.Standard.Algebra.MatrixSqrt

/-!
# Matrix square root (`found:matrix-sqrt`)

Foundational result `found:matrix-sqrt` (Chapter W6): on the open cone of positive definite
Hermitian `d × d` complex matrices, the positive square root `P ↦ P^{1/2}` (`matrixPosSqrt`) is
continuous, indeed real-analytic (`AnalyticOnNhd ℝ`), maps positive definite matrices to positive
definite matrices, is the unique positive semidefinite square root, and satisfies
`(P^{1/2})ᴴ * P^{1/2} = P`.

Proved in full (`0 sorry`, `0` custom axioms) in `Catlin.Standard.Algebra.MatrixSqrt` from
Mathlib's non-unital continuous functional calculus (`CFC.sqrt`, `CFC.continuousOn_sqrt`) together
with the real-analytic inverse function theorem (`OpenPartialHomeomorph.analyticAt_symm'`) for the
Jordan squaring map `X ↦ X²` on the real Banach subspace of Hermitian matrices.

Also provides norm-free entrywise `ContinuousOn`, `ContDiffOn ℝ k`, and `AnalyticOnNhd ℝ`
composition lemmas, plus sesquilinear, `Cn d` norm-squared, and compact positive-shift
decomposition corollaries directly serving `Catlin.C87.W6.decomp` (`c87:aux:W6-decomp`).
-/

set_option autoImplicit false

open Catlin Catlin.Standard.Algebra
open scoped ComplexOrder ComplexConjugate ContDiff Matrix Topology

namespace Catlin.Cited

export Catlin.Standard.Algebra (matrixPosSqrt HermitianMatSub HermitianMat matrixPosSqrtHerm)

open scoped Matrix.Norms.L2Operator in
/-- [found:matrix-sqrt] Matrix square root:
(1) in the real Banach space `HermitianMat d` of `d × d` Hermitian complex matrices, the positive
    definite matrices `{P : HermitianMat d | (P : Matrix (Fin d) (Fin d) ℂ).PosDef}` form an open
    set;
(2) for every positive definite `P : Matrix (Fin d) (Fin d) ℂ`, its positive square root
    `matrixPosSqrt P` (`= CFC.sqrt P`) is positive definite (`(matrixPosSqrt P).PosDef`), satisfies
    `(matrixPosSqrt P)ᴴ * matrixPosSqrt P = P` and `matrixPosSqrt P * matrixPosSqrt P = P`, and is
    the unique positive semidefinite matrix `Q` satisfying `Qᴴ * Q = P`;
(3) `P ↦ matrixPosSqrt P` is continuous on `{P : Matrix (Fin d) (Fin d) ℂ | P.PosDef}` (and on
    `{P | P.PosSemidef}`), and real-analytic (`AnalyticOnNhd ℝ`) on the open cone
    `{P : HermitianMat d | (P : Matrix (Fin d) (Fin d) ℂ).PosDef}` of positive definite Hermitian
    `d × d` matrices.
Reference: Horn–Johnson, *Matrix Analysis* (2nd ed.), Theorem 7.2.6; Bhatia, *Matrix Analysis*,
§V.1 & Problem V.4.11. -/
theorem matrixSqrt (d : ℕ) :
    IsOpen {P : HermitianMat d | (P : Matrix (Fin d) (Fin d) ℂ).PosDef} ∧
    (∀ P : Matrix (Fin d) (Fin d) ℂ, P.PosDef →
      (matrixPosSqrt P).PosDef ∧
      (matrixPosSqrt P)ᴴ * matrixPosSqrt P = P ∧
      matrixPosSqrt P * matrixPosSqrt P = P ∧
      ∀ Q : Matrix (Fin d) (Fin d) ℂ, Q.PosSemidef → Qᴴ * Q = P →
        Q = matrixPosSqrt P) ∧
    ContinuousOn (matrixPosSqrt (ι := Fin d)) {P : Matrix (Fin d) (Fin d) ℂ | P.PosDef} ∧
    AnalyticOnNhd ℝ (matrixPosSqrtHerm (ι := Fin d))
      {P : HermitianMat d | (P : Matrix (Fin d) (Fin d) ℂ).PosDef} :=
  ⟨isOpen_posDef_hermitianMat d,
    fun _ hP => ⟨matrixPosSqrt_posDef hP,
      conjTranspose_matrixPosSqrt_mul_self hP.posSemidef,
      matrixPosSqrt_mul_self hP.posSemidef,
      fun _ hQ hsq => matrixPosSqrt_unique_conjTranspose hQ hsq⟩,
    continuousOn_matrixPosSqrt_posDef,
    analyticOnNhd_matrixPosSqrt_hermitianMat d⟩

/-! ### Companion projections and downstream helpers (for `Catlin.C87.W6.decomp` and general use) -/

/-- Openness of the positive definite cone inside the subtype `{M : Matrix ι ι ℂ // M.IsHermitian}`
of Hermitian matrices (without any norm typeclasses). -/
theorem matrixSqrt_isOpen_hermitianSubtype {ι : Type*} [Fintype ι] :
    IsOpen {P : {M : Matrix ι ι ℂ // M.IsHermitian} | P.1.PosDef} :=
  isOpen_posDef_hermitianSubtype

/-- Positive definiteness of `matrixPosSqrt P` when `P.PosDef`. -/
theorem matrixSqrt_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosDef) :
    (matrixPosSqrt P).PosDef :=
  matrixPosSqrt_posDef hP

/-- Positive semidefiniteness of `matrixPosSqrt P` for every `P`. -/
theorem matrixSqrt_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) :
    (matrixPosSqrt P).PosSemidef :=
  matrixPosSqrt_posSemidef P

/-- Hermitian symmetry `(matrixPosSqrt P)ᴴ = matrixPosSqrt P`. -/
theorem matrixSqrt_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) :
    (matrixPosSqrt P).IsHermitian :=
  matrixPosSqrt_isHermitian P

/-- `(P^{1/2})ᴴ * P^{1/2} = P` for positive semidefinite `P`. -/
theorem matrixSqrt_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    (matrixPosSqrt P)ᴴ * matrixPosSqrt P = P :=
  conjTranspose_matrixPosSqrt_mul_self hP

/-- `P^{1/2} * P^{1/2} = P` for positive semidefinite `P`. -/
theorem matrixSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    matrixPosSqrt P * matrixPosSqrt P = P :=
  matrixPosSqrt_mul_self hP

/-- Uniqueness of the positive semidefinite square root (`Qᴴ * Q = P` form). -/
theorem matrixSqrt_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) (hsq : Qᴴ * Q = P) :
    Q = matrixPosSqrt P :=
  matrixPosSqrt_unique_conjTranspose hQ hsq

/-- Continuity of `matrixPosSqrt` on `{P : Matrix ι ι ℂ | P.PosDef}`. -/
theorem matrixSqrt_continuousOn_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContinuousOn (matrixPosSqrt (ι := ι)) {P : Matrix ι ι ℂ | P.PosDef} :=
  continuousOn_matrixPosSqrt_posDef

/-- Continuity of `matrixPosSqrt` on the full positive semidefinite cone
`{P : Matrix ι ι ℂ | P.PosSemidef}`. -/
theorem matrixSqrt_continuousOn_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContinuousOn (matrixPosSqrt (ι := ι)) {P : Matrix ι ι ℂ | P.PosSemidef} :=
  continuousOn_matrixPosSqrt_posSemidef

/-- Entrywise continuity of `x ↦ matrixPosSqrt (M x) i j` for any positive semidefinite,
entrywise continuous family `M` on `s`. -/
theorem matrixSqrt_continuousOn_entry {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] {s : Set X} {M : X → Matrix ι ι ℂ}
    (hM_psd : ∀ x ∈ s, (M x).PosSemidef)
    (hM_cont : ∀ i j : ι, ContinuousOn (fun x => M x i j) s) (i j : ι) :
    ContinuousOn (fun x => matrixPosSqrt (M x) i j) s :=
  continuousOn_matrixPosSqrt_entry hM_psd hM_cont i j

/-- Norm-free entrywise real-analyticity (`AnalyticOnNhd ℝ`) of `x ↦ matrixPosSqrt (P x) i j` on
an open subset `U` of any real normed space `E`. -/
theorem matrixSqrt_analyticOnNhd_entry {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {U : Set E} (hU : IsOpen U) {P : E → Matrix ι ι ℂ}
    (hP_pos : ∀ x ∈ U, (P x).PosDef)
    (hP_ana : ∀ i j : ι, AnalyticOnNhd ℝ (fun x => P x i j) U) (i j : ι) :
    AnalyticOnNhd ℝ (fun x => matrixPosSqrt (P x) i j) U :=
  analyticOnNhd_matrixPosSqrt_entry hU hP_pos hP_ana i j

/-- Norm-free entrywise `C^k` smoothness (`ContDiffOn ℝ k`, including `k = ∞` and `k = ω`) of
`x ↦ matrixPosSqrt (P x) i j` on any subset `U` of a real normed space `E`. -/
theorem matrixSqrt_contDiffOn_entry {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞} {U : Set E} {P : E → Matrix ι ι ℂ}
    (hP_pos : ∀ x ∈ U, (P x).PosDef)
    (hP_smooth : ∀ i j : ι, ContDiffOn ℝ k (fun x => P x i j) U) (i j : ι) :
    ContDiffOn ℝ k (fun x => matrixPosSqrt (P x) i j) U :=
  contDiffOn_matrixPosSqrt_entry hP_pos hP_smooth i j

/-- Sesquilinear / Hermitian inner-product identity for `matrixPosSqrt`:
`∑ j, (P^{1/2} u)_j * conj((P^{1/2} v)_j) = ∑ j, ∑ k, P_{jk} u_k conj(v_j)` when `P.PosSemidef`. -/
theorem matrixSqrt_hermInner_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (u v : ι → ℂ) :
    (∑ j : ι, (matrixPosSqrt P *ᵥ u) j * conj ((matrixPosSqrt P *ᵥ v) j)) =
      ∑ j : ι, ∑ k : ι, P j k * u k * conj (v j) :=
  matrixPosSqrt_hermInner_mulVec hP u v

/-- `Cn d` norm-squared identity for `matrixPosSqrt`:
`((‖Cn.mk (P^{1/2} *ᵥ v)‖ ^ 2 : ℝ) : ℂ) = ∑ j, ∑ k, P_{jk} v_k conj(v_j)` when `P.PosSemidef`. -/
theorem matrixSqrt_cn_norm_sq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosSemidef) (v : Fin d → ℂ) :
    ((‖Cn.mk (matrixPosSqrt P *ᵥ v)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin d, ∑ k : Fin d, P j k * v k * conj (v j) :=
  matrixPosSqrt_cn_norm_sq hP v

/-- Compact positive-shift existence: for any entrywise continuous Hermitian family `M` on a
compact set `K`, there exists `L > 0` such that `M w + (L : ℂ) • 1` is positive definite for all
`w ∈ K`. -/
theorem matrixSqrt_exists_pos_shift_posDef {α ι : Type*} [TopologicalSpace α]
    [Fintype ι] [DecidableEq ι] {K : Set α} (hK : IsCompact K)
    {M : α → Matrix ι ι ℂ} (hM_herm : ∀ w ∈ K, (M w).IsHermitian)
    (hM_cont : ∀ i j : ι, ContinuousOn (fun w => M w i j) K) :
    ∃ L : ℝ, 0 < L ∧ ∀ w ∈ K, (M w + (L : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
  exists_pos_shift_posDef_of_isCompact hK hM_herm hM_cont

/-- Shifted difference-of-squares decomposition on a compact set `K`, packaged directly for
`Catlin.C87.W6.decomp` (`c87:aux:W6-decomp`, Steps 3, 4, and 7). -/
theorem matrixSqrt_exists_pos_shift_decomp {α : Type*} [TopologicalSpace α]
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
            ∑ j : Fin d, ∑ k : Fin d, M w j k * v k * conj (v j)) :=
  exists_pos_shift_matrixPosSqrt_decomp hK hM_herm hM_cont

end Catlin.Cited
