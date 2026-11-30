import Mathlib
import Catlin.Core.Basic
import Catlin.Cited.Hermitian

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin

namespace Catlin.C84.W2

private theorem norm_add_sq_coe (a b : ℂ) :
    ((‖a + b‖ ^ 2 : ℝ) : ℂ) =
      ((‖a‖ ^ 2 + 2 * (a * conj b).re : ℝ) : ℂ) + b * conj b := by
  apply Complex.ext
  · simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

private theorem matrix_eq_zero_of_rank_eq_zero {r : ℕ} {D : Matrix (Fin r) (Fin r) ℂ}
    (hD : D.rank = 0) : D = 0 := by
  have hrange : LinearMap.range D.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hD
  ext k l
  have hmem : D.mulVecLin (Pi.single l 1) ∈ LinearMap.range D.mulVecLin := ⟨Pi.single l 1, rfl⟩
  rw [hrange, Submodule.mem_bot] at hmem
  have hk := congrFun hmem k
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hk

private theorem block_schur_rank {p r : ℕ}
    (X : Matrix (Fin p) (Fin r) ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) X X.conjTranspose Y).rank =
      p + (Y - X.conjTranspose * X).rank := by
  set M := Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) X X.conjTranspose Y
  set D := Y - X.conjTranspose * X
  set B := Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) (0 : Matrix (Fin p) (Fin r) ℂ)
    (0 : Matrix (Fin r) (Fin p) ℂ) D
  let L := Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) (0 : Matrix (Fin p) (Fin r) ℂ)
    (-X.conjTranspose) (1 : Matrix (Fin r) (Fin r) ℂ)
  let Linv := Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) (0 : Matrix (Fin p) (Fin r) ℂ)
    X.conjTranspose (1 : Matrix (Fin r) (Fin r) ℂ)
  let R := Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) (-X)
    (0 : Matrix (Fin r) (Fin p) ℂ) (1 : Matrix (Fin r) (Fin r) ℂ)
  let Rinv := Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) X
    (0 : Matrix (Fin r) (Fin p) ℂ) (1 : Matrix (Fin r) (Fin r) ℂ)
  have hLMR : L * M * R = B := by
    simp [L, M, R, B, D, Matrix.fromBlocks_multiply, sub_eq_add_neg, add_comm]
  have hLinvL : Linv * L = 1 := by
    simp [Linv, L, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hRRinv : R * Rinv = 1 := by
    simp [R, Rinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hMB : Linv * B * Rinv = M := by
    calc
      Linv * B * Rinv = Linv * (L * M * R) * Rinv := by rw [hLMR]
      _ = (Linv * L) * M * (R * Rinv) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hLinvL, hRRinv, Matrix.one_mul, Matrix.mul_one]
  have hrank_eq : M.rank = B.rank := by
    apply le_antisymm
    · calc
        M.rank = (Linv * B * Rinv).rank := by rw [hMB]
        _ ≤ (Linv * B).rank := Matrix.rank_mul_le_left _ _
        _ ≤ B.rank := Matrix.rank_mul_le_right _ _
    · calc
        B.rank = (L * M * R).rank := by rw [hLMR]
        _ ≤ (L * M).rank := Matrix.rank_mul_le_left _ _
        _ ≤ M.rank := Matrix.rank_mul_le_right _ _
  rw [hrank_eq, Catlin.Standard.Algebra.rank_fromBlocks_diag, Matrix.rank_one, Fintype.card_fin]

/-- [c84:aux:W2-schur] If the Hermitian form
`h(z', z'') = ∑_{j=1}^p |z'_j|² + 2 Re ∑_{j,k} X_{jk} z'_j z̄''_k + ∑_{k,l} Y_{kl} z''_k z̄''_l`
(`Y` Hermitian) on `ℂᵖ × ℂʳ` is positive semidefinite and has rank `p`, then
`Y_{kl} = ∑_j X̄_{jk} X_{jl}` and `h(z', z'') = ∑_{j=1}^p |z'_j + ∑_k X̄_{jk} z''_k|²`. -/
theorem schurRank {p r : ℕ}
    (X : Matrix (Fin p) (Fin r) ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (hY : Y.IsHermitian) :
    let h : Cn p → Cn r → ℂ := fun z' z'' =>
      ((∑ j : Fin p, ‖z' j‖ ^ 2 +
        2 * (∑ j : Fin p, ∑ k : Fin r, X j k * z' j * conj (z'' k)).re : ℝ) : ℂ) +
      ∑ k : Fin r, ∑ l : Fin r, Y k l * z'' k * conj (z'' l)
    (∀ (z' : Cn p) (z'' : Cn r), 0 ≤ (h z' z'').re) →
    (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) X X.conjTranspose Y).rank = p →
    (∀ k l : Fin r, Y k l = ∑ j : Fin p, conj (X j k) * X j l) ∧
    (∀ (z' : Cn p) (z'' : Cn r),
      h z' z'' =
        ((∑ j : Fin p, ‖z' j + ∑ k : Fin r, conj (X j k) * z'' k‖ ^ 2 : ℝ) : ℂ)) := by
  intro h hpos hrank
  let D : Matrix (Fin r) (Fin r) ℂ := Y - X.conjTranspose * X
  have step1 : ∀ (z' : Cn p) (z'' : Cn r),
      ((∑ j : Fin p, ‖z' j + ∑ k : Fin r, conj (X j k) * z'' k‖ ^ 2 : ℝ) : ℂ) =
        ((∑ j : Fin p, ‖z' j‖ ^ 2 +
          2 * (∑ j : Fin p, ∑ k : Fin r, X j k * z' j * conj (z'' k)).re : ℝ) : ℂ) +
        ∑ k : Fin r, ∑ l : Fin r, (∑ j : Fin p, conj (X j k) * X j l) * z'' k * conj (z'' l) := by
    intro z' z''
    have hterm : ∀ j : Fin p,
        ((‖z' j + ∑ k : Fin r, conj (X j k) * z'' k‖ ^ 2 : ℝ) : ℂ) =
          ((‖z' j‖ ^ 2 + 2 * (∑ k : Fin r, X j k * z' j * conj (z'' k)).re : ℝ) : ℂ) +
          ∑ k : Fin r, ∑ l : Fin r, (conj (X j k) * X j l) * z'' k * conj (z'' l) := by
      intro j
      rw [norm_add_sq_coe]
      have hconj : conj (∑ l : Fin r, conj (X j l) * z'' l) =
          ∑ l : Fin r, X j l * conj (z'' l) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, Complex.conj_conj]
      have hcross : z' j * conj (∑ k : Fin r, conj (X j k) * z'' k) =
          ∑ k : Fin r, X j k * z' j * conj (z'' k) := by
        rw [hconj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      congr 1
      · rw [hcross]
      · rw [hconj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
    congr 1
    · rw [← Complex.ofReal_sum]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.re_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Finset.sum_mul]
  have step2 : ∀ (z' : Cn p) (z'' : Cn r),
      h z' z'' =
        ((∑ j : Fin p, ‖z' j + ∑ k : Fin r, conj (X j k) * z'' k‖ ^ 2 : ℝ) : ℂ) +
        ∑ k : Fin r, ∑ l : Fin r, D k l * z'' k * conj (z'' l) := by
    intro z' z''
    dsimp only [h]
    rw [step1 z' z'', add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hDkl : D k l = Y k l - ∑ j : Fin p, conj (X j k) * X j l := by
      simp [D, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hDkl]
    ring
  have step3 : D.IsHermitian ∧
      ∀ z'' : Cn r, 0 ≤ (∑ k : Fin r, ∑ l : Fin r, D k l * z'' k * conj (z'' l)).re := by
    refine ⟨hY.sub (Matrix.isHermitian_conjTranspose_mul_self X), fun z'' => ?_⟩
    let z' : Cn p := Cn.mk (fun j => -∑ k : Fin r, conj (X j k) * z'' k)
    have hz := step2 z' z''
    have hsq : (∑ j : Fin p, ‖z' j + ∑ k : Fin r, conj (X j k) * z'' k‖ ^ 2 : ℝ) = 0 := by
      simp [z']
    rw [hsq, Complex.ofReal_zero, zero_add] at hz
    rw [← hz]
    exact hpos z' z''
  have step4 : D = 0 := by
    have _ := step3
    have hrankD : D.rank = 0 := by
      have hbr : (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) X X.conjTranspose Y).rank =
          p + D.rank := block_schur_rank X Y
      rw [hrank] at hbr
      omega
    exact matrix_eq_zero_of_rank_eq_zero hrankD
  refine ⟨fun k l => ?_, fun z' z'' => ?_⟩
  · have hD0 : D k l = 0 := by rw [step4, Matrix.zero_apply]
    have hDkl : D k l = Y k l - ∑ j : Fin p, conj (X j k) * X j l := by
      simp [D, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hDkl] at hD0
    exact sub_eq_zero.mp hD0
  · rw [step2 z' z'', step4]
    simp

end Catlin.C84.W2
