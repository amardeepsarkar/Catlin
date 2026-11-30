import Catlin.C87.W5a.FrameCoeff
import Catlin.C87.W5a.Forms

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- Generic counting identity for a functional `G` of scalar functions that vanishes at `0` and
depends only on pointwise norms. -/
private theorem countingLemma_aux {n q : ℕ} (G : (Cn n → ℂ) → ℝ) (hG0 : G 0 = 0)
    (hG : ∀ f h : Cn n → ℂ, (∀ z, ‖f z‖ = ‖h z‖) → G f = G h)
    (c : Cn n → MultiIdx n q → ℂ) :
    (∑ K : MultiIdx n (q - 1), ∑ j : Fin n, G (fun z => prependCoeff (c z) j K)) =
      (q : ℝ) * ∑ J : MultiIdx n q, G (fun z => c z J) := by
  cases q with
  | zero =>
    simp only [prependCoeff_zero, Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun j _ => by
      have : (fun z => (0 : ℂ)) = (0 : Cn n → ℂ) := rfl
      rw [this, hG0]
  | succ r =>
    have h1 : ∀ (K : MultiIdx n r) (j : Fin n),
        G (fun z => prependCoeff (q := r + 1) (c z) j K) =
          if hj : j ∉ K.1 then G (fun z => c z (MultiIdx.insert j K hj)) else 0 := by
      intro K j
      by_cases hj : j ∈ K.1
      · simp only [hj, not_true_eq_false, ↓reduceDIte]
        rw [← hG0]
        exact hG _ _ fun z => by simp [prependCoeff_succ, hj]
      · simp only [hj, not_false_eq_true, ↓reduceDIte]
        exact hG _ _ fun z => by
          rw [prependCoeff_succ, norm_formCoeffExt]
          simp [hj]
    show (∑ K : MultiIdx n r, ∑ j : Fin n, G (fun z => prependCoeff (q := r + 1) (c z) j K)) =
      ((r + 1 : ℕ) : ℝ) * ∑ J : MultiIdx n (r + 1), G (fun z => c z J)
    simp only [h1]
    rw [← MultiIdx.sum_mem_eq_sum_insert (fun _ J => G (fun z => c z J)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_const, J.2, nsmul_eq_mul]

/-- [pde:lem:W5-counting] Pointwise and `L²` / weighted `L²_φ` multi-index counting identity `∑'_{I,K} ∑_{j=1}^n |F_{I, jK}|^2 = q ∑'_{I,J} |F_{I, J}|^2` for `(p,q)`-forms. -/
theorem countingLemma {n p q : ℕ} :
    (∀ (L : Fin n → Cn n) (f : FormFiber n p q),
      (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
        ‖framePrependBar L f I j K‖ ^ 2) =
        (q : ℝ) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          ‖FormFiber.coeff (frameCoeff L f) I J‖ ^ 2) ∧
    (∀ (S : Setting n) (L : Fin n → VField n) (F : PQForm n p q),
      (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
        S.scalarNormSq (formFrameCoeffPrependBar L F I j K)) =
        (q : ℝ) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          S.scalarNormSq (formFrameCoeffIJ L F I J) ∧
      ∀ φ : Cn n → ℝ,
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
          S.scalarWeightedNormSq φ (formFrameCoeffPrependBar L F I j K)) =
          (q : ℝ) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            S.scalarWeightedNormSq φ (formFrameCoeffIJ L F I J)) := by
  -- Step 1: terms with `j ∈ K` vanish; `(j, K) ↦ insert j K` hits each `J` exactly `q` times,
  -- and `|F_{I, jK}| = |F_{I, J}|` (antisymmetry).
  refine ⟨fun L f => ?_, fun S L F => ⟨?_, fun φ => ?_⟩⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    exact sum_norm_sq_prependCoeff (FormFiber.coeff (frameCoeff L f) I)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    refine countingLemma_aux S.scalarNormSq (by simp [Setting.scalarNormSq]) (fun f h hfh => ?_)
      (fun z J => FormFiber.coeff (formFrameCoeff L F z) I J)
    unfold Setting.scalarNormSq
    simp only [hfh]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    refine countingLemma_aux (S.scalarWeightedNormSq φ) (by simp [Setting.scalarWeightedNormSq])
      (fun f h hfh => ?_) (fun z J => FormFiber.coeff (formFrameCoeff L F z) I J)
    unfold Setting.scalarWeightedNormSq
    simp only [hfh]

end Catlin.C87
