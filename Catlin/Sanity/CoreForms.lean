import Mathlib
import Catlin.Core.Forms
import Catlin.Core.Wirtinger
import Catlin.Sanity.Core

/-!
# Catlin.Sanity.CoreForms

Non-vacuity and sign-verification examples for `Catlin/Core/Forms.lean`,
concentrating on `n = 2`, `q = 1` (and `q = 2`), and both `p = 0` and `p = 1` so that any sign,
Koszul `(-1)^p` factor, argument-order reversal, repeated-index bug, or `0 - 1 = 0` `ℕ`-subtraction
bug would make at least one theorem false.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Sanity

open Catlin

/-! ## 1. Concrete multi-indices in dimension `n = 2` and `(B1)`, `(B3)` -/

/-- The unique empty multi-index in `ℂ²` (`q = 0`). -/
def idx2_empty : MultiIdx 2 0 := default

/-- Increasing `1`-multi-index `{0}` (`z_1` / `z̄_1`) in `ℂ²`. -/
def idx2_0 : MultiIdx 2 1 := ⟨{0}, rfl⟩

/-- Increasing `1`-multi-index `{1}` (`z_2` / `z̄_2`) in `ℂ²`. -/
def idx2_1 : MultiIdx 2 1 := ⟨{1}, rfl⟩

/-- Increasing `2`-multi-index `{0, 1}` (`z_1 ∧ z_2` / `z̄_1 ∧ z̄_2`) in `ℂ²`. -/
def idx2_01 : MultiIdx 2 2 := ⟨{0, 1}, by decide⟩

theorem idx2_0_ne_idx2_1 : idx2_0 ≠ idx2_1 := by
  intro h
  have hmem : (0 : Fin 2) ∈ idx2_1.1 := h ▸ Finset.mem_singleton_self 0
  simp [idx2_1] at hmem

/-- `(B1)` cardinalities in `ℂ²`: `1, 2, 1, 0`. -/
example : Fintype.card (MultiIdx 2 0) = 1 ∧
    Fintype.card (MultiIdx 2 1) = 2 ∧
    Fintype.card (MultiIdx 2 2) = 1 ∧
    Fintype.card (MultiIdx 2 3) = 0 := by
  simp

/-- `(B1)` complement count at `n = 2, q = 1`: `idx2_0` has `1` element in and `1` element out. -/
example : (Finset.univ.filter (· ∈ idx2_0.1)).card = 1 ∧
    (Finset.univ.filter (· ∉ idx2_0.1)).card = 1 :=
  ⟨idx2_0.card_filter_mem, idx2_0.card_filter_notMem⟩

/-- `(B3)` out-of-range vanishing: any `(p, 3)`-form on `ℂ²` is identically `0`. -/
example (p : ℕ) (u : PQForm 2 p 3) : u = 0 :=
  PQForm.eq_zero_of_lt_right (by omega) u

/-! ## 2. Wedge signs and `(B2)` normal-index sign (`n = 2`) -/

/-- `dz̄_0 ∧ dz̄_1 = + dz̄_{0,1}`, whereas `dz̄_1 ∧ dz̄_0 = - dz̄_{0,1}` (distinguishes `0 < 1` from
`1 > 0`). -/
theorem wedgeSign_n2_examples :
    wedgeSign idx2_1.1 0 = 1 ∧ wedgeSign idx2_0.1 1 = -1 := by
  have h0 : idx2_1.1.filter (· < (0 : Fin 2)) = ∅ := by decide
  have h1 : idx2_0.1.filter (· < (1 : Fin 2)) = {0} := by decide
  refine ⟨?_, ?_⟩
  · rw [wedgeSign_def, h0]; simp
  · rw [wedgeSign_def, h1]; simp

/-- `(B2)` normal-index sign at `n = 2, q = 1` (`|L| = 2`, normal index `1 : Fin 2`):
`sgn(1, {0, 1} \ {1}) = (-1)^1 = -1`. -/
example : wedgeSign (idx2_01.1.erase 1) 1 = -1 := by
  have hmem : (1 : Fin 2) ∈ idx2_01.1 := by decide
  simpa using idx2_01.wedgeSign_last_mem (by omega) hmem

/-! ## 3. Non-vacuity and Koszul `(-1)^p` sign check (`n = 2, q = 1`, both `p = 0` and `p = 1`) -/

/-- Local classical `∂̄` operator on `PQForm n p q` used to test the Koszul `(-1)^p` sign and
`wedgeSign` conventions (`c87:def:W5-dbar`). -/
noncomputable def sampleDbar {n p q : ℕ} (u : PQForm n p q) : PQForm n p (q + 1) :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z

/-- Helper: `∂z̄_j / ∂z̄_k = δ_{jk}` on `ℂⁿ`. -/
theorem dzbar_conj_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar k (fun w : Cn n => conj (w j)) z = if j = k then 1 else 0 := by
  rw [← conj_dz, dz_coord]
  by_cases h : j = k <;> simp [h]

/-- **`n = 2, q = 1, p = 0` (`∂̄` check):**
For the `(0,1)`-form `u = z̄_0 dz̄_1` on `ℂ²`, `∂̄ u = dz̄_0 ∧ dz̄_1` has `(∅, {0,1})`-coefficient
`+1`, whereas for `v = z̄_1 dz̄_0`, `∂̄ v = dz̄_1 ∧ dz̄_0 = - dz̄_0 ∧ dz̄_1` has coefficient `-1`. -/
theorem sampleDbar_n2_p0_q1 (z : Cn 2) :
    let u : PQForm 2 0 1 :=
      PQForm.ofCoeff fun _ J w => if J = idx2_1 then conj (w 0) else 0
    let v : PQForm 2 0 1 :=
      PQForm.ofCoeff fun _ J w => if J = idx2_0 then conj (w 1) else 0
    PQForm.coeff (sampleDbar u) idx2_empty idx2_01 z = 1 ∧
      PQForm.coeff (sampleDbar v) idx2_empty idx2_01 z = -1 := by
  intro u v
  have hattach : idx2_01.1.attach =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hne : (⟨0, by decide⟩ : {k // k ∈ idx2_01.1}) ≠ ⟨1, by decide⟩ := by decide
  have herase0 : MultiIdx.erase idx2_01 0 (by decide) = idx2_1 := by
    apply MultiIdx.ext; decide
  have herase1 : MultiIdx.erase idx2_01 1 (by decide) = idx2_0 := by
    apply MultiIdx.ext; decide
  have hw0 : wedgeSign idx2_01.1 0 = 1 := by
    rw [← wedgeSign_erase_self idx2_01.1 0]
    have he : idx2_01.1.erase 0 = idx2_1.1 := by decide
    rw [he]
    exact wedgeSign_n2_examples.1
  have hw1 : wedgeSign idx2_01.1 1 = -1 := by
    rw [← wedgeSign_erase_self idx2_01.1 1]
    have he : idx2_01.1.erase 1 = idx2_0.1 := by decide
    rw [he]
    exact wedgeSign_n2_examples.2
  have hdz0 : dzbar (1 : Fin 2) (fun _ : Cn 2 => (0 : ℂ)) z = 0 := by
    simp [dzbar, dzbarDir]
  have hdz0' : dzbar (0 : Fin 2) (fun _ : Cn 2 => (0 : ℂ)) z = 0 := by
    simp [dzbar, dzbarDir]
  refine ⟨?_, ?_⟩
  · simp only [sampleDbar, PQForm.coeff_ofCoeff, koszulSign_zero, one_mul, hattach,
      Finset.sum_pair hne, herase0, herase1, u]
    simp only [↓reduceIte, idx2_0_ne_idx2_1, hw0, hw1, dzbar_conj_coord, hdz0]
    norm_num
  · simp only [sampleDbar, PQForm.coeff_ofCoeff, koszulSign_zero, one_mul, hattach,
      Finset.sum_pair hne, herase0, herase1, v]
    simp only [↓reduceIte, idx2_0_ne_idx2_1.symm, hw0, hw1, dzbar_conj_coord, hdz0']
    norm_num

/-- **`n = 2, q = 1, p = 1` (Koszul `(-1)^p` sign check):**
For the `(1,1)`-form `u = z̄_0 dz_0 ∧ dz̄_1` on `ℂ²`, `∂̄ u = dz̄_0 ∧ dz_0 ∧ dz̄_1 = - dz_0 ∧ dz̄_0 ∧ dz̄_1`
has `({0}, {0,1})`-coefficient **`-1`** (flipping sign relative to `p = 0` via `koszulSign 1 = -1`)
and `({1}, {0,1})`-coefficient `0`. -/
theorem sampleDbar_n2_p1_q1 (z : Cn 2) :
    let u : PQForm 2 1 1 :=
      PQForm.ofCoeff fun I J w => if I = idx2_0 ∧ J = idx2_1 then conj (w 0) else 0
    PQForm.coeff (sampleDbar u) idx2_0 idx2_01 z = -1 ∧
      PQForm.coeff (sampleDbar u) idx2_1 idx2_01 z = 0 := by
  intro u
  have hattach : idx2_01.1.attach =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hne : (⟨0, by decide⟩ : {k // k ∈ idx2_01.1}) ≠ ⟨1, by decide⟩ := by decide
  have herase0 : MultiIdx.erase idx2_01 0 (by decide) = idx2_1 := by
    apply MultiIdx.ext; decide
  have herase1 : MultiIdx.erase idx2_01 1 (by decide) = idx2_0 := by
    apply MultiIdx.ext; decide
  have hw0 : wedgeSign idx2_01.1 0 = 1 := by
    rw [← wedgeSign_erase_self idx2_01.1 0]
    have he : idx2_01.1.erase 0 = idx2_1.1 := by decide
    rw [he]
    exact wedgeSign_n2_examples.1
  have hdz0 : dzbar (1 : Fin 2) (fun _ : Cn 2 => (0 : ℂ)) z = 0 := by
    simp [dzbar, dzbarDir]
  have hdz0' : dzbar (0 : Fin 2) (fun _ : Cn 2 => (0 : ℂ)) z = 0 := by
    simp [dzbar, dzbarDir]
  refine ⟨?_, ?_⟩
  · simp only [sampleDbar, PQForm.coeff_ofCoeff, koszulSign_one, hattach,
      Finset.sum_pair hne, herase0, herase1, u]
    simp only [true_and, ↓reduceIte, idx2_0_ne_idx2_1, hw0, dzbar_conj_coord, hdz0]
    norm_num
  · simp only [sampleDbar, PQForm.coeff_ofCoeff, koszulSign_one, hattach,
      Finset.sum_pair hne, herase0, herase1, u]
    simp only [idx2_0_ne_idx2_1.symm, false_and, ↓reduceIte, hdz0, hdz0', mul_zero, add_zero]

/-- **Contraction `(ῑ_j f)_{I, K} = (-1)^p f_{I, jK}` (`pde:lem:car` (1)) at `n = 2, q = 1` for
both `p = 0` and `p = 1`:**
On `dz̄_1` (`p = 0, q = 1`), `(-1)^0 f_{∅, 1∅} = +1` while `f_{∅, 0∅} = 0`;
on `dz_0 ∧ dz̄_1` (`p = 1, q = 1`), `(-1)^1 f_{{0}, 1∅} = -1`. -/
theorem car_contraction_n2_q1_p0_and_p1 :
    let f0 : FormFiber 2 0 1 := FormFiber.ofCoeff fun _ J => if J = idx2_1 then 1 else 0
    let f1 : FormFiber 2 1 1 :=
      FormFiber.ofCoeff fun I J => if I = idx2_0 ∧ J = idx2_1 then 1 else 0
    koszulSign 0 * FormFiber.prependBar f0 idx2_empty 1 idx2_empty = 1 ∧
      koszulSign 0 * FormFiber.prependBar f0 idx2_empty 0 idx2_empty = 0 ∧
      koszulSign 1 * FormFiber.prependBar f1 idx2_0 1 idx2_empty = -1 := by
  intro f0 f1
  have hnot1 : (1 : Fin 2) ∉ idx2_empty.1 := by simp [idx2_empty]
  have hnot0 : (0 : Fin 2) ∉ idx2_empty.1 := by simp [idx2_empty]
  have hins1 : MultiIdx.insert (1 : Fin 2) idx2_empty hnot1 = idx2_1 := by
    apply MultiIdx.ext; rw [MultiIdx.coe_insert]; decide
  have hins0 : MultiIdx.insert (0 : Fin 2) idx2_empty hnot0 = idx2_0 := by
    apply MultiIdx.ext; rw [MultiIdx.coe_insert]; decide
  refine ⟨?_, ?_, ?_⟩
  · rw [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hnot1, hins1]
    simp [idx2_empty, f0]
  · rw [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hnot0, hins0]
    simp [idx2_0_ne_idx2_1, f0]
  · rw [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hnot1, hins1]
    simp [idx2_empty, f1]

/-- **`q = 0` safeguard check (`0 - 1 = 0` in `ℕ`):**
Even though `MultiIdx 2 (0 - 1) = MultiIdx 2 0` is nonempty, `FormFiber.prependBar` on a
`(p, 0)`-form is `0` unconditionally, and `FormFiber.sum_norm_sq_prependBar` gives `0`. -/
example (p : ℕ) (f : FormFiber 2 p 0) (I : MultiIdx 2 p) (j : Fin 2) :
    FormFiber.prependBar f I j idx2_empty = 0 ∧
      (∑ I' : MultiIdx 2 p, ∑ K : MultiIdx 2 (0 - 1), ∑ k : Fin 2,
        ‖FormFiber.prependBar f I' k K‖ ^ 2) = 0 := by
  refine ⟨rfl, ?_⟩
  simpa using FormFiber.sum_norm_sq_prependBar f

/-! ## 4. Arbitrary-tuple extension and coordinate-permutation pullback (`n = 2`) -/

/-- General tuple antisymmetry (`pde:def:frame-coefficients`) on `FormFiber 2 1 2`:
evaluating `dz_0 ∧ dz̄_0 ∧ dz̄_1` on `([0], [0, 1])` gives `+1`, on `([0], [1, 0])` gives `-1`,
and on the repeated tuple `([0], [1, 1])` gives `0`. -/
theorem tupleCoeff_n2_examples :
    let f : FormFiber 2 1 2 :=
      FormFiber.ofCoeff fun I J => if I = idx2_0 ∧ J = idx2_01 then 1 else 0
    FormFiber.tupleCoeff f ![0] ![0, 1] = 1 ∧
      FormFiber.tupleCoeff f ![0] ![1, 0] = -1 ∧
      FormFiber.tupleCoeff f ![0] ![1, 1] = 0 := by
  intro f
  have ht0 : (![0] : Fin 1 → Fin 2) = idx2_0.toTuple := by
    apply (Finset.orderEmbOfFin_unique idx2_0.2 (fun x => by fin_cases x; decide) ?_)
    intro a b hab; fin_cases a; fin_cases b; omega
  have ht01 : (![0, 1] : Fin 2 → Fin 2) = idx2_01.toTuple := by
    apply (Finset.orderEmbOfFin_unique idx2_01.2 (fun x => by fin_cases x <;> decide) ?_)
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hswap : (![1, 0] : Fin 2 → Fin 2) = (![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  have hrep : ¬ Function.Injective (![1, 1] : Fin 2 → Fin 2) := by
    intro hinj
    have h : (![1, 1] : Fin 2 → Fin 2) 0 = (![1, 1] : Fin 2 → Fin 2) 1 := rfl
    exact absurd (hinj h) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [ht0, ht01, FormFiber.tupleCoeff_toTuple]
    simp [f]
  · rw [hswap, ht0, ht01]
    have hs := tupleExt_swap_right (FormFiber.coeff f) idx2_0.toTuple idx2_01.toTuple
      (j₁ := (0 : Fin 2)) (j₂ := (1 : Fin 2)) (by decide)
    change FormFiber.tupleCoeff f idx2_0.toTuple (idx2_01.toTuple ∘ Equiv.swap 0 1) = -1
    rw [FormFiber.tupleCoeff, hs, tupleExt_toTuple_toTuple]
    simp [f]
  · exact tupleExt_of_not_injective_right (FormFiber.coeff f) ![0] hrep

/-- Coordinate swap `σ = Equiv.swap 0 1` on `ℂ²` (`c87:aux:W8-permute`):
pulling back `dz̄_0 ∧ dz̄_1` negates its `{0, 1}`-coefficient (`dw_1 ∧ dw_0 = - dw_0 ∧ dw_1`)
while preserving its Euclidean norm. -/
theorem pullbackPerm_swap_n2 :
    let f : FormFiber 2 0 2 := FormFiber.ofCoeff fun _ _ => 1
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    FormFiber.coeff (FormFiber.pullbackPerm σ f) idx2_empty idx2_01 = -1 ∧
      ‖FormFiber.pullbackPerm σ f‖ = ‖f‖ := by
  intro f σ
  refine ⟨?_, FormFiber.norm_pullbackPerm σ f⟩
  have ht01 : idx2_01.toTuple = (![0, 1] : Fin 2 → Fin 2) := by
    symm
    apply Finset.orderEmbOfFin_unique idx2_01.2 (fun x => by fin_cases x <;> decide)
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hcomp : σ.symm ∘ idx2_01.toTuple = idx2_01.toTuple ∘ Equiv.swap 0 1 := by
    rw [ht01]
    funext i; fin_cases i <;> rfl
  have hcomp0 : σ.symm ∘ idx2_empty.toTuple = idx2_empty.toTuple := by
    funext i; exact Fin.elim0 i
  rw [FormFiber.coeff_pullbackPerm, hcomp0, hcomp, FormFiber.tupleCoeff,
    tupleExt_swap_right _ _ _ (j₁ := (0 : Fin 2)) (j₂ := (1 : Fin 2)) (by decide),
    tupleExt_toTuple_toTuple]
  simp [f]

end Catlin.Sanity
