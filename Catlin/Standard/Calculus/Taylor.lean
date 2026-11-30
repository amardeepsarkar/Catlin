import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Wirtinger
import Catlin.Core.Poly

/-!
# Catlin.Standard.Calculus.Taylor

General multivariable Taylor formulas with integral remainder, quantitative remainder estimates
(uniform in parameters, coordinatewise, Euclidean, and `ℓ^∞`), uniqueness of Taylor polynomials
in `Poly (Fin n) = ℂ[z, z̄]`, and derivative estimates for Taylor remainders.

This module serves as the shared calculus engine for the overlapping textbook leaves
`found:taylor` (`Catlin/Cited/Taylor.lean`) and `found:taylor-wirtinger`
(`Catlin/Cited/TaylorWirtinger.lean`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin

namespace Catlin.Standard.Calculus

/-! ### 1. Finite sets of multi-indices and multinomial identities -/

/-- Multi-indices `α : ι → ℕ` of total degree `|α| = k`. -/
def midxEq (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).filter fun α => midxAbs α = k

/-- Multi-indices `α : ι → ℕ` of total degree `|α| ≤ k`. -/
def midxLe (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).filter fun α => midxAbs α ≤ k

/-- Multi-indices `α : ι → ℕ` of total degree `|α| < k`. -/
def midxLt (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Finset.range k).filter fun α => midxAbs α < k

@[simp] theorem mem_midxEq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {α : ι → ℕ} :
    α ∈ midxEq ι k ↔ midxAbs α = k := by
  simp only [midxEq, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hk i
  have hle : α i ≤ midxAbs α :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  omega

@[simp] theorem mem_midxLe {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {α : ι → ℕ} :
    α ∈ midxLe ι k ↔ midxAbs α ≤ k := by
  simp only [midxLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hk i
  have hle : α i ≤ midxAbs α :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  omega

@[simp] theorem mem_midxLt {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {α : ι → ℕ} :
    α ∈ midxLt ι k ↔ midxAbs α < k := by
  simp only [midxLt, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hk i
  have hle : α i ≤ midxAbs α :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  omega

@[simp] theorem midxEq_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    midxEq ι 0 = {0} := by
  ext α
  simp only [mem_midxEq, Finset.mem_singleton, midxAbs, Finset.sum_eq_zero_iff, Finset.mem_univ,
    forall_true_left]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

/-- Bi-indices `(α, β) : (Fin n → ℕ) × (Fin n → ℕ)` with `|α| + |β| = k`. -/
def biMidxEq (n k : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  (midxLe (Fin n) k ×ˢ midxLe (Fin n) k).filter fun p => midxAbs p.1 + midxAbs p.2 = k

/-- Bi-indices `(α, β) : (Fin n → ℕ) × (Fin n → ℕ)` with `|α| + |β| ≤ N`. -/
def biMidxLe (n N : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  (midxLe (Fin n) N ×ˢ midxLe (Fin n) N).filter fun p => midxAbs p.1 + midxAbs p.2 ≤ N

@[simp] theorem mem_biMidxEq {n k : ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ biMidxEq n k ↔ midxAbs p.1 + midxAbs p.2 = k := by
  simp only [biMidxEq, Finset.mem_filter, Finset.mem_product, mem_midxLe, and_iff_right_iff_imp]
  intro h; omega

@[simp] theorem mem_biMidxLe {n N : ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ biMidxLe n N ↔ midxAbs p.1 + midxAbs p.2 ≤ N := by
  simp only [biMidxLe, Finset.mem_filter, Finset.mem_product, mem_midxLe, and_iff_right_iff_imp]
  intro h; omega

theorem midxAbs_sumElim {ι : Type*} [Fintype ι] (α β : ι → ℕ) :
    midxAbs (Sum.elim α β) = midxAbs α + midxAbs β := by
  simp [midxAbs, Fintype.sum_sum_type]

theorem midxFact_sumElim {ι : Type*} [Fintype ι] (α β : ι → ℕ) :
    midxFact (Sum.elim α β) = midxFact α * midxFact β := by
  simp [midxFact, Fintype.prod_sum_type]

theorem midxAbs_add_single {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℕ) (i : ι) :
    midxAbs (α + Pi.single i 1) = midxAbs α + 1 := by
  simp [midxAbs, Pi.add_apply, Finset.sum_add_distrib]

theorem midxFact_add_single {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℕ) (i : ι) :
    midxFact (α + Pi.single i 1) = (α i + 1) * midxFact α := by
  simp only [midxFact]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ]
  rw [mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  simp [Pi.single_eq_of_ne hki]

theorem multinomial_step {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ℕ) (Φ : (ι → ℕ) → ℂ) :
    (∑ α ∈ midxEq ι j,
      ∑ i : ι, ((j.factorial : ℂ) / (midxFact α : ℂ)) * Φ (α + Pi.single i 1)) =
    ∑ β ∈ midxEq ι (j + 1),
      (((j + 1).factorial : ℂ) / (midxFact β : ℂ)) * Φ β := by
  rw [Finset.sum_comm]
  have h_each : ∀ i : ι,
      (∑ α ∈ midxEq ι j,
        ((j.factorial : ℂ) / (midxFact α : ℂ)) * Φ (α + Pi.single i 1)) =
      ∑ β ∈ midxEq ι (j + 1),
        (((β i : ℂ) * (j.factorial : ℂ) / (midxFact β : ℂ)) * Φ β) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not (s := midxEq ι (j + 1)) (p := fun β => 1 ≤ β i)]
    have hzero : ∑ β ∈ (midxEq ι (j + 1)).filter (fun β => ¬1 ≤ β i),
        (((β i : ℂ) * (j.factorial : ℂ) / (midxFact β : ℂ)) * Φ β) = 0 := by
      refine Finset.sum_eq_zero fun β hβ => ?_
      simp only [Finset.mem_filter] at hβ
      have hβi : β i = 0 := by omega
      simp [hβi]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun α _ => α + Pi.single i 1) ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, mem_midxEq] at hα ⊢
      exact ⟨by rw [midxAbs_add_single, hα], by simp⟩
    · intro α₁ _ α₂ _ h
      funext k
      have hk := congrFun h k
      simp only [Pi.add_apply] at hk
      omega
    · intro β hβ
      simp only [Finset.mem_filter, mem_midxEq] at hβ
      refine ⟨β - Pi.single i 1, ?_, ?_⟩
      · rw [mem_midxEq]
        have hadd : (β - Pi.single i 1) + Pi.single i 1 = β := by
          funext k
          by_cases hki : k = i
          · subst hki; simp; omega
          · simp [Pi.single_eq_of_ne hki]
        have := midxAbs_add_single (β - Pi.single i 1) i
        rw [hadd, hβ.1] at this
        omega
      · funext k
        by_cases hki : k = i
        · subst hki; simp; omega
        · simp [Pi.single_eq_of_ne hki]
    · intro α _
      rw [midxFact_add_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hpos : ((α i : ℂ) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (α i)
      have hfact : (midxFact α : ℂ) ≠ 0 := by
        exact_mod_cast (midxFact_pos α).ne'
      congr 1
      field_simp
  simp_rw [h_each]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [mem_midxEq] at hβ
  rw [← Finset.sum_mul]
  congr 1
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : (∑ x : ι, (β x : ℂ)) = ((j + 1 : ℕ) : ℂ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast hβ
  rw [hsum, Nat.factorial_succ, Nat.cast_mul]

/-- Multinomial sum identity `∑_{|α| = k} k! / α! = (#ι)^k` (holds even when `#ι = 0`). -/
theorem sum_midxEq_factorial_div_midxFact (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (∑ α ∈ midxEq ι k, (k.factorial : ℝ) / (midxFact α : ℝ)) = (Fintype.card ι : ℝ) ^ k := by
  suffices hc : (∑ α ∈ midxEq ι k, (k.factorial : ℂ) / (midxFact α : ℂ)) =
      ((Fintype.card ι : ℂ) ^ k) by
    have hre := congrArg Complex.re hc
    simpa only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  induction k with
  | zero => simp
  | succ j ih =>
    have hstep := multinomial_step (ι := ι) j (fun _ => (1 : ℂ))
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hstep
    rw [← hstep, ← Finset.mul_sum, ih, pow_succ']

theorem sum_range_midxEq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*}
    [AddCommMonoid M] (k : ℕ) (Φ : (ι → ℕ) → M) :
    (∑ j ∈ Finset.range k, ∑ α ∈ midxEq ι j, Φ α) = ∑ α ∈ midxLt ι k, Φ α := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_midxEq, mem_midxLt]
    exact ⟨fun ⟨j, hj, hα⟩ => hα ▸ hj, fun h => ⟨midxAbs α, h, rfl⟩⟩
  · intro j₁ _ j₂ _ hne s hs₁ hs₂ α hα
    have h1 := mem_midxEq.mp (hs₁ hα)
    have h2 := mem_midxEq.mp (hs₂ hα)
    exact (hne (h1.symm.trans h2)).elim

theorem sum_biMidxEq_eq_sum_midxEq {n k : ℕ} {M : Type*} [AddCommMonoid M]
    (Φ : (Fin n → ℕ) → (Fin n → ℕ) → M) :
    (∑ p ∈ biMidxEq n k, Φ p.1 p.2) =
      ∑ γ ∈ midxEq (Fin n ⊕ Fin n) k, Φ (fun j => γ (Sum.inl j)) (fun j => γ (Sum.inr j)) := by
  refine Finset.sum_bij (fun p _ => Sum.elim p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_biMidxEq] at hp
    rw [mem_midxEq, midxAbs_sumElim]
    exact hp
  · intro p₁ _ p₂ _ h
    ext j
    · exact congrFun (funext fun i => by simpa using congrFun h (Sum.inl i)) j
    · exact congrFun (funext fun i => by simpa using congrFun h (Sum.inr i)) j
  · intro γ hγ
    rw [mem_midxEq] at hγ
    refine ⟨(fun j => γ (Sum.inl j), fun j => γ (Sum.inr j)), ?_, ?_⟩
    · rw [mem_biMidxEq, ← midxAbs_sumElim]
      convert hγ
      ext s; cases s <;> rfl
    · ext s; cases s <;> rfl
  · intro p _; rfl

theorem sum_biMidxLe_eq_sum_range {n N : ℕ} {M : Type*} [AddCommMonoid M]
    (Φ : (Fin n → ℕ) → (Fin n → ℕ) → M) :
    (∑ p ∈ biMidxLe n N, Φ p.1 p.2) =
      ∑ j ∈ Finset.range (N + 1), ∑ p ∈ biMidxEq n j, Φ p.1 p.2 := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_biMidxEq, mem_biMidxLe]
    exact ⟨fun h => ⟨midxAbs p.1 + midxAbs p.2, by omega, rfl⟩, fun ⟨j, hj, hp⟩ => by omega⟩
  · intro j₁ _ j₂ _ hne s hs₁ hs₂ p hp
    have h1 := mem_biMidxEq.mp (hs₁ hp)
    have h2 := mem_biMidxEq.mp (hs₂ hp)
    exact (hne (h1.symm.trans h2)).elim

theorem sum_biMidxEq_inv_midxFact (n k : ℕ) :
    (∑ p ∈ biMidxEq n k, (1 : ℝ) / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) =
      (2 * n : ℝ) ^ k / (k.factorial : ℝ) := by
  have hk_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [eq_div_iff hk_ne, Finset.sum_mul,
    sum_biMidxEq_eq_sum_midxEq (fun a b => (1 : ℝ) / ((midxFact a : ℝ) * (midxFact b : ℝ)) * (k.factorial : ℝ))]
  have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) := by
    simp [Fintype.card_sum]
    ring
  rw [← hcard, ← sum_midxEq_factorial_div_midxFact (Fin n ⊕ Fin n) k]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hsplit : Sum.elim (fun j => γ (Sum.inl j)) (fun j => γ (Sum.inr j)) = γ := by
    ext s; cases s <;> rfl
  have hfact := midxFact_sumElim (fun j => γ (Sum.inl j)) (fun j => γ (Sum.inr j))
  rw [hsplit] at hfact
  rw [← Nat.cast_mul, ← hfact]
  ring

/-! ### 2. First-order constant-coefficient differential operators -/

section DirOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real directional derivative `Df(x)v` into `ℂ`. -/
noncomputable def rdir (v : E) (f : E → ℂ) : E → ℂ := fun x => fderiv ℝ f x v

theorem rdir_contDiffOn {f : E → ℂ} {U : Set E} {k : ℕ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) (hU : IsOpen U) (v : E) :
    ContDiffOn ℝ (k : ℕ) (rdir v f) U := by
  have h1 : ContDiffOn ℝ (k : ℕ) (fun x => fderiv ℝ f x) U :=
    hf.fderiv_of_isOpen hU (by norm_cast)
  exact h1.clm_apply (contDiffOn_const (c := v))

theorem rdir_contDiffOn_top {f : E → ℂ} {U : Set E}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (v : E) :
    ContDiffOn ℝ ∞ (rdir v f) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x) U :=
    hf.fderiv_of_isOpen hU (by simp)
  exact h1.clm_apply (contDiffOn_const (c := v))

theorem rdir_congr_nhds {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) (v : E) :
    rdir v f x = rdir v g x := by
  simp only [rdir, h.fderiv_eq]

theorem rdir_add {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    rdir v (fun y => f y + g y) x = rdir v f x + rdir v g x := by
  change fderiv ℝ (f + g) x v = fderiv ℝ f x v + fderiv ℝ g x v
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem rdir_const_mul {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (c : ℂ) (v : E) :
    rdir v (fun y => c * f y) x = c * rdir v f x := by
  simp only [rdir, (hf.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]

theorem rdir_comm {f : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ (2 : ℕ) f U)
    (hU : IsOpen U) {x : E} (hx : x ∈ U) (u v : E) :
    rdir u (rdir v f) x = rdir v (rdir u f) x := by
  have hfx : ContDiffAt ℝ (2 : ℕ) f x := hf.contDiffAt (hU.mem_nhds hx)
  have hsymm : IsSymmSndFDerivAt ℝ f x := hfx.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hfx.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp))
  have eval_fderiv : ∀ a w : E, rdir a (rdir w f) x = fderiv ℝ (fderiv ℝ f) x a w := by
    intro a w
    let ev : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ w
    have hcomp : HasFDerivAt (rdir w f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hdf.hasFDerivAt
    simp only [rdir, hcomp.fderiv]
    rfl
  rw [eval_fderiv u v, eval_fderiv v u, hsymm.eq u v]

/-- First-order constant-coefficient differential operator `c₁ Df(x)v₁ + c₂ Df(x)v₂`. -/
structure FirstOrderOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c₁ : ℂ
  v₁ : E
  c₂ : ℂ
  v₂ : E

noncomputable def FirstOrderOp.apply (P : FirstOrderOp E) (f : E → ℂ) : E → ℂ :=
  fun x => P.c₁ * rdir P.v₁ f x + P.c₂ * rdir P.v₂ f x

theorem FirstOrderOp.contDiffOn {f : E → ℂ} {U : Set E} {k : ℕ}
    (P : FirstOrderOp E) (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) (hU : IsOpen U) :
    ContDiffOn ℝ (k : ℕ) (P.apply f) U :=
  (contDiffOn_const.mul (rdir_contDiffOn hf hU P.v₁)).add
    (contDiffOn_const.mul (rdir_contDiffOn hf hU P.v₂))

theorem FirstOrderOp.contDiffOn_top {f : E → ℂ} {U : Set E}
    (P : FirstOrderOp E) (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (P.apply f) U :=
  (contDiffOn_const.mul (rdir_contDiffOn_top hf hU P.v₁)).add
    (contDiffOn_const.mul (rdir_contDiffOn_top hf hU P.v₂))

theorem FirstOrderOp.congr_nhds {f g : E → ℂ} {x : E} (P : FirstOrderOp E)
    (h : f =ᶠ[nhds x] g) : P.apply f x = P.apply g x := by
  simp only [FirstOrderOp.apply, rdir_congr_nhds h]

theorem FirstOrderOp.eventuallyEq_nhds {f g : E → ℂ} {x : E} (P : FirstOrderOp E)
    (h : f =ᶠ[nhds x] g) : P.apply f =ᶠ[nhds x] P.apply g :=
  h.eventually_nhds.mono fun _ hy => P.congr_nhds hy

theorem FirstOrderOp.map_add {f g : E → ℂ} {x : E} (P : FirstOrderOp E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    P.apply (fun y => f y + g y) x = P.apply f x + P.apply g x := by
  simp only [FirstOrderOp.apply, rdir_add hf hg]
  ring

theorem FirstOrderOp.map_const_mul {f : E → ℂ} {x : E} (P : FirstOrderOp E)
    (hf : DifferentiableAt ℝ f x) (c : ℂ) :
    P.apply (fun y => c * f y) x = c * P.apply f x := by
  simp only [FirstOrderOp.apply, rdir_const_mul hf]
  ring

theorem FirstOrderOp.comm {f : E → ℂ} {U : Set E} (P Q : FirstOrderOp E)
    (hf : ContDiffOn ℝ (2 : ℕ) f U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    P.apply (Q.apply f) x = Q.apply (P.apply f) x := by
  have h1 : ∀ w, DifferentiableAt ℝ (rdir w f) x := fun w =>
    ((rdir_contDiffOn hf hU w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hmul : ∀ (c : ℂ) (w : E), DifferentiableAt ℝ (fun y => c * rdir w f y) x :=
    fun c w => (h1 w).const_mul c
  have expand_apply : ∀ (A B : FirstOrderOp E),
      A.apply (B.apply f) x =
        A.c₁ * (B.c₁ * rdir A.v₁ (rdir B.v₁ f) x + B.c₂ * rdir A.v₁ (rdir B.v₂ f) x) +
        A.c₂ * (B.c₁ * rdir A.v₂ (rdir B.v₁ f) x + B.c₂ * rdir A.v₂ (rdir B.v₂ f) x) := by
    intro A B
    unfold FirstOrderOp.apply
    rw [rdir_add (hmul _ _) (hmul _ _), rdir_add (hmul _ _) (hmul _ _),
      rdir_const_mul (h1 _), rdir_const_mul (h1 _), rdir_const_mul (h1 _), rdir_const_mul (h1 _)]
  rw [expand_apply P Q, expand_apply Q P,
    rdir_comm hf hU hx P.v₁ Q.v₁, rdir_comm hf hU hx P.v₁ Q.v₂,
    rdir_comm hf hU hx P.v₂ Q.v₁, rdir_comm hf hU hx P.v₂ Q.v₂]
  ring

theorem FirstOrderOp.iterate_contDiffOn (P : FirstOrderOp E) :
    ∀ (m r : ℕ) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ (r + m : ℕ) f U → IsOpen U → ContDiffOn ℝ (r : ℕ) (P.apply^[m] f) U
  | 0, r, f, U, hf, _ => by simpa using hf
  | m + 1, r, f, U, hf, hU => by
    rw [Function.iterate_succ', Function.comp_apply]
    have hm : ContDiffOn ℝ ((r + 1) + m : ℕ) f U := by
      convert hf using 2
      omega
    exact P.contDiffOn (P.iterate_contDiffOn m (r + 1) hm hU) hU

theorem FirstOrderOp.iterate_contDiffOn_top (P : FirstOrderOp E) :
    ∀ (m : ℕ) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ ∞ f U → IsOpen U → ContDiffOn ℝ ∞ (P.apply^[m] f) U
  | 0, _, _, hf, _ => hf
  | m + 1, _, _, hf, hU => by
    rw [Function.iterate_succ', Function.comp_apply]
    exact P.contDiffOn_top (P.iterate_contDiffOn_top m hf hU) hU

theorem FirstOrderOp.iterate_eventuallyEq_nhds (P : FirstOrderOp E) :
    ∀ (m : ℕ) {f g : E → ℂ} {x : E},
      f =ᶠ[nhds x] g → P.apply^[m] f =ᶠ[nhds x] P.apply^[m] g
  | 0, _, _, _, h => h
  | m + 1, _, _, _, h => by
    rw [Function.iterate_succ', Function.comp_apply, Function.comp_apply]
    exact P.eventuallyEq_nhds (P.iterate_eventuallyEq_nhds m h)

theorem FirstOrderOp.comm_iterate (P Q : FirstOrderOp E) :
    ∀ (m : ℕ) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ (m + 1 : ℕ) f U → IsOpen U → ∀ x ∈ U,
        P.apply (Q.apply^[m] f) x = (Q.apply^[m] (P.apply f)) x
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, f, U, hf, hU, x, hx => by
    simp only [Function.iterate_succ_apply']
    have hQm : ContDiffOn ℝ (2 : ℕ) (Q.apply^[m] f) U := by
      refine Q.iterate_contDiffOn m 2 ?_ hU
      convert hf using 2
      omega
    rw [P.comm Q hQm hU hx]
    have hev : P.apply (Q.apply^[m] f) =ᶠ[nhds x] Q.apply^[m] (P.apply f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact FirstOrderOp.comm_iterate P Q m (hf.of_le (by norm_cast; omega)) hU y hy
    exact Q.congr_nhds hev

/-- Ordered multi-index iteration `∏_{i ∈ l} (ops i)^{α i} f`. -/
noncomputable def foldOp {ι : Type*} (l : List ι) (ops : ι → FirstOrderOp E)
    (α : ι → ℕ) (f : E → ℂ) : E → ℂ :=
  l.foldr (fun i g => (ops i).apply^[α i] g) f

@[simp] theorem foldOp_zero {ι : Type*} (ops : ι → FirstOrderOp E) (f : E → ℂ) :
    ∀ l : List ι, foldOp l ops 0 f = f
  | [] => rfl
  | _ :: tail => by
    have ih := foldOp_zero ops f tail
    simp only [foldOp, List.foldr_cons, Pi.zero_apply, Function.iterate_zero, id_eq]
    exact ih

theorem foldOp_contDiffOn {ι : Type*} (ops : ι → FirstOrderOp E) (α : ι → ℕ) :
    ∀ (l : List ι) (r : ℕ) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ (r + (l.map α).sum : ℕ) f U → IsOpen U →
        ContDiffOn ℝ (r : ℕ) (foldOp l ops α f) U
  | [], r, f, U, hf, _ => by simpa [foldOp] using hf
  | a :: tail, r, f, U, hf, hU => by
    simp only [foldOp, List.foldr_cons]
    have htail : ContDiffOn ℝ ((r + α a) + (tail.map α).sum : ℕ) f U := by
      convert hf using 2
      simp [List.map_cons, List.sum_cons]
      omega
    exact (ops a).iterate_contDiffOn (α a) r (foldOp_contDiffOn ops α tail (r + α a) htail hU) hU

theorem foldOp_contDiffOn_top {ι : Type*} (ops : ι → FirstOrderOp E) (α : ι → ℕ) :
    ∀ (l : List ι) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ ∞ f U → IsOpen U → ContDiffOn ℝ ∞ (foldOp l ops α f) U
  | [], _, _, hf, _ => hf
  | a :: tail, _, _, hf, hU => by
    simp only [foldOp, List.foldr_cons]
    exact (ops a).iterate_contDiffOn_top (α a) (foldOp_contDiffOn_top ops α tail hf hU) hU

theorem foldOp_eventuallyEq_nhds {ι : Type*} (ops : ι → FirstOrderOp E) (α : ι → ℕ) :
    ∀ (l : List ι) {f g : E → ℂ} {x : E},
      f =ᶠ[nhds x] g → foldOp l ops α f =ᶠ[nhds x] foldOp l ops α g
  | [], _, _, _, h => h
  | a :: tail, _, _, _, h => by
    simp only [foldOp, List.foldr_cons]
    exact (ops a).iterate_eventuallyEq_nhds (α a) (foldOp_eventuallyEq_nhds ops α tail h)

theorem foldOp_congr_on_list {ι : Type*} (ops : ι → FirstOrderOp E) {α β : ι → ℕ} (f : E → ℂ) :
    ∀ (l : List ι), (∀ j ∈ l, α j = β j) → foldOp l ops α f = foldOp l ops β f
  | [], _ => rfl
  | b :: bs, h => by
    simp only [foldOp, List.foldr_cons, h b (by simp)]
    rw [← foldOp, ← foldOp, foldOp_congr_on_list ops f bs (fun j hj => h j (by simp [hj]))]

theorem apply_foldOp {ι : Type*} [DecidableEq ι] (ops : ι → FirstOrderOp E) (α : ι → ℕ) :
    ∀ (l : List ι), l.Nodup → ∀ {i : ι}, i ∈ l →
      ∀ {f : E → ℂ} {U : Set E},
        ContDiffOn ℝ ((l.map α).sum + 1 : ℕ) f U → IsOpen U → ∀ x ∈ U,
          (ops i).apply (foldOp l ops α f) x = foldOp l ops (α + Pi.single i 1) f x
  | [], _, _, hi, _, _, _, _, _, _ => nomatch hi
  | a :: tail, hnd, i, hi, f, U, hf, hU, x, hx => by
    obtain ⟨ha_not_mem, hnd_tail⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hi with rfl | hi_tail
    · have htail_eq : foldOp tail ops (α + Pi.single i 1) f = foldOp tail ops α f := by
        refine foldOp_congr_on_list ops f tail fun j hj => ?_
        have hji : j ≠ i := fun h => ha_not_mem (h ▸ hj)
        simp [Pi.single_eq_of_ne hji]
      change (ops i).apply ((ops i).apply^[α i] (foldOp tail ops α f)) x =
        ((ops i).apply^[(α + Pi.single i 1 : ι → ℕ) i] (foldOp tail ops (α + Pi.single i 1) f)) x
      rw [htail_eq, Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']
    · have hia : a ≠ i := fun h => ha_not_mem (h ▸ hi_tail)
      change (ops i).apply ((ops a).apply^[α a] (foldOp tail ops α f)) x =
        ((ops a).apply^[(α + Pi.single i 1 : ι → ℕ) a] (foldOp tail ops (α + Pi.single i 1) f)) x
      rw [Pi.add_apply, Pi.single_eq_of_ne hia, add_zero]
      have htail_cd : ContDiffOn ℝ (α a + 1 : ℕ) (foldOp tail ops α f) U := by
        refine foldOp_contDiffOn ops α tail (α a + 1) ?_ hU
        convert hf using 2
        simp [List.map_cons, List.sum_cons]
        omega
      rw [(ops i).comm_iterate (ops a) (α a) htail_cd hU x hx]
      have hev : (ops i).apply (foldOp tail ops α f) =ᶠ[nhds x]
          foldOp tail ops (α + Pi.single i 1) f := by
        filter_upwards [hU.mem_nhds hx] with y hy
        refine apply_foldOp ops α tail hnd_tail hi_tail ?_ hU y hy
        refine hf.of_le ?_
        norm_cast
        simp [List.map_cons, List.sum_cons]
      exact ((ops a).iterate_eventuallyEq_nhds (α a) hev).self_of_nhds

theorem comm_foldOp {ι : Type*} (P : FirstOrderOp E) (ops : ι → FirstOrderOp E) (α : ι → ℕ) :
    ∀ (l : List ι) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ ((l.map α).sum + 1 : ℕ) f U → IsOpen U → ∀ x ∈ U,
        P.apply (foldOp l ops α f) x = foldOp l ops α (P.apply f) x
  | [], _, _, _, _, _, _ => rfl
  | a :: tail, f, U, hf, hU, x, hx => by
    change P.apply ((ops a).apply^[α a] (foldOp tail ops α f)) x =
      ((ops a).apply^[α a] (foldOp tail ops α (P.apply f))) x
    have htail_cd : ContDiffOn ℝ (α a + 1 : ℕ) (foldOp tail ops α f) U := by
      refine foldOp_contDiffOn ops α tail (α a + 1) ?_ hU
      convert hf using 2
      simp [List.map_cons, List.sum_cons]
      omega
    rw [P.comm_iterate (ops a) (α a) htail_cd hU x hx]
    have hev : P.apply (foldOp tail ops α f) =ᶠ[nhds x] foldOp tail ops α (P.apply f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      refine comm_foldOp P ops α tail ?_ hU y hy
      refine hf.of_le ?_
      norm_cast
      simp [List.map_cons, List.sum_cons]
    exact ((ops a).iterate_eventuallyEq_nhds (α a) hev).self_of_nhds

theorem FirstOrderOp.iterate_map_sub (P : FirstOrderOp E) :
    ∀ (m : ℕ) {f g : E → ℂ} {U : Set E},
      ContDiffOn ℝ (m : ℕ) f U → ContDiffOn ℝ (m : ℕ) g U → IsOpen U → ∀ x ∈ U,
        P.apply^[m] (fun y => f y - g y) x = P.apply^[m] f x - P.apply^[m] g x
  | 0, _, _, _, _, _, _, _, _ => rfl
  | m + 1, f, g, U, hf, hg, hU, x, hx => by
    simp only [Function.iterate_succ_apply']
    have hev : P.apply^[m] (fun y => f y - g y) =ᶠ[nhds x]
        fun y => P.apply^[m] f y - P.apply^[m] g y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact P.iterate_map_sub m (hf.of_le (by norm_cast; omega))
        (hg.of_le (by norm_cast; omega)) hU y hy
    rw [P.congr_nhds hev]
    have hdf : DifferentiableAt ℝ (P.apply^[m] f) x := by
      have hcd : ContDiffOn ℝ (1 : ℕ) (P.apply^[m] f) U := by
        refine P.iterate_contDiffOn m 1 ?_ hU
        convert hf using 2; omega
      exact (hcd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg : DifferentiableAt ℝ (P.apply^[m] g) x := by
      have hcd : ContDiffOn ℝ (1 : ℕ) (P.apply^[m] g) U := by
        refine P.iterate_contDiffOn m 1 ?_ hU
        convert hg using 2; omega
      exact (hcd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hsub : (fun y => P.apply^[m] f y - P.apply^[m] g y) =
        fun y => P.apply^[m] f y + (-1 : ℂ) * P.apply^[m] g y := by
      funext y; ring
    rw [hsub, P.map_add hdf (hdg.const_mul (-1)), P.map_const_mul hdg (-1)]
    ring

theorem foldOp_sub {ι : Type*} (ops : ι → FirstOrderOp E) (α : ι → ℕ) :
    ∀ (l : List ι) {f g : E → ℂ} {U : Set E},
      ContDiffOn ℝ ((l.map α).sum : ℕ) f U → ContDiffOn ℝ ((l.map α).sum : ℕ) g U →
        IsOpen U → ∀ x ∈ U,
          foldOp l ops α (fun y => f y - g y) x = foldOp l ops α f x - foldOp l ops α g x
  | [], _, _, _, _, _, _, _, _ => rfl
  | a :: tail, f, g, U, hf, hg, hU, x, hx => by
    change ((ops a).apply^[α a] (foldOp tail ops α fun y => f y - g y)) x =
      ((ops a).apply^[α a] (foldOp tail ops α f)) x - ((ops a).apply^[α a] (foldOp tail ops α g)) x
    have hev : foldOp tail ops α (fun y => f y - g y) =ᶠ[nhds x]
        fun y => foldOp tail ops α f y - foldOp tail ops α g y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      refine foldOp_sub ops α tail (hf.of_le ?_) (hg.of_le ?_) hU y hy <;>
        (norm_cast; simp [List.map_cons, List.sum_cons])
    rw [((ops a).iterate_eventuallyEq_nhds (α a) hev).self_of_nhds]
    have htf : ContDiffOn ℝ (α a : ℕ) (foldOp tail ops α f) U := by
      refine foldOp_contDiffOn ops α tail (α a) ?_ hU
      convert hf using 2; simp [List.map_cons, List.sum_cons]
    have htg : ContDiffOn ℝ (α a : ℕ) (foldOp tail ops α g) U := by
      refine foldOp_contDiffOn ops α tail (α a) ?_ hU
      convert hg using 2; simp [List.map_cons, List.sum_cons]
    exact (ops a).iterate_map_sub (α a) htf htg hU x hx

theorem list_map_sum_eq_midxAbs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : List ι} (hnd : l.Nodup) (hmem : ∀ i : ι, i ∈ l) (α : ι → ℕ) :
    (l.map α).sum = midxAbs α := by
  rw [← List.sum_toFinset α hnd]
  have huniv : l.toFinset = Finset.univ := by
    ext i
    simp [hmem i]
  rw [huniv, midxAbs]

theorem iteratedFDeriv_eq_sum_foldOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List ι) (hnd : l.Nodup) (hmem : ∀ i : ι, i ∈ l)
    (ops : ι → FirstOrderOp E) (coeff : ι → E → ℂ)
    (hdecomp : ∀ (g : E → ℂ) (x h : E), fderiv ℝ g x h = ∑ i : ι, coeff i h * (ops i).apply g x) :
    ∀ (j : ℕ) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ (j : ℕ) f U → IsOpen U → ∀ x ∈ U, ∀ h : E,
        iteratedFDeriv ℝ j f x (fun _ => h) =
          ∑ α ∈ midxEq ι j,
            ((j.factorial : ℂ) / (midxFact α : ℂ)) *
              (∏ i : ι, coeff i h ^ α i) * foldOp l ops α f x
  | 0, f, U, _, _, x, _, h => by simp
  | j + 1, f, U, hf, hU, x, hx, h => by
    have hfx : ContDiffAt ℝ (j + 1 : ℕ) f x := hf.contDiffAt (hU.mem_nhds hx)
    have hdf : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
      hfx.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    have hstep1 : iteratedFDeriv ℝ (j + 1) f x (fun _ => h) =
        fderiv ℝ (fun y => iteratedFDeriv ℝ j f y (fun _ => h)) x h := by
      have h1 := hdf.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin (j + 1) => h)
      have htail : Fin.tail (fun _ : Fin (j + 1) => h) = (fun _ : Fin j => h) := rfl
      rwa [htail] at h1
    rw [hstep1]
    have hev : (fun y => iteratedFDeriv ℝ j f y (fun _ => h)) =ᶠ[nhds x]
        (fun y => ∑ α ∈ midxEq ι j,
          (((j.factorial : ℂ) / (midxFact α : ℂ)) * (∏ i : ι, coeff i h ^ α i)) *
            foldOp l ops α f y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [iteratedFDeriv_eq_sum_foldOp l hnd hmem ops coeff hdecomp j
        (hf.of_le (by norm_cast; omega)) hU y hy h]
    rw [hev.fderiv_eq]
    have hdiff_term : ∀ α ∈ midxEq ι j, DifferentiableAt ℝ (foldOp l ops α f) x := by
      intro α hα
      rw [mem_midxEq] at hα
      have hcd : ContDiffOn ℝ (1 : ℕ) (foldOp l ops α f) U := by
        refine foldOp_contDiffOn ops α l 1 ?_ hU
        rw [list_map_sum_eq_midxAbs hnd hmem α, hα]
        convert hf using 2; omega
      exact (hcd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hfderiv_sum : HasFDerivAt
        (fun y => ∑ α ∈ midxEq ι j,
          (((j.factorial : ℂ) / (midxFact α : ℂ)) * (∏ i : ι, coeff i h ^ α i)) *
            foldOp l ops α f y)
        (∑ α ∈ midxEq ι j,
          (((j.factorial : ℂ) / (midxFact α : ℂ)) * (∏ i : ι, coeff i h ^ α i)) •
            fderiv ℝ (foldOp l ops α f) x) x :=
      HasFDerivAt.fun_sum fun α hα => (hdiff_term α hα).hasFDerivAt.const_mul _
    rw [hfderiv_sum.fderiv, sum_apply]
    simp only [smul_apply, smul_eq_mul]
    have h_inner : ∀ α ∈ midxEq ι j,
        (((j.factorial : ℂ) / (midxFact α : ℂ)) * (∏ k : ι, coeff k h ^ α k)) *
          fderiv ℝ (foldOp l ops α f) x h =
        ∑ i : ι, ((j.factorial : ℂ) / (midxFact α : ℂ)) *
          ((∏ k : ι, coeff k h ^ (α + Pi.single i 1 : ι → ℕ) k) *
            foldOp l ops (α + Pi.single i 1) f x) := by
      intro α hα
      rw [mem_midxEq] at hα
      rw [hdecomp (foldOp l ops α f) x h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have happ : (ops i).apply (foldOp l ops α f) x = foldOp l ops (α + Pi.single i 1) f x := by
        refine apply_foldOp ops α l hnd (hmem i) ?_ hU x hx
        rw [list_map_sum_eq_midxAbs hnd hmem α, hα]
        exact hf
      rw [happ]
      have hprod : (∏ k : ι, coeff k h ^ (α + Pi.single i 1 : ι → ℕ) k) =
          coeff i h * ∏ k : ι, coeff k h ^ α k := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun k => coeff k h ^ α k) (Finset.mem_univ i)]
        simp only [Pi.add_apply, Pi.single_eq_same, pow_succ']
        rw [mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun k hk => ?_
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        simp [Pi.single_eq_of_ne hki]
      rw [hprod]
      ring
    rw [Finset.sum_congr rfl h_inner]
    simpa only [mul_assoc] using
      multinomial_step j (fun γ => (∏ k : ι, coeff k h ^ γ k) * foldOp l ops γ f x)

/-- General Taylor formula with integral remainder for any commuting family of first-order
differential operators decomposing `fderiv ℝ`. -/
theorem taylor_integral_foldOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List ι) (hnd : l.Nodup) (hmem : ∀ i : ι, i ∈ l)
    (ops : ι → FirstOrderOp E) (coeff : ι → E → ℂ)
    (hdecomp : ∀ (g : E → ℂ) (x h : E), fderiv ℝ g x h = ∑ i : ι, coeff i h * (ops i).apply g x)
    {N : ℕ} {f : E → ℂ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ (N + 1 : ℕ) f U)
    {x₀ x : E} (hseg : segment ℝ x₀ x ⊆ U) :
    f x - (∑ j ∈ Finset.range (N + 1), ∑ α ∈ midxEq ι j,
        (foldOp l ops α f x₀ / (midxFact α : ℂ)) * (∏ i : ι, coeff i (x - x₀) ^ α i)) =
      ∑ α ∈ midxEq ι (N + 1),
        (∏ i : ι, coeff i (x - x₀) ^ α i) *
          ((((N : ℂ) + 1) / (midxFact α : ℂ)) *
            ∫ t in (0 : ℝ)..1, ((1 - t) ^ N : ℝ) • foldOp l ops α f (x₀ + t • (x - x₀))) := by
  have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ U := by
    intro t ⟨ht0, ht1⟩
    apply hseg
    refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
    module
  have hft : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (N + 1 : ℕ) f (x₀ + t • (x - x₀)) :=
    fun t ht => hf.contDiffAt (hU.mem_nhds (hmem_seg t ht))
  have hmain := map_add_eq_sum_add_integral_iteratedFDeriv (x := x₀) (y := x - x₀) (n := N) hft
  rw [add_sub_cancel] at hmain
  have hx₀U : x₀ ∈ U := by simpa using hmem_seg 0 ⟨le_refl 0, zero_le_one⟩
  have hpoly : (∑ j ∈ Finset.range (N + 1),
      ((j.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ j f x₀ (fun _ => x - x₀)) =
      ∑ j ∈ Finset.range (N + 1), ∑ α ∈ midxEq ι j,
        (foldOp l ops α f x₀ / (midxFact α : ℂ)) * (∏ i : ι, coeff i (x - x₀) ^ α i) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [iteratedFDeriv_eq_sum_foldOp l hnd hmem ops coeff hdecomp j
      (hf.of_le (by norm_cast; omega)) hU x₀ hx₀U (x - x₀)]
    rw [Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hj_ne : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have hα_ne : (midxFact α : ℂ) ≠ 0 := by exact_mod_cast (midxFact_pos α).ne'
    push_cast
    field_simp
  have hint_eq : Set.EqOn
      (fun t : ℝ => (1 - t) ^ N • iteratedFDeriv ℝ (N + 1) f (x₀ + t • (x - x₀)) (fun _ => x - x₀))
      (fun t : ℝ => ∑ α ∈ midxEq ι (N + 1),
        ((((N + 1).factorial : ℂ) / (midxFact α : ℂ)) * (∏ i : ι, coeff i (x - x₀) ^ α i)) *
          (((1 - t) ^ N : ℝ) • foldOp l ops α f (x₀ + t • (x - x₀))))
      (Set.uIcc 0 1) := by
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [iteratedFDeriv_eq_sum_foldOp l hnd hmem ops coeff hdecomp (N + 1) hf hU _ (hmem_seg t ht)
      (x - x₀)]
    simp only [Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  have hint_int : ∀ α ∈ midxEq ι (N + 1),
      IntervalIntegrable
        (fun t : ℝ => (((N + 1).factorial : ℂ) / (midxFact α : ℂ) *
          ∏ i : ι, coeff i (x - x₀) ^ α i) *
          (((1 - t) ^ N : ℝ) • foldOp l ops α f (x₀ + t • (x - x₀))))
        MeasureTheory.volume 0 1 := by
    intro α hα
    rw [mem_midxEq] at hα
    have hcd0 : ContDiffOn ℝ (0 : ℕ) (foldOp l ops α f) U := by
      refine foldOp_contDiffOn ops α l 0 ?_ hU
      rw [zero_add, list_map_sum_eq_midxAbs hnd hmem α, hα]
      exact hf
    have hcontU : ContinuousOn (foldOp l ops α f) U := contDiffOn_zero.mp hcd0
    have hcont_seg : ContinuousOn (fun t : ℝ => foldOp l ops α f (x₀ + t • (x - x₀)))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact hcontU.comp (by fun_prop) hmem_seg
    have hcont_all : ContinuousOn
        (fun t : ℝ => (((N + 1).factorial : ℂ) / (midxFact α : ℂ) *
          ∏ i : ι, coeff i (x - x₀) ^ α i) *
          (((1 - t) ^ N : ℝ) • foldOp l ops α f (x₀ + t • (x - x₀))))
        (Set.uIcc 0 1) :=
      continuousOn_const.mul ((by fun_prop : ContinuousOn (fun t : ℝ => (1 - t) ^ N) _).smul hcont_seg)
    exact hcont_all.intervalIntegrable
  rw [hpoly] at hmain
  rw [sub_eq_of_eq_add' hmain, intervalIntegral.integral_congr hint_eq,
    intervalIntegral.integral_finsetSum hint_int, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have hN_ne : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have hα_ne : (midxFact α : ℂ) ≠ 0 := by exact_mod_cast (midxFact_pos α).ne'
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem integral_one_sub_pow (N : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ N = (1 : ℝ) / ((N : ℝ) + 1) := by
  have h : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -((1 - s) ^ (N + 1) / ((N : ℝ) + 1)))
      ((1 - t) ^ N) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 := (h1.pow (N + 1)).div_const ((N : ℝ) + 1)
    convert h2.neg using 1
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by fun_prop : Continuous fun t : ℝ => (1 - t) ^ N).intervalIntegrable 0 1)]
  simp

theorem add_smul_sub_mem_segment {x₀ x : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x₀ + t • (x - x₀) ∈ segment ℝ x₀ x := by
  refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
  module

end DirOps

/-! ### 3. Real multi-index partial derivatives and Taylor's theorem on `ℝ^m` -/

section RealTaylor

/-- Coordinate partial derivative `∂f/∂x_i` on `ℝ^m = EuclideanSpace ℝ (Fin m)`. -/
noncomputable def realPartial {m : ℕ} (i : Fin m)
    (g : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

/-- Iterated real multi-index partial derivative `∂^α g = ∂_{x_1}^{α_1} ⋯ ∂_{x_m}^{α_m} g`
on `ℝ^m = EuclideanSpace ℝ (Fin m)`. -/
noncomputable def realPartDeriv {m : ℕ} (α : Fin m → ℕ)
    (g : EuclideanSpace ℝ (Fin m) → ℂ) : EuclideanSpace ℝ (Fin m) → ℂ :=
  (List.finRange m).foldr (fun i h => (realPartial i)^[α i] h) g

/-- Monomial `h^α = ∏ᵢ hᵢ^{αᵢ}` as a complex scalar for `h ∈ ℝ^m`. -/
def realMonomial {m : ℕ} (α : Fin m → ℕ) (h : EuclideanSpace ℝ (Fin m)) : ℂ :=
  ∏ i : Fin m, (h i : ℂ) ^ α i

/-- Maximum norm `max_{|α| = k} |∂^α g(x)|` at `x ∈ ℝ^m` (`0` when `{|α| = k}` is empty). -/
noncomputable def maxRealPartDerivNorm {m : ℕ} (k : ℕ)
    (g : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (((midxEq (Fin m) k).sup fun α => ‖realPartDeriv α g x‖₊ : NNReal) : ℝ)

noncomputable def realFirstOrderOps (m : ℕ) : Fin m → FirstOrderOp (EuclideanSpace ℝ (Fin m)) :=
  fun i => ⟨1, EuclideanSpace.single i 1, 0, 0⟩

theorem realPartial_eq_op {m : ℕ} (i : Fin m) (g : EuclideanSpace ℝ (Fin m) → ℂ) :
    realPartial i g = (realFirstOrderOps m i).apply g := by
  funext x
  simp [realPartial, realFirstOrderOps, FirstOrderOp.apply, rdir]

theorem realPartDeriv_eq_foldOp {m : ℕ} (α : Fin m → ℕ) (g : EuclideanSpace ℝ (Fin m) → ℂ) :
    realPartDeriv α g = foldOp (List.finRange m) (realFirstOrderOps m) α g := by
  unfold realPartDeriv foldOp
  have hfun : (fun i h => (realPartial i)^[α i] h) =
      (fun i h => ((realFirstOrderOps m i).apply)^[α i] h) := by
    funext i h
    have : realPartial i = (realFirstOrderOps m i).apply := funext (realPartial_eq_op i)
    rw [this]
  rw [hfun]

@[simp] theorem realPartDeriv_zero {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℂ) :
    realPartDeriv 0 g = g := by
  rw [realPartDeriv_eq_foldOp, foldOp_zero]

theorem realPartDeriv_contDiffOn {m : ℕ} {α : Fin m → ℕ} {r : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℂ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hg : ContDiffOn ℝ (r + midxAbs α : ℕ) g Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ (r : ℕ) (realPartDeriv α g) Ω := by
  rw [realPartDeriv_eq_foldOp]
  refine foldOp_contDiffOn (realFirstOrderOps m) α (List.finRange m) r ?_ hΩ
  rwa [list_map_sum_eq_midxAbs (List.nodup_finRange m) (fun i => List.mem_finRange i) α]

theorem fderiv_eq_sum_realPartial {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℂ)
    (x h : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ g x h = ∑ i : Fin m, (h i : ℂ) * (realFirstOrderOps m i).apply g x := by
  have heq : h = ∑ i : Fin m, h i • EuclideanSpace.single i (1 : ℝ) := by
    apply (WithLp.equiv 2 (Fin m → ℝ)).injective
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [heq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Complex.real_smul, ← realPartial_eq_op, realPartial]

/-- Real multivariate Taylor formula with integral remainder on `ℝ^m` (`k ≥ 1`). -/
theorem real_taylor_integral_remainder {m k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    {g : EuclideanSpace ℝ (Fin m) → ℂ} (hg : ContDiffOn ℝ (k : ℕ) g Ω)
    {x₀ x : EuclideanSpace ℝ (Fin m)} (hseg : segment ℝ x₀ x ⊆ Ω) :
    g x - (∑ α ∈ midxLt (Fin m) k,
        (realPartDeriv α g x₀ / (midxFact α : ℂ)) * realMonomial α (x - x₀)) =
      ∑ α ∈ midxEq (Fin m) k,
        realMonomial α (x - x₀) *
          (((k : ℂ) / (midxFact α : ℂ)) *
            ∫ t in (0 : ℝ)..1,
              ((1 - t) ^ (k - 1) : ℝ) • realPartDeriv α g (x₀ + t • (x - x₀))) := by
  obtain ⟨N, rfl⟩ : ∃ N, k = N + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have h := taylor_integral_foldOp (List.finRange m) (List.nodup_finRange m)
    (fun i => List.mem_finRange i) (realFirstOrderOps m) (fun i v => (v i : ℂ))
    fderiv_eq_sum_realPartial hΩ hg hseg
  rw [sum_range_midxEq] at h
  simpa only [← realPartDeriv_eq_foldOp, realMonomial, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one] using h

theorem norm_realMonomial_le {m : ℕ} (α : Fin m → ℕ) (h : EuclideanSpace ℝ (Fin m)) :
    ‖realMonomial α h‖ ≤ ‖h‖ ^ midxAbs α := by
  simp only [realMonomial, norm_prod, norm_pow, Complex.norm_real]
  calc (∏ i : Fin m, ‖h i‖ ^ α i)
      ≤ ∏ i : Fin m, ‖h‖ ^ α i := by
        gcongr with i
        exact PiLp.norm_apply_le h i
    _ = ‖h‖ ^ midxAbs α := by
        rw [Finset.prod_pow_eq_pow_sum, midxAbs]

/-- Quantitative real Taylor remainder bound given any bound `M ≥ 0` on order-`k` partials along
the segment `[x₀, x]`. -/
theorem real_taylor_remainder_bound {m k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    {g : EuclideanSpace ℝ (Fin m) → ℂ} (hg : ContDiffOn ℝ (k : ℕ) g Ω)
    {x₀ x : EuclideanSpace ℝ (Fin m)} (hseg : segment ℝ x₀ x ⊆ Ω)
    {M : ℝ}
    (hM : ∀ y ∈ segment ℝ x₀ x, ∀ α : Fin m → ℕ, midxAbs α = k → ‖realPartDeriv α g y‖ ≤ M) :
    ‖g x - ∑ α ∈ midxLt (Fin m) k,
        (realPartDeriv α g x₀ / (midxFact α : ℂ)) * realMonomial α (x - x₀)‖ ≤
      ((m : ℝ) ^ k / (k.factorial : ℝ) * M) * ‖x - x₀‖ ^ k := by
  rw [real_taylor_integral_remainder hk hΩ hg hseg]
  calc ‖∑ α ∈ midxEq (Fin m) k, realMonomial α (x - x₀) *
          (((k : ℂ) / (midxFact α : ℂ)) *
            ∫ t in (0 : ℝ)..1,
              ((1 - t) ^ (k - 1) : ℝ) • realPartDeriv α g (x₀ + t • (x - x₀)))‖
      ≤ ∑ α ∈ midxEq (Fin m) k,
          ‖realMonomial α (x - x₀)‖ * ((k : ℝ) / (midxFact α : ℝ) *
            ‖∫ t in (0 : ℝ)..1,
              ((1 - t) ^ (k - 1) : ℝ) • realPartDeriv α g (x₀ + t • (x - x₀))‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        simp only [norm_mul, norm_div, Complex.norm_natCast]
        rfl
    _ ≤ ∑ α ∈ midxEq (Fin m) k,
          ‖x - x₀‖ ^ k * ((k : ℝ) / (midxFact α : ℝ) * ((1 / (k : ℝ)) * M)) := by
        refine Finset.sum_le_sum fun α hα => ?_
        rw [mem_midxEq] at hα
        have hmono : ‖realMonomial α (x - x₀)‖ ≤ ‖x - x₀‖ ^ k := by
          simpa [hα] using norm_realMonomial_le α (x - x₀)
        have hint : ‖∫ t in (0 : ℝ)..1,
            ((1 - t) ^ (k - 1) : ℝ) • realPartDeriv α g (x₀ + t • (x - x₀))‖ ≤
            (1 / (k : ℝ)) * M := by
          have hbound_ae : ∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
              ‖((1 - t) ^ (k - 1) : ℝ) • realPartDeriv α g (x₀ + t • (x - x₀))‖ ≤
                (1 - t) ^ (k - 1) * M := by
            intro t ht
            have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
            exact mul_le_mul_of_nonneg_left
              (hM _ (add_smul_sub_mem_segment htIcc) α hα)
              (pow_nonneg (sub_nonneg.mpr ht.2) _)
          have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
            zero_le_one (Filter.Eventually.of_forall hbound_ae)
            ((by fun_prop : Continuous fun t : ℝ => (1 - t) ^ (k - 1) * M).intervalIntegrable 0 1)
          rw [intervalIntegral.integral_mul_const, integral_one_sub_pow (k - 1)] at hle
          have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
          rwa [hk_cast] at hle
        exact mul_le_mul hmono
          (mul_le_mul_of_nonneg_left hint (by positivity))
          (by positivity) (by positivity)
    _ = ((m : ℝ) ^ k / (k.factorial : ℝ) * M) * ‖x - x₀‖ ^ k := by
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast ( by omega : k ≠ 0)
        have hfact_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have hsum := sum_midxEq_factorial_div_midxFact (Fin m) k
        have hcard : (Fintype.card (Fin m) : ℝ) = (m : ℝ) := by simp
        rw [hcard] at hsum
        calc (∑ α ∈ midxEq (Fin m) k,
              ‖x - x₀‖ ^ k * ((k : ℝ) / (midxFact α : ℝ) * (1 / (k : ℝ) * M)))
            = ((∑ α ∈ midxEq (Fin m) k, (k.factorial : ℝ) / (midxFact α : ℝ)) /
                (k.factorial : ℝ) * M) * ‖x - x₀‖ ^ k := by
              rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ => ?_
              field_simp
          _ = ((m : ℝ) ^ k / (k.factorial : ℝ) * M) * ‖x - x₀‖ ^ k := by rw [hsum]

theorem le_maxRealPartDerivNorm {m k : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) {α : Fin m → ℕ} (hα : midxAbs α = k) :
    ‖realPartDeriv α g x‖ ≤ maxRealPartDerivNorm k g x := by
  unfold maxRealPartDerivNorm
  exact_mod_cast Finset.le_sup (f := fun β => ‖realPartDeriv β g x‖₊) (mem_midxEq.mpr hα)

theorem maxRealPartDerivNorm_nonneg {m k : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ maxRealPartDerivNorm k g x := by
  unfold maxRealPartDerivNorm
  exact NNReal.coe_nonneg _

theorem continuousOn_maxRealPartDerivNorm {m k : ℕ} {P : Type*} [TopologicalSpace P]
    {S : Set (EuclideanSpace ℝ (Fin m) × P)}
    {f : EuclideanSpace ℝ (Fin m) × P → ℂ}
    (hcont : ∀ α : Fin m → ℕ, midxAbs α = k →
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × P =>
        realPartDeriv α (fun y => f (y, q.2)) q.1) S) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × P =>
      maxRealPartDerivNorm k (fun y => f (y, q.2)) q.1) S := by
  unfold maxRealPartDerivNorm
  suffices hnn : ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × P =>
      (midxEq (Fin m) k).sup fun α => ‖realPartDeriv α (fun y => f (y, q.2)) q.1‖₊) S from
    NNReal.continuous_coe.comp_continuousOn hnn
  have hall : ∀ α ∈ midxEq (Fin m) k,
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × P =>
        ‖realPartDeriv α (fun y => f (y, q.2)) q.1‖₊) S :=
    fun α hα => (hcont α (mem_midxEq.mp hα)).nnnorm
  revert hall
  refine Finset.induction_on (midxEq (Fin m) k) ?_ ?_
  · intro _; exact continuousOn_const
  · intro a s ha ih hall
    simp only [Finset.sup_insert]
    exact (hall a (Finset.mem_insert_self a s)).sup
      (ih fun b hb => hall b (Finset.mem_insert_of_mem hb))

/-- Real Taylor's theorem uniform in a compact parameter space `P` (`found:taylor` part (a)). -/
theorem real_taylor_uniform_param {m k : ℕ} (hk : 1 ≤ k)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {P : Type*} [MetricSpace P] [CompactSpace P]
    {f : EuclideanSpace ℝ (Fin m) × P → ℂ}
    (hf_x : ∀ p : P, ContDiffOn ℝ (k : ℕ) (fun x => f (x, p)) Ω)
    (hf_cont : ∀ α : Fin m → ℕ, midxAbs α ≤ k →
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × P =>
        realPartDeriv α (fun y => f (y, q.2)) q.1) (Ω ×ˢ Set.univ)) :
    ∀ x₀ ∈ K, ∀ x ∈ K, ∀ p : P,
      ‖f (x, p) - ∑ α ∈ midxLt (Fin m) k,
          (realPartDeriv α (fun y => f (y, p)) x₀ / (midxFact α : ℂ)) *
            realMonomial α (x - x₀)‖ ≤
        ((m : ℝ) ^ k / (k.factorial : ℝ) *
          sSup ((fun q : EuclideanSpace ℝ (Fin m) × P =>
            maxRealPartDerivNorm k (fun y => f (y, q.2)) q.1) '' (K ×ˢ Set.univ))) *
          ‖x - x₀‖ ^ k := by
  intro x₀ hx₀ x hx p
  set φ : EuclideanSpace ℝ (Fin m) × P → ℝ :=
    fun q => maxRealPartDerivNorm k (fun y => f (y, q.2)) q.1
  have hφ_cont : ContinuousOn φ (K ×ˢ Set.univ) := by
    refine (continuousOn_maxRealPartDerivNorm fun α hα =>
      hf_cont α (le_of_eq hα)).mono ?_
    exact Set.prod_mono hKΩ (subset_refl _)
  have hKP_comp : IsCompact (K ×ˢ (Set.univ : Set P)) := hK_comp.prod isCompact_univ
  have hbdd : BddAbove (φ '' (K ×ˢ Set.univ)) := (hKP_comp.image_of_continuousOn hφ_cont).bddAbove
  have hsegK : segment ℝ x₀ x ⊆ K := hK_conv.segment_subset hx₀ hx
  refine real_taylor_remainder_bound hk hΩ (hf_x p) (hsegK.trans hKΩ) ?_
  intro y hy α hα
  exact le_trans (le_maxRealPartDerivNorm _ y hα)
    (le_csSup hbdd ⟨(y, p), ⟨hsegK hy, Set.mem_univ p⟩, rfl⟩)

/-- Vanishing-jet corollary of real Taylor (`found:taylor` part (a), second sentence). -/
theorem real_taylor_vanish_bound {m k : ℕ} (hk : 1 ≤ k)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {g : EuclideanSpace ℝ (Fin m) → ℂ} (hg : ContDiffOn ℝ (k : ℕ) g Ω)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ K)
    (hvanish : ∀ α : Fin m → ℕ, midxAbs α < k → realPartDeriv α g x₀ = 0) :
    ∃ C > 0, ∀ x ∈ K, ‖g x‖ ≤ C * ‖x - x₀‖ ^ k := by
  have hf_cont : ∀ α : Fin m → ℕ, midxAbs α ≤ k →
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × Unit => realPartDeriv α g q.1)
        (Ω ×ˢ Set.univ) := by
    intro α hα
    have hcd0 : ContDiffOn ℝ (0 : ℕ) (realPartDeriv α g) Ω := by
      refine realPartDeriv_contDiffOn (r := 0) (hg.of_le ?_) hΩ
      norm_cast; omega
    exact (contDiffOn_zero.mp hcd0).comp continuousOn_fst (fun q hq => hq.1)
  have hmain := real_taylor_uniform_param (P := Unit) (f := fun q => g q.1)
    hk hΩ hKΩ hK_conv hK_comp (fun _ => hg) hf_cont x₀ hx₀
  set C₀ := (m : ℝ) ^ k / (k.factorial : ℝ) *
    sSup ((fun q : EuclideanSpace ℝ (Fin m) × Unit => maxRealPartDerivNorm k g q.1) ''
      (K ×ˢ Set.univ))
  have hC₀_nonneg : 0 ≤ C₀ := by
    have hφ_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × Unit =>
        maxRealPartDerivNorm k g q.1) (K ×ˢ Set.univ) :=
      (continuousOn_maxRealPartDerivNorm (f := fun q : _ × Unit => g q.1)
        fun α hα => hf_cont α (le_of_eq hα)).mono (Set.prod_mono hKΩ (subset_refl _))
    have hbdd : BddAbove ((fun q : EuclideanSpace ℝ (Fin m) × Unit =>
        maxRealPartDerivNorm k g q.1) '' (K ×ˢ Set.univ)) :=
      ((hK_comp.prod isCompact_univ).image_of_continuousOn hφ_cont).bddAbove
    have hsup_nn : 0 ≤ sSup ((fun q : EuclideanSpace ℝ (Fin m) × Unit =>
        maxRealPartDerivNorm k g q.1) '' (K ×ˢ Set.univ)) :=
      le_trans (maxRealPartDerivNorm_nonneg _ _)
        (le_csSup hbdd ⟨(x₀, ()), ⟨hx₀, Set.mem_univ ()⟩, rfl⟩)
    exact mul_nonneg (by positivity) hsup_nn
  refine ⟨C₀ + 1, by linarith, fun x hx => ?_⟩
  have hsum0 : (∑ α ∈ midxLt (Fin m) k,
      (realPartDeriv α g x₀ / (midxFact α : ℂ)) * realMonomial α (x - x₀)) = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [mem_midxLt] at hα
    simp [hvanish α hα]
  have hx_bound := hmain x hx ()
  rw [hsum0, sub_zero] at hx_bound
  exact hx_bound.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end RealTaylor

/-! ### 4. Wirtinger multi-index calculus and Taylor's formula on `ℂ^n` -/

section WirtingerTaylor

def enumSum (n : ℕ) : List (Fin n ⊕ Fin n) :=
  (List.finRange n).map Sum.inl ++ (List.finRange n).map Sum.inr

theorem nodup_enumSum (n : ℕ) : (enumSum n).Nodup := by
  unfold enumSum
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange n).map Sum.inl_injective,
    (List.nodup_finRange n).map Sum.inr_injective, ?_⟩
  intro x hx y hy hxy
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
  cases hxy

theorem mem_enumSum {n : ℕ} (s : Fin n ⊕ Fin n) : s ∈ enumSum n := by
  unfold enumSum
  cases s with
  | inl j => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j))
  | inr j => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))

noncomputable def wirtFirstOrderOps (n : ℕ) : Fin n ⊕ Fin n → FirstOrderOp (Cn n)
  | Sum.inl j => ⟨1 / 2, Cn.e j, -Complex.I / 2, Complex.I • Cn.e j⟩
  | Sum.inr j => ⟨1 / 2, Cn.e j, Complex.I / 2, Complex.I • Cn.e j⟩

theorem dz_eq_wirtOp {n : ℕ} (j : Fin n) (f : Cn n → ℂ) :
    dz j f = (wirtFirstOrderOps n (Sum.inl j)).apply f := by
  funext x
  simp only [dz, dzDir, wirtFirstOrderOps, FirstOrderOp.apply, rdir]
  ring

theorem dzbar_eq_wirtOp {n : ℕ} (j : Fin n) (f : Cn n → ℂ) :
    dzbar j f = (wirtFirstOrderOps n (Sum.inr j)).apply f := by
  funext x
  simp only [dzbar, dzbarDir, wirtFirstOrderOps, FirstOrderOp.apply, rdir]
  ring

theorem wirt_eq_foldOp {n : ℕ} (α β : Fin n → ℕ) (f : Cn n → ℂ) :
    wirt α β f = foldOp (enumSum n) (wirtFirstOrderOps n) (Sum.elim α β) f := by
  simp only [wirt, wirtDir, enumSum, foldOp, List.foldr_append, List.foldr_map,
    Sum.elim_inl, Sum.elim_inr]
  have h1 : (fun j (g : Cn n → ℂ) => (dzDir (Cn.e j))^[α j] g) =
      (fun j (g : Cn n → ℂ) => ((wirtFirstOrderOps n (Sum.inl j)).apply)^[α j] g) := by
    funext j g
    have : dzDir (Cn.e j) = (wirtFirstOrderOps n (Sum.inl j)).apply := funext (dz_eq_wirtOp j)
    rw [this]
  have h2 : (fun j (g : Cn n → ℂ) => (dzbarDir (Cn.e j))^[β j] g) =
      (fun j (g : Cn n → ℂ) => ((wirtFirstOrderOps n (Sum.inr j)).apply)^[β j] g) := by
    funext j g
    have : dzbarDir (Cn.e j) = (wirtFirstOrderOps n (Sum.inr j)).apply := funext (dzbar_eq_wirtOp j)
    rw [this]
  rw [h1, h2]

theorem wirt_contDiffOn {n : ℕ} {α β : Fin n → ℕ} {r : ℕ} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ (r + (midxAbs α + midxAbs β) : ℕ) f U) (hU : IsOpen U) :
    ContDiffOn ℝ (r : ℕ) (wirt α β f) U := by
  rw [wirt_eq_foldOp]
  refine foldOp_contDiffOn (wirtFirstOrderOps n) (Sum.elim α β) (enumSum n) r ?_ hU
  rwa [list_map_sum_eq_midxAbs (nodup_enumSum n) mem_enumSum, midxAbs_sumElim]

theorem wirt_contDiffOn_top {n : ℕ} {α β : Fin n → ℕ} {f : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (wirt α β f) U := by
  rw [wirt_eq_foldOp]
  exact foldOp_contDiffOn_top (wirtFirstOrderOps n) (Sum.elim α β) (enumSum n) hf hU

theorem wirt_sub {n : ℕ} {α β : Fin n → ℕ} {f g : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) f U)
    (hg : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) g U)
    (hU : IsOpen U) {x : Cn n} (hx : x ∈ U) :
    wirt α β (fun y => f y - g y) x = wirt α β f x - wirt α β g x := by
  rw [wirt_eq_foldOp, wirt_eq_foldOp, wirt_eq_foldOp]
  have hlen : ((enumSum n).map (Sum.elim α β)).sum = midxAbs α + midxAbs β := by
    rw [list_map_sum_eq_midxAbs (nodup_enumSum n) mem_enumSum, midxAbs_sumElim]
  refine foldOp_sub (wirtFirstOrderOps n) (Sum.elim α β) (enumSum n) ?_ ?_ hU x hx <;>
    rwa [hlen]

theorem dz_wirt {n : ℕ} {α β : Fin n → ℕ} (j : Fin n) {f : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ (midxAbs α + midxAbs β + 1 : ℕ) f U) (hU : IsOpen U)
    {x : Cn n} (hx : x ∈ U) :
    dz j (wirt α β f) x = wirt (α + Pi.single j 1) β f x := by
  rw [dz_eq_wirtOp, wirt_eq_foldOp, wirt_eq_foldOp]
  have hsum_single : Sum.elim α β + Pi.single (Sum.inl j) 1 =
      Sum.elim (α + Pi.single j 1) β := by
    funext s; cases s with
    | inl i =>
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
        simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hne]
    | inr i => simp
  rw [← hsum_single]
  refine apply_foldOp (wirtFirstOrderOps n) (Sum.elim α β) (enumSum n)
    (nodup_enumSum n) (mem_enumSum _) ?_ hU x hx
  rwa [list_map_sum_eq_midxAbs (nodup_enumSum n) mem_enumSum, midxAbs_sumElim]

theorem dzbar_wirt {n : ℕ} {α β : Fin n → ℕ} (j : Fin n) {f : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ (midxAbs α + midxAbs β + 1 : ℕ) f U) (hU : IsOpen U)
    {x : Cn n} (hx : x ∈ U) :
    dzbar j (wirt α β f) x = wirt α (β + Pi.single j 1) f x := by
  rw [dzbar_eq_wirtOp, wirt_eq_foldOp, wirt_eq_foldOp]
  have hsum_single : Sum.elim α β + Pi.single (Sum.inr j) 1 =
      Sum.elim α (β + Pi.single j 1) := by
    funext s; cases s with
    | inl i => simp
    | inr i =>
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr j := fun h => hij (Sum.inr.inj h)
        simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hne]
  rw [← hsum_single]
  refine apply_foldOp (wirtFirstOrderOps n) (Sum.elim α β) (enumSum n)
    (nodup_enumSum n) (mem_enumSum _) ?_ hU x hx
  rwa [list_map_sum_eq_midxAbs (nodup_enumSum n) mem_enumSum, midxAbs_sumElim]

noncomputable def wirtCoeff {n : ℕ} : Fin n ⊕ Fin n → Cn n → ℂ
  | Sum.inl j, w => w j
  | Sum.inr j, w => conj (w j)

theorem fderiv_eq_sum_wirtOps {n : ℕ} (g : Cn n → ℂ) (x w : Cn n) :
    fderiv ℝ g x w = ∑ s : Fin n ⊕ Fin n, wirtCoeff s w * (wirtFirstOrderOps n s).apply g x := by
  rw [← dzDir_add_dzbarDir, dzDir_eq_sum, dzbarDir_eq_sum, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← dz_eq_wirtOp, wirtCoeff, mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← dzbar_eq_wirtOp, wirtCoeff, mul_comm]

/-- Complex monomial `w^α w̄^β = (∏ⱼ wⱼ^{αⱼ}) (∏ⱼ conj(wⱼ)^{βⱼ})` on `ℂ^n`. -/
noncomputable def wirtMonomial {n : ℕ} (α β : Fin n → ℕ) (w : Cn n) : ℂ :=
  (∏ j : Fin n, w j ^ α j) * ∏ j : Fin n, conj (w j) ^ β j

theorem prod_wirtCoeff_eq {n : ℕ} (α β : Fin n → ℕ) (w : Cn n) :
    (∏ s : Fin n ⊕ Fin n, wirtCoeff s w ^ Sum.elim α β s) = wirtMonomial α β w := by
  simp [wirtMonomial, Fintype.prod_sum_type, wirtCoeff]

theorem toFn_zmono_eq_wirtMonomial {n : ℕ} (α β : Fin n → ℕ) (w : Cn n) :
    Catlin.Poly.toFn (Catlin.Poly.zmono α β) w = wirtMonomial α β w := by
  simp [Catlin.Poly.toFn, Catlin.Poly.zeval_mono, wirtMonomial]

/-- The degree-`N` Taylor polynomial `T_N f` centered at `z₀` as an element of `Poly (Fin n)`
(so `Poly.toFn (wirtTaylorPoly N f z₀) (z - z₀)` evaluates the expansion about `z₀`; in particular
at `z₀ = 0`, `Poly.toFn (wirtTaylorPoly N f 0) w = T_N f(w)`). -/
noncomputable def wirtTaylorPoly {n : ℕ} (N : ℕ) (f : Cn n → ℂ) (z₀ : Cn n := 0) :
    Catlin.Poly (Fin n) :=
  ∑ p ∈ biMidxLe n N,
    MvPolynomial.C (wirt p.1 p.2 f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
      Catlin.Poly.zmono p.1 p.2

/-- Explicit constant `C(n, N) = (2n)^{N+1} / (N+1)!` in the Wirtinger Taylor remainder bound. -/
noncomputable def wirtTaylorConst (n N : ℕ) : ℝ :=
  (2 * n : ℝ) ^ (N + 1) / ((N + 1).factorial : ℝ)

/-- Maximum norm `max_{|α|+|β| = k} |D^α D̄^β f(z)|` at `z ∈ ℂ^n`. -/
noncomputable def maxWirtNorm {n : ℕ} (k : ℕ) (f : Cn n → ℂ) (z : Cn n) : ℝ :=
  (((biMidxEq n k).sup fun p => ‖wirt p.1 p.2 f z‖₊ : NNReal) : ℝ)

theorem toFn_wirtTaylorPoly {n : ℕ} (N : ℕ) (f : Cn n → ℂ) (z₀ w : Cn n) :
    Catlin.Poly.toFn (wirtTaylorPoly N f z₀) w =
      ∑ p ∈ biMidxLe n N,
        (wirt p.1 p.2 f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          wirtMonomial p.1 p.2 w := by
  unfold wirtTaylorPoly Catlin.Poly.toFn
  simp only [map_sum, Catlin.Poly.zeval, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact toFn_zmono_eq_wirtMonomial p.1 p.2 w

theorem zcoeff_wirtTaylorPoly {n : ℕ} (N : ℕ) (f : Cn n → ℂ) (z₀ : Cn n) (α β : Fin n → ℕ) :
    Catlin.Poly.zcoeff (wirtTaylorPoly N f z₀) α β =
      if midxAbs α + midxAbs β ≤ N then
        wirt α β f z₀ / ((midxFact α : ℂ) * (midxFact β : ℂ))
      else 0 := by
  classical
  unfold wirtTaylorPoly Catlin.Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      (MvPolynomial.C (wirt p.1 p.2 f z₀ / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
        Catlin.Poly.zmono p.1 p.2).coeff (Catlin.Poly.biIdx α β) =
      if p = (α, β) then wirt α β f z₀ / ((midxFact α : ℂ) * (midxFact β : ℂ)) else 0 := by
    intro p
    rw [MvPolynomial.coeff_C_mul]
    have hm := Catlin.Poly.zcoeff_zmono p.1 p.2 α β
    unfold Catlin.Poly.zcoeff at hm
    rw [hm]
    by_cases hp : p = (α, β)
    · rcases hp with rfl; simp
    · have hne : ¬(p.1 = α ∧ p.2 = β) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
      simp [hp, hne]
  simp_rw [hterm]
  by_cases hle : midxAbs α + midxAbs β ≤ N
  · have hmem : (α, β) ∈ biMidxLe n N := mem_biMidxLe.mpr hle
    simp only [hle, ↓reduceIte]
    rw [Finset.sum_eq_single (α, β)
      (fun b _ hb => by simp [hb]) (fun h => absurd hmem h)]
    simp
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_ne : p ≠ (α, β) := by
      rintro rfl
      exact hle (mem_biMidxLe.mp hp)
    simp [hp_ne]

theorem totalDegree_wirtTaylorPoly_le {n : ℕ} (N : ℕ) (f : Cn n → ℂ) (z₀ : Cn n) :
    (wirtTaylorPoly N f z₀).totalDegree ≤ N := by
  unfold wirtTaylorPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro p hp
  rw [mem_biMidxLe] at hp
  unfold Catlin.Poly.zmono
  rw [MvPolynomial.C_mul_monomial, mul_one]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsum : ((Catlin.Poly.biIdx p.1 p.2).sum fun _ e => e) = midxAbs p.1 + midxAbs p.2 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
    simp [Catlin.Poly.biIdx_inl, Catlin.Poly.biIdx_inr, midxAbs]
  exact hsum.le.trans hp

theorem contDiff_poly_toFn {n : ℕ} (P : Catlin.Poly (Fin n)) :
    ContDiff ℝ ∞ (Catlin.Poly.toFn P) := by
  refine MvPolynomial.induction_on
    (motive := fun Q : Catlin.Poly (Fin n) => ContDiff ℝ ∞ (Catlin.Poly.toFn Q)) P
    (fun c => by
      have hC : Catlin.Poly.toFn (MvPolynomial.C c : Catlin.Poly (Fin n)) = fun _ => c := by
        funext z; simp [Catlin.Poly.toFn]
      rw [hC]; exact contDiff_const)
    (fun p q hp hq => by
      have hadd : Catlin.Poly.toFn (p + q) =
          fun z => Catlin.Poly.toFn p z + Catlin.Poly.toFn q z := by
        funext z; simp [Catlin.Poly.toFn]
      rw [hadd]; exact hp.add hq)
    (fun p s hp => ?_)
  cases s with
  | inl j =>
    have hmul : Catlin.Poly.toFn (p * MvPolynomial.X (Sum.inl j)) =
        fun z => Catlin.Poly.toFn p z * z j := by
      funext z; simp [Catlin.Poly.toFn, Catlin.Poly.zeval]
    rw [hmul]
    have hproj : ContDiff ℝ ∞ (fun z : Cn n => z j) :=
      ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    exact hp.mul hproj
  | inr j =>
    have hmul : Catlin.Poly.toFn (p * MvPolynomial.X (Sum.inr j)) =
        fun z => Catlin.Poly.toFn p z * conj (z j) := by
      funext z; simp [Catlin.Poly.toFn, Catlin.Poly.zeval]
    rw [hmul]
    have hproj : ContDiff ℝ ∞ (fun z : Cn n => conj (z j)) :=
      Complex.conjCLE.contDiff.comp
        (((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
    exact hp.mul hproj

/-- General Wirtinger Taylor formula with integral remainder at an arbitrary basepoint `z₀ ∈ U`
along a segment `[z₀, z] ⊆ U`. -/
theorem wirt_taylor_integral_remainder_at {n N : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f U)
    {z₀ z : Cn n} (hseg : segment ℝ z₀ z ⊆ U) :
    f z - Catlin.Poly.toFn (wirtTaylorPoly N f z₀) (z - z₀) =
      ∑ p ∈ biMidxEq n (N + 1),
        wirtMonomial p.1 p.2 (z - z₀) *
          ((((N : ℂ) + 1) / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            ∫ t in (0 : ℝ)..1,
              ((1 - t) ^ N : ℝ) • wirt p.1 p.2 f (z₀ + t • (z - z₀))) := by
  have h := taylor_integral_foldOp (enumSum n) (nodup_enumSum n) mem_enumSum
    (wirtFirstOrderOps n) wirtCoeff fderiv_eq_sum_wirtOps hU hf hseg
  have hpoly : Catlin.Poly.toFn (wirtTaylorPoly N f z₀) (z - z₀) =
      ∑ j ∈ Finset.range (N + 1), ∑ γ ∈ midxEq (Fin n ⊕ Fin n) j,
        (foldOp (enumSum n) (wirtFirstOrderOps n) γ f z₀ / (midxFact γ : ℂ)) *
          (∏ s : Fin n ⊕ Fin n, wirtCoeff s (z - z₀) ^ γ s) := by
    rw [toFn_wirtTaylorPoly,
      sum_biMidxLe_eq_sum_range (fun a b =>
        (wirt a b f z₀ / ((midxFact a : ℂ) * (midxFact b : ℂ))) * wirtMonomial a b (z - z₀))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_biMidxEq_eq_sum_midxEq (fun a b =>
      (wirt a b f z₀ / ((midxFact a : ℂ) * (midxFact b : ℂ))) * wirtMonomial a b (z - z₀))]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hsplit : Sum.elim (fun i => γ (Sum.inl i)) (fun i => γ (Sum.inr i)) = γ := by
      ext s; cases s <;> rfl
    rw [wirt_eq_foldOp, ← prod_wirtCoeff_eq, ← Nat.cast_mul, ← midxFact_sumElim, hsplit]
  have hrem : (∑ p ∈ biMidxEq n (N + 1),
      wirtMonomial p.1 p.2 (z - z₀) *
        ((((N : ℂ) + 1) / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          ∫ t in (0 : ℝ)..1,
            ((1 - t) ^ N : ℝ) • wirt p.1 p.2 f (z₀ + t • (z - z₀)))) =
      ∑ γ ∈ midxEq (Fin n ⊕ Fin n) (N + 1),
        (∏ s : Fin n ⊕ Fin n, wirtCoeff s (z - z₀) ^ γ s) *
          ((((N : ℂ) + 1) / (midxFact γ : ℂ)) *
            ∫ t in (0 : ℝ)..1,
              ((1 - t) ^ N : ℝ) •
                foldOp (enumSum n) (wirtFirstOrderOps n) γ f (z₀ + t • (z - z₀))) := by
    rw [sum_biMidxEq_eq_sum_midxEq (fun a b =>
      wirtMonomial a b (z - z₀) *
        ((((N : ℂ) + 1) / ((midxFact a : ℂ) * (midxFact b : ℂ))) *
          ∫ t in (0 : ℝ)..1,
            ((1 - t) ^ N : ℝ) • wirt a b f (z₀ + t • (z - z₀))))]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hsplit : Sum.elim (fun i => γ (Sum.inl i)) (fun i => γ (Sum.inr i)) = γ := by
      ext s; cases s <;> rfl
    simp only [wirt_eq_foldOp, ← prod_wirtCoeff_eq, ← Nat.cast_mul, ← midxFact_sumElim, hsplit]
  rw [hpoly, hrem]
  exact h

theorem norm_wirtMonomial_eq {n : ℕ} (α β : Fin n → ℕ) (w : Cn n) :
    ‖wirtMonomial α β w‖ = ∏ j : Fin n, ‖w j‖ ^ (α j + β j) := by
  simp only [wirtMonomial, norm_mul, norm_prod, norm_pow, Complex.norm_conj,
    ← Finset.prod_mul_distrib, pow_add]

theorem le_maxWirtNorm {n k : ℕ} (f : Cn n → ℂ) (z : Cn n) {α β : Fin n → ℕ}
    (h : midxAbs α + midxAbs β = k) :
    ‖wirt α β f z‖ ≤ maxWirtNorm k f z := by
  unfold maxWirtNorm
  have hmem : (α, β) ∈ biMidxEq n k := mem_biMidxEq.mpr h
  exact_mod_cast Finset.le_sup
    (f := fun p : (Fin n → ℕ) × (Fin n → ℕ) => ‖wirt p.1 p.2 f z‖₊) hmem

theorem maxWirtNorm_nonneg {n k : ℕ} (f : Cn n → ℂ) (z : Cn n) : 0 ≤ maxWirtNorm k f z := by
  unfold maxWirtNorm
  exact NNReal.coe_nonneg _

theorem bddAbove_wirt_on_segment {n N : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f U)
    {z₀ z : Cn n} (hseg : segment ℝ z₀ z ⊆ U)
    {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β = N + 1) :
    BddAbove ((fun u => ‖wirt α β f u‖) '' segment ℝ z₀ z) := by
  have hseg_comp : IsCompact (segment ℝ z₀ z) := by
    have heq : segment ℝ z₀ z = (fun t : ℝ => z₀ + t • (z - z₀)) '' Set.Icc (0 : ℝ) 1 := by
      ext u
      constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
        have ha' : a = 1 - b := by linarith
        subst ha'; module
      · rintro ⟨t, ht, rfl⟩
        exact add_smul_sub_mem_segment ht
    rw [heq]
    exact isCompact_Icc.image (by fun_prop)
  have hcd0 : ContDiffOn ℝ (0 : ℕ) (wirt α β f) U := by
    refine wirt_contDiffOn (r := 0) ?_ hU
    rwa [zero_add, hαβ]
  have hcont : ContinuousOn (fun u => ‖wirt α β f u‖) (segment ℝ z₀ z) :=
    ((contDiffOn_zero.mp hcd0).mono hseg).norm
  exact (hseg_comp.image_of_continuousOn hcont).bddAbove

theorem bddAbove_maxWirtNorm_on_segment {n N : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f U)
    {z₀ z : Cn n} (hseg : segment ℝ z₀ z ⊆ U) :
    BddAbove ((fun u => maxWirtNorm (N + 1) f u) '' segment ℝ z₀ z) := by
  have hseg_comp : IsCompact (segment ℝ z₀ z) := by
    have heq : segment ℝ z₀ z = (fun t : ℝ => z₀ + t • (z - z₀)) '' Set.Icc (0 : ℝ) 1 := by
      ext u
      constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
        have ha' : a = 1 - b := by linarith
        subst ha'; module
      · rintro ⟨t, ht, rfl⟩
        exact add_smul_sub_mem_segment ht
    rw [heq]
    exact isCompact_Icc.image (by fun_prop)
  have hcont : ContinuousOn (fun u => maxWirtNorm (N + 1) f u) (segment ℝ z₀ z) := by
    unfold maxWirtNorm
    suffices hnn : ContinuousOn (fun u =>
        (biMidxEq n (N + 1)).sup fun p => ‖wirt p.1 p.2 f u‖₊) (segment ℝ z₀ z) from
      NNReal.continuous_coe.comp_continuousOn hnn
    have hall : ∀ p ∈ biMidxEq n (N + 1),
        ContinuousOn (fun u => ‖wirt p.1 p.2 f u‖₊) (segment ℝ z₀ z) := by
      intro p hp
      rw [mem_biMidxEq] at hp
      have hcd0 : ContDiffOn ℝ (0 : ℕ) (wirt p.1 p.2 f) U := by
        refine wirt_contDiffOn (r := 0) ?_ hU
        rwa [zero_add, hp]
      exact ((contDiffOn_zero.mp hcd0).mono hseg).nnnorm
    revert hall
    refine Finset.induction_on (biMidxEq n (N + 1)) ?_ ?_
    · intro _; exact continuousOn_const
    · intro a s ha ih hall
      simp only [Finset.sup_insert]
      exact (hall a (Finset.mem_insert_self a s)).sup
        (ih fun b hb => hall b (Finset.mem_insert_of_mem hb))
  exact (hseg_comp.image_of_continuousOn hcont).bddAbove

/-- Coordinatewise Wirtinger Taylor remainder bound at arbitrary basepoint `z₀`. -/
theorem wirt_taylor_coord_bound_at {n N : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f U)
    {z₀ z : Cn n} (hseg : segment ℝ z₀ z ⊆ U) :
    ‖f z - Catlin.Poly.toFn (wirtTaylorPoly N f z₀) (z - z₀)‖ ≤
      ∑ p ∈ biMidxEq n (N + 1),
        (∏ j : Fin n, ‖(z - z₀) j‖ ^ (p.1 j + p.2 j)) *
          ((1 / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) *
            sSup ((fun u => ‖wirt p.1 p.2 f u‖) '' segment ℝ z₀ z)) := by
  rw [wirt_taylor_integral_remainder_at hU hf hseg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [mem_biMidxEq] at hp
  rw [norm_mul, norm_wirtMonomial_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hcastN : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
    have : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hcastN]
  set M_p := sSup ((fun u => ‖wirt p.1 p.2 f u‖) '' segment ℝ z₀ z)
  have hbdd := bddAbove_wirt_on_segment hU hf hseg hp
  have hint : ‖∫ t in (0 : ℝ)..1, ((1 - t) ^ N : ℝ) • wirt p.1 p.2 f (z₀ + t • (z - z₀))‖ ≤
      (1 / ((N : ℝ) + 1)) * M_p := by
    have hbound_ae : ∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
        ‖((1 - t) ^ N : ℝ) • wirt p.1 p.2 f (z₀ + t • (z - z₀))‖ ≤ (1 - t) ^ N * M_p := by
      intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
      exact mul_le_mul_of_nonneg_left
        (le_csSup hbdd ⟨_, add_smul_sub_mem_segment htIcc, rfl⟩)
        (pow_nonneg (sub_nonneg.mpr ht.2) _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      zero_le_one (Filter.Eventually.of_forall hbound_ae)
      ((by fun_prop : Continuous fun t : ℝ => (1 - t) ^ N * M_p).intervalIntegrable 0 1)
    rwa [intervalIntegral.integral_mul_const, integral_one_sub_pow N] at hle
  calc ((N : ℝ) + 1) / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ)) *
        ‖∫ t in (0 : ℝ)..1, ((1 - t) ^ N : ℝ) • wirt p.1 p.2 f (z₀ + t • (z - z₀))‖
      ≤ ((N : ℝ) + 1) / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ)) *
          ((1 / ((N : ℝ) + 1)) * M_p) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = (1 / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) * M_p := by
        have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp

/-- Euclidean-norm Wirtinger Taylor remainder bound at arbitrary basepoint `z₀`. -/
theorem wirt_taylor_norm_bound_at {n N : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f U)
    {z₀ z : Cn n} (hseg : segment ℝ z₀ z ⊆ U) :
    ‖f z - Catlin.Poly.toFn (wirtTaylorPoly N f z₀) (z - z₀)‖ ≤
      wirtTaylorConst n N * ‖z - z₀‖ ^ (N + 1) *
        sSup ((fun u => maxWirtNorm (N + 1) f u) '' segment ℝ z₀ z) := by
  set S := sSup ((fun u => maxWirtNorm (N + 1) f u) '' segment ℝ z₀ z)
  have hbddS := bddAbove_maxWirtNorm_on_segment hU hf hseg
  have hS_nn : 0 ≤ S :=
    le_trans (maxWirtNorm_nonneg f z₀) (le_csSup hbddS ⟨z₀, left_mem_segment ℝ z₀ z, rfl⟩)
  refine (wirt_taylor_coord_bound_at hU hf hseg).trans ?_
  calc (∑ p ∈ biMidxEq n (N + 1),
        (∏ j : Fin n, ‖(z - z₀) j‖ ^ (p.1 j + p.2 j)) *
          ((1 / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) *
            sSup ((fun u => ‖wirt p.1 p.2 f u‖) '' segment ℝ z₀ z)))
      ≤ ∑ p ∈ biMidxEq n (N + 1),
          ‖z - z₀‖ ^ (N + 1) * ((1 / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) * S) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [mem_biMidxEq] at hp
        have hprod : (∏ j : Fin n, ‖(z - z₀) j‖ ^ (p.1 j + p.2 j)) ≤ ‖z - z₀‖ ^ (N + 1) := by
          calc (∏ j : Fin n, ‖(z - z₀) j‖ ^ (p.1 j + p.2 j))
              ≤ ∏ j : Fin n, ‖z - z₀‖ ^ (p.1 j + p.2 j) := by
                gcongr with j
                exact PiLp.norm_apply_le (z - z₀) j
            _ = ‖z - z₀‖ ^ (N + 1) := by
                rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
                change ‖z - z₀‖ ^ (midxAbs p.1 + midxAbs p.2) = _
                rw [hp]
        have hsup_le : sSup ((fun u => ‖wirt p.1 p.2 f u‖) '' segment ℝ z₀ z) ≤ S := by
          refine csSup_le ⟨_, ⟨z₀, left_mem_segment ℝ z₀ z, rfl⟩⟩ ?_
          rintro _ ⟨u, hu, rfl⟩
          exact le_trans (le_maxWirtNorm f u hp) (le_csSup hbddS ⟨u, hu, rfl⟩)
        have hsup_nn : 0 ≤ sSup ((fun u => ‖wirt p.1 p.2 f u‖) '' segment ℝ z₀ z) :=
          le_trans (norm_nonneg _)
            (le_csSup (bddAbove_wirt_on_segment hU hf hseg hp)
              ⟨z₀, left_mem_segment ℝ z₀ z, rfl⟩)
        exact mul_le_mul hprod
          (mul_le_mul_of_nonneg_left hsup_le (by positivity))
          (by positivity) (by positivity)
    _ = wirtTaylorConst n N * ‖z - z₀‖ ^ (N + 1) * S := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_biMidxEq_inv_midxFact, wirtTaylorConst]
        ring

/-- Sup-norm (`ℓ^∞` coordinate bound `∀ j, ‖(z - z₀) j‖ ≤ η`) Wirtinger Taylor remainder bound
at arbitrary basepoint `z₀`, directly serving `found:taylor-wirtinger` as well. -/
theorem wirt_taylor_sup_bound_at {n N : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f U)
    {z₀ z : Cn n} (hseg : segment ℝ z₀ z ⊆ U)
    {η M : ℝ} (hη0 : 0 ≤ η) (hη : ∀ j : Fin n, ‖(z - z₀) j‖ ≤ η)
    (hM : ∀ u ∈ segment ℝ z₀ z, ∀ α β : Fin n → ℕ,
      midxAbs α + midxAbs β = N + 1 → ‖wirt α β f u‖ ≤ M) :
    ‖f z - Catlin.Poly.toFn (wirtTaylorPoly N f z₀) (z - z₀)‖ ≤
      wirtTaylorConst n N * M * η ^ (N + 1) := by
  refine (wirt_taylor_coord_bound_at hU hf hseg).trans ?_
  calc (∑ p ∈ biMidxEq n (N + 1),
        (∏ j : Fin n, ‖(z - z₀) j‖ ^ (p.1 j + p.2 j)) *
          ((1 / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) *
            sSup ((fun u => ‖wirt p.1 p.2 f u‖) '' segment ℝ z₀ z)))
      ≤ ∑ p ∈ biMidxEq n (N + 1),
          η ^ (N + 1) * ((1 / ((midxFact p.1 : ℝ) * (midxFact p.2 : ℝ))) * M) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [mem_biMidxEq] at hp
        have hprod : (∏ j : Fin n, ‖(z - z₀) j‖ ^ (p.1 j + p.2 j)) ≤ η ^ (N + 1) := by
          calc (∏ j : Fin n, ‖(z - z₀) j‖ ^ (p.1 j + p.2 j))
              ≤ ∏ j : Fin n, η ^ (p.1 j + p.2 j) := by
                gcongr with j
                exact hη j
            _ = η ^ (N + 1) := by
                rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
                change η ^ (midxAbs p.1 + midxAbs p.2) = _
                rw [hp]
        have hsup_le : sSup ((fun u => ‖wirt p.1 p.2 f u‖) '' segment ℝ z₀ z) ≤ M := by
          refine csSup_le ⟨_, ⟨z₀, left_mem_segment ℝ z₀ z, rfl⟩⟩ ?_
          rintro _ ⟨u, hu, rfl⟩
          exact hM u hu p.1 p.2 hp
        have hsup_nn : 0 ≤ sSup ((fun u => ‖wirt p.1 p.2 f u‖) '' segment ℝ z₀ z) :=
          le_trans (norm_nonneg _)
            (le_csSup (bddAbove_wirt_on_segment hU hf hseg hp)
              ⟨z₀, left_mem_segment ℝ z₀ z, rfl⟩)
        exact mul_le_mul hprod
          (mul_le_mul_of_nonneg_left hsup_le (by positivity))
          (by positivity) (by positivity)
    _ = wirtTaylorConst n N * M * η ^ (N + 1) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_biMidxEq_inv_midxFact, wirtTaylorConst]
        ring

end WirtingerTaylor

/-! ### 5. Uniqueness of Taylor polynomials and derivatives of the remainder -/

section RemainderAndUniqueness

private noncomputable def reMvPoly {σ : Type*} (S : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ S.support, MvPolynomial.monomial d (S.coeff d).re

private noncomputable def imMvPoly {σ : Type*} (S : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ S.support, MvPolynomial.monomial d (S.coeff d).im

private theorem coeff_reMvPoly {σ : Type*} [DecidableEq σ] (S : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (reMvPoly S).coeff d = (S.coeff d).re := by
  classical
  simp only [reMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ S.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd; simp [hbd]
    · intro h; exact absurd hd h
  · rw [Finset.sum_eq_zero]
    · simp only [MvPolynomial.mem_support_iff, not_not] at hd
      simp [hd]
    · intro b hb
      have hbd : b ≠ d := fun h => hd (h ▸ hb)
      simp [hbd]

private theorem coeff_imMvPoly {σ : Type*} [DecidableEq σ] (S : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (imMvPoly S).coeff d = (S.coeff d).im := by
  classical
  simp only [imMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ S.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd; simp [hbd]
    · intro h; exact absurd hd h
  · rw [Finset.sum_eq_zero]
    · simp only [MvPolynomial.mem_support_iff, not_not] at hd
      simp [hd]
    · intro b hb
      have hbd : b ≠ d := fun h => hd (h ▸ hb)
      simp [hbd]

private theorem eval_reMvPoly {σ : Type*} (S : MvPolynomial σ ℂ) (r : σ → ℝ) :
    MvPolynomial.eval r (reMvPoly S) = (MvPolynomial.eval (fun s => (r s : ℂ)) S).re := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  have hsub : (reMvPoly S).support ⊆ S.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_reMvPoly] at hd
    rw [MvPolynomial.mem_support_iff]
    intro h0; simp [h0] at hd
  rw [Finset.sum_subset hsub]
  · rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprod : (∏ i ∈ d.support, (r i : ℂ) ^ d i) =
        (((∏ i ∈ d.support, r i ^ d i) : ℝ) : ℂ) := by simp
    rw [coeff_reMvPoly, hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · intro d _ hd
    rw [MvPolynomial.mem_support_iff, not_not] at hd
    simp [hd]

private theorem eval_imMvPoly {σ : Type*} (S : MvPolynomial σ ℂ) (r : σ → ℝ) :
    MvPolynomial.eval r (imMvPoly S) = (MvPolynomial.eval (fun s => (r s : ℂ)) S).im := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  have hsub : (imMvPoly S).support ⊆ S.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_imMvPoly] at hd
    rw [MvPolynomial.mem_support_iff]
    intro h0; simp [h0] at hd
  rw [Finset.sum_subset hsub]
  · rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprod : (∏ i ∈ d.support, (r i : ℂ) ^ d i) =
        (((∏ i ∈ d.support, r i ^ d i) : ℝ) : ℂ) := by simp
    rw [coeff_imMvPoly, hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · intro d _ hd
    rw [MvPolynomial.mem_support_iff, not_not] at hd
    simp [hd]

private theorem mvPoly_eq_zero_of_eval_real {σ : Type*} (S : MvPolynomial σ ℂ)
    (h : ∀ r : σ → ℝ, MvPolynomial.eval (fun s => (r s : ℂ)) S = 0) : S = 0 := by
  classical
  have hre : reMvPoly S = 0 := MvPolynomial.funext fun r => by
    rw [eval_reMvPoly, h r, Complex.zero_re, map_zero]
  have him : imMvPoly S = 0 := MvPolynomial.funext fun r => by
    rw [eval_imMvPoly, h r, Complex.zero_im, map_zero]
  ext d
  apply Complex.ext
  · have := congrArg (fun P => P.coeff d) hre
    simpa [coeff_reMvPoly] using this
  · have := congrArg (fun P => P.coeff d) him
    simpa [coeff_imMvPoly] using this

/-- A polynomial in `(z, z̄)` vanishes identically as a function on `ℂ^n` iff it is `0`. -/
theorem toFn_eq_zero_iff {n : ℕ} (R : Catlin.Poly (Fin n)) :
    (∀ z : Cn n, Catlin.Poly.toFn R z = 0) ↔ R = 0 := by
  refine ⟨fun h => ?_, fun h z => by subst h; simp [Catlin.Poly.toFn, Catlin.Poly.zeval]⟩
  let ψ : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    Sum.elim
      (fun j => MvPolynomial.X (Sum.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j))
      (fun j => MvPolynomial.X (Sum.inl j) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j))
  let ψInv : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    Sum.elim
      (fun j => MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j)))
      (fun j => MvPolynomial.C (-Complex.I / 2 : ℂ) * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)))
  have hI : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hInv : MvPolynomial.bind₁ ψInv (MvPolynomial.bind₁ ψ R) = R := by
    rw [MvPolynomial.bind₁_bind₁]
    have hcomp : (fun i => MvPolynomial.bind₁ ψInv (ψ i)) = MvPolynomial.X := by
      funext s
      cases s with
      | inl j =>
        simp only [ψ, ψInv, Sum.elim_inl, Sum.elim_inr, map_add, map_mul,
          MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_C_right]
        rw [← mul_assoc, ← MvPolynomial.C_mul, hI]
        have hcalc : MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j)) +
            MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) =
            (MvPolynomial.C (1 / 2 : ℂ) + MvPolynomial.C (1 / 2 : ℂ)) * MvPolynomial.X (Sum.inl j) := by
          ring
        rw [hcalc, ← MvPolynomial.C_add]
        norm_num
      | inr j =>
        simp only [ψ, ψInv, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul,
          MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_C_right]
        rw [← mul_assoc, ← MvPolynomial.C_mul, hI]
        have hcalc : MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j)) -
            MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) =
            (MvPolynomial.C (1 / 2 : ℂ) + MvPolynomial.C (1 / 2 : ℂ)) * MvPolynomial.X (Sum.inr j) := by
          ring
        rw [hcalc, ← MvPolynomial.C_add]
        norm_num
    rw [hcomp, MvPolynomial.bind₁_X_left]
    rfl
  have hS : MvPolynomial.bind₁ ψ R = 0 := by
    apply mvPoly_eq_zero_of_eval_real
    intro r
    change MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun s => (r s : ℂ)) (MvPolynomial.bind₁ ψ R) = 0
    rw [MvPolynomial.eval₂Hom_bind₁]
    let c : Fin n → ℂ := fun j => (r (Sum.inl j) : ℂ) + Complex.I * (r (Sum.inr j) : ℂ)
    have heval : (fun i => MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun s => (r s : ℂ)) (ψ i)) =
        Sum.elim c (fun j => conj (c j)) := by
      funext s
      cases s with
      | inl j =>
        change MvPolynomial.eval (fun s => (r s : ℂ)) (ψ (Sum.inl j)) = c j
        simp [ψ, c]
      | inr j =>
        change MvPolynomial.eval (fun s => (r s : ℂ)) (ψ (Sum.inr j)) = conj (c j)
        simp [ψ, c, sub_eq_add_neg, mul_comm Complex.I]
    rw [heval]
    exact h (Cn.mk c)
  rw [← hInv, hS, map_zero]

theorem toFn_injective {n : ℕ} : Function.Injective (Catlin.Poly.toFn (n := n)) := by
  intro P Q hPQ
  have h0 : ∀ z : Cn n, Catlin.Poly.toFn (P - Q) z = 0 := by
    intro z
    have hz := congrFun hPQ z
    simp only [Catlin.Poly.toFn, Catlin.Poly.zeval, map_sub] at hz ⊢
    exact sub_eq_zero.mpr hz
  exact sub_eq_zero.mp ((toFn_eq_zero_iff (P - Q)).mp h0)

theorem toFn_monomial_smul_real {n : ℕ} (d : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) (t : ℝ) (z : Cn n) :
    Catlin.Poly.toFn (MvPolynomial.monomial d c) (t • z) =
      (t : ℂ) ^ (d.sum fun _ e => e) * Catlin.Poly.toFn (MvPolynomial.monomial d c) z := by
  simp only [Catlin.Poly.toFn, Catlin.Poly.zeval, MvPolynomial.eval_monomial]
  have hcoord : (Sum.elim (fun j => (t • z) j) (fun i => conj ((t • z) i))) =
      fun s => (t : ℂ) * Sum.elim (fun j => z j) (fun i => conj (z i)) s := by
    funext s
    cases s <;> simp [Complex.real_smul]
  rw [hcoord]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- Any polynomial in `(z, z̄)` of total degree `≤ N` that is `O(|z|^{N+1})` as `z → 0` is `0`. -/
theorem poly_eq_zero_of_isBigO {n : ℕ} (N : ℕ) (Q : Catlin.Poly (Fin n))
    (hdeg : Q.totalDegree ≤ N)
    (hbigO : (fun z : Cn n => Catlin.Poly.toFn Q z) =O[𝓝 0] (fun z : Cn n => ‖z‖ ^ (N + 1))) :
    Q = 0 := by
  classical
  by_contra hQ
  have hsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  let degOf : ((Fin n ⊕ Fin n) →₀ ℕ) → ℕ := fun d => d.sum fun _ e => e
  let m : ℕ := Q.support.inf' hsupp degOf
  obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp degOf
  have hm_le_N : m ≤ N := by
    change Q.support.inf' hsupp degOf ≤ N
    rw [hd₀_eq]
    exact (MvPolynomial.le_totalDegree hd₀_mem).trans hdeg
  let S_eq := Q.support.filter fun d => degOf d = m
  let S_gt := Q.support.filter fun d => ¬degOf d = m
  let Q_low : Catlin.Poly (Fin n) := ∑ d ∈ S_eq, MvPolynomial.monomial d (Q.coeff d)
  have hQ_low_ne : Q_low ≠ 0 := by
    intro h0
    have hc : Q_low.coeff d₀ = 0 := by rw [h0]; simp
    simp only [Q_low, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
    have hd₀_S : d₀ ∈ S_eq := Finset.mem_filter.mpr ⟨hd₀_mem, hd₀_eq.symm⟩
    rw [Finset.sum_eq_single d₀ (fun b _ hbd => by simp [hbd]) (fun h => absurd hd₀_S h)] at hc
    simp only [↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp hd₀_mem) hc
  have hex_z : ∃ z : Cn n, Catlin.Poly.toFn Q_low z ≠ 0 := by
    by_contra hall
    exact hQ_low_ne ((toFn_eq_zero_iff Q_low).mp fun z => not_not.mp fun h => hall ⟨z, h⟩)
  obtain ⟨z, hz⟩ := hex_z
  let remFn : ℝ → ℂ := fun t =>
    ∑ d ∈ S_gt, (t : ℂ) ^ (degOf d - (m + 1)) *
      Catlin.Poly.toFn (MvPolynomial.monomial d (Q.coeff d)) z
  have hscale : ∀ t : ℝ, Catlin.Poly.toFn Q (t • z) =
      (t : ℂ) ^ m * (Catlin.Poly.toFn Q_low z + (t : ℂ) * remFn t) := by
    intro t
    conv_lhs => rw [MvPolynomial.as_sum Q]
    have htoFn_sum : ∀ (s : Finset ((Fin n ⊕ Fin n) →₀ ℕ)),
        Catlin.Poly.toFn (∑ d ∈ s, MvPolynomial.monomial d (Q.coeff d)) =
          fun w => ∑ d ∈ s, Catlin.Poly.toFn (MvPolynomial.monomial d (Q.coeff d)) w := by
      intro s; funext w; simp [Catlin.Poly.toFn, Catlin.Poly.zeval]
    rw [htoFn_sum Q.support]
    dsimp only
    rw [← Finset.sum_filter_add_sum_filter_not Q.support (fun d => degOf d = m)]
    change (∑ d ∈ S_eq, Catlin.Poly.toFn (MvPolynomial.monomial d (Q.coeff d)) (t • z)) +
        (∑ d ∈ S_gt, Catlin.Poly.toFn (MvPolynomial.monomial d (Q.coeff d)) (t • z)) = _
    have h1 : (∑ d ∈ S_eq, Catlin.Poly.toFn (MvPolynomial.monomial d (Q.coeff d)) (t • z)) =
        (t : ℂ) ^ m * Catlin.Poly.toFn Q_low z := by
      rw [htoFn_sum S_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [toFn_monomial_smul_real]
      have hd_eq : (d.sum fun _ e => e) = m := (Finset.mem_filter.mp hd).2
      rw [hd_eq]
    have h2 : (∑ d ∈ S_gt, Catlin.Poly.toFn (MvPolynomial.monomial d (Q.coeff d)) (t • z)) =
        (t : ℂ) ^ m * ((t : ℂ) * remFn t) := by
      simp only [remFn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hdQ, hne⟩ := Finset.mem_filter.mp hd
      have hgt : m + 1 ≤ degOf d := by
        have hle := Finset.inf'_le degOf hdQ
        omega
      rw [toFn_monomial_smul_real]
      have hpow : (t : ℂ) ^ (d.sum fun _ e => e) =
          (t : ℂ) ^ m * ((t : ℂ) * (t : ℂ) ^ (degOf d - (m + 1))) := by
        change (t : ℂ) ^ degOf d = _
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      rw [hpow]; ring
    rw [h1, h2, mul_add]
  have htend1 : Filter.Tendsto (fun t : ℝ => Catlin.Poly.toFn Q_low z + (t : ℂ) * remFn t)
      (𝓝[>] (0 : ℝ)) (𝓝 (Catlin.Poly.toFn Q_low z)) := by
    have hcont : Continuous (fun t : ℝ => Catlin.Poly.toFn Q_low z + (t : ℂ) * remFn t) := by
      fun_prop
    exact (hcont.tendsto' (0 : ℝ) (Catlin.Poly.toFn Q_low z) (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := hbigO.bound
  have htend_smul : Filter.Tendsto (fun t : ℝ => t • z) (𝓝 (0 : ℝ)) (𝓝 (0 : Cn n)) := by
    simpa using (by fun_prop : Continuous fun t : ℝ => t • z).tendsto 0
  have hev_bound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖Catlin.Poly.toFn Q_low z + (t : ℂ) * remFn t‖ ≤
        C * ‖z‖ ^ (N + 1) * t ^ (N + 1 - m) := by
    filter_upwards [nhdsWithin_le_nhds (htend_smul.eventually hC), self_mem_nhdsWithin]
      with t ht ht_pos
    have ht0 : (0 : ℝ) < t := ht_pos
    have htm_pos : (0 : ℝ) < t ^ m := pow_pos ht0 m
    have hnorm_eq : ‖Catlin.Poly.toFn Q (t • z)‖ =
        t ^ m * ‖Catlin.Poly.toFn Q_low z + (t : ℂ) * remFn t‖ := by
      rw [hscale t, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have htnorm : ‖‖t • z‖ ^ (N + 1)‖ = t ^ (N + 1) * ‖z‖ ^ (N + 1) := by
      rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
    rw [hnorm_eq, htnorm] at ht
    have hpow_split : t ^ (N + 1) = t ^ m * t ^ (N + 1 - m) := by
      rw [← pow_add]; congr 1; omega
    have ht' : t ^ m * ‖Catlin.Poly.toFn Q_low z + (t : ℂ) * remFn t‖ ≤
        t ^ m * (C * ‖z‖ ^ (N + 1) * t ^ (N + 1 - m)) := by
      calc t ^ m * ‖Catlin.Poly.toFn Q_low z + (t : ℂ) * remFn t‖
          ≤ C * (t ^ (N + 1) * ‖z‖ ^ (N + 1)) := ht
        _ = t ^ m * (C * ‖z‖ ^ (N + 1) * t ^ (N + 1 - m)) := by rw [hpow_split]; ring
    exact le_of_mul_le_mul_left ht' htm_pos
  have htend0 : Filter.Tendsto (fun t : ℝ => Catlin.Poly.toFn Q_low z + (t : ℂ) * remFn t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hev_bound ?_
    have hcont_rhs : Continuous (fun t : ℝ => C * ‖z‖ ^ (N + 1) * t ^ (N + 1 - m)) := by fun_prop
    have h0_rhs : C * ‖z‖ ^ (N + 1) * (0 : ℝ) ^ (N + 1 - m) = 0 := by
      have hne : N + 1 - m ≠ 0 := by omega
      simp [zero_pow hne]
    exact (hcont_rhs.tendsto' (0 : ℝ) 0 h0_rhs).mono_left nhdsWithin_le_nhds
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot (le_refl 0)
  exact hz (tendsto_nhds_unique htend1 htend0)

theorem wirtTaylorPoly_isBigO {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    {N : ℕ} {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f U) :
    (fun z : Cn n => f z - Catlin.Poly.toFn (wirtTaylorPoly N f 0) z) =O[𝓝 0]
      (fun z : Cn n => ‖z‖ ^ (N + 1)) := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  set r := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hcb_sub : Metric.closedBall (0 : Cn n) r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball
  have hcb_comp : IsCompact (Metric.closedBall (0 : Cn n) r) := isCompact_closedBall 0 r
  have hcont : ContinuousOn (fun u => maxWirtNorm (N + 1) f u) (Metric.closedBall 0 r) := by
    unfold maxWirtNorm
    suffices hnn : ContinuousOn (fun u =>
        (biMidxEq n (N + 1)).sup fun p => ‖wirt p.1 p.2 f u‖₊) (Metric.closedBall 0 r) from
      NNReal.continuous_coe.comp_continuousOn hnn
    have hall : ∀ p ∈ biMidxEq n (N + 1),
        ContinuousOn (fun u => ‖wirt p.1 p.2 f u‖₊) (Metric.closedBall 0 r) := by
      intro p hp
      rw [mem_biMidxEq] at hp
      have hcd0 : ContDiffOn ℝ (0 : ℕ) (wirt p.1 p.2 f) U := by
        refine wirt_contDiffOn (r := 0) ?_ hU
        rwa [zero_add, hp]
      exact ((contDiffOn_zero.mp hcd0).mono hcb_sub).nnnorm
    revert hall
    refine Finset.induction_on (biMidxEq n (N + 1)) ?_ ?_
    · intro _; exact continuousOn_const
    · intro a s ha ih hall
      simp only [Finset.sup_insert]
      exact (hall a (Finset.mem_insert_self a s)).sup
        (ih fun b hb => hall b (Finset.mem_insert_of_mem hb))
  obtain ⟨M, hM⟩ := hcb_comp.exists_bound_of_continuousOn hcont
  have hM_nn : 0 ≤ M := le_trans (maxWirtNorm_nonneg f 0)
    (by simpa [Real.norm_of_nonneg (maxWirtNorm_nonneg f 0)] using
      hM 0 (Metric.mem_closedBall_self hr_pos.le))
  refine Asymptotics.IsBigO.of_bound (wirtTaylorConst n N * M) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Cn n) hr_pos] with z hz
  have hz_cb : z ∈ Metric.closedBall (0 : Cn n) r := Metric.ball_subset_closedBall hz
  have hseg_cb : segment ℝ (0 : Cn n) z ⊆ Metric.closedBall (0 : Cn n) r :=
    (convex_closedBall 0 r).segment_subset (Metric.mem_closedBall_self hr_pos.le) hz_cb
  have hb := wirt_taylor_norm_bound_at hU hf (hseg_cb.trans hcb_sub)
  rw [sub_zero] at hb
  have hsup_le : sSup ((fun u => maxWirtNorm (N + 1) f u) '' segment ℝ 0 z) ≤ M := by
    refine csSup_le ⟨_, ⟨0, left_mem_segment ℝ 0 z, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    simpa [Real.norm_of_nonneg (maxWirtNorm_nonneg f u)] using hM u (hseg_cb hu)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖f z - Catlin.Poly.toFn (wirtTaylorPoly N f 0) z‖
      ≤ wirtTaylorConst n N * ‖z‖ ^ (N + 1) *
          sSup ((fun u => maxWirtNorm (N + 1) f u) '' segment ℝ 0 z) := hb
    _ ≤ wirtTaylorConst n N * ‖z‖ ^ (N + 1) * M :=
        mul_le_mul_of_nonneg_left hsup_le (by unfold wirtTaylorConst; positivity)
    _ = (wirtTaylorConst n N * M) * ‖z‖ ^ (N + 1) := by ring

/-- Uniqueness of the degree-`N` Wirtinger Taylor polynomial `T_N f` (`found:taylor` part (c)). -/
theorem wirtTaylorPoly_unique {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    {N : ℕ} {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f U)
    {P : Catlin.Poly (Fin n)} (hdeg : P.totalDegree ≤ N)
    (hbigO : (fun z : Cn n => f z - Catlin.Poly.toFn P z) =O[𝓝 0]
      (fun z : Cn n => ‖z‖ ^ (N + 1))) :
    P = wirtTaylorPoly N f 0 := by
  have hT_bigO := wirtTaylorPoly_isBigO hU h0U hf
  have hdiff_deg : (P - wirtTaylorPoly N f 0).totalDegree ≤ N :=
    (MvPolynomial.totalDegree_sub P _).trans (max_le hdeg (totalDegree_wirtTaylorPoly_le N f 0))
  have hdiff_fn : (fun z : Cn n => Catlin.Poly.toFn (P - wirtTaylorPoly N f 0) z) =
      fun z : Cn n => (f z - Catlin.Poly.toFn (wirtTaylorPoly N f 0) z) -
        (f z - Catlin.Poly.toFn P z) := by
    funext z
    simp only [Catlin.Poly.toFn, Catlin.Poly.zeval, map_sub]
    ring
  have hdiff_bigO : (fun z : Cn n => Catlin.Poly.toFn (P - wirtTaylorPoly N f 0) z) =O[𝓝 0]
      (fun z : Cn n => ‖z‖ ^ (N + 1)) := by
    rw [hdiff_fn]
    exact hT_bigO.sub hbigO
  exact sub_eq_zero.mp (poly_eq_zero_of_isBigO N _ hdiff_deg hdiff_bigO)

/-- Wirtinger derivatives of a polynomial function at `0` recover its coefficients. -/
theorem wirt_poly_toFn_zero {n : ℕ} (P : Catlin.Poly (Fin n)) (α β : Fin n → ℕ) :
    wirt α β (Catlin.Poly.toFn P) 0 =
      (midxFact α : ℂ) * (midxFact β : ℂ) * Catlin.Poly.zcoeff P α β := by
  set N := max P.totalDegree (midxAbs α + midxAbs β)
  have hdeg : P.totalDegree ≤ N := le_max_left _ _
  have hαβ : midxAbs α + midxAbs β ≤ N := le_max_right _ _
  have hcd : ContDiffOn ℝ (N + 1 : ℕ) (Catlin.Poly.toFn P) Set.univ :=
    ((contDiff_poly_toFn P).of_le (by simp)).contDiffOn
  have h0_bigO : (fun z : Cn n => Catlin.Poly.toFn P z - Catlin.Poly.toFn P z) =O[𝓝 0]
      (fun z : Cn n => ‖z‖ ^ (N + 1)) := by
    simpa [sub_self] using (Asymptotics.isBigO_zero (fun z : Cn n => ‖z‖ ^ (N + 1)) (𝓝 0))
  have heq := wirtTaylorPoly_unique isOpen_univ (Set.mem_univ 0) hcd hdeg h0_bigO
  have hcoeff := congrArg (fun Q => Catlin.Poly.zcoeff Q α β) heq
  rw [zcoeff_wirtTaylorPoly] at hcoeff
  simp only [hαβ, ↓reduceIte] at hcoeff
  have hne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (midxFact_pos α).ne') (by exact_mod_cast (midxFact_pos β).ne')
  rw [hcoeff, mul_div_cancel₀ _ hne]

/-- All Wirtinger derivatives of `f - T_N f` of order `≤ N` vanish at `0`. -/
theorem wirt_remainder_zero {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    {N : ℕ} {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ N) :
    wirt α β (fun z => f z - Catlin.Poly.toFn (wirtTaylorPoly N f 0) z) 0 = 0 := by
  have hf_fin : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) f U := hf.of_le (by simp)
  have hP_fin : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ)
      (Catlin.Poly.toFn (wirtTaylorPoly N f 0)) U :=
    ((contDiff_poly_toFn _).of_le (by simp)).contDiffOn
  rw [wirt_sub hf_fin hP_fin hU h0U, wirt_poly_toFn_zero, zcoeff_wirtTaylorPoly]
  simp only [hαβ, ↓reduceIte]
  have hne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (midxFact_pos α).ne') (by exact_mod_cast (midxFact_pos β).ne')
  rw [mul_div_cancel₀ _ hne, sub_self]

/-- Real coordinate partial derivatives on `ℂ^n = Cn n`: `Sum.inl j` is `∂/∂x_j` (direction `e_j`)
and `Sum.inr j` is `∂/∂y_j` (direction `i • e_j`). -/
noncomputable def cnRealPartial {n : ℕ} : Fin n ⊕ Fin n → (Cn n → ℂ) → Cn n → ℂ
  | Sum.inl j => rdir (Cn.e j)
  | Sum.inr j => rdir (Complex.I • Cn.e j)

/-- Iterated real multi-index partial derivative `∂^γ g = ∂_x^μ ∂_y^ν g` on `ℂ^n = Cn n`
indexed by `γ : Fin n ⊕ Fin n → ℕ`. -/
noncomputable def cnRealPartDeriv {n : ℕ} (γ : Fin n ⊕ Fin n → ℕ) (g : Cn n → ℂ) : Cn n → ℂ :=
  (enumSum n).foldr (fun s h => (cnRealPartial s)^[γ s] h) g

noncomputable def cnRealFirstOrderOps (n : ℕ) : Fin n ⊕ Fin n → FirstOrderOp (Cn n)
  | Sum.inl j => ⟨1, Cn.e j, 0, 0⟩
  | Sum.inr j => ⟨1, Complex.I • Cn.e j, 0, 0⟩

theorem cnRealPartial_eq_op {n : ℕ} (s : Fin n ⊕ Fin n) (g : Cn n → ℂ) :
    cnRealPartial s g = (cnRealFirstOrderOps n s).apply g := by
  funext z
  cases s <;> simp [cnRealPartial, cnRealFirstOrderOps, FirstOrderOp.apply]

theorem cnRealPartDeriv_eq_foldOp {n : ℕ} (γ : Fin n ⊕ Fin n → ℕ) (g : Cn n → ℂ) :
    cnRealPartDeriv γ g = foldOp (enumSum n) (cnRealFirstOrderOps n) γ g := by
  unfold cnRealPartDeriv foldOp
  have hfun : (fun s (h : Cn n → ℂ) => (cnRealPartial s)^[γ s] h) =
      (fun s (h : Cn n → ℂ) => ((cnRealFirstOrderOps n s).apply)^[γ s] h) := by
    funext s h
    have : cnRealPartial s = (cnRealFirstOrderOps n s).apply := funext (cnRealPartial_eq_op s)
    rw [this]
  rw [hfun]

@[simp] theorem cnRealPartDeriv_zero {n : ℕ} (g : Cn n → ℂ) : cnRealPartDeriv 0 g = g := by
  rw [cnRealPartDeriv_eq_foldOp, foldOp_zero]

theorem cnRealPartial_eq_dz_dzbar {n : ℕ} (s : Fin n ⊕ Fin n) (g : Cn n → ℂ) (z : Cn n) :
    cnRealPartial s g z =
      match s with
      | Sum.inl j => dz j g z + dzbar j g z
      | Sum.inr j => Complex.I * (dz j g z - dzbar j g z) := by
  cases s with
  | inl j =>
    simp only [cnRealPartial, rdir, dz, dzbar, dzDir_add_dzbarDir]
  | inr j =>
    simp only [cnRealPartial, rdir, dz, dzbar, dzDir, dzbarDir]
    ring_nf
    rw [Complex.I_sq]
    ring

private theorem wirt_vanish_step_cnRealPartial {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    {M : ℕ} {h : Cn n → ℂ} (hh : ContDiffOn ℝ ∞ h U)
    (hvan : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ M + 1 → wirt α β h 0 = 0)
    (s : Fin n ⊕ Fin n) :
    ContDiffOn ℝ ∞ (cnRealPartial s h) U ∧
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ M → wirt α β (cnRealPartial s h) 0 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [cnRealPartial_eq_op]
    exact (cnRealFirstOrderOps n s).contDiffOn_top hh hU
  · intro α β hαβ
    have hh_fold : ContDiffOn ℝ (((enumSum n).map (Sum.elim α β)).sum + 1 : ℕ) h U :=
      hh.of_le (WithTop.coe_le_coe.mpr le_top)
    have hcomm : wirt α β (cnRealPartial s h) 0 = cnRealPartial s (wirt α β h) 0 := by
      rw [cnRealPartial_eq_op, cnRealPartial_eq_op, wirt_eq_foldOp, wirt_eq_foldOp]
      symm
      exact comm_foldOp (cnRealFirstOrderOps n s) (wirtFirstOrderOps n) (Sum.elim α β)
        (enumSum n) hh_fold hU 0 h0U
    have hh_fin : ContDiffOn ℝ (midxAbs α + midxAbs β + 1 : ℕ) h U := hh.of_le (by simp)
    rw [hcomm]
    cases s with
    | inl j =>
      rw [cnRealPartial_eq_dz_dzbar]
      dsimp only
      rw [dz_wirt j hh_fin hU h0U, dzbar_wirt j hh_fin hU h0U,
        hvan (α + Pi.single j 1) β (by rw [midxAbs_add_single]; omega),
        hvan α (β + Pi.single j 1) (by rw [midxAbs_add_single]; omega)]
      simp
    | inr j =>
      rw [cnRealPartial_eq_dz_dzbar]
      dsimp only
      rw [dz_wirt j hh_fin hU h0U, dzbar_wirt j hh_fin hU h0U,
        hvan (α + Pi.single j 1) β (by rw [midxAbs_add_single]; omega),
        hvan α (β + Pi.single j 1) (by rw [midxAbs_add_single]; omega)]
      simp

private theorem wirt_vanish_iterate_cnRealPartial {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U) (s : Fin n ⊕ Fin n) :
    ∀ (k M : ℕ) {h : Cn n → ℂ}, ContDiffOn ℝ ∞ h U →
      (∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ M + k → wirt α β h 0 = 0) →
      ContDiffOn ℝ ∞ ((cnRealPartial s)^[k] h) U ∧
        ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ M →
          wirt α β ((cnRealPartial s)^[k] h) 0 = 0
  | 0, M, h, hh, hvan => ⟨hh, fun α β hαβ => hvan α β (by omega)⟩
  | k + 1, M, h, hh, hvan => by
    rw [Function.iterate_succ', Function.comp_apply]
    have hprev := wirt_vanish_iterate_cnRealPartial hU h0U s k (M + 1) hh
      (fun α β hαβ => hvan α β (by omega))
    exact wirt_vanish_step_cnRealPartial hU h0U hprev.1 hprev.2 s

private theorem wirt_vanish_fold_cnRealPartial {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U) (γ : Fin n ⊕ Fin n → ℕ) :
    ∀ (l : List (Fin n ⊕ Fin n)) (M : ℕ) {h : Cn n → ℂ}, ContDiffOn ℝ ∞ h U →
      (∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ M + (l.map γ).sum → wirt α β h 0 = 0) →
      ContDiffOn ℝ ∞ (l.foldr (fun s g => (cnRealPartial s)^[γ s] g) h) U ∧
        ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ M →
          wirt α β (l.foldr (fun s g => (cnRealPartial s)^[γ s] g) h) 0 = 0
  | [], M, h, hh, hvan => ⟨hh, fun α β hαβ => hvan α β (by simp [hαβ])⟩
  | a :: tail, M, h, hh, hvan => by
    simp only [List.foldr_cons]
    have htail := wirt_vanish_fold_cnRealPartial hU h0U γ tail (M + γ a) hh
      (fun α β hαβ => hvan α β (by simp [List.map_cons, List.sum_cons]; omega))
    exact wirt_vanish_iterate_cnRealPartial hU h0U a (γ a) M htail.1 htail.2

/-- Real-derivative bound on the Wirtinger Taylor remainder `f - T_N f` on any compact ball
`closedBall 0 r ⊆ ball 0 R` (`found:taylor` part (c), first sentence). -/
theorem cnRealPartDeriv_remainder_bound {n : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hBV : Metric.closedBall (0 : Cn n) r ⊆ Metric.ball (0 : Cn n) R)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (N : ℕ) {γ : Fin n ⊕ Fin n → ℕ} (hγ : midxAbs γ ≤ N + 1) :
    ∃ C > 0, ∀ z ∈ Metric.closedBall (0 : Cn n) r,
      ‖cnRealPartDeriv γ (fun w => f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w) z‖ ≤
        C * ‖z‖ ^ (N + 1 - midxAbs γ) := by
  set V := Metric.ball (0 : Cn n) R
  have hV : IsOpen V := Metric.isOpen_ball
  have h0V : (0 : Cn n) ∈ V := Metric.mem_ball_self hR
  set R_N : Cn n → ℂ := fun w => f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w
  have hRN_smooth : ContDiffOn ℝ ∞ R_N V :=
    hf.sub (contDiff_poly_toFn _).contDiffOn
  have hcb_comp : IsCompact (Metric.closedBall (0 : Cn n) r) := isCompact_closedBall 0 r
  rcases Nat.eq_or_lt_of_le hγ with h_eq | h_lt
  · -- Top order `|γ| = N + 1`: `N + 1 - |γ| = 0`, bound by compactness on `closedBall 0 r`
    have hg_smooth : ContDiffOn ℝ ∞ (cnRealPartDeriv γ R_N) V := by
      rw [cnRealPartDeriv_eq_foldOp]
      exact foldOp_contDiffOn_top (cnRealFirstOrderOps n) γ (enumSum n) hRN_smooth hV
    have hg_cont : ContinuousOn (cnRealPartDeriv γ R_N) (Metric.closedBall 0 r) :=
      hg_smooth.continuousOn.mono hBV
    obtain ⟨M, hM⟩ := hcb_comp.exists_bound_of_continuousOn hg_cont
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _)
      (hM 0 (Metric.mem_closedBall_self hr))
    refine ⟨M + 1, by linarith, fun z hz => ?_⟩
    rw [h_eq, Nat.sub_self, pow_zero, mul_one]
    exact (hM z hz).trans (by linarith)
  · -- Sub-critical order `|γ| ≤ N`: `g := ∂^γ R_N` has vanishing Taylor polynomial of degree `N - |γ|`
    set M_ord := N - midxAbs γ
    have hsum_ord : M_ord + ((enumSum n).map γ).sum = N := by
      rw [list_map_sum_eq_midxAbs (nodup_enumSum n) mem_enumSum]
      omega
    have hvan := wirt_vanish_fold_cnRealPartial hV h0V γ (enumSum n) M_ord hRN_smooth
      (fun α β hαβ => wirt_remainder_zero hV h0V hf (by rw [hsum_ord] at hαβ; exact hαβ))
    set g := cnRealPartDeriv γ R_N
    have hg_smooth : ContDiffOn ℝ ∞ g V := hvan.1
    have hTM_zero : wirtTaylorPoly M_ord g 0 = 0 := by
      unfold wirtTaylorPoly
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_biMidxLe] at hp
      have h0 : wirt p.1 p.2 g 0 = 0 := hvan.2 p.1 p.2 hp
      simp [h0]
    have hcont_max : ContinuousOn (fun u => maxWirtNorm (M_ord + 1) g u)
        (Metric.closedBall 0 r) := by
      unfold maxWirtNorm
      suffices hnn : ContinuousOn (fun u =>
          (biMidxEq n (M_ord + 1)).sup fun p => ‖wirt p.1 p.2 g u‖₊)
          (Metric.closedBall 0 r) from
        NNReal.continuous_coe.comp_continuousOn hnn
      have hall : ∀ p ∈ biMidxEq n (M_ord + 1),
          ContinuousOn (fun u => ‖wirt p.1 p.2 g u‖₊) (Metric.closedBall 0 r) := by
        intro p _
        exact ((wirt_contDiffOn_top hg_smooth hV).continuousOn.mono hBV).nnnorm
      revert hall
      refine Finset.induction_on (biMidxEq n (M_ord + 1)) ?_ ?_
      · intro _; exact continuousOn_const
      · intro a s ha ih hall
        simp only [Finset.sup_insert]
        exact (hall a (Finset.mem_insert_self a s)).sup
          (ih fun b hb => hall b (Finset.mem_insert_of_mem hb))
    obtain ⟨B, hB⟩ := hcb_comp.exists_bound_of_continuousOn hcont_max
    have hB_nn : 0 ≤ B := le_trans (maxWirtNorm_nonneg g 0)
      (by simpa [Real.norm_of_nonneg (maxWirtNorm_nonneg g 0)] using
        hB 0 (Metric.mem_closedBall_self hr))
    set C₀ := wirtTaylorConst n M_ord * B
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg (by unfold wirtTaylorConst; positivity) hB_nn
    refine ⟨C₀ + 1, by linarith, fun z hz => ?_⟩
    have hseg_cb : segment ℝ (0 : Cn n) z ⊆ Metric.closedBall (0 : Cn n) r :=
      (convex_closedBall 0 r).segment_subset (Metric.mem_closedBall_self hr) hz
    have hb := wirt_taylor_norm_bound_at (N := M_ord) hV (hg_smooth.of_le (by simp))
      (hseg_cb.trans hBV)
    rw [hTM_zero, sub_zero] at hb
    simp only [Catlin.Poly.toFn, Catlin.Poly.zeval, map_zero, sub_zero] at hb
    have hsup_le : sSup ((fun u => maxWirtNorm (M_ord + 1) g u) '' segment ℝ 0 z) ≤ B := by
      refine csSup_le ⟨_, ⟨0, left_mem_segment ℝ 0 z, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      simpa [Real.norm_of_nonneg (maxWirtNorm_nonneg g u)] using hB u (hseg_cb hu)
    have hexp : M_ord + 1 = N + 1 - midxAbs γ := by omega
    rw [← hexp]
    calc ‖g z‖
        ≤ wirtTaylorConst n M_ord * ‖z‖ ^ (M_ord + 1) *
            sSup ((fun u => maxWirtNorm (M_ord + 1) g u) '' segment ℝ 0 z) := hb
      _ ≤ wirtTaylorConst n M_ord * ‖z‖ ^ (M_ord + 1) * B :=
          mul_le_mul_of_nonneg_left hsup_le (by unfold wirtTaylorConst; positivity)
      _ = C₀ * ‖z‖ ^ (M_ord + 1) := by ring
      _ ≤ (C₀ + 1) * ‖z‖ ^ (M_ord + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem iterate_apply_foldOp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (ops : ι → FirstOrderOp E) (l : List ι) (hnd : l.Nodup)
    {i : ι} (hi : i ∈ l) :
    ∀ (k : ℕ) (α : ι → ℕ) {f : E → ℂ} {U : Set E},
      ContDiffOn ℝ ∞ f U → IsOpen U → ∀ x ∈ U,
        ((ops i).apply^[k] (foldOp l ops α f)) x =
          foldOp l ops (α + Pi.single i k) f x
  | 0, α, f, _, _, _, x, _ => by simp
  | k + 1, α, f, U, hf, hU, x, hx => by
    simp only [Function.iterate_succ_apply']
    let α' : ι → ℕ := α + Pi.single i k
    have hev : (ops i).apply^[k] (foldOp l ops α f) =ᶠ[nhds x]
        foldOp l ops α' f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact iterate_apply_foldOp ops l hnd hi k α hf hU y hy
    rw [(ops i).congr_nhds hev]
    have happ : (ops i).apply (foldOp l ops α' f) x =
        foldOp l ops (α' + Pi.single i 1) f x := by
      refine apply_foldOp ops α' l hnd hi ?_ hU x hx
      exact hf.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [happ]
    have hadd : α' + Pi.single i 1 = α + Pi.single i (k + 1) := by
      funext j
      simp only [α', Pi.add_apply]
      by_cases hji : j = i
      · subst hji; simp [add_assoc]
      · simp [Pi.single_eq_of_ne hji]
    rw [hadd]

theorem foldOp_foldOp_aux {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (ops : ι → FirstOrderOp E) (l : List ι) (hnd : l.Nodup) (β : ι → ℕ) :
    ∀ (l' : List ι), (∀ i ∈ l', i ∈ l) →
      ∀ (α : ι → ℕ) {f : E → ℂ} {U : Set E},
        ContDiffOn ℝ ∞ f U → IsOpen U → ∀ x ∈ U,
          foldOp l' ops β (foldOp l ops α f) x =
            foldOp l ops (α + (l'.map fun i => Pi.single i (β i)).sum) f x
  | [], _, α, f, _, _, _, x, _ => by simp [foldOp]
  | a :: tail, hsub, α, f, U, hf, hU, x, hx => by
    simp only [List.map_cons, List.sum_cons]
    change ((ops a).apply^[β a] (foldOp tail ops β (foldOp l ops α f))) x = _
    let α' : ι → ℕ := α + (tail.map fun i => Pi.single i (β i)).sum
    have hev : foldOp tail ops β (foldOp l ops α f) =ᶠ[nhds x]
        foldOp l ops α' f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact foldOp_foldOp_aux ops l hnd β tail
        (fun i hi => hsub i (List.mem_cons_of_mem a hi)) α hf hU y hy
    rw [((ops a).iterate_eventuallyEq_nhds (β a) hev).self_of_nhds]
    have hit : ((ops a).apply^[β a] (foldOp l ops α' f)) x =
        foldOp l ops (α' + Pi.single a (β a)) f x :=
      iterate_apply_foldOp ops l hnd (hsub a List.mem_cons_self) (β a) α' hf hU x hx
    rw [hit]
    have hassoc : α' + Pi.single a (β a) =
        α + (Pi.single a (β a) + (tail.map fun i => Pi.single i (β i)).sum) := by
      funext j; simp [α', add_comm, add_left_comm]
    rw [hassoc]

/-- Composition of Wirtinger multi-index operators on smooth functions:
`D^μ D̄^ν (D^α D̄^β f) = D^{α+μ} D̄^{β+ν} f` on any open set `U`. -/
theorem wirt_wirt {n : ℕ} (μ ν α β : Fin n → ℕ) {f : Cn n → ℂ} {U : Set (Cn n)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) {x : Cn n} (hx : x ∈ U) :
    wirt μ ν (wirt α β f) x = wirt (α + μ) (β + ν) f x := by
  rw [wirt_eq_foldOp, wirt_eq_foldOp, wirt_eq_foldOp]
  rw [foldOp_foldOp_aux (wirtFirstOrderOps n) (enumSum n) (nodup_enumSum n)
    (Sum.elim μ ν) (enumSum n) (fun _ h => h) (Sum.elim α β) hf hU x hx]
  have hsum : (Sum.elim α β) +
      ((enumSum n).map fun s => Pi.single s (Sum.elim μ ν s)).sum =
      Sum.elim (α + μ) (β + ν) := by
    rw [← List.sum_toFinset _ (nodup_enumSum n)]
    have huniv : (enumSum n).toFinset = Finset.univ := by
      ext s; simp [mem_enumSum s]
    rw [huniv]
    funext s
    simp only [Pi.add_apply, Finset.sum_apply]
    have hsingle : (∑ t : Fin n ⊕ Fin n, (Pi.single t (Sum.elim μ ν t) : _ → ℕ) s) =
        Sum.elim μ ν s := by
      rw [Finset.sum_eq_single s
        (fun t _ hts => Pi.single_eq_of_ne' hts _)
        (fun h => absurd (Finset.mem_univ s) h)]
      simp
    rw [hsingle]
    cases s <;> rfl
  rw [hsum]

/-- Wirtinger-derivative bound on the remainder `f - T_N f` on any compact ball
`closedBall 0 r ⊆ ball 0 R` (convenience companion for W1/W7b users). -/
theorem wirt_remainder_bound {n : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hBV : Metric.closedBall (0 : Cn n) r ⊆ Metric.ball (0 : Cn n) R)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (N : ℕ) {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ N + 1) :
    ∃ C > 0, ∀ z ∈ Metric.closedBall (0 : Cn n) r,
      ‖wirt α β (fun w => f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w) z‖ ≤
        C * ‖z‖ ^ (N + 1 - (midxAbs α + midxAbs β)) := by
  set V := Metric.ball (0 : Cn n) R
  have hV : IsOpen V := Metric.isOpen_ball
  have h0V : (0 : Cn n) ∈ V := Metric.mem_ball_self hR
  set R_N : Cn n → ℂ := fun w => f w - Catlin.Poly.toFn (wirtTaylorPoly N f 0) w
  have hRN_smooth : ContDiffOn ℝ ∞ R_N V :=
    hf.sub (contDiff_poly_toFn _).contDiffOn
  set g := wirt α β R_N
  have hg_smooth : ContDiffOn ℝ ∞ g V := wirt_contDiffOn_top hRN_smooth hV
  have hcb_comp : IsCompact (Metric.closedBall (0 : Cn n) r) := isCompact_closedBall 0 r
  rcases Nat.eq_or_lt_of_le hαβ with h_eq | h_lt
  · obtain ⟨M, hM⟩ := hcb_comp.exists_bound_of_continuousOn (hg_smooth.continuousOn.mono hBV)
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self hr))
    refine ⟨M + 1, by linarith, fun z hz => ?_⟩
    rw [h_eq, Nat.sub_self, pow_zero, mul_one]
    exact (hM z hz).trans (by linarith)
  · set M_ord := N - (midxAbs α + midxAbs β)
    have hTM_zero : wirtTaylorPoly M_ord g 0 = 0 := by
      unfold wirtTaylorPoly
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [mem_biMidxLe] at hp
      have hw : wirt p.1 p.2 g 0 = wirt (α + p.1) (β + p.2) R_N 0 :=
        wirt_wirt p.1 p.2 α β hRN_smooth hV h0V
      have htot : midxAbs (α + p.1) + midxAbs (β + p.2) ≤ N := by
        have h1 : midxAbs (α + p.1) = midxAbs α + midxAbs p.1 := by
          simp [midxAbs, Finset.sum_add_distrib]
        have h2 : midxAbs (β + p.2) = midxAbs β + midxAbs p.2 := by
          simp [midxAbs, Finset.sum_add_distrib]
        omega
      rw [hw, wirt_remainder_zero hV h0V hf htot]
      simp
    have hcont_max : ContinuousOn (fun u => maxWirtNorm (M_ord + 1) g u)
        (Metric.closedBall 0 r) := by
      unfold maxWirtNorm
      suffices hnn : ContinuousOn (fun u =>
          (biMidxEq n (M_ord + 1)).sup fun p => ‖wirt p.1 p.2 g u‖₊)
          (Metric.closedBall 0 r) from
        NNReal.continuous_coe.comp_continuousOn hnn
      have hall : ∀ p ∈ biMidxEq n (M_ord + 1),
          ContinuousOn (fun u => ‖wirt p.1 p.2 g u‖₊) (Metric.closedBall 0 r) := by
        intro p _
        exact ((wirt_contDiffOn_top hg_smooth hV).continuousOn.mono hBV).nnnorm
      revert hall
      refine Finset.induction_on (biMidxEq n (M_ord + 1)) ?_ ?_
      · intro _; exact continuousOn_const
      · intro a s ha ih hall
        simp only [Finset.sup_insert]
        exact (hall a (Finset.mem_insert_self a s)).sup
          (ih fun b hb => hall b (Finset.mem_insert_of_mem hb))
    obtain ⟨B, hB⟩ := hcb_comp.exists_bound_of_continuousOn hcont_max
    have hB_nn : 0 ≤ B := le_trans (maxWirtNorm_nonneg g 0)
      (by simpa [Real.norm_of_nonneg (maxWirtNorm_nonneg g 0)] using
        hB 0 (Metric.mem_closedBall_self hr))
    set C₀ := wirtTaylorConst n M_ord * B
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg (by unfold wirtTaylorConst; positivity) hB_nn
    refine ⟨C₀ + 1, by linarith, fun z hz => ?_⟩
    have hseg_cb : segment ℝ (0 : Cn n) z ⊆ Metric.closedBall (0 : Cn n) r :=
      (convex_closedBall 0 r).segment_subset (Metric.mem_closedBall_self hr) hz
    have hb := wirt_taylor_norm_bound_at (N := M_ord) hV (hg_smooth.of_le (by simp))
      (hseg_cb.trans hBV)
    rw [hTM_zero, sub_zero] at hb
    simp only [Catlin.Poly.toFn, Catlin.Poly.zeval, map_zero, sub_zero] at hb
    have hsup_le : sSup ((fun u => maxWirtNorm (M_ord + 1) g u) '' segment ℝ 0 z) ≤ B := by
      refine csSup_le ⟨_, ⟨0, left_mem_segment ℝ 0 z, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      simpa [Real.norm_of_nonneg (maxWirtNorm_nonneg g u)] using hB u (hseg_cb hu)
    have hexp : M_ord + 1 = N + 1 - (midxAbs α + midxAbs β) := by omega
    rw [← hexp]
    calc ‖g z‖
        ≤ wirtTaylorConst n M_ord * ‖z‖ ^ (M_ord + 1) *
            sSup ((fun u => maxWirtNorm (M_ord + 1) g u) '' segment ℝ 0 z) := hb
      _ ≤ wirtTaylorConst n M_ord * ‖z‖ ^ (M_ord + 1) * B :=
          mul_le_mul_of_nonneg_left hsup_le (by unfold wirtTaylorConst; positivity)
      _ = C₀ * ‖z‖ ^ (M_ord + 1) := by ring
      _ ≤ (C₀ + 1) * ‖z‖ ^ (M_ord + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end RemainderAndUniqueness

end Catlin.Standard.Calculus
