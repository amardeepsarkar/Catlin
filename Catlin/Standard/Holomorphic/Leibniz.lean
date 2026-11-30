import Mathlib
import Catlin.Core.Param
import Catlin.Standard.Holomorphic.WirtingerChain

/-!
# Catlin.Standard.Holomorphic.Leibniz

Multi-index Wirtinger Leibniz rules, conjugation, absorption, and vector-field derivation rules on
complex normed spaces and `ℂⁿ`, building on `Catlin.Core.Param` and
`Catlin.Standard.Holomorphic.WirtingerChain`, and serving the overlapping blueprint leaves
`found:leibniz` (`Catlin/Cited/Leibniz.lean`) and `found:leibniz-wirtinger`
(`Catlin/Cited/LeibnizWirtinger.lean`) as well as downstream chapters `W1`–`W7a`:

* Multi-index binomial coefficients `midxChoose α μ = ∏ᵢ (αᵢ).choose (μᵢ)`, factorial identity
  `midxChoose_mul_midxFact`, and sum identity `∑_{μ ≤ α, ν ≤ β} α.choose(μ) β.choose(ν) = 2^{|α|+|β|}`.
* Unconditional scalar rules (`dzDir_smul_fn`, `dzbarDir_smul_fn`, `dz_smul`, `dzbar_smul`),
  vector field derivation rules (`VField.apply_mul`, `VField.applyBar_mul`, `CVField.apply_mul`),
  and the pointwise Lie bracket identity `CVField.bracket_apply` (`[X, Y] f = X (Y f) - Y (X f)`).
* Multi-index Leibniz rule (`wirtDir_mul_on`, `wirt_mul_on`, `wirt_mul`), conjugation
  (`conj_wirtDir_on`, `conj_wirt_on`, `conj_wirt`), and multi-index absorption (`wirt_dz`,
  `wirt_dzbar`, `dz_wirt`, `dzbar_wirt`) under sharp `C^k` (`|α| + |β| ≤ k`) and `SmoothNear`
  hypotheses.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

private theorem add_natCast_eq (k : ℕ∞ω) (a b c : ℕ) (h : a + b = c) :
    (k + (a : ℕ∞ω)) + (b : ℕ∞ω) = k + (c : ℕ∞ω) := by
  rw [add_assoc, ← Nat.cast_add, h]

private theorem natCast_add_eq (a b c : ℕ) (h : a + b = c) :
    (a : ℕ∞ω) + (b : ℕ∞ω) = (c : ℕ∞ω) := by
  rw [← Nat.cast_add, h]

/-! ### Multi-index binomial coefficients -/

section MidxChoose

/-- Multi-index binomial coefficient `∏ᵢ (αᵢ).choose (μᵢ)`. Reducible so that `midxChoose α μ` and
`∏ i, (α i).choose (μ i)` are definitionally equal. -/
abbrev midxChoose {ι : Type*} [Fintype ι] (α μ : ι → ℕ) : ℕ :=
  ∏ i, (α i).choose (μ i)

theorem midxChoose_apply {ι : Type*} [Fintype ι] (α μ : ι → ℕ) :
    midxChoose α μ = ∏ i, (α i).choose (μ i) := rfl

@[simp] theorem midxChoose_zero_right {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    midxChoose α 0 = 1 := by
  simp [midxChoose]

@[simp] theorem midxChoose_self {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    midxChoose α α = 1 := by
  simp [midxChoose]

theorem midxChoose_pos {ι : Type*} [Fintype ι] {α μ : ι → ℕ} (h : μ ≤ α) :
    0 < midxChoose α μ :=
  Finset.prod_pos fun i _ => Nat.choose_pos (h i)

theorem midxChoose_mul_midxFact {ι : Type*} [Fintype ι] {α μ : ι → ℕ} (h : μ ≤ α) :
    midxChoose α μ * (midxFact μ * midxFact (α - μ)) = midxFact α := by
  simp only [midxChoose, midxFact]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, ← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial (h i)

theorem sum_Iic_midxChoose {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℕ) :
    (∑ μ ∈ Finset.Iic α, midxChoose α μ) = 2 ^ midxAbs α := by
  have hset : Finset.Iic α = Fintype.piFinset (fun i => Finset.Iic (α i)) := by
    ext μ
    simp [Fintype.mem_piFinset, Pi.le_def]
  rw [hset, midxAbs, ← Finset.prod_univ_sum]
  have h1 : ∀ i : ι, (∑ k ∈ Finset.Iic (α i), (α i).choose k) = 2 ^ (α i) := by
    intro i
    rw [← Nat.range_succ_eq_Iic, Nat.sum_range_choose]
  simp_rw [h1, Finset.prod_pow_eq_pow_sum]

theorem sum_Iic_midxChoose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (α β : ι → ℕ) :
    (∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β, midxChoose α μ * midxChoose β ν) =
      2 ^ (midxAbs α + midxAbs β) := by
  rw [← Finset.sum_mul_sum, sum_Iic_midxChoose, sum_Iic_midxChoose, pow_add]

end MidxChoose

/-! ### `SmoothNear` algebraic closure -/

section SmoothNearAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SmoothNear.const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (x : E) : SmoothNear (fun _ : E => c) x :=
  SmoothNear.of_contDiff contDiff_const x

theorem SmoothNear.add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (hf : SmoothNear f x) (hg : SmoothNear g x) :
    SmoothNear (f + g) x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
    (hfU.mono Set.inter_subset_left).add (hgV.mono Set.inter_subset_right)⟩

theorem SmoothNear.sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (hf : SmoothNear f x) (hg : SmoothNear g x) :
    SmoothNear (f - g) x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
    (hfU.mono Set.inter_subset_left).sub (hgV.mono Set.inter_subset_right)⟩

theorem SmoothNear.neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : SmoothNear f x) : SmoothNear (-f) x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact ⟨U, hU, hxU, hfU.neg⟩

theorem SmoothNear.mul {f g : E → ℂ} {x : E} (hf : SmoothNear f x) (hg : SmoothNear g x) :
    SmoothNear (f * g) x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
    (hfU.mono Set.inter_subset_left).mul (hgV.mono Set.inter_subset_right)⟩

theorem SmoothNear.const_mul {f : E → ℂ} {x : E} (c : ℂ) (hf : SmoothNear f x) :
    SmoothNear (fun y => c * f y) x :=
  (SmoothNear.const c x).mul hf

theorem SmoothNear.smul {f : E → ℂ} {x : E} (c : ℂ) (hf : SmoothNear f x) :
    SmoothNear (c • f) x :=
  hf.const_mul c

theorem SmoothNear.conj {f : E → ℂ} {x : E} (hf : SmoothNear f x) :
    SmoothNear (fun y => conj (f y)) x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact ⟨U, hU, hxU, Complex.conjCLE.contDiff.comp_contDiffOn hfU⟩

theorem SmoothNear.cplx {r : E → ℝ} {x : E} (hr : SmoothNear r x) :
    SmoothNear (Catlin.cplx r) x := by
  obtain ⟨U, hU, hxU, hrU⟩ := hr
  exact ⟨U, hU, hxU, hrU.cplx⟩

theorem SmoothNear.differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : SmoothNear f x) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)

theorem SmoothNear.contDiffAt_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : SmoothNear f x) : ContDiffAt ℝ 2 f x :=
  hf.contDiffAt.of_le (by simp)

end SmoothNearAPI

/-! ### Unconditional scalar rules and finite-order smoothness for `dzDir`, `dzbarDir` -/

section DirFirstOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem fderiv_const_mul_uncond (c : ℂ) (f : E → ℂ) (x v : E) :
    fderiv ℝ (fun y => c * f y) x v = c * fderiv ℝ f x v := by
  by_cases hc : c = 0
  · subst hc; simp
  · let e : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun z => c * z
        map_add' := fun z w => mul_add c z w
        map_smul' := fun r z => by simp [Complex.real_smul, mul_left_comm]
        invFun := fun z => c⁻¹ * z
        left_inv := fun z => by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        right_inv := fun z => by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have h := e.comp_fderiv (f := f) (x := x)
    exact congrArg (fun L : E →L[ℝ] ℂ => L v) h

theorem dzDir_neg (v : E) (f : E → ℂ) (x : E) : dzDir v (-f) x = -dzDir v f x := by
  simp only [dzDir, fderiv_neg, neg_apply]
  ring

theorem dzbarDir_neg (v : E) (f : E → ℂ) (x : E) : dzbarDir v (-f) x = -dzbarDir v f x := by
  simp only [dzbarDir, fderiv_neg, neg_apply]
  ring

theorem dzDir_smul_fn (v : E) (c : ℂ) (f : E → ℂ) (x : E) :
    dzDir v (c • f) x = c * dzDir v f x := by
  change dzDir v (fun y => c * f y) x = c * dzDir v f x
  simp only [dzDir, fderiv_const_mul_uncond]
  ring

theorem dzbarDir_smul_fn (v : E) (c : ℂ) (f : E → ℂ) (x : E) :
    dzbarDir v (c • f) x = c * dzbarDir v f x := by
  change dzbarDir v (fun y => c * f y) x = c * dzbarDir v f x
  simp only [dzbarDir, fderiv_const_mul_uncond]
  ring

theorem dzDir_eventuallyEq {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) (v : E) :
    dzDir v f =ᶠ[nhds x] dzDir v g :=
  h.eventuallyEq_nhds.mono fun _ hy => dzDir_congr_of_eventuallyEq hy v

theorem dzbarDir_eventuallyEq {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) (v : E) :
    dzbarDir v f =ᶠ[nhds x] dzbarDir v g :=
  h.eventuallyEq_nhds.mono fun _ hy => dzbarDir_congr_of_eventuallyEq hy v

theorem _root_.ContDiffOn.dzDir_of_add {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + 1) f U) (hU : IsOpen U) (v : E) :
    ContDiffOn ℝ k (dzDir v f) U := by
  have h1 : ContDiffOn ℝ k (fun x => fderiv ℝ f x) U :=
    hf.fderiv_of_isOpen hU le_rfl
  have h2 : ∀ w : E, ContDiffOn ℝ k (fun x => fderiv ℝ f x w) U := fun w =>
    h1.clm_apply contDiffOn_const
  unfold Catlin.dzDir
  exact contDiffOn_const.mul ((h2 _).sub (contDiffOn_const.mul (h2 _)))

theorem _root_.ContDiffOn.dzbarDir_of_add {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + 1) f U) (hU : IsOpen U) (v : E) :
    ContDiffOn ℝ k (dzbarDir v f) U := by
  have h1 : ContDiffOn ℝ k (fun x => fderiv ℝ f x) U :=
    hf.fderiv_of_isOpen hU le_rfl
  have h2 : ∀ w : E, ContDiffOn ℝ k (fun x => fderiv ℝ f x w) U := fun w =>
    h1.clm_apply contDiffOn_const
  unfold Catlin.dzbarDir
  exact contDiffOn_const.mul ((h2 _).add (contDiffOn_const.mul (h2 _)))

end DirFirstOrder

/-! ### Iterated and folded first-order derivations -/

section AbstractFoldDerivation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private structure IsWirtDeriv (D : (E → ℂ) → E → ℂ) : Prop where
  const_mul : ∀ (c : ℂ) (f : E → ℂ), D (fun y => c * f y) = fun y => c * D f y
  congr_nhds : ∀ {f g : E → ℂ} {x : E}, f =ᶠ[nhds x] g → D f x = D g x
  add_apply : ∀ {f g : E → ℂ} {x : E}, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    D (f + g) x = D f x + D g x
  mul_apply : ∀ {f g : E → ℂ} {x : E}, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    D (f * g) x = D f x * g x + f x * D g x
  contDiffOn : ∀ {f : E → ℂ} {U : Set E} {k : ℕ∞ω},
    ContDiffOn ℝ (k + 1) f U → IsOpen U → ContDiffOn ℝ k (D f) U

private theorem isWirtDeriv_dzDir (v : E) : IsWirtDeriv (dzDir v) where
  const_mul c f := funext fun x => dzDir_smul_fn v c f x
  congr_nhds h := dzDir_congr_of_eventuallyEq h v
  add_apply hf hg := dzDir_add hf hg v
  mul_apply hf hg := dzDir_mul hf hg v
  contDiffOn hf hU := hf.dzDir_of_add hU v

private theorem isWirtDeriv_dzbarDir (v : E) : IsWirtDeriv (dzbarDir v) where
  const_mul c f := funext fun x => dzbarDir_smul_fn v c f x
  congr_nhds h := dzbarDir_congr_of_eventuallyEq h v
  add_apply hf hg := dzbarDir_add hf hg v
  mul_apply hf hg := dzbarDir_mul hf hg v
  contDiffOn hf hU := hf.dzbarDir_of_add hU v

private theorem IsWirtDeriv.zero_fn {D : (E → ℂ) → E → ℂ} (hD : IsWirtDeriv D) :
    D (fun _ => 0) = fun _ => 0 := by
  simpa using hD.const_mul 0 (fun _ => 0)

private theorem IsWirtDeriv.eventuallyEq {D : (E → ℂ) → E → ℂ} (hD : IsWirtDeriv D)
    {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) : D f =ᶠ[nhds x] D g :=
  h.eventuallyEq_nhds.mono fun _ hy => hD.congr_nhds hy

private theorem IsWirtDeriv.iterate_const_mul {D : (E → ℂ) → E → ℂ} (hD : IsWirtDeriv D)
    (a : ℕ) (c : ℂ) (f : E → ℂ) :
    D^[a] (fun y => c * f y) = fun y => c * D^[a] f y := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hD.const_mul]

private theorem IsWirtDeriv.iterate_eventuallyEq {D : (E → ℂ) → E → ℂ} (hD : IsWirtDeriv D)
    (a : ℕ) {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) : D^[a] f =ᶠ[nhds x] D^[a] g := by
  induction a with
  | zero => exact h
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hD.eventuallyEq ih

private theorem IsWirtDeriv.iterate_contDiffOn {D : (E → ℂ) → E → ℂ} (hD : IsWirtDeriv D)
    (a : ℕ) {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + (a : ℕ)) f U) (hU : IsOpen U) :
    ContDiffOn ℝ k (D^[a] f) U := by
  induction a generalizing k with
  | zero => simpa using hf
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    have hf' : ContDiffOn ℝ ((k + (1 : ℕ∞ω)) + (a : ℕ)) f U := by
      have heq : (k + ((1 : ℕ) : ℕ∞ω)) + (a : ℕ) = k + ((a + 1 : ℕ) : ℕ∞ω) :=
        add_natCast_eq k 1 a (a + 1) (by omega)
      simpa using (heq.symm ▸ hf)
    exact hD.contDiffOn (ih hf') hU

private theorem IsWirtDeriv.sum_apply {ι : Type*} [DecidableEq ι] {D : (E → ℂ) → E → ℂ}
    (hD : IsWirtDeriv D) (s : Finset ι) {F : ι → E → ℂ} {x : E}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    D (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, D (F i) x := by
  induction s using Finset.induction_on with
  | empty => simp [hD.zero_fn]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hi_diff : DifferentiableAt ℝ (F i) x := hF i (Finset.mem_insert_self i s)
    have hs_diff : DifferentiableAt ℝ (fun y => ∑ j ∈ s, F j y) x :=
      DifferentiableAt.fun_sum fun j hj => hF j (Finset.mem_insert_of_mem hj)
    change D (F i + fun y => ∑ j ∈ s, F j y) x = _
    rw [hD.add_apply hi_diff hs_diff, ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]

private theorem IsWirtDeriv.iterate_sum_on {ι : Type*} [DecidableEq ι] {D : (E → ℂ) → E → ℂ}
    (hD : IsWirtDeriv D) (a : ℕ) (s : Finset ι) {F : ι → E → ℂ} {U : Set E}
    (hF : ∀ i ∈ s, ContDiffOn ℝ (a : ℕ) (F i) U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    D^[a] (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, D^[a] (F i) x := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    have heq : D^[a] (fun y => ∑ i ∈ s, F i y) =ᶠ[nhds x] fun y => ∑ i ∈ s, D^[a] (F i) y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (fun i hi => (hF i hi).of_le (by exact_mod_cast Nat.le_succ a)) hy
    rw [hD.congr_nhds heq, hD.sum_apply s]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.iterate_succ_apply']
    · intro i hi
      have h1 : ContDiffOn ℝ (1 : ℕ∞ω) (D^[a] (F i)) U :=
        hD.iterate_contDiffOn a (k := 1) (by
          have heq' : ((1 : ℕ) : ℕ∞ω) + (a : ℕ) = ((a + 1 : ℕ) : ℕ∞ω) :=
            natCast_add_eq 1 a (a + 1) (by omega)
          simpa using (heq'.symm ▸ hF i hi)) hU
      exact (h1.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)

private theorem pascal_sum_step (A B : ℕ → ℂ) (a : ℕ) :
    (∑ j ∈ Finset.Iic a, (a.choose j : ℂ) * (A (j + 1) * B (a - j) + A j * B ((a + 1) - j))) =
      ∑ j ∈ Finset.Iic (a + 1), ((a + 1).choose j : ℂ) * A j * B ((a + 1) - j) := by
  simp only [← Nat.range_succ_eq_Iic]
  have hsplit :
      (∑ j ∈ Finset.range (a + 1),
          (a.choose j : ℂ) * (A (j + 1) * B (a - j) + A j * B ((a + 1) - j))) =
        (∑ j ∈ Finset.range (a + 1), (a.choose j : ℂ) * A (j + 1) * B (a - j)) +
        (∑ j ∈ Finset.range (a + 1), (a.choose j : ℂ) * A j * B ((a + 1) - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  rw [Finset.sum_range_succ' (fun j => (a.choose j : ℂ) * A j * B ((a + 1) - j)) a]
  rw [Finset.sum_range_succ (fun j => (a.choose j : ℂ) * A (j + 1) * B (a - j)) a]
  have hcombine :
      (∑ j ∈ Finset.range a, (a.choose j : ℂ) * A (j + 1) * B (a - j)) +
        (∑ j ∈ Finset.range a, (a.choose (j + 1) : ℂ) * A (j + 1) * B ((a + 1) - (j + 1))) =
      ∑ j ∈ Finset.range a,
        (((a + 1).choose (j + 1) : ℂ) * A (j + 1) * B ((a + 1) - (j + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [Finset.sum_range_succ' (fun j => ((a + 1).choose j : ℂ) * A j * B ((a + 1) - j)) (a + 1)]
  rw [Finset.sum_range_succ
    (fun j => ((a + 1).choose (j + 1) : ℂ) * A (j + 1) * B ((a + 1) - (j + 1))) a]
  rw [← hcombine]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero, Nat.cast_one,
    Nat.succ_sub_succ_eq_sub]
  ring

private theorem IsWirtDeriv.iterate_mul_on {D : (E → ℂ) → E → ℂ} (hD : IsWirtDeriv D) (a : ℕ)
    {f g : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ (a : ℕ) f U) (hg : ContDiffOn ℝ (a : ℕ) g U)
    (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    D^[a] (f * g) x =
      ∑ j ∈ Finset.Iic a, (a.choose j : ℂ) * D^[j] f x * D^[a - j] g x := by
  induction a generalizing x with
  | zero =>
    rw [← Nat.range_succ_eq_Iic]
    simp
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    have heq : D^[a] (f * g) =ᶠ[nhds x]
        fun y => ∑ j ∈ Finset.Iic a, (a.choose j : ℂ) * (D^[j] f y * D^[a - j] g y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hy_eq := ih (hf.of_le (by exact_mod_cast Nat.le_succ a))
        (hg.of_le (by exact_mod_cast Nat.le_succ a)) hy
      simpa [mul_assoc] using hy_eq
    have hdiff_f : ∀ j ∈ Finset.Iic a, DifferentiableAt ℝ (D^[j] f) x := by
      intro j hj
      have hja : j + 1 ≤ a + 1 := Nat.succ_le_succ (Finset.mem_Iic.mp hj)
      have hc1 : ContDiffOn ℝ (1 : ℕ∞ω) (D^[j] f) U :=
        hD.iterate_contDiffOn j (k := 1) (by
          have heq' : ((1 : ℕ) : ℕ∞ω) + (j : ℕ) = ((j + 1 : ℕ) : ℕ∞ω) :=
            natCast_add_eq 1 j (j + 1) (by omega)
          simpa using (heq'.symm ▸ hf.of_le (by exact_mod_cast hja))) hU
      exact (hc1.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    have hdiff_g : ∀ j ∈ Finset.Iic a, DifferentiableAt ℝ (D^[a - j] g) x := by
      intro j _
      have hja : (a - j) + 1 ≤ a + 1 := Nat.succ_le_succ (Nat.sub_le a j)
      have hc1 : ContDiffOn ℝ (1 : ℕ∞ω) (D^[a - j] g) U :=
        hD.iterate_contDiffOn (a - j) (k := 1) (by
          have heq' : ((1 : ℕ) : ℕ∞ω) + ((a - j : ℕ) : ℕ∞ω) = ((a - j + 1 : ℕ) : ℕ∞ω) :=
            natCast_add_eq 1 (a - j) (a - j + 1) (by omega)
          simpa using (heq'.symm ▸ hg.of_le (by exact_mod_cast hja))) hU
      exact (hc1.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    rw [hD.congr_nhds heq, hD.sum_apply (Finset.Iic a)]
    · have hterm : ∀ j ∈ Finset.Iic a,
          D (fun y => (a.choose j : ℂ) * (D^[j] f y * D^[a - j] g y)) x =
            (a.choose j : ℂ) * (D^[j + 1] f x * D^[a - j] g x +
              D^[j] f x * D^[(a + 1) - j] g x) := by
        intro j hj
        have hsub : (a - j) + 1 = (a + 1) - j := by
          have := Finset.mem_Iic.mp hj; omega
        rw [hD.const_mul]
        change (a.choose j : ℂ) * D (D^[j] f * D^[a - j] g) x = _
        rw [hD.mul_apply (hdiff_f j hj) (hdiff_g j hj),
          ← Function.iterate_succ_apply' D j f,
          ← Function.iterate_succ_apply' D (a - j) g]
        dsimp only [Nat.succ_eq_add_one]
        rw [hsub]
      rw [Finset.sum_congr rfl hterm]
      exact pascal_sum_step (fun j => D^[j] f x) (fun j => D^[j] g x) a
    · intro j hj
      exact ((hdiff_f j hj).mul (hdiff_g j hj)).const_mul _

private def foldOp {m : ℕ} (D : Fin m → (E → ℂ) → E → ℂ) (l : List (Fin m)) (α : Fin m → ℕ)
    (f : E → ℂ) : E → ℂ :=
  l.foldr (fun j g => (D j)^[α j] g) f

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
@[simp] private theorem foldOp_nil {m : ℕ} (D : Fin m → (E → ℂ) → E → ℂ) (α : Fin m → ℕ)
    (f : E → ℂ) : foldOp D [] α f = f := rfl

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem foldOp_cons {m : ℕ} (D : Fin m → (E → ℂ) → E → ℂ) (i : Fin m)
    (l : List (Fin m)) (α : Fin m → ℕ) (f : E → ℂ) :
    foldOp D (i :: l) α f = (D i)^[α i] (foldOp D l α f) := rfl

private def listSum {m : ℕ} (l : List (Fin m)) (α : Fin m → ℕ) : ℕ :=
  (l.map α).sum

private theorem listSum_finRange {m : ℕ} (α : Fin m → ℕ) :
    listSum (List.finRange m) α = midxAbs α :=
  (Fin.sum_univ_def α).symm

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem foldOp_congr_idx {m : ℕ} (D : Fin m → (E → ℂ) → E → ℂ) (l : List (Fin m))
    {α α' : Fin m → ℕ} (h : ∀ j ∈ l, α j = α' j) (f : E → ℂ) :
    foldOp D l α f = foldOp D l α' f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [foldOp_cons, foldOp_cons, h i List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

private theorem foldOp_const_mul {m : ℕ} {D : Fin m → (E → ℂ) → E → ℂ}
    (hD : ∀ j, IsWirtDeriv (D j)) (l : List (Fin m)) (α : Fin m → ℕ) (c : ℂ) (f : E → ℂ) :
    foldOp D l α (fun y => c * f y) = fun y => c * foldOp D l α f y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [foldOp_cons, foldOp_cons, ih, (hD i).iterate_const_mul]

private theorem foldOp_eventuallyEq {m : ℕ} {D : Fin m → (E → ℂ) → E → ℂ}
    (hD : ∀ j, IsWirtDeriv (D j)) (l : List (Fin m)) (α : Fin m → ℕ) {f g : E → ℂ} {x : E}
    (h : f =ᶠ[nhds x] g) : foldOp D l α f =ᶠ[nhds x] foldOp D l α g := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    rw [foldOp_cons, foldOp_cons]
    exact (hD i).iterate_eventuallyEq (α i) ih

private theorem foldOp_contDiffOn {m : ℕ} {D : Fin m → (E → ℂ) → E → ℂ}
    (hD : ∀ j, IsWirtDeriv (D j)) (l : List (Fin m)) (α : Fin m → ℕ) {f : E → ℂ} {U : Set E}
    {k : ℕ∞ω} (hf : ContDiffOn ℝ (k + (listSum l α : ℕ)) f U) (hU : IsOpen U) :
    ContDiffOn ℝ k (foldOp D l α f) U := by
  induction l generalizing k with
  | nil => simpa [listSum] using hf
  | cons i l ih =>
    rw [foldOp_cons]
    have hf' : ContDiffOn ℝ ((k + (α i : ℕ)) + (listSum l α : ℕ)) f U := by
      have heq : (k + (α i : ℕ) : ℕ∞ω) + (listSum l α : ℕ) =
          k + ((listSum (i :: l) α : ℕ) : ℕ∞ω) :=
        add_natCast_eq k (α i) (listSum l α) (listSum (i :: l) α) (by simp [listSum])
      rwa [heq]
    exact (hD i).iterate_contDiffOn (α i) (ih hf') hU

private theorem foldOp_sum_on {ι : Type*} [DecidableEq ι] {m : ℕ}
    {D : Fin m → (E → ℂ) → E → ℂ} (hD : ∀ j, IsWirtDeriv (D j)) (l : List (Fin m))
    (α : Fin m → ℕ) (s : Finset ι) {F : ι → E → ℂ} {U : Set E}
    (hF : ∀ q ∈ s, ContDiffOn ℝ (listSum l α : ℕ) (F q) U) (hU : IsOpen U) {x : E}
    (hx : x ∈ U) :
    foldOp D l α (fun y => ∑ q ∈ s, F q y) x = ∑ q ∈ s, foldOp D l α (F q) x := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    simp only [foldOp_cons]
    have heq : foldOp D l α (fun y => ∑ q ∈ s, F q y) =ᶠ[nhds x]
        fun y => ∑ q ∈ s, foldOp D l α (F q) y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (fun q hq => (hF q hq).of_le (by
        simp only [listSum, List.map_cons, List.sum_cons]
        exact_mod_cast Nat.le_add_left _ _)) hy
    rw [((hD i).iterate_eventuallyEq (α i) heq).eq_of_nhds]
    exact (hD i).iterate_sum_on (α i) s (fun q hq => by
      refine foldOp_contDiffOn hD l α (k := (α i : ℕ)) ?_ hU
      have heq' : ((α i : ℕ) : ℕ∞ω) + (listSum l α : ℕ) = ((listSum (i :: l) α : ℕ) : ℕ∞ω) :=
        natCast_add_eq (α i) (listSum l α) (listSum (i :: l) α) (by simp [listSum])
      rw [heq']; exact hF q hq) hU hx

private def subIdxFinset {m : ℕ} (l : List (Fin m)) (α : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  (Finset.Iic α).filter (fun μ => ∀ j, j ∉ l → μ j = 0)

private def subIdxComp {m : ℕ} (l : List (Fin m)) (α μ : Fin m → ℕ) : Fin m → ℕ :=
  fun j => if j ∈ l then α j - μ j else 0

private theorem listSum_le_of_le {m : ℕ} (l : List (Fin m)) {μ α : Fin m → ℕ}
    (h : ∀ j ∈ l, μ j ≤ α j) : listSum l μ ≤ listSum l α := by
  induction l with
  | nil => simp [listSum]
  | cons i l ih =>
    simp only [listSum, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem i hj))

private theorem midxChoose_update {m : ℕ} (α μ : Fin m → ℕ) (i : Fin m) (hμi : μ i = 0)
    (k : ℕ) :
    midxChoose α (Function.update μ i k) = midxChoose α μ * (α i).choose k := by
  simp only [midxChoose]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod : (∏ j ∈ Finset.univ.erase i, (α j).choose (Function.update μ i k j)) =
      ∏ j ∈ Finset.univ.erase i, (α j).choose (μ j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, Function.update_self, hμi, Nat.choose_zero_right, one_mul, mul_comm]

private theorem foldOp_mul_on {m : ℕ} {D : Fin m → (E → ℂ) → E → ℂ}
    (hD : ∀ j, IsWirtDeriv (D j)) (l : List (Fin m)) (hl : l.Nodup) (α : Fin m → ℕ)
    {f g : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ (listSum l α : ℕ) f U)
    (hg : ContDiffOn ℝ (listSum l α : ℕ) g U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    foldOp D l α (f * g) x =
      ∑ μ ∈ subIdxFinset l α,
        (midxChoose α μ : ℂ) * foldOp D l μ f x * foldOp D l (subIdxComp l α μ) g x := by
  induction l generalizing x with
  | nil =>
    have hset : subIdxFinset ([] : List (Fin m)) α = {0} := by
      ext μ
      simp only [subIdxFinset, Finset.mem_filter, Finset.mem_Iic, List.not_mem_nil,
        not_false_eq_true, forall_true_left, Finset.mem_singleton]
      exact ⟨fun h => funext h.2, fun h => by subst h; exact ⟨zero_le, fun _ => rfl⟩⟩
    rw [hset, Finset.sum_singleton]
    simp
  | cons i l ih =>
    obtain ⟨hi_notin, hl_nodup⟩ := List.nodup_cons.mp hl
    rw [foldOp_cons]
    have hle_sum : listSum l α ≤ listSum (i :: l) α := by
      simp [listSum]
    have heq_inner : foldOp D l α (f * g) =ᶠ[nhds x]
        fun y => ∑ μ' ∈ subIdxFinset l α,
          (midxChoose α μ' : ℂ) * (foldOp D l μ' f y * foldOp D l (subIdxComp l α μ') g y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hy_eq := ih hl_nodup (hf.of_le (by exact_mod_cast hle_sum))
        (hg.of_le (by exact_mod_cast hle_sum)) hy
      simpa [mul_assoc] using hy_eq
    have h_smooth_f : ∀ μ' ∈ subIdxFinset l α,
        ContDiffOn ℝ (α i : ℕ) (foldOp D l μ' f) U := by
      intro μ' hμ'
      have hle : (α i : ℕ) + listSum l μ' ≤ listSum (i :: l) α := by
        simp only [listSum, List.map_cons, List.sum_cons]
        exact Nat.add_le_add_left
          (listSum_le_of_le l fun j _ => (Finset.mem_Iic.mp (Finset.mem_filter.mp hμ').1) j) _
      refine foldOp_contDiffOn hD l μ' (k := (α i : ℕ)) ?_ hU
      have heq : ((α i : ℕ) : ℕ∞ω) + (listSum l μ' : ℕ) = (((α i + listSum l μ' : ℕ) : ℕ∞ω)) :=
        natCast_add_eq (α i) (listSum l μ') (α i + listSum l μ') rfl
      rw [heq]; exact hf.of_le (by exact_mod_cast hle)
    have h_smooth_g : ∀ μ' ∈ subIdxFinset l α,
        ContDiffOn ℝ (α i : ℕ) (foldOp D l (subIdxComp l α μ') g) U := by
      intro μ' _
      have hle : (α i : ℕ) + listSum l (subIdxComp l α μ') ≤ listSum (i :: l) α := by
        simp only [listSum, List.map_cons, List.sum_cons]
        exact Nat.add_le_add_left
          (listSum_le_of_le l fun j hj => by simp [subIdxComp, hj]) _
      refine foldOp_contDiffOn hD l (subIdxComp l α μ') (k := (α i : ℕ)) ?_ hU
      have heq : ((α i : ℕ) : ℕ∞ω) + (listSum l (subIdxComp l α μ') : ℕ) =
          (((α i + listSum l (subIdxComp l α μ') : ℕ) : ℕ∞ω)) :=
        natCast_add_eq (α i) (listSum l (subIdxComp l α μ'))
          (α i + listSum l (subIdxComp l α μ')) rfl
      rw [heq]; exact hg.of_le (by exact_mod_cast hle)
    rw [((hD i).iterate_eventuallyEq (α i) heq_inner).eq_of_nhds]
    rw [(hD i).iterate_sum_on (α i) (subIdxFinset l α)
      (fun μ' hμ' => contDiffOn_const.mul ((h_smooth_f μ' hμ').mul (h_smooth_g μ' hμ'))) hU hx]
    have hstep_each : ∀ μ' ∈ subIdxFinset l α,
        (D i)^[α i] (fun y => (midxChoose α μ' : ℂ) *
            (foldOp D l μ' f y * foldOp D l (subIdxComp l α μ') g y)) x =
          ∑ k ∈ Finset.Iic (α i),
            (midxChoose α μ' : ℂ) * ((α i).choose k : ℂ) *
              (D i)^[k] (foldOp D l μ' f) x *
              (D i)^[α i - k] (foldOp D l (subIdxComp l α μ') g) x := by
      intro μ' hμ'
      rw [(hD i).iterate_const_mul]
      change (midxChoose α μ' : ℂ) *
          (D i)^[α i] (foldOp D l μ' f * foldOp D l (subIdxComp l α μ') g) x = _
      rw [(hD i).iterate_mul_on (α i) (h_smooth_f μ' hμ') (h_smooth_g μ' hμ') hU hx,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl hstep_each, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => Function.update p.1 i p.2) ?_ ?_ ?_ ?_
    · rintro ⟨μ', k⟩ hp
      have hp' := Finset.mem_product.mp hp
      dsimp only at hp'
      rcases Finset.mem_filter.mp hp'.1 with ⟨hμ'_le, hμ'_zero⟩
      have hk := hp'.2
      rw [subIdxFinset, Finset.mem_filter]
      refine ⟨Finset.mem_Iic.mpr fun j => ?_, fun j hj => ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa using Finset.mem_Iic.mp hk
        · simpa [hji] using (Finset.mem_Iic.mp hμ'_le) j
      · have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
        have hjl : j ∉ l := fun h => hj (List.mem_cons_of_mem i h)
        rw [Function.update_of_ne hji]
        exact hμ'_zero j hjl
    · rintro ⟨μ₁, k₁⟩ hp₁ ⟨μ₂, k₂⟩ hp₂ heq
      have hμ₁_i : μ₁ i = 0 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2 i hi_notin
      have hμ₂_i : μ₂ i = 0 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2 i hi_notin
      have hk_eq : k₁ = k₂ := by
        simpa using congrFun heq i
      have hμ_eq : μ₁ = μ₂ := by
        funext j
        by_cases hji : j = i
        · subst hji; exact hμ₁_i.trans hμ₂_i.symm
        · simpa [hji] using congrFun heq j
      exact Prod.ext hμ_eq hk_eq
    · intro μ hμ
      rcases Finset.mem_filter.mp hμ with ⟨hμ_le, hμ_zero⟩
      refine ⟨(Function.update μ i 0, μ i), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [subIdxFinset, Finset.mem_filter]
        refine ⟨Finset.mem_Iic.mpr fun j => ?_, fun j hj => ?_⟩
        · by_cases hji : j = i
          · subst hji; simp
          · simpa [hji] using (Finset.mem_Iic.mp hμ_le) j
        · by_cases hji : j = i
          · subst hji; simp
          · simp [hji, hμ_zero j fun h => hj (List.mem_cons.mp h |>.resolve_left hji)]
      · exact Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hμ_le) i)
      · funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
    · rintro ⟨μ', k⟩ hp
      have hμ'_i : μ' i = 0 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 i hi_notin
      have hchoose : (midxChoose α (Function.update μ' i k) : ℂ) =
          (midxChoose α μ' : ℂ) * ((α i).choose k : ℂ) := by
        exact_mod_cast midxChoose_update α μ' i hμ'_i k
      have hf_eq : foldOp D l (Function.update μ' i k) f = foldOp D l μ' f :=
        foldOp_congr_idx D l
          (fun j hj => Function.update_of_ne (by rintro rfl; exact hi_notin hj) _ _) f
      have hg_eq : foldOp D l (subIdxComp (i :: l) α (Function.update μ' i k)) g =
          foldOp D l (subIdxComp l α μ') g :=
        foldOp_congr_idx D l (fun j hj => by
          have hji : j ≠ i := by rintro rfl; exact hi_notin hj
          simp [subIdxComp, hj, hji]) g
      have hcomp_i : subIdxComp (i :: l) α (Function.update μ' i k) i = α i - k := by
        simp [subIdxComp]
      rw [foldOp_cons, foldOp_cons, hchoose, Function.update_self, hf_eq, hcomp_i, hg_eq]

/-! #### Commutation and absorption for `foldOp` -/

private theorem comm_iterate_on {E₁ D : (E → ℂ) → E → ℂ} (hD : IsWirtDeriv D)
    (hcomm : ∀ {f : E → ℂ} {x : E}, ContDiffAt ℝ 2 f x → E₁ (D f) x = D (E₁ f) x)
    (a : ℕ) {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + (a + 1 : ℕ)) f U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    E₁ (D^[a] f) x = D^[a] (E₁ f) x := by
  induction a generalizing x k with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hDa_c2 : ContDiffOn ℝ (2 : ℕ∞ω) (D^[a] f) U := by
      refine hD.iterate_contDiffOn a (k := 2) ?_ hU
      have hle : ((2 : ℕ) : ℕ∞ω) + (a : ℕ) ≤ k + ((a + 1 + 1 : ℕ) : ℕ∞ω) := by
        rw [natCast_add_eq 2 a (a + 1 + 1) (by omega)]
        exact le_add_of_nonneg_of_le zero_le le_rfl
      simpa using hf.of_le hle
    rw [hcomm (hDa_c2.contDiffAt (hU.mem_nhds hx))]
    have heq : E₁ (D^[a] f) =ᶠ[nhds x] D^[a] (E₁ f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      refine ih (k := k + (1 : ℕ)) ?_ hy
      rw [add_natCast_eq k 1 (a + 1) (a + 1 + 1) (by omega)]
      exact hf
    exact hD.congr_nhds heq

private theorem comm_foldOp_on {m : ℕ} {E₁ : (E → ℂ) → E → ℂ} {D : Fin m → (E → ℂ) → E → ℂ}
    (hD : ∀ j, IsWirtDeriv (D j))
    (hcomm : ∀ j, ∀ {f : E → ℂ} {x : E}, ContDiffAt ℝ 2 f x → E₁ (D j f) x = D j (E₁ f) x)
    (l : List (Fin m)) (α : Fin m → ℕ) {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + (listSum l α + 1 : ℕ)) f U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    E₁ (foldOp D l α f) x = foldOp D l α (E₁ f) x := by
  induction l generalizing x k with
  | nil => rfl
  | cons i l ih =>
    rw [foldOp_cons, foldOp_cons]
    have hinner : ContDiffOn ℝ (k + (α i + 1 : ℕ)) (foldOp D l α f) U := by
      refine foldOp_contDiffOn hD l α (k := k + (α i + 1 : ℕ)) ?_ hU
      rw [add_natCast_eq k (α i + 1) (listSum l α) (listSum (i :: l) α + 1) (by
        simp only [listSum, List.map_cons, List.sum_cons]; omega)]
      exact hf
    rw [comm_iterate_on (hD i) (hcomm i) (α i) hinner hU hx]
    have heq : E₁ (foldOp D l α f) =ᶠ[nhds x] foldOp D l α (E₁ f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      refine ih (k := k + (α i : ℕ)) ?_ hy
      rw [add_natCast_eq k (α i) (listSum l α + 1) (listSum (i :: l) α + 1) (by
        simp only [listSum, List.map_cons, List.sum_cons]; omega)]
      exact hf
    exact ((hD i).iterate_eventuallyEq (α i) heq).eq_of_nhds

private theorem comm_iterate_foldOp_on {m : ℕ} {E₁ : (E → ℂ) → E → ℂ}
    {D : Fin m → (E → ℂ) → E → ℂ} (hE₁ : IsWirtDeriv E₁) (hD : ∀ j, IsWirtDeriv (D j))
    (hcomm : ∀ j, ∀ {f : E → ℂ} {x : E}, ContDiffAt ℝ 2 f x → E₁ (D j f) x = D j (E₁ f) x)
    (a : ℕ) (l : List (Fin m)) (α : Fin m → ℕ) {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + (a + listSum l α : ℕ)) f U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    E₁^[a] (foldOp D l α f) x = foldOp D l α (E₁^[a] f) x := by
  induction a generalizing x k f with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : E₁ (foldOp D l α f) =ᶠ[nhds x] foldOp D l α (E₁ f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      refine comm_foldOp_on hD hcomm l α (k := k + (a : ℕ)) ?_ hU hy
      rw [add_natCast_eq k a (listSum l α + 1) (a + 1 + listSum l α) (by omega)]
      exact hf
    rw [(hE₁.iterate_eventuallyEq a h1).eq_of_nhds]
    refine ih (f := E₁ f) (k := k) ?_ hx
    refine hE₁.contDiffOn ?_ hU
    have heq : (k + ((a + listSum l α : ℕ) : ℕ∞ω)) + ((1 : ℕ) : ℕ∞ω) =
        k + ((a + 1 + listSum l α : ℕ) : ℕ∞ω) :=
      add_natCast_eq k (a + listSum l α) 1 (a + 1 + listSum l α) (by omega)
    simpa using (heq.symm ▸ hf)

private theorem foldOp_comm_foldOp_on {m₁ m₂ : ℕ}
    {D₁ : Fin m₁ → (E → ℂ) → E → ℂ} {D₂ : Fin m₂ → (E → ℂ) → E → ℂ}
    (hD₁ : ∀ i, IsWirtDeriv (D₁ i)) (hD₂ : ∀ j, IsWirtDeriv (D₂ j))
    (hcomm : ∀ i j, ∀ {f : E → ℂ} {x : E}, ContDiffAt ℝ 2 f x →
      D₁ i (D₂ j f) x = D₂ j (D₁ i f) x)
    (l₁ : List (Fin m₁)) (l₂ : List (Fin m₂)) (α : Fin m₁ → ℕ) (β : Fin m₂ → ℕ)
    {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + (listSum l₁ α + listSum l₂ β : ℕ)) f U) (hU : IsOpen U)
    {x : E} (hx : x ∈ U) :
    foldOp D₁ l₁ α (foldOp D₂ l₂ β f) x = foldOp D₂ l₂ β (foldOp D₁ l₁ α f) x := by
  induction l₁ generalizing x k with
  | nil => rfl
  | cons i l₁ ih =>
    rw [foldOp_cons, foldOp_cons]
    have h1 : foldOp D₁ l₁ α (foldOp D₂ l₂ β f) =ᶠ[nhds x]
        foldOp D₂ l₂ β (foldOp D₁ l₁ α f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      refine ih (k := k + (α i : ℕ)) ?_ hy
      rw [add_natCast_eq k (α i) (listSum l₁ α + listSum l₂ β)
        (listSum (i :: l₁) α + listSum l₂ β) (by
          simp only [listSum, List.map_cons, List.sum_cons]; omega)]
      exact hf
    rw [((hD₁ i).iterate_eventuallyEq (α i) h1).eq_of_nhds]
    refine comm_iterate_foldOp_on (hD₁ i) hD₂ (hcomm i) (α i) l₂ β (k := k) ?_ hU hx
    refine foldOp_contDiffOn hD₁ l₁ α (k := k + ((α i + listSum l₂ β : ℕ) : ℕ∞ω)) ?_ hU
    rw [add_natCast_eq k (α i + listSum l₂ β) (listSum l₁ α)
      (listSum (i :: l₁) α + listSum l₂ β) (by
        simp only [listSum, List.map_cons, List.sum_cons]; omega)]
    exact hf

private theorem absorb_foldOp_left_on {m : ℕ} [DecidableEq (Fin m)]
    {D : Fin m → (E → ℂ) → E → ℂ} (hD : ∀ j, IsWirtDeriv (D j))
    (hcomm : ∀ i j, ∀ {f : E → ℂ} {x : E}, ContDiffAt ℝ 2 f x →
      D i (D j f) x = D j (D i f) x)
    (l : List (Fin m)) (hl : l.Nodup) (i : Fin m) (hi : i ∈ l) (α : Fin m → ℕ)
    {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + (listSum l α + 1 : ℕ)) f U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    D i (foldOp D l α f) x = foldOp D l (α + Pi.single i 1) f x := by
  induction l generalizing x k with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨hj_notin, hl_nodup⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hi with rfl | hi_l
    · rw [foldOp_cons, foldOp_cons]
      have hidx : ((α + Pi.single i 1 : Fin m → ℕ)) i = α i + 1 := by simp
      have hsame : foldOp D l (α + Pi.single i 1) f = foldOp D l α f :=
        foldOp_congr_idx D l (fun r hr => by
          have hri : r ≠ i := by rintro rfl; exact hj_notin hr
          simp [hri]) f
      rw [hidx, hsame, ← Function.iterate_succ_apply' (D i) (α i)]
    · rw [foldOp_cons, foldOp_cons]
      have hj_ne : j ≠ i := by rintro rfl; exact hj_notin hi_l
      have hinner : ContDiffOn ℝ (k + (α j + 1 : ℕ)) (foldOp D l α f) U := by
        refine foldOp_contDiffOn hD l α (k := k + (α j + 1 : ℕ)) ?_ hU
        rw [add_natCast_eq k (α j + 1) (listSum l α) (listSum (j :: l) α + 1) (by
          simp only [listSum, List.map_cons, List.sum_cons]; omega)]
        exact hf
      rw [comm_iterate_on (hD j) (hcomm i j) (α j) hinner hU hx]
      have heq : D i (foldOp D l α f) =ᶠ[nhds x] foldOp D l (α + Pi.single i 1) f := by
        filter_upwards [hU.mem_nhds hx] with y hy
        refine ih hl_nodup hi_l (k := k + (α j : ℕ)) ?_ hy
        rw [add_natCast_eq k (α j) (listSum l α + 1) (listSum (j :: l) α + 1) (by
          simp only [listSum, List.map_cons, List.sum_cons]; omega)]
        exact hf
      rw [((hD j).iterate_eventuallyEq (α j) heq).eq_of_nhds]
      simp [Pi.add_apply, Pi.single_eq_of_ne hj_ne]

private theorem conj_foldOp_hol {m : ℕ} (e : Fin m → E) (l : List (Fin m)) (α : Fin m → ℕ)
    (f : E → ℂ) (x : E) :
    conj (foldOp (fun j => dzDir (e j)) l α f x) =
      foldOp (fun j => dzbarDir (e j)) l α (fun y => conj (f y)) x := by
  have h1 : ∀ (v : E) (a : ℕ) (g : E → ℂ) (z : E),
      conj ((dzDir v)^[a] g z) = (dzbarDir v)^[a] (fun y => conj (g y)) z := by
    intro v a g
    induction a with
    | zero => intro z; rfl
    | succ a ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', conj_dzDir]
      have hfun : (fun y => conj ((dzDir v)^[a] g y)) =
          (dzbarDir v)^[a] (fun y => conj (g y)) := funext ih
      rw [hfun]
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [foldOp_cons, foldOp_cons, h1]
    have hfun : (fun y => conj (foldOp (fun j => dzDir (e j)) l α f y)) =
        foldOp (fun j => dzbarDir (e j)) l α (fun y => conj (f y)) := funext ih
    rw [hfun]

private theorem conj_foldOp_bar {m : ℕ} (e : Fin m → E) (l : List (Fin m)) (β : Fin m → ℕ)
    (f : E → ℂ) (x : E) :
    conj (foldOp (fun j => dzbarDir (e j)) l β f x) =
      foldOp (fun j => dzDir (e j)) l β (fun y => conj (f y)) x := by
  have h1 : ∀ (v : E) (b : ℕ) (g : E → ℂ) (z : E),
      conj ((dzbarDir v)^[b] g z) = (dzDir v)^[b] (fun y => conj (g y)) z := by
    intro v b g
    induction b with
    | zero => intro z; rfl
    | succ b ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', conj_dzbarDir]
      have hfun : (fun y => conj ((dzbarDir v)^[b] g y)) =
          (dzDir v)^[b] (fun y => conj (g y)) := funext ih
      rw [hfun]
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [foldOp_cons, foldOp_cons, h1]
    have hfun : (fun y => conj (foldOp (fun j => dzbarDir (e j)) l β f y)) =
        foldOp (fun j => dzDir (e j)) l β (fun y => conj (f y)) := funext ih
    rw [hfun]

/-! ### Public `wirtDir` calculus -/

theorem wirtDir_const_mul {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ) (c : ℂ) (f : E → ℂ) :
    wirtDir e α β (fun y => c * f y) = fun y => c * wirtDir e α β f y := by
  unfold wirtDir
  change foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (fun y => c * f y)) = _
  rw [foldOp_const_mul (fun j => isWirtDeriv_dzbarDir (e j)),
    foldOp_const_mul (fun j => isWirtDeriv_dzDir (e j))]
  rfl

theorem wirtDir_smul {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ) (c : ℂ) (f : E → ℂ) :
    wirtDir e α β (c • f) = c • wirtDir e α β f :=
  wirtDir_const_mul e α β c f

theorem wirtDir_eventuallyEq {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ) {f g : E → ℂ} {x : E}
    (h : f =ᶠ[nhds x] g) : wirtDir e α β f =ᶠ[nhds x] wirtDir e α β g := by
  unfold wirtDir
  exact foldOp_eventuallyEq (fun j => isWirtDeriv_dzDir (e j)) _ α
    (foldOp_eventuallyEq (fun j => isWirtDeriv_dzbarDir (e j)) _ β h)

theorem _root_.ContDiffOn.wirtDir_of_add {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ)
    {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω)) f U) (hU : IsOpen U) :
    ContDiffOn ℝ k (Catlin.wirtDir e α β f) U := by
  unfold Catlin.wirtDir
  refine foldOp_contDiffOn (fun j => isWirtDeriv_dzDir (e j)) (List.finRange m) α ?_ hU
  rw [listSum_finRange]
  refine foldOp_contDiffOn (fun j => isWirtDeriv_dzbarDir (e j)) (List.finRange m) β ?_ hU
  rw [listSum_finRange, add_natCast_eq k (midxAbs α) (midxAbs β) (midxAbs α + midxAbs β) rfl]
  exact hf

theorem wirtDir_sum_on {ι : Type*} [DecidableEq ι] {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ)
    (s : Finset ι) {F : ι → E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hF : ∀ q ∈ s, ContDiffOn ℝ k (F q) U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    wirtDir e α β (fun y => ∑ q ∈ s, F q y) x = ∑ q ∈ s, wirtDir e α β (F q) x := by
  conv_lhs => unfold wirtDir
  change foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (fun y => ∑ q ∈ s, F q y)) x = _
  have heq : foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (fun y => ∑ q ∈ s, F q y)
      =ᶠ[nhds x]
      fun y => ∑ q ∈ s, foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (F q) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    refine foldOp_sum_on (fun j => isWirtDeriv_dzbarDir (e j)) (List.finRange m) β s ?_ hU hy
    intro q hq
    rw [listSum_finRange]
    exact (hF q hq).of_le (le_trans (by exact_mod_cast Nat.le_add_left _ _) hk)
  rw [(foldOp_eventuallyEq (fun j => isWirtDeriv_dzDir (e j)) _ α heq).eq_of_nhds]
  rw [foldOp_sum_on (fun j => isWirtDeriv_dzDir (e j)) (List.finRange m) α s ?_ hU hx]
  · rfl
  · intro q hq
    rw [listSum_finRange]
    refine foldOp_contDiffOn (fun j => isWirtDeriv_dzbarDir (e j)) (List.finRange m) β
      (k := (midxAbs α : ℕ)) ?_ hU
    rw [listSum_finRange,
      natCast_add_eq (midxAbs α) (midxAbs β) (midxAbs α + midxAbs β) rfl]
    exact (hF q hq).of_le hk

theorem wirtDir_add_on {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ) {f g : E → ℂ} {U : Set E}
    {k : ℕ∞ω} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    wirtDir e α β (f + g) x = wirtDir e α β f x + wirtDir e α β g x := by
  have h := wirtDir_sum_on e α β (Finset.univ : Finset (Fin 2))
    (F := ![f, g])
    (fun i _ => by fin_cases i <;> simpa) hU hk hx
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

/-- General directional multi-index Leibniz rule on an open set `U` for `C^k` functions with
`|α| + |β| ≤ k`. -/
theorem wirtDir_mul_on {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ) {f g : E → ℂ} {U : Set E}
    {k : ℕ∞ω} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    wirtDir e α β (f * g) x =
      ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
          wirtDir e μ ν f x * wirtDir e (α - μ) (β - ν) g x := by
  have hsub_finRange : ∀ γ : Fin m → ℕ, subIdxFinset (List.finRange m) γ = Finset.Iic γ := by
    intro γ; ext μ; simp [subIdxFinset, List.mem_finRange]
  have hcomp_finRange : ∀ γ μ : Fin m → ℕ, subIdxComp (List.finRange m) γ μ = γ - μ := by
    intro γ μ; funext j; simp [subIdxComp, List.mem_finRange]
  have hf_ab : ContDiffOn ℝ ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) f U := hf.of_le hk
  have hg_ab : ContDiffOn ℝ ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) g U := hg.of_le hk
  conv_lhs => unfold wirtDir
  change foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (f * g)) x = _
  have heq_bar : foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (f * g) =ᶠ[nhds x]
      fun y => ∑ ν ∈ Finset.Iic β,
        (midxChoose β ν : ℂ) *
          (foldOp (fun j => dzbarDir (e j)) (List.finRange m) ν f y *
            foldOp (fun j => dzbarDir (e j)) (List.finRange m) (β - ν) g y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h1 := foldOp_mul_on (fun j => isWirtDeriv_dzbarDir (e j)) (List.finRange m)
      (List.nodup_finRange m) β
      (by rw [listSum_finRange]; exact hf_ab.of_le (by exact_mod_cast Nat.le_add_left _ _))
      (by rw [listSum_finRange]; exact hg_ab.of_le (by exact_mod_cast Nat.le_add_left _ _))
      hU hy
    simpa [hsub_finRange, hcomp_finRange, mul_assoc] using h1
  have hbar_f_smooth : ∀ ν ∈ Finset.Iic β,
      ContDiffOn ℝ (midxAbs α : ℕ)
        (foldOp (fun j => dzbarDir (e j)) (List.finRange m) ν f) U := by
    intro ν hν
    refine foldOp_contDiffOn (fun j => isWirtDeriv_dzbarDir (e j)) (List.finRange m) ν
      (k := (midxAbs α : ℕ)) ?_ hU
    rw [listSum_finRange, natCast_add_eq (midxAbs α) (midxAbs ν) (midxAbs α + midxAbs ν) rfl]
    have hle : midxAbs α + midxAbs ν ≤ midxAbs α + midxAbs β :=
      Nat.add_le_add_left (Finset.sum_le_sum fun j _ => (Finset.mem_Iic.mp hν) j) _
    exact hf_ab.of_le (by exact_mod_cast hle)
  have hbar_g_smooth : ∀ ν ∈ Finset.Iic β,
      ContDiffOn ℝ (midxAbs α : ℕ)
        (foldOp (fun j => dzbarDir (e j)) (List.finRange m) (β - ν) g) U := by
    intro ν _
    refine foldOp_contDiffOn (fun j => isWirtDeriv_dzbarDir (e j)) (List.finRange m) (β - ν)
      (k := (midxAbs α : ℕ)) ?_ hU
    rw [listSum_finRange,
      natCast_add_eq (midxAbs α) (midxAbs (β - ν)) (midxAbs α + midxAbs (β - ν)) rfl]
    have hle : midxAbs α + midxAbs (β - ν) ≤ midxAbs α + midxAbs β :=
      Nat.add_le_add_left (Finset.sum_le_sum fun j _ => Nat.sub_le _ _) _
    exact hg_ab.of_le (by exact_mod_cast hle)
  rw [(foldOp_eventuallyEq (fun j => isWirtDeriv_dzDir (e j)) _ α heq_bar).eq_of_nhds]
  rw [foldOp_sum_on (fun j => isWirtDeriv_dzDir (e j)) (List.finRange m) α (Finset.Iic β)
    (fun ν hν => by
      rw [listSum_finRange]
      exact contDiffOn_const.mul ((hbar_f_smooth ν hν).mul (hbar_g_smooth ν hν))) hU hx]
  have hhol_each : ∀ ν ∈ Finset.Iic β,
      foldOp (fun j => dzDir (e j)) (List.finRange m) α
          (fun y => (midxChoose β ν : ℂ) *
            (foldOp (fun j => dzbarDir (e j)) (List.finRange m) ν f y *
              foldOp (fun j => dzbarDir (e j)) (List.finRange m) (β - ν) g y)) x =
        ∑ μ ∈ Finset.Iic α,
          (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
            wirtDir e μ ν f x * wirtDir e (α - μ) (β - ν) g x := by
    intro ν hν
    rw [foldOp_const_mul (fun j => isWirtDeriv_dzDir (e j))]
    change (midxChoose β ν : ℂ) *
        foldOp (fun j => dzDir (e j)) (List.finRange m) α
          (foldOp (fun j => dzbarDir (e j)) (List.finRange m) ν f *
            foldOp (fun j => dzbarDir (e j)) (List.finRange m) (β - ν) g) x = _
    rw [foldOp_mul_on (fun j => isWirtDeriv_dzDir (e j)) (List.finRange m)
      (List.nodup_finRange m) α
      (by rw [listSum_finRange]; exact hbar_f_smooth ν hν)
      (by rw [listSum_finRange]; exact hbar_g_smooth ν hν) hU hx]
    rw [hsub_finRange, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hcomp_finRange]
    change (midxChoose β ν : ℂ) *
        ((midxChoose α μ : ℂ) * wirtDir e μ ν f x * wirtDir e (α - μ) (β - ν) g x) = _
    ring
  rw [Finset.sum_congr rfl hhol_each, Finset.sum_comm]

/-- Conjugation exchanges `α` and `β` on `C^k` functions (`|α| + |β| ≤ k`):
`conj (D^α D̄^β f (x)) = D^β D̄^α (conj ∘ f) (x)`. -/
theorem conj_wirtDir_on {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ) {f : E → ℂ} {U : Set E}
    {k : ℕ∞ω} (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    conj (wirtDir e α β f x) = wirtDir e β α (fun y => conj (f y)) x := by
  unfold wirtDir
  change conj (foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f) x) =
    foldOp (fun j => dzDir (e j)) (List.finRange m) β
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) α (fun y => conj (f y))) x
  rw [conj_foldOp_hol]
  have hinner : ∀ y,
      conj (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f y) =
        foldOp (fun j => dzDir (e j)) (List.finRange m) β (fun z => conj (f z)) y :=
    conj_foldOp_bar e (List.finRange m) β f
  simp_rw [hinner]
  refine foldOp_comm_foldOp_on
    (fun j => isWirtDeriv_dzbarDir (e j)) (fun j => isWirtDeriv_dzDir (e j))
    (fun i j _ _ h2 => (dzDir_dzbarDir_comm h2 (e j) (e i)).symm)
    (List.finRange m) (List.finRange m) α β (k := 0) ?_ hU hx
  rw [listSum_finRange, listSum_finRange, zero_add]
  exact (Complex.conjCLE.contDiff.comp_contDiffOn hf).of_le hk

theorem dzDir_wirtDir_on {m : ℕ} (e : Fin m → E) (i : Fin m) (α β : Fin m → ℕ)
    {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    dzDir (e i) (wirtDir e α β f) x = wirtDir e (α + Pi.single i 1) β f x := by
  unfold wirtDir
  change dzDir (e i) (foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f)) x =
    foldOp (fun j => dzDir (e j)) (List.finRange m) (α + Pi.single i 1)
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f) x
  refine absorb_foldOp_left_on (fun j => isWirtDeriv_dzDir (e j))
    (fun a b _ _ h2 => dzDir_comm h2 (e a) (e b))
    (List.finRange m) (List.nodup_finRange m) i (List.mem_finRange i) α (k := 0) ?_ hU hx
  rw [listSum_finRange, zero_add]
  refine foldOp_contDiffOn (fun j => isWirtDeriv_dzbarDir (e j)) (List.finRange m) β
    (k := ((midxAbs α + 1 : ℕ) : ℕ∞ω)) ?_ hU
  rw [listSum_finRange,
    natCast_add_eq (midxAbs α + 1) (midxAbs β) (midxAbs α + midxAbs β + 1) (by omega)]
  exact hf.of_le hk

theorem wirtDir_dzDir_on {m : ℕ} (e : Fin m → E) (i : Fin m) (α β : Fin m → ℕ)
    {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    wirtDir e α β (dzDir (e i) f) x = wirtDir e (α + Pi.single i 1) β f x := by
  rw [← dzDir_wirtDir_on e i α β hf hU hk hx]
  unfold wirtDir
  change foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (dzDir (e i) f)) x =
    dzDir (e i) (foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f)) x
  have h1 : foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (dzDir (e i) f) =ᶠ[nhds x]
      dzDir (e i) (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    symm
    refine comm_foldOp_on (fun j => isWirtDeriv_dzbarDir (e j))
      (fun j _ _ h2 => dzDir_dzbarDir_comm h2 (e i) (e j))
      (List.finRange m) β (k := (midxAbs α : ℕ)) ?_ hU hy
    rw [listSum_finRange,
      natCast_add_eq (midxAbs α) (midxAbs β + 1) (midxAbs α + midxAbs β + 1) (by omega)]
    exact hf.of_le hk
  rw [(foldOp_eventuallyEq (fun j => isWirtDeriv_dzDir (e j)) _ α h1).eq_of_nhds]
  symm
  refine comm_foldOp_on (fun j => isWirtDeriv_dzDir (e j))
    (fun j _ _ h2 => dzDir_comm h2 (e i) (e j))
    (List.finRange m) α (k := 0) ?_ hU hx
  rw [listSum_finRange, zero_add]
  refine foldOp_contDiffOn (fun j => isWirtDeriv_dzbarDir (e j)) (List.finRange m) β
    (k := ((midxAbs α + 1 : ℕ) : ℕ∞ω)) ?_ hU
  rw [listSum_finRange,
    natCast_add_eq (midxAbs α + 1) (midxAbs β) (midxAbs α + midxAbs β + 1) (by omega)]
  exact hf.of_le hk

theorem dzbarDir_wirtDir_on {m : ℕ} (e : Fin m → E) (i : Fin m) (α β : Fin m → ℕ)
    {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    dzbarDir (e i) (wirtDir e α β f) x = wirtDir e α (β + Pi.single i 1) f x := by
  unfold wirtDir
  change dzbarDir (e i) (foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f)) x =
    foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) (β + Pi.single i 1) f) x
  have h1 : dzbarDir (e i) (foldOp (fun j => dzDir (e j)) (List.finRange m) α
        (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f)) x =
      foldOp (fun j => dzDir (e j)) (List.finRange m) α
        (dzbarDir (e i) (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f)) x := by
    refine comm_foldOp_on (fun j => isWirtDeriv_dzDir (e j))
      (fun j _ _ h2 => (dzDir_dzbarDir_comm h2 (e j) (e i)).symm)
      (List.finRange m) α (k := 0) ?_ hU hx
    rw [listSum_finRange, zero_add]
    refine foldOp_contDiffOn (fun j => isWirtDeriv_dzbarDir (e j)) (List.finRange m) β
      (k := ((midxAbs α + 1 : ℕ) : ℕ∞ω)) ?_ hU
    rw [listSum_finRange,
      natCast_add_eq (midxAbs α + 1) (midxAbs β) (midxAbs α + midxAbs β + 1) (by omega)]
    exact hf.of_le hk
  rw [h1]
  have heq : dzbarDir (e i) (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f) =ᶠ[nhds x]
      foldOp (fun j => dzbarDir (e j)) (List.finRange m) (β + Pi.single i 1) f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    refine absorb_foldOp_left_on (fun j => isWirtDeriv_dzbarDir (e j))
      (fun a b _ _ h2 => dzbarDir_comm h2 (e a) (e b))
      (List.finRange m) (List.nodup_finRange m) i (List.mem_finRange i) β
      (k := (midxAbs α : ℕ)) ?_ hU hy
    rw [listSum_finRange,
      natCast_add_eq (midxAbs α) (midxAbs β + 1) (midxAbs α + midxAbs β + 1) (by omega)]
    exact hf.of_le hk
  exact (foldOp_eventuallyEq (fun j => isWirtDeriv_dzDir (e j)) _ α heq).eq_of_nhds

theorem wirtDir_dzbarDir_on {m : ℕ} (e : Fin m → E) (i : Fin m) (α β : Fin m → ℕ)
    {f : E → ℂ} {U : Set E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : E} (hx : x ∈ U) :
    wirtDir e α β (dzbarDir (e i) f) x = wirtDir e α (β + Pi.single i 1) f x := by
  unfold wirtDir
  change foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (dzbarDir (e i) f)) x =
    foldOp (fun j => dzDir (e j)) (List.finRange m) α
      (foldOp (fun j => dzbarDir (e j)) (List.finRange m) (β + Pi.single i 1) f) x
  have heq : foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (dzbarDir (e i) f) =ᶠ[nhds x]
      foldOp (fun j => dzbarDir (e j)) (List.finRange m) (β + Pi.single i 1) f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hcomm : dzbarDir (e i) (foldOp (fun j => dzbarDir (e j)) (List.finRange m) β f) y =
        foldOp (fun j => dzbarDir (e j)) (List.finRange m) β (dzbarDir (e i) f) y := by
      refine comm_foldOp_on (fun j => isWirtDeriv_dzbarDir (e j))
        (fun j _ _ h2 => dzbarDir_comm h2 (e i) (e j))
        (List.finRange m) β (k := (midxAbs α : ℕ)) ?_ hU hy
      rw [listSum_finRange,
        natCast_add_eq (midxAbs α) (midxAbs β + 1) (midxAbs α + midxAbs β + 1) (by omega)]
      exact hf.of_le hk
    rw [← hcomm]
    refine absorb_foldOp_left_on (fun j => isWirtDeriv_dzbarDir (e j))
      (fun a b _ _ h2 => dzbarDir_comm h2 (e a) (e b))
      (List.finRange m) (List.nodup_finRange m) i (List.mem_finRange i) β
      (k := (midxAbs α : ℕ)) ?_ hU hy
    rw [listSum_finRange,
      natCast_add_eq (midxAbs α) (midxAbs β + 1) (midxAbs α + midxAbs β + 1) (by omega)]
    exact hf.of_le hk
  exact (foldOp_eventuallyEq (fun j => isWirtDeriv_dzDir (e j)) _ α heq).eq_of_nhds

end AbstractFoldDerivation

/-! ### Coordinate Wirtinger calculus on `ℂⁿ` -/

section CoordCalculus

variable {n : ℕ}

@[simp] theorem dz_const (j : Fin n) (c : ℂ) (x : Cn n) : dz j (fun _ => c) x = 0 :=
  dzDir_const _ c x

@[simp] theorem dzbar_const (j : Fin n) (c : ℂ) (x : Cn n) : dzbar j (fun _ => c) x = 0 :=
  dzbarDir_const _ c x

theorem dz_neg (j : Fin n) (f : Cn n → ℂ) (x : Cn n) : dz j (-f) x = -dz j f x :=
  dzDir_neg _ f x

theorem dzbar_neg (j : Fin n) (f : Cn n → ℂ) (x : Cn n) : dzbar j (-f) x = -dzbar j f x :=
  dzbarDir_neg _ f x

theorem dz_const_mul (j : Fin n) (c : ℂ) (f : Cn n → ℂ) (x : Cn n) :
    dz j (fun y => c * f y) x = c * dz j f x :=
  dzDir_smul_fn _ c f x

theorem dzbar_const_mul (j : Fin n) (c : ℂ) (f : Cn n → ℂ) (x : Cn n) :
    dzbar j (fun y => c * f y) x = c * dzbar j f x :=
  dzbarDir_smul_fn _ c f x

theorem dz_smul (j : Fin n) (c : ℂ) (f : Cn n → ℂ) (x : Cn n) :
    dz j (c • f) x = c * dz j f x :=
  dzDir_smul_fn _ c f x

theorem dzbar_smul (j : Fin n) (c : ℂ) (f : Cn n → ℂ) (x : Cn n) :
    dzbar j (c • f) x = c * dzbar j f x :=
  dzbarDir_smul_fn _ c f x

theorem dz_add (j : Fin n) {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    dz j (f + g) x = dz j f x + dz j g x :=
  dzDir_add hf hg (Cn.e j)

theorem dzbar_add (j : Fin n) {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    dzbar j (f + g) x = dzbar j f x + dzbar j g x :=
  dzbarDir_add hf hg (Cn.e j)

theorem dz_sub (j : Fin n) {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    dz j (f - g) x = dz j f x - dz j g x :=
  dzDir_sub hf hg (Cn.e j)

theorem dzbar_sub (j : Fin n) {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    dzbar j (f - g) x = dzbar j f x - dzbar j g x :=
  dzbarDir_sub hf hg (Cn.e j)

theorem wirt_const_mul (α β : Fin n → ℕ) (c : ℂ) (f : Cn n → ℂ) :
    wirt α β (fun y => c * f y) = fun y => c * wirt α β f y :=
  wirtDir_const_mul _ α β c f

theorem wirt_smul (α β : Fin n → ℕ) (c : ℂ) (f : Cn n → ℂ) :
    wirt α β (c • f) = c • wirt α β f :=
  wirtDir_smul _ α β c f

theorem wirt_eventuallyEq (α β : Fin n → ℕ) {f g : Cn n → ℂ} {x : Cn n} (h : f =ᶠ[nhds x] g) :
    wirt α β f =ᶠ[nhds x] wirt α β g :=
  wirtDir_eventuallyEq _ α β h

theorem wirt_congr_of_eventuallyEq (α β : Fin n → ℕ) {f g : Cn n → ℂ} {x : Cn n}
    (h : f =ᶠ[nhds x] g) :
    wirt α β f x = wirt α β g x :=
  wirtDir_congr_of_eventuallyEq _ α β h

theorem _root_.ContDiffOn.wirt_of_add (α β : Fin n → ℕ) {f : Cn n → ℂ} {U : Set (Cn n)}
    {k : ℕ∞ω} (hf : ContDiffOn ℝ (k + ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω)) f U)
    (hU : IsOpen U) :
    ContDiffOn ℝ k (Catlin.wirt α β f) U :=
  hf.wirtDir_of_add (fun j => Cn.e j) α β hU

theorem SmoothNear.dz {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x) (j : Fin n) :
    SmoothNear (Catlin.dz j f) x :=
  hf.dzDir (Cn.e j)

theorem SmoothNear.dzbar {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x) (j : Fin n) :
    SmoothNear (Catlin.dzbar j f) x :=
  hf.dzbarDir (Cn.e j)

theorem wirt_sum_on {ι : Type*} [DecidableEq ι] (α β : Fin n → ℕ) (s : Finset ι)
    {F : ι → Cn n → ℂ} {U : Set (Cn n)} {k : ℕ∞ω}
    (hF : ∀ q ∈ s, ContDiffOn ℝ k (F q) U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {x : Cn n} (hx : x ∈ U) :
    wirt α β (fun y => ∑ q ∈ s, F q y) x = ∑ q ∈ s, wirt α β (F q) x :=
  wirtDir_sum_on _ α β s hF hU hk hx

theorem wirt_add_on (α β : Fin n → ℕ) {f g : Cn n → ℂ} {U : Set (Cn n)} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {x : Cn n} (hx : x ∈ U) :
    wirt α β (f + g) x = wirt α β f x + wirt α β g x :=
  wirtDir_add_on _ α β hf hg hU hk hx

theorem wirt_add (α β : Fin n → ℕ) {f g : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x)
    (hg : SmoothNear g x) :
    wirt α β (f + g) x = wirt α β f x + wirt α β g x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact wirt_add_on α β (hfU.mono Set.inter_subset_left) (hgV.mono Set.inter_subset_right)
    (hU.inter hV) (by simp) ⟨hxU, hxV⟩

theorem wirt_sub (α β : Fin n → ℕ) {f g : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x)
    (hg : SmoothNear g x) :
    wirt α β (f - g) x = wirt α β f x - wirt α β g x := by
  have hneg : -g = (-1 : ℂ) • g := by funext y; simp
  rw [sub_eq_add_neg, wirt_add α β hf hg.neg, hneg, wirt_smul, Pi.smul_apply]
  ring

/-- General `C^k` multi-index Leibniz rule on an open set `U ⊆ ℂⁿ` (`|α| + |β| ≤ k`):
serves both `found:leibniz` (`k = ∞`) and `found:leibniz-wirtinger` (finite `k`). -/
theorem wirt_mul_on (α β : Fin n → ℕ) {f g : Cn n → ℂ} {U : Set (Cn n)} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {x : Cn n} (hx : x ∈ U) :
    wirt α β (f * g) x =
      ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
          wirt μ ν f x * wirt (α - μ) (β - ν) g x :=
  wirtDir_mul_on _ α β hf hg hU hk hx

/-- Multi-index Leibniz rule for `f, g` smooth near `x`. -/
theorem wirt_mul (α β : Fin n → ℕ) {f g : Cn n → ℂ} {x : Cn n}
    (hf : SmoothNear f x) (hg : SmoothNear g x) :
    wirt α β (f * g) x =
      ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
          wirt μ ν f x * wirt (α - μ) (β - ν) g x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact wirt_mul_on α β (hfU.mono Set.inter_subset_left) (hgV.mono Set.inter_subset_right)
    (hU.inter hV) (by simp) ⟨hxU, hxV⟩

/-- Factorial-normalized multi-index Leibniz rule (`D^α D̄^β (f*g) / (α! β!)`), directly matching
Taylor-coefficient multiplication in `c84:aux:W1-pi-calculus`. -/
theorem wirt_mul_div_midxFact (α β : Fin n → ℕ) {f g : Cn n → ℂ} {x : Cn n}
    (hf : SmoothNear f x) (hg : SmoothNear g x) :
    wirt α β (f * g) x / ((midxFact α : ℂ) * (midxFact β : ℂ)) =
      ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
        (wirt μ ν f x / ((midxFact μ : ℂ) * (midxFact ν : ℂ))) *
          (wirt (α - μ) (β - ν) g x / ((midxFact (α - μ) : ℂ) * (midxFact (β - ν) : ℂ))) := by
  rw [wirt_mul α β hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hα : (midxFact α : ℂ) =
      (midxChoose α μ : ℂ) * ((midxFact μ : ℂ) * (midxFact (α - μ) : ℂ)) := by
    exact_mod_cast (midxChoose_mul_midxFact (Finset.mem_Iic.mp hμ)).symm
  have hβ : (midxFact β : ℂ) =
      (midxChoose β ν : ℂ) * ((midxFact ν : ℂ) * (midxFact (β - ν) : ℂ)) := by
    exact_mod_cast (midxChoose_mul_midxFact (Finset.mem_Iic.mp hν)).symm
  have hμ_ne : (midxFact μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos μ).ne'
  have hν_ne : (midxFact ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos ν).ne'
  have hαμ_ne : (midxFact (α - μ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos _).ne'
  have hβν_ne : (midxFact (β - ν) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos _).ne'
  have hcα_ne : (midxChoose α μ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (midxChoose_pos (Finset.mem_Iic.mp hμ)).ne'
  have hcβ_ne : (midxChoose β ν : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (midxChoose_pos (Finset.mem_Iic.mp hν)).ne'
  rw [hα, hβ]
  field_simp

/-- Conjugation of `wirt` on `C^k(U)` (`|α| + |β| ≤ k`):
`conj (D^α D̄^β f (x)) = D^β D̄^α (conj ∘ f) (x)`. -/
theorem conj_wirt_on (α β : Fin n → ℕ) {f : Cn n → ℂ} {U : Set (Cn n)} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {x : Cn n} (hx : x ∈ U) :
    conj (wirt α β f x) = wirt β α (fun y => conj (f y)) x :=
  conj_wirtDir_on _ α β hf hU hk hx

theorem wirt_conj_on (α β : Fin n → ℕ) {f : Cn n → ℂ} {U : Set (Cn n)} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {x : Cn n} (hx : x ∈ U) :
    wirt α β (fun y => conj (f y)) x = conj (wirt β α f x) := by
  have hk' : ((midxAbs β + midxAbs α : ℕ) : ℕ∞ω) ≤ k := by
    rwa [add_comm (midxAbs β) (midxAbs α)]
  exact (conj_wirt_on β α hf hU hk' hx).symm

/-- Conjugation of `wirt` for `f` smooth near `x`:
`conj (D^α D̄^β f (x)) = D^β D̄^α (conj ∘ f) (x)`. -/
theorem conj_wirt (α β : Fin n → ℕ) {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x) :
    conj (wirt α β f x) = wirt β α (fun y => conj (f y)) x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact conj_wirt_on α β hfU hU (by simp) hxU

theorem wirt_conj (α β : Fin n → ℕ) {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x) :
    wirt α β (fun y => conj (f y)) x = conj (wirt β α f x) :=
  (conj_wirt β α hf).symm

theorem dz_wirt_on (j : Fin n) (α β : Fin n → ℕ) {f : Cn n → ℂ} {U : Set (Cn n)} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : Cn n} (hx : x ∈ U) :
    dz j (wirt α β f) x = wirt (α + Pi.single j 1) β f x :=
  dzDir_wirtDir_on _ j α β hf hU hk hx

theorem wirt_dz_on (j : Fin n) (α β : Fin n → ℕ) {f : Cn n → ℂ} {U : Set (Cn n)} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : Cn n} (hx : x ∈ U) :
    wirt α β (dz j f) x = wirt (α + Pi.single j 1) β f x :=
  wirtDir_dzDir_on _ j α β hf hU hk hx

theorem dzbar_wirt_on (j : Fin n) (α β : Fin n → ℕ) {f : Cn n → ℂ} {U : Set (Cn n)} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : Cn n} (hx : x ∈ U) :
    dzbar j (wirt α β f) x = wirt α (β + Pi.single j 1) f x :=
  dzbarDir_wirtDir_on _ j α β hf hU hk hx

theorem wirt_dzbar_on (j : Fin n) (α β : Fin n → ℕ) {f : Cn n → ℂ} {U : Set (Cn n)} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U)
    (hk : ((midxAbs α + midxAbs β + 1 : ℕ) : ℕ∞ω) ≤ k) {x : Cn n} (hx : x ∈ U) :
    wirt α β (dzbar j f) x = wirt α (β + Pi.single j 1) f x :=
  wirtDir_dzbarDir_on _ j α β hf hU hk hx

theorem dz_wirt (j : Fin n) (α β : Fin n → ℕ) {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x) :
    dz j (wirt α β f) x = wirt (α + Pi.single j 1) β f x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact dz_wirt_on j α β hfU hU (by simp) hxU

theorem wirt_dz (j : Fin n) (α β : Fin n → ℕ) {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x) :
    wirt α β (dz j f) x = wirt (α + Pi.single j 1) β f x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact wirt_dz_on j α β hfU hU (by simp) hxU

theorem dzbar_wirt (j : Fin n) (α β : Fin n → ℕ) {f : Cn n → ℂ} {x : Cn n}
    (hf : SmoothNear f x) :
    dzbar j (wirt α β f) x = wirt α (β + Pi.single j 1) f x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact dzbar_wirt_on j α β hfU hU (by simp) hxU

theorem wirt_dzbar (j : Fin n) (α β : Fin n → ℕ) {f : Cn n → ℂ} {x : Cn n}
    (hf : SmoothNear f x) :
    wirt α β (dzbar j f) x = wirt α (β + Pi.single j 1) f x := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf
  exact wirt_dzbar_on j α β hfU hU (by simp) hxU

end CoordCalculus

/-! ### Vector fields as derivations and Lie bracket action -/

section VectorFieldCalculus

variable {n : ℕ}

theorem dAt_mul {f g : Cn n → ℂ} {z : Cn n} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (ξ : Cn n) :
    dAt (f * g) z ξ = dAt f z ξ * g z + f z * dAt g z ξ := by
  rw [dAt_eq_dzDir, dAt_eq_dzDir, dAt_eq_dzDir]
  exact dzDir_mul hf hg ξ

@[simp] theorem VField.apply_const (L : VField n) (c : ℂ) (z : Cn n) :
    L.apply (fun _ => c) z = 0 := by
  simp [VField.apply_def]

@[simp] theorem VField.applyBar_const (L : VField n) (c : ℂ) (z : Cn n) :
    L.applyBar (fun _ => c) z = 0 := by
  simp [VField.applyBar_def]

theorem VField.apply_const_mul (L : VField n) (c : ℂ) (f : Cn n → ℂ) (z : Cn n) :
    L.apply (fun y => c * f y) z = c * L.apply f z := by
  rw [VField.apply_eq_dzDir, VField.apply_eq_dzDir]
  exact dzDir_smul_fn (L z) c f z

theorem VField.applyBar_const_mul (L : VField n) (c : ℂ) (f : Cn n → ℂ) (z : Cn n) :
    L.applyBar (fun y => c * f y) z = c * L.applyBar f z := by
  rw [VField.applyBar_eq_dzbarDir, VField.applyBar_eq_dzbarDir]
  exact dzbarDir_smul_fn (L z) c f z

theorem VField.apply_add (L : VField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L.apply (f + g) z = L.apply f z + L.apply g z := by
  rw [VField.apply_eq_dzDir, VField.apply_eq_dzDir, VField.apply_eq_dzDir]
  exact dzDir_add hf hg (L z)

theorem VField.applyBar_add (L : VField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L.applyBar (f + g) z = L.applyBar f z + L.applyBar g z := by
  rw [VField.applyBar_eq_dzbarDir, VField.applyBar_eq_dzbarDir, VField.applyBar_eq_dzbarDir]
  exact dzbarDir_add hf hg (L z)

theorem VField.apply_mul (L : VField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L.apply (f * g) z = L.apply f z * g z + f z * L.apply g z := by
  rw [VField.apply_eq_dzDir, VField.apply_eq_dzDir, VField.apply_eq_dzDir]
  exact dzDir_mul hf hg (L z)

theorem VField.applyBar_mul (L : VField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L.applyBar (f * g) z = L.applyBar f z * g z + f z * L.applyBar g z := by
  rw [VField.applyBar_eq_dzbarDir, VField.applyBar_eq_dzbarDir, VField.applyBar_eq_dzbarDir]
  exact dzbarDir_mul hf hg (L z)

@[simp] theorem CVField.apply_const (Z : CVField n) (c : ℂ) (z : Cn n) :
    Z.apply (fun _ => c) z = 0 := by
  simp [CVField.apply]

theorem CVField.apply_const_mul (Z : CVField n) (c : ℂ) (f : Cn n → ℂ) (z : Cn n) :
    Z.apply (fun y => c * f y) z = c * Z.apply f z := by
  simp only [CVField.apply, VField.apply_const_mul, VField.applyBar_const_mul, mul_add]

theorem CVField.apply_smul (Z : CVField n) (c : ℂ) (f : Cn n → ℂ) (z : Cn n) :
    Z.apply (c • f) z = c * Z.apply f z :=
  Z.apply_const_mul c f z

theorem CVField.apply_add (Z : CVField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    Z.apply (f + g) z = Z.apply f z + Z.apply g z := by
  simp only [CVField.apply, VField.apply_add _ hf hg, VField.applyBar_add _ hf hg]
  ring

theorem CVField.apply_sub (Z : CVField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    Z.apply (f - g) z = Z.apply f z - Z.apply g z := by
  have hneg : -g = (-1 : ℂ) • g := by funext y; simp
  rw [sub_eq_add_neg, Z.apply_add hf hg.neg, hneg, Z.apply_smul]
  ring

theorem CVField.apply_sum {ι : Type*} [DecidableEq ι] (Z : CVField n) (s : Finset ι)
    {F : ι → Cn n → ℂ} {z : Cn n} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    Z.apply (fun y => ∑ i ∈ s, F i y) z = ∑ i ∈ s, Z.apply (F i) z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_diff : DifferentiableAt ℝ (F a) z := hF a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun y => ∑ i ∈ s, F i y) z :=
      DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    change Z.apply (F a + fun y => ∑ i ∈ s, F i y) z = _
    rw [Z.apply_add ha_diff hs_diff, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

/-- Complex vector field product rule: `Z (f * g) = (Z f) g + f (Z g)`. -/
theorem CVField.apply_mul (Z : CVField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    Z.apply (f * g) z = Z.apply f z * g z + f z * Z.apply g z := by
  simp only [CVField.apply, VField.apply_mul _ hf hg, VField.applyBar_mul _ hf hg]
  ring

private theorem differentiableAt_fderiv_apply_cn {f : Cn n → ℂ} {x : Cn n}
    (hf : ContDiffAt ℝ 2 f x) (v : Cn n) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y v) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact hdf.clm_apply (differentiableAt_const v)

/-- Action of the Lie bracket of two complex vector fields on a `C²` function:
`[X, Y] f = X (Y f) - Y (X f)`. -/
theorem CVField.bracket_apply {X Y : CVField n} {f : Cn n → ℂ} {z : Cn n}
    (hX : ∀ k, DifferentiableAt ℝ (X.coeff k) z ∧ DifferentiableAt ℝ (X.coeffBar k) z)
    (hY : ∀ k, DifferentiableAt ℝ (Y.coeff k) z ∧ DifferentiableAt ℝ (Y.coeffBar k) z)
    (hf : ContDiffAt ℝ 2 f z) :
    (X.bracket Y).apply f z = X.apply (Y.apply f) z - Y.apply (X.apply f) z := by
  have hdz_diff : ∀ k : Fin n, DifferentiableAt ℝ (dz k f) z := by
    intro k
    have hd1 := differentiableAt_fderiv_apply_cn hf (Cn.e k)
    have hd2 := differentiableAt_fderiv_apply_cn hf (Complex.I • (Cn.e k : Cn n))
    unfold dz dzDir
    exact (hd1.sub (hd2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hdzbar_diff : ∀ k : Fin n, DifferentiableAt ℝ (dzbar k f) z := by
    intro k
    have hd1 := differentiableAt_fderiv_apply_cn hf (Cn.e k)
    have hd2 := differentiableAt_fderiv_apply_cn hf (Complex.I • (Cn.e k : Cn n))
    unfold dzbar dzbarDir
    exact (hd1.add (hd2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have expand_XY : ∀ (A B : CVField n),
      (∀ k, DifferentiableAt ℝ (B.coeff k) z ∧ DifferentiableAt ℝ (B.coeffBar k) z) →
      A.apply (B.apply f) z =
        (∑ l, A.apply (B.coeff l) z * dz l f z + ∑ l, B.coeff l z * A.apply (dz l f) z) +
        (∑ l, A.apply (B.coeffBar l) z * dzbar l f z +
          ∑ l, B.coeffBar l z * A.apply (dzbar l f) z) := by
    intro A B hB
    have heq : B.apply f = (fun y => ∑ l, (B.coeff l * dz l f) y) +
        (fun y => ∑ l, (B.coeffBar l * dzbar l f) y) := by
      funext y; exact B.apply_def f y
    rw [heq, A.apply_add
      (DifferentiableAt.fun_sum fun l _ => (hB l).1.mul (hdz_diff l))
      (DifferentiableAt.fun_sum fun l _ => (hB l).2.mul (hdzbar_diff l)),
      A.apply_sum Finset.univ (fun l _ => (hB l).1.mul (hdz_diff l)),
      A.apply_sum Finset.univ (fun l _ => (hB l).2.mul (hdzbar_diff l))]
    have hs1 : (∑ l, A.apply (B.coeff l * dz l f) z) =
        ∑ l, (A.apply (B.coeff l) z * dz l f z + B.coeff l z * A.apply (dz l f) z) :=
      Finset.sum_congr rfl fun l _ => A.apply_mul (hB l).1 (hdz_diff l)
    have hs2 : (∑ l, A.apply (B.coeffBar l * dzbar l f) z) =
        ∑ l, (A.apply (B.coeffBar l) z * dzbar l f z + B.coeffBar l z * A.apply (dzbar l f) z) :=
      Finset.sum_congr rfl fun l _ => A.apply_mul (hB l).2 (hdzbar_diff l)
    rw [hs1, hs2, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [expand_XY X Y hY, expand_XY Y X hX]
  have hcancel :
      (∑ l, Y.coeff l z * X.apply (dz l f) z + ∑ l, Y.coeffBar l z * X.apply (dzbar l f) z) =
      (∑ k, X.coeff k z * Y.apply (dz k f) z + ∑ k, X.coeffBar k z * Y.apply (dzbar k f) z) := by
    simp only [CVField.apply_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h11 : (∑ l, ∑ k, Y.coeff l z * (X.coeff k z * dz k (dz l f) z)) =
        ∑ k, ∑ l, X.coeff k z * (Y.coeff l z * dz l (dz k f) z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [dz_comm hf k l]; ring
    have h12 : (∑ l, ∑ k, Y.coeff l z * (X.coeffBar k z * dzbar k (dz l f) z)) =
        ∑ k, ∑ l, X.coeffBar k z * (Y.coeff l z * dz l (dzbar k f) z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [dz_dzbar_comm hf l k]; ring
    have h21 : (∑ l, ∑ k, Y.coeffBar l z * (X.coeff k z * dz k (dzbar l f) z)) =
        ∑ k, ∑ l, X.coeff k z * (Y.coeffBar l z * dzbar l (dz k f) z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [dz_dzbar_comm hf k l]; ring
    have h22 : (∑ l, ∑ k, Y.coeffBar l z * (X.coeffBar k z * dzbar k (dzbar l f) z)) =
        ∑ k, ∑ l, X.coeffBar k z * (Y.coeffBar l z * dzbar l (dzbar k f) z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [dzbar_comm hf k l]; ring
    rw [h11, h12, h21, h22]
    abel
  rw [CVField.apply_def]
  simp only [CVField.bracket_coeff, CVField.bracket_coeffBar, sub_mul, Finset.sum_sub_distrib]
  linear_combination -hcancel

/-- Smooth-on-open-set specialization of `CVField.bracket_apply`. -/
theorem CVField.SmoothOn.bracket_apply {X Y : CVField n} {U : Set (Cn n)}
    (hX : X.SmoothOn U) (hY : Y.SmoothOn U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) {z : Cn n} (hz : z ∈ U) :
    (X.bracket Y).apply f z = X.apply (Y.apply f) z - Y.apply (X.apply f) z := by
  have diff_field : ∀ {Z : CVField n}, Z.SmoothOn U →
      ∀ k, DifferentiableAt ℝ (Z.coeff k) z ∧ DifferentiableAt ℝ (Z.coeffBar k) z := by
    intro Z hZ k
    have hhol := ((VField.contDiffOn_iff_coeff Z.hol U).mp hZ.1 k).contDiffAt (hU.mem_nhds hz)
    have hbar := ((VField.contDiffOn_iff_coeff Z.bar U).mp hZ.2 k).contDiffAt (hU.mem_nhds hz)
    refine ⟨hhol.differentiableAt (by simp), ?_⟩
    exact (Complex.conjCLE.contDiff.contDiffAt.comp z hbar).differentiableAt (by simp)
  exact CVField.bracket_apply (diff_field hX) (diff_field hY)
    ((hf.contDiffAt (hU.mem_nhds hz)).of_le (by simp))

end VectorFieldCalculus

end Catlin
