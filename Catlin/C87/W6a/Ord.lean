import Catlin.C87.W6a.Setting

/-!
# Catlin.C87.W6a.Ord

Order of vanishing `ord` at `0 ∈ ℂ` for scalar (`ℂ`- or `ℝ`-valued) and vector (`ℂᵐ`-valued)
functions (blueprint definition `c87:def:W6-order`; Catlin 1987, p. 132).

* `ordScalar f`: least `k ∈ ℕ` with `∂_t^u ∂_{t̄}^w f(0) ≠ 0` for some `u + w = k`, or `⊤` (`∞`)
  if all iterated Wirtinger derivatives at `0` vanish.
* `ordReal r := ordScalar (cplx r)` and `ordVec γ := ⨅ i : Fin m, ordScalar (fun t => γ t i)`.
* `Catlin.C87.W6.ord` unifies scalar (`ℂ`, `ℝ`) and vector (`Cn m`, `Fin m → ℂ`) targets via
  `OrdTarget`, reducing by `rfl` in each case.
* Junk values: `ord 0 = ⊤`; for `m = 0`, `ord (γ : ℂ → Cn 0) = ⊤`; where `f` is not differentiable
  at `0`, `fderiv ℝ f 0 = 0`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-- Scalar order of vanishing `v(f) ∈ ℕ∞` at `0 ∈ ℂ`: the infimum of `(u + w : ℕ∞)` over pairs
`(u, w) ∈ ℕ × ℕ` with `∂_t^u ∂_{t̄}^w f(0) ≠ 0` (`⊤` when no such pair exists). -/
noncomputable def ordScalar (f : ℂ → ℂ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ u w : ℕ,
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) (0 : ℂ) ≠ 0 ∧ k = ((u + w : ℕ) : ℕ∞)}

/-- Order of vanishing of a real-valued function `r : ℂ → ℝ` at `0 ∈ ℂ`. -/
noncomputable def ordReal (r : ℂ → ℝ) : ℕ∞ :=
  ordScalar (cplx r)

/-- Coordinatewise minimum order of vanishing `min_i v(f_i) ∈ ℕ∞` of `f : ℂ → ℂᵐ` (`⊤` if `m = 0`). -/
noncomputable def ordVec {m : ℕ} (f : ℂ → Cn m) : ℕ∞ :=
  ⨅ i : Fin m, ordScalar (fun t => f t i)

/-- Typeclass dispatching `Catlin.C87.W6.ord` across scalar (`ℂ`, `ℝ`) and vector (`Cn m`,
`Fin m → ℂ`) codomains, as written in blueprint definition `c87:def:W6-order`. -/
class OrdTarget (F : Type*) where
  /-- Order of vanishing at `0 ∈ ℂ` of a map `ℂ → F`. -/
  ordOf : (ℂ → F) → ℕ∞

noncomputable instance : OrdTarget ℂ where
  ordOf := ordScalar

noncomputable instance : OrdTarget ℝ where
  ordOf := ordReal

noncomputable instance {m : ℕ} : OrdTarget (Cn m) where
  ordOf := ordVec

noncomputable instance {m : ℕ} : OrdTarget (Fin m → ℂ) where
  ordOf f := ⨅ i : Fin m, ordScalar (fun t => f t i)

/-- [c87:def:W6-order] Order of vanishing `v(f) ∈ ℕ∞` at `0 ∈ ℂ`: for `f : ℂ → ℂ` (or `ℂ → ℝ`),
the least `k ∈ ℕ` with `∂_t^u ∂_{t̄}^w f(0) ≠ 0` for some `u + w = k` (`⊤` if none exists);
for `f = (f_1, …, f_m) : ℂ → ℂᵐ`, `min_i v(f_i)`. -/
noncomputable def ord {F : Type*} [OrdTarget F] (f : ℂ → F) : ℕ∞ :=
  OrdTarget.ordOf f

section API

@[simp] theorem ord_complex_eq (f : ℂ → ℂ) : ord f = ordScalar f := rfl

@[simp] theorem ord_real_eq (r : ℂ → ℝ) : ord r = ordScalar (cplx r) := rfl

@[simp] theorem ord_cplx (r : ℂ → ℝ) : ord (cplx r) = ord r := rfl

@[simp] theorem ord_cn_eq {m : ℕ} (f : ℂ → Cn m) :
    ord f = ⨅ i : Fin m, ordScalar (fun t => f t i) := rfl

@[simp] theorem ord_pi_eq {m : ℕ} (f : ℂ → Fin m → ℂ) :
    ord f = ⨅ i : Fin m, ordScalar (fun t => f t i) := rfl

private theorem dzDir_one_zero_fn : dzDir (1 : ℂ) (0 : ℂ → ℂ) = 0 := by
  funext x; simp [dzDir]

private theorem dzbarDir_one_zero_fn : dzbarDir (1 : ℂ) (0 : ℂ → ℂ) = 0 := by
  funext x; simp [dzbarDir]

private theorem iterate_dzDir_zero (u : ℕ) : (dzDir (1 : ℂ))^[u] (0 : ℂ → ℂ) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [Function.iterate_succ_apply', ih, dzDir_one_zero_fn]

private theorem iterate_dzbarDir_zero (w : ℕ) : (dzbarDir (1 : ℂ))^[w] (0 : ℂ → ℂ) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => rw [Function.iterate_succ_apply', ih, dzbarDir_one_zero_fn]

@[simp] theorem ordScalar_zero : ordScalar (0 : ℂ → ℂ) = ⊤ := by
  have hemp : {k : ℕ∞ | ∃ u w : ℕ,
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (0 : ℂ → ℂ)) (0 : ℂ) ≠ 0 ∧
      k = ((u + w : ℕ) : ℕ∞)} = ∅ := by
    ext k
    simp [iterate_dzbarDir_zero, iterate_dzDir_zero]
  rw [ordScalar, hemp, sInf_empty]

@[simp] theorem ord_zero_complex : ord (0 : ℂ → ℂ) = ⊤ := ordScalar_zero

@[simp] theorem ord_zero_real : ord (0 : ℂ → ℝ) = ⊤ := ordScalar_zero

@[simp] theorem ord_zero_cn {m : ℕ} : ord (0 : ℂ → Cn m) = ⊤ := by
  rw [ord_cn_eq]
  exact iInf_eq_top.mpr fun _ => ordScalar_zero

@[simp] theorem ord_cn_dim_zero (f : ℂ → Cn 0) : ord f = ⊤ := by
  simp [ord_cn_eq]

theorem ordScalar_le_of_ne_zero {f : ℂ → ℂ} {u w : ℕ}
    (h : (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) (0 : ℂ) ≠ 0) :
    ordScalar f ≤ ((u + w : ℕ) : ℕ∞) :=
  sInf_le ⟨u, w, h, rfl⟩

theorem le_ordScalar_iff {f : ℂ → ℂ} {k : ℕ} :
    (k : ℕ∞) ≤ ordScalar f ↔
      ∀ u w : ℕ, u + w < k →
        (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) (0 : ℂ) = 0 := by
  rw [ordScalar, le_sInf_iff]
  constructor
  · intro h u w hlt
    by_contra hne
    have hle := h ((u + w : ℕ) : ℕ∞) ⟨u, w, hne, rfl⟩
    exact not_lt_of_ge hle (by exact_mod_cast hlt)
  · rintro h _ ⟨u, w, hne, rfl⟩
    by_contra hnotle
    have hlt : u + w < k := by
      have : ((u + w : ℕ) : ℕ∞) < (k : ℕ∞) := lt_of_not_ge hnotle
      exact_mod_cast this
    exact hne (h u w hlt)

theorem ordScalar_eq_top_iff {f : ℂ → ℂ} :
    ordScalar f = ⊤ ↔
      ∀ u w : ℕ, (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) (0 : ℂ) = 0 := by
  rw [ordScalar, sInf_eq_top]
  constructor
  · intro h u w
    by_contra hne
    have := h ((u + w : ℕ) : ℕ∞) ⟨u, w, hne, rfl⟩
    exact ENat.natCast_ne_top (u + w) this
  · rintro h _ ⟨u, w, hne, rfl⟩
    exact False.elim (hne (h u w))

theorem ordScalar_eq_zero_of_ne_zero {f : ℂ → ℂ} (hf : f 0 ≠ 0) :
    ordScalar f = 0 :=
  le_antisymm (ordScalar_le_of_ne_zero (u := 0) (w := 0) (by simpa using hf)) zero_le

theorem ordScalar_eq_zero_iff {f : ℂ → ℂ} :
    ordScalar f = 0 ↔ f 0 ≠ 0 := by
  constructor
  · intro h0 hf0
    have h1 : (1 : ℕ∞) ≤ ordScalar f := by
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, le_ordScalar_iff]
      intro u w hlt
      obtain ⟨rfl, rfl⟩ : u = 0 ∧ w = 0 := by omega
      simpa using hf0
    rw [h0] at h1
    exact absurd h1 (by decide)
  · exact ordScalar_eq_zero_of_ne_zero

theorem one_le_ordScalar_of_eq_zero {f : ℂ → ℂ} (hf : f 0 = 0) :
    (1 : ℕ∞) ≤ ordScalar f := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, le_ordScalar_iff]
  intro u w hlt
  obtain ⟨rfl, rfl⟩ : u = 0 ∧ w = 0 := by omega
  simpa using hf

theorem one_le_ordVec_of_eq_zero {m : ℕ} {γ : ℂ → Cn m} (hγ0 : γ 0 = 0) :
    (1 : ℕ∞) ≤ ord γ :=
  le_iInf fun i => one_le_ordScalar_of_eq_zero (by simp [hγ0])

/-! ### Germ congruence of `ord` -/

private theorem dzDir_eventuallyEq {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) (v : ℂ) :
    dzDir v f =ᶠ[𝓝 x₀] dzDir v g := by
  obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨V, hVU, hVo, hx₀V⟩ := mem_nhds_iff.mp hU_nhds
  refine Filter.eventually_of_mem (hVo.mem_nhds hx₀V) fun x hx => ?_
  have hx_eq : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (hVo.mem_nhds hx) fun y hy => hU_eq y (hVU hy)
  simp only [dzDir, hx_eq.fderiv_eq]

private theorem dzbarDir_eventuallyEq {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) (v : ℂ) :
    dzbarDir v f =ᶠ[𝓝 x₀] dzbarDir v g := by
  obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨V, hVU, hVo, hx₀V⟩ := mem_nhds_iff.mp hU_nhds
  refine Filter.eventually_of_mem (hVo.mem_nhds hx₀V) fun x hx => ?_
  have hx_eq : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (hVo.mem_nhds hx) fun y hy => hU_eq y (hVU hy)
  simp only [dzbarDir, hx_eq.fderiv_eq]

private theorem iterate_dzbarDir_eventuallyEq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    ∀ w : ℕ, (dzbarDir (1 : ℂ))^[w] f =ᶠ[𝓝 (0 : ℂ)] (dzbarDir (1 : ℂ))^[w] g
  | 0 => h
  | w + 1 => by
    simp only [Function.iterate_succ_apply']
    exact dzbarDir_eventuallyEq (iterate_dzbarDir_eventuallyEq h w) 1

private theorem iterate_dzDir_eventuallyEq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    ∀ u : ℕ, (dzDir (1 : ℂ))^[u] f =ᶠ[𝓝 (0 : ℂ)] (dzDir (1 : ℂ))^[u] g
  | 0 => h
  | u + 1 => by
    simp only [Function.iterate_succ_apply']
    exact dzDir_eventuallyEq (iterate_dzDir_eventuallyEq h u) 1

theorem ordScalar_congr_of_eventuallyEq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    ordScalar f = ordScalar g := by
  have heq : ∀ u w : ℕ,
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) (0 : ℂ) =
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] g) (0 : ℂ) := fun u w =>
    (iterate_dzDir_eventuallyEq (iterate_dzbarDir_eventuallyEq h w) u).self_of_nhds
  simp only [ordScalar, heq]

theorem ord_congr_complex {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    ord f = ord g := ordScalar_congr_of_eventuallyEq h

theorem ord_congr_real {r₁ r₂ : ℂ → ℝ} (h : r₁ =ᶠ[𝓝 (0 : ℂ)] r₂) :
    ord r₁ = ord r₂ :=
  ordScalar_congr_of_eventuallyEq (h.mono fun _ hx => by simp [cplx, hx])

theorem ord_congr_cn {m : ℕ} {γ₁ γ₂ : ℂ → Cn m} (h : γ₁ =ᶠ[𝓝 (0 : ℂ)] γ₂) :
    ord γ₁ = ord γ₂ := by
  simp only [ord_cn_eq]
  refine iInf_congr fun i => ordScalar_congr_of_eventuallyEq ?_
  exact h.mono fun t ht => congrArg (fun v : Cn m => v i) ht

/-! ### Holomorphic power-series characterization of `ord` -/

private theorem dzDir_one_eq_deriv_on {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : Set.EqOn (dzDir (1 : ℂ) f) (deriv f) U := by
  intro z hz
  have hdiff : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz)
  rw [dzDir_of_differentiableAt_complex hdiff, hdiff.hasDerivAt.hasFDerivAt.fderiv]
  simp

private theorem iterate_dzDir_eq_iterate_deriv_on {U : Set ℂ} (hU : IsOpen U) :
    ∀ (u : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f U →
      Set.EqOn ((dzDir (1 : ℂ))^[u] f) (deriv^[u] f) U ∧
      DifferentiableOn ℂ (deriv^[u] f) U
  | 0, f, hf => ⟨fun _ _ => rfl, hf⟩
  | u + 1, f, hf => by
    obtain ⟨heq, hdu⟩ := iterate_dzDir_eq_iterate_deriv_on hU u hf
    have hdu' : DifferentiableOn ℂ (deriv (deriv^[u] f)) U :=
      (hdu.analyticOnNhd hU).deriv.differentiableOn
    refine ⟨fun z hz => ?_, by simpa [Function.iterate_succ_apply'] using hdu'⟩
    simp only [Function.iterate_succ_apply']
    have hnhd : (dzDir (1 : ℂ))^[u] f =ᶠ[𝓝 z] deriv^[u] f :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => heq hw
    rw [(dzDir_eventuallyEq hnhd 1).self_of_nhds]
    exact dzDir_one_eq_deriv_on hU hdu hz

/-- For `f` holomorphic on an open neighbourhood `U` of `0 ∈ ℂ`, `ord f` equals the complex
derivative vanishing order `sInf {u : ℕ∞ | deriv^[u] f 0 ≠ 0}`. -/
theorem ord_of_differentiableOn_complex {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) :
    ord f = sInf {k : ℕ∞ | ∃ u : ℕ, deriv^[u] f 0 ≠ 0 ∧ k = (u : ℕ∞)} := by
  rw [ord_complex_eq, ordScalar]
  congr 1
  ext k
  constructor
  · rintro ⟨u, w, hne, rfl⟩
    cases w with
    | zero =>
      have heq := (iterate_dzDir_eq_iterate_deriv_on hU u hf).1 h0
      exact ⟨u, by simpa [heq] using hne, by simp⟩
    | succ w =>
      exfalso
      apply hne
      have hbar0 : dzbarDir (1 : ℂ) f =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) := by
        refine Filter.eventually_of_mem (hU.mem_nhds h0) fun z hz => ?_
        exact dzbarDir_of_differentiableAt_complex (hf.differentiableAt (hU.mem_nhds hz)) 1
      have hw0 : (dzbarDir (1 : ℂ))^[w + 1] f =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) := by
        rw [Function.iterate_succ_apply]
        exact (iterate_dzbarDir_eventuallyEq hbar0 w).trans
          (Filter.EventuallyEq.of_eq (iterate_dzbarDir_zero w))
      have hu0 := (iterate_dzDir_eventuallyEq hw0 u).self_of_nhds
      rw [hu0, iterate_dzDir_zero]
      rfl
  · rintro ⟨u, hne, rfl⟩
    have heq := (iterate_dzDir_eq_iterate_deriv_on hU u hf).1 h0
    exact ⟨u, 0, by simpa [heq] using hne, by simp⟩

private theorem iterate_deriv_id_mul_on {U : Set ℂ} (hU : IsOpen U) :
    ∀ (k : ℕ) {F : ℂ → ℂ}, DifferentiableOn ℂ F U →
      Set.EqOn (deriv^[k + 1] (fun z => z * F z))
        (fun z => ((k + 1 : ℕ) : ℂ) * deriv^[k] F z + z * deriv^[k + 1] F z) U
  | 0, F, hF => by
    intro z hz
    simp only [Function.iterate_one, Function.iterate_zero, id, Nat.zero_add, Nat.cast_one]
    have hdF : HasDerivAt F (deriv F z) z := (hF.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hd : HasDerivAt (fun x => x * F x) (1 * F z + z * deriv F z) z :=
      (hasDerivAt_id' z).mul hdF
    exact hd.deriv
  | k + 1, F, hF => by
    intro z hz
    have ih := iterate_deriv_id_mul_on hU k hF
    have hnhd : deriv^[k + 1] (fun w => w * F w) =ᶠ[𝓝 z]
        fun w => ((k + 1 : ℕ) : ℂ) * deriv^[k] F w + w * deriv^[k + 1] F w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => ih hw
    rw [Function.iterate_succ_apply']
    rw [hnhd.deriv_eq]
    have hdk : DifferentiableOn ℂ (deriv^[k] F) U :=
      (iterate_dzDir_eq_iterate_deriv_on hU k hF).2
    have hdk1 : DifferentiableOn ℂ (deriv^[k + 1] F) U :=
      (iterate_dzDir_eq_iterate_deriv_on hU (k + 1) hF).2
    have hd1 : HasDerivAt (fun w => ((k + 1 : ℕ) : ℂ) * deriv^[k] F w)
        (((k + 1 : ℕ) : ℂ) * deriv (deriv^[k] F) z) z :=
      ((hdk.differentiableAt (hU.mem_nhds hz)).hasDerivAt).const_mul ((k + 1 : ℕ) : ℂ)
    have hd2 : HasDerivAt (fun w => w * deriv^[k + 1] F w)
        (1 * deriv^[k + 1] F z + z * deriv (deriv^[k + 1] F) z) z :=
      (hasDerivAt_id' z).mul ((hdk1.differentiableAt (hU.mem_nhds hz)).hasDerivAt)
    have hd : HasDerivAt
        (fun w => ((k + 1 : ℕ) : ℂ) * deriv^[k] F w + w * deriv^[k + 1] F w)
        (((k + 1 : ℕ) : ℂ) * deriv (deriv^[k] F) z +
          (1 * deriv^[k + 1] F z + z * deriv (deriv^[k + 1] F) z)) z :=
      hd1.add hd2
    rw [hd.deriv, ← congrFun (Function.iterate_succ_apply' deriv k F) z,
      ← congrFun (Function.iterate_succ_apply' deriv (k + 1) F) z]
    dsimp only
    push_cast
    ring

private theorem iterate_deriv_pow_mul_zero {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) :
    ∀ m : ℕ, (∀ u < m, deriv^[u] (fun z => z ^ m * g z) 0 = 0) ∧
      deriv^[m] (fun z => z ^ m * g z) 0 = (m.factorial : ℂ) * g 0
  | 0 => by
    refine ⟨fun _ hu => absurd hu (Nat.not_lt_zero _), ?_⟩
    simp
  | m + 1 => by
    obtain ⟨ih_lt, ih_eq⟩ := iterate_deriv_pow_mul_zero hU h0 hg m
    let F : ℂ → ℂ := fun z => z ^ m * g z
    have hF : DifferentiableOn ℂ F U :=
      ((differentiable_id.pow m).differentiableOn).mul hg
    have h_step : (fun z => z ^ (m + 1) * g z) = fun z => z * F z := by
      funext z; dsimp [F]; ring
    rw [h_step]
    refine ⟨fun u hu => ?_, ?_⟩
    · cases u with
      | zero => simp
      | succ k =>
        have hk : k < m := Nat.lt_of_succ_lt_succ hu
        have heq := iterate_deriv_id_mul_on hU k hF h0
        rw [heq]
        dsimp only [F]
        rw [ih_lt k hk]
        simp
    · have heq := iterate_deriv_id_mul_on hU m hF h0
      rw [heq]
      dsimp only [F]
      rw [ih_eq]
      simp only [zero_mul, add_zero, Nat.factorial_succ]
      push_cast
      ring

/-- For `g` holomorphic near `0` with `g 0 ≠ 0`, `ord (fun z => z ^ m * g z) = m`. -/
theorem ord_pow_mul_of_ne_zero {U : Set ℂ} {g : ℂ → ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hg : DifferentiableOn ℂ g U) (hg0 : g 0 ≠ 0) (m : ℕ) :
    ord (fun z => z ^ m * g z) = (m : ℕ∞) := by
  have hdiff : DifferentiableOn ℂ (fun z => z ^ m * g z) U :=
    ((differentiable_id.pow m).differentiableOn).mul hg
  rw [ord_of_differentiableOn_complex hU h0 hdiff]
  obtain ⟨hlt, heq⟩ := iterate_deriv_pow_mul_zero hU h0 hg m
  have hne : deriv^[m] (fun z => z ^ m * g z) 0 ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) hg0
  apply le_antisymm
  · exact sInf_le ⟨m, hne, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨u, hu_ne, rfl⟩
    by_contra hnotle
    have hu_lt : u < m := by
      have : (u : ℕ∞) < (m : ℕ∞) := lt_of_not_ge hnotle
      exact_mod_cast this
    exact hu_ne (hlt u hu_lt)

@[simp] theorem ord_pow (m : ℕ) : ord (fun z : ℂ => z ^ m) = (m : ℕ∞) := by
  have := ord_pow_mul_of_ne_zero isOpen_univ (Set.mem_univ 0)
    (differentiableOn_const (1 : ℂ)) one_ne_zero m
  simpa using this

/-- If `f` is holomorphic on `Δ_δ` (`δ > 0`) and not eventually constant near `0`, then
`ord (fun z => f z - f 0) < ⊤` and `ord f < ⊤`. -/
theorem ord_lt_top_of_holomorphic_nonconst {δ : ℝ} {f : ℂ → ℂ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (disc δ)) (hnc : ¬ (f =ᶠ[𝓝 (0 : ℂ)] fun _ => f 0)) :
    ord f < ⊤ := by
  by_cases hf0 : f 0 ≠ 0
  · rw [ord_complex_eq, ordScalar_eq_zero_of_ne_zero hf0]
    exact ENat.natCast_lt_top 0
  · have hf0_eq : f 0 = 0 := Classical.not_not.mp hf0
    have hana : AnalyticAt ℂ f 0 :=
      (hf.analyticOnNhd (isOpen_disc δ)) 0 (zero_mem_disc.mpr hδ)
    have hnot0 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
      intro h0
      apply hnc
      exact h0.mono fun z hz => by simp [hz, hf0_eq]
    obtain ⟨m, g, hg_an, hg_ne, hfg⟩ :=
      (hana.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot0
    obtain ⟨V, hV_nhds, hg_an_V⟩ := Filter.eventually_iff_exists_mem.mp hg_an.eventually_analyticAt
    obtain ⟨U, hUV, hUo, h0U⟩ := mem_nhds_iff.mp hV_nhds
    have hg_diff : DifferentiableOn ℂ g U := fun z hz =>
      (hg_an_V z (hUV hz)).differentiableAt.differentiableWithinAt
    have hcongr : f =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ m * g z :=
      hfg.mono fun z hz => by simpa [sub_zero, smul_eq_mul] using hz
    rw [ord_congr_complex hcongr, ord_pow_mul_of_ne_zero hUo h0U hg_diff hg_ne m]
    exact ENat.natCast_lt_top m

end API

end Catlin.C87.W6
