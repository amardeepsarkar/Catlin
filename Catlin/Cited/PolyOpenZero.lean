import Catlin.Standard.Polynomials.PolyIdentity

/-!
# Catlin.Cited.PolyOpenZero

Foundational result `found:poly-open-zero` (Chapter W3 Foundations): a real multivariate polynomial
on `ℝᵏ` vanishing on a nonempty open set is the zero polynomial.

Proved from Mathlib (`MvPolynomial.funext_set` and product intervals inside an open ball) via
`Catlin.Standard.Polynomials.PolyIdentity`, together with equality, global-vanishing,
`EuclideanSpace ℝ (Fin k)`, general finite-index (`Finite σ`), coordinate-section (`Cn N`), and
parametric-coefficient corollaries for downstream use in `df78:prop:4` (`Catlin.DF78.prop4`).
-/

set_option autoImplicit false

namespace Catlin.Cited

/-- [found:poly-open-zero] Identity principle for real multivariate polynomials on `ℝᵏ`: a real
polynomial `p : MvPolynomial (Fin k) ℝ` vanishing on a nonempty open subset `U ⊆ (Fin k → ℝ)` is
the zero polynomial `p = 0`.
Reference: S. Lang, *Algebra* (rev. 3rd ed., Springer, 2002), Ch. IV, §1, Cor. 1.6. -/
theorem polyOpenZero {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U, MvPolynomial.eval x p = 0) : p = 0 :=
  mvPoly_real_eq_zero_of_eval_eqOn_zero hU hne hzero

/-- Two real polynomials in `k` variables that agree on a nonempty open subset `U ⊆ (Fin k → ℝ)`
are equal (corollary of `Catlin.Cited.polyOpenZero`). -/
theorem polyOpenZero_eq {k : ℕ} {p q : MvPolynomial (Fin k) ℝ}
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (heq : ∀ x ∈ U, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  rw [← sub_eq_zero]
  refine polyOpenZero hU hne fun x hx => ?_
  simp [heq x hx]

/-- If a real polynomial `p : MvPolynomial (Fin k) ℝ` vanishes on a nonempty open subset
`U ⊆ (Fin k → ℝ)`, then its evaluation vanishes identically on `Fin k → ℝ`. -/
theorem polyOpenZero_eval_eq_zero {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U, MvPolynomial.eval x p = 0) (x : Fin k → ℝ) :
    MvPolynomial.eval x p = 0 := by
  rw [polyOpenZero hU hne hzero, map_zero]

/-- A real polynomial `p : MvPolynomial (Fin k) ℝ` whose evaluation vanishes at every point of
`Fin k → ℝ` is the zero polynomial. -/
theorem polyOpenZero_of_eval_zero {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (hzero : ∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) : p = 0 :=
  polyOpenZero isOpen_univ ⟨0, Set.mem_univ 0⟩ fun x _ => hzero x

/-- Evaluation of real multivariate polynomials `MvPolynomial (Fin k) ℝ` on `Fin k → ℝ` is
injective. -/
theorem polyOpenZero_eval_injective (k : ℕ) :
    Function.Injective (fun (p : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) => MvPolynomial.eval x p) :=
  fun _ _ h => polyOpenZero_eq isOpen_univ ⟨0, Set.mem_univ 0⟩ fun x _ => congrFun h x

/-- `EuclideanSpace ℝ (Fin k)` version of `Catlin.Cited.polyOpenZero`: a real polynomial
`p : MvPolynomial (Fin k) ℝ` vanishing on a nonempty open subset `V ⊆ EuclideanSpace ℝ (Fin k)` is
`0`. -/
theorem polyOpenZero_euclidean {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV : IsOpen V) (hne : V.Nonempty)
    (hzero : ∀ x ∈ V, MvPolynomial.eval (fun i => x i) p = 0) : p = 0 :=
  mvPoly_real_eq_zero_of_euclidean_open hV hne hzero

/-- `EuclideanSpace ℝ (Fin k)` equality version of `Catlin.Cited.polyOpenZero`. -/
theorem polyOpenZero_euclidean_eq {k : ℕ} {p q : MvPolynomial (Fin k) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV : IsOpen V) (hne : V.Nonempty)
    (heq : ∀ x ∈ V, MvPolynomial.eval (fun i => x i) p = MvPolynomial.eval (fun i => x i) q) :
    p = q := by
  rw [← sub_eq_zero]
  refine polyOpenZero_euclidean hV hne fun x hx => ?_
  simp [heq x hx]

/-- If `p : MvPolynomial (Fin k) ℝ` vanishes on a nonempty open subset
`V ⊆ EuclideanSpace ℝ (Fin k)`, then it vanishes at every point of `EuclideanSpace ℝ (Fin k)`. -/
theorem polyOpenZero_euclidean_eval_eq_zero {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV : IsOpen V) (hne : V.Nonempty)
    (hzero : ∀ x ∈ V, MvPolynomial.eval (fun i => x i) p = 0) (x : EuclideanSpace ℝ (Fin k)) :
    MvPolynomial.eval (fun i => x i) p = 0 := by
  rw [polyOpenZero_euclidean hV hne hzero, map_zero]

/-- General finite-index equality principle: two real polynomials `p, q : MvPolynomial σ ℝ` on any
finite variable set `σ` agreeing on a nonempty open subset `U ⊆ (σ → ℝ)` are equal. -/
theorem polyOpenZero_finite_eq {σ : Type*} [Finite σ] {p q : MvPolynomial σ ℝ}
    {U : Set (σ → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (heq : ∀ x ∈ U, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  cases nonempty_fintype σ
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let s : σ → Set ℝ := fun i => Set.Ioo (x₀ i - r) (x₀ i + r)
  have hs : ∀ i : σ, (s i).Infinite := fun i => Set.Ioo_infinite (by linarith)
  refine MvPolynomial.funext_set s hs fun x hx => heq x (hball ?_)
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  have hxi : x i ∈ Set.Ioo (x₀ i - r) (x₀ i + r) := hx i (Set.mem_univ i)
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩

/-- General finite-index version of `Catlin.Cited.polyOpenZero`: a real polynomial
`p : MvPolynomial σ ℝ` (`Finite σ`) vanishing on a nonempty open subset `U ⊆ (σ → ℝ)` is `0`. -/
theorem polyOpenZero_finite {σ : Type*} [Finite σ] {p : MvPolynomial σ ℝ}
    {U : Set (σ → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U, MvPolynomial.eval x p = 0) : p = 0 :=
  polyOpenZero_finite_eq hU hne fun x hx => by simp [hzero x hx]

/-- Coordinate-bijection transport of `Catlin.Cited.polyOpenZero`: if `coords : E → (σ → ℝ)` admits
a continuous inverse `sec : (σ → ℝ) → E` (`sec ∘ coords = id` and `coords ∘ sec = id`), then any
`p : MvPolynomial σ ℝ` vanishing via `coords` on a nonempty open `U ⊆ E` is `0`. -/
theorem polyOpenZero_of_coords {E σ : Type*} [TopologicalSpace E] [Finite σ]
    {coords : E → (σ → ℝ)} {sec : (σ → ℝ) → E}
    (hsec : Continuous sec)
    (hleft : ∀ x : E, sec (coords x) = x)
    (hright : ∀ y : σ → ℝ, coords (sec y) = y)
    {p : MvPolynomial σ ℝ} {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U, MvPolynomial.eval (coords x) p = 0) : p = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine polyOpenZero_finite (hU.preimage hsec) ⟨coords x₀, ?_⟩ fun y hy => ?_
  · change sec (coords x₀) ∈ U
    rwa [hleft x₀]
  · have hyU : sec y ∈ U := hy
    simpa [hright y] using hzero (sec y) hyU

/-- `EuclideanSpace ℝ σ` (`Fintype σ`) version of `Catlin.Cited.polyOpenZero`. -/
theorem polyOpenZero_euclidean_fintype {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    {V : Set (EuclideanSpace ℝ σ)} (hV : IsOpen V) (hne : V.Nonempty)
    (hzero : ∀ x ∈ V, MvPolynomial.eval (fun i => x i) p = 0) : p = 0 :=
  polyOpenZero_of_coords (coords := fun x : EuclideanSpace ℝ σ => fun i => x i)
    (sec := fun y : σ → ℝ => WithLp.toLp 2 y)
    (PiLp.continuous_toLp 2 _) (fun _ => rfl) (fun _ => rfl) hV hne hzero

/-- Real-coordinate polynomial identity principle on `Cn N`: a real polynomial
`p : MvPolynomial (Fin N ⊕ Fin N) ℝ` in `(Re w_a, Im w_a)_{a : Fin N}` vanishing on a nonempty open
subset `U ⊆ Cn N` is `0`. -/
theorem polyOpenZero_cn_real {N : ℕ} {p : MvPolynomial (Fin N ⊕ Fin N) ℝ}
    {U : Set (Cn N)} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ w ∈ U,
      MvPolynomial.eval (Sum.elim (fun a : Fin N => (w a).re) (fun a : Fin N => (w a).im)) p = 0) :
    p = 0 := by
  have hsec : Continuous (fun y : Fin N ⊕ Fin N → ℝ =>
      Cn.mk (fun a : Fin N => (⟨y (Sum.inl a), y (Sum.inr a)⟩ : ℂ))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin N => ℂ)).comp (continuous_pi fun a => ?_)
    have hre : Continuous (fun y : Fin N ⊕ Fin N → ℝ => y (Sum.inl a)) := continuous_apply _
    have him : Continuous (fun y : Fin N ⊕ Fin N → ℝ => y (Sum.inr a)) := continuous_apply _
    have heq : (fun y : Fin N ⊕ Fin N → ℝ => (⟨y (Sum.inl a), y (Sum.inr a)⟩ : ℂ)) =
        fun y => (y (Sum.inl a) : ℂ) + (y (Sum.inr a) : ℂ) * Complex.I := by
      funext y
      apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul continuous_const)
  refine polyOpenZero_of_coords
    (coords := fun w : Cn N => Sum.elim (fun a : Fin N => (w a).re) (fun a : Fin N => (w a).im))
    (sec := fun y : Fin N ⊕ Fin N → ℝ =>
      Cn.mk (fun a : Fin N => (⟨y (Sum.inl a), y (Sum.inr a)⟩ : ℂ)))
    hsec
    (fun w => by
      apply Cn.ext
      intro a
      exact Complex.eta (w a))
    (fun y => by
      funext s
      cases s <;> rfl)
    hU hne hzero

/-- Parametric two-group real polynomial identity principle (for `df78:prop:4` Step 13): if
`P : MvPolynomial (Fin d) (MvPolynomial (Fin m) ℝ)` has the property that for every `t` in a
nonempty open `W ⊆ (Fin m → ℝ)` and every `v` in a nonempty open `V ⊆ (Fin d → ℝ)`,
`MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval t) P) = 0`, then `P = 0` (so every
coefficient polynomial `P.coeff α : MvPolynomial (Fin m) ℝ` is `0`). -/
theorem polyOpenZero_param_coeff {d m : ℕ}
    {P : MvPolynomial (Fin d) (MvPolynomial (Fin m) ℝ)}
    {W : Set (Fin m → ℝ)} (hW : IsOpen W) (hWne : W.Nonempty)
    {V : Set (Fin d → ℝ)} (hV : IsOpen V) (hVne : V.Nonempty)
    (hzero : ∀ t ∈ W, ∀ v ∈ V,
      MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval t) P) = 0) :
    P = 0 := by
  apply MvPolynomial.ext
  intro α
  simp only [AddMonoidAlgebra.coeff_zero]
  refine polyOpenZero hW hWne fun t ht => ?_
  have hPt : MvPolynomial.map (MvPolynomial.eval t) P = 0 :=
    polyOpenZero hV hVne (hzero t ht)
  have hc := congrArg (fun Q : MvPolynomial (Fin d) ℝ => Q.coeff α) hPt
  simpa [MvPolynomial.coeff_map] using hc

end Catlin.Cited
