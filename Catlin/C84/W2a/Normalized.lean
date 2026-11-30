import Mathlib
import Catlin.C84.W2a.Conventions
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W1a.LeviForm

/-!
# Catlin.C84.W2a.Normalized

Normalized homogeneous boundary systems `(5.1)`–`(5.2)` (blueprint `c84:def:normalized`,
Catlin 1984, (5.1)–(5.2), p. 549).

* `Normalized p v D` (`c84:def:normalized`) expresses Catlin's normal-form equations `(5.1)` and
  `(5.2)` on `D : BoundaryData n` (`p + 1 ≤ v ≤ n`), with polynomials `f_1, …, f_v ∈ ℂ[z, z̄]`
  without pure terms (`W2.WithoutPureTerms`) depending on the indicated tail coordinates (`z''` for
  `f_1, …, f_{p+1}`, and `(z_{k+1}, …, z_n)` for `f_{p+2}, …, f_v`).
* Defining equations `(5.1)`–`(5.2)` are stated in `ℂ` (`cplx (D.r k) z = …`), forcing `f_1` and
  `f_{p+2}, …, f_v` to be real-valued on `ℂⁿ` while allowing `f_2, …, f_{p+1}` in
  `2 Re ∑_{j=2}^{p+1} z_j f_j(z'')` to be complex polynomials (`c84:aux:W2-structure` (b)).
* `IsStandardWeight p Λ` bundles the standing weight condition (`Λ ∈ Γ_n` finite, `λ_1 = 1`,
  `λ_2 = ⋯ = λ_{p+1} = 2`, `λ_j ≥ 3` for `j ≥ p + 2`), and `NormalizedSystem p v Λ` bundles a
  plurisubharmonic homogeneous boundary system `B ∈ HomogeneousSystem p v Λ` satisfying
  `Normalized p v B.toBoundaryData` (`c84:prop:5.3`, `c84:aux:W2-slice-normalized`). Keeping
  `Normalized` unbundled from `IsPshOn` simultaneously serves `c84:thm:6.1`, `c84:thm:6.2`,
  `c84:prop:6.7`, `c84:aux:W4-normalized-facts`, and `c84:aux:W4-canonical-fields`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- Standard finite Catlin weight condition of `c84:def:normalized`, `c84:prop:5.3`, `c84:thm:6.1`,
`c84:thm:6.2`, `c84:thm:6.3`, and `c84:thm:6.4`: `Λ ∈ Γ_n` is finite with `λ_1 = 1`,
`λ_2 = ⋯ = λ_{p+1} = 2`, and `λ_j ≥ 3` for `j ≥ p + 2` (`0`-based `p + 1 ≤ j.val`). -/
def IsStandardWeight (p : ℕ) (Λ : Weight n) : Prop :=
  Λ.IsFinite ∧
  HasBaseWeights p Λ ∧
  ∀ j : Fin n, p + 1 ≤ j.val → ((3 : ℝ) : WithTop ℝ) ≤ Λ j

/-- Explicit polynomial witness `f = (f_1, …, f_v)` for the normal-form equations `(5.1)`–`(5.2)`
of `c84:def:normalized` on `D : BoundaryData n`. -/
structure NormalFormWitness (p v : ℕ) (D : BoundaryData n) where
  /-- Index lower bound `p + 1 ≤ v` (hence `0 < n`). -/
  hpv : p + 1 ≤ v
  /-- Index upper bound `v ≤ n`. -/
  hvn : v ≤ n
  /-- Polynomials `f_1, …, f_v` (`0`-indexed `i.val < v`; values for `i.val ≥ v` are unread). -/
  f : Fin n → Poly (Fin n)
  /-- Each of `f_1, …, f_{p+1}, f_{p+2}, …, f_v` (`i.val < v`) has no pure terms. -/
  noPure : ∀ i : Fin n, i.val < v → W2.WithoutPureTerms (f i)
  /-- `f_1, …, f_{p+1}` (`i.val ≤ p`) depend only on `z'' = (z_{p+2}, …, z_n)` (`p + 1 ≤ m.val`). -/
  dep_base : ∀ i : Fin n, i.val ≤ p → W2.DependsOnZFrom (p + 1) (f i)
  /-- For `p + 2 ≤ k ≤ v` (`p + 1 ≤ k.val < v`), `f_k` depends only on `(z_{k+1}, …, z_n)`. -/
  dep_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → W2.DependsOnZFrom (k.val + 1) (f k)
  /-- Catlin `(5.1)`: `r_k(z) = 2 Re z_k + f_k(z_{k+1}, …, z_n)` for `p + 2 ≤ k ≤ v`. -/
  eq_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z : Cn n,
    cplx (D.r k) z = ((2 * (z k).re : ℝ) : ℂ) + Poly.toFn (f k) z
  /-- Catlin `(5.2)`:
  `r_1(z) = 2 Re z_1 + ∑_{j=2}^{p+1} |z_j|² + f_1(z'') + 2 Re ∑_{j=2}^{p+1} z_j f_j(z'')`. -/
  eq_r1 : ∀ z : Cn n,
    cplx (D.r ⟨0, by omega⟩) z =
      ((2 * (z ⟨0, by omega⟩).re +
        ∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩‖ ^ 2 : ℝ) : ℂ) +
      Poly.toFn (f ⟨0, by omega⟩) z +
      ∑ j : Fin p,
        ((2 * (z ⟨j.val + 1, by omega⟩ *
          Poly.toFn (f ⟨j.val + 1, by omega⟩) z).re : ℝ) : ℂ)

/-- [c84:def:normalized] A boundary-system data tuple `D` of rank `p` and codimension `n − v`
(`p + 1 ≤ v ≤ n`) is normalized if its defining functions satisfy Catlin's equations `(5.1)` and
`(5.2)` (Catlin 1984, p. 549) for polynomials `f_1, …, f_v` without pure terms in the stated tail
variables. -/
def Normalized (p v : ℕ) (D : BoundaryData n) : Prop :=
  Nonempty (NormalFormWitness p v D)

/-- Convenience projection of `Normalized` onto a `BoundarySystem`. -/
def BoundarySystem.IsNormalized {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) : Prop :=
  Normalized p v B.toBoundaryData

/-- Bundled set of normalized plurisubharmonic homogeneous boundary systems `ℬ_v ∈ ℋ_{p,n-v}(Λ)`
for a standard finite weight `Λ ∈ Γ_n` (`c84:def:normalized`, `c84:prop:5.3`,
`c84:aux:W2-slice-normalized`). -/
def NormalizedSystem (p v : ℕ) (Λ : Weight n) : Set (BoundarySystem n Set.univ 0 p v) :=
  {B | IsStandardWeight p Λ ∧
    B ∈ HomogeneousSystem p v Λ ∧
    IsPshOn Set.univ (B.r ⟨0, B.hn⟩) ∧
    Normalized p v B.toBoundaryData}

section API

theorem IsStandardWeight.isFinite {p : ℕ} {Λ : Weight n} (h : IsStandardWeight p Λ) :
    Λ.IsFinite := h.1

theorem IsStandardWeight.hasBaseWeights {p : ℕ} {Λ : Weight n} (h : IsStandardWeight p Λ) :
    HasBaseWeights p Λ := h.2.1

theorem IsStandardWeight.three_le {p : ℕ} {Λ : Weight n} (h : IsStandardWeight p Λ)
    {j : Fin n} (hj : p + 1 ≤ j.val) : ((3 : ℝ) : WithTop ℝ) ≤ Λ j :=
  h.2.2 j hj

theorem IsStandardWeight.recip_le_third {p : ℕ} {Λ : Weight n} (h : IsStandardWeight p Λ)
    {j : Fin n} (hj : p + 1 ≤ j.val) : Λ.recip j ≤ (3 : ℝ)⁻¹ := by
  have h13 : (1 : WithTop ℝ) ≤ ((3 : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr (by norm_num)
  have hr := (wtRecip_le_wtRecip_iff h13 (Λ.one_le j)).mpr (h.three_le hj)
  simpa [Weight.recip_apply, wtRecip] using hr

theorem NormalFormWitness.hn {p v : ℕ} {D : BoundaryData n} (W : NormalFormWitness p v D) :
    0 < n := by
  have := W.hpv; have := W.hvn; omega

/-- Real-valued form of `(5.1)` together with `(Poly.toFn (W.f k) z).im = 0`. -/
theorem NormalFormWitness.rk_eq_real {p v : ℕ} {D : BoundaryData n} (W : NormalFormWitness p v D)
    {k : Fin n} (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) (z : Cn n) :
    D.r k z = 2 * (z k).re + (Poly.toFn (W.f k) z).re ∧
      (Poly.toFn (W.f k) z).im = 0 := by
  have heq := W.eq_rk k hk1 hkv z
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [cplx, Complex.ofReal_re, Complex.add_re, Complex.ofReal_im, Complex.add_im,
    zero_add] at hre him
  exact ⟨hre, him.symm⟩

/-- Real-valued form of `(5.2)` together with `(Poly.toFn (W.f 0) z).im = 0`. -/
theorem NormalFormWitness.r1_eq_real {p v : ℕ} {D : BoundaryData n} (W : NormalFormWitness p v D)
    (z : Cn n) :
    D.r ⟨0, W.hn⟩ z =
        2 * (z ⟨0, W.hn⟩).re +
        (∑ j : Fin p, ‖z ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩‖ ^ 2) +
        (Poly.toFn (W.f ⟨0, W.hn⟩) z).re +
        ∑ j : Fin p, 2 * (z ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩ *
          Poly.toFn (W.f ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩) z).re ∧
      (Poly.toFn (W.f ⟨0, W.hn⟩) z).im = 0 := by
  have heq := W.eq_r1 z
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [cplx, Complex.ofReal_re, Complex.add_re, Complex.re_sum,
    Complex.ofReal_im, Complex.add_im, Complex.im_sum, Finset.sum_const_zero,
    zero_add, add_zero] at hre him
  exact ⟨hre, him.symm⟩

/-- Explicit existential characterization of `Normalized p v D`. -/
theorem normalized_iff (p v : ℕ) (D : BoundaryData n) :
    Normalized p v D ↔
      ∃ (hpv : p + 1 ≤ v) (hvn : v ≤ n) (f : Fin n → Poly (Fin n)),
        (∀ i : Fin n, i.val < v → W2.WithoutPureTerms (f i)) ∧
        (∀ i : Fin n, i.val ≤ p → W2.DependsOnZFrom (p + 1) (f i)) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → W2.DependsOnZFrom (k.val + 1) (f k)) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z : Cn n,
          cplx (D.r k) z = ((2 * (z k).re : ℝ) : ℂ) + Poly.toFn (f k) z) ∧
        (∀ z : Cn n,
          cplx (D.r ⟨0, by omega⟩) z =
            ((2 * (z ⟨0, by omega⟩).re +
              ∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩‖ ^ 2 : ℝ) : ℂ) +
            Poly.toFn (f ⟨0, by omega⟩) z +
            ∑ j : Fin p,
              ((2 * (z ⟨j.val + 1, by omega⟩ *
                Poly.toFn (f ⟨j.val + 1, by omega⟩) z).re : ℝ) : ℂ)) := by
  constructor
  · rintro ⟨⟨hpv, hvn, f, hnp, hdb, hdr, hrk, hr1⟩⟩
    exact ⟨hpv, hvn, f, hnp, hdb, hdr, hrk, hr1⟩
  · rintro ⟨hpv, hvn, f, hnp, hdb, hdr, hrk, hr1⟩
    exact ⟨⟨hpv, hvn, f, hnp, hdb, hdr, hrk, hr1⟩⟩

theorem Normalized.hpv {p v : ℕ} {D : BoundaryData n} (h : Normalized p v D) : p + 1 ≤ v := by
  rcases h with ⟨W⟩
  exact W.hpv

theorem Normalized.hvn {p v : ℕ} {D : BoundaryData n} (h : Normalized p v D) : v ≤ n := by
  rcases h with ⟨W⟩
  exact W.hvn

theorem Normalized.of_out_of_range {p v : ℕ} {D : BoundaryData n}
    (h : ¬ (p + 1 ≤ v ∧ v ≤ n)) : ¬ Normalized p v D := by
  intro hn
  exact h ⟨hn.hpv, hn.hvn⟩

end API

end Catlin.C84
