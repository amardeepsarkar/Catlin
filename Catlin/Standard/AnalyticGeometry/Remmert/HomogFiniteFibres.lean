import Mathlib
import Catlin.Standard.AnalyticGeometry.FiniteMapImage
import Catlin.Standard.AnalyticGeometry.Remmert.GradedFiniteMod

/-!
# Catlin.Standard.AnalyticGeometry.Remmert.HomogFiniteFibres

Finiteness of linear projection fibres for homogeneous algebraic cones `X ⊆ ℂⁿ` with
`X ∩ L_q ⊆ {0}`, discharging `Catlin.Cited.finiteMapImage_core_homogFiniteFibres`.

Supporting infrastructure for `pf-p10-remmert-homogFibres` and
`rm-finiteMapImage_core_homogFiniteFibres`.

## Main declarations

* `coord_integral_monic_relation`: monic polynomial relation for each coordinate `X_j` over
  `ℂ[X₀,…,X_{q-1}]` modulo `I(X)`.
* `finiteMapImage_core_homogFiniteFibres_std`: finiteness of `(X ∩ projFirst q ⁻¹' {w})`
  (target of `pf-p10-remmert-homogFibres`).
-/

set_option autoImplicit false

open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.FiniteMapImage
open Catlin.Standard.AnalyticGeometry.Remmert.GradedFiniteMod

namespace Catlin.Standard.AnalyticGeometry.Remmert.HomogFiniteFibres

/-- Each coordinate variable `X_j` satisfies a monic polynomial relation over `ℂ[X₀,…,X_{q-1}]`
modulo `homogVanishingIdeal X`. -/
theorem coord_integral_monic_relation {n q : ℕ} (hqn : q ≤ n)
    {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X)
    (hL : X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0}) (j : Fin n) :
    ∃ P : Polynomial (MvPolynomial (Fin q) ℂ),
      P.Monic ∧ P.eval₂ (projIncludeHom hqn) (MvPolynomial.X j) ∈ homogVanishingIdeal X := by
  have hint : (projQuotHom hqn X).IsIntegral :=
    (graded_finite_module_of_isolated_cone hqn hX hL).2
  obtain ⟨P, hP_mon, hP_eval⟩ :=
    hint (Ideal.Quotient.mk (homogVanishingIdeal X) (MvPolynomial.X j))
  refine ⟨P, hP_mon, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
  exact hP_eval

/-- For a homogeneous algebraic set `X ⊆ ℂⁿ` with `X ∩ L_q ⊆ {0}`, every fibre
`X ∩ projFirst q ⁻¹' {w}` is finite. -/
theorem finiteMapImage_core_homogFiniteFibres_std {n q : ℕ} (hqn : q ≤ n)
    {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X)
    (hL : X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0}) (w : Cn q) :
    (X ∩ projFirst q ⁻¹' {w}).Finite := by
  classical
  let evalW : MvPolynomial (Fin q) ℂ →+* ℂ :=
    (MvPolynomial.aeval (fun i : Fin q => w i)).toRingHom
  have hcoord : ∀ j : Fin n, ∃ Q : Polynomial ℂ,
      Q ≠ 0 ∧ ∀ z ∈ X ∩ projFirst q ⁻¹' {w}, Q.eval (z j) = 0 := by
    intro j
    obtain ⟨P, hP_mon, hP_mem⟩ := coord_integral_monic_relation hqn hX hL j
    refine ⟨P.map evalW, (hP_mon.map evalW).ne_zero, ?_⟩
    intro z hz
    have hzX : z ∈ X := hz.1
    have hzw : projFirst q z = w := hz.2
    let evalZ : MvPolynomial (Fin n) ℂ →+* ℂ :=
      (MvPolynomial.aeval (fun k : Fin n => z k)).toRingHom
    have hcomp : evalZ.comp (projIncludeHom hqn) = evalW := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [evalZ, evalW, projIncludeHom]
      · intro i
        have hi : i.val < n := Nat.lt_of_lt_of_le i.isLt hqn
        have hzi : z (Fin.castLE hqn i) = w i := by
          have h1 := congrArg (fun u : Cn q => u i) hzw
          change (if h : i.val < n then z ⟨i.val, h⟩ else 0) = w i at h1
          split_ifs at h1
          exact h1
        simp [evalZ, evalW, projIncludeHom, hzi]
    have hev : evalZ (P.eval₂ (projIncludeHom hqn) (MvPolynomial.X j)) = 0 := by
      have h0 := mem_homogVanishingIdeal_iff.mp hP_mem z hzX
      simpa [evalZ, MvPolynomial.aeval_eq_eval] using h0
    rw [Polynomial.hom_eval₂, hcomp] at hev
    have hXjz : evalZ (MvPolynomial.X j) = z j := by simp [evalZ]
    rw [hXjz] at hev
    rw [Polynomial.eval_map]
    exact hev
  choose Q hQ_ne hQ_ev using hcoord
  let R : Fin n → Finset ℂ := fun j => (Q j).roots.toFinset
  have hsub : X ∩ projFirst q ⁻¹' {w} ⊆ ((Fintype.piFinset R).image Cn.mk : Set (Cn n)) := by
    intro z hz
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
    refine ⟨fun j => z j, ?_, Cn.ext fun _ => rfl⟩
    refine Fintype.mem_piFinset.mpr fun j => ?_
    dsimp only [R]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hQ_ne j), Polynomial.IsRoot]
    exact hQ_ev j z hz
  exact ((Fintype.piFinset R).image Cn.mk).finite_toSet.subset hsub

end Catlin.Standard.AnalyticGeometry.Remmert.HomogFiniteFibres
