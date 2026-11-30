import Mathlib
import Catlin.Standard.AnalyticGeometry.FiniteMapImage
import Catlin.Standard.AnalyticGeometry.Remmert.GradedFiniteMod

/-!
# Catlin.Standard.AnalyticGeometry.Remmert.HomogEliminationImage

Homogeneous elimination ideal and algebraic image theorem for finite linear projections of
homogeneous algebraic cones `X ⊆ ℂⁿ` with `X ∩ L_q ⊆ {0}`, discharging
`Catlin.Cited.finiteMapImage_core_homogImage`.

Supporting infrastructure for `pf-p10-remmert-homogImage` and
`rm-finiteMapImage_core_homogImage`.

## Main declarations

* `homogElimIdeal`: elimination ideal `I(X) ∩ ℂ[X₀,…,X_{q-1}]`.
* `homogElimIdeal_isHomogeneous`: homogeneity of `homogElimIdeal`.
* `zeroLocus_isHomogAlgebraicSet_of_isHomogeneous`: Hilbert Basis Theorem realization of a
  homogeneous ideal's zero locus as `IsHomogAlgebraicSet`.
* `projFirst_image_eq_zeroLocus_homogElimIdeal`: identification of `projFirst q '' X` with the
  zero locus of `homogElimIdeal`.
* `finiteMapImage_core_homogImage_std`: `IsHomogAlgebraicSet (projFirst q '' X)`
  (target of `pf-p10-remmert-homogImage`).
-/

set_option autoImplicit false

open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.FiniteMapImage
open Catlin.Standard.AnalyticGeometry.Remmert.GradedFiniteMod
open scoped BigOperators

namespace Catlin.Standard.AnalyticGeometry.Remmert.HomogEliminationImage

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Core definition -/

/-- Homogeneous elimination ideal `I(X) ∩ ℂ[X₀,…,X_{q-1}]` inside `MvPolynomial (Fin q) ℂ`. -/
noncomputable def homogElimIdeal {n q : ℕ} (hqn : q ≤ n) (X : Set (Cn n)) :
    Ideal (MvPolynomial (Fin q) ℂ) :=
  (homogVanishingIdeal X).comap (projIncludeHom hqn)

/-! ### Elimination theorems -/

/-- The elimination ideal `homogElimIdeal hqn X` of a homogeneous algebraic set `X` is
homogeneous. -/
theorem homogElimIdeal_isHomogeneous {n q : ℕ} (hqn : q ≤ n) {X : Set (Cn n)}
    (hX : IsHomogAlgebraicSet X) :
    (homogElimIdeal hqn X).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin q) ℂ) := by
  intro i p hp
  change (MvPolynomial.decomposition.decompose' p i : MvPolynomial (Fin q) ℂ) ∈
    homogElimIdeal hqn X
  rw [MvPolynomial.decomposition.decompose'_apply]
  change projIncludeHom hqn (MvPolynomial.homogeneousComponent i p) ∈ homogVanishingIdeal X
  rw [projIncludeHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.rename_homogeneousComponent]
  exact MvPolynomial.homogeneousComponent_mem_of_mem (homogVanishingIdeal_isHomogeneous hX) hp i

/-- The zero locus in `ℂ^q` of any homogeneous ideal in `ℂ[X₀,…,X_{q-1}]` is a homogeneous
algebraic set. -/
theorem zeroLocus_isHomogAlgebraicSet_of_isHomogeneous {q : ℕ}
    (J : Ideal (MvPolynomial (Fin q) ℂ))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin q) ℂ)) :
    IsHomogAlgebraicSet {w : Cn q | ∀ p ∈ J, MvPolynomial.eval (fun i => w i) p = 0} := by
  obtain ⟨S, hS⟩ := (inferInstance : IsNoetherianRing (MvPolynomial (Fin q) ℂ)).noetherian J
  let ι := Σ p : S, Fin (p.1.totalDegree + 1)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P : Fin (Fintype.card ι) → MvPolynomial (Fin q) ℂ :=
    fun k => MvPolynomial.homogeneousComponent (e.symm k).2.val (e.symm k).1.1
  let deg : Fin (Fintype.card ι) → ℕ := fun k => (e.symm k).2.val
  refine ⟨Fintype.card ι, P, deg, fun k => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hJspan : Ideal.span (S : Set (MvPolynomial (Fin q) ℂ)) = J := hS
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hw k
    have hpS : (e.symm k).1.1 ∈ J := hJspan ▸ Ideal.subset_span (e.symm k).1.2
    have hPkJ : P k ∈ J := MvPolynomial.homogeneousComponent_mem_of_mem hJ hpS _
    exact hw (P k) hPkJ
  · intro hw p hp
    rw [← hJspan] at hp
    refine Submodule.span_induction (p := fun p _ => MvPolynomial.eval (fun i => w i) p = 0)
      ?_ (map_zero _) (fun _ _ _ _ ha hb => by simp [ha, hb])
      (fun c _ _ ha => by simp [smul_eq_mul, ha]) hp
    intro s hs
    have hsum : s = ∑ d : Fin (s.totalDegree + 1), MvPolynomial.homogeneousComponent d.val s := by
      rw [Fin.sum_univ_eq_sum_range (fun d => MvPolynomial.homogeneousComponent d s)]
      exact (MvPolynomial.sum_homogeneousComponent s).symm
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hk := hw (e ⟨⟨s, hs⟩, d⟩)
    dsimp only [P] at hk
    rw [Equiv.symm_apply_apply] at hk
    exact hk

/-- Under `X ∩ L_q ⊆ {0}`, the projected image `projFirst q '' X` coincides with the zero
locus of the elimination ideal `homogElimIdeal hqn X`. -/
theorem projFirst_image_eq_zeroLocus_homogElimIdeal {n q : ℕ} (hqn : q ≤ n)
    {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X)
    (hL : X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0}) :
    projFirst q '' X =
      {w : Cn q | ∀ p ∈ homogElimIdeal hqn X, MvPolynomial.eval (fun i => w i) p = 0} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [Set.mem_ofPred_eq]
    intro p hp
    have hpI : projIncludeHom hqn p ∈ homogVanishingIdeal X := hp
    have hev : MvPolynomial.eval (fun j => z j) (projIncludeHom hqn p) = 0 :=
      mem_homogVanishingIdeal_iff.mp hpI z hz
    have hcoord : (fun i : Fin q => (projFirst q z) i) = fun i : Fin q => z (Fin.castLE hqn i) := by
      ext i
      change (if h : i.val < n then z ⟨i.val, h⟩ else 0) = z (Fin.castLE hqn i)
      split_ifs with h
      · rfl
      · exact absurd (Nat.lt_of_lt_of_le i.isLt hqn) h
    rw [hcoord]
    rw [projIncludeHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_rename] at hev
    exact hev
  · intro hw
    simp only [Set.mem_ofPred_eq] at hw
    let I := homogVanishingIdeal X
    let I_q := homogElimIdeal hqn X
    let incl := projIncludeHom hqn
    let φ : (MvPolynomial (Fin q) ℂ ⧸ I_q) →+* (MvPolynomial (Fin n) ℂ ⧸ I) :=
      Ideal.quotientMap I incl le_rfl
    have hφ_inj : Function.Injective φ := Ideal.quotientMap_injective
    have hker : RingHom.ker φ = ⊥ := (RingHom.injective_iff_ker_eq_bot φ).mp hφ_inj
    have h_int : (projQuotHom hqn X).IsIntegral :=
      (graded_finite_module_of_isolated_cone hqn hX hL).2
    have hφ_comp : φ.comp (Ideal.Quotient.mk I_q) = projQuotHom hqn X :=
      RingHom.ext fun _ => rfl
    have hφ_int : φ.IsIntegral := by
      intro y
      obtain ⟨p, hp_mon, hp_eval⟩ := h_int y
      refine ⟨p.map (Ideal.Quotient.mk I_q), hp_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map, hφ_comp]
      exact hp_eval
    let w' : Fin q → ℂ := fun i => w i
    let m_w : Ideal (MvPolynomial (Fin q) ℂ) := MvPolynomial.vanishingIdeal ℂ {w'}
    have hle : I_q ≤ m_w := by
      intro p hp
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval]
      exact hw p hp
    let P : Ideal (MvPolynomial (Fin q) ℂ ⧸ I_q) := m_w.map (Ideal.Quotient.mk I_q)
    have hP_max : P.IsMaximal := by
      let : Field (MvPolynomial (Fin q) ℂ ⧸ m_w) := Ideal.Quotient.field m_w
      have hisf : IsField ((MvPolynomial (Fin q) ℂ ⧸ I_q) ⧸ P) :=
        (DoubleQuot.quotQuotEquivQuotOfLE hle).toMulEquiv.isField (Field.toIsField _)
      exact Ideal.Quotient.maximal_of_isField P hisf
    let : Algebra (MvPolynomial (Fin q) ℂ ⧸ I_q) (MvPolynomial (Fin n) ℂ ⧸ I) := φ.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin q) ℂ ⧸ I_q) (MvPolynomial (Fin n) ℂ ⧸ I) :=
      ⟨hφ_int⟩
    obtain ⟨Q, hQ_max, hQ_under⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial (Fin n) ℂ ⧸ I) P
        (by rw [RingHom.algebraMap_toAlgebra, hker]; exact bot_le)
    let M : Ideal (MvPolynomial (Fin n) ℂ) := Q.comap (Ideal.Quotient.mk I)
    have hM_max : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨z', hz'⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM_max
    refine ⟨Cn.mk z', ?_, ?_⟩
    · have hIM : I ≤ M := by
        intro p hp
        change Ideal.Quotient.mk I p ∈ Q
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
        exact Q.zero_mem
      have hz'_locus : z' ∈ MvPolynomial.zeroLocus ℂ I := by
        intro p hp
        have hpM : p ∈ M := hIM hp
        rw [hz', MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpM
        exact hpM
      rwa [zeroLocus_homogVanishingIdeal hX, Set.mem_preimage] at hz'_locus
    · apply Cn.ext
      intro i
      change (if h : i.val < n then (Cn.mk z') ⟨i.val, h⟩ else 0) = w i
      split_ifs with h
      · have hsub_mw : MvPolynomial.X i - MvPolynomial.C (w i) ∈ m_w := by
          rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
          simp [w']
        have hsub_P : Ideal.Quotient.mk I_q (MvPolynomial.X i - MvPolynomial.C (w i)) ∈ P :=
          Ideal.mem_map_of_mem _ hsub_mw
        have hsub_Q : φ (Ideal.Quotient.mk I_q (MvPolynomial.X i - MvPolynomial.C (w i))) ∈ Q := by
          rw [← hQ_under] at hsub_P
          exact hsub_P
        have hsub_M : incl (MvPolynomial.X i - MvPolynomial.C (w i)) ∈ M := by
          change Ideal.Quotient.mk I (incl (MvPolynomial.X i - MvPolynomial.C (w i))) ∈ Q
          exact hsub_Q
        rw [hz', MvPolynomial.mem_vanishingIdeal_singleton_iff] at hsub_M
        have hev : MvPolynomial.aeval z' (incl (MvPolynomial.X i - MvPolynomial.C (w i))) = 0 :=
          hsub_M
        simp only [incl, projIncludeHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
          MvPolynomial.rename_X, MvPolynomial.rename_C, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hev
        change z' ⟨i.val, h⟩ = w i
        exact hev
      · exact absurd (Nat.lt_of_lt_of_le i.isLt hqn) h

/-- For a homogeneous algebraic set `X ⊆ ℂⁿ` with `X ∩ L_q ⊆ {0}`, the projected image
`projFirst q '' X` is a homogeneous algebraic set in `ℂ^q`. -/
theorem finiteMapImage_core_homogImage_std {n q : ℕ} (hqn : q ≤ n)
    {X : Set (Cn n)} (hX : IsHomogAlgebraicSet X)
    (hL : X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0}) :
    IsHomogAlgebraicSet (projFirst q '' X) := by
  rw [projFirst_image_eq_zeroLocus_homogElimIdeal hqn hX hL]
  exact zeroLocus_isHomogAlgebraicSet_of_isHomogeneous _ (homogElimIdeal_isHomogeneous hqn hX)

end Catlin.Standard.AnalyticGeometry.Remmert.HomogEliminationImage
