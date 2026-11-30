import Mathlib
import Catlin.C84.W2a.Conventions
import Catlin.C84.W1a.LambdaTriangular
import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.C84.W2a.Kmaps

Weighted polynomial automorphisms `𝒦(Λ)` on `ℂⁿ` (blueprint `c84:def:K-maps`, Catlin 1984, p. 548).

* Following `Catlin.Core` and `Catlin.C84.W1a`, `Catlin.C84.Kmaps` is parameterized by reciprocal
  weights `μ : Fin n → ℝ` (`μ_k = 1 / λ_k`), with convenience abbreviations `Weight.kmaps`
  (`Λ : Weight n`) and `W2.CnWeight.kmaps` (`Λ : W2.CnWeight n`).
* The complex Jacobian matrix at `0` reuses `Catlin.holJacMatrix Φ 0` (`Matrix.of fun k j =>
  dz j (fun z => Φ z k) 0`, row `k`, column `j`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- [c84:def:K-maps] The set `𝒦(Λ)` of weighted polynomial automorphisms of `ℂⁿ` relative to
reciprocal weights `μ : Fin n → ℝ` (`μ_k = 1 / λ_k`, Catlin 1984, p. 548): maps `Φ : ℂⁿ → ℂⁿ` such
that `(K1)` each coordinate `Φ_k` is a holomorphic polynomial in `ℋ(1/λ_k; Λ)` and `(K2)` the
complex Jacobian matrix `dΦ(0) = (∂_{z_j} Φ_k(0))_{k,j}` is invertible. -/
def Kmaps (μ : Fin n → ℝ) : Set (Cn n → Cn n) :=
  {Φ |
    (∀ k : Fin n, ∃ p ∈ Hclass μ (μ k),
      p.IsHolomorphic ∧ (fun z => Φ z k) = Poly.toFn p) ∧
    IsUnit (holJacMatrix Φ 0)}

/-- Convenience abbreviation `Λ.kmaps = Kmaps Λ.recip` for `Λ : Weight n`. -/
noncomputable abbrev Weight.kmaps (Λ : Weight n) : Set (Cn n → Cn n) :=
  Kmaps Λ.recip

/-- Convenience abbreviation `Λ.kmaps = Kmaps Λ.recip` for a `ℂⁿ`-weight `Λ : W2.CnWeight n`. -/
noncomputable abbrev W2.CnWeight.kmaps (Λ : W2.CnWeight n) : Set (Cn n → Cn n) :=
  Kmaps Λ.recip

/-- Total inverse map `Φ⁻¹` on `ℂⁿ` (`Function.invFun Φ`; coincides with the two-sided inverse
whenever `Φ` is bijective, `c84:lem:5.1` (ii)). -/
noncomputable def kmapInvCn (Φ : Cn n → Cn n) : Cn n → Cn n :=
  Function.invFun Φ

section API

@[simp] theorem W2.CnWeight.kmaps_ofWeight {W : Weight n} (hW : W.IsFinite) :
    (W2.CnWeight.ofWeight hW).kmaps = W.kmaps := by
  simp [W2.CnWeight.kmaps, Weight.kmaps]

theorem mem_Kmaps_iff_det_ne_zero {μ : Fin n → ℝ} {Φ : Cn n → Cn n} :
    Φ ∈ Kmaps μ ↔
      (∀ k : Fin n, ∃ p ∈ Hclass μ (μ k),
        p.IsHolomorphic ∧ (fun z => Φ z k) = Poly.toFn p) ∧
      (holJacMatrix Φ 0).det ≠ 0 := by
  change (_ ∧ IsUnit (holJacMatrix Φ 0)) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem Kmaps.coord_poly {μ : Fin n → ℝ} {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps μ) (k : Fin n) :
    ∃ p ∈ Hclass μ (μ k), p.IsHolomorphic ∧ (fun z => Φ z k) = Poly.toFn p :=
  hΦ.1 k

theorem Kmaps.isUnit_holJacMatrix {μ : Fin n → ℝ} {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps μ) :
    IsUnit (holJacMatrix Φ 0) :=
  hΦ.2

theorem Kmaps.det_holJacMatrix_ne_zero {μ : Fin n → ℝ} {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps μ) :
    (holJacMatrix Φ 0).det ≠ 0 :=
  (mem_Kmaps_iff_det_ne_zero.mp hΦ).2

/-- Every map `Φ ∈ 𝒦(Λ)` is holomorphic (`ℂ`-differentiable) on all of `ℂⁿ`. -/
theorem Kmaps.differentiable {μ : Fin n → ℝ} {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps μ) :
    Differentiable ℂ Φ := by
  have hcoord : ∀ k : Fin n, Differentiable ℂ (fun z => Φ z k) := by
    intro k
    obtain ⟨p, _, hp_hol, hp_fn⟩ := hΦ.1 k
    rw [hp_fn]
    exact hp_hol.differentiable_toFn
  have hsum : Φ = fun z => ∑ k : Fin n, (Φ z k) • (Cn.e k : Cn n) :=
    funext fun z => Cn.eq_sum_smul_e (Φ z)
  rw [hsum]
  intro z
  exact DifferentiableAt.fun_sum fun k _ => (hcoord k z).smul_const (Cn.e k)

/-- Every map `Φ ∈ 𝒦(Λ)` is real-smooth (`C^∞`) on all of `ℂⁿ`. -/
theorem Kmaps.contDiff {μ : Fin n → ℝ} {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps μ) :
    ContDiff ℝ ∞ Φ := by
  rw [← contDiffOn_univ]
  exact (((Kmaps.differentiable hΦ).differentiableOn).contDiffOn_complex isOpen_univ le_rfl).restrict_scalars ℝ

/-- Remark `c84:aux:W2-rem-Kmaps`: when all reciprocal weights are positive (`1/λ_k > 0`, as holds
for every `ℂⁿ`-weight), `(K1)` forces `Φ(0) = 0`. -/
theorem Kmaps.map_zero {μ : Fin n → ℝ} (hμ : ∀ k : Fin n, 0 < μ k)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps μ) : Φ 0 = 0 := by
  apply Cn.ext
  intro k
  obtain ⟨p, hp_hom, _, hp_fn⟩ := hΦ.1 k
  have hval : Φ 0 k = Poly.toFn p 0 := congrFun hp_fn 0
  have hcoeff0 : Poly.toFn p 0 = Poly.zcoeff p 0 0 := by
    have hz := Poly.zcoeff_eq_wirt_div p 0 0
    simp only [wirt_zero, midxFact_zero, Nat.cast_one, mul_one, div_one] at hz
    exact hz.symm
  have hz0 : Poly.zcoeff p 0 0 = 0 := by
    by_contra hne
    have hwt := (mem_Hclass_iff.mp hp_hom) 0 0 hne
    rw [wt_zero] at hwt
    exact ne_of_gt (hμ k) hwt.symm
  simp [hval, hcoeff0, hz0]

theorem W2.CnWeight.map_zero_of_mem_kmaps (Λ : W2.CnWeight n) {Φ : Cn n → Cn n}
    (hΦ : Φ ∈ Λ.kmaps) : Φ 0 = 0 :=
  Kmaps.map_zero Λ.recip_pos hΦ

private theorem holJacMatrix_id_zero :
    holJacMatrix (fun z : Cn n => z) 0 = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext k j
  simp only [holJacMatrix_apply, Matrix.one_apply, dz_coord]

private theorem isHolomorphic_z (k : Fin n) : (Poly.z k : Poly (Fin n)).IsHolomorphic := by
  classical
  intro α β hc
  have hX1 : (Poly.z k : Poly (Fin n)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl k) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (Poly.z k : Poly (Fin n)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl k) 1) (1 : ℂ) := by
    simpa using hX1
  rw [hX] at hc
  simp only [Poly.zcoeff, MvPolynomial.coeff_monomial] at hc
  by_cases heq : Finsupp.single (Sum.inl k) 1 = Poly.biIdx α β
  · ext j
    have hj := congrArg (fun d => d (Sum.inr j)) heq
    simpa [Finsupp.single_apply, Poly.biIdx_inr] using hj.symm
  · simp [heq] at hc

/-- The identity map `z ↦ z` belongs to `𝒦(Λ)` for every reciprocal weight tuple `μ`. -/
theorem fun_id_mem_Kmaps (μ : Fin n → ℝ) : (fun z : Cn n => z) ∈ Kmaps μ := by
  refine ⟨fun k => ⟨Poly.z k, ?_, isHolomorphic_z k, ?_⟩, ?_⟩
  · simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl k))
  · funext z
    simp [Poly.toFn]
  · rw [holJacMatrix_id_zero]
    exact isUnit_one

theorem id_mem_Kmaps (μ : Fin n → ℝ) : (id : Cn n → Cn n) ∈ Kmaps μ :=
  fun_id_mem_Kmaps μ

private theorem IsHolomorphic.add_poly {p q : Poly (Fin n)}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p + q).IsHolomorphic := by
  intro α β hc
  have hadd : Poly.zcoeff (p + q) α β = Poly.zcoeff p α β + Poly.zcoeff q α β := by
    simp [Poly.zcoeff]
  by_cases h1 : Poly.zcoeff p α β = 0
  · exact hq α β fun h2 => hc (by rw [hadd, h1, h2, add_zero])
  · exact hp α β h1

private theorem IsHolomorphic.smul_poly (c : ℂ) {p : Poly (Fin n)} (hp : p.IsHolomorphic) :
    (c • p).IsHolomorphic := by
  intro α β hc
  apply hp α β
  intro h0
  apply hc
  simpa [Poly.zcoeff, MvPolynomial.coeff_smul, smul_eq_mul] using Or.inr h0

private theorem isHolomorphic_zero_poly : (0 : Poly (Fin n)).IsHolomorphic := by
  intro α β hc
  simp [Poly.zcoeff] at hc

/-- Every invertible `μ`-block-diagonal linear map `ψ_A(z) = A z` (`A k j = 0` whenever `μ j ≠ μ k`)
belongs to `𝒦(Λ)`. -/
theorem psiMap_mem_Kmaps {μ : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) (hdiag : ∀ k j : Fin n, μ j ≠ μ k → A k j = 0) :
    psiMap A ∈ Kmaps μ := by
  refine ⟨fun k => ?_, ?_⟩
  · refine ⟨∑ j : Fin n, A k j • (Poly.z j : Poly (Fin n)), ?_, ?_, ?_⟩
    · have hmem : ∀ (s : Finset (Fin n)),
          (∑ j ∈ s, A k j • (Poly.z j : Poly (Fin n))) ∈ Hclass μ (μ k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact zero_mem_Hclass μ (μ k)
        | insert j s hj ih =>
          rw [Finset.sum_insert hj]
          refine Hclass.add ?_ ih
          by_cases hμjk : μ j = μ k
          · rw [← hμjk]
            refine Hclass.smul (A k j) ?_
            simpa [Hclass, Poly.IsHomog, Poly.z] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl j))
          · rw [hdiag k j hμjk, zero_smul]
            exact zero_mem_Hclass μ (μ k)
      exact hmem Finset.univ
    · have hhol : ∀ (s : Finset (Fin n)),
          (∑ j ∈ s, A k j • (Poly.z j : Poly (Fin n))).IsHolomorphic := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact isHolomorphic_zero_poly
        | insert j s hj ih =>
          rw [Finset.sum_insert hj]
          exact IsHolomorphic.add_poly (IsHolomorphic.smul_poly (A k j) (isHolomorphic_z j)) ih
      exact hhol Finset.univ
    · funext z
      simp [psiMap_apply, Poly.toFn, Poly.zeval, Poly.z, map_sum]
  · have hjac : holJacMatrix (psiMap A) 0 = A := by
      have hdiff : DifferentiableAt ℂ (psiMap A) 0 := (differentiable_psiMap A) 0
      rw [← clmMatrix_fderiv_eq_holJacMatrix hdiff]
      let L : Cn n →L[ℂ] Cn n := matrixToCLM A
      have heq : psiMap A = L := by
        funext z
        apply Cn.ext
        intro k
        simp [L, psiMap_apply]
      rw [heq, L.fderiv, clmMatrix_matrixToCLM]
    rwa [hjac]

theorem kmapInvCn_apply_self {Φ : Cn n → Cn n} (hBij : Function.Bijective Φ) (w : Cn n) :
    kmapInvCn Φ (Φ w) = w :=
  Function.leftInverse_invFun hBij.injective w

theorem apply_kmapInvCn_self {Φ : Cn n → Cn n} (hBij : Function.Bijective Φ) (z : Cn n) :
    Φ (kmapInvCn Φ z) = z :=
  Function.rightInverse_invFun hBij.surjective z

end API

end Catlin.C84
