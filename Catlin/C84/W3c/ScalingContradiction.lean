import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W4a.Notation
import Catlin.C84.W3c.HessianDets
import Catlin.Cited.PshLimit
import Catlin.Cited.PshCircleAverage
import Catlin.Cited.PshHolomorphicPullback
import Catlin.Cited.PshHessian
import Catlin.Cited.HarmonicHomogeneous
import Catlin.Cited.PolyIdentity
import Catlin.Cited.PolyCoeff

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

private noncomputable def headPolyVar {μ : ℕ} (ν : ℕ) :
    (Fin (μ - 1) ⊕ Fin 1) ⊕ (Fin (μ - 1) ⊕ Fin 1) → Poly (Fin (μ - 1) ⊕ Fin 1) :=
  Sum.elim
    (Sum.elim (fun k => if k.val < ν then Poly.zParam k else 0) (fun l => Poly.theta l))
    (Sum.elim (fun k => if k.val < ν then Poly.zbarParam k else 0) (fun l => Poly.thetabar l))

private noncomputable def headPolyHom {μ : ℕ} (ν : ℕ) :
    Poly (Fin (μ - 1) ⊕ Fin 1) →ₐ[ℂ] Poly (Fin (μ - 1) ⊕ Fin 1) :=
  MvPolynomial.aeval (headPolyVar ν)

private theorem toFnParam_headPolyHom {μ : ℕ} (ν : ℕ) (p : Poly (Fin (μ - 1) ⊕ Fin 1))
    (u : Cn (μ - 1)) (θ : Cn 1) :
    Poly.toFnParam (headPolyHom ν p) (u, θ) = Poly.toFnParam p (W4.headProj ν u, θ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [headPolyHom]
  | add p q hp hq =>
    simp only [map_add, Poly.toFnParam_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p s hp =>
    simp only [map_mul, Poly.toFnParam_mul] at hp ⊢
    rw [hp]
    congr 1
    rcases s with (k | l) | (k | l)
    · by_cases hk : k.val < ν
      · simp [headPolyHom, headPolyVar, hk, Poly.toFnParam, Poly.zeval, Poly.zParam, Poly.z]
      · simp [headPolyHom, headPolyVar, hk, Poly.toFnParam, Poly.zeval,
          W4.headProj_apply_of_ge ν u k (not_lt.mp hk)]
    · simp [headPolyHom, headPolyVar, Poly.toFnParam, Poly.zeval, Poly.theta, Poly.z]
    · by_cases hk : k.val < ν
      · simp [headPolyHom, headPolyVar, hk, Poly.toFnParam, Poly.zeval, Poly.zbarParam, Poly.zbar]
      · simp [headPolyHom, headPolyVar, hk, Poly.toFnParam, Poly.zeval,
          W4.headProj_apply_of_ge ν u k (not_lt.mp hk)]
    · simp [headPolyHom, headPolyVar, Poly.toFnParam, Poly.zeval, Poly.thetabar, Poly.zbar]

private theorem coeff_headPolyHom {μ : ℕ} (ν : ℕ) (p : Poly (Fin (μ - 1) ⊕ Fin 1))
    (d : (Fin (μ - 1) ⊕ Fin 1) ⊕ (Fin (μ - 1) ⊕ Fin 1) →₀ ℕ) :
    (headPolyHom ν p).coeff d =
      if (∀ k : Fin (μ - 1), ν ≤ k.val →
          d (Sum.inl (Sum.inl k)) = 0 ∧ d (Sum.inr (Sum.inl k)) = 0)
      then p.coeff d else 0 := by
  classical
  have hmon : ∀ e : (Fin (μ - 1) ⊕ Fin 1) ⊕ (Fin (μ - 1) ⊕ Fin 1) →₀ ℕ,
      headPolyHom ν (MvPolynomial.monomial e (1 : ℂ)) =
        if (∀ k : Fin (μ - 1), ν ≤ k.val →
            e (Sum.inl (Sum.inl k)) = 0 ∧ e (Sum.inr (Sum.inl k)) = 0)
        then MvPolynomial.monomial e (1 : ℂ) else 0 := by
    intro e
    change MvPolynomial.aeval (headPolyVar ν) (MvPolynomial.monomial e (1 : ℂ)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    split_ifs with he
    · have hprod : e.prod (fun s n => (headPolyVar ν s) ^ n) =
          e.prod (fun s n => (MvPolynomial.X s : Poly (Fin (μ - 1) ⊕ Fin 1)) ^ n) := by
        refine Finset.prod_congr rfl fun s hs => ?_
        have hvar : headPolyVar ν s = MvPolynomial.X s := by
          rcases s with (k | l) | (k | l)
          · have hk : k.val < ν := by
              by_contra hge
              exact (Finsupp.mem_support_iff.mp hs) (he k (not_lt.mp hge)).1
            simp [headPolyVar, hk, Poly.zParam, Poly.z]
          · simp [headPolyVar, Poly.theta, Poly.z]
          · have hk : k.val < ν := by
              by_contra hge
              exact (Finsupp.mem_support_iff.mp hs) (he k (not_lt.mp hge)).2
            simp [headPolyVar, hk, Poly.zbarParam, Poly.zbar]
          · simp [headPolyVar, Poly.thetabar, Poly.zbar]
        exact congrArg (· ^ e s) hvar
      rw [hprod]
      exact (MvPolynomial.monic_monomial_eq e).symm
    · obtain ⟨k, hk⟩ := not_forall.mp he
      obtain ⟨hk_ge, hnot⟩ := not_imp.mp hk
      have hnot_lt : ¬ k.val < ν := not_lt.mpr hk_ge
      by_cases h1 : e (Sum.inl (Sum.inl k)) = 0
      · have h2 : e (Sum.inr (Sum.inl k)) ≠ 0 := fun h2 => hnot ⟨h1, h2⟩
        have hs : Sum.inr (Sum.inl k) ∈ e.support := Finsupp.mem_support_iff.mpr h2
        refine Finset.prod_eq_zero hs ?_
        simp [headPolyVar, hnot_lt, zero_pow h2]
      · have hs : Sum.inl (Sum.inl k) ∈ e.support := Finsupp.mem_support_iff.mpr h1
        refine Finset.prod_eq_zero hs ?_
        simp [headPolyVar, hnot_lt, zero_pow h1]
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  simp only [MvPolynomial.coeff_sum]
  have hsum : ∀ e ∈ p.support,
      (headPolyHom ν (MvPolynomial.monomial e (p.coeff e))).coeff d =
        if (∀ k : Fin (μ - 1), ν ≤ k.val →
            e (Sum.inl (Sum.inl k)) = 0 ∧ e (Sum.inr (Sum.inl k)) = 0)
        then (MvPolynomial.monomial e (p.coeff e)).coeff d else 0 := by
    intro e _
    have hsmul : MvPolynomial.monomial e (p.coeff e) =
        p.coeff e • MvPolynomial.monomial e (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, hmon e]
    split_ifs with h1
    · simp [MvPolynomial.coeff_monomial]
    · simp
  rw [Finset.sum_congr rfl hsum]
  split_ifs with hd
  · have hsum2 : (∑ e ∈ p.support,
        if (∀ k : Fin (μ - 1), ν ≤ k.val →
            e (Sum.inl (Sum.inl k)) = 0 ∧ e (Sum.inr (Sum.inl k)) = 0)
        then (MvPolynomial.monomial e (p.coeff e)).coeff d else 0) =
        (∑ e ∈ p.support, (MvPolynomial.monomial e (p.coeff e)).coeff d) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with he
      · rfl
      · simp only [MvPolynomial.coeff_monomial]
        split_ifs with hed
        · exact absurd (hed ▸ hd) he
        · rfl
    rw [hsum2, ← MvPolynomial.coeff_sum, ← p.as_sum]
  · refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with he
    · simp only [MvPolynomial.coeff_monomial]
      split_ifs with hed
      · exact absurd (hed ▸ he) hd
      · rfl
    · rfl

private theorem zcoeffParam_headPolyHom {μ : ℕ} (ν : ℕ) (p : Poly (Fin (μ - 1) ⊕ Fin 1))
    (α β : Fin (μ - 1) → ℕ) (γ δ : Fin 1 → ℕ) :
    Poly.zcoeffParam (headPolyHom ν p) α β γ δ =
      if (∀ k : Fin (μ - 1), ν ≤ k.val → α k = 0 ∧ β k = 0)
      then Poly.zcoeffParam p α β γ δ else 0 := by
  rw [Poly.zcoeffParam, Poly.zcoeff, coeff_headPolyHom]
  simp only [Poly.biIdx_inl, Poly.biIdx_inr, Poly.zcoeffParam, Poly.zcoeff]
  split_ifs <;> rfl

private noncomputable def pullGammaVar {μ : ℕ} (a : Cn (μ - 1)) (Nk : Fin (μ - 1) → ℕ) :
    (Fin (μ - 1) ⊕ Fin 1) ⊕ (Fin (μ - 1) ⊕ Fin 1) → Poly (Fin 2) :=
  Sum.elim
    (Sum.elim (fun k => MvPolynomial.C (a k) * (Poly.z 0) ^ (Nk k)) (fun _ => Poly.z 1))
    (Sum.elim (fun k => MvPolynomial.C (conj (a k)) * (Poly.zbar 0) ^ (Nk k))
      (fun _ => Poly.zbar 1))

private noncomputable def gammaCurve {μ : ℕ} (a : Cn (μ - 1)) (Nk : Fin (μ - 1) → ℕ)
    (ζ : ℂ) : Cn (μ - 1) :=
  Cn.mk fun k => a k * ζ ^ (Nk k)

private noncomputable def pullGammaHom {μ : ℕ} (a : Cn (μ - 1)) (Nk : Fin (μ - 1) → ℕ) :
    Poly (Fin (μ - 1) ⊕ Fin 1) →ₐ[ℂ] Poly (Fin 2) :=
  MvPolynomial.aeval (pullGammaVar a Nk)

private theorem toFn_pullGammaHom {μ : ℕ} (a : Cn (μ - 1)) (Nk : Fin (μ - 1) → ℕ)
    (p : Poly (Fin (μ - 1) ⊕ Fin 1)) (z : Cn 2) :
    Poly.toFn (pullGammaHom a Nk p) z =
      Poly.toFnParam p (gammaCurve a Nk (z 0), Cn.mk fun _ => z 1) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [pullGammaHom, Poly.toFn]
  | add p q hp hq =>
    simp only [map_add, Poly.toFn, Poly.toFnParam, Poly.zeval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p s hp =>
    simp only [map_mul, Poly.toFn, Poly.toFnParam, Poly.zeval_mul] at hp ⊢
    rw [hp]
    congr 1
    rcases s with (k | l) | (k | l)
    · simp [pullGammaHom, pullGammaVar, Poly.zeval, Poly.z, gammaCurve]
    · simp [pullGammaHom, pullGammaVar, Poly.zeval, Poly.z]
    · simp [pullGammaHom, pullGammaVar, Poly.zeval, Poly.zbar, gammaCurve]
    · simp [pullGammaHom, pullGammaVar, Poly.zeval, Poly.zbar]

private theorem pullGammaHom_deg_prop {μ : ℕ} (a : Cn (μ - 1)) (Nk : Fin (μ - 1) → ℕ)
    (p : Poly (Fin (μ - 1) ⊕ Fin 1)) (Q : ℕ → Prop)
    (hp : ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 →
      Q (∑ k : Fin (μ - 1), (α k + β k) * Nk k)) :
    ∀ α' β' : Fin 2 → ℕ, Poly.zcoeff (pullGammaHom a Nk p) α' β' ≠ 0 → Q (α' 0 + β' 0) := by
  classical
  let w2 : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (Pi.single 0 1) (Pi.single 0 1)
  let varDeg : (Fin (μ - 1) ⊕ Fin 1) ⊕ (Fin (μ - 1) ⊕ Fin 1) → ℕ :=
    Sum.elim (Sum.elim Nk (fun _ => 0)) (Sum.elim Nk (fun _ => 0))
  have hvar_hom : ∀ s, MvPolynomial.IsWeightedHomogeneous w2 (pullGammaVar a Nk s) (varDeg s) := by
    intro s
    rcases s with (k | l) | (k | l)
    · simpa [pullGammaVar, varDeg, Poly.z, w2] using
        ((MvPolynomial.isWeightedHomogeneous_X ℂ w2 (Sum.inl (0 : Fin 2))).pow (Nk k)).C_mul (a k)
    · simpa [pullGammaVar, varDeg, Poly.z, w2] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ w2 (Sum.inl (1 : Fin 2)))
    · simpa [pullGammaVar, varDeg, Poly.zbar, w2] using
        ((MvPolynomial.isWeightedHomogeneous_X ℂ w2 (Sum.inr (0 : Fin 2))).pow (Nk k)).C_mul
          (conj (a k))
    · simpa [pullGammaVar, varDeg, Poly.zbar, w2] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ w2 (Sum.inr (1 : Fin 2)))
  intro α' β' hc
  rw [Poly.zcoeff] at hc
  conv_lhs at hc => rw [p.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum] at hc
  obtain ⟨e, he_mem, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hmon_hom : MvPolynomial.IsWeightedHomogeneous w2
      (pullGammaHom a Nk (MvPolynomial.monomial e (p.coeff e)))
      (∑ s ∈ e.support, e s * varDeg s) := by
    change MvPolynomial.IsWeightedHomogeneous w2
      (MvPolynomial.aeval (pullGammaVar a Nk) (MvPolynomial.monomial e (p.coeff e))) _
    rw [MvPolynomial.aeval_monomial]
    have hprod : MvPolynomial.IsWeightedHomogeneous w2
        (e.prod fun s n => (pullGammaVar a Nk s) ^ n) (∑ s ∈ e.support, e s * varDeg s) := by
      refine MvPolynomial.IsWeightedHomogeneous.prod e.support
        (fun s => (pullGammaVar a Nk s) ^ (e s)) (fun s => e s * varDeg s) ?_
      intro s _
      simpa [smul_eq_mul, Nat.mul_comm] using (hvar_hom s).pow (e s)
    simpa [Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul] using
      hprod.C_mul (p.coeff e)
  have hwt := hmon_hom he_ne
  have hw2_eq : Finsupp.weight w2 (Poly.biIdx α' β') = α' 0 + β' 0 := by
    rw [Standard.Psh.fins_weight_biIdx_nat (Pi.single 0 1) α' β',
      Standard.Psh.natWt_single]
  have hsum_eq : (∑ s ∈ e.support, e s * varDeg s) =
      ∑ k : Fin (μ - 1),
        (e (Sum.inl (Sum.inl k)) + e (Sum.inr (Sum.inl k))) * Nk k := by
    have he_supp : ∀ s, s ∉ e.support → e s * varDeg s = 0 := by
      intro s hs
      rw [Finsupp.notMem_support_iff.mp hs, zero_mul]
    rw [Finset.sum_subset (Finset.subset_univ e.support) (fun s _ hs => he_supp s hs)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [varDeg, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hw2_eq, hsum_eq] at hwt
  let α₀ : Fin (μ - 1) → ℕ := fun k => e (Sum.inl (Sum.inl k))
  let β₀ : Fin (μ - 1) → ℕ := fun k => e (Sum.inr (Sum.inl k))
  let γ₀ : Fin 1 → ℕ := fun l => e (Sum.inl (Sum.inr l))
  let δ₀ : Fin 1 → ℕ := fun l => e (Sum.inr (Sum.inr l))
  have hbi : Poly.biIdx (Sum.elim α₀ γ₀) (Sum.elim β₀ δ₀) = e := by
    ext s
    rcases s with (k | l) | (k | l) <;> rfl
  have hpe : Poly.zcoeffParam p α₀ β₀ γ₀ δ₀ ≠ 0 := by
    rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
    exact MvPolynomial.mem_support_iff.mp he_mem
  rw [hwt]
  exact hp α₀ β₀ γ₀ δ₀ hpe

private theorem toFn_scaleCoordSingle_homog {n : ℕ} (i : Fin n) (d : ℕ) (p : Poly (Fin n))
    (hp : ∀ α β : Fin n → ℕ, Poly.zcoeff p α β ≠ 0 → α i + β i = d)
    (t : ℝ) (z : Cn n) :
    Poly.toFn p (Standard.Psh.scaleCoordSingle i t z) = (t : ℂ) ^ d * Poly.toFn p z := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [Poly.toFn, Poly.zeval, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  let α : Fin n → ℕ := fun j => e (Sum.inl j)
  let β : Fin n → ℕ := fun j => e (Sum.inr j)
  have hzc : Poly.zcoeff p α β ≠ 0 := by
    rw [Poly.zcoeff, Poly.biIdx_surj e]
    exact MvPolynomial.mem_support_iff.mp he
  have hdeg : α i + β i = d := hp α β hzc
  simp only [MvPolynomial.eval_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hprod1 : (∏ j : Fin n, (Standard.Psh.scaleCoordSingle i t z j) ^ e (Sum.inl j)) =
      (t : ℂ) ^ (α i) * ∏ j : Fin n, z j ^ e (Sum.inl j) := by
    have hsplit : ∀ j : Fin n,
        (Standard.Psh.scaleCoordSingle i t z j) ^ e (Sum.inl j) =
          (if j = i then (t : ℂ) ^ (α i) else 1) * (z j ^ e (Sum.inl j)) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [α, mul_pow]
      · simp [hj, Standard.Psh.scaleCoordSingle_apply_ne i t z hj]
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hprod2 : (∏ j : Fin n, conj (Standard.Psh.scaleCoordSingle i t z j) ^ e (Sum.inr j)) =
      (t : ℂ) ^ (β i) * ∏ j : Fin n, conj (z j) ^ e (Sum.inr j) := by
    have hsplit : ∀ j : Fin n,
        conj (Standard.Psh.scaleCoordSingle i t z j) ^ e (Sum.inr j) =
          (if j = i then (t : ℂ) ^ (β i) else 1) * (conj (z j) ^ e (Sum.inr j)) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [β, mul_pow]
      · simp [hj, Standard.Psh.scaleCoordSingle_apply_ne i t z hj]
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [hprod1, hprod2, ← hdeg, pow_add]
  ring

private theorem toFn_shiftPoly_single {n : ℕ} (i : Fin n) (z₀ : ℂ) (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (Poly.shiftPoly (Pi.single i z₀) p) z = Poly.toFn p (z + z₀ • Cn.e i) := by
  have hvec : (fun j : Fin n => (z₀ • (Cn.e i : Cn n)) j) = Pi.single i z₀ := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [Cn.e]
    · simp [Cn.e, hj]
  have h := Poly.toFn_shiftPoly (z₀ • Cn.e i) z p
  rwa [hvec] at h

private theorem toFn_coordHomogPart_zero {n : ℕ} (i : Fin n) (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (Standard.Psh.coordHomogPart i 0 p) z =
      Poly.toFn p (Standard.Psh.scaleCoordSingle i 0 z) := by
  classical
  conv_lhs => rw [(Standard.Psh.coordHomogPart i 0 p).as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [Poly.toFn, Poly.zeval, map_sum]
  have hsub : (Standard.Psh.coordHomogPart i 0 p).support ⊆ p.support := by
    intro e he
    rw [MvPolynomial.mem_support_iff] at he ⊢
    intro hp0
    apply he
    simp [Standard.Psh.coordHomogPart, MvPolynomial.coeff_weightedHomogeneousComponent, hp0]
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun e he => ?_
    have hmem : Finsupp.weight (Sum.elim (Pi.single i (1 : ℕ)) (Pi.single i (1 : ℕ))) e = 0 :=
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous 0 p)
        (MvPolynomial.mem_support_iff.mp he)
    let α : Fin n → ℕ := fun j => e (Sum.inl j)
    let β : Fin n → ℕ := fun j => e (Sum.inr j)
    have hbi : Poly.biIdx α β = e := Poly.biIdx_surj e
    have hwt0 : α i + β i = 0 := by
      rw [← Standard.Psh.natWt_single i α β, ← Standard.Psh.fins_weight_biIdx_nat, hbi]
      exact hmem
    change e (Sum.inl i) + e (Sum.inr i) = 0 at hwt0
    have ha0 : e (Sum.inl i) = 0 := by omega
    have hb0 : e (Sum.inr i) = 0 := by omega
    have hcoeff : (Standard.Psh.coordHomogPart i 0 p).coeff e = p.coeff e := by
      simp [Standard.Psh.coordHomogPart, MvPolynomial.coeff_weightedHomogeneousComponent, hmem]
    rw [hcoeff]
    simp only [MvPolynomial.eval_monomial]
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [ha0]
      · simp [Standard.Psh.scaleCoordSingle_apply_ne i 0 z hj]
    · refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hb0]
      · simp [Standard.Psh.scaleCoordSingle_apply_ne i 0 z hj]
  · intro e he hnot
    have hne0 : (Standard.Psh.coordHomogPart i 0 p).coeff e = 0 :=
      MvPolynomial.notMem_support_iff.mp hnot
    have hw_ne0 : Finsupp.weight (Sum.elim (Pi.single i (1 : ℕ)) (Pi.single i (1 : ℕ))) e ≠ 0 := by
      intro hw0
      apply MvPolynomial.mem_support_iff.mp he
      rw [← hne0]
      simp [Standard.Psh.coordHomogPart, MvPolynomial.coeff_weightedHomogeneousComponent, hw0]
    let α : Fin n → ℕ := fun j => e (Sum.inl j)
    let β : Fin n → ℕ := fun j => e (Sum.inr j)
    have hbi : Poly.biIdx α β = e := Poly.biIdx_surj e
    have hwt_pos : 0 < α i + β i := by
      rw [← Standard.Psh.natWt_single i α β, ← Standard.Psh.fins_weight_biIdx_nat, hbi]
      exact Nat.pos_of_ne_zero hw_ne0
    change 0 < e (Sum.inl i) + e (Sum.inr i) at hwt_pos
    simp only [MvPolynomial.eval_monomial]
    rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hai : e (Sum.inl i) = 0
    · have hbi_pos : e (Sum.inr i) ≠ 0 := by omega
      have hprod0 : (∏ j : Fin n, conj (Standard.Psh.scaleCoordSingle i 0 z j) ^ e (Sum.inr j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hbi_pos])
      rw [hprod0, mul_zero, mul_zero]
    · have hprod0 : (∏ j : Fin n, (Standard.Psh.scaleCoordSingle i 0 z j) ^ e (Sum.inl j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hai])
      rw [hprod0, zero_mul, mul_zero]

private theorem shiftPoly_coord1_homog0 {m : ℕ} (z₀ : ℂ) (p : Poly (Fin 2))
    (hp : ∀ α β : Fin 2 → ℕ, Poly.zcoeff p α β ≠ 0 → α 0 + β 0 = m) :
    ∀ α β : Fin 2 → ℕ,
      Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) p) α β ≠ 0 → α 0 + β 0 = m := by
  classical
  let w0 : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (Pi.single 0 1) (Pi.single 0 1)
  have hhom : MvPolynomial.IsWeightedHomogeneous w0
      (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) p) m := by
    have hshift_sum : ∀ (S : Finset ((Fin 2 ⊕ Fin 2) →₀ ℕ))
        (g : ((Fin 2 ⊕ Fin 2) →₀ ℕ) → Poly (Fin 2)),
        Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (∑ e ∈ S, g e) =
          ∑ e ∈ S, Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (g e) := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => simp [Finset.sum_insert ha, ih]
    conv_lhs => rw [p.as_sum]
    rw [hshift_sum]
    refine MvPolynomial.IsWeightedHomogeneous.sum p.support _ m fun e he => ?_
    let α : Fin 2 → ℕ := fun j => e (Sum.inl j)
    let β : Fin 2 → ℕ := fun j => e (Sum.inr j)
    have hzc : Poly.zcoeff p α β ≠ 0 := by
      rw [Poly.zcoeff, Poly.biIdx_surj e]
      exact MvPolynomial.mem_support_iff.mp he
    have hm_e : α 0 + β 0 = m := hp α β hzc
    have hw_e : Finsupp.weight w0 e = m := by
      rw [← Poly.biIdx_surj e]
      rw [Standard.Psh.fins_weight_biIdx_nat (Pi.single 0 1) α β, Standard.Psh.natWt_single]
      exact hm_e
    have hsmul : MvPolynomial.monomial e (p.coeff e) =
        p.coeff e • MvPolynomial.monomial e (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hshift_smul : Poly.shiftPoly (Pi.single (1 : Fin 2) z₀)
        (p.coeff e • MvPolynomial.monomial e (1 : ℂ)) =
        p.coeff e • Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (MvPolynomial.monomial e (1 : ℂ)) := by
      unfold Poly.shiftPoly
      exact map_smul _ _ _
    rw [hsmul, hshift_smul, MvPolynomial.smul_eq_C_mul]
    refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
    have hmon_eq : MvPolynomial.monomial e (1 : ℂ) = e.prod fun s n => (MvPolynomial.X s) ^ n :=
      MvPolynomial.monic_monomial_eq e
    rw [hmon_eq]
    have hshift_prod : ∀ (S : Finset (Fin 2 ⊕ Fin 2)) (g : Fin 2 ⊕ Fin 2 → Poly (Fin 2)),
        Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (∏ s ∈ S, g s) =
          ∏ s ∈ S, Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (g s) := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp [Poly.shiftPoly]
      | insert a S ha ih => simp [Finset.prod_insert ha, ih]
    have hshift_pow : ∀ (q : Poly (Fin 2)) (n : ℕ),
        Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (q ^ n) =
          (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) q) ^ n := by
      intro q n
      induction n with
      | zero => simp [Poly.shiftPoly]
      | succ n ih => simp [pow_succ, ih]
    have hprod_eq : Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (e.prod fun s n => MvPolynomial.X s ^ n) =
        ∏ s ∈ e.support, (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (MvPolynomial.X s)) ^ (e s) := by
      rw [Finsupp.prod, hshift_prod]
      refine Finset.prod_congr rfl fun s _ => hshift_pow _ _
    rw [hprod_eq]
    have hprod_hom : MvPolynomial.IsWeightedHomogeneous w0
        (∏ s ∈ e.support, (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (MvPolynomial.X s)) ^ (e s))
        (∑ s ∈ e.support, e s * w0 s) := by
      refine MvPolynomial.IsWeightedHomogeneous.prod e.support
        (fun s => (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (MvPolynomial.X s)) ^ (e s))
        (fun s => e s * w0 s) fun s _ => ?_
      have hs_hom : MvPolynomial.IsWeightedHomogeneous w0
          (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (MvPolynomial.X s)) (w0 s) := by
        rcases s with j | j
        · fin_cases j
          · change MvPolynomial.IsWeightedHomogeneous w0
              (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (Poly.z 0)) (w0 (Sum.inl 0))
            rw [Poly.shiftPoly_z, Pi.single_eq_of_ne (by decide), map_zero, add_zero]
            simpa [w0, Poly.z] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ w0 (Sum.inl (0 : Fin 2)))
          · change MvPolynomial.IsWeightedHomogeneous w0
              (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (Poly.z 1)) (w0 (Sum.inl 1))
            rw [Poly.shiftPoly_z]
            simpa [w0, Poly.z] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ w0 (Sum.inl (1 : Fin 2))).add
                (MvPolynomial.isWeightedHomogeneous_C w0 _)
        · fin_cases j
          · change MvPolynomial.IsWeightedHomogeneous w0
              (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (Poly.zbar 0)) (w0 (Sum.inr 0))
            rw [Poly.shiftPoly_zbar, Pi.single_eq_of_ne (by decide), map_zero, map_zero, add_zero]
            simpa [w0, Poly.zbar] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ w0 (Sum.inr (0 : Fin 2)))
          · change MvPolynomial.IsWeightedHomogeneous w0
              (Poly.shiftPoly (Pi.single (1 : Fin 2) z₀) (Poly.zbar 1)) (w0 (Sum.inr 1))
            rw [Poly.shiftPoly_zbar]
            simpa [w0, Poly.zbar] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ w0 (Sum.inr (1 : Fin 2))).add
                (MvPolynomial.isWeightedHomogeneous_C w0 _)
      simpa [smul_eq_mul, Nat.mul_comm] using hs_hom.pow (e s)
    have hsum_w : (∑ s ∈ e.support, e s * w0 s) = Finsupp.weight w0 e := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => by simp [smul_eq_mul]
    rwa [hsum_w, hw_e] at hprod_hom
  intro α β hzc
  have hw := hhom hzc
  rw [Standard.Psh.fins_weight_biIdx_nat (Pi.single 0 1) α β, Standard.Psh.natWt_single] at hw
  exact hw

private noncomputable def sliceAtIHom : Poly (Fin 2) →ₐ[ℂ] Poly (Fin 1) :=
  MvPolynomial.aeval
    (Sum.elim
      (fun i : Fin 2 => if i = 0 then Poly.z 0 else MvPolynomial.C Complex.I)
      (fun i : Fin 2 => if i = 0 then Poly.zbar 0 else MvPolynomial.C (conj Complex.I)))

private theorem zeval_sliceAtIHom (p : Poly (Fin 2)) (ζ : ℂ) :
    Poly.zeval (sliceAtIHom p) (fun _ => ζ) = Poly.toFn p (Cn.mk ![ζ, Complex.I]) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sliceAtIHom, Poly.toFn, Poly.zeval]
  | add p q hp hq =>
    simp only [map_add, Poly.toFn, Poly.zeval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p s hp =>
    simp only [map_mul, Poly.toFn, Poly.zeval_mul] at hp ⊢
    rw [hp]
    congr 1
    rcases s with j | j
    · fin_cases j <;> simp [sliceAtIHom, Poly.zeval, Poly.z]
    · fin_cases j <;> simp [sliceAtIHom, Poly.zeval, Poly.zbar]

private theorem isHomog_sliceAtIHom (m : ℕ) (p : Poly (Fin 2))
    (hp : ∀ α β : Fin 2 → ℕ, Poly.zcoeff p α β ≠ 0 → α 0 + β 0 = m) :
    (sliceAtIHom p).IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) := by
  classical
  let w1 : Fin 1 ⊕ Fin 1 → ℕ := Sum.elim (fun _ => 1) (fun _ => 1)
  let w0 : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (Pi.single 0 1) (Pi.single 0 1)
  have hhom : MvPolynomial.IsWeightedHomogeneous w1 (sliceAtIHom p) m := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine MvPolynomial.IsWeightedHomogeneous.sum p.support _ m fun e he => ?_
    let α : Fin 2 → ℕ := fun j => e (Sum.inl j)
    let β : Fin 2 → ℕ := fun j => e (Sum.inr j)
    have hzc : Poly.zcoeff p α β ≠ 0 := by
      rw [Poly.zcoeff, Poly.biIdx_surj e]
      exact MvPolynomial.mem_support_iff.mp he
    have hw_e : Finsupp.weight w0 e = m := by
      rw [← Poly.biIdx_surj e]
      rw [Standard.Psh.fins_weight_biIdx_nat (Pi.single 0 1) α β, Standard.Psh.natWt_single]
      exact hp α β hzc
    have hsmul : MvPolynomial.monomial e (p.coeff e) =
        p.coeff e • MvPolynomial.monomial e (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, MvPolynomial.smul_eq_C_mul]
    refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
    have hmon_eq : MvPolynomial.monomial e (1 : ℂ) = e.prod fun s n => (MvPolynomial.X s) ^ n :=
      MvPolynomial.monic_monomial_eq e
    rw [hmon_eq, Finsupp.prod, map_prod]
    have hprod_hom : MvPolynomial.IsWeightedHomogeneous w1
        (∏ s ∈ e.support, (sliceAtIHom (MvPolynomial.X s)) ^ (e s))
        (∑ s ∈ e.support, e s * w0 s) := by
      refine MvPolynomial.IsWeightedHomogeneous.prod e.support
        (fun s => (sliceAtIHom (MvPolynomial.X s)) ^ (e s))
        (fun s => e s * w0 s) fun s _ => ?_
      have hs_hom : MvPolynomial.IsWeightedHomogeneous w1 (sliceAtIHom (MvPolynomial.X s)) (w0 s) := by
        rcases s with j | j
        · fin_cases j
          · simpa [sliceAtIHom, w0, w1, Poly.z] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ w1 (Sum.inl (0 : Fin 1)))
          · simpa [sliceAtIHom, w0, w1] using (MvPolynomial.isWeightedHomogeneous_C w1 Complex.I)
        · fin_cases j
          · simpa [sliceAtIHom, w0, w1, Poly.zbar] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ w1 (Sum.inr (0 : Fin 1)))
          · simpa [sliceAtIHom, w0, w1] using
              (MvPolynomial.isWeightedHomogeneous_C w1 (conj Complex.I))
      simpa [smul_eq_mul, Nat.mul_comm] using hs_hom.pow (e s)
    have hsum_w : (∑ s ∈ e.support, e s * w0 s) = Finsupp.weight w0 e := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => by simp [smul_eq_mul]
    rw [hsum_w, hw_e] at hprod_hom
    simpa [map_pow] using hprod_hom
  rw [Poly.isHomog_iff]
  intro α β hzc
  have hw := hhom hzc
  have hw_eq : Finsupp.weight w1 (Poly.biIdx α β) = α 0 + β 0 := by
    rw [Standard.Psh.fins_weight_biIdx_nat (fun _ => 1) α β]
    simp [Standard.Psh.natWt]
  rw [hw_eq] at hw
  simp only [wt, Fin.sum_univ_one, mul_one]
  exact_mod_cast hw

private theorem shiftPoly_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (c : ℂ) (p : Poly ι) :
    Poly.shiftPoly a (c • p) = c • Poly.shiftPoly a p := by
  unfold Poly.shiftPoly
  exact map_smul _ _ _

private theorem shiftPoly_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (p : Poly ι) (n : ℕ) :
    Poly.shiftPoly a (p ^ n) = (Poly.shiftPoly a p) ^ n := by
  induction n with
  | zero =>
    change MvPolynomial.aeval _ 1 = 1
    simp
  | succ n ih => rw [pow_succ, Poly.shiftPoly_mul, ih, pow_succ]

private theorem poly_coeff_add {ι : Type*} (A B : Poly ι) (d : ι ⊕ ι →₀ ℕ) :
    (A + B).coeff d = A.coeff d + B.coeff d := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem shiftPoly_shiftPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℂ) (p : Poly ι) :
    Poly.shiftPoly a (Poly.shiftPoly b p) = Poly.shiftPoly (a + b) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp =>
    have hvar : Poly.shiftPoly a (Poly.shiftPoly b (MvPolynomial.X s)) =
        Poly.shiftPoly (a + b) (MvPolynomial.X s) := by
      rcases s with j | j
      · change Poly.shiftPoly a (Poly.shiftPoly b (Poly.z j)) = Poly.shiftPoly (a + b) (Poly.z j)
        simp [Poly.shiftPoly_z, map_add, add_assoc]
      · change Poly.shiftPoly a (Poly.shiftPoly b (Poly.zbar j)) = Poly.shiftPoly (a + b) (Poly.zbar j)
        simp [Poly.shiftPoly_zbar, map_add, add_assoc]
    rw [Poly.shiftPoly_mul, Poly.shiftPoly_mul, Poly.shiftPoly_mul, hp, hvar]

private theorem shiftPoly_coord1_add (a b : ℂ) (p : Poly (Fin 2)) :
    Poly.shiftPoly (Pi.single (1 : Fin 2) a) (Poly.shiftPoly (Pi.single (1 : Fin 2) b) p) =
      Poly.shiftPoly (Pi.single (1 : Fin 2) (a + b)) p := by
  rw [shiftPoly_shiftPoly, Pi.single_add]

private noncomputable def scale1PolyHom (t : ℝ) : Poly (Fin 2) →ₐ[ℂ] Poly (Fin 2) :=
  MvPolynomial.aeval
    (Sum.elim
      (fun j : Fin 2 => if j = 0 then Poly.z 0 else (t : ℂ) • Poly.z 1)
      (fun j : Fin 2 => if j = 0 then Poly.zbar 0 else (t : ℂ) • Poly.zbar 1))

private theorem zcoeff_scale1PolyHom (t : ℝ) (p : Poly (Fin 2)) (α β : Fin 2 → ℕ) :
    Poly.zcoeff (scale1PolyHom t p) α β = (t : ℂ) ^ (α 1 + β 1) * Poly.zcoeff p α β := by
  classical
  have hmon : ∀ e : Fin 2 ⊕ Fin 2 →₀ ℕ,
      scale1PolyHom t (MvPolynomial.monomial e (1 : ℂ)) =
        (t : ℂ) ^ (e (Sum.inl 1) + e (Sum.inr 1)) • MvPolynomial.monomial e (1 : ℂ) := by
    intro e
    change MvPolynomial.aeval _ (MvPolynomial.monomial e (1 : ℂ)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
      Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow]
    have hprod_mon : (Poly.z 0) ^ e (Sum.inl 0) * (Poly.z 1) ^ e (Sum.inl 1) *
        ((Poly.zbar 0) ^ e (Sum.inr 0) * (Poly.zbar 1) ^ e (Sum.inr 1)) =
        MvPolynomial.monomial e (1 : ℂ) := by
      rw [MvPolynomial.monic_monomial_eq e, Finsupp.prod_fintype _ _ (by simp),
        Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
      rfl
    calc (Poly.z 0) ^ e (Sum.inl 0) * (MvPolynomial.C ((t : ℂ) ^ e (Sum.inl 1)) * (Poly.z 1) ^ e (Sum.inl 1)) *
          ((Poly.zbar 0) ^ e (Sum.inr 0) * (MvPolynomial.C ((t : ℂ) ^ e (Sum.inr 1)) * (Poly.zbar 1) ^ e (Sum.inr 1)))
        = MvPolynomial.C ((t : ℂ) ^ (e (Sum.inl 1) + e (Sum.inr 1))) *
            ((Poly.z 0) ^ e (Sum.inl 0) * (Poly.z 1) ^ e (Sum.inl 1) *
              ((Poly.zbar 0) ^ e (Sum.inr 0) * (Poly.zbar 1) ^ e (Sum.inr 1))) := by
            rw [pow_add, map_mul]
            ring
      _ = MvPolynomial.C ((t : ℂ) ^ (e (Sum.inl 1) + e (Sum.inr 1))) * MvPolynomial.monomial e (1 : ℂ) := by
            rw [hprod_mon]
  conv_lhs => rw [Poly.zcoeff, p.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hsum : ∀ e ∈ p.support,
      (scale1PolyHom t (MvPolynomial.monomial e (p.coeff e))).coeff (Poly.biIdx α β) =
        (t : ℂ) ^ (α 1 + β 1) * (MvPolynomial.monomial e (p.coeff e)).coeff (Poly.biIdx α β) := by
    intro e _
    have hsmul : MvPolynomial.monomial e (p.coeff e) =
        p.coeff e • MvPolynomial.monomial e (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    conv_lhs =>
      rw [hsmul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, hmon e, MvPolynomial.coeff_smul,
        smul_eq_mul]
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with he
    · subst he
      rw [Poly.biIdx_inl, Poly.biIdx_inr]
      ring
    · rw [mul_zero, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, ← MvPolynomial.coeff_sum, ← p.as_sum, Poly.zcoeff]

private theorem scale1PolyHom_of_homog (t : ℝ) (k : ℕ) (p : Poly (Fin 2))
    (hp : ∀ α β : Fin 2 → ℕ, Poly.zcoeff p α β ≠ 0 → α 1 + β 1 = k) :
    scale1PolyHom t p = (t : ℂ) ^ k • p := by
  apply Poly.ext_coeff
  intro α β
  rw [zcoeff_scale1PolyHom, Poly.zcoeff_smul]
  by_cases hc : Poly.zcoeff p α β = 0
  · simp [hc]
  · rw [hp α β hc]

private theorem shiftPoly_scale1PolyHom_var (c : ℂ) (t : ℝ) (s : Fin 2 ⊕ Fin 2) :
    Poly.shiftPoly (Pi.single (1 : Fin 2) c) (scale1PolyHom t (MvPolynomial.X s)) =
      scale1PolyHom t (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * c)) (MvPolynomial.X s)) := by
  rcases s with j | j
  · fin_cases j
    · change Poly.shiftPoly (Pi.single (1 : Fin 2) c) (scale1PolyHom t (Poly.z 0)) =
        scale1PolyHom t (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * c)) (Poly.z 0))
      have hz0 : scale1PolyHom t (Poly.z 0) = Poly.z 0 := by
        change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl (0 : Fin 2))) = _
        simp
      simp only [hz0, Poly.shiftPoly_z, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_zero, add_zero]
    · change Poly.shiftPoly (Pi.single (1 : Fin 2) c) (scale1PolyHom t (Poly.z 1)) =
        scale1PolyHom t (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * c)) (Poly.z 1))
      have hz1 : scale1PolyHom t (Poly.z 1) = (t : ℂ) • Poly.z 1 := by
        change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl (1 : Fin 2))) = _
        simp
      have hC : scale1PolyHom t (MvPolynomial.C ((t : ℂ) * c)) = MvPolynomial.C ((t : ℂ) * c) := by
        simp [scale1PolyHom]
      rw [hz1, Poly.shiftPoly_z, Pi.single_eq_same, shiftPoly_smul, Poly.shiftPoly_z,
        Pi.single_eq_same, smul_add, map_add, hz1, hC]
      simp only [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul]
  · fin_cases j
    · change Poly.shiftPoly (Pi.single (1 : Fin 2) c) (scale1PolyHom t (Poly.zbar 0)) =
        scale1PolyHom t (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * c)) (Poly.zbar 0))
      have hzb0 : scale1PolyHom t (Poly.zbar 0) = Poly.zbar 0 := by
        change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr (0 : Fin 2))) = _
        simp
      simp only [hzb0, Poly.shiftPoly_zbar, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_zero, add_zero]
    · change Poly.shiftPoly (Pi.single (1 : Fin 2) c) (scale1PolyHom t (Poly.zbar 1)) =
        scale1PolyHom t (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * c)) (Poly.zbar 1))
      have hzb1 : scale1PolyHom t (Poly.zbar 1) = (t : ℂ) • Poly.zbar 1 := by
        change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr (1 : Fin 2))) = _
        simp
      have hC : scale1PolyHom t (MvPolynomial.C (conj ((t : ℂ) * c))) =
          MvPolynomial.C (conj ((t : ℂ) * c)) := by
        simp [scale1PolyHom]
      have hconj_t : conj ((t : ℂ) * c) = (t : ℂ) * conj c := by simp
      rw [hzb1, Poly.shiftPoly_zbar, Pi.single_eq_same, shiftPoly_smul, Poly.shiftPoly_zbar,
        Pi.single_eq_same, smul_add, map_add, hzb1, hC, hconj_t]
      simp only [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul]

private theorem shiftPoly_scale1PolyHom (c : ℂ) (t : ℝ) (p : Poly (Fin 2)) :
    Poly.shiftPoly (Pi.single (1 : Fin 2) c) (scale1PolyHom t p) =
      scale1PolyHom t (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * c)) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [scale1PolyHom]
  | add p q hp hq =>
    simp only [map_add, Poly.shiftPoly_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p s hp =>
    rw [map_mul, Poly.shiftPoly_mul, Poly.shiftPoly_mul, map_mul, hp,
      shiftPoly_scale1PolyHom_var]

private theorem zcoeff_shiftPoly_coord1_homog_scale (c : ℂ) (t : ℝ) (ht : t ≠ 0) (k : ℕ)
    (p : Poly (Fin 2)) (hp : ∀ α β : Fin 2 → ℕ, Poly.zcoeff p α β ≠ 0 → α 1 + β 1 = k)
    (α β : Fin 2 → ℕ) (hjk : α 1 + β 1 ≤ k) :
    Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * c)) p) α β =
      (t : ℂ) ^ (k - (α 1 + β 1)) * Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) c) p) α β := by
  have h1 : (t : ℂ) ^ k * Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) c) p) α β =
      (t : ℂ) ^ (α 1 + β 1) *
        Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * c)) p) α β := by
    rw [← zcoeff_scale1PolyHom t _ α β, ← shiftPoly_scale1PolyHom c t p,
      scale1PolyHom_of_homog t k p hp, shiftPoly_smul, Poly.zcoeff_smul]
  have hsub : k = (α 1 + β 1) + (k - (α 1 + β 1)) := (Nat.add_sub_cancel' hjk).symm
  conv_lhs at h1 => rw [hsub, pow_add, mul_assoc]
  have htn : (t : ℂ) ^ (α 1 + β 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)
  exact (mul_left_cancel₀ htn h1).symm

private theorem shiftPoly_coord1_homog_top_and_above (c : ℂ) (l : ℕ) (p : Poly (Fin 2))
    (hp : ∀ α β : Fin 2 → ℕ, Poly.zcoeff p α β ≠ 0 → α 1 + β 1 = l) :
    (∀ α β : Fin 2 → ℕ, l < α 1 + β 1 →
      Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) c) p) α β = 0) ∧
    (∀ α β : Fin 2 → ℕ, α 1 + β 1 = l →
      Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) c) p) α β = Poly.zcoeff p α β) := by
  classical
  let w1 : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (Pi.single 1 1) (Pi.single 1 1)
  have hdecomp : ∀ e ∈ p.support,
      ∃ E : Poly (Fin 2),
        (∀ d, E.coeff d ≠ 0 → Finsupp.weight w1 d < l) ∧
        Poly.shiftPoly (Pi.single (1 : Fin 2) c) (MvPolynomial.monomial e (p.coeff e)) =
          MvPolynomial.monomial e (p.coeff e) + E := by
    intro e he
    let α₀ : Fin 2 → ℕ := fun j => e (Sum.inl j)
    let β₀ : Fin 2 → ℕ := fun j => e (Sum.inr j)
    have hzc : Poly.zcoeff p α₀ β₀ ≠ 0 := by
      rw [Poly.zcoeff, Poly.biIdx_surj e]
      exact MvPolynomial.mem_support_iff.mp he
    have hl_e : α₀ 1 + β₀ 1 = l := hp α₀ β₀ hzc
    let a : ℕ := e (Sum.inl 1)
    let b : ℕ := e (Sum.inr 1)
    let base : Poly (Fin 2) :=
      MvPolynomial.C (p.coeff e) * (Poly.z 0) ^ (e (Sum.inl 0)) * (Poly.zbar 0) ^ (e (Sum.inr 0))
    have hbase_w : MvPolynomial.IsWeightedHomogeneous w1 base 0 := by
      have hz0 : MvPolynomial.IsWeightedHomogeneous w1 ((Poly.z 0) ^ (e (Sum.inl 0))) 0 := by
        simpa [w1, Poly.z] using (MvPolynomial.isWeightedHomogeneous_X ℂ w1 (Sum.inl (0 : Fin 2))).pow _
      have hzb0 : MvPolynomial.IsWeightedHomogeneous w1 ((Poly.zbar 0) ^ (e (Sum.inr 0))) 0 := by
        simpa [w1, Poly.zbar] using (MvPolynomial.isWeightedHomogeneous_X ℂ w1 (Sum.inr (0 : Fin 2))).pow _
      simpa [base] using ((hz0.C_mul (p.coeff e)).mul hzb0)
    have hmon_factor : MvPolynomial.monomial e (p.coeff e) =
        base * (Poly.z 1) ^ a * (Poly.zbar 1) ^ b := by
      rw [← mul_one (p.coeff e), ← MvPolynomial.C_mul_monomial, MvPolynomial.monic_monomial_eq e,
        Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type,
        Fin.prod_univ_two, Fin.prod_univ_two]
      dsimp only [base, a, b, Poly.z, Poly.zbar]
      ring
    have hshift_mon : Poly.shiftPoly (Pi.single (1 : Fin 2) c) (MvPolynomial.monomial e (p.coeff e)) =
        base * (Poly.z 1 + MvPolynomial.C c) ^ a * (Poly.zbar 1 + MvPolynomial.C (conj c)) ^ b := by
      have hshift_base : Poly.shiftPoly (Pi.single (1 : Fin 2) c) base = base := by
        dsimp only [base]
        simp only [Poly.shiftPoly_mul, Poly.shiftPoly_C, shiftPoly_pow,
          Poly.shiftPoly_z, Poly.shiftPoly_zbar,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, add_zero]
      rw [hmon_factor, Poly.shiftPoly_mul, Poly.shiftPoly_mul, hshift_base,
        shiftPoly_pow, shiftPoly_pow, Poly.shiftPoly_z, Poly.shiftPoly_zbar, Pi.single_eq_same]
    have hpow_split : ∀ (X : Poly (Fin 2)) (hX : MvPolynomial.IsWeightedHomogeneous w1 X 1)
        (v : ℂ) (n : ℕ), ∃ R : Poly (Fin 2),
          (∀ d, R.coeff d ≠ 0 → Finsupp.weight w1 d < n) ∧ (X + MvPolynomial.C v) ^ n = X ^ n + R := by
      intro X hX v n
      induction n with
      | zero => exact ⟨0, fun d hd => by simp at hd, by simp⟩
      | succ n ih =>
        obtain ⟨R, hR_deg, hR_eq⟩ := ih
        let R' : Poly (Fin 2) := X * R + MvPolynomial.C v * (X ^ n + R)
        refine ⟨R', fun d hd => ?_, ?_⟩
        · rw [poly_coeff_add] at hd
          by_cases h1 : (X * R).coeff d = 0
          · rw [h1, zero_add, MvPolynomial.coeff_C_mul] at hd
            have hd2 : (X ^ n + R).coeff d ≠ 0 := right_ne_zero_of_mul hd
            rw [poly_coeff_add] at hd2
            by_cases h2 : (X ^ n).coeff d = 0
            · rw [h2, zero_add] at hd2
              exact Nat.lt_succ_of_lt (hR_deg d hd2)
            · have hXn : MvPolynomial.IsWeightedHomogeneous w1 (X ^ n) n := by
                simpa [smul_eq_mul] using hX.pow n
              rw [hXn h2]
              exact Nat.lt_succ_self n
          · have hX_mem : ∃ d₁ d₂, d₁ + d₂ = d ∧ X.coeff d₁ ≠ 0 ∧ R.coeff d₂ ≠ 0 := by
              rw [MvPolynomial.coeff_mul] at h1
              obtain ⟨⟨d₁, d₂⟩, hd_sum, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
              exact ⟨d₁, d₂, by simpa using hd_sum, left_ne_zero_of_mul hd_ne, right_ne_zero_of_mul hd_ne⟩
            obtain ⟨d₁, d₂, hsum, hd₁, hd₂⟩ := hX_mem
            rw [← hsum, map_add, hX hd₁]
            have hlt := hR_deg d₂ hd₂
            omega
        · rw [pow_succ', hR_eq]
          dsimp only [R']
          ring
    obtain ⟨R₁, hR1_deg, hR1_eq⟩ :=
      hpow_split (Poly.z 1) (by simpa [w1, Poly.z] using MvPolynomial.isWeightedHomogeneous_X ℂ w1 (Sum.inl (1 : Fin 2))) c a
    obtain ⟨R₂, hR2_deg, hR2_eq⟩ :=
      hpow_split (Poly.zbar 1) (by simpa [w1, Poly.zbar] using MvPolynomial.isWeightedHomogeneous_X ℂ w1 (Sum.inr (1 : Fin 2))) (conj c) b
    let E : Poly (Fin 2) :=
      base * ((Poly.z 1) ^ a * R₂ + R₁ * (Poly.zbar 1) ^ b + R₁ * R₂)
    refine ⟨E, fun d hd => ?_, ?_⟩
    · have hmul_deg : ∀ {A B : Poly (Fin 2)} {n₁ n₂ : ℕ},
          (∀ x, A.coeff x ≠ 0 → Finsupp.weight w1 x ≤ n₁) →
          (∀ y, B.coeff y ≠ 0 → Finsupp.weight w1 y < n₂) →
          ∀ x, (A * B).coeff x ≠ 0 → Finsupp.weight w1 x < n₁ + n₂ := by
        intro A B n₁ n₂ hA hB x hx
        rw [MvPolynomial.coeff_mul] at hx
        obtain ⟨⟨d₁, d₂⟩, hsum, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        have hdsum : d₁ + d₂ = x := by simpa using hsum
        rw [← hdsum, map_add]
        have h1 := hA d₁ (left_ne_zero_of_mul hne)
        have h2 := hB d₂ (right_ne_zero_of_mul hne)
        omega
      have hmul_deg_left : ∀ {A B : Poly (Fin 2)} {n₁ n₂ : ℕ},
          (∀ x, A.coeff x ≠ 0 → Finsupp.weight w1 x < n₁) →
          (∀ y, B.coeff y ≠ 0 → Finsupp.weight w1 y ≤ n₂) →
          ∀ x, (A * B).coeff x ≠ 0 → Finsupp.weight w1 x < n₁ + n₂ := by
        intro A B n₁ n₂ hA hB x hx
        rw [mul_comm] at hx
        have := hmul_deg hB hA x hx
        omega
      have hbase_deg : ∀ x, base.coeff x ≠ 0 → Finsupp.weight w1 x ≤ 0 := fun x hx =>
        le_of_eq (hbase_w hx)
      have hza_deg : ∀ x, ((Poly.z 1) ^ a).coeff x ≠ 0 → Finsupp.weight w1 x ≤ a := by
        intro x hx
        have hhom_za : MvPolynomial.IsWeightedHomogeneous w1 ((Poly.z 1) ^ a) a := by
          simpa [w1, Poly.z] using (MvPolynomial.isWeightedHomogeneous_X ℂ w1 (Sum.inl (1 : Fin 2))).pow a
        exact le_of_eq (hhom_za hx)
      have hzbb_deg : ∀ x, ((Poly.zbar 1) ^ b).coeff x ≠ 0 → Finsupp.weight w1 x ≤ b := by
        intro x hx
        have hhom_zbb : MvPolynomial.IsWeightedHomogeneous w1 ((Poly.zbar 1) ^ b) b := by
          simpa [w1, Poly.zbar] using (MvPolynomial.isWeightedHomogeneous_X ℂ w1 (Sum.inr (1 : Fin 2))).pow b
        exact le_of_eq (hhom_zbb hx)
      have hmid : ∀ x, ((Poly.z 1) ^ a * R₂ + R₁ * (Poly.zbar 1) ^ b + R₁ * R₂).coeff x ≠ 0 →
          Finsupp.weight w1 x < l := by
        intro x hx
        by_cases h12 : ((Poly.z 1) ^ a * R₂ + R₁ * (Poly.zbar 1) ^ b).coeff x = 0
        · rw [poly_coeff_add, h12, zero_add] at hx
          have := hmul_deg (fun y hy => le_of_lt (hR1_deg y hy)) hR2_deg x hx
          have : a + b = l := hl_e
          omega
        · rw [poly_coeff_add] at h12
          by_cases h1 : ((Poly.z 1) ^ a * R₂).coeff x = 0
          · rw [h1, zero_add] at h12
            have := hmul_deg_left hR1_deg hzbb_deg x h12
            have : a + b = l := hl_e
            omega
          · have := hmul_deg hza_deg hR2_deg x h1
            have : a + b = l := hl_e
            omega
      simpa only [zero_add] using hmul_deg hbase_deg hmid d hd
    · rw [hshift_mon, hR1_eq, hR2_eq, hmon_factor]
      dsimp only [E]
      ring
  have hdiff : ∀ α β : Fin 2 → ℕ, l ≤ α 1 + β 1 →
      Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) c) p - p) α β = 0 := by
    intro α β hle
    have hsum_eq : Poly.shiftPoly (Pi.single (1 : Fin 2) c) p - p =
        ∑ e ∈ p.support,
          (Poly.shiftPoly (Pi.single (1 : Fin 2) c) (MvPolynomial.monomial e (p.coeff e)) -
            MvPolynomial.monomial e (p.coeff e)) := by
      conv_lhs => rw [p.as_sum]
      have hshift_sum : Poly.shiftPoly (Pi.single (1 : Fin 2) c)
          (∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e)) =
          ∑ e ∈ p.support, Poly.shiftPoly (Pi.single (1 : Fin 2) c) (MvPolynomial.monomial e (p.coeff e)) := by
        clear hdecomp
        induction p.support using Finset.induction_on with
        | empty => simp
        | insert x S hx ih => simp [Finset.sum_insert hx, ih]
      rw [hshift_sum, Finset.sum_sub_distrib]
    rw [Poly.zcoeff, hsum_eq, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro e he
    obtain ⟨E, hE_deg, hE_eq⟩ := hdecomp e he
    rw [hE_eq, add_sub_cancel_left]
    by_contra hne
    have hlt := hE_deg (Poly.biIdx α β) hne
    rw [Standard.Psh.fins_weight_biIdx_nat (Pi.single 1 1) α β, Standard.Psh.natWt_single] at hlt
    omega
  refine ⟨fun α β hgt => ?_, fun α β heq => ?_⟩
  · have h0 := hdiff α β hgt.le
    rw [Poly.zcoeff_sub] at h0
    have hp0 : Poly.zcoeff p α β = 0 := by
      by_contra hne
      have := hp α β hne
      omega
    rwa [hp0, sub_zero] at h0
  · have h0 := hdiff α β heq.ge
    rw [Poly.zcoeff_sub] at h0
    exact sub_eq_zero.mp h0

/-- [c84:aux:W3-scaling] For positive rational weights `Λ̄ = (λ_1, …, λ_ν, λ̄, …, λ̄) ∈ ℚ_{>0}^{μ-1}` strictly dominated on tail coordinates `k > ν` by positive rational weights `λ_k > λ̄`, no real polynomial `R_1` on `ℂ^{μ-1} × ℂ` satisfies properties `(i)`–`(iv)` of Proposition `c84:aux:W3-R1`. -/
theorem scalingContradiction {μ ν : ℕ}
    (lam : Fin (μ - 1) → ℚ) (barLam : ℚ)
    (hlam_pos : ∀ k : Fin (μ - 1), 0 < lam k)
    (hbar_pos : 0 < barLam)
    (hlt : ∀ k : Fin (μ - 1), ν ≤ k.val → barLam < lam k) :
    let barRecip : Fin (μ - 1) → ℝ := fun k =>
      if k.val < ν then ((lam k : ℝ))⁻¹ else ((barLam : ℝ))⁻¹
    ¬ ∃ R₁ : Cn (μ - 1) × Cn 1 → ℝ,
      (∃ P : Poly (Fin (μ - 1) ⊕ Fin 1), cplx R₁ = Poly.toFnParam P) ∧
      IsPshParam R₁ ∧
      (∀ θ : Cn 1, cplx (paramSlice R₁ θ) ∈ HclassFn barRecip 1) ∧
      (∀ θ : Cn 1, (θ 0).im = 0 → W4.IsTailFree ν (paramSlice R₁ θ)) ∧
      (¬ ∀ θ : Cn 1, W4.IsTailFree ν (paramSlice R₁ θ)) := by
  intro barRecip
  rintro ⟨R₁, ⟨P, hP_fn⟩, hR1_psh, hR1_hom, hR1_tf_real, hR1_not_tf⟩
  have hν_lt : ν < μ - 1 := by
    by_contra hle
    exact hR1_not_tf fun θ => W4.isTailFree_of_ge (not_lt.mp hle) (paramSlice R₁ θ)
  let R₁' : Cn (μ - 1) × Cn 1 → ℝ := fun x => R₁ (W4.headProj ν x.1, x.2)
  let R₁'' : Cn (μ - 1) × Cn 1 → ℝ := fun x => R₁ x - R₁' x
  let P' : Poly (Fin (μ - 1) ⊕ Fin 1) := headPolyHom ν P
  let P'' : Poly (Fin (μ - 1) ⊕ Fin 1) := P - P'
  -- Step 1: Choose N, N_k and decompose R₁ = R₁' + R₁''.
  have step1 : ∃ (N : ℕ) (Nk : Fin (μ - 1) → ℕ),
      0 < N ∧
      (∀ k : Fin (μ - 1), 0 < Nk k ∧ (Nk k : ℝ) * (lam k : ℝ) = (N : ℝ)) ∧
      cplx R₁' = Poly.toFnParam P' ∧
      cplx R₁'' = Poly.toFnParam P'' ∧
      (∀ α β γ δ, Poly.zcoeffParam P' α β γ δ ≠ 0 →
        wt barRecip α β = 1 ∧ ∀ k : Fin (μ - 1), ν ≤ k.val → α k = 0 ∧ β k = 0) ∧
      (∀ α β γ δ, Poly.zcoeffParam P'' α β γ δ ≠ 0 →
        wt barRecip α β = 1 ∧ ∃ k : Fin (μ - 1), ν ≤ k.val ∧ (α k ≠ 0 ∨ β k ≠ 0)) ∧
      (∀ (u : Cn (μ - 1)) (θ : Cn 1), (θ 0).im = 0 → R₁'' (u, θ) = 0) ∧
      (∃ (a : Cn (μ - 1)) (θ₀ : Cn 1), R₁'' (a, θ₀) ≠ 0) := by
    let N : ℕ := ∏ k : Fin (μ - 1), (lam k).num.natAbs
    let Nk : Fin (μ - 1) → ℕ := fun k => (N / (lam k).num.natAbs) * (lam k).den
    have hnum_pos : ∀ k : Fin (μ - 1), 0 < (lam k).num.natAbs := fun k =>
      Int.natAbs_pos.mpr (Rat.num_pos.mpr (hlam_pos k)).ne'
    have hN_pos : 0 < N := Finset.prod_pos fun k _ => hnum_pos k
    have hNk_prop : ∀ k : Fin (μ - 1), 0 < Nk k ∧ (Nk k : ℝ) * (lam k : ℝ) = (N : ℝ) := by
      intro k
      have hdvd : (lam k).num.natAbs ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
      have hdiv_pos : 0 < N / (lam k).num.natAbs :=
        Nat.div_pos (Nat.le_of_dvd hN_pos hdvd) (hnum_pos k)
      have hpos : 0 < Nk k := Nat.mul_pos hdiv_pos (lam k).pos
      have hrat : ((Nk k : ℚ) * lam k) = (N : ℚ) := by
        have hnum_int : ((lam k).num.natAbs : ℤ) = (lam k).num :=
          Int.natAbs_of_nonneg (Rat.num_pos.mpr (hlam_pos k)).le
        have hnum_eq : ((lam k).num.natAbs : ℚ) = ((lam k).num : ℚ) := by
          rw [← Int.cast_natCast, hnum_int]
        have hden_ne : ((lam k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lam k).den_nz
        have hq : lam k = ((lam k).num : ℚ) / ((lam k).den : ℚ) := (Rat.num_div_den (lam k)).symm
        calc ((Nk k : ℚ) * lam k)
            = (Nk k : ℚ) * (((lam k).num : ℚ) / ((lam k).den : ℚ)) :=
                congrArg ((Nk k : ℚ) * ·) hq
          _ = ((N / (lam k).num.natAbs : ℕ) : ℚ) * ((lam k).den : ℚ) *
                (((lam k).num : ℚ) / ((lam k).den : ℚ)) := by
                  dsimp only [Nk]
                  push_cast
                  ring
          _ = ((N / (lam k).num.natAbs : ℕ) : ℚ) * ((lam k).num : ℚ) := by
                rw [mul_assoc, mul_div_cancel₀ _ hden_ne]
          _ = ((N / (lam k).num.natAbs : ℕ) : ℚ) * ((lam k).num.natAbs : ℚ) := by
                rw [hnum_eq]
          _ = (N : ℚ) := by
                exact_mod_cast Nat.div_mul_cancel hdvd
      refine ⟨hpos, ?_⟩
      exact_mod_cast hrat
    have hR1'_poly : cplx R₁' = Poly.toFnParam P' := by
      funext ⟨u, θ⟩
      have h1 := congrFun hP_fn (W4.headProj ν u, θ)
      simpa [R₁', P', cplx] using h1.trans (toFnParam_headPolyHom ν P u θ).symm
    have hR1''_poly : cplx R₁'' = Poly.toFnParam P'' := by
      funext x
      have h1 := congrFun hP_fn x
      have h2 := congrFun hR1'_poly x
      simp only [R₁'', P'', cplx, Complex.ofReal_sub] at h1 h2 ⊢
      rw [h1, h2]
      simp [Poly.toFnParam, Poly.zeval]
    have hP_hom : ∀ α β γ δ, Poly.zcoeffParam P α β γ δ ≠ 0 → wt barRecip α β = 1 := by
      intro α β γ δ hne
      by_contra hwt
      apply hne
      refine Cited.polyCoeff_zcoeffParam_eq_zero_of_slice_eqOn_zero
        isOpen_univ Set.univ_nonempty (fun θ _ => ?_) γ δ
      obtain ⟨q, hq_hom, hq_fn⟩ := hR1_hom θ
      have hslice_eq : Poly.slice P θ = q := by
        apply Poly.toFn_injective
        rw [Poly.toFn_slice, ← hq_fn]
        funext z
        exact (congrFun hP_fn (z, θ)).symm
      rw [hslice_eq]
      by_contra hq_ne
      exact hwt ((mem_Hclass_iff.mp hq_hom) α β hq_ne)
    have hP'_supp : ∀ α β γ δ, Poly.zcoeffParam P' α β γ δ ≠ 0 →
        wt barRecip α β = 1 ∧ ∀ k : Fin (μ - 1), ν ≤ k.val → α k = 0 ∧ β k = 0 := by
      intro α β γ δ hne
      have hzc := zcoeffParam_headPolyHom ν P α β γ δ
      change Poly.zcoeffParam P' α β γ δ = _ at hzc
      rw [hzc] at hne
      split_ifs at hne with hhead
      · exact ⟨hP_hom α β γ δ hne, hhead⟩
      · exact absurd rfl hne
    have hP''_supp : ∀ α β γ δ, Poly.zcoeffParam P'' α β γ δ ≠ 0 →
        wt barRecip α β = 1 ∧ ∃ k : Fin (μ - 1), ν ≤ k.val ∧ (α k ≠ 0 ∨ β k ≠ 0) := by
      intro α β γ δ hne
      have hsub : Poly.zcoeffParam P'' α β γ δ =
          Poly.zcoeffParam P α β γ δ - Poly.zcoeffParam P' α β γ δ := by
        simp [P'', P', Poly.zcoeffParam, Poly.zcoeff]
      rw [hsub, zcoeffParam_headPolyHom ν P α β γ δ] at hne
      split_ifs at hne with hhead
      · simp at hne
      · rw [sub_zero] at hne
        obtain ⟨k, hk⟩ := not_forall.mp hhead
        obtain ⟨hk_ge, hnot⟩ := not_imp.mp hk
        refine ⟨hP_hom α β γ δ hne, k, hk_ge, ?_⟩
        by_cases ha : α k = 0
        · exact Or.inr fun hb => hnot ⟨ha, hb⟩
        · exact Or.inl ha
    have hR1''_real : ∀ (u : Cn (μ - 1)) (θ : Cn 1), (θ 0).im = 0 → R₁'' (u, θ) = 0 := by
      intro u θ hθ
      have htf := hR1_tf_real θ hθ u
      simp only [R₁'', R₁'] at htf ⊢
      linarith
    have hR1''_ne : ∃ (a : Cn (μ - 1)) (θ₀ : Cn 1), R₁'' (a, θ₀) ≠ 0 := by
      have hnot := hR1_not_tf
      simp only [W4.IsTailFree] at hnot
      push Not at hnot
      obtain ⟨θ₀, a, hne⟩ := hnot
      exact ⟨a, θ₀, sub_ne_zero.mpr hne⟩
    exact ⟨N, Nk, hN_pos, hNk_prop, hR1'_poly, hR1''_poly, hP'_supp, hP''_supp, hR1''_real,
      hR1''_ne⟩
  rcases step1 with ⟨N, Nk, hN_pos, hNk, hR1'_poly, hR1''_poly, hP'_supp, hP''_supp, hR1''_real,
    hR1''_ne⟩
  -- Step 2: Monomial degree bounds after pullback along γ_a(ζ).
  have step2 : ∀ a : Cn (μ - 1),
      let P_tot : Poly (Fin 2) := pullGammaHom a Nk P
      let P'_pull : Poly (Fin 2) := pullGammaHom a Nk P'
      let P''_pull : Poly (Fin 2) := pullGammaHom a Nk P''
      let r_tot : Cn 2 → ℝ := fun z => R₁ (gammaCurve a Nk (z 0), Cn.mk fun _ => z 1)
      let r' : Cn 2 → ℝ := fun z => R₁' (gammaCurve a Nk (z 0), Cn.mk fun _ => z 1)
      let r'' : Cn 2 → ℝ := fun z => R₁'' (gammaCurve a Nk (z 0), Cn.mk fun _ => z 1)
      P_tot = P'_pull + P''_pull ∧
      cplx r_tot = Poly.toFn P_tot ∧
      cplx r' = Poly.toFn P'_pull ∧
      cplx r'' = Poly.toFn P''_pull ∧
      IsPshOn Set.univ r_tot ∧
      (∀ α β : Fin 2 → ℕ, Poly.zcoeff P'_pull α β ≠ 0 → α 0 + β 0 = N) ∧
      (∀ α β : Fin 2 → ℕ, Poly.zcoeff P''_pull α β ≠ 0 → 1 ≤ α 0 + β 0 ∧ α 0 + β 0 < N) := by
    intro a
    dsimp only
    have hsplit : pullGammaHom a Nk P = pullGammaHom a Nk P' + pullGammaHom a Nk P'' := by
      rw [← map_add]
      congr 1
      simp [P'']
    have hfn_tot : cplx (fun z : Cn 2 => R₁ (gammaCurve a Nk (z 0), Cn.mk fun _ => z 1)) =
        Poly.toFn (pullGammaHom a Nk P) := by
      funext z
      rw [toFn_pullGammaHom]
      exact congrFun hP_fn _
    have hfn_r' : cplx (fun z : Cn 2 => R₁' (gammaCurve a Nk (z 0), Cn.mk fun _ => z 1)) =
        Poly.toFn (pullGammaHom a Nk P') := by
      funext z
      rw [toFn_pullGammaHom]
      exact congrFun hR1'_poly _
    have hfn_r'' : cplx (fun z : Cn 2 => R₁'' (gammaCurve a Nk (z 0), Cn.mk fun _ => z 1)) =
        Poly.toFn (pullGammaHom a Nk P'') := by
      funext z
      rw [toFn_pullGammaHom]
      exact congrFun hR1''_poly _
    have hpsh_tot :
        IsPshOn Set.univ (fun z : Cn 2 => R₁ (gammaCurve a Nk (z 0), Cn.mk fun _ => z 1)) := by
      let F : Cn 2 → Cn ((μ - 1) + 1) :=
        fun z => paramEquiv (gammaCurve a Nk (z 0), Cn.mk fun _ => z 1)
      have hgamma_diff : Differentiable ℂ (fun z : Cn 2 => gammaCurve a Nk (z 0)) := by
        have heq : (fun z : Cn 2 => gammaCurve a Nk (z 0)) =
            fun z => ∑ k : Fin (μ - 1), (a k * (z 0) ^ Nk k) • (Cn.e k : Cn (μ - 1)) := by
          funext z
          exact Cn.eq_sum_smul_e (gammaCurve a Nk (z 0))
        rw [heq]
        refine Differentiable.fun_sum fun k _ => ?_
        have hproj : Differentiable ℂ (fun z : Cn 2 => z 0) :=
          (EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).differentiable
        exact ((hproj.pow (Nk k)).const_mul (a k)).smul_const (Cn.e k : Cn (μ - 1))
      have hth_diff : Differentiable ℂ (fun z : Cn 2 => (Cn.mk fun _ => z 1 : Cn 1)) := by
        have heq : (fun z : Cn 2 => (Cn.mk fun _ => z 1 : Cn 1)) =
            fun z => (z 1) • (Cn.e (0 : Fin 1) : Cn 1) := by
          funext z
          apply Cn.ext
          intro i
          rw [Subsingleton.elim i 0]
          simp [Cn.e]
        rw [heq]
        exact (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).differentiable.smul_const _
      have hF_diff : Differentiable ℂ F :=
        paramEquiv.differentiable.comp (hgamma_diff.prodMk hth_diff)
      have hcomp :
          (fun z : Cn 2 => R₁ (gammaCurve a Nk (z 0), Cn.mk fun _ => z 1)) =
            (R₁ ∘ paramEquiv.symm) ∘ F := by
        funext z
        simp [F]
      rw [hcomp]
      exact Cited.pshHolomorphicPullback_univ hF_diff hR1_psh
    have hdeg_p' : ∀ α β : Fin 2 → ℕ, Poly.zcoeff (pullGammaHom a Nk P') α β ≠ 0 →
        α 0 + β 0 = N := by
      refine pullGammaHom_deg_prop a Nk P' (fun s => s = N) ?_
      intro α β γ δ hne
      obtain ⟨hwt, hhead⟩ := hP'_supp α β γ δ hne
      have hreal : ((∑ k : Fin (μ - 1), (α k + β k) * Nk k : ℕ) : ℝ) = (N : ℝ) := by
        have hsum : (∑ k : Fin (μ - 1), ((α k : ℝ) + (β k : ℝ)) * (Nk k : ℝ)) =
            (N : ℝ) * wt barRecip α β := by
          rw [wt, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.val < ν
          · have hNk_eq : (Nk k : ℝ) = (N : ℝ) * barRecip k := by
              have hl := (hNk k).2
              have hpos : (lam k : ℝ) ≠ 0 := by exact_mod_cast (hlam_pos k).ne'
              have hinv : (Nk k : ℝ) = (N : ℝ) * ((lam k : ℝ))⁻¹ :=
                (eq_mul_inv_iff_mul_eq₀ hpos).mpr hl
              simpa [barRecip, hk] using hinv
            rw [hNk_eq]
            ring
          · obtain ⟨ha, hb⟩ := hhead k (not_lt.mp hk)
            simp [ha, hb]
        rw [hwt, mul_one] at hsum
        simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] using hsum
      exact Nat.cast_injective hreal
    have hdeg_p'' : ∀ α β : Fin 2 → ℕ, Poly.zcoeff (pullGammaHom a Nk P'') α β ≠ 0 →
        1 ≤ α 0 + β 0 ∧ α 0 + β 0 < N := by
      refine pullGammaHom_deg_prop a Nk P'' (fun s => 1 ≤ s ∧ s < N) ?_
      intro α β γ δ hne
      obtain ⟨hwt, k₀, hk₀, hnz⟩ := hP''_supp α β γ δ hne
      have hge1 : 1 ≤ ∑ k : Fin (μ - 1), (α k + β k) * Nk k := by
        have hpos_ab : 1 ≤ α k₀ + β k₀ := by
          rcases hnz with ha | hb <;> omega
        have hpos_Nk : 1 ≤ Nk k₀ := (hNk k₀).1
        have h1 : 1 ≤ (α k₀ + β k₀) * Nk k₀ := Nat.mul_pos hpos_ab hpos_Nk
        exact h1.trans (Finset.single_le_sum (f := fun k => (α k + β k) * Nk k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀))
      have hltN : ∑ k : Fin (μ - 1), (α k + β k) * Nk k < N := by
        have hreal : ((∑ k : Fin (μ - 1), (α k + β k) * Nk k : ℕ) : ℝ) < (N : ℝ) := by
          have hterm_le : ∀ k ∈ (Finset.univ : Finset (Fin (μ - 1))),
              ((α k : ℝ) + (β k : ℝ)) * (Nk k : ℝ) ≤
                (N : ℝ) * (((α k : ℝ) + (β k : ℝ)) * barRecip k) := by
            intro k _
            have hpos_l : (lam k : ℝ) ≠ 0 := by exact_mod_cast (hlam_pos k).ne'
            have hNk_eq : (Nk k : ℝ) = (N : ℝ) * ((lam k : ℝ))⁻¹ :=
              (eq_mul_inv_iff_mul_eq₀ hpos_l).mpr (hNk k).2
            rw [hNk_eq]
            have hinv_le : ((lam k : ℝ))⁻¹ ≤ barRecip k := by
              by_cases hk : k.val < ν
              · simp [barRecip, hk]
              · simp only [barRecip, hk, ↓reduceIte]
                have hbar_r : (0 : ℝ) < (barLam : ℝ) := by exact_mod_cast hbar_pos
                have hlt_r : (barLam : ℝ) < (lam k : ℝ) := by exact_mod_cast hlt k (not_lt.mp hk)
                exact (inv_lt_inv₀ (hbar_r.trans hlt_r) hbar_r).mpr hlt_r |>.le
            have hnn : 0 ≤ (N : ℝ) * ((α k : ℝ) + (β k : ℝ)) := by positivity
            calc ((α k : ℝ) + (β k : ℝ)) * ((N : ℝ) * ((lam k : ℝ))⁻¹)
                = ((N : ℝ) * ((α k : ℝ) + (β k : ℝ))) * ((lam k : ℝ))⁻¹ := by ring
              _ ≤ ((N : ℝ) * ((α k : ℝ) + (β k : ℝ))) * barRecip k :=
                  mul_le_mul_of_nonneg_left hinv_le hnn
              _ = (N : ℝ) * (((α k : ℝ) + (β k : ℝ)) * barRecip k) := by ring
          have hterm_lt : ∃ k ∈ (Finset.univ : Finset (Fin (μ - 1))),
              ((α k : ℝ) + (β k : ℝ)) * (Nk k : ℝ) <
                (N : ℝ) * (((α k : ℝ) + (β k : ℝ)) * barRecip k) := by
            refine ⟨k₀, Finset.mem_univ k₀, ?_⟩
            have hpos_l0 : (lam k₀ : ℝ) ≠ 0 := by exact_mod_cast (hlam_pos k₀).ne'
            have hNk_eq : (Nk k₀ : ℝ) = (N : ℝ) * ((lam k₀ : ℝ))⁻¹ :=
              (eq_mul_inv_iff_mul_eq₀ hpos_l0).mpr (hNk k₀).2
            rw [hNk_eq]
            have hk₀_not : ¬ k₀.val < ν := not_lt.mpr hk₀
            have hbar_r : (0 : ℝ) < (barLam : ℝ) := by exact_mod_cast hbar_pos
            have hlt_r : (barLam : ℝ) < (lam k₀ : ℝ) := by exact_mod_cast hlt k₀ hk₀
            have hinv_lt : ((lam k₀ : ℝ))⁻¹ < barRecip k₀ := by
              simpa [barRecip, hk₀_not] using inv_lt_inv₀ (hbar_r.trans hlt_r) hbar_r |>.mpr hlt_r
            have hpos_ab : (0 : ℝ) < (α k₀ : ℝ) + (β k₀ : ℝ) := by
              have : 1 ≤ α k₀ + β k₀ := by rcases hnz with ha | hb <;> omega
              exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
            have hpos_N : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
            have hpos_mul : 0 < (N : ℝ) * ((α k₀ : ℝ) + (β k₀ : ℝ)) := mul_pos hpos_N hpos_ab
            calc ((α k₀ : ℝ) + (β k₀ : ℝ)) * ((N : ℝ) * ((lam k₀ : ℝ))⁻¹)
                = ((N : ℝ) * ((α k₀ : ℝ) + (β k₀ : ℝ))) * ((lam k₀ : ℝ))⁻¹ := by ring
              _ < ((N : ℝ) * ((α k₀ : ℝ) + (β k₀ : ℝ))) * barRecip k₀ :=
                  mul_lt_mul_of_pos_left hinv_lt hpos_mul
              _ = (N : ℝ) * (((α k₀ : ℝ) + (β k₀ : ℝ)) * barRecip k₀) := by ring
          have hsum_lt := Finset.sum_lt_sum hterm_le hterm_lt
          rw [← Finset.mul_sum] at hsum_lt
          have hwt' : (∑ i : Fin (μ - 1), ((α i : ℝ) + (β i : ℝ)) * barRecip i) = 1 := hwt
          rw [hwt', mul_one] at hsum_lt
          simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] using hsum_lt
        exact Nat.cast_lt.mp hreal
      exact ⟨hge1, hltN⟩
    exact ⟨hsplit, hfn_tot, hfn_r', hfn_r'', hpsh_tot, hdeg_p', hdeg_p''⟩
  -- Step 3: Choose a with R₁''(γ_a(ζ), θ) ≢ 0 and minimal degree m ∈ [1, N - 1].
  have step3 : ∃ (a : Cn (μ - 1)) (m : ℕ),
      1 ≤ m ∧ m < N ∧
      (∃ α β : Fin 2 → ℕ, Poly.zcoeff (pullGammaHom a Nk P'') α β ≠ 0 ∧ α 0 + β 0 = m) ∧
      (∀ α β : Fin 2 → ℕ, Poly.zcoeff (pullGammaHom a Nk P'') α β ≠ 0 → m ≤ α 0 + β 0) ∧
      (∀ α β : Fin 2 → ℕ, Poly.zcoeff (pullGammaHom a Nk P) α β ≠ 0 → m ≤ α 0 + β 0) := by
    classical
    obtain ⟨a, θ₀, hne⟩ := hR1''_ne
    obtain ⟨hsplit, _, _, hfn_r'', _, hdeg_p', hdeg_p''⟩ := step2 a
    have hgamma1 : gammaCurve a Nk 1 = a := by
      apply Cn.ext
      intro k
      simp [gammaCurve]
    have hth_eq : (Cn.mk fun _ => θ₀ 0 : Cn 1) = θ₀ :=
      Cn.ext fun i => congrArg θ₀ (Subsingleton.elim 0 i)
    have hP''_ne : pullGammaHom a Nk P'' ≠ 0 := by
      intro h0
      have hval := congrFun hfn_r'' (Cn.mk ![1, θ₀ 0])
      rw [h0] at hval
      simp only [Poly.toFn, Poly.zeval, map_zero] at hval
      simp only [cplx, Complex.ofReal_eq_zero, Cn.mk, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hval
      change R₁'' (gammaCurve a Nk 1, Cn.mk fun _ => θ₀ 0) = 0 at hval
      rw [hgamma1, hth_eq] at hval
      exact hne hval
    let S_deg : Finset ℕ :=
      (pullGammaHom a Nk P'').support.image (fun d => d (Sum.inl 0) + d (Sum.inr 0))
    have hS_ne : S_deg.Nonempty :=
      (MvPolynomial.support_nonempty.mpr hP''_ne).image _
    let m : ℕ := S_deg.min' hS_ne
    have hm_mem : m ∈ S_deg := Finset.min'_mem S_deg hS_ne
    obtain ⟨d, hd_mem, hd_deg⟩ := Finset.mem_image.mp hm_mem
    let α₀ : Fin 2 → ℕ := fun i => d (Sum.inl i)
    let β₀ : Fin 2 → ℕ := fun i => d (Sum.inr i)
    have hzc0 : Poly.zcoeff (pullGammaHom a Nk P'') α₀ β₀ ≠ 0 := by
      rw [Poly.zcoeff, Poly.biIdx_surj d]
      exact MvPolynomial.mem_support_iff.mp hd_mem
    have hm_bounds := hdeg_p'' α₀ β₀ hzc0
    have hdeg0 : α₀ 0 + β₀ 0 = m := hd_deg
    rw [hdeg0] at hm_bounds
    have hm_min'' : ∀ α β : Fin 2 → ℕ,
        Poly.zcoeff (pullGammaHom a Nk P'') α β ≠ 0 → m ≤ α 0 + β 0 := by
      intro α β hzc
      have hd' : Poly.biIdx α β ∈ (pullGammaHom a Nk P'').support :=
        MvPolynomial.mem_support_iff.mpr hzc
      have hmem' : α 0 + β 0 ∈ S_deg := Finset.mem_image.mpr
        ⟨Poly.biIdx α β, hd', by simp [Poly.biIdx_inl, Poly.biIdx_inr]⟩
      exact Finset.min'_le S_deg _ hmem'
    have hm_min_tot : ∀ α β : Fin 2 → ℕ,
        Poly.zcoeff (pullGammaHom a Nk P) α β ≠ 0 → m ≤ α 0 + β 0 := by
      intro α β hzc
      rw [hsplit, Poly.zcoeff_add] at hzc
      by_cases h1 : Poly.zcoeff (pullGammaHom a Nk P') α β = 0
      · rw [h1, zero_add] at hzc
        exact hm_min'' α β hzc
      · rw [hdeg_p' α β h1]
        exact hm_bounds.2.le
    exact ⟨a, m, hm_bounds.1, hm_bounds.2, ⟨α₀, β₀, hzc0, hdeg0⟩, hm_min'', hm_min_tot⟩
  rcases step3 with ⟨a, m, hm_ge, hm_lt, hm_witness, hm_min'', hm_min_tot⟩
  -- Step 4: Extract lowest homogeneous component f = Q_m as t → 0⁺.
  let P_tot : Poly (Fin 2) := pullGammaHom a Nk P
  let P_m : Poly (Fin 2) := Standard.Psh.coordHomogPart (0 : Fin 2) m P_tot
  let f : Cn 2 → ℝ := fun z => (Poly.toFn P_m z).re
  have step4 :
      cplx f = Poly.toFn P_m ∧
      IsPshOn Set.univ f ∧
      f ≠ 0 ∧
      P_m ≠ 0 ∧
      (∀ α β : Fin 2 → ℕ, Poly.zcoeff P_m α β ≠ 0 → α 0 + β 0 = m) ∧
      (∀ z : Cn 2, (z 1).im = 0 → f z = 0) := by
    obtain ⟨hsplit, hfn_tot, hfn_r', hfn_r'', hpsh_tot, hdeg_p', _⟩ := step2 a
    obtain ⟨_, hzcoeff_Pm, hf_poly, hf_psh, hf_tend⟩ :=
      Cited.pshLimit_coordHomogPart (0 : Fin 2) m hfn_tot hpsh_tot hm_min_tot
    have hPm_ne : P_m ≠ 0 := by
      obtain ⟨α₀, β₀, hzc'', hdeg0⟩ := hm_witness
      intro h0
      have hz0 : Poly.zcoeff P_m α₀ β₀ = 0 := by rw [h0, Poly.zcoeff_zero]
      rw [hzcoeff_Pm α₀ β₀, ite_eq_left_iff.mpr fun h => absurd hdeg0 h] at hz0
      have hp'0 : Poly.zcoeff (pullGammaHom a Nk P') α₀ β₀ = 0 := by
        by_contra hne'
        have hN := hdeg_p' α₀ β₀ hne'
        omega
      rw [hsplit, Poly.zcoeff_add, hp'0, zero_add] at hz0
      exact hzc'' hz0
    have hf_ne : f ≠ 0 := by
      intro hf0
      apply hPm_ne
      apply Poly.toFn_injective
      change cplx f = Poly.toFn P_m at hf_poly
      rw [← hf_poly, hf0]
      funext z
      simp [cplx, Poly.toFn, Poly.zeval]
    have hPm_hom : ∀ α β : Fin 2 → ℕ, Poly.zcoeff P_m α β ≠ 0 → α 0 + β 0 = m := by
      intro α β hzc
      rw [hzcoeff_Pm α β] at hzc
      split_ifs at hzc with heq
      · exact heq
      · exact absurd rfl hzc
    have hf_real : ∀ z : Cn 2, (z 1).im = 0 → f z = 0 := by
      intro z hz1
      let r_tot : Cn 2 → ℝ := fun w => R₁ (gammaCurve a Nk (w 0), Cn.mk fun _ => w 1)
      let r' : Cn 2 → ℝ := fun w => R₁' (gammaCurve a Nk (w 0), Cn.mk fun _ => w 1)
      have ht_eq : ∀ t : ℝ, 0 < t →
          t⁻¹ ^ m * r_tot (Standard.Psh.scaleCoordSingle 0 t z) =
            t ^ (N - m) * r' z := by
        intro t ht
        have hsc1 : (Standard.Psh.scaleCoordSingle (0 : Fin 2) t z) 1 = z 1 :=
          Standard.Psh.scaleCoordSingle_apply_ne 0 t z (by decide)
        have htot_eq : r_tot (Standard.Psh.scaleCoordSingle 0 t z) =
            r' (Standard.Psh.scaleCoordSingle 0 t z) := by
          have hr''0 : R₁'' (gammaCurve a Nk ((Standard.Psh.scaleCoordSingle 0 t z) 0),
              Cn.mk fun _ => (Standard.Psh.scaleCoordSingle 0 t z) 1) = 0 := by
            refine hR1''_real _ _ ?_
            simpa [hsc1] using hz1
          dsimp only [R₁''] at hr''0
          dsimp only [r_tot, r']
          linarith
        have hr'_scale : r' (Standard.Psh.scaleCoordSingle 0 t z) = t ^ N * r' z := by
          have hc := toFn_scaleCoordSingle_homog 0 N (pullGammaHom a Nk P') hdeg_p' t z
          rw [← hfn_r'] at hc
          have hc' : ((r' (Standard.Psh.scaleCoordSingle 0 t z) : ℝ) : ℂ) =
              ((t ^ N * r' z : ℝ) : ℂ) := by
            simpa [cplx, r'] using hc
          exact Complex.ofReal_injective hc' 
        rw [htot_eq, hr'_scale]
        have hpow : t⁻¹ ^ m * t ^ N = t ^ (N - m) := by
          have hsub : N = (N - m) + m := (Nat.sub_add_cancel hm_lt.le).symm
          conv_lhs => rhs; rw [hsub, pow_add]
          rw [inv_pow, mul_comm (t ^ (N - m)), ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero m ht.ne'), one_mul]
        rw [← mul_assoc, hpow]
      have hlim0 : Filter.Tendsto (fun t : ℝ => t ^ (N - m) * r' z)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
        have h0 : (0 : ℝ) ^ (N - m) = 0 := zero_pow (by omega)
        have ht0 : Filter.Tendsto (fun t : ℝ => t ^ (N - m))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
          have ht0' := ((continuous_pow (N - m)).tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rwa [h0] at ht0'
        simpa using ht0.mul_const (r' z)
      have hlim_tot : Filter.Tendsto
          (fun t : ℝ => t⁻¹ ^ m * r_tot (Standard.Psh.scaleCoordSingle 0 t z))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
        hlim0.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => (ht_eq t ht).symm)
      have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact tendsto_nhds_unique (hf_tend z) hlim_tot
    exact ⟨hf_poly, hf_psh, hf_ne, hPm_ne, hPm_hom, hf_real⟩
  rcases step4 with ⟨hf_poly, hf_psh, hf_ne, hPm_ne, hPm_hom, hf_real⟩
  -- Step 5: Minimize vanishing order l(θ₀) over θ₀ ∈ ℝ and extract f̂.
  have step5 : ∃ (θ₀ : ℝ) (l : ℕ),
      1 ≤ l ∧
      (∀ x₁ : ℝ, ∀ α β : Fin 2 → ℕ,
        Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) (x₁ : ℂ)) P_m) α β ≠ 0 →
          l ≤ α 1 + β 1) ∧
      (let q_l : Poly (Fin 2) :=
        Standard.Psh.coordHomogPart (1 : Fin 2) l
          (Poly.shiftPoly (Pi.single (1 : Fin 2) (θ₀ : ℂ)) P_m)
      let fHat : Cn 2 → ℝ := fun z => (Poly.toFn q_l z).re
      cplx fHat = Poly.toFn q_l ∧
      IsPshOn Set.univ fHat ∧
      fHat ≠ 0 ∧
      (∀ α β : Fin 2 → ℕ, Poly.zcoeff q_l α β ≠ 0 → α 0 + β 0 = m ∧ α 1 + β 1 = l)) := by
    classical
    let q : ℝ → Poly (Fin 2) := fun x₀ => Poly.shiftPoly (Pi.single (1 : Fin 2) (x₀ : ℂ)) P_m
    have hq_ne : ∀ x₀ : ℝ, q x₀ ≠ 0 := by
      intro x₀ h0
      apply hPm_ne
      rw [← Poly.shiftPoly_neg_cancel (Pi.single (1 : Fin 2) (x₀ : ℂ)) P_m]
      change Poly.shiftPoly (-Pi.single (1 : Fin 2) (x₀ : ℂ)) (q x₀) = 0
      rw [h0, Poly.shiftPoly_zero]
    have hq_deg1_pos : ∀ (x₀ : ℝ) (α β : Fin 2 → ℕ),
        Poly.zcoeff (q x₀) α β ≠ 0 → 1 ≤ α 1 + β 1 := by
      intro x₀ α β hzc
      by_contra hlt1
      have h0 : α 1 + β 1 = 0 := by omega
      have hc0 : Standard.Psh.coordHomogPart (1 : Fin 2) 0 (q x₀) = 0 := by
        apply Poly.toFn_injective
        funext z
        rw [toFn_coordHomogPart_zero 1 (q x₀) z]
        have h1 := toFn_shiftPoly_single 1 (x₀ : ℂ) P_m (Standard.Psh.scaleCoordSingle 1 0 z)
        change Poly.toFn (q x₀) (Standard.Psh.scaleCoordSingle 1 0 z) = _ at h1
        rw [h1, ← hf_poly]
        have him : ((Standard.Psh.scaleCoordSingle (1 : Fin 2) 0 z + (x₀ : ℂ) • Cn.e 1) : Cn 2) 1 =
            (x₀ : ℂ) := by
          simp [Standard.Psh.scaleCoordSingle, Cn.e]
        have hf0 : f (Standard.Psh.scaleCoordSingle 1 0 z + (x₀ : ℂ) • Cn.e 1) = 0 := by
          refine hf_real _ ?_
          rw [him]
          simp
        simp only [cplx, hf0, Complex.ofReal_zero, Poly.toFn, Poly.zeval, map_zero]
      have hzc_part : Poly.zcoeff (Standard.Psh.coordHomogPart (1 : Fin 2) 0 (q x₀)) α β = 0 := by
        rw [hc0, Poly.zcoeff_zero]
      have hw : Finsupp.weight (Sum.elim (Pi.single (1 : Fin 2) 1) (Pi.single (1 : Fin 2) 1))
          (Poly.biIdx α β) = 0 := by
        rw [Standard.Psh.fins_weight_biIdx_nat (Pi.single 1 1) α β, Standard.Psh.natWt_single]
        exact h0
      simp only [Standard.Psh.coordHomogPart, Poly.zcoeff,
        MvPolynomial.coeff_weightedHomogeneousComponent, hw, ↓reduceIte] at hzc_part
      exact hzc hzc_part
    let S_x : ℝ → Finset ℕ := fun x₀ =>
      (q x₀).support.image (fun d => d (Sum.inl 1) + d (Sum.inr 1))
    have hS_ne : ∀ x₀ : ℝ, (S_x x₀).Nonempty := fun x₀ =>
      (MvPolynomial.support_nonempty.mpr (hq_ne x₀)).image _
    let l_fn : ℝ → ℕ := fun x₀ => (S_x x₀).min' (hS_ne x₀)
    have hex_nat : ∃ j : ℕ, ∃ x₀ : ℝ, l_fn x₀ = j := ⟨l_fn 0, 0, rfl⟩
    let l : ℕ := Nat.find hex_nat
    obtain ⟨θ₀, hθ₀⟩ := Nat.find_spec hex_nat
    have hl_min : ∀ x₁ : ℝ, ∀ α β : Fin 2 → ℕ,
        Poly.zcoeff (q x₁) α β ≠ 0 → l ≤ α 1 + β 1 := by
      intro x₁ α β hzc
      have hl_le : l ≤ l_fn x₁ := Nat.find_min' hex_nat ⟨x₁, rfl⟩
      have hmem : α 1 + β 1 ∈ S_x x₁ := Finset.mem_image.mpr
        ⟨Poly.biIdx α β, MvPolynomial.mem_support_iff.mpr hzc,
          by simp [Poly.biIdx_inl, Poly.biIdx_inr]⟩
      exact hl_le.trans (Finset.min'_le (S_x x₁) _ hmem)
    have hθ₀' : l_fn θ₀ = l := hθ₀
    have hl_ge : 1 ≤ l := by
      have hmem : l ∈ S_x θ₀ := by
        rw [← hθ₀']
        exact Finset.min'_mem (S_x θ₀) (hS_ne θ₀)
      obtain ⟨d, hd_mem, hd_deg⟩ := Finset.mem_image.mp hmem
      have hzc : Poly.zcoeff (q θ₀) (fun j => d (Sum.inl j)) (fun j => d (Sum.inr j)) ≠ 0 := by
        rw [Poly.zcoeff, Poly.biIdx_surj d]
        exact MvPolynomial.mem_support_iff.mp hd_mem
      simpa [← hd_deg] using hq_deg1_pos θ₀ _ _ hzc
    obtain ⟨_, hzcoeff_ql, hfHat_poly, hfHat_psh, _⟩ :=
      Cited.pshLimit_shift_coordHomogPart (1 : Fin 2) (θ₀ : ℂ) l hf_poly hf_psh (hl_min θ₀)
    let q_l : Poly (Fin 2) := Standard.Psh.coordHomogPart (1 : Fin 2) l (q θ₀)
    let fHat : Cn 2 → ℝ := fun z => (Poly.toFn q_l z).re
    have hql_ne : q_l ≠ 0 := by
      have hmem : l ∈ S_x θ₀ := by
        rw [← hθ₀']
        exact Finset.min'_mem (S_x θ₀) (hS_ne θ₀)
      obtain ⟨d, hd_mem, hd_deg⟩ := Finset.mem_image.mp hmem
      let α₀ : Fin 2 → ℕ := fun j => d (Sum.inl j)
      let β₀ : Fin 2 → ℕ := fun j => d (Sum.inr j)
      have hzc0 : Poly.zcoeff (q θ₀) α₀ β₀ ≠ 0 := by
        rw [Poly.zcoeff, Poly.biIdx_surj d]
        exact MvPolynomial.mem_support_iff.mp hd_mem
      intro h0
      have hz0 : Poly.zcoeff q_l α₀ β₀ = 0 := by rw [h0, Poly.zcoeff_zero]
      rw [hzcoeff_ql α₀ β₀, ite_eq_left_iff.mpr fun h => absurd hd_deg h] at hz0
      exact hzc0 hz0
    have hfHat_ne : fHat ≠ 0 := by
      intro h0
      apply hql_ne
      apply Poly.toFn_injective
      change cplx fHat = Poly.toFn q_l at hfHat_poly
      rw [← hfHat_poly, h0]
      funext z
      simp [cplx, Poly.toFn, Poly.zeval]
    have hql_hom : ∀ α β : Fin 2 → ℕ,
        Poly.zcoeff q_l α β ≠ 0 → α 0 + β 0 = m ∧ α 1 + β 1 = l := by
      intro α β hzc
      rw [hzcoeff_ql α β] at hzc
      split_ifs at hzc with heq
      · exact ⟨shiftPoly_coord1_homog0 (θ₀ : ℂ) P_m hPm_hom α β hzc, heq⟩
      · exact absurd rfl hzc
    exact ⟨θ₀, l, hl_ge, hl_min, hfHat_poly, hfHat_psh, hfHat_ne, hql_hom⟩
  rcases step5 with ⟨θ₀, l, hl_ge, hl_min, hfHat_poly, hfHat_psh, hfHat_ne, hql_hom⟩
  -- Step 6: Factor f̂(ζ, θ) = (Im θ)^l g(ζ).
  let q_l : Poly (Fin 2) :=
    Standard.Psh.coordHomogPart (1 : Fin 2) l
      (Poly.shiftPoly (Pi.single (1 : Fin 2) (θ₀ : ℂ)) P_m)
  let fHat : Cn 2 → ℝ := fun z => (Poly.toFn q_l z).re
  let g : ℂ → ℝ := fun ζ => fHat (Cn.mk ![ζ, Complex.I])
  let p_g : Poly (Fin 1) := sliceAtIHom q_l
  have hfHat_poly' : cplx fHat = Poly.toFn q_l := hfHat_poly
  have hfHat_ne' : fHat ≠ 0 := hfHat_ne
  have hql_hom' : ∀ α β : Fin 2 → ℕ,
      Poly.zcoeff q_l α β ≠ 0 → α 0 + β 0 = m ∧ α 1 + β 1 = l := hql_hom
  have step6 :
      (∀ z : Cn 2, fHat z = (z 1).im ^ l * g (z 0)) ∧
      g ≠ 0 ∧
      p_g.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) ∧
      (∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p_g (fun _ => ζ)) := by
    classical
    let qθ : Poly (Fin 2) := Poly.shiftPoly (Pi.single (1 : Fin 2) (θ₀ : ℂ)) P_m
    let w1 : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (Pi.single 1 1) (Pi.single 1 1)
    let D : ℕ := qθ.weightedTotalDegree w1
    have hq_decomp : qθ = ∑ k ∈ Finset.range (D + 1), Standard.Psh.coordHomogPart (1 : Fin 2) k qθ := by
      apply MvPolynomial.ext
      intro d
      rw [MvPolynomial.coeff_sum]
      simp only [Standard.Psh.coordHomogPart, MvPolynomial.coeff_weightedHomogeneousComponent]
      by_cases hd0 : qθ.coeff d = 0
      · simp [hd0]
      · have hd_mem : d ∈ qθ.support := MvPolynomial.mem_support_iff.mpr hd0
        have hle : Finsupp.weight w1 d ≤ D := MvPolynomial.le_weightedTotalDegree w1 hd_mem
        have hmem : Finsupp.weight w1 d ∈ Finset.range (D + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        rw [Finset.sum_eq_single (Finsupp.weight w1 d)]
        · split_ifs with heq
          · rfl
          · exact absurd rfl heq
        · intro k _ hk
          split_ifs with heq
          · exact absurd heq.symm hk
          · rfl
        · intro hnot
          exact absurd hmem hnot
    have hshift_ql : ∀ x₁ : ℝ, Poly.shiftPoly (Pi.single (1 : Fin 2) (x₁ : ℂ)) q_l = q_l := by
      intro x₁
      apply Poly.ext_coeff
      intro α β
      rcases lt_trichotomy (α 1 + β 1) l with hlt_j | heq_j | hgt_j
      · have h0_ql : Poly.zcoeff q_l α β = 0 := by
          by_contra hne
          have := (hql_hom α β hne).2
          omega
        rw [h0_ql]
        have hj_lt : α 1 + β 1 < l := hlt_j
        have hsum_zero : ∀ t : ℝ, 0 < t →
            (∑ k ∈ Finset.Icc l D,
              (t : ℂ) ^ (k - (α 1 + β 1)) *
                Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) (x₁ : ℂ))
                  (Standard.Psh.coordHomogPart (1 : Fin 2) k qθ)) α β) = 0 := by
          intro t ht
          have ht_ne : t ≠ 0 := ht.ne'
          have hq_shift : Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * (x₁ : ℂ))) qθ =
              Poly.shiftPoly (Pi.single (1 : Fin 2) ((θ₀ + t * x₁ : ℝ) : ℂ)) P_m := by
            dsimp only [qθ]
            rw [shiftPoly_coord1_add]
            push_cast
            ring_nf
          have hvan : Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * (x₁ : ℂ))) qθ) α β = 0 := by
            rw [hq_shift]
            by_contra hne
            have := hl_min (θ₀ + t * x₁) α β hne
            omega
          have hshift_sum : Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * (x₁ : ℂ))) qθ =
              ∑ k ∈ Finset.range (D + 1),
                Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * (x₁ : ℂ)))
                  (Standard.Psh.coordHomogPart (1 : Fin 2) k qθ) := by
            conv_lhs => rw [hq_decomp]
            induction (Finset.range (D + 1)) using Finset.induction_on with
            | empty => simp
            | insert a S ha ih => simp [Finset.sum_insert ha, ih]
          rw [hshift_sum, Poly.zcoeff, MvPolynomial.coeff_sum] at hvan
          have hsplit_sum :
              (∑ k ∈ Finset.range (D + 1),
                Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * (x₁ : ℂ)))
                  (Standard.Psh.coordHomogPart (1 : Fin 2) k qθ)) α β) =
              ∑ k ∈ Finset.Icc l D,
                Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * (x₁ : ℂ)))
                  (Standard.Psh.coordHomogPart (1 : Fin 2) k qθ)) α β := by
            have hk_lt_zero : ∀ k < l, Standard.Psh.coordHomogPart (1 : Fin 2) k qθ = 0 := by
              intro k hkl
              apply Poly.ext_coeff
              intro α' β'
              rw [Poly.zcoeff_zero]
              simp only [Standard.Psh.coordHomogPart, Poly.zcoeff,
                MvPolynomial.coeff_weightedHomogeneousComponent,
                Standard.Psh.fins_weight_biIdx_nat (Pi.single 1 1) α' β',
                Standard.Psh.natWt_single]
              split_ifs with heq
              · by_contra hne
                have := hl_min θ₀ α' β' hne
                omega
              · rfl
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1)) (fun k => l ≤ k)]
            have hlow : (∑ k ∈ (Finset.range (D + 1)).filter (fun k => ¬ l ≤ k),
                Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * (x₁ : ℂ)))
                  (Standard.Psh.coordHomogPart (1 : Fin 2) k qθ)) α β) = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hkl : k < l := not_le.mp (Finset.mem_filter.mp hk).2
              rw [hk_lt_zero k hkl, Poly.shiftPoly_zero, Poly.zcoeff_zero]
            rw [hlow, add_zero]
            congr 1
            ext k
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
            omega
          change (∑ k ∈ Finset.range (D + 1),
              Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) ((t : ℂ) * (x₁ : ℂ)))
                (Standard.Psh.coordHomogPart (1 : Fin 2) k qθ)) α β) = 0 at hvan
          rw [hsplit_sum] at hvan
          rw [← hvan]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hlk : l ≤ k := (Finset.mem_Icc.mp hk).1
          have hjk : α 1 + β 1 ≤ k := hlt_j.le.trans hlk
          have hk_hom : ∀ α' β' : Fin 2 → ℕ,
              Poly.zcoeff (Standard.Psh.coordHomogPart (1 : Fin 2) k qθ) α' β' ≠ 0 →
                α' 1 + β' 1 = k := by
            intro α' β' hzc
            simp only [Standard.Psh.coordHomogPart, Poly.zcoeff,
              MvPolynomial.coeff_weightedHomogeneousComponent,
              Standard.Psh.fins_weight_biIdx_nat (Pi.single 1 1) α' β',
              Standard.Psh.natWt_single] at hzc
            split_ifs at hzc with heq
            · exact heq
            · exact absurd rfl hzc
          exact (zcoeff_shiftPoly_coord1_homog_scale (x₁ : ℂ) t ht_ne k _ hk_hom α β hjk).symm
        let c_term : ℕ → ℂ := fun k =>
          Poly.zcoeff (Poly.shiftPoly (Pi.single (1 : Fin 2) (x₁ : ℂ))
            (Standard.Psh.coordHomogPart (1 : Fin 2) k qθ)) α β
        have hl_le_D : l ≤ D := by
          by_contra hDl
          have hql0 : q_l = 0 := by
            apply Poly.ext_coeff
            intro α' β'
            rw [Poly.zcoeff_zero]
            by_contra hne
            have hmem : Poly.biIdx α' β' ∈ qθ.support := by
              rw [MvPolynomial.mem_support_iff]
              have hzc := hne
              simp only [q_l, Standard.Psh.coordHomogPart, Poly.zcoeff,
                MvPolynomial.coeff_weightedHomogeneousComponent] at hzc
              split_ifs at hzc with hw
              · exact hzc
              · exact absurd rfl hzc
            have hle := MvPolynomial.le_weightedTotalDegree w1 hmem
            have hw_eq : Finsupp.weight w1 (Poly.biIdx α' β') = l := by
              rw [Standard.Psh.fins_weight_biIdx_nat (Pi.single 1 1) α' β',
                Standard.Psh.natWt_single]
              exact (hql_hom α' β' hne).2
            change Finsupp.weight w1 (Poly.biIdx α' β') ≤ D at hle
            rw [hw_eq] at hle
            omega
          apply hfHat_ne'
          funext z
          have h := congrFun hfHat_poly' z
          rw [hql0] at h
          simp only [cplx, Poly.toFn, Poly.zeval, map_zero, Complex.ofReal_eq_zero] at h
          exact h
        have hscaled : ∀ t : ℝ, 0 < t →
            c_term l + ∑ k ∈ Finset.Ioc l D, (t : ℂ) ^ (k - l) * c_term k = 0 := by
          intro t ht
          have h0 := hsum_zero t ht
          have hmul := congrArg (fun w => ((t⁻¹ : ℝ) : ℂ) ^ (l - (α 1 + β 1)) * w) h0
          rw [mul_zero, Finset.mul_sum] at hmul
          have hsplit_Icc : Finset.Icc l D = insert l (Finset.Ioc l D) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
            omega
          rw [hsplit_Icc, Finset.sum_insert (fun h => by simp at h)] at hmul
          have hfirst : ((t⁻¹ : ℝ) : ℂ) ^ (l - (α 1 + β 1)) *
              ((t : ℂ) ^ (l - (α 1 + β 1)) * c_term l) = c_term l := by
            have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
            rw [← mul_assoc, ← mul_pow, Complex.ofReal_inv, inv_mul_cancel₀ ht_ne, one_pow, one_mul]
          rw [hfirst] at hmul
          rw [← hmul]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hlk : l < k := (Finset.mem_Ioc.mp hk).1
          have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
          have hexp : k - (α 1 + β 1) = (l - (α 1 + β 1)) + (k - l) := by omega
          rw [hexp, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, Complex.ofReal_inv,
            inv_mul_cancel₀ ht_ne, one_pow, one_mul]
        have htend_sum : Filter.Tendsto
            (fun t : ℝ => c_term l + ∑ k ∈ Finset.Ioc l D, (t : ℂ) ^ (k - l) * c_term k)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (c_term l)) := by
          have htend_tail : Filter.Tendsto
              (fun t : ℝ => ∑ k ∈ Finset.Ioc l D, (t : ℂ) ^ (k - l) * c_term k)
              (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
            have hsum0 : (0 : ℂ) = ∑ _k ∈ Finset.Ioc l D, (0 : ℂ) := by simp
            rw [hsum0]
            refine tendsto_finsetSum _ fun k hk => ?_
            have hk_pos : 0 < k - l := Nat.sub_pos_of_lt (Finset.mem_Ioc.mp hk).1
            have hpow0 : ((0 : ℝ) : ℂ) ^ (k - l) = 0 := by simp [hk_pos.ne']
            have ht0 : Filter.Tendsto (fun t : ℝ => (t : ℂ) ^ (k - l))
                (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
              have ht0' := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).pow (k - l)).mono_left
                (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
              rwa [hpow0] at ht0'
            simpa using ht0.mul_const (c_term k)
          simpa using tendsto_const_nhds.add htend_tail
        have htend0 : Filter.Tendsto
            (fun t : ℝ => c_term l + ∑ k ∈ Finset.Ioc l D, (t : ℂ) ^ (k - l) * c_term k)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) =>
            (hscaled t ht).symm)
        have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        have hc0 := tendsto_nhds_unique htend_sum htend0
        exact hc0
      · exact (shiftPoly_coord1_homog_top_and_above (x₁ : ℂ) l q_l
          (fun α' β' h => (hql_hom α' β' h).2)).2 α β heq_j
      · have h0_ql : Poly.zcoeff q_l α β = 0 := by
          by_contra hne
          have := (hql_hom α β hne).2
          omega
        rw [h0_ql]
        exact (shiftPoly_coord1_homog_top_and_above (x₁ : ℂ) l q_l
          (fun α' β' h => (hql_hom α' β' h).2)).1 α β hgt_j
    have hfHat_eq : ∀ z : Cn 2, fHat z = (z 1).im ^ l * g (z 0) := by
      intro z
      let x₁ : ℝ := (z 1).re
      let y : ℝ := (z 1).im
      have hz_split : z = Cn.mk ![z 0, (y : ℂ) * Complex.I] + (x₁ : ℂ) • Cn.e 1 := by
        apply Cn.ext
        intro i
        fin_cases i
        · simp [Cn.e]
        · simp [Cn.e, x₁, y, add_comm]
      have h1 : Poly.toFn q_l z = Poly.toFn q_l (Cn.mk ![z 0, (y : ℂ) * Complex.I]) := by
        conv_lhs => rw [hz_split, ← toFn_shiftPoly_single 1 (x₁ : ℂ) q_l, hshift_ql x₁]
      have hsc : Cn.mk ![z 0, (y : ℂ) * Complex.I] =
          Standard.Psh.scaleCoordSingle (1 : Fin 2) y (Cn.mk ![z 0, Complex.I]) := by
        apply Cn.ext
        intro i
        fin_cases i <;> simp [Standard.Psh.scaleCoordSingle]
      have h2 := toFn_scaleCoordSingle_homog (1 : Fin 2) l q_l
        (fun α β h => (hql_hom α β h).2) y (Cn.mk ![z 0, Complex.I])
      rw [← hsc, ← h1] at h2
      have hre := congrArg Complex.re h2
      have h2' : fHat z = y ^ l * g (z 0) := by
        have h_lhs : (Poly.toFn q_l z).re = fHat z := rfl
        have h_rhs : ((y : ℂ) ^ l * Poly.toFn q_l (Cn.mk ![z 0, Complex.I])).re =
            y ^ l * g (z 0) := by
          rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
        rw [h_lhs, h_rhs] at hre
        exact hre
      exact h2'
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hfHat_ne'
      funext z
      rw [hfHat_eq z, hg0, Pi.zero_apply, mul_zero]
      rfl
    have hpg_hom : p_g.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) :=
      isHomog_sliceAtIHom m q_l (fun α β h => (hql_hom' α β h).1)
    have hg_eval : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p_g (fun _ => ζ) := by
      intro ζ
      rw [show p_g = sliceAtIHom q_l from rfl, zeval_sliceAtIHom]
      exact congrFun hfHat_poly' (Cn.mk ![ζ, Complex.I])
    exact ⟨hfHat_eq, hg_ne, hpg_hom, hg_eval⟩
  rcases step6 with ⟨hfHat_eq, hg_ne, hpg_hom, hg_eval⟩
  -- Step 7: Rule out Δg ≡ 0 via harmonicHomogeneous and hessianDets(a).
  have step7 : Laplacian.laplacian g ≠ 0 := by
    intro hlap
    obtain ⟨a_h, ha_ne, ha_eq⟩ := Cited.harmonicHomogeneous_ne_zero hm_ge hpg_hom hg_eval hg_ne hlap
    have hnot := (hessianDets hl_ge hm_ge ha_ne zero_lt_one).1.2.2
    have hfn : (fun z : Cn 2 => (z 1).im ^ l * (a_h * (z 0) ^ m).re) = fHat := by
      funext z
      rw [← ha_eq (z 0), ← hfHat_eq z]
    exact hnot (hfn.symm ▸ hfHat_psh)
  -- Step 8: Show Δg ≥ 0, Even m, 2 ≤ m, and c := c_{m/2,m/2} > 0.
  let c : ℝ := (Poly.zcoeff p_g (fun _ => m / 2) (fun _ => m / 2)).re
  have step8 : 2 ≤ m ∧ Even m ∧ 0 < c := by
    have hlap_nn : ∀ ζ : ℂ, 0 ≤ Laplacian.laplacian g ζ := by
      intro ζ
      let a_pt : Cn 2 := Cn.mk ![0, Complex.I]
      let b_dir : Cn 2 := Cn.e (0 : Fin 2)
      have hslice_eq : (fun w : ℂ => fHat (a_pt + w • b_dir)) = g := by
        funext w
        have hpt : a_pt + w • b_dir = Cn.mk ![w, Complex.I] := by
          apply Cn.ext
          intro i
          fin_cases i <;> simp [a_pt, b_dir, Cn.e]
        rw [hpt, hfHat_eq]
        simp
      have hlap := Standard.Psh.laplacian_slice_eq_four_mul_leviForm_re
        (a := a_pt) (b := b_dir) (ζ := ζ)
        (hfHat_psh.1.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _)))
      rw [hslice_eq] at hlap
      rw [hlap]
      exact mul_nonneg (by norm_num) (hfHat_psh.2 (a_pt + ζ • b_dir) (Set.mem_univ _) b_dir)
    exact Cited.pshCircleAverage_homog_laplacian_pos hpg_hom hg_eval hlap_nn step7
  rcases step8 with ⟨hm2, hm_even, hc_pos⟩
  -- Step 9: Circle average yields c (Im θ)^l |ζ|^m psh, contradicting hessianDets(b).
  have step9 : False := by
    have hfHat_fun : fHat = fun z : Cn 2 => (z 1).im ^ l * g (z 0) := funext hfHat_eq
    have hpsh2 : IsPshOn Set.univ (fun z : Cn 2 => (z 1).im ^ l * g (z 0)) := by
      simpa only [← hfHat_fun] using hfHat_psh
    have hpsh_avg :=
      (Cited.pshCircleAverage_fin2_im_pow_mul_norm_pow_of_homog hm_even hpg_hom hg_eval hpsh2).2
    have hnot :=
      ((hessianDets hl_ge (by omega : 1 ≤ m) (one_ne_zero : (1 : ℂ) ≠ 0) hc_pos).2 hm_even).2.2
    exact hnot hpsh_avg
  exact step9

end Catlin.C84.W3
